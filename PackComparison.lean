import Lean
import Lean.Replay

/-!
# Check and isolate the proof dependencies of the comparison

Run as a separate program, outside both projects. The source imports
AnabLab and the two original gln statement modules. The destination
imports only those statement modules and their Mathlib prerequisites.
Neither the solution nor any unproved instance of FieldForm is loaded.
-/

open Lean

namespace PackComparison

abbrev Decls := Std.HashMap Name ConstantInfo

private def origin (e : Environment) (n : Name) : Option Name := do
  let idx ← e.getModuleIdxFor? n
  e.header.moduleNames[idx.toNat]?

/-- Follow kernel dependencies, including all members of mutual inductive blocks. -/
private def closure (src base : Environment) (roots : List Name) : IO Decls := do
  let mut todo := roots
  let mut moving : Decls := {}
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := src.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
    if let some m := origin base n then
      unless origin src n == some m do
        throw <| IO.userError s!"different origin for shared name {n}"
      continue
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then
      throw <| IO.userError s!"disallowed dependency {n}"
    moving := moving.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    match ci with
    | .inductInfo v => todo := v.all ++ todo
    | .recInfo v =>
      todo := v.all ++ todo
      for rule in v.rules do
        todo := rule.ctor :: rule.rhs.getUsedConstants.toList ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | _ => pure ()
  return moving

private def qualify (decls : Decls) (n : Name) : Name :=
  if !decls.contains n || (`SectionConjecture).isPrefixOf n || (`GlnComparison).isPrefixOf n then n
  else `AnabProof ++ n

private partial def renameExpr (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (f n) us)
    | .proj n i b => if f n == n then none else some (.proj (f n) i (renameExpr f b))
    | _ => none

private def transfer (f : Name → Name) (ci : ConstantInfo) : IO ConstantInfo := do
  let r := renameExpr f
  let c : ConstantVal := { ci.toConstantVal with name := f ci.name, type := r ci.type }
  match ci with
  | .defnInfo v =>
    return .defnInfo { v with toConstantVal := c, value := r v.value, all := v.all.map f }
  | .thmInfo v =>
    return .thmInfo { v with toConstantVal := c, value := r v.value, all := v.all.map f }
  | .opaqueInfo v =>
    return .opaqueInfo { v with toConstantVal := c, value := r v.value, all := v.all.map f }
  | .inductInfo v =>
    return .inductInfo { v with toConstantVal := c, all := v.all.map f, ctors := v.ctors.map f }
  | .ctorInfo v => return .ctorInfo { v with toConstantVal := c, induct := f v.induct }
  | .recInfo v =>
    let rules := v.rules.map fun rule => { rule with ctor := f rule.ctor, rhs := r rule.rhs }
    return .recInfo { v with toConstantVal := c, all := v.all.map f, rules }
  | _ => throw <| IO.userError s!"unexpected declaration {ci.name}"

/-- The kernel checks every transported declaration before serialization. -/
def pack (input common output : Name) (roots : List Name) : IO Unit := do
  -- The two environments read the very same compiled shared modules.
  -- Reuse their mapped regions so Mathlib only has to be loaded once.
  let (base, src) ← withImporting do
    let shared : Array Import := #[{module := common}]
    let extra : Array Import := #[{module := input}]
    let (_, commonState) ← (importModulesCore shared).run
    let base ← finalizeImport commonState shared {} 0 false false
    IO.println s!"Loaded {common}"
    (← IO.getStdout).flush
    let (_, fullState) ← (importModulesCore extra).run commonState
    let src ← finalizeImport fullState extra {} 0 false false
    pure (base.setMainModule output, src)
  let moving ← closure src base roots
  IO.println s!"Replaying {moving.size} dependencies into {common}"
  let mut decls : Decls := {}
  for (_, ci) in moving do
    let item ← transfer (qualify moving) ci
    if decls.contains item.name || (base.toKernelEnv.find? item.name).isSome then
      throw <| IO.userError s!"name collision at {item.name}"
    decls := decls.insert item.name item
  let mut inverse : Std.HashMap Name Name := {}
  for (n, _) in moving do
    inverse := inverse.insert (qualify moving n) n
  let undo (n : Name) := inverse.getD n n
  for (n, ci) in moving do
    let original ← transfer undo decls[qualify moving n]!
    unless original.name == n && original.levelParams == ci.levelParams &&
        original.type == ci.type && original.value? (allowOpaque := true) ==
          ci.value? (allowOpaque := true) do
      throw <| IO.userError s!"qualification did not round-trip for {n}"
  IO.println s!"Recovered the original types and bodies of all {moving.size} dependencies"
  let checked ← base.toKernelEnv.replay decls
  for name in roots do
    let some (.thmInfo before) := src.toKernelEnv.find? name
      | throw <| IO.userError s!"missing source theorem {name}"
    let some (.thmInfo after) := checked.find? name
      | throw <| IO.userError s!"missing replayed theorem {name}"
    unless before.type == after.type && before.levelParams == after.levelParams do
      throw <| IO.userError s!"type changed for {name}"
    IO.println s!"Checked identical theorem type for {name}"
  writeModule (.ofKernelEnv checked) (output.toString ++ ".olean") (writeIR := false)

end PackComparison

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | [] =>
    PackComparison.pack `AnabTransport `AnabelianGeometry.PadicSection.Statement
      `GlnTransport [`GlnComparison.direct_of_fieldForm, `GlnComparison.direct_of_goodReductionForm]
  | ["test"] => PackComparison.pack `TestSource `Init `TestTransport [`GlnComparison.identityProof]
  | _ => throw <| IO.userError "expected no arguments or test"
