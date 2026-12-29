import Export

/-!
# Export only the comparison proof and its missing dependencies

The input list is an optimization. It contains names of declarations
already in the base export. It supplies no terms and no types. The
generated fragment must be linked and checked before it can be used.
-/

open Lean

private def index (path : System.FilePath) : IO (Std.HashSet String) := do
  let input ← IO.FS.Handle.mk path .read
  let mut names : Std.HashSet String := .emptyWithCapacity 2400000
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    names := names.insert (line.dropEnd 1).toString
  for n in ["SectionsAndComplements.FunctionField₂.FieldForm",
            "MainClauses.AnabelianReciprocity.PadicSection.GoodReductionForm"] do
    unless names.contains n do throw <| IO.userError s!"missing base declaration {n}"
  return names

/-- Only consider the reachable boundary. The adapter's own declarations
are always exported, regardless of the index. -/
private def boundary (env : Environment) (roots : List Name)
    (names : Std.HashSet String) : IO NameHashSet := do
  let mut todo := `Nat :: `Char.ofNat :: `String.ofList :: roots
  let mut shared : NameHashSet := {}
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if names.contains (n.toString false) then
      if [`AnabProof, `GlnComparison, `SectionConjecture].any (·.isPrefixOf n) then
        throw <| IO.userError s!"unexpected shared declaration {n}"
      shared := shared.insert n
      continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then
      throw <| IO.userError s!"disallowed dependency {n}"
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    match ci with
    | .inductInfo v => todo := v.all ++ v.ctors ++ todo
    | .recInfo v =>
      todo := v.all ++ todo
      for rule in v.rules do
        todo := rule.ctor :: rule.rhs.getUsedConstants.toList ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | _ => pure ()
  IO.eprintln s!"Reachable declarations: {seen.size}, external references: {shared.size}"
  return shared

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected a declaration index"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PackedCheck }] {}
  let roots := [`GlnComparison.portable_global, `GlnComparison.portable_local]
  let shared ← boundary env roots (← index path)
  M.run env do
    initState env
    modify fun st => { st with visitedConstants := shared }
    dumpMetadata
    for c in roots do dumpConstant c
