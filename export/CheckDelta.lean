import Lean
import Lean.Replay
import Export
import Export.Parse

/-!
# Replay the exported implication as a fragment

Use the unmodified statement modules as a base. PackedCheck is loaded
separately for comparison of declarations and theorem types. Do not put
it into the base and do not assume the two external theorems.
-/

open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the fragment file"
  initSearchPath (← findSysroot)
  let f ← IO.FS.Handle.mk path .read
  let fragment ← Export.parseStream (.ofHandle f)
  let (base, src) ← withImporting do
    let shared : Array Import := #[{module := `AnabelianGeometry.PadicSection.Statement}]
    let extra : Array Import := #[{module := `PackedCheck}]
    let (_, commonState) ← (importModulesCore shared).run
    let base ← finalizeImport commonState shared {} 0 false false
    let (_, fullState) ← (importModulesCore extra).run commonState
    let src ← finalizeImport fullState extra {} 0 false false
    pure (base.setMainModule `CheckedFragment, src)
  M.run src do
    for (n, ci) in fragment.constMap do
      let some source := src.toKernelEnv.find? n
        | throw <| IO.userError s!"unexpected declaration {n}"
      let expected ← removeMData source.type
      unless source.levelParams == ci.levelParams && expected == ci.type do
        throw <| IO.userError s!"type mismatch at {n}"
      let value ← (source.value? (allowOpaque := true)).mapM removeMData
      unless value == ci.value? (allowOpaque := true) do
        throw <| IO.userError s!"body mismatch at {n}"
      modify (fun st => { st with noMDataExprs := {} })
  IO.println s!"Matched types and available bodies of {fragment.constMap.size} declarations"
  (← IO.getStdout).flush
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in fragment.constMap do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then
      throw <| IO.userError s!"disallowed dependency {n}"
    if let some prior := base.toKernelEnv.find? n then
      if [`AnabProof, `GlnComparison, `SectionConjecture].any (·.isPrefixOf n) then
        throw <| IO.userError s!"unexpected duplicate {n}"
      unless prior.type == ci.type && prior.levelParams == ci.levelParams do
        throw <| IO.userError s!"shared declaration changed {n}"
    else
      fresh := fresh.insert n ci
  IO.println s!"Parsed {fragment.constMap.size} declarations, replaying {fresh.size} in statement environment"
  (← IO.getStdout).flush
  let checked ← base.toKernelEnv.replay fresh
  for n in [`GlnComparison.portable_global, `GlnComparison.portable_local] do
    let some (.thmInfo before) := src.toKernelEnv.find? n
      | throw <| IO.userError s!"missing source theorem {n}"
    let some (.thmInfo after) := checked.find? n
      | throw <| IO.userError s!"missing replayed theorem {n}"
    unless before.type == after.type && before.levelParams == after.levelParams do
      throw <| IO.userError s!"type changed for {n}"
    IO.println s!"Checked identical theorem type for {n}"
