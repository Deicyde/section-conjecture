import Lean

/-!
# Compare an imported consumer with AnabLab's actual compiled statement

Read the original Statement.olean as data only. No theorem from this
file is installed in the environment. Both modes check the consumer's
two sides, the comparison's output and the actual source modules.
Solution mode additionally requires the closed proof and its application.
-/

set_option autoImplicit false
open Lean

namespace CheckShared

private def strip : Expr → Expr
  | .mdata _ e => strip e
  | .app f a => .app (strip f) (strip a)
  | .lam n t b i => .lam n (strip t) (strip b) i
  | .forallE n t b i => .forallE n (strip t) (strip b) i
  | .letE n t v b i => .letE n (strip t) (strip v) (strip b) i
  | .proj n i e => .proj n i (strip e)
  | e => e

private def oldName := `SectionConjecture.section_conjecture
private def source := `SectionConjecture.Statement
private def closedName := `GlnComparison.sectionConjectureFor

private def originalType (lock : String) : IO Expr := do
  let (data, _) ← readModuleData (← findOLean source)
  let some (.thmInfo v) := data.constants.find? (fun ci => ci.name == oldName)
    | throw <| IO.userError "Missing frozen theorem"
  let rows ← IO.FS.lines lock
  unless v.levelParams.isEmpty && rows.contains s!"{oldName} {(hash v.type).toNat}" do
    throw <| IO.userError "The original type does not match the frozen lock"
  return strip v.type

private def expectOrigin (env : Environment) (n expected : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n
    | throw <| IO.userError s!"No origin for {n}"
  unless env.header.moduleNames[idx.toNat]? == some expected do
    throw <| IO.userError s!"{n} did not come from {expected}"

private def thm (env : Environment) (n expected : Name) : IO TheoremVal := do
  expectOrigin env n expected
  let some (.thmInfo v) := env.toKernelEnv.find? n
    | throw <| IO.userError s!"Expected a theorem at {n}"
  unless v.levelParams.isEmpty do
    throw <| IO.userError s!"Unexpected universe parameters at {n}"
  return v

private def verify (env : Environment) (frozen : Expr) (complete : Bool) : IO Unit := do
  if env.header.moduleNames.contains source then
    throw <| IO.userError "Original Statement imported into the proof environment"
  expectOrigin env `SectionConjecture.OpenAIInputs `SectionConjecture.Inputs.OpenAI
  for n in [`SectionConjecture.IsCurveFunctionField, `SectionConjecture.Place,
            `SectionConjecture.Place.IsRational, `SectionConjecture.genus] do
    expectOrigin env n `SectionConjecture.Curves.Places
  for n in [`SectionConjecture.GaloisSection, `SectionConjecture.IsPointSection,
            `SectionConjecture.SectionConjectureFor] do
    expectOrigin env n `SectionConjecture.Curves.Pi1
  let .forallE _ premise goal .default := frozen
    | throw <| IO.userError "Missing frozen binder"
  unless premise == mkConst `SectionConjecture.OpenAIInputs && !goal.hasLooseBVars do
    throw <| IO.userError "The frozen body depends on the initial argument"
  let restore ← thm env `GlnShared.restore `SharedConsumer
  unless strip restore.type == mkForall `proved .default goal frozen do
    throw <| IO.userError "The consumer does not restore the exact original type"
  let portable ← thm env `GlnComparison.portable_global `SharedPackedCheck
  let field := mkConst `SectionsAndComplements.FunctionField₂.FieldForm
  unless strip portable.type == mkForall `h .default field goal do
    throw <| IO.userError "The comparison gives a different conclusion"
  IO.println "Shared original OpenAIInputs, curve, genus, point and section declarations"
  IO.println "Matched the comparison output and both sides of the consumer against Statement.olean"
  if complete then
    let direct ← thm env closedName `SharedCut
    let restored ← thm env oldName `SharedSection
    unless strip direct.type == goal && strip restored.type == frozen &&
        strip restored.value == mkApp (mkConst `GlnShared.restore) (mkConst closedName) do
      throw <| IO.userError "Unexpected final theorem or proof"
    IO.println "Matched the closed theorem and its exact application at the frozen type"
  else
    if (env.toKernelEnv.find? closedName).isSome || (env.toKernelEnv.find? oldName).isSome then
      throw <| IO.userError "Unexpected conclusion in the readiness test"
    IO.println "Readiness only. Neither global conclusion has been added."

def run (mode lock : String) : IO Unit := do
  unless mode == "ready" || mode == "solution" do
    throw <| IO.userError "Expected ready or solution"
  let complete := mode == "solution"
  let mod := if complete then `SharedSection else `SharedPackedCheck
  let frozen ← originalType lock
  let env ← importModules #[{ module := mod }] {}
  verify env frozen complete

end CheckShared

def main (args : List String) : IO Unit := do
  let [mode, lock] := args | throw <| IO.userError "Usage: CheckShared.lean MODE interfaces.lock"
  initSearchPath (← findSysroot)
  CheckShared.run mode lock
