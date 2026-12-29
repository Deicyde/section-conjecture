import Lean
import Export.Parse

/-!
# Compare the exported conclusion with AnabLab's frozen interfaces

Use the fingerprint convention in scripts/Check.lean. The conclusion
comes from the new exported theorem and must equal the nondependent
body of the first binder of portable_global. Traverse project definitions
including constructor types, but never use theorem proofs in the interface.
This supplements kernel type checking. A fingerprint is not a proof.
-/

set_option autoImplicit false
open Lean

namespace GoalCheck

abbrev Table := Std.HashMap Name ConstantInfo

private def fieldsOf (ds : Table) (ci : ConstantInfo) : IO (List Expr) := do
  let .inductInfo v := ci | return []
  v.ctors.mapM fun n => do
    let some c := ds[n]? | throw <| IO.userError s!"missing constructor {n}"
    unless (c matches .ctorInfo _) do throw <| IO.userError s!"not a constructor: {n}"
    return c.type

private def signature (ds : Table) (ci : ConstantInfo) : IO UInt64 := do
  if ci.isTheorem then return hash ci.type
  let h := mixHash (hash ci.type) (hash (ci.value? (allowOpaque := true)))
  return (← fieldsOf ds ci).foldl (fun k ty => mixHash k (hash ty)) h

def check (ds : Table) (file : String) : IO Unit := do
  let locked ← IO.FS.lines file
  let expect (n : Name) (h : UInt64) : IO Unit := do
    unless locked.contains s!"{n} {h.toNat}" do
      throw <| IO.userError s!"interface mismatch at {n} ({h.toNat})"
  let some (.thmInfo root) := ds[`GlnComparison.portable_global]?
    | throw <| IO.userError "no portable global theorem"
  let .forallE _ arg target _ := root.type
    | throw <| IO.userError "expected the global implication"
  unless arg == mkConst `SectionsAndComplements.FunctionField₂.FieldForm &&
      root.levelParams.isEmpty && !target.hasLooseBVars do
    throw <| IO.userError "unexpected premise or dependent conclusion"
  if let some result := ds[`GlnComparison.sectionConjectureFor]? then
    unless result.isTheorem && result.levelParams.isEmpty && result.type == target do
      throw <| IO.userError "linked theorem has different type"
    IO.println "The linked theorem has the same conclusion as the implication"
  else
    throw <| IO.userError "no linked global theorem"
  -- The frozen theorem has this extra first binder. Restore it in syntax
  -- only, for comparison. No such premise is added to the new proof.
  let old := mkForall `oai .default (mkConst `SectionConjecture.OpenAIInputs) target
  expect `SectionConjecture.section_conjecture (hash old)
  let mut todo := target.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if (`AnabProof).isPrefixOf n || (`GlnComparison).isPrefixOf n then
      throw <| IO.userError s!"comparison-only name in target: {n}"
    unless (`SectionConjecture).isPrefixOf n do continue
    let some ci := ds[n]? | throw <| IO.userError s!"missing project definition {n}"
    seen := seen.insert n
    expect n (← signature ds ci)
    todo := ci.type.getUsedConstants.toList ++ todo
    for ty in ← fieldsOf ds ci do todo := ty.getUsedConstants.toList ++ todo
    if !ci.isTheorem then
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
  IO.println s!"Matched section_conjecture with its original binder restored for comparison"
  IO.println s!"Matched {seen.toList.length} transitive project interfaces against the frozen lock"

end GoalCheck

def main (args : List String) : IO Unit := do
  let [path, lock] := args | throw <| IO.userError "expected export and interface lock"
  let f ← IO.FS.Handle.mk path .read
  let frag ← Export.parseStream (.ofHandle f)
  GoalCheck.check frag.constMap lock
