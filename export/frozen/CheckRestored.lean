import Lean
import Export
import Export.Parse

/-!
# Compare the linked result with the compiled AnabLab statement

Read the compiled modules as data. No proof from these files is
used in the replay. Compare expressions directly, ignoring exporter
metadata and alpha-equivalent binder annotations. Include definition
bodies and constructor types in the comparison.
-/

set_option autoImplicit false
open Lean

namespace ExactComparison

abbrev Table := Std.HashMap Name ConstantInfo

private def readSource : IO Table := do
  let mut ds : Table := {}
  for mod in [`SectionConjecture.Curves.Places, `SectionConjecture.Curves.Pi1,
              `SectionConjecture.AbelianVarieties.Points,
              `SectionConjecture.AbelianVarieties.Cosets,
              `SectionConjecture.Inputs.AbelianZP,
              `SectionConjecture.Inputs.OpenAI,
              `OAI.NumberTheory.ShaAV.Statement.AbVar,
              `SectionConjecture.Statement] do
    let file ← findOLean mod
    -- The public part of a Lean module elides proof values. Read
    -- its private declarations in the same order as the importer.
    let paths := if mod == `OAI.NumberTheory.ShaAV.Statement.AbVar then
        #[file, file.addExtension "server", file.addExtension "private"]
      else #[file]
    let some (data, _) := (← readModuleDataParts paths).back?
      | throw <| IO.userError s!"missing module parts for {mod}"
    for ci in data.constants do
      if ds.contains ci.name then
        throw <| IO.userError s!"duplicate source name {ci.name}"
      ds := ds.insert ci.name ci
  return ds

private def checkSource (suffix src : Table) (lock : String) (joint : Bool) : M Unit := do
  let some (.thmInfo old) := src[`SectionConjecture.section_conjecture]?
    | throw <| IO.userError "missing source statement"
  let some (.thmInfo linked) := suffix[`GlnComparison.sectionConjectureFor]?
    | throw <| IO.userError "missing target statement"
  let .forallE _ premise goal _ ← removeMData old.type
    | throw <| IO.userError "unexpected source type"
  unless premise == mkConst `SectionConjecture.OpenAIInputs && !goal.hasLooseBVars &&
      old.levelParams.isEmpty && linked.levelParams.isEmpty && linked.type == goal do
    throw <| IO.userError "the exported goal differs from the source"
  IO.println "Matched the compiled AnabLab theorem after removing its OpenAIInputs binder"
  let some (.thmInfo result) := suffix[`SectionConjecture.section_conjecture]?
    | throw <| IO.userError "missing restored theorem"
  let some (.thmInfo rest) := suffix[`GlnShared.restore]?
    | throw <| IO.userError "missing restoration proof"
  let expected ← removeMData old.type
  let rows ← IO.FS.lines lock
  unless rows.contains s!"{old.name} {(hash old.type).toNat}" &&
      result.type == expected && result.levelParams.isEmpty &&
      result.type == mkForall `oai .default premise goal && !expected.hasLooseBVars do
    throw <| IO.userError "restored statement mismatch"
  unless rest.type == mkForall `proved .default goal expected && rest.levelParams.isEmpty &&
      rest.value == mkLambda `proved .default goal
        (mkLambda `oai .default premise (mkBVar 1)) do
    throw <| IO.userError "unexpected restoration proof"
  let f := mkConst `GlnComparison.ofLocalToGlobal
  let a := mkConst `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.localToGlobal
  unless linked.value == mkApp f a &&
      result.value == mkApp (mkConst rest.name) (mkConst linked.name) do
    throw <| IO.userError "unexpected final applications"
  IO.println "Matched both applications, the unused binder and the compiled frozen theorem"
  if joint then
    let some (.thmInfo cut) := suffix[`GlnShared.fromLaw]?
      | throw <| IO.userError "missing joint proof"
    let some (.thmInfo imp) := suffix[`GlnComparison.ofLocalToGlobal]?
      | throw <| IO.userError "missing implication"
    let law := mkConst `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal
    unless cut.type == mkForall `law .default law expected && cut.levelParams.isEmpty &&
        imp.type == mkForall `law .default law goal && imp.levelParams.isEmpty do
      throw <| IO.userError "unexpected law or target"
    let .lam _ domain (.letE _ mid rhs body false) _ := cut.value
      | throw <| IO.userError "missing intermediate binding"
    unless domain == law && mid == goal && rhs == mkApp f (mkBVar 0) &&
        body == mkApp (mkConst rest.name) (mkBVar 0) && !cut.value.hasLooseBVars do
      throw <| IO.userError "unexpected joint proof"
    unless rhs.instantiate1 a == linked.value &&
        body.instantiate1 (mkConst linked.name) == result.value do
      throw <| IO.userError "joint proof does not specialize to the two original applications"
    IO.println "Substitution in the joint proof recovered both closed application bodies"
  let mut todo := expected.getUsedConstants.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if (`GlnComparison).isPrefixOf n || (`AnabProof).isPrefixOf n then
      throw <| IO.userError s!"unexpected comparison dependency {n}"
    unless (`SectionConjecture).isPrefixOf n || (`SAV).isPrefixOf n do continue
    seen := seen.insert n
    let some a := src[n]? | throw <| IO.userError s!"unresolved AnabLab name {n}"
    let some b := suffix[n]? | throw <| IO.userError s!"missing exported name {n}"
    unless a.levelParams == b.levelParams && (← removeMData a.type) == b.type do
      throw <| IO.userError s!"type mismatch at {n}"
    todo := a.type.getUsedConstants.toList ++ todo
    match a, b with
    | .defnInfo c, .defnInfo d =>
      unless (← removeMData c.value) == d.value && c.all == d.all &&
          c.safety == d.safety && c.hints == d.hints do
        throw <| IO.userError s!"definition mismatch at {n}"
      todo := c.value.getUsedConstants.toList ++ todo
    | .inductInfo c, .inductInfo d =>
      unless c.ctors == d.ctors && c.all == d.all && c.numParams == d.numParams &&
          c.numIndices == d.numIndices && c.isRec == d.isRec &&
          c.isUnsafe == d.isUnsafe && c.isReflexive == d.isReflexive do
        throw <| IO.userError s!"inductive mismatch at {n}"
      todo := c.all ++ c.ctors ++ todo
    | .ctorInfo c, .ctorInfo d =>
      unless c.induct == d.induct && c.cidx == d.cidx &&
          c.numParams == d.numParams && c.numFields == d.numFields &&
          c.isUnsafe == d.isUnsafe do
        throw <| IO.userError s!"constructor mismatch at {n}"
      todo := c.induct :: todo
    | .recInfo c, .recInfo d =>
      unless c == d do throw <| IO.userError s!"recursor mismatch at {n}"
      for r in c.rules do
        todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throw <| IO.userError s!"unsupported or changed declaration at {n}"
  IO.println s!"Directly compared {seen.toList.length} project declarations including constructors"

private def readExport (path : String) : IO Table := do
  let f ← IO.FS.Handle.mk path .read
  let env ← Export.parseStream (.ofHandle f)
  unless env.constOrder.size == env.constMap.size do
    throw <| IO.userError "export contains duplicate declarations"
  return env.constMap

def run (args : List String) : IO Unit := do
  let (path, lock, joint) ← match args with
    | [p, l] => pure (p, l, false)
    | [p, l, "--joint"] => pure (p, l, true)
    | _ => throw <| IO.userError "expected sparse.ndjson and interfaces.lock [--joint]"
  let ds ← readExport path
  let table ← readSource
  M.run (← mkEmptyEnvironment) (checkSource ds table lock joint)

end ExactComparison

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  ExactComparison.run args
