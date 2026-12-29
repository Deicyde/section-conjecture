import Lean
import Lean.Replay
import Export
import Export.Parse

/-!
# Conditional kernel readback of the actual linked suffix

Use prepare_tail.py to supply the missing name records. The suffix keeps
its original sparse indices. Replay the fragment over the gln statements,
then check the three new applications under universally quantified
signatures. No external result is added to the environment as an axiom.
This is a check of the applications relative to the indicated interfaces.
It does not replay the proofs of those interfaces from the MIT export.
-/

set_option autoImplicit false
open Lean

deriving instance BEq for Lean.InductiveVal
namespace Tail

private def field := `SectionsAndComplements.FunctionField₂.FieldForm
private def good := `MainClauses.AnabelianReciprocity.PadicSection.GoodReductionForm
private def localResult := `MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm
private def fixed := `GlnComparison.globalFixedPlace
private def globalGoal := `GlnComparison.sectionConjectureFor
private def localGoal := `GlnComparison.goodReduction

private abbrev Context := List (Name × Expr)
private abbrev Decls := Std.HashMap Name ConstantInfo

private def arrow (n : Name) (t : Expr) : Expr :=
  mkForall .anonymous .default (mkConst n) t

/-- The hypotheses of the derivation in OpenCurves/Main.lean. FieldForm
and GoodReductionForm use their real definitions. All other intermediate
propositions can be arbitrary for this check of the proof applications. -/
private def signatures : Context :=
  let H := `SectionsAndComplements.FunctionField₂.RiemannRochCurve.RiemannRochHypotheses
  let R := `SectionsAndComplements.FunctionField₂.RiemannRochStatement
  let C := `SectionsAndComplements.FunctionField₂.Canon
  let E := `SectionsAndComplements.FunctionField₂.RiemannExistenceStatement
  let M := `SectionsAndComplements.FunctionField₂.MochizukiHomTheorem
  let T := `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal
  let D := `SectionsAndComplements.FunctionField₂.D
  let P := `SectionsAndComplements.FunctionField₂.PAe
  let O := `SectionsAndComplements.FunctionField₂.OncePuncturedCaseAlmostEverywhere
  [H, R, C, E, M, T, D, P, O].map (fun n => (n, mkSort .zero)) ++
    [(`SectionsAndComplements.FunctionField₂.RiemannRochCurve.lib, mkConst H),
     (`SectionsAndComplements.FunctionField₂.RiemannRochCurve.rr, arrow H (mkConst R)),
     (`SectionsAndComplements.FunctionField₂.RiemannRochCurve.canon, arrow H (mkConst C)),
     (`MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.section_riemannExistence, mkConst E),
     (`MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.section_hom, mkConst M),
     (localResult, mkConst good),
     (`MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.localToGlobal, mkConst T),
     (`SectionsAndComplements.FunctionField₂.completion_decomposition_inertia, mkConst D),
     (`SectionsAndComplements.FunctionField₂.pAe_of_goodReductionForm,
       arrow R (arrow good (mkConst P))),
     (`SectionsAndComplements.FunctionField₂.lawAe_of_localToGlobal,
       arrow T (arrow D (mkConst O))),
     (`SectionsAndComplements.FunctionField₂.fieldForm_of_ae,
       [R, C, E, M, P, O].foldr arrow (mkConst field))]

private def toVariables (ctx : Context) (e : Expr) : Expr :=
  e.replace fun
  | .const n [] => if ctx.any (·.1 == n) then some (mkFVar ⟨n⟩) else none
  | _ => none

/-- Recover exactly the input type and term by undoing the added binders.
These checks use constants as syntax. The kernel will only see the closed
declarations with binders. -/
private def checkRoundTrip (ctx : Context) (t v : Expr) (th : TheoremVal) : IO Unit := do
  let mut a := th.type
  let mut b := th.value
  for (name, ty) in ctx do
    unless a.isForall && b.isLambda && a.bindingDomain! == ty && b.bindingDomain! == ty do
      throw <| IO.userError s!"wrong interface binder for {name}"
    a := a.bindingBody!.instantiate1 (mkConst name)
    b := b.bindingBody!.instantiate1 (mkConst name)
  unless a == t && b == v do
    throw <| IO.userError s!"failed to recover {th.name}"

private def close (ctx : Context) (n : Name) (t v : Expr) : IO TheoremVal := do
  let mut a := t
  let mut b := toVariables ctx v
  for (key, ty) in ctx.reverse do
    let x := mkFVar ⟨key⟩
    let domain := toVariables ctx ty
    a := mkForall key .default domain (a.abstract #[x])
    b := mkLambda key .default domain (b.abstract #[x])
  if a.hasFVar || b.hasFVar || a.hasLooseBVars || b.hasLooseBVars then
    throw <| IO.userError s!"open expression at {n}"
  let name := `CheckedBoundary ++ n
  let th : TheoremVal := {name, levelParams := [], type := a, value := b, all := [name]}
  checkRoundTrip ctx t v th
  return th

/-- The expected result comes from the independently imported PackedCheck
module. The first binder must have the stated type and be nondependent. -/
private def conclusion (src : Kernel.Environment) (implication domain : Name) : IO Expr := do
  let some (.thmInfo th) := src.find? implication
    | throw <| IO.userError s!"missing implication {implication}"
  let .forallE _ d t _ := th.type
    | throw <| IO.userError s!"unexpected implication type for {implication}"
  unless th.levelParams.isEmpty && d == mkConst domain && !t.hasLooseBVars do
    throw <| IO.userError s!"wrong or dependent premise for {implication}"
  return t

private def readTheorem (decls : Decls) (n : Name) (expected : Expr) : IO TheoremVal := do
  let some (.thmInfo th) := decls[n]?
    | throw <| IO.userError s!"missing theorem {n}"
  unless th.name == n && th.all == [n] && th.levelParams.isEmpty && th.type == expected do
    throw <| IO.userError s!"unexpected statement for {n}"
  return th

private def checkApps (decls : Decls) (src checked : Kernel.Environment) :
    IO (Kernel.Environment × List Name) := do
  let fixedTh ← readTheorem decls fixed (mkConst field)
  let g ← readTheorem decls globalGoal (← conclusion src `GlnComparison.portable_global field)
  let l ← readTheorem decls localGoal (← conclusion src `GlnComparison.portable_local good)
  unless g.value == mkApp (mkConst `GlnComparison.portable_global) (mkConst fixed) &&
      l.value == mkApp (mkConst `GlnComparison.portable_local) (mkConst localResult) do
    throw <| IO.userError "specialization is not an application to the expected theorem"
  -- Inline the first exported proof at its one use, so its assumptions
  -- remain explicit and the global conclusion needs no extra assumption.
  let inlined := g.value.replace fun e => if e == mkConst fixed then some fixedTh.value else none
  let globalCtx := signatures
  let localCtx := [(localResult, mkConst good)]
  for (n, _) in globalCtx do
    if (checked.find? n).isSome then
      throw <| IO.userError s!"unexpected interface declaration in the statement base: {n}"
  let checks := [(← close globalCtx fixed fixedTh.type fixedTh.value, globalCtx.length),
                 (← close globalCtx globalGoal g.type inlined, globalCtx.length),
                 (← close localCtx localGoal l.type l.value, localCtx.length)]
  let mut current := checked
  for (th, count) in checks do
    if (checked.find? th.name).isSome then
      throw <| IO.userError s!"duplicate conditional theorem {th.name}"
    let env ← current.replay (({} : Decls).insert th.name (.thmInfo th))
    let some (.thmInfo result) := env.find? th.name
      | throw <| IO.userError s!"kernel did not add {th.name}"
    unless result.type == th.type && result.value == th.value do
      throw <| IO.userError s!"kernel readback mismatch at {th.name}"
    current := env
    IO.eprintln s!"Kernel checked {th.name} with {count} explicit interface binders"

  return (current, checks.map fun x => x.1.name)

/-- The statement imports include some Mathlib constants which are new
to the MIT export. Check those bodies too, in the kernel, under uniformly
fresh names. Keep every reference internal to this group internal. -/
private def replayOverlap (base : Kernel.Environment) (overlap : Decls) : IO Unit := do
  let qualify (n : Name) := if overlap.contains n then `CheckedOverlap ++ n else n
  let rename (e : Expr) := e.replace fun
    | .const n us => if overlap.contains n then some (.const (qualify n) us) else none
    | _ => none
  let mut extra : Decls := {}
  for (n, ci) in overlap do
    let new := qualify n
    unless (base.find? new).isNone && !extra.contains new do
      throw <| IO.userError s!"name already present: {new}"
    let c : ConstantVal := { ci.toConstantVal with name := new, type := rename ci.type }
    let renamed : ConstantInfo ← match ci with
      | .defnInfo v =>
        pure (ConstantInfo.defnInfo { v with toConstantVal := c, value := rename v.value, all := v.all.map qualify })
      | .thmInfo v =>
        pure (ConstantInfo.thmInfo { v with toConstantVal := c, value := rename v.value, all := v.all.map qualify })
      | _ => throw <| IO.userError s!"overlap must consist of definitions and theorems: {n}"
    extra := extra.insert new renamed
  let env ← base.replay extra
  for (n, ci) in extra do
    let some c := env.find? n | throw <| IO.userError s!"overlap not checked: {n}"
    unless c.type == ci.type && c.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
      throw <| IO.userError s!"overlap readback mismatch: {n}"
  IO.println s!"Replayed {extra.size} pre-existing Mathlib bodies with fresh names"
  (← IO.getStdout).flush

def check (path : String) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let suffix ← Export.parseStream (.ofHandle f)
  let decls := suffix.constMap
  let fragment := ((decls.erase fixed).erase globalGoal).erase localGoal
  let (base, src) ← withImporting do
    let shared : Array Import := #[{module := `AnabelianGeometry.PadicSection.Statement}]
    let extra : Array Import := #[{module := `PackedCheck}]
    let (_, commonState) ← (importModulesCore shared).run
    let base ← finalizeImport commonState shared {} 0 false false
    let (_, fullState) ← (importModulesCore extra).run commonState
    let src ← finalizeImport fullState extra {} 0 false false
    pure (base.setMainModule `CheckedSuffix, src)
  M.run src do
    for (n, ci) in fragment do
      let some source := src.toKernelEnv.find? n
        | throw <| IO.userError s!"unexpected declaration {n}"
      let expected ← removeMData source.type
      unless source.levelParams == ci.levelParams && expected == ci.type do
        throw <| IO.userError s!"type mismatch at {n}"
      let value ← (source.value? (allowOpaque := true)).mapM removeMData
      unless value == ci.value? (allowOpaque := true) do
        throw <| IO.userError s!"body mismatch at {n}"
      modify (fun st => { st with noMDataExprs := {} })
  let mut fresh : Decls := {}
  let mut overlap : Decls := {}
  for (n, ci) in fragment do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then
      throw <| IO.userError s!"disallowed dependency {n}"
    if let some prior := base.toKernelEnv.find? n then
      if [`AnabProof, `GlnComparison, `SectionConjecture].any (·.isPrefixOf n) then
        throw <| IO.userError s!"unexpected duplicate {n}"
      unless prior.type == ci.type && prior.levelParams == ci.levelParams do
        throw <| IO.userError s!"shared declaration changed {n}"
      overlap := overlap.insert n ci
    else
      fresh := fresh.insert n ci
  IO.println s!"Compared {fragment.size} suffix declarations to source, replaying {fresh.size}"
  (← IO.getStdout).flush
  replayOverlap base.toKernelEnv overlap
  let checked ← base.toKernelEnv.replay fresh
  let _ ← checkApps decls src.toKernelEnv checked
  IO.println "Conditional readback complete. The external proof bodies were not replayed."

/-- Re-export the applications with explicit interface binders and their
complete local proof dependencies. Run this after the full suffix comparison.
The output is a self-contained, conditional theorem for a second checker. -/
def exportApplications (path : String) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let suffix ← Export.parseStream (.ofHandle f)
  let env ← importModules #[{module := `PackedCheck}] {}
  let src := (env.setMainModule `BoundApplications).toKernelEnv
  let (checked, names) ← checkApps suffix.constMap src src
  -- Lean's exporter uses elaborator lookup, which only sees imported
  -- constants and declarations reported through the usual elaborator API.
  -- Re-add exactly these kernel-checked theorems with checks enabled.
  let mut combined := env.setMainModule `BoundApplications
  for n in names do
    let some (.thmInfo th) := checked.find? n
      | throw <| IO.userError s!"missing kernel theorem {n}"
    let .ok next := combined.addDeclCore 400000000 1024 (.thmDecl th) none
      | throw <| IO.userError s!"kernel did not recheck {n}"
    let some (.thmInfo result) := next.find? n
      | throw <| IO.userError s!"not visible for export: {n}"
    unless result.type == th.type && result.value == th.value do
      throw <| IO.userError s!"export readback changed at {n}"
    combined := next
  IO.eprintln "Exporting the conditional applications and their dependencies"
  M.run combined do
    initState combined
    dumpMetadata
    for n in names do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant n

/-- Compare the two serialized files directly. Replacing interface binders
by their source names must recover all three closed applications. The
unqualified fragment must be present identically in both exports. -/
def compareApplications (suffixPath appsPath : String) : IO Unit := do
  let read : String → IO Decls := fun (path : String) => do
    let f ← IO.FS.Handle.mk path .read
    let ds ← Export.parseStream (.ofHandle f)
    unless ds.constOrder.size == ds.constMap.size do
      throw <| IO.userError s!"duplicate declaration in {path}"
    pure ds.constMap
  let ds ← read suffixPath
  let apps ← read appsPath
  let some (.thmInfo fixedTh) := ds[fixed]?
    | throw <| IO.userError "missing intermediate theorem"
  let mut count := 0
  for (n, ci) in ds do
    if [fixed, globalGoal, localGoal].contains n then
      let some (.thmInfo proof) := apps[`CheckedBoundary ++ n]?
        | throw <| IO.userError s!"missing conditional proof {n}"
      let .thmInfo direct := ci | throw <| IO.userError s!"expected a theorem {n}"
      unless proof.levelParams.isEmpty && direct.levelParams.isEmpty do
        throw <| IO.userError s!"unexpected universe parameters at {n}"
      let ctx := if n == localGoal then [(localResult, mkConst good)] else signatures
      let v := direct.value.replace fun e =>
        if n == globalGoal && e == mkConst fixed then some fixedTh.value else none
      checkRoundTrip ctx direct.type v proof
      IO.println s!"Recovered the linked type and proof of {n} from the conditional export"
    else
      let some c := apps[n]? | throw <| IO.userError s!"missing fragment declaration {n}"
      let same : Bool := match ci, c with
        | .defnInfo a, .defnInfo b => a == b
        | .thmInfo a, .thmInfo b => a == b
        | .opaqueInfo a, .opaqueInfo b => a == b
        | .inductInfo a, .inductInfo b => a == b
        | .ctorInfo a, .ctorInfo b => a == b
        | .recInfo a, .recInfo b => a == b
        | _, _ => false
      unless same do throw <| IO.userError s!"fragment declaration mismatch at {n}"
      count := count + 1
  unless ds.size == count + 3 && count == 2265 do
    throw <| IO.userError "unexpected fragment size"
  IO.println s!"Matched {count} transferred declarations across both exports"

end Tail

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | [path] => Tail.check path
  | ["--export", path] => Tail.exportApplications path
  | ["--compare", path, apps] => Tail.compareApplications path apps
  | _ => throw <| IO.userError "expected [--export] sparse.ndjson or --compare sparse.ndjson applications.ndjson"
