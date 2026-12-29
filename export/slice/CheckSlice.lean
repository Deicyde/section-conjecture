import Lean
import Export.Parse

/-!
# Check the two reduced applications against the closed linked result

Read the supplemental records only. The separate kernel replay on the
selected solution verifies the proofs that supply their arguments.
-/

set_option autoImplicit false
open Lean

namespace SliceCheck

private abbrev table := Std.HashMap Name ConstantInfo

private def thm (d : table) (n : Name) : IO TheoremVal := do
  let some (.thmInfo v) := d[n]? | throw <| IO.userError s!"missing theorem {n}"
  unless v.name == n && v.levelParams.isEmpty && v.all == [n] do
    throw <| IO.userError s!"unexpected header {n}"
  return v

private def hypothesis (v : TheoremVal) (n : Name) (goal arg : Expr) : IO Expr := do
  let .forallE _ t r _ := v.type | throw <| IO.userError "missing domain"
  let .lam _ u b _ := v.value | throw <| IO.userError "missing lambda"
  unless t == mkConst n && t == u && r == goal && !r.hasLooseBVars do
    throw <| IO.userError s!"unexpected goal at {v.name}"
  return b.instantiate1 arg

def check (path : String) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let env ← Export.parseStream (.ofHandle f)
  let d := env.constMap
  unless env.constOrder.size == d.size do
    throw <| IO.userError "duplicate declaration"
  let goal ← thm d `GlnComparison.sectionConjectureFor
  let fix ← thm d `GlnComparison.globalFixedPlace
  let good ← thm d `GlnComparison.goodReduction
  let ae ← thm d `GlnComparison.almostAllPlaces
  let punctured ← thm d `GlnComparison.ofOncePunctured
  let viaLaw ← thm d `GlnComparison.ofLocalToGlobal
  let field := `SectionsAndComplements.FunctionField₂.fieldForm_of_ae
  let goodProof := `MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm
  let law := `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.localToGlobal
  let lawType := `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal
  let onceType := `SectionsAndComplements.FunctionField₂.OncePuncturedCaseAlmostEverywhere
  let lawAe := `SectionsAndComplements.FunctionField₂.lawAe_of_localToGlobal
  let dcomp := `SectionsAndComplements.FunctionField₂.completion_decomposition_inertia
  let args := fix.value.getAppArgs
  unless fix.value.getAppFn == mkConst field && args.size == 6 &&
      args[5]! == mkApp2 (mkConst lawAe) (mkConst law) (mkConst dcomp) do
    throw <| IO.userError "unexpected proof of the field statement"
  unless ae.type == mkConst `SectionsAndComplements.FunctionField₂.PAe &&
      ae.value == args[4]! && ae.value.getAppArgs.size == 2 &&
      ae.value.getAppArgs[1]! == mkConst goodProof &&
      good.value == mkApp (mkConst `GlnComparison.portable_local) (mkConst goodProof) do
    throw <| IO.userError "local inputs differ"
  unless goal.value == mkApp (mkConst `GlnComparison.portable_global) (mkConst fix.name) do
    throw <| IO.userError "unexpected closed term"
  let closed := mkApp (mkConst `GlnComparison.portable_global) fix.value
  unless (← hypothesis punctured onceType goal.type args[5]!) == closed do
    throw <| IO.userError "could not recover closed term from the once-punctured case"
  unless (← hypothesis viaLaw lawType goal.type (mkConst law)) == closed do
    throw <| IO.userError "could not recover closed term from local-to-global"
  IO.println "Both specializations recover the linked global type and proof (fixed-place argument inlined)"
  IO.println "The almost-everywhere step uses the same good-reduction proof as the local application"

end SliceCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected augmented sparse suffix"
  SliceCheck.check path
