import FixedValuationBridge
import AnabelianGeometry.PadicSection.Statement
import AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

/-!
# Interface check against gln's function-field and Riemann–Roch definitions

Each application assumes four explicit external results. The test instantiates the
comparison with the actual predicate for places, the actual fixed field,
the actual genus and the actual statements from the source checkout.
-/

set_option autoImplicit false

namespace GlnComparison

open SectionsAndComplements.FunctionField₂
open scoped IntermediateField
open Filter

private def horizontal (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (W : ValuationSubring L) : Prop := IsPlace K W

variable (riemannRoch : RiemannRochStatement)
    (dimension : ∀ {k L : Type} [Field k] [Field L] [Algebra k L],
      RiemannRochForCurve k L → ∀ {t : L} {g : ℕ}, Transcendental k t → genus k L = g →
        (∀ m, FiniteDimensional k (V k t m)) ∧
        ∀ᶠ m : ℕ in atTop, Module.finrank k (V k t m) + g = m * Module.finrank k⟮t⟯ L + 1)
    (upper : ∀ {K F k L : Type} [Field K] [Field F] [Field k] [Field L]
      [Algebra K F] [Algebra K k] [Algebra k L] [Algebra F L] [Algebra K L]
      [IsScalarTower K F L] [IsScalarTower K k L] [Algebra.IsSeparable K k],
      (∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) →
      IntermediateField.adjoin F (Set.range (algebraMap k L)) = ⊤ → genus k L ≤ genus K F)
include riemannRoch dimension upper

/-- A single curve in the signatures used by the external library. -/
theorem of_fixed_place (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    (fixed : IsCurve K F → 2 ≤ genus K F → Fixes K F)
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F := by
  refine SectionConjecture.Phase2.sectionConjecture_of_field_form hF hg
    (@SectionsAndComplements.FunctionField₂.genus) (@horizontal K _) ?_ ?_ ?_ ?_
  · intro L _ _ W
    change IsPlace K W ↔ _
    exact ⟨fun h ↦ ⟨h.ne, h.mem⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  · intro k L _ _ _ _ hfin hconst
    have rr := riemannRoch k L ⟨hfin, hconst⟩
    obtain ⟨g, he, _⟩ := rr.riemannRoch
    exact ⟨g, he, fun x hx ↦ (dimension rr hx he).2⟩
  · intro k L _ _ _ _ _ _ _ _ _ hconst htop
    exact upper hconst htop
  · exact fun hfin hconst hgen ↦ fixed ⟨hfin, hconst⟩ hgen

/-- The global application uses the field-form result before the scheme comparison. -/
theorem of_gln_results (globalFixedPlace : FieldForm)
    (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  of_fixed_place riemannRoch dimension upper K F (globalFixedPlace K F) hF hg

open MainClauses.AnabelianReciprocity.PadicSection

/-- The local application retains both the large-prime and the good-reduction hypotheses. -/
theorem of_good_reduction (localFixedPlace : GoodReductionForm)
    (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Field F] [Algebra K F]
    (hp : 5 ≤ p) (hgood : HasGoodReduction p K F)
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact of_fixed_place riemannRoch dimension upper K F
    (fun hc he ↦ localFixedPlace p K F hp hc he hgood) hF hg

#print axioms GlnComparison.of_fixed_place
#print axioms GlnComparison.of_gln_results
#print axioms GlnComparison.of_good_reduction

end GlnComparison
