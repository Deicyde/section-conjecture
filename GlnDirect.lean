import FixedValuationBridge
import KahlerGenus
import AnabelianGeometry.PadicSection.Statement

/-!
# Transport from the function-field statement alone

The global and local applications each take one explicit theorem from
constantterm/gln. We compare genera over the original field and identify
the fixed fields before changing the description of the section.
-/

set_option autoImplicit false

namespace GlnComparison

open SectionsAndComplements.FunctionField₂

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A horizontal place is exactly a proper valuation subring containing K. -/
theorem place_iff (W : ValuationSubring F) :
    IsPlace K W ↔ W ≠ ⊤ ∧ ∀ a : K, algebraMap K F a ∈ W :=
  ⟨fun h => ⟨h.ne, h.mem⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The lower bound on the divisor genus implies the lower bound in the
function-field statement. This does not assume Riemann–Roch from gln. -/
theorem direct_genus [CharZero K] (hF : SectionConjecture.IsCurveFunctionField K F) :
    (SectionConjecture.genus K F : Cardinal) ≤ genus K F := by
  refine genus_le_rank hF (regular K F) ?_
  intro ω hω
  rw [regular]
  refine (Submodule.mem_iInf _).mpr fun W => (Submodule.mem_iInf _).mpr fun hw => ?_
  exact Submodule.subset_span (hω W hw.ne hw.mem)

/-- Equality of the two maximal everywhere unramified fields. -/
theorem direct_unramified [CharZero K] (hF : SectionConjecture.IsCurveFunctionField K F) :
    unr K F ∅ = IntermediateField.fixedField (SectionConjecture.inertiaKernel K F) := by
  rw [SectionConjecture.Phase2.fixedField_inertiaKernel_eq_horizontal hF]
  simp only [unr, Inertial, place_iff, Set.mem_empty_iff_false, not_false_eq_true, true_and]

/-- A single fixed-place result at this curve gives the full point-section
statement at the same curve. -/
theorem direct_of_fixes [CharZero K] (hF : SectionConjecture.IsCurveFunctionField K F)
    (fixed : Fixes K F) : SectionConjecture.SectionConjectureFor K F := by
  unfold Fixes FundamentalGroupOutside at fixed
  rw [direct_unramified hF] at fixed
  apply SectionConjecture.Phase2.sectionConjecture_of_fixes hF
  simpa only [place_iff] using fixed

/-- The number-field comparison needs only the function-field statement. -/
theorem direct_of_fieldForm (fieldForm : FieldForm)
    (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  direct_of_fixes hF (fieldForm K F ⟨hF.isFunctionField.exists_finite, hF.algClosed⟩
    (le_trans (by exact_mod_cast hg : (2 : Cardinal) ≤ SectionConjecture.genus K F)
      (direct_genus hF)))

open MainClauses.AnabelianReciprocity.PadicSection

/-- The local version keeps the large-prime and good-reduction hypotheses. -/
theorem direct_of_goodReductionForm (localForm : GoodReductionForm)
    (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Field F] [Algebra K F]
    (hp : 5 ≤ p) (hgood : HasGoodReduction p K F)
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact direct_of_fixes hF (localForm p K F hp ⟨hF.isFunctionField.exists_finite, hF.algClosed⟩
    (le_trans (by exact_mod_cast hg : (2 : Cardinal) ≤ SectionConjecture.genus K F)
      (direct_genus hF)) hgood)

end GlnComparison

#print axioms GlnComparison.place_iff
#print axioms GlnComparison.direct_genus
#print axioms GlnComparison.direct_unramified
#print axioms GlnComparison.direct_of_fixes
#print axioms GlnComparison.direct_of_fieldForm
#print axioms GlnComparison.direct_of_goodReductionForm
