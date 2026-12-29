import GlnTransport

/-!
# Read back the transported theorems in the small environment

Both external theorems remain explicit hypotheses. Check the applications
in the original order of the fields and instances in AnabLab.
-/

set_option autoImplicit false

namespace GlnComparison

theorem portable_global (h : SectionsAndComplements.FunctionField₂.FieldForm)
    (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  direct_of_fieldForm h K F hF hg

open MainClauses.AnabelianReciprocity.PadicSection

theorem portable_local (h : GoodReductionForm)
    (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Field F] [Algebra K F]
    (hp : 5 ≤ p) (hgood : HasGoodReduction p K F)
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  direct_of_goodReductionForm h p K F hp hgood hF hg

end GlnComparison

#print axioms GlnComparison.portable_global
#print axioms GlnComparison.portable_local
