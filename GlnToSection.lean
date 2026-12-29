import GlnTransport
import AnabelianGeometry.SectionConjecture.Statement.Main

/-!
# Specialization to the proof in constantterm/gln

The proof of `globalFixedPlace` adapts the intermediate field-form argument
in AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean at
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0). It stops before the
punctured-curve and scheme comparisons. The final theorem uses AnabLab's
original notions of genus, section and rational point.
-/

set_option autoImplicit false

namespace GlnComparison

open SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
  (section_riemannExistence section_hom localToGlobal)

/-- The global function-field statement assembled by the solution. -/
theorem globalFixedPlace : FieldForm := by
  have rr := RiemannRochCurve.rr RiemannRochCurve.lib
  have canon := RiemannRochCurve.canon RiemannRochCurve.lib
  exact fieldForm_of_ae rr canon section_riemannExistence section_hom
    (pAe_of_goodReductionForm rr MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm)
    (lawAe_of_localToGlobal localToGlobal completion_decomposition_inertia)

/-- Grothendieck's section conjecture for the number fields and curves of
the AnabLab statement, using the external proof. -/
theorem sectionConjectureFor (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  direct_of_fieldForm globalFixedPlace K F hF hg

/-- The restricted local application of the same comparison. -/
theorem goodReduction (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Field F] [Algebra K F]
    (hp : 5 ≤ p) (hgood : MainClauses.AnabelianReciprocity.PadicSection.HasGoodReduction p K F)
    (hF : SectionConjecture.IsCurveFunctionField K F) (hg : 2 ≤ SectionConjecture.genus K F) :
    SectionConjecture.SectionConjectureFor K F :=
  direct_of_goodReductionForm MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm
    p K F hp hgood hF hg

end GlnComparison

#print axioms GlnComparison.goodReduction
#print axioms GlnComparison.globalFixedPlace
#print axioms GlnComparison.sectionConjectureFor
