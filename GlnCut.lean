import PackedCheck
import AnabelianGeometry.SectionConjecture.Statement.Main

/-!
# The application of local-to-global

Source counterpart of the two-part export in `export/cut`. The proof of
the implication uses the argument in constantterm/gln,
AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean, lines 6–12,
revision 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474 (Apache-2.0).
This file is an alternative to GlnToSection.lean. Compile them separately.
-/

set_option autoImplicit false

namespace GlnComparison

open SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
  (LocalToGlobal section_riemannExistence section_hom localToGlobal)

/-- The implication in the selected export. All arguments except the
local-to-global law come from the smaller dependency graph. -/
theorem ofLocalToGlobal :
    LocalToGlobal →
      ∀ (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F],
        SectionConjecture.IsCurveFunctionField K F → 2 ≤ SectionConjecture.genus K F →
          SectionConjecture.SectionConjectureFor K F :=
  fun law =>
    portable_global
      (fieldForm_of_ae (RiemannRochCurve.rr RiemannRochCurve.lib)
        (RiemannRochCurve.canon RiemannRochCurve.lib) section_riemannExistence section_hom
        (pAe_of_goodReductionForm (RiemannRochCurve.rr RiemannRochCurve.lib)
          MainClauses.AnabelianReciprocity.PadicSection.goodReductionForm)
        (lawAe_of_localToGlobal law completion_decomposition_inertia))

/-- Apply the implication to the proved gln law over number fields. -/
theorem sectionConjectureFor :
    ∀ (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F],
      SectionConjecture.IsCurveFunctionField K F → 2 ≤ SectionConjecture.genus K F →
        SectionConjecture.SectionConjectureFor K F :=
  ofLocalToGlobal localToGlobal

end GlnComparison

#print axioms GlnComparison.ofLocalToGlobal
#print axioms GlnComparison.sectionConjectureFor
