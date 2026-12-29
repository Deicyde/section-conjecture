import SectionConjecture.Inputs.OpenAI
import SharedConsumer
import SharedCut

/-!
# Consume the proved gln comparison

Compile only with a solution providing the closed theorem in SharedCut.
The original Statement module is deliberately absent. Its compiled type
is read separately for comparison by CheckShared.lean.
-/

set_option autoImplicit false

namespace SectionConjecture

theorem section_conjecture :
    ∀ (oai : OpenAIInputs) (K : Type) [Field K] [NumberField K]
      (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
      (hg : 2 ≤ genus K F), SectionConjectureFor K F :=
  GlnShared.restore GlnComparison.sectionConjectureFor

end SectionConjecture

#print axioms SectionConjecture.section_conjecture
