import SectionConjecture.Inputs.OpenAI

/-!
# Recover the frozen binder using AnabLab's original definitions

This module imports neither solution. Its domain is the unconditional
number-field conclusion, and its codomain is the exact frozen statement.
The compiled comparison and the consumer must agree on the declarations
of the curve, sections, genus and points.
-/

set_option autoImplicit false

namespace GlnShared
open SectionConjecture

theorem restore
    (proved : ∀ (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
      (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F), SectionConjectureFor K F) :
    ∀ (oai : OpenAIInputs) (K : Type) [Field K] [NumberField K]
      (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
      (hg : 2 ≤ genus K F), SectionConjectureFor K F :=
  fun _ => proved

end GlnShared

#print axioms GlnShared.restore
