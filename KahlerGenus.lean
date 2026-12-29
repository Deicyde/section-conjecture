import SectionConjecture.PartI.LogDifferential
import SectionConjecture.Curves.GenusComparison
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Comparing the divisor genus with the rank of regular Kähler differentials

Work over the given characteristic-zero field, including at non-rational
places. The coefficient of dx in a local uniformizer is its order as a
Weil differential. Consequently multiplication by dx maps the canonical
Riemann–Roch space injectively into any space containing the locally
regular differentials. Only the lower bound on rank is needed.
-/

set_option autoImplicit false

noncomputable section

namespace GlnComparison

open TauCeti KaehlerDifferential AlgebraicGeometry
open SectionConjecture.LogDifferential
open scoped IntermediateField

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- The different exponent of the parameter map is zero at a simple zero.
This is the characteristic-zero version of the calculation in
`SectionConjecture.PartI.JetSchemes.Orders`. -/
theorem order_dt (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    (P : Place k F) (h : P.ord t = 1) :
    (divisorD hF hex ht).coeff P = 0 := by
  let _ := ratFuncAlgebraOfTranscendental ht
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental ht
  let _ := isFunctionField_iff_functionField.mp hF
  let _ := isSeparable_ratFuncAlgebraOfTranscendental ht
  have hX : algebraMap (RatFunc k) F RatFunc.X = t := algebraMap_ratFuncAlgebraOfTranscendental_X ht
  have he := natAbs_ord_eq_ramificationIdx P (by rw [hX, h]; decide)
  rw [hX, h] at he
  have he' : Place.ramificationIdx (RatFunc k) P = 1 := he.symm
  have hd := (Place.ramificationIdx_eq_differentExponent_add_one_iff k (RatFunc k) P).mpr
    (Place.isTame_of_charZero k (RatFunc k) P)
  rw [coeff_divisorD hF hex ht P, h, sup_eq_right.mpr (by decide : (-1 : ℤ) ≤ 0)]
  omega

/-- Compute the canonical coefficient in a uniformizer. The comparison
uses the chain rule for the same separating elements on both sides. -/
theorem order_dx (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x t : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F]
    (P : Place k F) (h : P.ord t = 1) :
    (divisorD hF hex hx).coeff P = P.ord (derivativeOfSeparating ht x) := by
  have hn : derivativeOfSeparating ht x ≠ 0 := by
    intro hz
    have hdx := derivativeOfSeparating_smul_D ht x
    rw [hz, zero_smul] at hdx
    exact D_ne_zero_of_separating hx hdx.symm
  have hc := congrArg Subtype.val
    (SectionConjecture.Standard.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul
      hF hex ht hx)
  rw [coe_weilDifferentialSpaceModule_smul] at hc
  have hω : ((weilDifferentialOfSeparating hF ht : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) ≠ 0 := by
    simpa using weilDifferentialOfSeparating_ne_zero hF ht
  have hd : divisorD hF hex hx =
      Divisor.principal hF (Units.mk0 _ hn) + divisorD hF hex ht := by
    rw [divisorD, weilDifferentialDivisor_congr hF hex hc _ _
      (repartitionDualMul_mem_weilDifferentialSpace hF ((Units.mk0 _ hn : Fˣ) : F)
        (weilDifferentialOfSeparating hF ht).2)
      (repartitionDualMul_ne_zero hF hn hω)]
    exact weilDifferentialDivisor_repartitionDualMul hF hex (weilDifferentialOfSeparating hF ht).2
      hω (Units.mk0 _ hn)
  rw [hd, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0,
    order_dt hF hex ht P h, add_zero]

/-- A section of the canonical divisor gives a regular differential at
every horizontal valuation. One local generator suffices at each place. -/
theorem local_generator (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    {z : F} (hz : z ∈ riemannRochSpace (divisorD hF hex hx))
    (W : ValuationSubring F) (hne : W ≠ ⊤) (hc : ∀ a : k, algebraMap k F a ∈ W) :
    ∃ a ∈ W, ∃ b ∈ W, z • D k F x = a • D k F b := by
  by_cases hz0 : z = 0
  · exact ⟨0, W.zero_mem, x - x, by simp, by simp [hz0]⟩
  obtain ⟨P, hP, -⟩ := Place.existsUnique_integers_eq hF hc hne
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have ht' : Transcendental k t := P.transcendental_of_ord_ne_zero (by rw [ht]; decide)
  let _ := hF.finiteDimensional_adjoin ht'
  have hn : derivativeOfSeparating ht' x ≠ 0 := by
    intro he
    have hdx := derivativeOfSeparating_smul_D ht' x
    rw [he, zero_smul] at hdx
    exact D_ne_zero_of_separating hx hdx.symm
  refine ⟨z * derivativeOfSeparating ht' x, ?_, t, ?_, ?_⟩
  · have h := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz P
    rw [order_dx hF hex hx ht' P ht] at h
    rw [← hP, P.mem_integers_iff_ord_nonneg, P.ord_mul hz0 hn]
    omega
  · rw [← hP, P.mem_integers_iff_ord_nonneg, ht]
    decide
  · rw [mul_smul, derivativeOfSeparating_smul_D]

/-- The divisor genus bounds from below the rank of any space containing
all the locally regular differentials. There is no extension of constants. -/
theorem genus_le_rank (h : SectionConjecture.IsCurveFunctionField k F)
    (S : Submodule k Ω[F⁄k])
    (regular : ∀ ω : Ω[F⁄k], (∀ W : ValuationSubring F, W ≠ ⊤ →
      (∀ a : k, algebraMap k F a ∈ W) → ∃ a ∈ W, ∃ b ∈ W, ω = a • D k F b) → ω ∈ S) :
    (SectionConjecture.genus k F : Cardinal) ≤ Module.rank k S := by
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp h.fg
  have hF : IsFunctionField k F := isFunctionField_iff_trdeg_eq_one.mpr h.trdeg_eq_one
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k F).injective,
      fun {x} hx => h.algClosed x hx.isAlgebraic⟩
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let _ := hF.finiteDimensional_adjoin hx
  let L := riemannRochSpace (divisorD hF hex hx)
  have : FiniteDimensional k L := finiteDimensional_riemannRochSpace hF _
  let f : L →ₗ[k] S := (L.subtype.smulRight (D k F x)).codRestrict S
    (fun z => regular _ (local_generator hF hex hx z.property))
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (smul_left_injective F (D_ne_zero_of_separating hx) (congrArg Subtype.val e))
  have hd : Module.finrank k L = SectionConjecture.genus k F := by
    rw [SectionConjecture.genus_eq_tauCeti]
    exact dim_weilDifferentialDivisor hF hex (weilDifferentialOfSeparating hF hx).2
      (by simpa using weilDifferentialOfSeparating_ne_zero hF hx)
  rw [← hd, Module.finrank_eq_rank]
  exact f.rank_le_of_injective hi

end GlnComparison

end
