import SectionConjecture.Phase2.HorizontalSection
import SectionConjecture.Phase2.LocalSection
import SectionConjecture.Phase2.CoverTransfer
import SectionConjecture.Standard.LocalInertia
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.PartI.PointSectionSurj

/-!
# Point sections from a unique invariant valuation

This file uses AnabLab's own imports. The final theorem
`sectionConjecture_of_field_form` takes three mathematical inputs and
a compatibility condition on the definition of a place. It constructs
the base change, compares the genera, transports the section and proves
the point-section statement. All external results are explicit hypotheses.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open scoped Pointwise

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

local notation "E" => IntermediateField.fixedField (inertiaKernel K F)

/-- A fixed valuation for each section suffices for both directions of the
section conjecture. The uniqueness hypothesis concerns the restriction to
the unramified field, so no uniqueness of prolongation to the closure is needed. -/
theorem sectionConjecture_of_fixed_valuation (hF : IsCurveFunctionField K F)
    (fixed : ∀ s : GaloisSection K F, ∃! w : ValuationSubring E,
      w ≠ ⊤ ∧ (∀ c : K, algebraMap F E (algebraMap K F c) ∈ w) ∧
        ∀ (g : GK K F) (σ : Gal(Ω F / F)), (σ : Pi1 K F) = s.toHom g →
          ∀ x y : E, σ (x : Ω F) = (y : Ω F) → (y ∈ w ↔ x ∈ w)) :
    SectionConjectureFor K F := by
  refine ⟨fun s ↦ ?_, fun _ hP ↦ exists_pointSection_of_charZero K F hP⟩
  obtain ⟨w, ⟨hne, hK, hfix⟩, uniq⟩ := fixed s
  obtain ⟨W, rfl⟩ := Standard.LocalInertia.exists_comap_eq (Λ := Ω F) w
  have hW : W ≠ ⊤ := by
    intro eq
    apply hne
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [ValuationSubring.mem_comap, eq]
    trivial
  have hc (c : K) : algebraMap K (Ω F) c ∈ W := by
    rw [IsScalarTower.algebraMap_apply K F (Ω F)]
    exact hK c
  have moves (σ : Gal(Ω F / F)) (x : Ω F) (hx : x ∈ E) : σ x ∈ E := by
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro τ hτ
    have hm : σ⁻¹ * τ * σ ∈ inertiaKernel K F := by
      simpa using (inferInstance : (inertiaKernel K F).Normal).conj_mem τ hτ σ⁻¹
    have he : σ.symm (τ (σ x)) = x := hx _ hm
    exact σ.symm_apply_eq.mp he
  have lifts := exists_decomposition_lift_of_fixedField_invariant s W fun g σ he x hx ↦
    hfix g σ he ⟨x, hx⟩ ⟨σ x, moves σ x hx⟩ rfl
  obtain ⟨P, hP, hover⟩ := exists_rational_place_of_surjective_decomposition hF W hW hc
    fun g ↦ by
      obtain ⟨σ, hσ, he⟩ := lifts g
      exact ⟨σ, hσ, s.isSection g σ he⟩
  refine ⟨P, ⟨hP, W, hover, lifts⟩, ?_⟩
  rintro Q ⟨_, V, hV, hs⟩
  have hEq : V.comap (algebraMap E (Ω F)) = W.comap (algebraMap E (Ω F)) := by
    refine uniq _ ⟨?_, ?_, ?_⟩
    · obtain ⟨z, hz0, hz⟩ := Q.exists_ord_one_ne_zero
      intro he
      have hin : algebraMap F E z⁻¹ ∈ V.comap (algebraMap E (Ω F)) := by
        rw [he]
        trivial
      rcases (hV z⁻¹).mp hin with h | h
      · exact inv_ne_zero hz0 h
      · rw [Q.ord_inv hz0, hz] at h
        omega
    · exact fun c ↦ (hV _).mpr (.inr (by rw [Q.ord_algebraMap]))
    · intro g σ he x y hxy
      obtain ⟨τ, hτ, ht⟩ := hs g
      have hm : τ⁻¹ * σ ∈ inertiaKernel K F := QuotientGroup.eq.mp (ht.trans he.symm)
      have h : τ.symm (σ (x : Ω F)) = (x : Ω F) :=
        (IntermediateField.mem_fixedField_iff _ _).mp x.property _ hm
      have hy : τ (x : Ω F) = (y : Ω F) := (τ.symm_apply_eq.mp h).symm.trans hxy
      have hst : τ • V = V := MulAction.mem_stabilizer_iff.mp hτ
      change (y : Ω F) ∈ V ↔ (x : Ω F) ∈ V
      rw [← hy]
      simpa only [hst, AlgEquiv.smul_def] using
        (ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (x := (x : Ω F)) (S := V))
  let := hF.isFunctionField
  apply (Place.equivWC K F).injective
  change Q.toWC = P.toWC
  apply WeilCurves.FunctionField.Place.ext
  exact SetLike.ext fun x ↦ (hV x).symm.trans
    ((SetLike.ext_iff.mp hEq (algebraMap F E x)).trans (hover x))

/-- Pass from the formulation using a chosen constants embedding and
automorphisms of the maximal unramified extension to AnabLab's quotient. -/
theorem sectionConjecture_of_fixes (hF : IsCurveFunctionField K F)
    (fixes : ∀ (ι : AlgebraicClosure K →ₐ[K] E)
      (t : Gal(AlgebraicClosure K / K) →ₜ* Gal(E / F)),
      (∀ g a, t g (ι a) = ι (g a)) →
        ∃! w : ValuationSubring E, (w ≠ ⊤ ∧ ∀ c : K, algebraMap K E c ∈ w) ∧
          ∀ g x, t g x ∈ w ↔ x ∈ w) :
    SectionConjectureFor K F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let H : ClosedSubgroup Gal(Ω F / F) :=
    ⟨inertiaKernel K F, Subgroup.isClosed_topologicalClosure _⟩
  let : H.Normal := inferInstanceAs (inertiaKernel K F).Normal
  let f : Pi1 K F ≃* Gal(E / F) := InfiniteGalois.normalAutEquivQuotient H
  have hfc : Continuous f :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr
      (InfiniteGalois.restrictNormalHom_continuous E)
  have hf (σ : Gal(Ω F / F)) (x : E) : (f (σ : Pi1 K F) x : Ω F) = σ x :=
    AlgEquiv.restrictNormal_commutes σ E x
  let e := IsAlgClosure.equiv K (AlgebraicClosure K) (Kbar K F)
  let b : Gal(AlgebraicClosure K / K) ≃* GK K F := AlgEquiv.autCongr e
  have hb : Continuous b := Standard.continuous_algEquiv_autCongr e
  have hm (x : Kbar K F) : (x : Ω F) ∈ E := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hr : res K F σ = 1 := inertiaKernel_le_ker_res hσ
    rw [← res_apply_coe, hr]
    rfl
  have hsub : Kbar K F ≤ IntermediateField.restrictScalars K E := fun x hx ↦ hm ⟨x, hx⟩
  let ι : AlgebraicClosure K →ₐ[K] E :=
    (IntermediateField.inclusion hsub).comp e.toAlgHom
  refine sectionConjecture_of_fixed_valuation hF fun s ↦ ?_
  let t : Gal(AlgebraicClosure K / K) →ₜ* Gal(E / F) :=
    ⟨f.toMonoidHom.comp (s.toHom.toMonoidHom.comp b.toMonoidHom),
      hfc.comp (s.toHom.continuous.comp hb)⟩
  have ht (g : Gal(AlgebraicClosure K / K)) (a : AlgebraicClosure K) :
      t g (ι a) = ι (g a) := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom (b g))
    apply Subtype.ext
    change (f (s.toHom (b g)) (ι a) : Ω F) = (e (g a) : Ω F)
    rw [← hσ, hf]
    change σ (e a : Ω F) = (e (g a) : Ω F)
    rw [← res_apply_coe, s.isSection _ _ hσ]
    change (e (g (e.symm (e a))) : Ω F) = _
    rw [e.symm_apply_apply]
  obtain ⟨w, ⟨⟨hw, hK⟩, htfix⟩, huniq⟩ := fixes ι t ht
  refine ⟨w, ⟨hw, fun c ↦ hK c, ?_⟩, ?_⟩
  · intro g σ he x y hxy
    obtain ⟨g', rfl⟩ := b.surjective g
    have hy : t g' x = y := by
      apply Subtype.ext
      change (f (s.toHom (b g')) x : Ω F) = (y : Ω F)
      rw [← he, hf]
      exact hxy
    rw [← hy]
    exact htfix _ _
  · rintro v ⟨hv, hc, hfix⟩
    refine huniq v ⟨⟨hv, fun c ↦ hc c⟩, fun g x ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom (b g))
    refine hfix _ σ hσ x (t g x) ?_
    change σ (x : Ω F) = (f (s.toHom (b g)) x : Ω F)
    rw [← hσ, hf]


end SectionConjecture.Phase2

/-!
# The unramified field using horizontal valuation rings

A nontrivial valuation ring of the algebraic closure containing the constants
restricts to a place. Testing inertia on all these rings gives the same fixed
field as the closed normal subgroup used to define the arithmetic fundamental group.
-/

namespace SectionConjecture.Phase2

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- Horizontal valuation rings of the closure are precisely the prolongations
of the normalized places of the function field. -/
theorem horizontal_iff_exists_liesOver (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) :
    (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ↔
      ∃ P : Place K F, LiesOver K F W P := by
  constructor
  · rintro ⟨hne, hK⟩
    let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
    have hproper : W.comap (algebraMap F (Ω F)) ≠ ⊤ := by
      intro ht
      apply hne
      refine Standard.LocalInertia.eq_top_of_algebraMap_mem (K := F) W fun x => ?_
      change x ∈ W.comap (algebraMap F (Ω F))
      rw [ht]
      exact ValuationSubring.mem_top _
    let Q : WeilCurves.FunctionField.Place K F :=
      ⟨W.comap (algebraMap F (Ω F)), hproper, fun c => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
        exact hK c⟩
    exact ⟨Place.ofWC Q, fun x => Q.mem_iff_ord_nonneg (f := x)⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun ht => P.toWC.ne_top (top_unique fun x _ => (hP x).mp ?_),
      algebraMap_mem_of_liesOver hP⟩
    rw [ht]
    exact ValuationSubring.mem_top _

/-- Read the generating inertia elements directly by their action on a
horizontal valuation ring and on its residue field. -/
theorem mem_inertiaSet_iff_horizontal (hF : IsCurveFunctionField K F)
    (σ : Gal(Ω F / F)) :
    σ ∈ inertiaSet K F ↔ ∃ W : ValuationSubring (Ω F),
      (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ∧
      ((∀ x, σ x ∈ W ↔ x ∈ W) ∧ ∀ x ∈ W, σ x - x ∈ W.nonunits) := by
  constructor
  · rintro ⟨W, P, hP, hσ⟩
    exact ⟨W, (horizontal_iff_exists_liesOver hF W).mpr ⟨P, hP⟩,
      (Standard.mem_inertiaIn_iff (W := W) (σ := σ)).mp hσ⟩
  · rintro ⟨W, hw, hσ⟩
    obtain ⟨P, hP⟩ := (horizontal_iff_exists_liesOver hF W).mp hw
    exact ⟨W, P, hP, (Standard.mem_inertiaIn_iff (W := W) (σ := σ)).mpr hσ⟩

/-- For the fixed field it suffices to generate an ordinary subgroup from
the inertia elements of all horizontal valuation rings. -/
theorem fixedField_inertiaKernel_eq_horizontal (hF : IsCurveFunctionField K F) :
    IntermediateField.fixedField (inertiaKernel K F) =
      IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
        ∃ W : ValuationSubring (Ω F),
          (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ∧
          ((∀ x, σ x ∈ W ↔ x ∈ W) ∧ ∀ x ∈ W, σ x - x ∈ W.nonunits)}) := by
  ext x
  rw [mem_fixedField_inertiaKernel_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx σ hσ
    have hle : Subgroup.closure (inertiaSet K F) ≤ MulAction.stabilizer Gal(Ω F / F) x :=
      (Subgroup.closure_le _).mpr fun τ hτ => MulAction.mem_stabilizer_iff.mpr (hx τ hτ)
    refine MulAction.mem_stabilizer_iff.mp (hle ?_)
    exact Subgroup.closure_mono (fun τ hτ => (mem_inertiaSet_iff_horizontal hF τ).mpr hτ) hσ
  · intro hx σ hσ
    exact hx σ (Subgroup.subset_closure ((mem_inertiaSet_iff_horizontal hF σ).mp hσ))

end SectionConjecture.Phase2

/-!
# Recovering the genus from two affine charts

Use a transcendental parameter and the two integrality conditions on its
standard charts. The eventual dimension formula determines the genus even
when the slope is given by a different description of the parameter degree.
-/

namespace SectionConjecture.ConstantExtension

open Filter
open scoped IntermediateField TensorProduct

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- The two chart conditions define the Riemann–Roch space of a multiple
of the pole divisor. Its eventual dimension has constant term one minus
the genus. -/
theorem eventually_finrank_integral_space_add_genus (hE : IsCurveFunctionField K E)
    {x : E} (hx : Transcendental K x) {S : ℕ → Submodule K E}
    (hS : ∀ (n : ℕ) (y : E), y ∈ S n ↔
      IsIntegral (Algebra.adjoin K {x}) y ∧
      IsIntegral (Algebra.adjoin K {x⁻¹}) (y / x ^ n)) :
    ∀ᶠ n : ℕ in atTop, Module.finrank K (S n) + genus K E =
      n * Module.finrank K⟮x⟯ E + 1 := by
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have h : TauCeti.IsFunctionField K E :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one
  have : FiniteDimensional K⟮x⟯ E := h.finiteDimensional_adjoin hx
  let z := Units.mk0 x hx.ne_zero
  let D := TauCeti.Divisor.poles h z
  have hspace (n : ℕ) : S n = TauCeti.riemannRochSpace (n • D) := by
    ext y
    exact (hS n y).trans (mem_poles h z n y).symm
  have hd : TauCeti.Divisor.degree D = (Module.finrank K⟮x⟯ E : ℤ) :=
    TauCeti.Divisor.degree_poles h z hx
  have hpos : 1 ≤ (Module.finrank K⟮x⟯ E : ℤ) := by
    exact_mod_cast Module.finrank_pos
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus h (closed hE)
  refine eventually_atTop.mpr ⟨c.toNat, fun n hn ↦ ?_⟩
  have hdeg : TauCeti.Divisor.degree (n • D) = (n : ℤ) * Module.finrank K⟮x⟯ E := by
    rw [map_nsmul, nsmul_eq_mul, hd]
  have hlarge : c ≤ TauCeti.Divisor.degree (n • D) := by
    rw [hdeg]
    exact le_trans (show c ≤ (n : ℤ) by omega)
      (le_mul_of_one_le_right (by positivity) hpos)
  have he := hc (n • D) hlarge
  rw [hdeg, TauCeti.Divisor.dim_def, ← hspace n, ← genus_eq_tauCeti] at he
  exact_mod_cast (eq_sub_iff_add_eq.mp he)

/-- Comparing the two formulas at n and 2n cancels both slopes. -/
theorem genus_eq_of_eventually_finrank_integral_space (hE : IsCurveFunctionField K E)
    {x : E} (hx : Transcendental K x) {S : ℕ → Submodule K E}
    (hS : ∀ (n : ℕ) (y : E), y ∈ S n ↔
      IsIntegral (Algebra.adjoin K {x}) y ∧
      IsIntegral (Algebra.adjoin K {x⁻¹}) (y / x ^ n))
    {d g : ℕ} (hdim : ∀ᶠ n : ℕ in atTop, Module.finrank K (S n) + g = n * d + 1) :
    genus K E = g := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_finrank_integral_space_add_genus hE hx hS).and hdim)
  obtain ⟨h₁, h₂⟩ := hN N le_rfl
  obtain ⟨h₃, h₄⟩ := hN (2 * N) (by omega)
  rw [mul_assoc] at h₃ h₄
  omega

/-- In characteristic zero it suffices to have the dimension formula over
an extension of the constants, in particular over an algebraic closure. -/
theorem genus_eq_of_eventually_finrank_integral_space_baseChange [CharZero K]
    {k L : Type} [Field k] [CharZero k] [Algebra K k] [Field L] [Algebra k L]
    [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
    (hE : IsCurveFunctionField K E) {x : L} (hx : Transcendental k x)
    {S : ℕ → Submodule k L}
    (hS : ∀ (n : ℕ) (y : L), y ∈ S n ↔
      IsIntegral (Algebra.adjoin k {x}) y ∧
      IsIntegral (Algebra.adjoin k {x⁻¹}) (y / x ^ n))
    {d g : ℕ} (hdim : ∀ᶠ n : ℕ in atTop, Module.finrank k (S n) + g = n * d + 1) :
    genus K E = g := by
  have hL : IsCurveFunctionField k L := curve (k := k) hE L
  exact (genus_eq hE hL).symm.trans
    (genus_eq_of_eventually_finrank_integral_space hL hx hS hdim)

/-- The two chart integrality conditions already describe a vector space.
This is useful for a dimension formula stated with an explicit linear span. -/
theorem mem_span_two_charts (hE : IsCurveFunctionField K E) (x : E) (hx : x ≠ 0)
    (n : ℕ) (y : E) :
    y ∈ Submodule.span K {z : E | IsIntegral (Algebra.adjoin K {x}) z ∧
      IsIntegral (Algebra.adjoin K {x⁻¹}) (z / x ^ n)} ↔
    IsIntegral (Algebra.adjoin K {x}) y ∧
      IsIntegral (Algebra.adjoin K {x⁻¹}) (y / x ^ n) := by
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have h : TauCeti.IsFunctionField K E :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one
  let t := Units.mk0 x hx
  let R := TauCeti.riemannRochSpace (n • TauCeti.Divisor.poles h t)
  have heq : {z : E | IsIntegral (Algebra.adjoin K {x}) z ∧
      IsIntegral (Algebra.adjoin K {x⁻¹}) (z / x ^ n)} = (R : Set E) :=
    Set.ext fun z ↦ (mem_poles h t n z).symm
  rw [heq, Submodule.span_eq]
  exact mem_poles h t n y

/-- The fraction field of the tensor product is generated over the
old function field by its extended field of constants. -/
theorem adjoin_constants_eq_top {k L : Type} [Field k] [Algebra K k] [Field L] [Algebra k L]
    [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] :
    letI := (inc (K := K) (E := E) k L).toAlgebra
    IntermediateField.adjoin E (Set.range (algebraMap k L)) = ⊤ := by
  let := (inc (K := K) (E := E) k L).toAlgebra
  let U := IntermediateField.adjoin E (Set.range (algebraMap k L))
  have h := compositum (L := L) (N := L) (k := k) (K := K) (E := E)
    (inc (K := K) (E := E) k L) (fun _ ↦ rfl)
  have hle : (algebraMap L L).fieldRange ≤ U.toSubfield := by
    rw [h]
    apply sup_le
    · rintro _ ⟨a, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact U.algebraMap_mem a
  exact top_unique fun z _ ↦ hle ⟨z, rfl⟩

end SectionConjecture.ConstantExtension

namespace SectionConjecture.Phase2

open scoped IntermediateField TensorProduct
open Filter

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- Apply a fixed-place result phrased with horizontal inertia and a
cardinal-valued genus. The two comparison inputs are the dimension formula
over extended constants and the inequality for the cardinal genus. -/
theorem sectionConjecture_of_field_comparison
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {k L : Type} [Field k] [CharZero k] [Algebra K k] [Field L] [Algebra k L]
    [Algebra (k ⊗[K] F) L] [IsScalarTower k (k ⊗[K] F) L] [IsFractionRing (k ⊗[K] F) L]
    {x : L} (hx : Transcendental k x) {g : ℕ} {G : Cardinal} (hle : (g : Cardinal) ≤ G)
    (hdim : ∀ᶠ n : ℕ in atTop,
      Module.finrank k (Submodule.span k {y : L | IsIntegral (Algebra.adjoin k {x}) y ∧
        IsIntegral (Algebra.adjoin k {x⁻¹}) (y / x ^ n)}) + g =
        n * Module.finrank k⟮x⟯ L + 1)
    (U : IntermediateField F (Ω F))
    (hU : U = IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
      ∃ W : ValuationSubring (Ω F),
        (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ∧
        ((∀ z, σ z ∈ W ↔ z ∈ W) ∧ ∀ z ∈ W, σ z - z ∈ W.nonunits)}))
    (fieldForm :
      (∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F) →
      (∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) →
      2 ≤ G → ∀ (ι : AlgebraicClosure K →ₐ[K] U)
        (t : Gal(AlgebraicClosure K / K) →ₜ* Gal(U / F)),
        (∀ σ a, t σ (ι a) = ι (σ a)) →
          ∃! w : ValuationSubring U, (w ≠ ⊤ ∧ ∀ c : K, algebraMap K U c ∈ w) ∧
            ∀ σ z, t σ z ∈ w ↔ z ∈ w) :
    SectionConjectureFor K F := by
  have hL := ConstantExtension.curve (k := k) hF L
  have he : genus K F = g :=
    ConstantExtension.genus_eq_of_eventually_finrank_integral_space_baseChange hF hx
      (ConstantExtension.mem_span_two_charts hL x hx.ne_zero) hdim
  rw [he] at hg
  have htwo : 2 ≤ G := le_trans (by exact_mod_cast hg : (2 : Cardinal) ≤ g) hle
  rw [← fixedField_inertiaKernel_eq_horizontal hF] at hU
  subst U
  exact sectionConjecture_of_fixes hF
    (fieldForm hF.isFunctionField.exists_finite hF.algClosed htwo)

/-- A comparison for an original curve requires a genus estimate only over
an algebraic closure of its constants. The base change, its compositum
description, the parameter and all transports are constructed here. -/
theorem sectionConjecture_of_geometric_dimension
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (G : Cardinal)
    (dimOverClosure : ∀ (k L : Type) [Field k] [CharZero k] [Algebra K k] [IsAlgClosure K k]
      [Field L] [Algebra k L] [Algebra F L] [Algebra K L]
      [IsScalarTower K k L] [IsScalarTower K F L],
      (∃ t : L, Transcendental k t ∧ FiniteDimensional k⟮t⟯ L) →
      (∀ a : L, IsAlgebraic k a → a ∈ (algebraMap k L).range) →
      IntermediateField.adjoin F (Set.range (algebraMap k L)) = ⊤ →
      ∀ x : L, Transcendental k x → ∃ g : ℕ, (g : Cardinal) ≤ G ∧
        ∀ᶠ n : ℕ in atTop,
          Module.finrank k (Submodule.span k {y : L | IsIntegral (Algebra.adjoin k {x}) y ∧
            IsIntegral (Algebra.adjoin k {x⁻¹}) (y / x ^ n)}) + g =
            n * Module.finrank k⟮x⟯ L + 1)
    (fieldForm :
      let U := IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
        ∃ W : ValuationSubring (Ω F),
          (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ∧
          ((∀ z, σ z ∈ W ↔ z ∈ W) ∧ ∀ z ∈ W, σ z - z ∈ W.nonunits)})
      (∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F) →
      (∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) →
      2 ≤ G → ∀ (ι : AlgebraicClosure K →ₐ[K] U)
        (t : Gal(AlgebraicClosure K / K) →ₜ* Gal(U / F)),
        (∀ σ a, t σ (ι a) = ι (σ a)) →
          ∃! w : ValuationSubring U, (w ≠ ⊤ ∧ ∀ c : K, algebraMap K U c ∈ w) ∧
            ∀ σ z, t σ z ∈ w ↔ z ∈ w) :
    SectionConjectureFor K F := by
  let k := AlgebraicClosure K
  have := ConstantExtension.tensor_domain k hF
  let L := FractionRing (k ⊗[K] F)
  have hL := ConstantExtension.curve (k := k) hF L
  have : IsScalarTower K k L := inferInstance
  let : Algebra F L := (ConstantExtension.inc (K := K) (E := F) k L).toAlgebra
  have : IsScalarTower K F L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply K k L, IsScalarTower.algebraMap_apply k (k ⊗[K] F) L]
    change algebraMap (k ⊗[K] F) L ((algebraMap K k a) ⊗ₜ[K] (1 : F)) =
      algebraMap (k ⊗[K] F) L ((1 : k) ⊗ₜ[K] (algebraMap K F a))
    apply congrArg (algebraMap (k ⊗[K] F) L)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨x, hx, _⟩ := hL.isFunctionField.exists_finite
  obtain ⟨g, hle, hdim⟩ := dimOverClosure k L hL.isFunctionField.exists_finite hL.algClosed
    (ConstantExtension.adjoin_constants_eq_top (K := K) (k := k) (E := F) (L := L)) x hx
  exact sectionConjecture_of_field_comparison hF hg hx hle hdim _ rfl fieldForm

/-- The interface needed from a function-field library. The genus can be
cardinal valued and the library may use its own predicate for horizontal
valuations. The only geometric inputs are a high-degree dimension formula
over algebraically closed constants, a genus inequality for separable
extensions of constants, and the fixed-place conclusion for the original
curve. The empty exceptional set is retained in the inertia test. -/
theorem sectionConjecture_of_field_form
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (G : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Cardinal.{0})
    (P : ∀ {L : Type} [Field L] [Algebra K L], ValuationSubring L → Prop)
    (hp : ∀ {L : Type} [Field L] [Algebra K L] (W : ValuationSubring L),
      P W ↔ W ≠ ⊤ ∧ ∀ a : K, algebraMap K L a ∈ W)
    (rr : ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L],
      (∃ t : L, Transcendental k t ∧ FiniteDimensional k⟮t⟯ L) →
      (∀ a : L, IsAlgebraic k a → a ∈ (algebraMap k L).range) →
      ∃ g : ℕ, G k L = g ∧ ∀ x : L, Transcendental k x →
        ∀ᶠ n : ℕ in atTop,
          Module.finrank k (Submodule.span k {y : L | IsIntegral (Algebra.adjoin k {x}) y ∧
            IsIntegral (Algebra.adjoin k {x⁻¹}) (y / x ^ n)}) + g =
            n * Module.finrank k⟮x⟯ L + 1)
    (upper : ∀ (k L : Type) [Field k] [Algebra K k] [Algebra.IsSeparable K k]
      [Field L] [Algebra k L] [Algebra F L] [Algebra K L]
      [IsScalarTower K k L] [IsScalarTower K F L],
      (∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) →
      IntermediateField.adjoin F (Set.range (algebraMap k L)) = ⊤ → G k L ≤ G K F)
    (fixed :
      let U := IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
        ∃ W : ValuationSubring (Ω F), P W ∧ W.comap (algebraMap F (Ω F)) ∉
          (∅ : Set (ValuationSubring F)) ∧ (∀ z, σ z ∈ W ↔ z ∈ W) ∧
          ∀ z ∈ W, σ z - z ∈ W.nonunits})
      (∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F) →
      (∀ a : F, IsAlgebraic K a → a ∈ (algebraMap K F).range) →
      2 ≤ G K F → ∀ (ι : AlgebraicClosure K →ₐ[K] U)
        (t : Gal(AlgebraicClosure K / K) →ₜ* Gal(U / F)),
        (∀ σ a, t σ (ι a) = ι (σ a)) →
          ∃! w : ValuationSubring U, P w ∧ ∀ σ z, t σ z ∈ w ↔ z ∈ w) :
    SectionConjectureFor K F := by
  refine sectionConjecture_of_geometric_dimension hF hg (G K F) ?_ ?_
  · intro k L _ _ _ _ _ _ _ _ _ _ hfin hconst htop x hx
    have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
    obtain ⟨g, he, hd⟩ := rr k L hfin hconst
    exact ⟨g, he.ge.trans (upper k L hF.algClosed htop), hd x hx⟩
  · have hu : IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
        ∃ W : ValuationSubring (Ω F), P W ∧ W.comap (algebraMap F (Ω F)) ∉
          (∅ : Set (ValuationSubring F)) ∧ (∀ z, σ z ∈ W ↔ z ∈ W) ∧
          ∀ z ∈ W, σ z - z ∈ W.nonunits}) =
        IntermediateField.fixedField (Subgroup.closure {σ : Gal(Ω F / F) |
        ∃ W : ValuationSubring (Ω F),
          (W ≠ ⊤ ∧ ∀ c : K, algebraMap K (Ω F) c ∈ W) ∧
          ((∀ z, σ z ∈ W ↔ z ∈ W) ∧ ∀ z ∈ W, σ z - z ∈ W.nonunits)}) := by
      simp only [hp, Set.mem_empty_iff_false, not_false_eq_true, true_and]
    rw [hu] at fixed
    simpa only [hp] using fixed

end SectionConjecture.Phase2
#print axioms SectionConjecture.Phase2.sectionConjecture_of_fixed_valuation
#print axioms SectionConjecture.Phase2.sectionConjecture_of_fixes
#print axioms SectionConjecture.Phase2.horizontal_iff_exists_liesOver
#print axioms SectionConjecture.Phase2.mem_inertiaSet_iff_horizontal
#print axioms SectionConjecture.Phase2.fixedField_inertiaKernel_eq_horizontal
#print axioms SectionConjecture.ConstantExtension.eventually_finrank_integral_space_add_genus
#print axioms SectionConjecture.ConstantExtension.genus_eq_of_eventually_finrank_integral_space
#print axioms SectionConjecture.ConstantExtension.genus_eq_of_eventually_finrank_integral_space_baseChange
#print axioms SectionConjecture.ConstantExtension.mem_span_two_charts
#print axioms SectionConjecture.ConstantExtension.adjoin_constants_eq_top
#print axioms SectionConjecture.Phase2.sectionConjecture_of_field_comparison
#print axioms SectionConjecture.Phase2.sectionConjecture_of_geometric_dimension
#print axioms SectionConjecture.Phase2.sectionConjecture_of_field_form
