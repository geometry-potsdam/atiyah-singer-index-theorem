/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.OscillatorBridge
public import IndexTheory.Bott.OscillatorCollapse
public import IndexTheory.Bott.DiracClass

@[expose] public section

/-!
# The Dirac class of a Bott family

Vault: `statements/dirac_bott_identity.md` (items 1–3), with the proof
`proofs/dirac_bott_identity_proof.md`. Plain (complex) version only.

Let `(F', Θ)` be a cycle over `C` (`F' : GHilb C`, `Θ : 𝒮 →⋆ᵍ 𝒦_C(F')`), `F = Λ_k ⊗ F'` with the
Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` (`cliffSystemOf k C F'` of `Bott/OscillatorBridge.lean`).

## Main definitions

* `bottAlpha k C F' : 𝒮 →⋆ᵍ C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))`, `g ↦ (x ↦ α_x(g) = g(c(x)) ⊗ 1)`
  (`bottAlpha_apply`); it is the symbol homomorphism of the Clifford system `c(e_j) ⊗ 1`.
* `bottBeta k Θ : 𝒮 →⋆ᵍ 𝓛_C(Λ_k ⊗ F')`, `β(g) = 1 ⊗̂ Θ(g)`.
* `bottFamily k Θ = Ψ^Θ : 𝒮 →⋆ᵍ C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))`,
  `Ψ^Θ(f)(x) = (α_x ⋆ β)(f)` (`bottFamily_apply`), built with `starConst` of `Bott/DiracClass.lean`.
* `bottLift k Θ : 𝒮 →⋆ᵍ C_b([1, ∞), 𝒦_C(L²(ℝᵏ) ⊗ F))`, the lift
  `χ_t(f) = 𝖺⁻¹ (α^B_t ⋆ β_B)(f) 𝖺` (`bottLift_apply`), with `𝖺 = bridgeUnitary C F' k` and
  `α^B_t ⋆ β_B = etaL k Θ t` of `Bott/OscillatorCollapse.lean`.

## Main statements

* Item 1: `bottFamily_mem_commutant`, `bottFamily_mem_compacts` (the hypotheses `hc`, `hK` of
  `CliffordSystem.diracClass`).
* Item 2: `isLift_bottLift` (`χ_t` lifts `σ^{Ψ^Θ}`, values in `K = 𝒦_C(L²(ℝᵏ) ⊗ F)`), with the
  commutation clause `gradedCommutesWith_bottLift` and its `K^G` form (vault
  `dirac_class_well_defined`, item 2): `bottLift_mem_compactCommutant`, the corestricted lift
  `bottLiftG k Θ hG : 𝒮 →⋆ᵍ C_b([1, ∞), K^G)` (`incl_bottLiftG_apply`) and `isLift_bottLiftG`.
  The proof (vault Step 1) consists of the transport identities `bridge_conj_diracCalc_osc`,
  `bridge_conj_mulHom_bottAlpha`, `bridge_conj_idT_bottBeta` and the asymptotic factorization
  `tendsto_bottLift_u`, `tendsto_bottLift_v` (from `OscFactor.tendsto_oscCalcScaled_u/_v`); the
  graded ⋆-homomorphisms are compared on the generators `u, v` (`gradedHom_ext_of_u_v`).
* Item 3: `diracClass_bottFamily`: `∂_δ(Ψ^Θ) = [F', Θ]` in `K(C)` (`diracClass_eq` at `t = 1`,
  `K.mk_embCompacts` for `𝖺⁻¹`, and the collapse `K_mk_oscCycle_one`).

## Deviations

* `k = 0` is allowed (the vault assumes `k ≥ 1`; nothing here uses it).
* The vault's `𝒦_C`-valued `Ψ^Θ` is `𝓛_C`-valued with the membership statements
  `bottFamily_mem_compacts`, `bottFamily_mem_commutant` (the convention of
  `Bott/ModuleDirac.lean` and `Bott/DiracClass.lean`).
* Lifts are parametrized by `T = [1, ∞)` (project convention); the vault's `χ_t` for `t ≥ 1`.
* The family `x ↦ α_x` is the symbol homomorphism `(posSystemOf k C F').symbHom` of the Clifford
  system `c(e_j) ⊗ 1`, whose value at `x` is `g(c(x)) ⊗ 1` (`bottAlpha_apply`).
* The commutation clause of item 2 is stated for a single homogeneous `S`
  (`gradedCommutesWith_bottLift`) and, in the form used by `dirac_class_well_defined` (item 2),
  for any set `G ⊆ 𝓛_C(Λ_k ⊗ F')` of homogeneous operators closed under adjoints all of whose
  elements are `1 ⊗̂ S₀` with `S₀` homogeneous and graded-commuting with all `Θ(f)`
  (hypothesis `hG` of `bottLift_mem_compactCommutant`, `bottLiftG`, `isLift_bottLiftG`).
* The identification of the lift's class with `[ℋ_k ⊗ F', α^B_1 ⋆ β_B]` ("transporting by the even
  unitary `𝖺`") is `K.mk_embCompacts` for the even isometry `𝖺⁻¹`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology ComplexOrder

open Filter

noncomputable section

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory HilbTensor

universe u

/-! ### Generic algebraic and analytic lemmas -/

/-! Auxiliary lemmas, in the namespace `DiracBottAux` to avoid name clashes. -/

namespace DiracBottAux

/-- If `φ` and `ψ` graded-commute and `a` is odd, then `ψ(b) φ(a) = φ(a) ε(ψ(b))` for all `b`. -/
lemma mul_eq_mul_grading_of_gradedCommute {A B L : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra L] [Grading L]
    {φ : A →⋆ᵍ L} {ψ : B →⋆ᵍ L} (h : GradedHom.GradedCommute φ ψ) {a : A} (ha : IsOdd a)
    (b : B) : ψ b * φ a = φ a * grading (ψ b) := by
  have h0 := h.even_right a _ (Grading.isEven_evenPart b)
  have h1 := h.odd_odd a _ ha (Grading.isOdd_oddPart b)
  rw [← ψ.map_grading, ← Grading.evenPart_sub_oddPart b, map_sub, mul_sub]
  conv_lhs => rw [← Grading.evenPart_add_oddPart b]
  rw [map_add, add_mul, h0, h1, sub_eq_add_neg]

/-- `‖ρ X - Y‖ ≤ ‖X - σ Y‖` for a ⋆-homomorphism `ρ` with right inverse `σ`. -/
lemma norm_map_sub_le {L M : Type*} [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra M]
    (ρ : M →⋆ₙₐ[ℂ] L) (σ : L → M) (hσ : ∀ Y, ρ (σ Y) = Y) (X : M) (Y : L) :
    ‖ρ X - Y‖ ≤ ‖X - σ Y‖ := by
  calc ‖ρ X - Y‖ = ‖ρ (X - σ Y)‖ := by rw [map_sub, hσ]
    _ ≤ ‖X - σ Y‖ := NonUnitalStarAlgHom.norm_apply_le ρ _

/-- The estimate for the generator `u`. -/
lemma norm_sub_le_u {A R : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra R]
    (φ : A →⋆ₙₐ[ℂ] R) {X Y B : R} {o d c : A} (hX : X = φ o * B) (hY : Y = φ d * (φ c * B)) :
    ‖X - Y‖ ≤ ‖o - d * c‖ * ‖B‖ := by
  have e : X - Y = φ (o - d * c) * B := by
    rw [hX, hY, map_sub, map_mul, sub_mul, mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le φ _) (norm_nonneg _))

/-- The estimate for the generator `v`. -/
lemma norm_sub_le_v {A R : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra R]
    (φ : A →⋆ₙₐ[ℂ] R) {X Y Bu Bv : R} {ou ov du dv cu cv : A}
    (hX : X = φ ov * Bu + φ ou * Bv)
    (hY : Y = φ dv * (φ cu * Bu) + φ du * (φ cv * Bu + φ cu * Bv)) :
    ‖X - Y‖ ≤ ‖ov - dv * cu - du * cv‖ * ‖Bu‖ + ‖ou - du * cu‖ * ‖Bv‖ := by
  have e : X - Y = φ (ov - dv * cu - du * cv) * Bu + φ (ou - du * cu) * Bv := by
    rw [hX, hY, map_sub, map_sub, map_sub, map_mul, map_mul, map_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le φ _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le φ _) (norm_nonneg _))

/-- `[p] = [a] ([b] [c])` in `𝔄 D` if `‖p(t) - a(t) (b(t) c(t))‖ → 0`. -/
lemma mk_eq_mul_of_tendsto {D : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    (p a b c : Ray →ᵇ D) (h : Tendsto (fun t => ‖p t - a t * (b t * c t)‖) atTop (𝓝 0)) :
    AsymptoticAlgebra.mk D p =
      AsymptoticAlgebra.mk D a * (AsymptoticAlgebra.mk D b * AsymptoticAlgebra.mk D c) := by
  rw [← map_mul, ← map_mul]
  exact AsymptoticAlgebra.mk_eq_mk_iff.2 h

/-- `[p] = [a] ([b] [c]) + [a'] ([b'] [c] + [b] [c'])` in `𝔄 D` if the corresponding pointwise
difference tends to `0`. -/
lemma mk_eq_mul_add_of_tendsto {D : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    (p a b c a' b' c' : Ray →ᵇ D)
    (h : Tendsto (fun t => ‖p t - (a t * (b t * c t) + a' t * (b' t * c t + b t * c' t))‖)
      atTop (𝓝 0)) :
    AsymptoticAlgebra.mk D p =
      AsymptoticAlgebra.mk D a * (AsymptoticAlgebra.mk D b * AsymptoticAlgebra.mk D c) +
        AsymptoticAlgebra.mk D a' * (AsymptoticAlgebra.mk D b' * AsymptoticAlgebra.mk D c +
          AsymptoticAlgebra.mk D b * AsymptoticAlgebra.mk D c') := by
  simp only [← map_mul, ← map_add]
  exact AsymptoticAlgebra.mk_eq_mk_iff.2 h

/-- If every `φ(a)` graded-commutes with a homogeneous `s`, then every `φ(a)` graded-commutes
with `s⋆` (the image of `φ` being closed under adjoints and the grading). -/
lemma gradedCommutesWith_star_of_forall {A L : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra L] [Grading L] (φ : A →⋆ᵍ L) {s : L} (hs : IsEven s ∨ IsOdd s)
    (h : ∀ a, GradedCommutesWith (φ a) s) (a : A) : GradedCommutesWith (φ a) (star s) := by
  rcases hs with he | ho
  · rw [GradedCommutesWith.iff_of_isEven he.star]
    have h1 := congrArg star ((GradedCommutesWith.iff_of_isEven he).1 (h (star a)))
    rw [star_mul, star_mul, map_star, star_star] at h1
    exact h1.symm
  · rw [GradedCommutesWith.iff_of_isOdd ho.star]
    have h1 := (GradedCommutesWith.iff_of_isOdd ho).1 (h (star (grading a)))
    simp only [map_star, GradedHom.map_grading, Grading.grading_grading] at h1
    have h2 := congrArg star h1
    rw [star_mul, star_mul, star_star, star_star] at h2
    exact h2.symm

/-- The image of a set of homogeneous elements under a graded ⋆-homomorphism is homogeneous. -/
lemma image_hom {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X] [NonUnitalCStarAlgebra Y]
    [Grading Y] (ρ : X →⋆ᵍ Y) {G₀ : Set X} (h : ∀ S ∈ G₀, IsEven S ∨ IsOdd S) :
    ∀ S ∈ ρ '' G₀, IsEven S ∨ IsOdd S := by
  rintro _ ⟨S, hS, rfl⟩
  exact (h S hS).imp (IsEven.map ρ) (IsOdd.map ρ)

/-- The image of a set closed under adjoints under a graded ⋆-homomorphism is closed under
adjoints. -/
lemma image_star {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X] [NonUnitalCStarAlgebra Y]
    [Grading Y] (ρ : X →⋆ᵍ Y) {G₀ : Set X} (h : ∀ S ∈ G₀, star S ∈ G₀) :
    ∀ S ∈ ρ '' G₀, star S ∈ ρ '' G₀ ∨ -star S ∈ ρ '' G₀ := by
  rintro _ ⟨S, hS, rfl⟩
  exact Or.inl ⟨star S, h S hS, map_star ρ S⟩

end DiracBottAux

open DiracBottAux

variable {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] {F' : GHilb C}

/-! ### The family `Ψ^Θ` (vault item 1) -/

section Family

variable (k C F') in
/-- The family `x ↦ α_x`, `α_x(g) = g(c(x)) ⊗ 1` on `Λ_k ⊗ F'` (vault `dirac_bott_identity`), as
a graded ⋆-homomorphism `𝒮 → C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))`: the symbol homomorphism of the Clifford
system `c(e_j) ⊗ 1` (`bottAlpha_apply`). -/
abbrev bottAlpha : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](ExtH k ⊗ᴴ[C] F')) := (posSystemOf k C F').symbHom

/-- `α_x(g) = g(c(x)) ⊗ 1`. -/
theorem bottAlpha_apply (g : 𝒮) (x : Rk k) :
    bottAlpha k C F' g x = tensorOne C (ExtH k) F' (ScalarHilb.toAdjointable _
      (Analysis.OscFactor.cliffordFun (Analysis.OscFactor.cSym k) g x)) := by
  have h := betaSymbHom_apply (C := C) (F' := F') one_ne_zero g x
  rw [inv_one, one_smul] at h
  rw [← h]
  change _ = dil 1 ((posSystemOf k C F').symbHom g) x
  rw [dil_apply one_ne_zero, inv_one, one_smul]

/-- `1` graded-commutes with the `δ_j`. -/
lemma one_mem_cliffSystemOf_commutant :
    (1 : 𝓛[C](ExtH k ⊗ᴴ[C] F')) ∈ (cliffSystemOf k C F').commutant :=
  (cliffSystemOf k C F').mem_commutant.2 fun j => by rw [grading_one, one_mul, mul_one]

/-- `c(e_i) ⊗ 1` graded-commutes (anticommutes) with the `δ_j = (i ĉ(e_j)) ⊗ 1`. -/
lemma posSystemOf_δ_mem_commutant (i : Fin k) :
    (posSystemOf k C F').δ i ∈ (cliffSystemOf k C F').commutant :=
  (cliffSystemOf k C F').mem_commutant.2 fun j => by
    have h := congrArg (fun S => tensorOne C (ExtH k) F'
      (ScalarHilb.toAdjointable (HilbGrading.exterior k) S))
      (Analysis.OscFactor.cSym_mul_dSym j i)
    simp only [map_mul, map_neg] at h
    rw [((posSystemOf k C F').isOdd i).grading_eq, mul_neg, posSystemOf_δ, cliffSystemOf_δ']
    exact h

/-- The values `g(c(x)) ⊗ 1` of `α_x` graded-commute with the `δ_j = (i ĉ(e_j)) ⊗ 1` (`c(x)` and
`ĉ(e_j)` anticommute, vault `exterior_algebra_relations`, item 3). -/
theorem bottAlpha_mem_commutant (g : 𝒮) (x : Rk k) :
    bottAlpha k C F' g x ∈ (cliffSystemOf k C F').commutant := by
  have e : bottAlpha k C F' g x = Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from g) x • 1 +
      ∑ j, Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from g) j x • (posSystemOf k C F').δ j := by
    change (posSystemOf k C F').symb g x = _
    rw [CliffordSystem.symb, add_apply, c0_sum_apply, elem_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => elem_apply _ _ _)
  rw [e]
  let S := (cliffSystemOf k C F').commutant.toNonUnitalStarSubalgebra
  have h1 : (1 : 𝓛[C](ExtH k ⊗ᴴ[C] F')) ∈ S := one_mem_cliffSystemOf_commutant
  have h2 : ∀ j, (posSystemOf k C F').δ j ∈ S := posSystemOf_δ_mem_commutant
  change _ ∈ S
  exact add_mem (SMulMemClass.smul_mem _ h1) (sum_mem fun j _ => SMulMemClass.smul_mem _ (h2 j))

variable (k) in
/-- `β(g) = 1 ⊗̂ Θ(g)` on `Λ_k ⊗ F'` (vault `dirac_bott_identity`). -/
abbrev bottBeta (Θ : 𝒮 →⋆ᵍ 𝒦[C](F')) : 𝒮 →⋆ᵍ 𝓛[C](ExtH k ⊗ᴴ[C] F') :=
  (oneTensor C (ExtH k) F').comp ((𝒦[C](F')).incl.comp Θ)

variable (Θ : 𝒮 →⋆ᵍ 𝒦[C](F'))

/-- The images of `α_x` and `β` graded-commute (vault `hilbert_space_tensor_identities`, item 3). -/
theorem gradedCommute_bottAlpha_bottBeta (x : Rk k) :
    GradedHom.GradedCommute (C0.evFamily (bottAlpha k C F') x) (bottBeta k Θ) :=
  gradedCommute_of_gradedCommutesWith fun a b hb => by
    rw [C0.evFamily_apply, bottAlpha_apply]
    exact gradedCommutesWith_of_gradedCommute (gradedCommute_tensorOne_oneTensor C (ExtH k) F') _
      (hb.imp (IsEven.map ((𝒦[C](F')).incl.comp Θ)) (IsOdd.map ((𝒦[C](F')).incl.comp Θ)))

variable (k) in
/-- Vault `dirac_bott_identity`: the family `Ψ^Θ(f)(x) = (α_x ⋆ β)(f)`, a graded ⋆-homomorphism
`𝒮 → C₀(ℝᵏ, 𝓛_C(Λ_k ⊗ F'))` (`bottFamily_apply`). -/
def bottFamily : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](ExtH k ⊗ᴴ[C] F')) :=
  starConst (bottAlpha k C F') (bottBeta k Θ) (gradedCommute_bottAlpha_bottBeta Θ)

/-- `Ψ^Θ(f)(x) = (α_x ⋆ β)(f)`. -/
theorem bottFamily_apply (f : 𝒮) (x : Rk k) :
    bottFamily k Θ f x = gradedSum (C0.evFamily (bottAlpha k C F') x) (bottBeta k Θ)
      (gradedCommute_bottAlpha_bottBeta Θ x) f := rfl

/-- `1 ⊗̂ Θ(f)` graded-commutes with the `δ_j = (i ĉ(e_j)) ⊗ 1`. -/
theorem bottBeta_mem_commutant (f : 𝒮) : bottBeta k Θ f ∈ (cliffSystemOf k C F').commutant :=
  (cliffSystemOf k C F').mem_commutant.2 fun j =>
    mul_eq_mul_grading_of_gradedCommute (gradedCommute_tensorOne_oneTensor C (ExtH k) F')
      (isOdd_toAdjointable_symbol Analysis.OscFactor.isCliffordSymbol_dSym
        (Analysis.Exterior.stdVec j)) _

/-- Vault `dirac_bott_identity`, item 1: the values of `Ψ^Θ` graded-commute with the
`δ_j = (i ĉ(e_j)) ⊗ 1`. -/
theorem bottFamily_mem_commutant (f : 𝒮) (x : Rk k) :
    bottFamily k Θ f x ∈ (cliffSystemOf k C F').commutant :=
  starConst_mem_commutant _ _ _ (cliffSystemOf k C F') bottAlpha_mem_commutant
    (bottBeta_mem_commutant Θ) f x

/-- Vault `dirac_bott_identity`, item 1: the values of `Ψ^Θ` are compact. -/
theorem bottFamily_mem_compacts (f : 𝒮) (x : Rk k) :
    bottFamily k Θ f x ∈ 𝒦[C](ExtH k ⊗ᴴ[C] F') :=
  gradedSum_mem_ideal _ (gradedCommute_bottAlpha_bottBeta Θ x) (fun a b => by
    rw [C0.evFamily_apply, bottAlpha_apply]
    exact tensorOne_mul_oneTensor_mem_compacts C ((ScalarHilb.toAdjointable_mem_compacts_iff _).2
      (isCompactOperator_of_locallyCompactSpace_dom _)) (Θ b).2) f

end Family

/-! ### The lift `χ_t = 𝖺⁻¹ (α^B_t ⋆ β_B) 𝖺` (vault item 2) -/

section Lift

variable (Θ : 𝒮 →⋆ᵍ 𝒦[C](F'))

/-- `t ↦ 𝖺⁻¹ η_t(f) 𝖺` is continuous on `T = [1, ∞)`. -/
lemma continuous_bottLift (f : 𝒮) : Continuous fun t : Ray =>
    ((bridgeUnitary C F' k).symm.toIsometry.embCompacts.comp (eta k Θ t)) f := by
  have h1 : Continuous fun t : Ray => eta k Θ t f :=
    ((continuousOn_etaL k Θ f).comp_continuous continuous_subtype_val
      fun t => le_trans zero_le_one t.2).subtype_mk _
  exact (lipschitzWith_one_starHom
    (bridgeUnitary C F' k).symm.toIsometry.embCompacts.toNonUnitalStarAlgHom).continuous.comp h1

variable (k) in
/-- Vault `dirac_bott_identity`, item 2: the lift `χ_t(f) = 𝖺⁻¹ (α^B_t ⋆ β_B)(f) 𝖺`, `t ≥ 1`,
with values in `𝒦_C(L²(ℝᵏ) ⊗ (Λ_k ⊗ F'))` (`bottLift_apply`). -/
def bottLift : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C (ExtH k ⊗ᴴ[C] F') k)) :=
  BoundedPath.ofHomFamily
    (fun t : Ray => (bridgeUnitary C F' k).symm.toIsometry.embCompacts.comp (eta k Θ t))
    (continuous_bottLift Θ)

/-- `χ_t(f) = 𝖺⁻¹ (α^B_t ⋆ β_B)(f) 𝖺`. -/
theorem bottLift_apply (f : 𝒮) (t : Ray) :
    (bottLift k Θ f t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) =
      (bridgeUnitary C F' k).symm.conj (etaL k Θ t f) :=
  EvenUnitary.embCompacts_toIsometry _ _

/-- Vault `dirac_bott_identity_proof`, Step 1: `𝖺 f(D_t) 𝖺⁻¹ = f(D_t)^osc ⊗ 1`. -/
lemma bridge_conj_diracCalc_osc {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    (bridgeUnitary C F' k).conj ((cliffSystemOf k C F').diracCalc t f) =
      oscTensorOne k C F' (Analysis.OscFactor.calcD k t (show C₀(ℝ, ℂ) from f)) :=
  (bridge_conj_diracCalc ht f).trans (oscTensorOne_apply _).symm

/-- Vault `dirac_bott_identity_proof`, Step 1: `𝖺 β_t(f) 𝖺⁻¹ = f(C_t) ⊗ 1`, where
`β_t(f) = M_{(α(f))_t}`. -/
lemma bridge_conj_mulHom_bottAlpha {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    (bridgeUnitary C F' k).conj (mulHom (dil t (bottAlpha k C F' f))) =
      oscTensorOne k C F' (Analysis.OscFactor.calcC k t (show C₀(ℝ, ℂ) from f)) :=
  (bridge_conj_betaOp ht.ne' f).trans (oscTensorOne_apply _).symm

/-- Vault `dirac_bott_identity_proof`, Step 1: `𝖺 (1 ⊗ β(f)) 𝖺⁻¹ = 1 ⊗̂ Θ(f) = β_B(f)`. -/
lemma bridge_conj_idT_bottBeta (f : 𝒮) :
    (bridgeUnitary C F' k).conj (idT (bottBeta k Θ f)) =
      oneTensor C (L2ExtH k) F' (Θ f : 𝓛[C](F')) :=
  bridge_conj_idT_oneTensor _

/-- `η_t(u) = (u(t⁻¹B) ⊗ 1)(1 ⊗̂ Θ(u))`. -/
lemma etaL_u {t : ℝ} (ht : 0 < t) :
    etaL k Θ t SpectralAlgebra.u =
      oscTensorOne k C F' (Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.uC0 t) *
        oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F')) :=
  (gradedSum_u _ _ _).trans
    (congrArg₂ (· * ·) ((alphaB_apply_of_pos k ht _).trans (oscTensorOne_apply _).symm) rfl)

/-- `η_t(v) = (v(t⁻¹B) ⊗ 1)(1 ⊗̂ Θ(u)) + (u(t⁻¹B) ⊗ 1)(1 ⊗̂ Θ(v))`. -/
lemma etaL_v {t : ℝ} (ht : 0 < t) :
    etaL k Θ t SpectralAlgebra.v =
      oscTensorOne k C F' (Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.vC0 t) *
          oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F')) +
        oscTensorOne k C F' (Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.uC0 t) *
          oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.v : 𝓛[C](F')) :=
  (gradedSum_v _ _ _).trans (congrArg₂ (· + ·)
    (congrArg₂ (· * ·) ((alphaB_apply_of_pos k ht _).trans (oscTensorOne_apply _).symm) rfl)
    (congrArg₂ (· * ·) ((alphaB_apply_of_pos k ht _).trans (oscTensorOne_apply _).symm) rfl))

/-- Vault `dirac_bott_identity_proof`, Step 1 (asymptotic factorization, generator `u`):
`‖χ_t(u) - u(D_t) M_{α(u)_t} (1 ⊗ β(u))‖ → 0`. -/
theorem tendsto_bottLift_u : Tendsto (fun t : Ray =>
    ‖(bottLift k Θ SpectralAlgebra.u t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) -
      (cliffSystemOf k C F').diracCalc t SpectralAlgebra.u *
        (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
          idT (bottBeta k Θ SpectralAlgebra.u))‖) atTop (𝓝 0) := by
  have hb : ∀ t : Ray,
      ‖(bottLift k Θ SpectralAlgebra.u t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) -
        (cliffSystemOf k C F').diracCalc t SpectralAlgebra.u *
          (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
            idT (bottBeta k Θ SpectralAlgebra.u))‖ ≤
      ‖Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.uC0 t -
          Analysis.OscFactor.calcD k t Analysis.OscFactor.uC0 *
            Analysis.OscFactor.calcC k t Analysis.OscFactor.uC0‖ *
        ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F'))‖ := fun t => by
    have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos t.2
    rw [bottLift_apply]
    refine (norm_map_sub_le (bridgeUnitary C F' k).symm.conj.toNonUnitalStarAlgHom
      (bridgeUnitary C F' k).conj (fun Y => EvenUnitary.conj_symm_conj _ Y) _ _).trans ?_
    exact norm_sub_le_u (oscTensorOne k C F') (etaL_u Θ ht)
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_diracCalc_osc ht _)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_mulHom_bottAlpha ht _)
          (bridge_conj_idT_bottBeta Θ _)))))
  have h0 := ((Analysis.OscFactor.tendsto_oscCalcScaled_u (n := k)).comp
    tendsto_coe_ray).mul_const ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F'))‖
  rw [zero_mul] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) hb h0

/-- Vault `dirac_bott_identity_proof`, Step 1 (asymptotic factorization, generator `v`). -/
theorem tendsto_bottLift_v : Tendsto (fun t : Ray =>
    ‖(bottLift k Θ SpectralAlgebra.v t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) -
      ((cliffSystemOf k C F').diracCalc t SpectralAlgebra.v *
          (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
            idT (bottBeta k Θ SpectralAlgebra.u)) +
        (cliffSystemOf k C F').diracCalc t SpectralAlgebra.u *
          (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.v)) *
              idT (bottBeta k Θ SpectralAlgebra.u) +
            mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
              idT (bottBeta k Θ SpectralAlgebra.v)))‖) atTop (𝓝 0) := by
  have hb : ∀ t : Ray,
      ‖(bottLift k Θ SpectralAlgebra.v t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) -
        ((cliffSystemOf k C F').diracCalc t SpectralAlgebra.v *
            (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
              idT (bottBeta k Θ SpectralAlgebra.u)) +
          (cliffSystemOf k C F').diracCalc t SpectralAlgebra.u *
            (mulHom (dil t (bottAlpha k C F' SpectralAlgebra.v)) *
                idT (bottBeta k Θ SpectralAlgebra.u) +
              mulHom (dil t (bottAlpha k C F' SpectralAlgebra.u)) *
                idT (bottBeta k Θ SpectralAlgebra.v)))‖ ≤
      ‖Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.vC0 t -
          Analysis.OscFactor.calcD k t Analysis.OscFactor.vC0 *
            Analysis.OscFactor.calcC k t Analysis.OscFactor.uC0 -
          Analysis.OscFactor.calcD k t Analysis.OscFactor.uC0 *
            Analysis.OscFactor.calcC k t Analysis.OscFactor.vC0‖ *
          ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F'))‖ +
        ‖Analysis.Oscillator.oscCalcScaled k Analysis.OscFactor.uC0 t -
          Analysis.OscFactor.calcD k t Analysis.OscFactor.uC0 *
            Analysis.OscFactor.calcC k t Analysis.OscFactor.uC0‖ *
          ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.v : 𝓛[C](F'))‖ := fun t => by
    have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos t.2
    rw [bottLift_apply]
    refine (norm_map_sub_le (bridgeUnitary C F' k).symm.conj.toNonUnitalStarAlgHom
      (bridgeUnitary C F' k).conj (fun Y => EvenUnitary.conj_symm_conj _ Y) _ _).trans ?_
    exact norm_sub_le_v (oscTensorOne k C F') (etaL_v Θ ht)
      ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_diracCalc_osc ht _)
          ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_mulHom_bottAlpha ht _)
            (bridge_conj_idT_bottBeta Θ _)))))
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_diracCalc_osc ht _)
          ((map_add _ _ _).trans (congrArg₂ (· + ·)
            ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_mulHom_bottAlpha ht _)
              (bridge_conj_idT_bottBeta Θ _)))
            ((map_mul _ _ _).trans (congrArg₂ (· * ·) (bridge_conj_mulHom_bottAlpha ht _)
              (bridge_conj_idT_bottBeta Θ _)))))))))
  have h0 := (((Analysis.OscFactor.tendsto_oscCalcScaled_v (n := k)).comp
      tendsto_coe_ray).mul_const
      ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.u : 𝓛[C](F'))‖).add
    (((Analysis.OscFactor.tendsto_oscCalcScaled_u (n := k)).comp tendsto_coe_ray).mul_const
      ‖oneTensor C (L2ExtH k) F' (Θ SpectralAlgebra.v : 𝓛[C](F'))‖)
  rw [zero_mul, zero_mul, add_zero] at h0
  exact squeeze_zero (fun _ => norm_nonneg _) hb h0

/-- `[t ↦ 1 ⊗ X]` as the class of the constant path. -/
lemma idTConst_eq_mk (X : 𝓛[C](ExtH k ⊗ᴴ[C] F')) :
    idTConst k X = AsymptoticAlgebra.mk _ (constPath (idT X)) := rfl

/-- Vault `dirac_bott_identity`, item 2: `(χ_t)` is a lift of `σ^{Ψ^Θ}` with values in
`𝒦_C(L²(ℝᵏ) ⊗ F)`. -/
theorem isLift_bottLift :
    IsLift ((BoundedPath.map (𝒦[C](L2FG C (ExtH k ⊗ᴴ[C] F') k)).incl).comp (bottLift k Θ))
      ((cliffSystemOf k C F').diracSum (bottFamily k Θ) (bottFamily_mem_commutant Θ)) := by
  have eΨu : mulAsymp (bottFamily k Θ SpectralAlgebra.u) =
      mulAsymp (bottAlpha k C F' SpectralAlgebra.u) *
        idTConst k (bottBeta k Θ SpectralAlgebra.u) :=
    (congrArg mulAsymp (starConst_u _ _ _)).trans (mulAsymp_rmulC0 _ _)
  have eΨv : mulAsymp (bottFamily k Θ SpectralAlgebra.v) =
      mulAsymp (bottAlpha k C F' SpectralAlgebra.v) *
          idTConst k (bottBeta k Θ SpectralAlgebra.u) +
        mulAsymp (bottAlpha k C F' SpectralAlgebra.u) *
          idTConst k (bottBeta k Θ SpectralAlgebra.v) :=
    (congrArg mulAsymp (starConst_v _ _ _)).trans ((map_add mulAsymp _ _).trans
      (congrArg₂ (· + ·) (mulAsymp_rmulC0 _ _) (mulAsymp_rmulC0 _ _)))
  refine gradedHom_ext_of_u_v ?_ ?_
  · have e : (cliffSystemOf k C F').diracSum (bottFamily k Θ) (bottFamily_mem_commutant Θ)
        SpectralAlgebra.u = (cliffSystemOf k C F').diracAsymp SpectralAlgebra.u *
          (mulAsymp (bottAlpha k C F' SpectralAlgebra.u) *
            idTConst k (bottBeta k Θ SpectralAlgebra.u)) :=
      (gradedSum_u _ _ _).trans (congrArg _ eΨu)
    exact (mk_eq_mul_of_tendsto (D := 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k))
      (BoundedPath.map (𝒦[C](L2FG C (ExtH k ⊗ᴴ[C] F') k)).incl
        (bottLift k Θ SpectralAlgebra.u))
      (BoundedPath.ofHomFamily (fun t : Ray => (cliffSystemOf k C F').diracCalc t)
        (cliffSystemOf k C F').continuous_diracCalc_ray SpectralAlgebra.u)
      (BoundedPath.ofHomFamily (fun t : Ray =>
        (mulHom (C := C) (F := ExtH k ⊗ᴴ[C] F') (k := k)).comp (dil t)) continuous_mulHom_dil_ray
        (bottAlpha k C F' SpectralAlgebra.u))
      (constPath (idT (k := k) (bottBeta k Θ SpectralAlgebra.u)))
      (tendsto_bottLift_u Θ)).trans e.symm
  · have e : (cliffSystemOf k C F').diracSum (bottFamily k Θ) (bottFamily_mem_commutant Θ)
        SpectralAlgebra.v = (cliffSystemOf k C F').diracAsymp SpectralAlgebra.v *
          (mulAsymp (bottAlpha k C F' SpectralAlgebra.u) *
            idTConst k (bottBeta k Θ SpectralAlgebra.u)) +
        (cliffSystemOf k C F').diracAsymp SpectralAlgebra.u *
          (mulAsymp (bottAlpha k C F' SpectralAlgebra.v) *
              idTConst k (bottBeta k Θ SpectralAlgebra.u) +
            mulAsymp (bottAlpha k C F' SpectralAlgebra.u) *
              idTConst k (bottBeta k Θ SpectralAlgebra.v)) :=
      (gradedSum_v _ _ _).trans (congrArg₂ (· + ·) (congrArg _ eΨu) (congrArg _ eΨv))
    exact (mk_eq_mul_add_of_tendsto (D := 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k))
      (BoundedPath.map (𝒦[C](L2FG C (ExtH k ⊗ᴴ[C] F') k)).incl
        (bottLift k Θ SpectralAlgebra.v))
      (BoundedPath.ofHomFamily (fun t : Ray => (cliffSystemOf k C F').diracCalc t)
        (cliffSystemOf k C F').continuous_diracCalc_ray SpectralAlgebra.v)
      (BoundedPath.ofHomFamily (fun t : Ray =>
        (mulHom (C := C) (F := ExtH k ⊗ᴴ[C] F') (k := k)).comp (dil t)) continuous_mulHom_dil_ray
        (bottAlpha k C F' SpectralAlgebra.u))
      (constPath (idT (k := k) (bottBeta k Θ SpectralAlgebra.u)))
      (BoundedPath.ofHomFamily (fun t : Ray => (cliffSystemOf k C F').diracCalc t)
        (cliffSystemOf k C F').continuous_diracCalc_ray SpectralAlgebra.u)
      (BoundedPath.ofHomFamily (fun t : Ray =>
        (mulHom (C := C) (F := ExtH k ⊗ᴴ[C] F') (k := k)).comp (dil t)) continuous_mulHom_dil_ray
        (bottAlpha k C F' SpectralAlgebra.v))
      (constPath (idT (k := k) (bottBeta k Θ SpectralAlgebra.v)))
      (tendsto_bottLift_v Θ)).trans e.symm

/-! #### The commutation clause of item 2 -/

/-- If every operator of a set `G₀ ⊆ 𝓛_C(F')` of homogeneous operators closed under adjoints
graded-commutes with all `Θ(f)`, then `η_t(f) = (α^B_t ⋆ β_B)(f)` graded-commutes with every
`1 ⊗̂ S`, `S ∈ G₀` (vault `dirac_bott_identity_proof`, Step 1: the generators
`f(t⁻¹B) ⊗ 1` and `1 ⊗̂ Θ(g)` do, hence so does the C⋆-algebra they generate). -/
theorem etaL_mem_gradedCommutant {G₀ : Set 𝓛[C](F')} (hhom₀ : ∀ S ∈ G₀, IsEven S ∨ IsOdd S)
    (hstar₀ : ∀ S ∈ G₀, star S ∈ G₀)
    (hΘ : ∀ S ∈ G₀, ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S) (t : ℝ) (f : 𝒮) :
    etaL k Θ t f ∈ GradedSubalgebra.gradedCommutant (oneTensor C (Hk k) F' '' G₀)
      (image_hom _ hhom₀) (image_star _ hstar₀) := by
  let 𝒢 := GradedSubalgebra.gradedCommutant (oneTensor C (Hk k) F' '' G₀)
    (image_hom _ hhom₀) (image_star _ hstar₀)
  have hα : ∀ a, alphaB k t a ∈ 𝒢.toNonUnitalStarSubalgebra := fun a => by
    rintro _ ⟨S, hS, rfl⟩
    exact gradedCommutesWith_of_gradedCommute (gradedCommute_tensorOne_oneTensor C (Hk k) F') _
      (hhom₀ S hS)
  have hβ : ∀ b, betaB k Θ b ∈ 𝒢.toNonUnitalStarSubalgebra := fun b => by
    rintro _ ⟨S, hS, rfl⟩
    exact (hΘ S hS b).map (oneTensor C (Hk k) F')
  exact gradedSum_mem _ _ _ 𝒢.toNonUnitalStarSubalgebra 𝒢.isClosed'
    (fun a b => mul_mem (hα a) (hβ b)) f

/-- The commutation clause for `𝖺⁻¹ η_t(f) 𝖺` (vault `hilbert_space_tensor_identities`, item 1:
`𝖺⁻¹ (1 ⊗̂ S) 𝖺 = 1 ⊗ (1 ⊗̂ S)`). -/
theorem gradedCommutesWith_conj_etaL {S : 𝓛[C](F')} (hS : IsEven S ∨ IsOdd S)
    (hΘS : ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S) (t : ℝ) (f : 𝒮) :
    GradedCommutesWith ((bridgeUnitary C F' k).symm.conj (etaL k Θ t f))
      (idT (oneTensor C (ExtH k) F' S)) := by
  have hS' : star S ∈ ({S, star S} : Set 𝓛[C](F')) := Or.inr rfl
  have hη := etaL_mem_gradedCommutant (k := k) Θ (G₀ := {S, star S})
    (fun T hT => by
      rcases hT with rfl | rfl
      exacts [hS, hS.imp IsEven.star IsOdd.star])
    (fun T hT => by
      rcases hT with rfl | rfl
      exacts [hS', by rw [star_star]; exact Or.inl rfl])
    (fun T hT => by
      rcases hT with rfl | rfl
      exacts [hΘS, gradedCommutesWith_star_of_forall ((𝒦[C](F')).incl.comp Θ) hS hΘS])
    t f
  have h1 : GradedCommutesWith (etaL k Θ t f) (oneTensor C (Hk k) F' S) :=
    hη _ ⟨S, Or.inl rfl, rfl⟩
  have e : (bridgeUnitary C F' k).symm.conj (oneTensor C (L2ExtH k) F' S) =
      idT (oneTensor C (ExtH k) F' S) :=
    EvenUnitary.symm_conj_eq_of_conj_eq _ (bridge_conj_idT_oneTensor S)
  exact e ▸ h1.map (bridgeUnitary C F' k).symm.conj

/-- Vault `dirac_bott_identity`, item 2 (commutation clause): if `S ∈ 𝓛_C(F')` is homogeneous and
graded-commutes with all `Θ(f)`, then every `χ_t(f)` graded-commutes with `1 ⊗ (1 ⊗̂ S)`. -/
theorem gradedCommutesWith_bottLift {S : 𝓛[C](F')} (hS : IsEven S ∨ IsOdd S)
    (hΘS : ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S) (f : 𝒮) (t : Ray) :
    GradedCommutesWith (bottLift k Θ f t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k))
      (idT (oneTensor C (ExtH k) F' S)) := by
  rw [bottLift_apply]
  exact gradedCommutesWith_conj_etaL Θ hS hΘS t f

variable {Θ} in
/-- `𝖺⁻¹ η_t(f) 𝖺 ∈ K^G` for `G` as in `bottLift_mem_compactCommutant`. -/
theorem conj_etaL_mem_compactCommutant {G : Set 𝓛[C](ExtH k ⊗ᴴ[C] F')}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hG : ∀ S ∈ G, ∃ S₀ : 𝓛[C](F'), oneTensor C (ExtH k) F' S₀ = S ∧ (IsEven S₀ ∨ IsOdd S₀) ∧
      ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S₀) (t : ℝ) (f : 𝒮) :
    (bridgeUnitary C F' k).symm.conj (etaL k Θ t f) ∈ compactCommutant k G hhom hstar := by
  refine mem_compactCommutant.2 ⟨fun S hS => ?_,
    EvenUnitary.conj_mem_compacts _ (etaL_mem_compacts k Θ t f)⟩
  obtain ⟨S₀, rfl, hS₀, hΘS₀⟩ := hG S hS
  exact gradedCommutesWith_conj_etaL Θ hS₀ hΘS₀ t f

variable {Θ} in
/-- Vault `dirac_bott_identity`, item 2, in the form of `dirac_class_well_defined`, item 2: for a
set `G ⊆ 𝓛_C(Λ_k ⊗ F')` of homogeneous operators closed under adjoints, each of the form
`1 ⊗̂ S₀` with `S₀` homogeneous and graded-commuting with all `Θ(f)`, the lift `χ_t` takes values
in `K^G`. -/
theorem bottLift_mem_compactCommutant {G : Set 𝓛[C](ExtH k ⊗ᴴ[C] F')}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hG : ∀ S ∈ G, ∃ S₀ : 𝓛[C](F'), oneTensor C (ExtH k) F' S₀ = S ∧ (IsEven S₀ ∨ IsOdd S₀) ∧
      ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S₀) (f : 𝒮) (t : Ray) :
    (bottLift k Θ f t : 𝓛[C](L2F C (ExtH k ⊗ᴴ[C] F') k)) ∈ compactCommutant k G hhom hstar := by
  rw [bottLift_apply]
  exact conj_etaL_mem_compactCommutant hG t f

/-- `t ↦ 𝖺⁻¹ η_t(f) 𝖺` is continuous on `T = [1, ∞)` (in `𝓛`). -/
lemma continuous_conj_etaL (f : 𝒮) :
    Continuous fun t : Ray => (bridgeUnitary C F' k).symm.conj (etaL k Θ t f) :=
  (bridgeUnitary C F' k).symm.conj.continuous.comp
    ((continuousOn_etaL k Θ f).comp_continuous continuous_subtype_val
      fun t => le_trans zero_le_one t.2)

variable (k) in
/-- The lift `χ_t = 𝖺⁻¹ η_t 𝖺` as a homomorphism into `C_b([1, ∞), K^G)`, for `G` as in
`bottLift_mem_compactCommutant` (`incl_bottLiftG_apply`, `isLift_bottLiftG`). -/
def bottLiftG {G : Set 𝓛[C](ExtH k ⊗ᴴ[C] F')}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hG : ∀ S ∈ G, ∃ S₀ : 𝓛[C](F'), oneTensor C (ExtH k) F' S₀ = S ∧ (IsEven S₀ ∨ IsOdd S₀) ∧
      ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S₀) :
    𝒮 →⋆ᵍ (Ray →ᵇ (compactCommutant k G hhom hstar).Carrier) :=
  BoundedPath.ofHomFamily
    (fun t : Ray => (compactCommutant k G hhom hstar).lift
      ((bridgeUnitary C F' k).symm.conj.comp (etaL k Θ t))
      fun f => conj_etaL_mem_compactCommutant hG t f)
    fun f => GradedSubalgebra.continuous_iff.2 (continuous_conj_etaL Θ f)

/-- `χ_t(f) ∈ K^G` is `χ_t(f) = 𝖺⁻¹ (α^B_t ⋆ β_B)(f) 𝖺`. -/
theorem incl_bottLiftG_apply {G : Set 𝓛[C](ExtH k ⊗ᴴ[C] F')}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hG : ∀ S ∈ G, ∃ S₀ : 𝓛[C](F'), oneTensor C (ExtH k) F' S₀ = S ∧ (IsEven S₀ ∨ IsOdd S₀) ∧
      ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S₀) (f : 𝒮) (t : Ray) :
    (compactCommutant k G hhom hstar).incl (bottLiftG k Θ hG f t) =
      (bridgeUnitary C F' k).symm.conj (etaL k Θ t f) := rfl

/-- Vault `dirac_bott_identity`, item 2 (with `dirac_class_well_defined`, item 2): `(χ_t)` is a
lift of `σ^{Ψ^Θ}` with values in `K^G`, for `G` as in `bottLift_mem_compactCommutant`. -/
theorem isLift_bottLiftG {G : Set 𝓛[C](ExtH k ⊗ᴴ[C] F')}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hG : ∀ S ∈ G, ∃ S₀ : 𝓛[C](F'), oneTensor C (ExtH k) F' S₀ = S ∧ (IsEven S₀ ∨ IsOdd S₀) ∧
      ∀ f, GradedCommutesWith (Θ f : 𝓛[C](F')) S₀) :
    IsLift ((BoundedPath.map (compactCommutant k G hhom hstar).incl).comp (bottLiftG k Θ hG))
      ((cliffSystemOf k C F').diracSum (bottFamily k Θ) (bottFamily_mem_commutant Θ)) := by
  have h : (BoundedPath.map (𝒦[C](L2FG C (ExtH k ⊗ᴴ[C] F') k)).incl).comp (bottLift k Θ) =
      (BoundedPath.map (compactCommutant k G hhom hstar).incl).comp (bottLiftG k Θ hG) :=
    GradedHom.ext fun f => BoundedContinuousFunction.ext fun t => bottLift_apply Θ f t
  exact h ▸ isLift_bottLift Θ

end Lift

/-! ### The Dirac–Bott identity (vault item 3) -/

/-- **Dirac–Bott identity** (vault `dirac_bott_identity`, item 3): `∂_δ(Ψ^Θ) = [F', Θ]` in
`K(C)`. -/
theorem diracClass_bottFamily (Θ : 𝒮 →⋆ᵍ 𝒦[C](F')) :
    (cliffSystemOf k C F').diracClass (bottFamily k Θ) (bottFamily_mem_commutant Θ)
      (bottFamily_mem_compacts Θ) = K.mk ⟨F', Θ⟩ := by
  have h2 : (BoundedPath.eval (⟨1, le_rfl⟩ : Ray)).comp (bottLift k Θ) =
      (bridgeUnitary C F' k).symm.toIsometry.embCompacts.comp (eta k Θ 1) :=
    GradedHom.ext fun _ => rfl
  rw [(cliffSystemOf k C F').diracClass_eq _ _ _ (isLift_bottLift Θ) ⟨1, le_rfl⟩]
  change K.mk ⟨L2FG C (ExtH k ⊗ᴴ[C] F') k, (BoundedPath.eval (⟨1, le_rfl⟩ : Ray)).comp
    (bottLift k Θ)⟩ = _
  rw [h2]
  exact (K.mk_embCompacts (G := GHilb.of (A := C) (Hk k ⊗ᴴ[C] F'))
    (G' := L2FG C (ExtH k ⊗ᴴ[C] F') k) (bridgeUnitary C F' k).symm.toIsometry
    (eta k Θ 1)).trans (K_mk_oscCycle_one k Θ)

end IndexTheory.Bott
