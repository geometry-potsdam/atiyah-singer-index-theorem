/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.AsymptoticParameters
public import IndexTheory.HilbertModules.IsometryConstructions
public import IndexTheory.KTheory.SpectralPathLifting
public import IndexTheory.KTheory.EssentialEmbedding

@[expose] public section

/-!
# Cayley lifts and Cayley classes

Vault: `statements/cayley_lift_theorem.md`, `definitions/cayley_class.md`.

* `isQuasiCayley_normalize`: polar normalization of an almost quasi-Cayley element (vault
  `cayley_symmetrization`), and `exists_isQuasiCayley_mk_eq`: quasi-Cayley elements of `𝔄 D` lift
  to quasi-Cayley elements of `C_b(T, D)`.
* A **lift** of `χ : 𝒮 → 𝔄 D` is a graded ⋆-homomorphism `χ̃ : 𝒮 → C_b(T, D)` with `q ∘ χ̃ = χ`
  (`IsLift`). Lifts exist (`exists_isLift`) and any two are eventually homotopic.
* The **Cayley class** `[F, χ]_𝔄 ∈ K(B)` of `χ : 𝒮 → 𝔄 𝒦_B(F)` is the class of `(F, ev_t ∘ χ̃)`
  (`cayleyClass`).
* Properties of Cayley classes: constants, zero, homotopy invariance, invariance under even
  isometries of the carrier, additivity.
* `AsymptoticAlgebra.index α ψ = [F, α ∘ ψ]_𝔄` for an asymptotic morphism `α : A → 𝔄 𝒦_B(F)` and
  a graded ⋆-homomorphism `ψ : 𝒮 → A`, and its homotopy invariance.
-/

open scoped BoundedContinuousFunction CStarAlgebra ComplexOrder

open Filter Topology

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

universe u

/-! ### Normalizing an almost quasi-Cayley element -/

section Normalize

/-- `x ↦ (1 + x)^{-1/2} - 1`, cut off below `x = -1/2` to be continuous on `ℝ`. -/
def invSqrtFun (x : ℝ) : ℝ := (Real.sqrt (max (1 + x) (1 / 2)))⁻¹ - 1

@[fun_prop]
lemma continuous_invSqrtFun : Continuous invSqrtFun :=
  ((Real.continuous_sqrt.comp ((continuous_const.add continuous_id).max continuous_const)).inv₀
    fun _ => Real.sqrt_ne_zero'.2 (lt_max_of_lt_right (by norm_num))).sub continuous_const

@[simp]
lemma invSqrtFun_zero : invSqrtFun 0 = 0 := by
  have h : max (1 + 0 : ℝ) (1 / 2) = 1 := by norm_num
  rw [invSqrtFun, h, Real.sqrt_one, inv_one, sub_self]

/-- `(1 + g(x))² (1 + x) = 1` for `g = invSqrtFun` and `x ≥ -1/2`, written without units. -/
lemma invSqrtFun_spec {x : ℝ} (hx : -(1 / 2) ≤ x) :
    (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) + x +
      (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) * x = 0 := by
  have h1 : max (1 + x) (1 / 2) = 1 + x := max_eq_left (by linarith)
  have h2 : (0 : ℝ) < 1 + x := by linarith
  have h3 : Real.sqrt (1 + x) ≠ 0 := Real.sqrt_ne_zero'.2 h2
  have h4 : Real.sqrt (1 + x) * Real.sqrt (1 + x) = 1 + x := Real.mul_self_sqrt h2.le
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (1 + x) := ⟨_, rfl⟩
  rw [invSqrtFun, h1, ← hs]
  rw [← hs] at h3 h4
  have h5 : x = s * s - 1 := by linarith
  rw [h5]
  field_simp
  ring

variable {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]

omit [Grading E] in
/-- **Polar normalization**, for an arbitrary symmetry `σ` (additive, multiplicative and
compatible with `⋆` and with the functional calculus of the unitarity defect). If `σ(y) = y⋆`
and the unitarity defect `p = y⋆ y + y + y⋆` of `1 + y` has norm `≤ 1/2`, then
`c = y + m + y m`, `m = (1 + p)^{-1/2} - 1`, is quasi-unitary and `σ(c) = c⋆`; that is,
`(1 + y)(1 + p)^{-1/2}` is unitary and `σ`-symmetric. For `σ = ε` this is
`isQuasiCayley_normalize`. -/
theorem normalize_spec (σ : E → E) (hσadd : ∀ a b, σ (a + b) = σ a + σ b)
    (hσmul : ∀ a b, σ (a * b) = σ a * σ b) (hσzero : σ 0 = 0)
    (hσstar : ∀ a, σ (star a) = star (σ a)) {y : E} (hy : σ y = star y)
    (hσk : σ (cfcₙ invSqrtFun (star y * y + y + star y)) =
      cfcₙ invSqrtFun (σ (star y * y + y + star y)))
    (hp : ‖star y * y + y + star y‖ ≤ 1 / 2) :
    IsQuasiUnitary (y + cfcₙ invSqrtFun (star y * y + y + star y) +
      y * cfcₙ invSqrtFun (star y * y + y + star y)) ∧
    σ (y + cfcₙ invSqrtFun (star y * y + y + star y) +
      y * cfcₙ invSqrtFun (star y * y + y + star y)) =
    star (y + cfcₙ invSqrtFun (star y * y + y + star y) +
      y * cfcₙ invSqrtFun (star y * y + y + star y)) := by
  obtain ⟨p, hp_def⟩ : ∃ p : E, p = star y * y + y + star y := ⟨_, rfl⟩
  rw [← hp_def] at hp hσk ⊢
  have hpsa : IsSelfAdjoint p := by
    rw [hp_def, IsSelfAdjoint, star_add, star_add, star_mul, star_star]; abel
  have hspec : ∀ x ∈ quasispectrum ℝ p, -(1 / 2) ≤ x := fun x hx => by
    have h1 := (quasispectrum.norm_le_norm_of_mem hx).trans hp
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le x]
  obtain ⟨k, hk_def⟩ : ∃ k : E, k = cfcₙ invSqrtFun p := ⟨_, rfl⟩
  rw [← hk_def] at hσk ⊢
  have hksa : IsSelfAdjoint k := hk_def ▸ cfcₙ_predicate invSqrtFun p
  obtain ⟨M, hM_def⟩ : ∃ M : E, M = k + k + k * k := ⟨_, rfl⟩
  -- `(1 + k)² (1 + p) = 1`
  have hMp : M + p + M * p = 0 := by
    have h1 : cfcₙ (fun x : ℝ => (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) + x +
        (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) * x) p = M + p + M * p := by
      rw [cfcₙ_add (fun x : ℝ => (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) + x)
          (fun x : ℝ => (invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x) * x) p,
        cfcₙ_add (fun x : ℝ => invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x)
          (fun x : ℝ => x) p,
        cfcₙ_mul (fun x : ℝ => invSqrtFun x + invSqrtFun x + invSqrtFun x * invSqrtFun x)
          (fun x : ℝ => x) p,
        cfcₙ_add (fun x : ℝ => invSqrtFun x + invSqrtFun x)
          (fun x : ℝ => invSqrtFun x * invSqrtFun x) p,
        cfcₙ_add invSqrtFun invSqrtFun p, cfcₙ_mul invSqrtFun invSqrtFun p, cfcₙ_id' ℝ p,
        ← hk_def, ← hM_def]
    rw [← h1, ← cfcₙ_zero ℝ p]
    exact cfcₙ_congr fun x hx => invSqrtFun_spec (hspec x hx)
  have hkp : k * p = p * k := by
    have h := cfcₙ_commute_cfcₙ invSqrtFun (fun x : ℝ => x) p
    rw [cfcₙ_id' ℝ p, ← hk_def] at h
    exact h.eq
  have hpM : p + M + p * M = 0 := by
    have h2 : p * (k * k) = k * k * p := by
      rw [← mul_assoc, ← hkp, mul_assoc, ← hkp, mul_assoc]
    have : p * M = M * p := by
      rw [hM_def, mul_add, mul_add, add_mul, add_mul, h2, hkp]
    rw [this, add_comm p M]; exact hMp
  -- the same in the unitization
  obtain ⟨U, hU⟩ : ∃ U, U = uOf y := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = uOf k := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = uOf p := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = uOf M := ⟨_, rfl⟩
  have hPs : star P = P := by rw [hP, ← uOf_star, hksa.star_eq]
  have hPP : P * P = N := by rw [hP, hN, hM_def, uOf_qmul]
  have hUU : star U * U = H := by
    rw [hU, hH, ← uOf_star, ← uOf_qmul, hp_def]; congr 1; abel
  have hNH : N * H = 1 := by rw [hN, hH, ← uOf_qmul, hMp, uOf_zero]
  have hHN : H * N = 1 := by rw [hN, hH, ← uOf_qmul, hpM, uOf_zero]
  have hPH : P * H = H * P := by
    rw [hP, hH, ← uOf_qmul, ← uOf_qmul, hkp, add_comm k p]
  have hPHP : P * H * P = 1 := by rw [hPH, mul_assoc, hPP, hHN]
  -- the symmetry
  have hgp : σ p = y * star y + y + star y := by
    rw [hp_def, hσadd, hσadd, hσmul, hσstar, hy, star_star]; abel
  have hUU' : U * star U = uOf (σ p) := by
    rw [hU, ← uOf_star, ← uOf_qmul, hgp]; congr 1; abel
  have hNH' : uOf (σ M) * (U * star U) = 1 := by
    rw [hUU', ← uOf_qmul, ← hσmul, ← hσadd, ← hσadd, hMp, hσzero, uOf_zero]
  have hHN' : (U * star U) * uOf (σ M) = 1 := by
    rw [hUU', ← uOf_qmul, ← hσmul, ← hσadd, ← hσadd, hpM, hσzero, uOf_zero]
  have hUNU : U * N * star U = 1 := by
    have h1 : N * star U = star U * uOf (σ M) := by
      calc N * star U = N * star U * ((U * star U) * uOf (σ M)) := by rw [hHN', mul_one]
        _ = N * (star U * U) * (star U * uOf (σ M)) := by simp only [mul_assoc]
        _ = star U * uOf (σ M) := by rw [hUU, hNH, one_mul]
    rw [mul_assoc, h1, ← mul_assoc, hHN']
  obtain ⟨c, hc_def⟩ : ∃ c : E, c = y + k + y * k := ⟨_, rfl⟩
  rw [← hc_def]
  have hC : uOf c = U * P := by rw [hc_def, uOf_qmul, hU, hP]
  have hcu : IsQuasiUnitary c := by
    rw [isQuasiUnitary_iff_uOf, hC, star_mul, hPs]
    constructor
    · calc P * star U * (U * P) = P * (star U * U) * P := by simp only [mul_assoc]
        _ = 1 := by rw [hUU, hPHP]
    · calc U * P * (P * star U) = U * (P * P) * star U := by simp only [mul_assoc]
        _ = 1 := by rw [hPP, hUNU]
  -- conjugation by `1 + c` maps `p` to `σ(p)`, hence `k` to `σ(k)`
  have hqp : qconj c hcu p = σ p := by
    apply Unitization.inr_injective (R := ℂ)
    rw [qconj_apply, inr_qconjFun, hC]
    have e1 : ((p : E) : Unitization ℂ E) = H - 1 := by rw [hH, uOf]; abel
    have e2 : ((σ p : E) : Unitization ℂ E) = U * star U - 1 := by rw [hUU', uOf]; abel
    rw [e1, e2, star_mul, hPs]
    calc U * P * (H - 1) * (P * star U)
        = U * (P * H * P) * star U - U * (P * P) * star U := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = U * star U - 1 := by rw [hPHP, mul_one, hPP, hUNU]
  have hqk : σ k = qconj c hcu k := by
    rw [hσk, hk_def, (qconj c hcu).map_cfcₙ invSqrtFun p
      (hφ := (qconj c hcu).continuous_of_cstar) (hφa := hpsa.map (qconj c hcu)), hqp]
  refine ⟨hcu, ?_⟩
  apply uOf_injective
  have e3 : uOf (σ k) = U * P * P * (P * star U) := by
    change 1 + ((σ k : E) : Unitization ℂ E) = _
    rw [hqk, qconj_apply, inr_qconjFun, hC, star_mul, hPs]
    have e4 : ((k : E) : Unitization ℂ E) = P - 1 := by rw [hP, uOf]; abel
    rw [e4]
    calc 1 + U * P * (P - 1) * (P * star U)
        = 1 + (U * P * P * (P * star U) - U * (P * P) * star U) := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = U * P * P * (P * star U) := by rw [hPP, hUNU]; abel
  calc uOf (σ c) = uOf (star y + σ k + star y * σ k) := by
        rw [hc_def, hσadd, hσadd, hσmul, hy]
    _ = star U * (U * P * P * (P * star U)) := by rw [uOf_qmul, uOf_star, e3, hU]
    _ = (star U * U) * (P * P) * (P * star U) := by simp only [mul_assoc]
    _ = P * star U := by rw [hUU, hPP, hHN, one_mul]
    _ = uOf (star c) := by rw [uOf_star, hC, star_mul, hPs]

/-- **Polar normalization** (vault `cayley_symmetrization`, without the unitization). If
`ε(y) = y⋆` and the unitarity defect `p = y⋆ y + y + y⋆` of `1 + y` has norm `≤ 1/2`, then
`y + m + y m` is quasi-Cayley for `m = (1 + p)^{-1/2} - 1`; that is, `(1 + y)(1 + p)^{-1/2}` is a
Cayley element (`normalize_spec` with `σ = ε`). -/
theorem isQuasiCayley_normalize {y : E} (hy : grading y = star y)
    (hp : ‖star y * y + y + star y‖ ≤ 1 / 2) :
    IsQuasiCayley (y + cfcₙ invSqrtFun (star y * y + y + star y) +
      y * cfcₙ invSqrtFun (star y * y + y + star y)) := by
  have hpsa : IsSelfAdjoint (star y * y + y + star y) := by
    rw [IsSelfAdjoint, star_add, star_add, star_mul, star_star]; abel
  obtain ⟨hcu, hc⟩ := normalize_spec grading (map_add grading) (map_mul grading) (map_zero grading)
    (map_star grading) hy
    ((grading : E →⋆ₙₐ[ℂ] E).map_cfcₙ invSqrtFun _ (hφ := continuous_grading)
      (hφa := hpsa.map (grading : E →⋆ₙₐ[ℂ] E))) hp
  exact ⟨hcu.star_mul, hcu.mul_star, hc⟩

end Normalize

/-! ### Lifts of homomorphisms `𝒮 → 𝔄 D` -/

section Lifts

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D']
  [Grading D']

/-- `χ̃ : 𝒮 → C_b(T, D)` is a **lift** of `χ : 𝒮 → 𝔄 D` if `q ∘ χ̃ = χ` (vault
`asymptotic_algebra`; the family of the vault is `χ_t = ev_t ∘ χ̃`). -/
def IsLift (χt : 𝒮 →⋆ᵍ (Ray →ᵇ D)) (χ : 𝒮 →⋆ᵍ 𝔄 D) : Prop :=
  (AsymptoticAlgebra.mk D).comp χt = χ

/-- The time shift `t ↦ max t t₀` of `T = [1, ∞)`. -/
def rayMax (t₀ : Ray) : C(Ray, Ray) := ⟨fun t => max t t₀, continuous_id.max continuous_const⟩

/-- If `φ` maps the quasi-Cayley element `r` to `ψ(cayley)`, then `φ ∘ h_r = ψ` for the
homomorphism `h_r : 𝒮 → E` of `r`. -/
lemma comp_homOfQuasiCayley_eq {E : Type*} [NonUnitalCStarAlgebra E] [Grading E] {r : E}
    (hr : IsQuasiCayley r) (φ : E →⋆ᵍ D) {ψ : 𝒮 →⋆ᵍ D} (h : φ r = ψ cayley) :
    φ.comp (homOfQuasiCayley r hr) = ψ := by
  rw [comp_homOfQuasiCayley, homOfQuasiCayley_congr h (hr.map _) (isQuasiCayley_cayley.map _)]
  exact homOfQuasiCayley_map_cayley ψ

/-- The path `s ↦ s k`: a self-adjoint `k` is the value at `1` of a self-adjoint path that starts
at `0`. -/
lemma exists_isSelfAdjoint_path {k : D} (hk : IsSelfAdjoint k) :
    ∃ p : C(unitInterval, D), IsSelfAdjoint p ∧ ev 1 p = k ∧ ev 0 p = 0 :=
  ⟨⟨fun s => ((s : ℝ) : ℂ) • k, by fun_prop⟩,
    ContinuousMap.ext fun s => by
      change star (((s : ℝ) : ℂ) • k) = ((s : ℝ) : ℂ) • k
      rw [star_smul, hk.star_eq, Complex.star_def, Complex.conj_ofReal],
    by change (((1 : unitInterval) : ℝ) : ℂ) • k = k; simp,
    by change (((0 : unitInterval) : ℝ) : ℂ) • k = 0; simp⟩

/-- The analytic step of the Cayley lift theorem, for lifts with any further symmetry. Let
`y₁ ∈ C_b(T, D)` lift `w ∈ 𝔄 D` with `w⋆ w + w + w⋆ = 0`. A time shift `y` of `y₁` has unitarity
defect of norm `≤ 1/2`, and its polar normalization (`normalize_spec`) still lifts `w`. -/
theorem exists_shift_normalize_mk_eq {w : 𝔄 D} (hw : star w * w + w + star w = 0)
    {y₁ : Ray →ᵇ D} (hy₁w : AsymptoticAlgebra.mk D y₁ = w) :
    ∃ (t₀ : Ray) (y : Ray →ᵇ D), (∀ t, y t = y₁ (max t t₀)) ∧
      ‖star y * y + y + star y‖ ≤ 1 / 2 ∧
      AsymptoticAlgebra.mk D (y + cfcₙ invSqrtFun (star y * y + y + star y) +
        y * cfcₙ invSqrtFun (star y * y + y + star y)) = w := by
  -- the unitarity defect tends to zero
  have hp₁ : AsymptoticAlgebra.mk D (star y₁ * y₁ + y₁ + star y₁) = 0 := by
    rw [map_add, map_add, map_mul, map_star, hy₁w]; exact hw
  have hev : ∀ᶠ t in atTop, ‖(star y₁ * y₁ + y₁ + star y₁) t‖ ≤ 1 / 2 :=
    (AsymptoticAlgebra.mk_eq_zero_iff.1 hp₁).eventually (eventually_le_nhds (by norm_num))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  -- shift
  obtain ⟨y, hy_def⟩ : ∃ y : Ray →ᵇ D, y = y₁.compContinuous (rayMax t₀) := ⟨_, rfl⟩
  have hy_apply : ∀ t, y t = y₁ (max t t₀) := fun t => by rw [hy_def]; rfl
  have hyw : AsymptoticAlgebra.mk D y = w := by
    rw [← hy₁w, AsymptoticAlgebra.mk_eq_mk_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hy_apply, max_eq_left ht, sub_self, norm_zero]
  have hpn : ‖star y * y + y + star y‖ ≤ 1 / 2 := by
    refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun t => ?_
    change ‖star (y t) * y t + y t + star (y t)‖ ≤ 1 / 2
    rw [hy_apply]
    exact ht₀ (max t t₀) (le_max_right _ _)
  have hpw : AsymptoticAlgebra.mk D (star y * y + y + star y) = 0 := by
    rw [map_add, map_add, map_mul, map_star, hyw]; exact hw
  have hpsa : IsSelfAdjoint (star y * y + y + star y) := by
    rw [IsSelfAdjoint, star_add, star_add, star_mul, star_star]; abel
  refine ⟨t₀, y, hy_apply, hpn, ?_⟩
  have hk : AsymptoticAlgebra.mk D (cfcₙ invSqrtFun (star y * y + y + star y)) = 0 := by
    have h := (AsymptoticAlgebra.mk D).toNonUnitalStarAlgHom.map_cfcₙ invSqrtFun
      (star y * y + y + star y) (hφ := (AsymptoticAlgebra.mk D).continuous)
      (hφa := hpsa.map (AsymptoticAlgebra.mk D).toNonUnitalStarAlgHom)
    refine h.trans ?_
    change cfcₙ invSqrtFun (AsymptoticAlgebra.mk D (star y * y + y + star y)) = 0
    rw [hpw]
    exact cfcₙ_apply_zero
  rw [map_add, map_add, map_mul, hk, mul_zero, add_zero, add_zero, hyw]

/-- Every quasi-Cayley element of `𝔄 D` has a quasi-Cayley lift in `C_b(T, D)` (vault
`cayley_lift_theorem`, item 1, in terms of Cayley elements). The normalization of the vault is
performed once, in the C⋆-algebra `C_b(T, D)`, instead of pointwise in `t`. -/
theorem exists_isQuasiCayley_mk_eq {w : 𝔄 D} (hw : IsQuasiCayley w) :
    ∃ r : Ray →ᵇ D, IsQuasiCayley r ∧ AsymptoticAlgebra.mk D r = w := by
  obtain ⟨y₀, hy₀⟩ := AsymptoticAlgebra.mk_surjective (D := D) w
  -- symmetrize
  obtain ⟨y₁, hy₁_def⟩ : ∃ y₁ : Ray →ᵇ D, y₁ = (1 / 2 : ℂ) • (y₀ + star (grading y₀)) := ⟨_, rfl⟩
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  have hy₁g : grading y₁ = star y₁ := by
    rw [hy₁_def, map_smul, map_add, map_star, Grading.grading_grading, star_smul, star_add,
      star_star, hh, add_comm]
  have hy₁w : AsymptoticAlgebra.mk D y₁ = w := by
    rw [hy₁_def, map_smul, map_add, map_star, (AsymptoticAlgebra.mk D).map_grading, hy₀,
      hw.grading_eq, star_star, ← two_smul ℂ w, smul_smul]
    norm_num
  obtain ⟨t₀, y, hy_apply, hpn, hyw⟩ := exists_shift_normalize_mk_eq hw.star_mul hy₁w
  have hyg : grading y = star y := by
    ext t
    change grading (y t) = star (y t)
    rw [hy_apply]
    exact DFunLike.congr_fun hy₁g (max t t₀)
  exact ⟨_, isQuasiCayley_normalize hyg hpn, hyw⟩

/-- Vault `cayley_lift_theorem`, item 1: every graded ⋆-homomorphism `𝒮 → 𝔄 D` has a lift. -/
theorem exists_isLift (χ : 𝒮 →⋆ᵍ 𝔄 D) : ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ D), IsLift χt χ := by
  have hw : IsQuasiCayley (χ cayley) := isQuasiCayley_cayley.map χ
  obtain ⟨r, hr, hrw⟩ := exists_isQuasiCayley_mk_eq hw
  exact ⟨homOfQuasiCayley r hr, comp_homOfQuasiCayley_eq hr (AsymptoticAlgebra.mk D) hrw⟩

/-- Vault `cayley_lift_theorem`, item 2: two lifts of `χ` are, for all large `t`, joined by a
fixed-carrier homotopy of graded ⋆-homomorphisms `𝒮 → D`. -/
theorem IsLift.eventually_homotopic {χ : 𝒮 →⋆ᵍ 𝔄 D} {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ D)}
    (h : IsLift χt χ) (h' : IsLift χt' χ) :
    ∀ᶠ t in atTop, ∃ η : unitInterval → 𝒮 →⋆ᵍ D, (∀ f, Continuous fun r => η r f) ∧
      η 0 = (BoundedPath.eval t).comp χt ∧ η 1 = (BoundedPath.eval t).comp χt' := by
  have hmk : AsymptoticAlgebra.mk D (χt cayley) = AsymptoticAlgebra.mk D (χt' cayley) :=
    (DFunLike.congr_fun h cayley).trans (DFunLike.congr_fun h' cayley).symm
  have hev := (AsymptoticAlgebra.mk_eq_mk_iff.1 hmk).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 2 / 3 by norm_num))
  filter_upwards [hev] with t ht
  have ha : IsQuasiCayley (((BoundedPath.eval t).comp χt) cayley) := isQuasiCayley_cayley.map _
  have hb : IsQuasiCayley (((BoundedPath.eval t).comp χt') cayley) := isQuasiCayley_cayley.map _
  obtain ⟨a, ha_def⟩ : ∃ a : D, a = ((BoundedPath.eval t).comp χt) cayley := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : D, b = ((BoundedPath.eval t).comp χt') cayley := ⟨_, rfl⟩
  rw [← ha_def] at ha
  rw [← hb_def] at hb
  have hab : ‖b - a‖ < 2 / 3 := by rw [norm_sub_rev, ha_def, hb_def]; exact ht
  -- a quasi-Cayley path from `a` to `b`: lift `b` along `ev 1` starting from the constant path
  have hR : IsQuasiCayley (ContinuousMap.const unitInterval a) :=
    isQuasiCayley_path fun _ => ha
  obtain ⟨R₁, hR₁, hR₁1, hR₁0⟩ := exists_isQuasiCayley_lift (ev 1 : C(unitInterval, D) →⋆ᵍ D)
    (ev 0 : C(unitInterval, D) →⋆ᵍ D) (0 : D →⋆ᵍ D)
    (fun k hk _ => exists_isSelfAdjoint_path hk)
    hR hb hab rfl
  refine ⟨fun s => (ev s).comp (homOfQuasiCayley R₁ hR₁),
    fun f => (homOfQuasiCayley R₁ hR₁ f).continuous, ?_, ?_⟩
  · exact comp_homOfQuasiCayley_eq hR₁ (ev 0) (hR₁0.trans ha_def)
  · exact comp_homOfQuasiCayley_eq hR₁ (ev 1) (hR₁1.trans hb_def)

/-- Vault `cayley_lift_theorem`, item 4: `(ρ ∘ χ_t)` lifts `𝔄 ρ ∘ χ`. -/
theorem IsLift.map {χ : 𝒮 →⋆ᵍ 𝔄 D} {χt : 𝒮 →⋆ᵍ (Ray →ᵇ D)} (h : IsLift χt χ) (ρ : D →⋆ᵍ D') :
    IsLift ((BoundedPath.map ρ).comp χt) ((AsymptoticAlgebra.map ρ).comp χ) :=
  GradedHom.ext fun f => by
    change AsymptoticAlgebra.mk D' (BoundedPath.map ρ (χt f)) = AsymptoticAlgebra.map ρ (χ f)
    rw [← h]
    exact (AsymptoticAlgebra.map_mk ρ (χt f)).symm

/-- Vault `cayley_lift_theorem`, item 4: a continuous family of graded ⋆-homomorphisms lifts its
own class. -/
theorem isLift_ofHomFamily (χ : Ray → 𝒮 →⋆ᵍ D) (hχ : ∀ f, Continuous fun t => χ t f) :
    IsLift (BoundedPath.ofHomFamily χ hχ) (AsymptoticAlgebra.ofHomFamily χ hχ) := rfl

end Lifts

/-! ### The Cayley class and the induced map to `K`-theory -/

section CayleyClass

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- The cycle `(F, χ_t)`, `χ_t = ev_t ∘ χ̃`. -/
def liftCycle (F : GHilb B) (χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))) (t : Ray) : Cycle B :=
  ⟨F, (BoundedPath.eval t).comp χt⟩

/-- The segment from `t` to `t'` in `T = [1, ∞)`. -/
def raySegment (t t' : Ray) (s : unitInterval) : Ray :=
  ⟨(1 - (s : ℝ)) * t + s * t', Set.mem_Ici.2 (by
    have h1 := Set.mem_Ici.1 t.2
    have h2 := Set.mem_Ici.1 t'.2
    nlinarith [s.2.1, s.2.2, mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 h1),
      mul_nonneg s.2.1 (sub_nonneg.2 h2)])⟩

lemma continuous_raySegment (t t' : Ray) : Continuous (raySegment t t') :=
  Continuous.subtype_mk (by fun_prop) _

lemma raySegment_zero (t t' : Ray) : raySegment t t' 0 = t := Subtype.ext (by simp [raySegment])

lemma raySegment_one (t t' : Ray) : raySegment t t' 1 = t' := Subtype.ext (by simp [raySegment])

/-- For a single lift, the class `[F, χ_t]` does not depend on `t`: `s ↦ χ_{γ(s)}` is a
fixed-carrier homotopy along the segment `γ` from `t` to `t'`. -/
theorem liftCycle_equiv_time {F : GHilb B} (χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))) (t t' : Ray) :
    Cycle.Equiv (liftCycle F χt t) (liftCycle F χt t') := by
  have e := Cycle.Equiv.of_homFamily (H := F)
    ⟨fun s => (BoundedPath.eval (raySegment t t' s)).comp χt, fun f =>
      continuous_subtypeVal.comp ((χt f).continuous.comp (continuous_raySegment t t'))⟩
  change Cycle.Equiv ⟨F, (BoundedPath.eval (raySegment t t' 0)).comp χt⟩
    ⟨F, (BoundedPath.eval (raySegment t t' 1)).comp χt⟩ at e
  rwa [raySegment_zero, raySegment_one] at e

/-- Vault `cayley_lift_theorem`, item 3: the class `[F, χ_t]` does not depend on the lift or on
`t`. -/
theorem liftCycle_equiv {F : GHilb B} {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)} {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))}
    (h : IsLift χt χ) (h' : IsLift χt' χ) (t t' : Ray) :
    Cycle.Equiv (liftCycle F χt t) (liftCycle F χt' t') := by
  obtain ⟨T, η, hη, hη0, hη1⟩ := (h.eventually_homotopic h').exists
  have key : Cycle.Equiv (liftCycle F χt T) (liftCycle F χt' T) := by
    have e := Cycle.Equiv.of_homFamily (H := F)
      ⟨η, fun f => continuous_subtypeVal.comp (hη f)⟩
    change Cycle.Equiv ⟨F, η 0⟩ ⟨F, η 1⟩ at e
    rwa [hη0, hη1] at e
  exact ((liftCycle_equiv_time χt t T).trans key).trans (liftCycle_equiv_time χt' T t')

/-- The **Cayley class** `[F, χ]_𝔄 = [F, χ_t] ∈ K(B)` of a graded ⋆-homomorphism
`χ : 𝒮 → 𝔄 𝒦_B(F)` (vault `cayley_class`). -/
def cayleyClass (F : GHilb B) (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)) : K B :=
  K.mk (liftCycle F (exists_isLift χ).choose ⟨1, Set.mem_Ici.2 le_rfl⟩)

/-- The Cayley class is computed by any lift at any time. -/
theorem cayleyClass_eq {F : GHilb B} {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](F)} {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](F))}
    (h : IsLift χt χ) (t : Ray) : cayleyClass F χ = K.mk (liftCycle F χt t) :=
  K.mk_eq_mk.2 (liftCycle_equiv (exists_isLift χ).choose_spec h _ t)

/-- Vault `cayley_class`: for a continuous family `(χ_t)` of graded ⋆-homomorphisms,
`[F, [t ↦ χ_t]]_𝔄 = [F, χ_t]` for every `t`. -/
theorem cayleyClass_ofHomFamily (F : GHilb B) (χ : Ray → 𝒮 →⋆ᵍ 𝒦[B](F))
    (hχ : ∀ f, Continuous fun t => χ t f) (t : Ray) :
    cayleyClass F (AsymptoticAlgebra.ofHomFamily χ hχ) = K.mk ⟨F, χ t⟩ :=
  cayleyClass_eq (isLift_ofHomFamily χ hχ) t

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A]

/-- The map induced by an asymptotic morphism `α : A ⇝ 𝒦_B(F)`: a graded ⋆-homomorphism
`ψ : 𝒮 → A` is sent to the Cayley class `[F, α ∘ ψ]_𝔄 ∈ K(B)`. -/
def AsymptoticAlgebra.index {F : GHilb B} (α : AsymptoticHom A 𝒦[B](F)) (ψ : 𝒮 →⋆ᵍ A) : K B :=
  cayleyClass F (α.comp ψ)

end CayleyClass

/-! ### Properties of Cayley classes -/

section Properties

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- The Cayley class of a constant homomorphism is the class of the cycle. -/
theorem cayleyClass_const (G : GHilb B) (φ : 𝒮 →⋆ᵍ 𝒦[B](G)) :
    cayleyClass G ((AsymptoticAlgebra.const 𝒦[B](G)).comp φ) = K.mk ⟨G, φ⟩ :=
  cayleyClass_ofHomFamily G (fun _ => φ) (fun _ => continuous_const) ⟨1, Set.mem_Ici.2 le_rfl⟩

theorem cayleyClass_zero (G : GHilb B) : cayleyClass G 0 = 0 := by
  have h : IsLift (0 : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G))) 0 :=
    GradedHom.ext fun _ => map_zero (AsymptoticAlgebra.mk 𝒦[B](G))
  rw [cayleyClass_eq h ⟨1, Set.mem_Ici.2 le_rfl⟩]
  exact K.mk_zeroOn G

/-- Homotopy invariance of the Cayley class (vault
`asymptotic_morphism_induces_k_homomorphism_proof`, "descent through standard homotopy"): assemble
the path to `𝒮 → 𝔄 C([0,1], 𝒦_B(G))` by `exists_assemble`, lift it, and evaluate the lift at a
fixed time to obtain a fixed-carrier homotopy. -/
theorem cayleyClass_eq_of_homotopy (G : GHilb B) (χ : unitInterval → 𝒮 →⋆ᵍ 𝔄 𝒦[B](G))
    (hχ : ∀ f, Continuous fun s => χ s f) : cayleyClass G (χ 0) = cayleyClass G (χ 1) := by
  obtain ⟨χ', hχ'⟩ := exists_assemble χ hχ
  obtain ⟨Θ, hΘ⟩ := exists_isLift χ'
  have hs : ∀ s, IsLift ((BoundedPath.map (ev s)).comp Θ) (χ s) := fun s =>
    hχ' s ▸ hΘ.map (ev s)
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [cayleyClass_eq (hs 0) t, cayleyClass_eq (hs 1) t]
  exact K.mk_eq_mk.2 (Cycle.Equiv.of_homFamily (H := G)
    ⟨fun s => (BoundedPath.eval t).comp ((BoundedPath.map (ev s)).comp Θ), fun f =>
      continuous_subtypeVal.comp (Θ f t).continuous⟩)

/-- Invariance of the Cayley class under even isometries of the carrier (vault
`adjointable_isometry_invariance` and `cayley_lift_theorem`, item 4). -/
theorem cayleyClass_embCompacts {G G' : GHilb B} (j : EvenIsometry B G G')
    (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)) :
    cayleyClass G' ((AsymptoticAlgebra.map j.embCompacts).comp χ) = cayleyClass G χ := by
  obtain ⟨χt, hχt⟩ := exists_isLift χ
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [cayleyClass_eq (hχt.map j.embCompacts) t, cayleyClass_eq hχt t]
  exact K.mk_eq_mk.2 (Cycle.EssEmb.equiv (r := liftCycle G χt t) ⟨j, fun _ => rfl⟩
    (Cycle.EssEmb.refl _))

/-- The pointwise orthogonal sum of two continuous families is continuous. -/
lemma continuous_directSum_eval {G G' : GHilb B} (χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G)))
    (χt' : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G'))) (f : 𝒮) : Continuous fun s : Ray =>
      ((BoundedPath.eval s).comp χt).directSum ((BoundedPath.eval s).comp χt') f := by
  simp only [directSum_eq_add]
  exact ((EvenIsometry.inl B G G').embCompacts.continuous.comp (χt f).continuous).add
    ((EvenIsometry.inr B G G').embCompacts.continuous.comp (χt' f).continuous)

/-- The pointwise orthogonal sum of lifts of `χ` and `χ'` lifts `σ = χ ⊕ χ'`. -/
theorem IsLift.directSum {G G' : GHilb B} {χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)} {χ' : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G')}
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G))} {χt' : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[B](G'))} (hχt : IsLift χt χ)
    (hχt' : IsLift χt' χ') {σ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G.sum G')}
    (h : ∀ f, σ f = AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (χ f) +
      AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts (χ' f)) :
    IsLift (BoundedPath.ofHomFamily (fun s : Ray => ((BoundedPath.eval s).comp χt).directSum
      ((BoundedPath.eval s).comp χt')) (continuous_directSum_eval χt χt')) σ :=
  GradedHom.ext fun f => by
    have e1 : AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (χ f) =
        AsymptoticAlgebra.mk _ (BoundedPath.map (EvenIsometry.inl B G G').embCompacts (χt f)) :=
      (congrArg _ (DFunLike.congr_fun hχt f).symm).trans (AsymptoticAlgebra.map_mk _ _)
    have e2 : AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts (χ' f) =
        AsymptoticAlgebra.mk _ (BoundedPath.map (EvenIsometry.inr B G G').embCompacts (χt' f)) :=
      (congrArg _ (DFunLike.congr_fun hχt' f).symm).trans (AsymptoticAlgebra.map_mk _ _)
    have e3 : BoundedPath.ofHomFamily (fun s : Ray => ((BoundedPath.eval s).comp χt).directSum
          ((BoundedPath.eval s).comp χt')) (continuous_directSum_eval χt χt') f =
        BoundedPath.map (EvenIsometry.inl B G G').embCompacts (χt f) +
          BoundedPath.map (EvenIsometry.inr B G G').embCompacts (χt' f) :=
      BoundedContinuousFunction.ext fun s => directSum_eq_add _ _ f
    refine (congrArg (AsymptoticAlgebra.mk 𝒦[B](G.sum G')) e3).trans ?_
    refine (map_add (AsymptoticAlgebra.mk 𝒦[B](G.sum G')) _ _).trans ?_
    exact (congrArg₂ (· + ·) e1.symm e2.symm).trans (h f).symm

/-- Additivity of the Cayley class: if `σ = χ ⊕ χ'` on `G ⊕ G'`, then
`[G ⊕ G', σ]_𝔄 = [G, χ]_𝔄 + [G', χ']_𝔄`. -/
theorem cayleyClass_add {G G' : GHilb B} (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)) (χ' : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G'))
    (σ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G.sum G'))
    (h : ∀ f, σ f = AsymptoticAlgebra.map (EvenIsometry.inl B G G').embCompacts (χ f) +
      AsymptoticAlgebra.map (EvenIsometry.inr B G G').embCompacts (χ' f)) :
    cayleyClass (G.sum G') σ = cayleyClass G χ + cayleyClass G' χ' := by
  obtain ⟨χt, hχt⟩ := exists_isLift χ
  obtain ⟨χt', hχt'⟩ := exists_isLift χ'
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [cayleyClass_eq (hχt.directSum hχt' h) t, cayleyClass_eq hχt t, cayleyClass_eq hχt' t,
    K.mk_add_mk]
  rfl

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A]

/-- Homotopy invariance of the induced map. (Not a vault statement; the vault proves the cases it
needs, `family_cycle_properties` and `analytic_index_well_defined`.) -/
theorem AsymptoticAlgebra.index_eq_of_homotopy {F : GHilb B} (α : AsymptoticHom A 𝒦[B](F))
    (ψ : unitInterval → 𝒮 →⋆ᵍ A) (hψ : ∀ f, Continuous fun s => ψ s f) :
    AsymptoticAlgebra.index α (ψ 0) = AsymptoticAlgebra.index α (ψ 1) :=
  cayleyClass_eq_of_homotopy F (fun s => α.comp (ψ s)) fun f => α.continuous.comp (hψ f)

end Properties

end IndexTheory.KTheory

end
