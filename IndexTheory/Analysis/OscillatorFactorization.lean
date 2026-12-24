/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import IndexTheory.Analysis.ExteriorAlgebra
public import IndexTheory.Analysis.FourierMultipliers
public import IndexTheory.Analysis.Mehler
public import IndexTheory.Analysis.HarmonicOscillator

/-!
# Dilated Dirac and Clifford operators and the asymptotic factorization of the oscillator

Vault: `definitions/dilated_dirac_and_clifford_operators.md` (items 1–3),
`statements/oscillator_asymptotic_factorization.md` (items 1–3),
`proofs/oscillator_asymptotic_factorization_proof.md`; plain (complex) versions only.

## Model

* `ℋ n = L²(ℝⁿ, Λ_n)` is `Oscillator.ℋ n = Lp (Λ n) 2 volume`, and `L²(ℝⁿ)` is the scalar
  `Lp ℂ 2 volume` of `FourierMultipliers`.
* **Tensor products** `X ⊗ S` of an operator `X` on `L²(ℝⁿ)` and an endomorphism `S` of `Λ_n`
  are `tensorOp X S = ampl X * S.compLpL 2 volume`: `ampl X = ∑_K ι_K X π_K` is `X ⊗ 1`, acting
  componentwise in the basis `e_K` (`coordL K = π_K`, `embL v = (· ⊗ v)`), and `S.compLpL` is
  `1 ⊗ S` (pointwise). `ampl` is a unital ⋆-homomorphism (`amplHom`), hence contractive
  (`norm_ampl_le`, `norm_tensorOp_le`).
* `mulOpE Φ` is pointwise multiplication by a bounded continuous `End(Λ_n)`-valued function `Φ`
  (a unital ⋆-homomorphism `mulOpEHom` with `‖mulOpE Φ‖ ≤ ‖Φ‖`).
* `fourierMultE Φ = (𝓕 ⊗ 1)⁻¹ M_{Φ(2π ·)} (𝓕 ⊗ 1)` is the vault's `Φ(D)` (Mathlib's `𝓕`, see
  campaign design decision 3 and `FourierMult.fourierMult`).
* **Clifford symbols.** A Clifford symbol is an `ℝ`-linear `L : ℝⁿ → End(Λ_n)` with `L v`
  self-adjoint, odd and `L v ^ 2 = |v|²` (`IsCliffordSymbol`); `c(x) = cSym n x = c₊(x)` and
  `d(ξ) = dSym n ξ = i c₋(ξ) = ∑ ξ_j δ_j`. The scalar Clifford calculus is
  `f(L v) = cliffordFun L f v = f₀(|v|) + f₁(|v|) L v / |v|` (`f(0)` at `v = 0`, automatically,
  as `f₁(0) = 0`), a ⋆-homomorphism `cliffordHom L hL v : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] End(Λ_n)`,
  continuous in `v`.
* `f(C_t) = calcC n t f`: multiplication by `x ↦ f(c(x)/t)`; `f(D_t) = calcD n t f`, the Fourier
  conjugate of multiplication by `ξ ↦ f(d(ξ)/t)`. Both are ⋆-homomorphisms
  `C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n)`, defined for every real `t` (for `t = 0` the junk value
  `f(0)` results).
* The explicit formulas `calcC_eq`, `calcD_eq`:
  `f(C_t) = M_{g₀(·/t)} ⊗ 1 + ∑_j M_{g_j(·/t)} ⊗ c(e_j)` and
  `f(D_t) = g₀(t⁻¹D) ⊗ 1 + ∑_j g_j(t⁻¹D) ⊗ δ_j`, with `g₀ = evenC0 f`, `g_j = oddC0 f j`.
* `uC0`, `vC0` are `u(x) = e^{-x²}`, `v(x) = x e^{-x²}` in `C₀(ℝ, ℂ)` (same formulas as
  `SpectralGenerators.u`, `.v`).

## Proof route for item 3

As in the vault proof, with `s = t⁻²`, `a = tanh s`, `b = sinh(2s)/2`, `λ = a/s`, `μ = b/s`
(`lamT`, `muT`, both `→ 1`), `g_β(x) = e^{-βx²}` (`gaussC0`), `xg_β(x) = x e^{-βx²}`
(`xgaussC0`) and `E_s = e^{-s(2N-n)}` (`expDeg`):
* `u(t⁻¹B) = e^{-sH} ⊗ E_s` on the basis `h_α ⊗ e_I` (`oscCalc_gauss_eq`), hence by Mehler
  `u(t⁻¹B) = g_{λ/2}(C_t) g_μ(D_t) g_{λ/2}(C_t) E_s` (`oscCalcScaled_u_eq_mehler`);
* `v(t⁻¹B) = xg_{λ/2}(C_t) g_μ(D_t) g_{λ/2}(C_t) E_s + g_{λ/2}(C_t) xg_μ(D_t) g_{λ/2}(C_t) E_s
  + i a · xg_{λ/2}(Ĉ_t) g_μ(D_t) g_{λ/2}(C_t) E_s` (`oscCalcScaled_v_eq`, with `Ĉ_t` the
  multiplication calculus of `ĉ(x) = i c₋(x)`), checked on `h_α ⊗ e_I` using the item-4
  identity `v(t⁻¹B) = t⁻¹ B u(t⁻¹B)` of the oscillator calculus (`oscCalc_mul_id`), `B = C + D`
  on the explicit Schwartz representative `W_a e^{bΔ} W_a h_α ⊗ e_I` (`B_tensorS`), the product
  rule (`lineDeriv_smulLeft_gaussianBCF`) and `∂_j e^{bΔ} = i (ξ_j e^{-b|ξ|²})(D)`
  (`lineDeriv_heat`);
* the parameters are replaced by their limits using the contractivity of the ⋆-homomorphisms
  `f ↦ f(C_t)`, `f ↦ f(D_t)` and the norm continuity of `β ↦ g_β, xg_β` (`continuousAt_gaussC0`,
  `continuousAt_xgaussC0`), `E_s → 1` and `a → 0`; the factors are then reordered by item 2.

## Deviations

* `t` is an arbitrary real number in the definitions; the vault's `t > 0` appears as hypotheses
  (continuity on `(0, ∞)`) or through the filter `atTop`.
* Gradedness is stated as `γ X(f) γ = X(g)` for every `g ∈ C₀` with `g(x) = f(-x)` (as in
  `Oscillator.gradingH_mul_oscCalc_mul_gradingH'`).
* Item 2 is stated for `f`, `g` with `f(-x) = (-1)^p f(x)` and `g(-x) = (-1)^q g(x)`, with sign
  `(-1)^{pq}`.
* `n = 0` is allowed.
* Real versions (Real structures, complex conjugation `J`) are omitted.
* The spectral algebra `𝒮` and its generators `u`, `v` are modelled by `C₀(ℝ, ℂ)` with the local
  `uC0`, `vC0` (the K-theory files may not be imported); `uC0`, `vC0` have literally the same
  formulas as `SpectralGenerators.u`, `.v`, so the identification is `ext; rfl`.
* `𝓕 ⊗ 1` is realized as `ampl 𝓕` (componentwise Fourier transform), not as Mathlib's
  vector-valued `L²` Fourier transform.
* Continuity of the scalar Clifford calculus is stated in `x` (`continuous_cliffordFun`);
  continuity in `t` is stated at operator level (`continuousOn_calcC`, `continuousOn_calcD`).
* The Clifford calculus is set up for a general Clifford symbol `L` (`IsCliffordSymbol`);
  `c` and `d` are the instances `cSym`, `dSym`. The position-side calculus of `ĉ = i c₋`
  (`posCalc isCliffordSymbol_dSym`) is used for the error term in item 3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ZeroAtInfty InnerProductSpace SchwartzMap ComplexConjugate

namespace IndexTheory.Analysis.OscFactor

open IndexTheory.Analysis.Exterior IndexTheory.Analysis.FourierMult IndexTheory.Analysis.Mehler
  IndexTheory.Analysis.Oscillator

/-- `L²(ℝⁿ)` (local notation only). -/
local notation "L²(" n ")" =>
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

variable {n : ℕ}

/-! ### Even and odd parts -/

theorem evenPart_add (f g : ℝ → ℂ) (r : ℝ) :
    evenPart (f + g) r = evenPart f r + evenPart g r := by
  simp only [evenPart, Pi.add_apply]; ring

theorem oddPart_add (f g : ℝ → ℂ) (r : ℝ) : oddPart (f + g) r = oddPart f r + oddPart g r := by
  simp only [oddPart, Pi.add_apply]; ring

theorem evenPart_smul (c : ℂ) (f : ℝ → ℂ) (r : ℝ) : evenPart (c • f) r = c * evenPart f r := by
  simp only [evenPart, Pi.smul_apply, smul_eq_mul]; ring

theorem oddPart_smul (c : ℂ) (f : ℝ → ℂ) (r : ℝ) : oddPart (c • f) r = c * oddPart f r := by
  simp only [oddPart, Pi.smul_apply, smul_eq_mul]; ring

theorem evenPart_mul (f g : ℝ → ℂ) (r : ℝ) :
    evenPart (f * g) r = evenPart f r * evenPart g r + oddPart f r * oddPart g r := by
  simp only [evenPart, oddPart, Pi.mul_apply]; ring

theorem oddPart_mul (f g : ℝ → ℂ) (r : ℝ) :
    oddPart (f * g) r = evenPart f r * oddPart g r + oddPart f r * evenPart g r := by
  simp only [evenPart, oddPart, Pi.mul_apply]; ring

theorem evenPart_star (f : ℝ → ℂ) (r : ℝ) :
    evenPart (fun x => conj (f x)) r = conj (evenPart f r) := by
  simp only [evenPart, map_div₀, map_add, map_ofNat]

theorem oddPart_star (f : ℝ → ℂ) (r : ℝ) :
    oddPart (fun x => conj (f x)) r = conj (oddPart f r) := by
  simp only [oddPart, map_div₀, map_sub, map_ofNat]

theorem evenPart_neg (f : ℝ → ℂ) (r : ℝ) : evenPart (fun x => f (-x)) r = evenPart f r := by
  simp only [evenPart, neg_neg]; ring

theorem oddPart_neg (f : ℝ → ℂ) (r : ℝ) : oddPart (fun x => f (-x)) r = -oddPart f r := by
  simp only [oddPart, neg_neg]; ring

/-! ### Clifford symbols and the scalar Clifford calculus (vault item 1) -/

/-- A Clifford symbol: an `ℝ`-linear map `L : ℝⁿ → End(Λ_n)` such that each `L v` is
self-adjoint and odd with `L v ^ 2 = |v|²`. -/
structure IsCliffordSymbol (L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)) : Prop where
  isSelfAdjoint : ∀ v, IsSelfAdjoint (L v)
  mul_self : ∀ v, L v * L v = ((‖v‖ ^ 2 : ℝ) : ℂ) • 1
  odd : ∀ v, grading n * L v = -(L v * grading n)

variable (n) in
/-- The Clifford symbol `c(x) = ∑ⱼ x_j c(e_j)` with `c(e_j) = c₊(e_j)` (vault
`dilated_dirac_and_clifford_operators`, item 1). -/
def cSym : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := cPlus n

variable (n) in
/-- The Clifford symbol `d(ξ) = ∑ⱼ ξ_j δ_j = i c₋(ξ)` with `δ_j = i ĉ(e_j) = i c₋(e_j)`
(vault `dilated_dirac_and_clifford_operators`, item 1). -/
def dSym : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n) := Complex.I • cMinus n

/-- `δ_j = i c₋(e_j)`. -/
def delta (j : Fin n) : Λ n →L[ℂ] Λ n := Complex.I • cMinus n (stdVec j)

theorem dSym_stdVec (j : Fin n) : dSym n (stdVec j) = delta j := rfl

/-- `c(e_k) δ_j = -δ_j c(e_k)`. -/
theorem cSym_mul_dSym (j k : Fin n) :
    cPlus n (stdVec k) * dSym n (stdVec j) = -(dSym n (stdVec j) * cPlus n (stdVec k)) := by
  have h := cPlus_cMinus_anticomm (stdVec k) (stdVec j)
  rw [dSym, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left h

theorem compLpL_neg (S : Λ n →L[ℂ] Λ n) :
    (-S).compLpL 2 (volume : Measure (V n)) = -S.compLpL 2 volume := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [(-S).coeFn_compLpL (p := 2) (μ := volume) ξ,
    S.coeFn_compLpL (p := 2) (μ := volume) ξ, Lp.coeFn_neg (S.compLpL 2 volume ξ)]
    with x h1 h2 h3
  rw [_root_.neg_apply, h3, Pi.neg_apply, h1, h2, _root_.neg_apply]

theorem cSym_eq_sum (x : V n) : cSym n x = ∑ j, ((x j : ℝ) : ℂ) • cSym n (stdVec j) :=
  cPlus_eq_sum x

theorem dSym_eq_sum (ξ : V n) : dSym n ξ = ∑ j, ((ξ j : ℝ) : ℂ) • delta j := by
  rw [dSym, LinearMap.smul_apply, cMinus_eq_sum ξ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [delta, smul_comm]

/-- `c(x)` is a Clifford symbol: odd, self-adjoint, with `c(x)² = |x|²`. -/
theorem isCliffordSymbol_cSym : IsCliffordSymbol (cSym n) where
  isSelfAdjoint v := star_cPlus v
  mul_self v := by
    have h := cPlus_anticomm v v
    rw [real_inner_self_eq_norm_sq] at h
    have h2 : (2 : ℂ) • (cSym n v * cSym n v) = (2 : ℂ) • (((‖v‖ ^ 2 : ℝ) : ℂ) • 1) := by
      rw [two_smul, cSym, h, smul_smul]; congr 1; push_cast; ring
    exact smul_right_injective _ two_ne_zero h2
  odd v := grading_mul_cPlus v

/-- `d(ξ)` is a Clifford symbol: odd, self-adjoint, with `d(ξ)² = |ξ|²`. -/
theorem isCliffordSymbol_dSym : IsCliffordSymbol (dSym n) where
  isSelfAdjoint v := by
    rw [IsSelfAdjoint, dSym, LinearMap.smul_apply, star_smul, star_cMinus, Complex.star_def,
      Complex.conj_I, neg_smul, smul_neg, neg_neg]
  mul_self v := by
    have h := cMinus_anticomm v v
    rw [real_inner_self_eq_norm_sq] at h
    have h2 : (2 : ℂ) • (cMinus n v * cMinus n v) = (2 : ℂ) • (-(((‖v‖ ^ 2 : ℝ) : ℂ) • 1)) := by
      rw [two_smul, h, ← neg_smul, smul_smul]; congr 1; push_cast; ring
    have h3 := smul_right_injective _ two_ne_zero h2
    rw [dSym, LinearMap.smul_apply, smul_mul_smul_comm, Complex.I_mul_I, h3, neg_one_smul,
      neg_neg]
  odd v := by
    rw [dSym, LinearMap.smul_apply, mul_smul_comm, grading_mul_cMinus, smul_mul_assoc, smul_neg]

/-- The scalar Clifford calculus `f(L v) = f₀(|v|) + f₁(|v|) L v / |v|` (which is `f(0)` at
`v = 0`, as `f₁(0) = 0`). Vault `dilated_dirac_and_clifford_operators`, item 1. -/
def cliffordFun (L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)) (f : ℝ → ℂ) (v : V n) : Λ n →L[ℂ] Λ n :=
  evenPart f ‖v‖ • 1 + (oddPart f ‖v‖ * ((‖v‖ : ℝ) : ℂ)⁻¹) • L v

theorem cliffordFun_zero (L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)) (f : ℝ → ℂ) :
    cliffordFun L f 0 = f 0 • 1 := by
  simp [cliffordFun, evenPart_zero]

theorem smul_one_add_smul_mul {T : Λ n →L[ℂ] Λ n} {r2 : ℂ} (hT : T * T = r2 • 1)
    (a b c d : ℂ) :
    (a • 1 + b • T) * (c • 1 + d • T) = (a * c + b * d * r2) • 1 + (a * d + b * c) • T := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hT, smul_smul]
  module

/-- The scalar Clifford calculus at a point `v` is a ⋆-homomorphism `C₀(ℝ, ℂ) → End(Λ_n)`.
Vault `dilated_dirac_and_clifford_operators`, item 1 (via `scalar_clifford_homomorphisms`). -/
def cliffordHom {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (v : V n) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (Λ n →L[ℂ] Λ n) where
  toFun f := cliffordFun L f v
  map_smul' c f := by
    simp only [cliffordFun, FunLike.coe_smul, evenPart_smul, oddPart_smul,
      MonoidHom.id_apply, smul_add, smul_smul, mul_assoc]
  map_zero' := by simp [cliffordFun, evenPart, oddPart]
  map_add' f g := by
    simp only [cliffordFun, FunLike.coe_add, evenPart_add, oddPart_add, add_mul,
      add_smul]
    abel
  map_mul' f g := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [cliffordFun_zero, FunLike.coe_mul, Pi.mul_apply,
        smul_mul_smul_comm, mul_one]
    · have hr : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
      simp only [cliffordFun]
      rw [smul_one_add_smul_mul (hL.mul_self v)]
      simp only [FunLike.coe_mul, evenPart_mul, oddPart_mul]
      congr 2
      · push_cast; field_simp
      · ring
  map_star' f := by
    simp only [cliffordFun, star_add, star_smul, star_one, (hL.isSelfAdjoint v).star_eq]
    have h1 : evenPart (⇑(star f)) ‖v‖ = star (evenPart f ‖v‖) := evenPart_star f ‖v‖
    have h2 : oddPart (⇑(star f)) ‖v‖ = star (oddPart f ‖v‖) := oddPart_star f ‖v‖
    rw [h1, h2, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem cliffordHom_apply {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (v : V n)
    (f : C₀(ℝ, ℂ)) : cliffordHom hL v f = cliffordFun L f v := rfl

/-- The scalar Clifford calculus is graded: `γ f(L v) γ = (f ∘ (-·))(L v)`. -/
theorem grading_cliffordFun {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L)
    (f : ℝ → ℂ) (v : V n) :
    grading n * cliffordFun L f v * grading n = cliffordFun L (fun x => f (-x)) v := by
  have h1 : grading n * L v * grading n = -L v := by
    rw [hL.odd v, neg_mul, mul_assoc, grading_mul_self, mul_one]
  have h2 : grading n * grading n = 1 := grading_mul_self
  simp only [cliffordFun, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h2,
    evenPart_neg, oddPart_neg, h1]
  rw [neg_mul, neg_smul, smul_neg]

theorem tendsto_evenPart_atTop (f : C₀(ℝ, ℂ)) : Tendsto (evenPart f) atTop (𝓝 0) := by
  have h1 : Tendsto f atTop (𝓝 0) := f.zero_at_infty'.mono_left atTop_le_cocompact
  have h2 : Tendsto (fun x : ℝ => f (-x)) atTop (𝓝 0) :=
    (f.zero_at_infty'.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have := (h1.add h2).div_const 2
  rw [add_zero, zero_div] at this
  exact this

theorem tendsto_oddPart_atTop (f : C₀(ℝ, ℂ)) : Tendsto (oddPart f) atTop (𝓝 0) := by
  have h1 : Tendsto f atTop (𝓝 0) := f.zero_at_infty'.mono_left atTop_le_cocompact
  have h2 : Tendsto (fun x : ℝ => f (-x)) atTop (𝓝 0) :=
    (f.zero_at_infty'.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have := (h1.sub h2).div_const 2
  rw [sub_zero, zero_div] at this
  exact this

theorem continuous_evenPart (f : C₀(ℝ, ℂ)) : Continuous (evenPart f) := by
  have := f.continuous; unfold evenPart; fun_prop

theorem continuous_oddPart (f : C₀(ℝ, ℂ)) : Continuous (oddPart f) := by
  have := f.continuous; unfold oddPart; fun_prop

theorem norm_oddFun_le (f : ℝ → ℂ) (j : Fin n) (v : V n) :
    ‖oddPart f ‖v‖ * ((‖v‖ : ℝ) : ℂ)⁻¹ * ((v j : ℝ) : ℂ)‖ ≤ ‖oddPart f ‖v‖‖ := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, norm_norm, mul_assoc]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rcases eq_or_ne ‖v‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact PiLp.norm_apply_le v j

theorem continuous_oddFun (f : C₀(ℝ, ℂ)) (j : Fin n) :
    Continuous fun v : V n => oddPart f ‖v‖ * ((‖v‖ : ℝ) : ℂ)⁻¹ * ((v j : ℝ) : ℂ) := by
  have ho := continuous_oddPart f
  rw [continuous_iff_continuousAt]
  intro v₀
  rcases eq_or_ne v₀ 0 with rfl | hv
  · rw [ContinuousAt]
    have h0 : oddPart f ‖(0 : V n)‖ * ((‖(0 : V n)‖ : ℝ) : ℂ)⁻¹ * (((0 : V n) j : ℝ) : ℂ) = 0 := by
      simp
    rw [h0]
    refine squeeze_zero_norm (fun v => norm_oddFun_le f j v) ?_
    have : Tendsto (fun v : V n => oddPart f ‖v‖) (𝓝 0) (𝓝 (oddPart f ‖(0 : V n)‖)) :=
      (ho.comp continuous_norm).tendsto 0
    simpa [oddPart_zero] using this.norm
  · have hn : ((‖v₀‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
    exact ((ho.comp continuous_norm).continuousAt.mul
      ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.inv₀ hn)).mul (by fun_prop)

/-- The even coefficient `g₀(v) = f₀(|v|)` of the Clifford calculus, in `C₀(ℝⁿ)`. -/
def evenC0 (f : C₀(ℝ, ℂ)) : C₀(V n, ℂ) where
  toFun v := evenPart f ‖v‖
  continuous_toFun := (continuous_evenPart f).comp continuous_norm
  zero_at_infty' := (tendsto_evenPart_atTop f).comp tendsto_norm_cocompact_atTop

/-- The odd coefficients `g_j(v) = f₁(|v|) v_j / |v|` (`g_j(0) = 0`), in `C₀(ℝⁿ)`. -/
def oddC0 (f : C₀(ℝ, ℂ)) (j : Fin n) : C₀(V n, ℂ) where
  toFun v := oddPart f ‖v‖ * ((‖v‖ : ℝ) : ℂ)⁻¹ * ((v j : ℝ) : ℂ)
  continuous_toFun := continuous_oddFun f j
  zero_at_infty' := squeeze_zero_norm (fun v => norm_oddFun_le f j v)
    (((tendsto_oddPart_atTop f).comp tendsto_norm_cocompact_atTop).norm.trans (by simp))

theorem evenC0_apply (f : C₀(ℝ, ℂ)) (v : V n) : evenC0 f v = evenPart f ‖v‖ := rfl

theorem oddC0_apply (f : C₀(ℝ, ℂ)) (j : Fin n) (v : V n) :
    oddC0 f j v = oddPart f ‖v‖ * ((‖v‖ : ℝ) : ℂ)⁻¹ * ((v j : ℝ) : ℂ) := rfl

/-- `f(L v) = g₀(v) + ∑ⱼ g_j(v) L(e_j)`. -/
theorem cliffordFun_eq_sum (L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)) (f : C₀(ℝ, ℂ)) (v : V n) :
    cliffordFun L f v = evenC0 f v • 1 + ∑ j, oddC0 f j v • L (stdVec j) := by
  have hLv : L v = ∑ j, ((v j : ℝ) : ℂ) • L (stdVec j) := by
    calc L v = L (∑ j, v j • stdVec j) := by rw [← eq_sum_stdVec v]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← Complex.coe_smul]
  rw [cliffordFun, hLv, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]; rfl

/-- `v ↦ f(L v)` is continuous. Vault `dilated_dirac_and_clifford_operators`, item 1. -/
theorem continuous_cliffordFun (L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)) (f : C₀(ℝ, ℂ)) :
    Continuous (cliffordFun L f) := by
  rw [show cliffordFun L f = fun v => evenC0 f v • (1 : Λ n →L[ℂ] Λ n) +
    ∑ j, oddC0 f j v • L (stdVec j) from funext (cliffordFun_eq_sum L f)]
  exact ((evenC0 f).continuous.smul continuous_const).add
    (continuous_finsetSum _ fun j _ => (oddC0 f j).continuous.smul continuous_const)

theorem norm_cliffordFun_le {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L)
    (f : C₀(ℝ, ℂ)) (v : V n) : ‖cliffordFun L f v‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (cliffordHom hL v) f

/-- `v ↦ f(L v)` as a bounded continuous function. -/
def cliffordBCF {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (f : C₀(ℝ, ℂ)) :
    V n →ᵇ (Λ n →L[ℂ] Λ n) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (cliffordFun L f) (continuous_cliffordFun L f)
    ‖f‖ (norm_cliffordFun_le hL f)

theorem cliffordBCF_apply {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L)
    (f : C₀(ℝ, ℂ)) (v : V n) : cliffordBCF hL f v = cliffordFun L f v := rfl

/-- `f ↦ (v ↦ f(L v))` as a ⋆-homomorphism into bounded continuous functions. -/
def cliffordSymbolHom {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (V n →ᵇ (Λ n →L[ℂ] Λ n)) where
  toFun f := cliffordBCF hL f
  map_smul' c f := by ext1 v; exact map_smul (cliffordHom hL v) c f
  map_zero' := by ext1 v; exact map_zero (cliffordHom hL v)
  map_add' f g := by ext1 v; exact map_add (cliffordHom hL v) f g
  map_mul' f g := by ext1 v; exact map_mul (cliffordHom hL v) f g
  map_star' f := by ext1 v; exact map_star (cliffordHom hL v) f

/-- Rescaling `Φ ↦ Φ(c ·)` of bounded continuous `End(Λ_n)`-valued functions. -/
def rescaleE (c : ℝ) (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : V n →ᵇ (Λ n →L[ℂ] Λ n) :=
  Φ.compContinuous ⟨fun x => c • x, by fun_prop⟩

theorem rescaleE_apply (c : ℝ) (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) (x : V n) :
    rescaleE c Φ x = Φ (c • x) := rfl

theorem rescaleE_one (c : ℝ) : rescaleE c (1 : V n →ᵇ (Λ n →L[ℂ] Λ n)) = 1 := rfl

theorem rescaleE_mul (c : ℝ) (Φ Ψ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    rescaleE c (Φ * Ψ) = rescaleE c Φ * rescaleE c Ψ := rfl

theorem rescaleE_zero (c : ℝ) : rescaleE c (0 : V n →ᵇ (Λ n →L[ℂ] Λ n)) = 0 := rfl

theorem rescaleE_add (c : ℝ) (Φ Ψ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    rescaleE c (Φ + Ψ) = rescaleE c Φ + rescaleE c Ψ := rfl

theorem rescaleE_star (c : ℝ) (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    rescaleE c (star Φ) = star (rescaleE c Φ) := rfl

theorem rescaleE_algebraMap (c : ℝ) (a : ℂ) :
    rescaleE c (algebraMap ℂ (V n →ᵇ (Λ n →L[ℂ] Λ n)) a) =
      algebraMap ℂ (V n →ᵇ (Λ n →L[ℂ] Λ n)) a := rfl

/-- Rescaling as a unital ⋆-homomorphism. -/
def rescaleEHom (c : ℝ) : (V n →ᵇ (Λ n →L[ℂ] Λ n)) →⋆ₐ[ℂ] (V n →ᵇ (Λ n →L[ℂ] Λ n)) where
  toFun := rescaleE c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-! ### Componentwise operators on `ℋ_n = L²(ℝⁿ) ⊗ Λ_n` -/

theorem coeFn_finsetSum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E p μ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Lp.coeFn_add _ _).trans (EventuallyEq.rfl.add ih)

/-- The coordinate `π_K : ℋ_n → L²(ℝⁿ)`, `ξ ↦ ξ_K`. -/
def coordL (K : Finset (Fin n)) : ℋ n →L[ℂ] L²(n) :=
  (EuclideanSpace.proj K : Λ n →L[ℂ] ℂ).compLpL 2 volume

/-- The embedding `L²(ℝⁿ) → ℋ_n`, `f ↦ f ⊗ v`. -/
def embL (v : Λ n) : L²(n) →L[ℂ] ℋ n :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 volume

theorem coeFn_coordL (K : Finset (Fin n)) (ξ : ℋ n) :
    (coordL K ξ : V n → ℂ) =ᵐ[volume] fun x => ξ x K := by
  filter_upwards [(EuclideanSpace.proj K : Λ n →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := volume) ξ]
    with x hx
  rw [coordL, hx]; rfl

theorem coeFn_embL (v : Λ n) (f : L²(n)) :
    (embL v f : V n → Λ n) =ᵐ[volume] fun x => f x • v := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLpL (p := 2)
    (μ := volume) f] with x hx
  rw [embL, hx, ContinuousLinearMap.toSpanSingleton_apply]

theorem coordL_embL (K : Finset (Fin n)) (v : Λ n) (f : L²(n)) :
    coordL K (embL v f) = v K • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_coordL K (embL v f), coeFn_embL v f, Lp.coeFn_smul (v K) f]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp [mul_comm]

theorem sum_basisVec (y : Λ n) : ∑ K, y K • basisVec K = y := by
  ext L
  simp [basisVec_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- An element of `ℋ_n` is determined by its coordinates. -/
theorem ae_eq_of_coordL {ξ : ℋ n} {F : V n → Λ n}
    (h : ∀ K, (coordL K ξ : V n → ℂ) =ᵐ[volume] fun x => F x K) :
    (ξ : V n → Λ n) =ᵐ[volume] F := by
  have h' : ∀ K, ∀ᵐ x ∂(volume : Measure (V n)), ξ x K = F x K := fun K => by
    filter_upwards [h K, coeFn_coordL K ξ] with x h1 h2
    rw [← h1, h2]
  filter_upwards [ae_all_iff.2 h'] with x hx
  ext K; exact hx K

theorem ext_coordL {ξ η : ℋ n} (h : ∀ K, coordL K ξ = coordL K η) : ξ = η := by
  refine Lp.ext (ae_eq_of_coordL fun K => ?_)
  rw [h K]; exact coeFn_coordL K η

theorem sum_embL_coordL (ξ : ℋ n) : ∑ K, embL (basisVec K) (coordL K ξ) = ξ := by
  refine ext_coordL fun K => ?_
  simp only [map_sum, coordL_embL, basisVec_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem inner_embL_basisVec (ξ : ℋ n) (K : Finset (Fin n)) (f : L²(n)) :
    ⟪ξ, embL (basisVec K) f⟫_ℂ = ⟪coordL K ξ, f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_embL (basisVec K) f, coeFn_coordL K ξ] with x h1 h2
  rw [h1, h2, inner_smul_right, ← inner_conj_symm, ← apply_eq_inner]
  simp [mul_comm]

theorem inner_eq_sum_coordL (ξ η : ℋ n) : ⟪ξ, η⟫_ℂ = ∑ K, ⟪coordL K ξ, coordL K η⟫_ℂ := by
  conv_lhs => rw [← sum_embL_coordL η]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun K _ => inner_embL_basisVec ξ K _

/-- The amplification `X ⊗ 1 = ∑_K ι_K X π_K` of an operator `X` on `L²(ℝⁿ)`. -/
def ampl (X : L²(n) →L[ℂ] L²(n)) : ℋ n →L[ℂ] ℋ n :=
  ∑ K, embL (basisVec K) ∘L X ∘L coordL K

theorem coordL_ampl (K : Finset (Fin n)) (X : L²(n) →L[ℂ] L²(n)) (ξ : ℋ n) :
    coordL K (ampl X ξ) = X (coordL K ξ) := by
  simp only [ampl, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    coordL_embL, basisVec_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `X ↦ X ⊗ 1` is a unital ⋆-homomorphism. -/
def amplHom (n : ℕ) : (L²(n) →L[ℂ] L²(n)) →⋆ₐ[ℂ] (ℋ n →L[ℂ] ℋ n) where
  toFun := ampl
  map_one' := by
    ext1 ξ; refine ext_coordL fun K => ?_
    rw [coordL_ampl]; rfl
  map_mul' X Y := by
    ext1 ξ; refine ext_coordL fun K => ?_
    simp only [mul_apply_eq_comp, coordL_ampl]
  map_zero' := by
    ext1 ξ; refine ext_coordL fun K => ?_
    simp [coordL_ampl]
  map_add' X Y := by
    ext1 ξ; refine ext_coordL fun K => ?_
    simp [coordL_ampl]
  commutes' c := by
    ext1 ξ; refine ext_coordL fun K => ?_
    simp [coordL_ampl, Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [inner_eq_sum_coordL, inner_eq_sum_coordL]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [coordL_ampl, coordL_ampl, ContinuousLinearMap.adjoint_inner_left]

theorem amplHom_apply (X : L²(n) →L[ℂ] L²(n)) : amplHom n X = ampl X := rfl

theorem norm_ampl_le (X : L²(n) →L[ℂ] L²(n)) : ‖ampl X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (amplHom n) X

theorem apply_eq_sum_basisVec (S : Λ n →L[ℂ] Λ n) (y : Λ n) (K : Finset (Fin n)) :
    S y K = ∑ L, S (basisVec L) K * y L := by
  conv_lhs => rw [← sum_basisVec y]
  simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, mul_comm]

theorem coordL_compLpL (K : Finset (Fin n)) (S : Λ n →L[ℂ] Λ n) (ξ : ℋ n) :
    coordL K (S.compLpL 2 volume ξ) = ∑ L, S (basisVec L) K • coordL L ξ := by
  refine Lp.ext ?_
  have hL : ∀ L, (⇑(S (basisVec L) K • coordL L ξ) : V n → ℂ) =ᵐ[volume]
      fun x => S (basisVec L) K * ξ x L := fun L => by
    filter_upwards [Lp.coeFn_smul (S (basisVec L) K) (coordL L ξ), coeFn_coordL L ξ]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [coeFn_coordL K (S.compLpL 2 volume ξ), S.coeFn_compLpL (p := 2) (μ := volume) ξ,
    coeFn_finsetSum Finset.univ (fun L => S (basisVec L) K • coordL L ξ), ae_all_iff.2 hL]
    with x h1 h2 h3 h4
  rw [h1, h3, h2, Finset.sum_apply, apply_eq_sum_basisVec]
  exact Finset.sum_congr rfl fun L _ => (h4 L).symm

/-- `X ⊗ 1` commutes with `1 ⊗ S`. -/
theorem ampl_mul_compLpL (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n) :
    ampl X * S.compLpL 2 volume = S.compLpL 2 volume * ampl X := by
  ext1 ξ; refine ext_coordL fun K => ?_
  simp only [mul_apply_eq_comp, coordL_ampl, coordL_compLpL, map_sum, map_smul]

theorem ampl_embL (X : L²(n) →L[ℂ] L²(n)) (v : Λ n) (f : L²(n)) :
    ampl X (embL v f) = embL v (X f) := by
  refine ext_coordL fun K => ?_
  rw [coordL_ampl, coordL_embL, coordL_embL, map_smul]

theorem compLpL_embL (S : Λ n →L[ℂ] Λ n) (v : Λ n) (f : L²(n)) :
    S.compLpL 2 volume (embL v f) = embL (S v) f := by
  refine Lp.ext ?_
  filter_upwards [S.coeFn_compLpL (p := 2) (μ := volume) (embL v f), coeFn_embL v f,
    coeFn_embL (S v) f] with x h1 h2 h3
  rw [h1, h2, h3, map_smul]

theorem embL_smul (c : ℂ) (v : Λ n) (f : L²(n)) : embL (c • v) f = c • embL v f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_embL (c • v) f, coeFn_embL v f, Lp.coeFn_smul c (embL v f)]
    with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_comm]

theorem coeFn_ampl_mulOp (φ : V n →ᵇ ℂ) (ξ : ℋ n) :
    (ampl (mulOp φ) ξ : V n → Λ n) =ᵐ[volume] fun x => φ x • ξ x := by
  refine ae_eq_of_coordL fun K => ?_
  rw [coordL_ampl]
  filter_upwards [coeFn_mulOp φ (coordL K ξ), coeFn_coordL K ξ] with x h1 h2
  rw [h1, h2]; rfl

theorem continuous_ampl : Continuous (ampl : (L²(n) →L[ℂ] L²(n)) → (ℋ n →L[ℂ] ℋ n)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun X Y => ?_)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← amplHom_apply, ← amplHom_apply,
    ← map_sub, amplHom_apply]
  exact norm_ampl_le _

/-- The tensor product `X ⊗ S = (X ⊗ 1)(1 ⊗ S)` of an operator `X` on `L²(ℝⁿ)` and an
endomorphism `S` of `Λ_n`, acting on `ℋ_n = L²(ℝⁿ) ⊗ Λ_n`. -/
def tensorOp (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n) : ℋ n →L[ℂ] ℋ n :=
  ampl X * S.compLpL 2 volume

theorem tensorOp_embL (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n) (v : Λ n) (f : L²(n)) :
    tensorOp X S (embL v f) = embL (S v) (X f) := by
  rw [tensorOp, mul_apply_eq_comp, compLpL_embL, ampl_embL]

theorem tensorOp_mul (X Y : L²(n) →L[ℂ] L²(n)) (S T : Λ n →L[ℂ] Λ n) :
    tensorOp X S * tensorOp Y T = tensorOp (X * Y) (S * T) := by
  rw [tensorOp, tensorOp, tensorOp, compLpL_mul, ← amplHom_apply (X * Y), map_mul,
    amplHom_apply, amplHom_apply]
  calc ampl X * S.compLpL 2 volume * (ampl Y * T.compLpL 2 volume)
      = ampl X * (S.compLpL 2 volume * ampl Y) * T.compLpL 2 volume := by
        simp only [mul_assoc]
    _ = ampl X * (ampl Y * S.compLpL 2 volume) * T.compLpL 2 volume := by
        rw [← ampl_mul_compLpL]
    _ = _ := by simp only [mul_assoc]

theorem star_tensorOp (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n) :
    star (tensorOp X S) = tensorOp (star X) (star S) := by
  rw [tensorOp, tensorOp, star_mul, star_compLpL,
    show star (ampl X) = ampl (star X) from (map_star (amplHom n) X).symm, ampl_mul_compLpL]

theorem norm_tensorOp_le (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n) :
    ‖tensorOp X S‖ ≤ ‖X‖ * ‖S‖ :=
  (norm_mul_le _ _).trans (mul_le_mul (norm_ampl_le X) (ContinuousLinearMap.norm_compLpL_le _)
    (norm_nonneg _) (norm_nonneg _))

/-! ### Multiplication by bounded continuous `End(Λ_n)`-valued functions -/

theorem memLp_mulOpE (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) (ξ : ℋ n) :
    MemLp (fun x => Φ x (ξ x)) 2 (volume : Measure (V n)) := by
  refine MemLp.of_le_mul (c := ‖Φ‖) (Lp.memLp ξ) ?_ (ae_of_all _ fun x => ?_)
  · exact Continuous.comp_aestronglyMeasurable₂ (g := fun (A : Λ n →L[ℂ] Λ n) (y : Λ n) => A y)
      (by fun_prop) Φ.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable ξ)
  · exact ((Φ x).le_opNorm (ξ x)).trans
      (mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm x) (norm_nonneg _))

/-- Pointwise multiplication `M_Φ` by a bounded continuous `End(Λ_n)`-valued function. -/
def mulOpE (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : ℋ n →L[ℂ] ℋ n :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (memLp_mulOpE Φ ξ).toLp _
      map_add' := fun ξ η => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mulOpE Φ (ξ + η)).coeFn_toLp, (memLp_mulOpE Φ ξ).coeFn_toLp,
          (memLp_mulOpE Φ η).coeFn_toLp, Lp.coeFn_add ξ η,
          Lp.coeFn_add ((memLp_mulOpE Φ ξ).toLp _) ((memLp_mulOpE Φ η).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
      map_smul' := fun c ξ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mulOpE Φ (c • ξ)).coeFn_toLp, (memLp_mulOpE Φ ξ).coeFn_toLp,
          Lp.coeFn_smul c ξ, Lp.coeFn_smul c ((memLp_mulOpE Φ ξ).toLp _)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul] }
    ‖Φ‖ (fun ξ => Lp.norm_le_mul_norm_of_ae_le_mul (f := (memLp_mulOpE Φ ξ).toLp _) (by
      filter_upwards [(memLp_mulOpE Φ ξ).coeFn_toLp] with x hx
      rw [hx]
      exact ((Φ x).le_opNorm (ξ x)).trans
        (mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm x) (norm_nonneg _))))

theorem coeFn_mulOpE (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) (ξ : ℋ n) :
    (mulOpE Φ ξ : V n → Λ n) =ᵐ[volume] fun x => Φ x (ξ x) :=
  (memLp_mulOpE Φ ξ).coeFn_toLp

/-- `‖M_Φ‖ ≤ ‖Φ‖_∞`. -/
theorem norm_mulOpE_le (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : ‖mulOpE Φ‖ ≤ ‖Φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem mulOpE_ext {A B : ℋ n →L[ℂ] ℋ n}
    (h : ∀ ξ : ℋ n, (A ξ : V n → Λ n) =ᵐ[volume] B ξ) : A = B :=
  ContinuousLinearMap.ext fun ξ => Lp.ext (h ξ)

/-- `Φ ↦ M_Φ` is a unital ⋆-homomorphism. -/
def mulOpEHom (n : ℕ) : (V n →ᵇ (Λ n →L[ℂ] Λ n)) →⋆ₐ[ℂ] (ℋ n →L[ℂ] ℋ n) where
  toFun := mulOpE
  map_one' := mulOpE_ext fun ξ => by
    filter_upwards [coeFn_mulOpE 1 ξ] with x hx
    rw [hx]; rfl
  map_mul' Φ Ψ := mulOpE_ext fun ξ => by
    filter_upwards [coeFn_mulOpE (Φ * Ψ) ξ, coeFn_mulOpE Φ (mulOpE Ψ ξ), coeFn_mulOpE Ψ ξ]
      with x h1 h2 h3
    rw [h1, mul_apply_eq_comp, h2, h3]; rfl
  map_zero' := mulOpE_ext fun ξ => by
    filter_upwards [coeFn_mulOpE 0 ξ, Lp.coeFn_zero (Λ n) 2 (volume : Measure (V n))]
      with x h1 h2
    rw [_root_.zero_apply, h1, h2]; rfl
  map_add' Φ Ψ := mulOpE_ext fun ξ => by
    filter_upwards [coeFn_mulOpE (Φ + Ψ) ξ, coeFn_mulOpE Φ ξ, coeFn_mulOpE Ψ ξ,
      Lp.coeFn_add (mulOpE Φ ξ) (mulOpE Ψ ξ)] with x h1 h2 h3 h4
    rw [h1, _root_.add_apply, _root_.add_apply,
      _root_.add_apply, h4, Pi.add_apply, h2, h3]
  commutes' c := mulOpE_ext fun ξ => by
    filter_upwards [coeFn_mulOpE (algebraMap ℂ (V n →ᵇ (Λ n →L[ℂ] Λ n)) c) ξ,
      Lp.coeFn_smul c ξ] with x h1 h2
    have e : algebraMap ℂ (ℋ n →L[ℂ] ℋ n) c ξ = c • ξ := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    rw [e, h1, h2]
    rfl
  map_star' Φ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOpE (star Φ) ξ, coeFn_mulOpE Φ η] with x h1 h2
    rw [h1, h2, BoundedContinuousFunction.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

theorem mulOpEHom_apply (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : mulOpEHom n Φ = mulOpE Φ := rfl

/-- If `Φ(x) = φ₀(x) + ∑ⱼ φⱼ(x) Sⱼ`, then `M_Φ = M_{φ₀} ⊗ 1 + ∑ⱼ M_{φⱼ} ⊗ Sⱼ`. -/
theorem mulOpE_eq_sum (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) (φ₀ : V n →ᵇ ℂ) (φ : Fin n → V n →ᵇ ℂ)
    (S : Fin n → Λ n →L[ℂ] Λ n) (h : ∀ x, Φ x = φ₀ x • 1 + ∑ j, φ j x • S j) :
    mulOpE Φ = ampl (mulOp φ₀) + ∑ j, ampl (mulOp (φ j)) * (S j).compLpL 2 volume := by
  refine mulOpE_ext fun ξ => ?_
  have hj : ∀ j, (⇑((ampl (mulOp (φ j)) * (S j).compLpL 2 volume : ℋ n →L[ℂ] ℋ n) ξ) :
      V n → Λ n) =ᵐ[volume]
      fun x => φ j x • S j (ξ x) := fun j => by
    filter_upwards [coeFn_ampl_mulOp (φ j) ((S j).compLpL 2 volume ξ),
      (S j).coeFn_compLpL (p := 2) (μ := volume) ξ] with x h1 h2
    rw [mul_apply_eq_comp, h1, h2]
  filter_upwards [coeFn_mulOpE Φ ξ, Lp.coeFn_add (ampl (mulOp φ₀) ξ)
      ((∑ j, ampl (mulOp (φ j)) * (S j).compLpL 2 volume : ℋ n →L[ℂ] ℋ n) ξ),
      coeFn_ampl_mulOp φ₀ ξ, coeFn_finsetSum Finset.univ
        (fun j => (ampl (mulOp (φ j)) * (S j).compLpL 2 volume : ℋ n →L[ℂ] ℋ n) ξ),
      ae_all_iff.2 hj] with x h1 h2 h3 h4 h5
  rw [h1, _root_.add_apply, h2, Pi.add_apply, h3, _root_.sum_apply, h4,
    Finset.sum_apply, h x]
  simp only [_root_.add_apply, _root_.smul_apply,
    one_apply_eq_self, _root_.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (h5 j).symm

/-! ### Fourier multipliers with `End(Λ_n)`-valued symbols -/

variable (n) in
/-- `𝓕 ⊗ 1` on `ℋ_n`. -/
def fourierE : ℋ n →L[ℂ] ℋ n := ampl (fourierL2CLM n)

variable (n) in
/-- `𝓕⁻¹ ⊗ 1` on `ℋ_n`. -/
def fourierInvE : ℋ n →L[ℂ] ℋ n := ampl (fourierInvL2CLM n)

theorem fourierInvE_mul_fourierE : fourierInvE n * fourierE n = 1 := by
  rw [fourierInvE, fourierE, ← amplHom_apply, ← amplHom_apply, ← map_mul, ← map_one (amplHom n)]
  congr 1
  exact fourierInvCLM_comp_fourierCLM

theorem fourierE_mul_fourierInvE : fourierE n * fourierInvE n = 1 := by
  rw [fourierInvE, fourierE, ← amplHom_apply, ← amplHom_apply, ← map_mul, ← map_one (amplHom n)]
  congr 1
  exact fourierCLM_comp_fourierInvCLM

theorem star_fourierE : star (fourierE n) = fourierInvE n := by
  rw [fourierE, ← amplHom_apply, ← map_star, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.adjoint_eq_symm]
  rfl

theorem star_fourierInvE : star (fourierInvE n) = fourierE n := by
  rw [← star_fourierE, star_star]

/-- The Fourier multiplier `Φ(D) = (𝓕 ⊗ 1)* M_{Φ(2π ·)} (𝓕 ⊗ 1)` with an `End(Λ_n)`-valued
symbol `Φ`, in the vault's normalization `D = -i∂`. -/
def fourierMultE (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : ℋ n →L[ℂ] ℋ n :=
  fourierInvE n * mulOpE (rescaleE (2 * Real.pi) Φ) * fourierE n

theorem mulOpE_one : mulOpE (1 : V n →ᵇ (Λ n →L[ℂ] Λ n)) = 1 := map_one (mulOpEHom n)

theorem mulOpE_mul (Φ Ψ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : mulOpE (Φ * Ψ) = mulOpE Φ * mulOpE Ψ :=
  map_mul (mulOpEHom n) Φ Ψ

theorem mulOpE_zero : mulOpE (0 : V n →ᵇ (Λ n →L[ℂ] Λ n)) = 0 := map_zero (mulOpEHom n)

theorem mulOpE_add (Φ Ψ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : mulOpE (Φ + Ψ) = mulOpE Φ + mulOpE Ψ :=
  map_add (mulOpEHom n) Φ Ψ

theorem mulOpE_star (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) : mulOpE (star Φ) = star (mulOpE Φ) :=
  map_star (mulOpEHom n) Φ

theorem mulOpE_algebraMap (c : ℂ) :
    mulOpE (algebraMap ℂ (V n →ᵇ (Λ n →L[ℂ] Λ n)) c) = algebraMap ℂ (ℋ n →L[ℂ] ℋ n) c :=
  AlgHomClass.commutes (mulOpEHom n) c

theorem fourierMultE_mul (Φ Ψ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    fourierMultE (Φ * Ψ) = fourierMultE Φ * fourierMultE Ψ := by
  simp only [fourierMultE, rescaleE_mul, mulOpE_mul, mul_assoc]
  rw [← mul_assoc (fourierE n) (fourierInvE n), fourierE_mul_fourierInvE, one_mul]

theorem fourierMultE_star (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    fourierMultE (star Φ) = star (fourierMultE Φ) := by
  simp only [fourierMultE, rescaleE_star, mulOpE_star, star_mul, star_fourierE,
    star_fourierInvE, mul_assoc]

/-- `Φ ↦ Φ(D)` is a unital ⋆-homomorphism. -/
def fourierMultEHom (n : ℕ) : (V n →ᵇ (Λ n →L[ℂ] Λ n)) →⋆ₐ[ℂ] (ℋ n →L[ℂ] ℋ n) where
  toFun := fourierMultE
  map_one' := by
    simp only [fourierMultE, rescaleE_one, mulOpE_one, mul_one, fourierInvE_mul_fourierE]
  map_mul' := fourierMultE_mul
  map_zero' := by simp only [fourierMultE, rescaleE_zero, mulOpE_zero, mul_zero, zero_mul]
  map_add' Φ Ψ := by simp only [fourierMultE, rescaleE_add, mulOpE_add, mul_add, add_mul]
  commutes' c := by
    simp only [fourierMultE, rescaleE_algebraMap, mulOpE_algebraMap]
    rw [← Algebra.commutes, mul_assoc, fourierInvE_mul_fourierE, mul_one]
  map_star' := fourierMultE_star

theorem fourierMultEHom_apply (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) :
    fourierMultEHom n Φ = fourierMultE Φ := rfl

/-- If `Φ(ξ) = φ₀(ξ) + ∑ⱼ φⱼ(ξ) Sⱼ`, then `Φ(D) = φ₀(D) ⊗ 1 + ∑ⱼ φⱼ(D) ⊗ Sⱼ`. -/
theorem fourierMultE_eq_sum (Φ : V n →ᵇ (Λ n →L[ℂ] Λ n)) (φ₀ : V n →ᵇ ℂ)
    (φ : Fin n → V n →ᵇ ℂ) (S : Fin n → Λ n →L[ℂ] Λ n)
    (h : ∀ x, Φ x = φ₀ x • 1 + ∑ j, φ j x • S j) :
    fourierMultE Φ =
      ampl (fourierMult φ₀) + ∑ j, ampl (fourierMult (φ j)) * (S j).compLpL 2 volume := by
  have hM := mulOpE_eq_sum (rescaleE (2 * Real.pi) Φ) (rescale (2 * Real.pi) φ₀)
    (fun j => rescale (2 * Real.pi) (φ j)) S (fun x => h _)
  have hF : ∀ ψ : V n →ᵇ ℂ, fourierInvE n * ampl (mulOp (rescale (2 * Real.pi) ψ)) * fourierE n =
      ampl (fourierMult ψ) := fun ψ => by
    rw [fourierInvE, fourierE, ← amplHom_apply, ← amplHom_apply, ← amplHom_apply, ← map_mul,
      ← map_mul, amplHom_apply]
    rfl
  rw [fourierMultE, hM, mul_add, add_mul, hF, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hF, fourierE, mul_assoc, mul_assoc, ← ampl_mul_compLpL]
  simp only [mul_assoc]

/-! ### The dilated Clifford and Dirac operators (vault items 2–3) -/

/-- `f ↦ f(L(x)/t)`, pointwise multiplication on `ℋ_n`, as a ⋆-homomorphism. -/
def posCalc {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n) :=
  ((mulOpEHom n).comp (rescaleEHom t⁻¹)).toNonUnitalStarAlgHom.comp (cliffordSymbolHom hL)

/-- `f ↦ f(L(D)/t)`: the Fourier conjugate of multiplication by `ξ ↦ f(L(ξ)/t)`, as a
⋆-homomorphism. -/
def freqCalc {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ) :
    C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n) :=
  ((fourierMultEHom n).comp (rescaleEHom t⁻¹)).toNonUnitalStarAlgHom.comp (cliffordSymbolHom hL)

theorem posCalc_apply {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    (f : C₀(ℝ, ℂ)) : posCalc hL t f = mulOpE (rescaleE t⁻¹ (cliffordBCF hL f)) := rfl

theorem freqCalc_apply {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    (f : C₀(ℝ, ℂ)) : freqCalc hL t f = fourierMultE (rescaleE t⁻¹ (cliffordBCF hL f)) := rfl

variable (n) in
/-- **The dilated Clifford operator** `f(C_t)`: pointwise multiplication by `x ↦ f(c(x)/t)` on
`ℋ_n`. Vault `dilated_dirac_and_clifford_operators`, item 2. -/
def calcC (t : ℝ) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n) := posCalc isCliffordSymbol_cSym t

variable (n) in
/-- **The dilated Dirac operator** `f(D_t) = (𝓕 ⊗ 1)* M̃ (𝓕 ⊗ 1)`, `M̃` multiplication by
`ξ ↦ f(d(ξ)/t)`. Vault `dilated_dirac_and_clifford_operators`, item 3. -/
def calcD (t : ℝ) : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n) := freqCalc isCliffordSymbol_dSym t

/-- `f(C_t)` is pointwise multiplication by `x ↦ f(c(x/t)) = f(c(x)/t)`. -/
theorem coeFn_calcC (t : ℝ) (f : C₀(ℝ, ℂ)) (ξ : ℋ n) :
    (calcC n t f ξ : V n → Λ n) =ᵐ[volume] fun x => cliffordFun (cSym n) f (t⁻¹ • x) (ξ x) :=
  coeFn_mulOpE _ ξ

/-- `c(t⁻¹ x) = c(x)/t`. -/
theorem cSym_smul (t : ℝ) (x : V n) : cSym n (t⁻¹ • x) = ((t⁻¹ : ℝ) : ℂ) • cSym n x := by
  rw [map_smul, Complex.coe_smul]

/-- `d(t⁻¹ ξ) = d(ξ)/t`. -/
theorem dSym_smul (t : ℝ) (ξ : V n) : dSym n (t⁻¹ • ξ) = ((t⁻¹ : ℝ) : ℂ) • dSym n ξ := by
  rw [map_smul, Complex.coe_smul]

/-- **Explicit formula** for `f(C_t)`: `f(C_t) = M_{g₀(·/t)} ⊗ 1 + ∑ⱼ M_{gⱼ(·/t)} ⊗ c(e_j)`.
Vault `dilated_dirac_and_clifford_operators`, last paragraph. -/
theorem posCalc_eq {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    (f : C₀(ℝ, ℂ)) :
    posCalc hL t f = ampl (mulOp (rescale t⁻¹ (evenC0 f).toBCF)) +
      ∑ j, ampl (mulOp (rescale t⁻¹ (oddC0 f j).toBCF)) * (L (stdVec j)).compLpL 2 volume := by
  rw [posCalc_apply]
  exact mulOpE_eq_sum _ _ _ _ fun x => cliffordFun_eq_sum L f (t⁻¹ • x)

/-- **Explicit formula** for `f(D_t)`: `f(D_t) = g₀(t⁻¹D) ⊗ 1 + ∑ⱼ gⱼ(t⁻¹D) ⊗ δ_j`.
Vault `dilated_dirac_and_clifford_operators`, last paragraph. -/
theorem freqCalc_eq {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    (f : C₀(ℝ, ℂ)) :
    freqCalc hL t f = ampl (fourierMult (rescale t⁻¹ (evenC0 f).toBCF)) +
      ∑ j, ampl (fourierMult (rescale t⁻¹ (oddC0 f j).toBCF)) *
        (L (stdVec j)).compLpL 2 volume := by
  rw [freqCalc_apply]
  exact fourierMultE_eq_sum _ _ _ _ fun x => cliffordFun_eq_sum L f (t⁻¹ • x)

theorem calcC_eq (t : ℝ) (f : C₀(ℝ, ℂ)) :
    calcC n t f = ampl (mulOp (rescale t⁻¹ (evenC0 f).toBCF)) +
      ∑ j, ampl (mulOp (rescale t⁻¹ (oddC0 f j).toBCF)) *
        (cPlus n (stdVec j)).compLpL 2 volume :=
  posCalc_eq _ t f

theorem calcD_eq (t : ℝ) (f : C₀(ℝ, ℂ)) :
    calcD n t f = ampl (fourierMult (rescale t⁻¹ (evenC0 f).toBCF)) +
      ∑ j, ampl (fourierMult (rescale t⁻¹ (oddC0 f j).toBCF)) * (delta j).compLpL 2 volume :=
  freqCalc_eq _ t f

/-! ### Item 1: gradedness and continuity in `t` -/

theorem gradingH_mul_mulOpE_mul_gradingH (Φ Φ' : V n →ᵇ (Λ n →L[ℂ] Λ n))
    (h : ∀ x, Φ' x = grading n * Φ x * grading n) :
    gradingH n * mulOpE Φ * gradingH n = mulOpE Φ' := mulOpE_ext fun ξ => by
  simp only [mul_apply_eq_comp, gradingH]
  filter_upwards [(grading n).coeFn_compLpL (p := 2) (μ := volume)
      (mulOpE Φ ((grading n).compLpL 2 volume ξ)),
    coeFn_mulOpE Φ ((grading n).compLpL 2 volume ξ),
    (grading n).coeFn_compLpL (p := 2) (μ := volume) ξ, coeFn_mulOpE Φ' ξ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, h x]; rfl

theorem gradingH_mul_ampl (X : L²(n) →L[ℂ] L²(n)) : gradingH n * ampl X = ampl X * gradingH n :=
  (ampl_mul_compLpL X (grading n)).symm

theorem gradingH_mul_posCalc_mul_gradingH {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)}
    (hL : IsCliffordSymbol L) (t : ℝ) (f g : C₀(ℝ, ℂ)) (hg : ∀ x, g x = f (-x)) :
    gradingH n * posCalc hL t f * gradingH n = posCalc hL t g := by
  rw [posCalc_apply, posCalc_apply]
  refine gradingH_mul_mulOpE_mul_gradingH _ _ fun x => ?_
  rw [rescaleE_apply, rescaleE_apply, cliffordBCF_apply, cliffordBCF_apply,
    grading_cliffordFun hL, show (⇑g : ℝ → ℂ) = fun x => f (-x) from funext hg]

theorem gradingH_mul_freqCalc_mul_gradingH {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)}
    (hL : IsCliffordSymbol L) (t : ℝ) (f g : C₀(ℝ, ℂ)) (hg : ∀ x, g x = f (-x)) :
    gradingH n * freqCalc hL t f * gradingH n = freqCalc hL t g := by
  rw [freqCalc_apply, freqCalc_apply, fourierMultE, fourierMultE, fourierInvE, fourierE]
  have hγ := gradingH_mul_mulOpE_mul_gradingH (rescaleE (2 * Real.pi) (rescaleE t⁻¹
    (cliffordBCF hL f))) (rescaleE (2 * Real.pi) (rescaleE t⁻¹ (cliffordBCF hL g))) fun x => by
      rw [rescaleE_apply, rescaleE_apply, rescaleE_apply, rescaleE_apply, cliffordBCF_apply,
        cliffordBCF_apply, grading_cliffordFun hL,
        show (⇑g : ℝ → ℂ) = fun x => f (-x) from funext hg]
  rw [← hγ]
  calc gradingH n * (ampl (fourierInvL2CLM n) * mulOpE (rescaleE (2 * Real.pi)
        (rescaleE t⁻¹ (cliffordBCF hL f))) * ampl (fourierL2CLM n)) * gradingH n
      = (gradingH n * ampl (fourierInvL2CLM n)) * mulOpE (rescaleE (2 * Real.pi)
        (rescaleE t⁻¹ (cliffordBCF hL f))) * (ampl (fourierL2CLM n) * gradingH n) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [gradingH_mul_ampl, ← gradingH_mul_ampl (fourierL2CLM n)]
        simp only [mul_assoc]

/-- Vault `oscillator_asymptotic_factorization`, item 1: `f ↦ f(C_t)` is graded. -/
theorem gradingH_mul_calcC_mul_gradingH (t : ℝ) (f g : C₀(ℝ, ℂ)) (hg : ∀ x, g x = f (-x)) :
    gradingH n * calcC n t f * gradingH n = calcC n t g :=
  gradingH_mul_posCalc_mul_gradingH _ t f g hg

/-- Vault `oscillator_asymptotic_factorization`, item 1: `f ↦ f(D_t)` is graded. -/
theorem gradingH_mul_calcD_mul_gradingH (t : ℝ) (f g : C₀(ℝ, ℂ)) (hg : ∀ x, g x = f (-x)) :
    gradingH n * calcD n t f * gradingH n = calcD n t g :=
  gradingH_mul_freqCalc_mul_gradingH _ t f g hg

theorem continuousOn_ampl_mulOp_rescale (g : C₀(V n, ℂ)) :
    ContinuousOn (fun t : ℝ => ampl (mulOp (rescale t⁻¹ g.toBCF))) (Set.Ioi 0) :=
  continuous_ampl.comp_continuousOn ((continuousOn_mulOp_rescale g).comp
    (continuousOn_inv₀.mono fun _ ht => (Set.mem_Ioi.1 ht).ne') fun _ ht => inv_pos.2 ht)

theorem continuousOn_ampl_fourierMult_rescale (g : C₀(V n, ℂ)) :
    ContinuousOn (fun t : ℝ => ampl (fourierMult (rescale t⁻¹ g.toBCF))) (Set.Ioi 0) :=
  continuous_ampl.comp_continuousOn ((continuousOn_fourierMult_rescale g).comp
    (continuousOn_inv₀.mono fun _ ht => (Set.mem_Ioi.1 ht).ne') fun _ ht => inv_pos.2 ht)

/-- Vault `oscillator_asymptotic_factorization`, item 1: `t ↦ f(C_t)` is norm continuous on
`(0, ∞)`. -/
theorem continuousOn_calcC (f : C₀(ℝ, ℂ)) :
    ContinuousOn (fun t => calcC n t f) (Set.Ioi 0) := by
  simp only [calcC_eq]
  exact (continuousOn_ampl_mulOp_rescale _).add (continuousOn_finsetSum _ fun j _ =>
    (continuousOn_ampl_mulOp_rescale _).mul continuousOn_const)

/-- Vault `oscillator_asymptotic_factorization`, item 1: `t ↦ f(D_t)` is norm continuous on
`(0, ∞)`. -/
theorem continuousOn_calcD (f : C₀(ℝ, ℂ)) :
    ContinuousOn (fun t => calcD n t f) (Set.Ioi 0) := by
  simp only [calcD_eq]
  exact (continuousOn_ampl_fourierMult_rescale _).add (continuousOn_finsetSum _ fun j _ =>
    (continuousOn_ampl_fourierMult_rescale _).mul continuousOn_const)

/-! ### Item 2: asymptotic graded commutation -/

theorem oddC0_eq_zero {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = f x) (j : Fin n) : oddC0 f j = 0 := by
  ext v; simp [oddC0_apply, oddPart, hf]

theorem evenC0_eq_zero {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = -f x) : evenC0 (n := n) f = 0 := by
  ext v; simp [evenC0_apply, evenPart, hf]

theorem rescale_toBCF_zero (c : ℝ) : rescale c (0 : C₀(V n, ℂ)).toBCF = 0 := by
  ext x; rfl

theorem ampl_zero : ampl (0 : L²(n) →L[ℂ] L²(n)) = 0 := map_zero (amplHom n)

theorem mulOp_zero' : mulOp (0 : V n →ᵇ ℂ) = 0 := map_zero (mulOpStarAlgHom n)

theorem fourierMult_zero' : fourierMult (0 : V n →ᵇ ℂ) = 0 := map_zero (fourierMultStarAlgHom n)

theorem posCalc_of_even {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = f x) :
    posCalc hL t f = ampl (mulOp (rescale t⁻¹ (evenC0 f).toBCF)) := by
  simp [posCalc_eq, oddC0_eq_zero hf, rescale_toBCF_zero, mulOp_zero', ampl_zero]

theorem posCalc_of_odd {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = -f x) :
    posCalc hL t f =
      ∑ j, ampl (mulOp (rescale t⁻¹ (oddC0 f j).toBCF)) * (L (stdVec j)).compLpL 2 volume := by
  simp [posCalc_eq, evenC0_eq_zero hf, rescale_toBCF_zero, mulOp_zero', ampl_zero]

theorem freqCalc_of_even {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = f x) :
    freqCalc hL t f = ampl (fourierMult (rescale t⁻¹ (evenC0 f).toBCF)) := by
  simp [freqCalc_eq, oddC0_eq_zero hf, rescale_toBCF_zero, fourierMult_zero', ampl_zero]

theorem freqCalc_of_odd {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) (t : ℝ)
    {f : C₀(ℝ, ℂ)} (hf : ∀ x, f (-x) = -f x) :
    freqCalc hL t f =
      ∑ j, ampl (fourierMult (rescale t⁻¹ (oddC0 f j).toBCF)) *
        (L (stdVec j)).compLpL 2 volume := by
  simp [freqCalc_eq, evenC0_eq_zero hf, rescale_toBCF_zero, fourierMult_zero', ampl_zero]

theorem ampl_comm (X Y : L²(n) →L[ℂ] L²(n)) :
    ampl X * ampl Y - ampl Y * ampl X = ampl (X * Y - Y * X) := by
  simp only [← amplHom_apply, map_sub, map_mul]

theorem tendsto_ampl_comm (a b : C₀(V n, ℂ)) :
    Tendsto (fun t : ℝ => ampl (fourierMult (rescale t⁻¹ a.toBCF)) *
      ampl (mulOp (rescale t⁻¹ b.toBCF)) - ampl (mulOp (rescale t⁻¹ b.toBCF)) *
      ampl (fourierMult (rescale t⁻¹ a.toBCF))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (tendsto_norm_commutator_atTop a b)
  rw [ampl_comm]
  exact norm_ampl_le _

theorem tendsto_ampl_comm_mul (a b : C₀(V n, ℂ)) (S : Λ n →L[ℂ] Λ n) :
    Tendsto (fun t : ℝ => (ampl (fourierMult (rescale t⁻¹ a.toBCF)) *
      ampl (mulOp (rescale t⁻¹ b.toBCF)) - ampl (mulOp (rescale t⁻¹ b.toBCF)) *
      ampl (fourierMult (rescale t⁻¹ a.toBCF))) * S.compLpL 2 volume) atTop (𝓝 0) := by
  have h := (tendsto_ampl_comm a b).mul_const (S.compLpL 2 volume)
  rwa [zero_mul] at h

theorem comm_case1 {R ι : Type*} [Ring R] (s : Finset ι) (a m₀ : R) (m S : ι → R)
    (h : ∀ k, S k * a = a * S k) :
    a * (m₀ + ∑ k ∈ s, m k * S k) - (m₀ + ∑ k ∈ s, m k * S k) * a =
      (a * m₀ - m₀ * a) + ∑ k ∈ s, (a * m k - m k * a) * S k := by
  have e : ∀ k ∈ s, m k * S k * a = m k * a * S k := fun k _ => by
    rw [mul_assoc, h, ← mul_assoc]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl e]
  simp only [mul_assoc]; abel

theorem comm_case2 {R ι : Type*} [Ring R] (s : Finset ι) (a : ι → R) (m₀ : R) (δ : ι → R)
    (h : ∀ j, δ j * m₀ = m₀ * δ j) :
    (∑ j ∈ s, a j * δ j) * m₀ - m₀ * ∑ j ∈ s, a j * δ j =
      ∑ j ∈ s, (a j * m₀ - m₀ * a j) * δ j := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, h, ← mul_assoc, sub_mul, mul_assoc m₀]

theorem comm_case3 {R ι κ : Type*} [Ring R] (s : Finset ι) (s' : Finset κ) (a : ι → R)
    (m : κ → R) (δ : ι → R) (c : κ → R) (h1 : ∀ j k, δ j * m k = m k * δ j)
    (h2 : ∀ j k, c k * a j = a j * c k) (h3 : ∀ j k, c k * δ j = -(δ j * c k)) :
    (∑ j ∈ s, a j * δ j) * (∑ k ∈ s', m k * c k) + (∑ k ∈ s', m k * c k) * ∑ j ∈ s, a j * δ j =
      ∑ j ∈ s, ∑ k ∈ s', (a j * m k - m k * a j) * (δ j * c k) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := s') (t := s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : a j * δ j * (m k * c k) = a j * m k * (δ j * c k) := by
    rw [mul_assoc, ← mul_assoc (δ j), h1, mul_assoc, mul_assoc]
  have e2 : m k * c k * (a j * δ j) = -(m k * a j * (δ j * c k)) := by
    rw [mul_assoc, ← mul_assoc (c k), h2, mul_assoc, h3, mul_neg, mul_neg, ← mul_assoc]
  rw [e1, e2, sub_mul]; abel

/-- Vault `oscillator_asymptotic_factorization`, item 2: for homogeneous `f, g ∈ 𝒮` (of degrees
`p, q` mod 2), `‖f(D_t) g(C_t) - (-1)^{pq} g(C_t) f(D_t)‖ → 0` as `t → ∞`. -/
theorem tendsto_gradedCommutator (f g : C₀(ℝ, ℂ)) (p q : ℕ)
    (hf : ∀ x, f (-x) = (-1) ^ p * f x) (hg : ∀ x, g (-x) = (-1) ^ q * g x) :
    Tendsto (fun t => ‖calcD n t f * calcC n t g -
      ((-1 : ℂ) ^ (p * q)) • (calcC n t g * calcD n t f)‖) atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hS : ∀ (X : L²(n) →L[ℂ] L²(n)) (S : Λ n →L[ℂ] Λ n),
      S.compLpL 2 volume * ampl X = ampl X * S.compLpL 2 volume :=
    fun X S => (ampl_mul_compLpL X S).symm
  rcases Nat.even_or_odd p with hp | hp
  · have hf' : ∀ x, f (-x) = f x := fun x => by rw [hf, hp.neg_one_pow, one_mul]
    have hσ : ((-1 : ℂ) ^ (p * q)) = 1 := (hp.mul_right q).neg_one_pow
    refine Tendsto.congr (fun t => ?_) (by
      have h := (tendsto_ampl_comm (evenC0 f) (evenC0 g)).add
        (tendsto_finsetSum Finset.univ fun k _ => tendsto_ampl_comm_mul (evenC0 f) (oddC0 g k)
          (cPlus n (stdVec k)))
      rwa [Finset.sum_const_zero, add_zero] at h)
    rw [hσ, one_smul, calcD, freqCalc_of_even _ _ hf', calcC_eq,
      comm_case1 _ _ _ _ _ (fun k => hS _ _)]
  · have hf' : ∀ x, f (-x) = -f x := fun x => by rw [hf, hp.neg_one_pow, neg_one_mul]
    rcases Nat.even_or_odd q with hq | hq
    · have hg' : ∀ x, g (-x) = g x := fun x => by rw [hg, hq.neg_one_pow, one_mul]
      have hσ : ((-1 : ℂ) ^ (p * q)) = 1 := (hq.mul_left p).neg_one_pow
      refine Tendsto.congr (fun t => ?_) (by
        have h := tendsto_finsetSum Finset.univ fun j _ =>
          tendsto_ampl_comm_mul (oddC0 f j) (evenC0 g) (dSym n (stdVec j))
        rwa [Finset.sum_const_zero] at h)
      rw [hσ, one_smul, calcD, calcC, freqCalc_of_odd _ _ hf', posCalc_of_even _ _ hg',
        comm_case2 _ _ _ _ (fun j => hS _ _)]
    · have hg' : ∀ x, g (-x) = -g x := fun x => by rw [hg, hq.neg_one_pow, neg_one_mul]
      have hσ : ((-1 : ℂ) ^ (p * q)) = -1 := (hp.mul hq).neg_one_pow
      have hδc : ∀ j k, (cPlus n (stdVec k)).compLpL 2 (volume : Measure (V n)) *
          (dSym n (stdVec j)).compLpL 2 volume = -((dSym n (stdVec j)).compLpL 2 volume *
          (cPlus n (stdVec k)).compLpL 2 volume) := fun j k => by
        rw [← compLpL_mul, ← compLpL_mul, ← compLpL_neg, cSym_mul_dSym]
      refine Tendsto.congr (fun t => ?_) (by
        have h := tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ
          fun k _ => tendsto_ampl_comm_mul (oddC0 f j) (oddC0 g k)
            (dSym n (stdVec j) * cPlus n (stdVec k))
        simp only [Finset.sum_const_zero] at h
        exact h)
      have key := comm_case3 (R := ℋ n →L[ℂ] ℋ n) Finset.univ Finset.univ
        (fun j => ampl (fourierMult (rescale t⁻¹ (oddC0 f j).toBCF)))
        (fun k => ampl (mulOp (rescale t⁻¹ (oddC0 g k).toBCF)))
        (fun j => (dSym n (stdVec j)).compLpL 2 volume)
        (fun k => (cPlus n (stdVec k)).compLpL 2 volume) (fun j k => hS _ _) (fun j k => hS _ _)
        hδc
      rw [hσ, neg_one_smul, sub_neg_eq_add, calcD, calcC, freqCalc_of_odd _ _ hf',
        posCalc_of_odd _ _ hg']
      refine Eq.trans ?_ key.symm
      simp only [compLpL_mul]

/-! ### Item 3: asymptotic factorization of the oscillator -/

theorem tendsto_mul_sq_cocompact {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => β * x ^ 2) (cocompact ℝ) atTop := by
  have h : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  simpa [Real.norm_eq_abs, sq_abs] using h.const_mul_atTop hβ

theorem tendsto_gauss_cocompact {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.exp (-(β * x ^ 2))) (cocompact ℝ) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_mul_sq_cocompact hβ)

theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]

theorem tendsto_xgauss_cocompact {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => x * Real.exp (-(β * x ^ 2))) (cocompact ℝ) (𝓝 0) := by
  have h1 := tendsto_gauss_cocompact hβ
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_mul_sq_cocompact hβ)
  simp only [Function.comp_def, pow_one] at h2
  have h3 := h1.add (h2.const_mul β⁻¹)
  rw [mul_zero, add_zero] at h3
  refine squeeze_zero_norm (fun x => ?_) h3
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    inv_mul_cancel_left₀ hβ.ne']
  nlinarith [abs_le_one_add_sq x, Real.exp_pos (-(β * x ^ 2))]

theorem tendsto_ofReal_of_tendsto {f : ℝ → ℝ} (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun x => (f x : ℂ)) (cocompact ℝ) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp hf
  rw [Complex.ofReal_zero] at h
  exact h

/-- `u(x) = e^{-x²}` in `C₀(ℝ, ℂ)`. -/
def uC0 : C₀(ℝ, ℂ) where
  toFun x := (Real.exp (-x ^ 2) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := tendsto_ofReal_of_tendsto (by simpa using tendsto_gauss_cocompact one_pos)

/-- `v(x) = x e^{-x²}` in `C₀(ℝ, ℂ)`. -/
def vC0 : C₀(ℝ, ℂ) where
  toFun x := ((x * Real.exp (-x ^ 2) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := tendsto_ofReal_of_tendsto (by simpa using tendsto_xgauss_cocompact one_pos)

@[simp] theorem uC0_apply (x : ℝ) : uC0 x = (Real.exp (-x ^ 2) : ℂ) := rfl

@[simp] theorem vC0_apply (x : ℝ) : vC0 x = ((x * Real.exp (-x ^ 2) : ℝ) : ℂ) := rfl

/-! #### Gaussians `e^{-βx²}`, `x e^{-βx²}` and their continuity in `β` -/

/-- `x ↦ e^{-βx²}` in `C₀(ℝ, ℂ)` for `β > 0` (junk value `0` for `β ≤ 0`). -/
def gaussC0 (β : ℝ) : C₀(ℝ, ℂ) :=
  if hβ : 0 < β then
    { toFun := fun x => (Real.exp (-(β * x ^ 2)) : ℂ)
      continuous_toFun := by fun_prop
      zero_at_infty' := tendsto_ofReal_of_tendsto (tendsto_gauss_cocompact hβ) }
  else 0

/-- `x ↦ x e^{-βx²}` in `C₀(ℝ, ℂ)` for `β > 0` (junk value `0` for `β ≤ 0`). -/
def xgaussC0 (β : ℝ) : C₀(ℝ, ℂ) :=
  if hβ : 0 < β then
    { toFun := fun x => ((x * Real.exp (-(β * x ^ 2)) : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      zero_at_infty' := tendsto_ofReal_of_tendsto (tendsto_xgauss_cocompact hβ) }
  else 0

theorem gaussC0_apply {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    gaussC0 β x = (Real.exp (-(β * x ^ 2)) : ℂ) := by
  rw [gaussC0, dite_eq_left hβ]; rfl

theorem xgaussC0_apply {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    xgaussC0 β x = ((x * Real.exp (-(β * x ^ 2)) : ℝ) : ℂ) := by
  rw [xgaussC0, dite_eq_left hβ]; rfl

theorem gaussC0_neg (β x : ℝ) : gaussC0 β (-x) = (-1) ^ 0 * gaussC0 β x := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [gaussC0, dite_eq_right (not_lt.2 hβ)]
  · rw [gaussC0_apply hβ, gaussC0_apply hβ, pow_zero, one_mul, neg_sq]

theorem xgaussC0_neg (β x : ℝ) : xgaussC0 β (-x) = (-1) ^ 1 * xgaussC0 β x := by
  rcases le_or_gt β 0 with hβ | hβ
  · simp [xgaussC0, dite_eq_right (not_lt.2 hβ)]
  · rw [xgaussC0_apply hβ, xgaussC0_apply hβ, pow_one, neg_sq]; push_cast; ring

theorem uC0_eq : uC0 = gaussC0 1 := by
  ext x; rw [gaussC0_apply one_pos, uC0_apply, one_mul]

theorem vC0_eq : vC0 = xgaussC0 1 := by
  ext x; rw [xgaussC0_apply one_pos, vC0_apply, one_mul]

theorem gaussC0_mul_gaussC0 {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') :
    gaussC0 β * gaussC0 β' = gaussC0 (β + β') := by
  ext x
  rw [_root_.mul_apply, gaussC0_apply hβ, gaussC0_apply hβ',
    gaussC0_apply (add_pos hβ hβ'), ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

theorem xgaussC0_mul_gaussC0 {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') :
    xgaussC0 β * gaussC0 β' = xgaussC0 (β + β') := by
  ext x
  rw [_root_.mul_apply, xgaussC0_apply hβ, gaussC0_apply hβ',
    xgaussC0_apply (add_pos hβ hβ'), ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
  congr 3; ring_nf

theorem mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-y) ≤ 1 := by
  have h1 := Real.add_one_le_exp y
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-y)]

theorem sq_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * Real.exp (-y) ≤ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-y)]

theorem abs_exp_neg_sub_exp_neg_le {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-c) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (-a) ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  nlinarith [mul_nonneg (Real.exp_pos (-a)).le
    (by linarith : 0 ≤ Real.exp (-(b - a)) - (1 - (b - a))),
    mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hab)]

theorem gauss_diff_le {β β' m : ℝ} (hβ : m ≤ β) (hβ' : m ≤ β') (x : ℝ) :
    |Real.exp (-(β * x ^ 2)) - Real.exp (-(β' * x ^ 2))| ≤
      |β - β'| * (x ^ 2 * Real.exp (-(m * x ^ 2))) := by
  have hx := sq_nonneg x
  refine (abs_exp_neg_sub_exp_neg_le (c := m * x ^ 2) (by nlinarith) (by nlinarith)).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg hx, mul_assoc]

theorem norm_C0_le {f : C₀(ℝ, ℂ)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

theorem norm_gaussC0_le (β : ℝ) : ‖gaussC0 β‖ ≤ 1 := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [gaussC0, dite_eq_right (not_lt.2 hβ), norm_zero]; exact zero_le_one
  · refine norm_C0_le zero_le_one fun x => ?_
    rw [gaussC0_apply hβ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_le_one_iff, neg_nonpos]
    positivity

theorem norm_xgaussC0_le {β : ℝ} (hβ : 0 < β) : ‖xgaussC0 β‖ ≤ 1 + 1 / β := by
  refine norm_C0_le (by positivity) fun x => ?_
  rw [xgaussC0_apply hβ, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 := mul_exp_neg_le (mul_nonneg hβ.le (sq_nonneg x))
  have h2 : x ^ 2 * Real.exp (-(β * x ^ 2)) ≤ 1 / β := by
    rw [le_div_iff₀ hβ]; nlinarith
  have h3 : Real.exp (-(β * x ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  nlinarith [abs_le_one_add_sq x, Real.exp_pos (-(β * x ^ 2))]

theorem norm_gaussC0_sub_le {β β' m : ℝ} (hm : 0 < m) (hβ : m ≤ β) (hβ' : m ≤ β') :
    ‖gaussC0 β - gaussC0 β'‖ ≤ |β - β'| * (1 / m) := by
  refine norm_C0_le (by positivity) fun x => ?_
  rw [_root_.sub_apply, gaussC0_apply (hm.trans_le hβ),
    gaussC0_apply (hm.trans_le hβ'), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (gauss_diff_le hβ hβ' x).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have h1 := mul_exp_neg_le (mul_nonneg hm.le (sq_nonneg x))
  rw [le_div_iff₀ hm]; nlinarith

theorem norm_xgaussC0_sub_le {β β' m : ℝ} (hm : 0 < m) (hβ : m ≤ β) (hβ' : m ≤ β') :
    ‖xgaussC0 β - xgaussC0 β'‖ ≤ |β - β'| * (1 / m + 2 / m ^ 2) := by
  refine norm_C0_le (by positivity) fun x => ?_
  rw [_root_.sub_apply, xgaussC0_apply (hm.trans_le hβ),
    xgaussC0_apply (hm.trans_le hβ'), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, abs_mul]
  have hg := gauss_diff_le hβ hβ' x
  have hy : 0 ≤ m * x ^ 2 := mul_nonneg hm.le (sq_nonneg x)
  have h1 := mul_exp_neg_le hy
  have h2 := sq_mul_exp_neg_le hy
  have e1 : x ^ 2 * Real.exp (-(m * x ^ 2)) ≤ 1 / m := by rw [le_div_iff₀ hm]; nlinarith
  have e2 : x ^ 2 * (x ^ 2 * Real.exp (-(m * x ^ 2))) ≤ 2 / m ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e3 : |x| * (x ^ 2 * Real.exp (-(m * x ^ 2))) ≤ 1 / m + 2 / m ^ 2 := by
    have := abs_le_one_add_sq x
    nlinarith [mul_nonneg (sq_nonneg x) (Real.exp_pos (-(m * x ^ 2))).le]
  calc |x| * |Real.exp (-(β * x ^ 2)) - Real.exp (-(β' * x ^ 2))|
      ≤ |x| * (|β - β'| * (x ^ 2 * Real.exp (-(m * x ^ 2)))) :=
        mul_le_mul_of_nonneg_left hg (abs_nonneg x)
    _ = |β - β'| * (|x| * (x ^ 2 * Real.exp (-(m * x ^ 2)))) := by ring
    _ ≤ |β - β'| * (1 / m + 2 / m ^ 2) := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

theorem continuousAt_gaussC0 {β₀ : ℝ} (h : 0 < β₀) : ContinuousAt gaussC0 β₀ := by
  refine continuousAt_of_locally_lipschitz (half_pos h) (1 / (β₀ / 2)) fun β hβ => ?_
  rw [Real.dist_eq] at hβ
  rw [dist_eq_norm, Real.dist_eq, mul_comm]
  exact norm_gaussC0_sub_le (half_pos h) (by linarith [abs_lt.1 hβ]) (by linarith)

theorem continuousAt_xgaussC0 {β₀ : ℝ} (h : 0 < β₀) : ContinuousAt xgaussC0 β₀ := by
  refine continuousAt_of_locally_lipschitz (half_pos h)
    (1 / (β₀ / 2) + 2 / (β₀ / 2) ^ 2) fun β hβ => ?_
  rw [Real.dist_eq] at hβ
  rw [dist_eq_norm, Real.dist_eq, mul_comm]
  exact norm_xgaussC0_sub_le (half_pos h) (by linarith [abs_lt.1 hβ]) (by linarith)

/-! #### The parameters of Mehler's formula -/

theorem tendsto_inv_sq_nhdsGT : Tendsto (fun t : ℝ => t⁻¹ ^ 2) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact pow_pos (inv_pos.2 ht) 2

theorem tendsto_sinh_div : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  rw [Real.cosh_zero] at h
  refine h.congr fun s => ?_
  rw [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

theorem tendsto_tanh_div : Tendsto (fun s : ℝ => Real.tanh s / s) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    rw [← Real.cosh_zero]
    exact Real.continuous_cosh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := tendsto_sinh_div.div hc one_ne_zero
  rw [div_one] at h
  refine h.congr fun s => ?_
  simp only [Pi.div_apply]
  rw [Real.tanh_eq_sinh_div_cosh]; ring

theorem tendsto_sinh_two_div : Tendsto (fun s : ℝ => Real.sinh (2 * s) / 2 / s) (𝓝[>] 0)
    (𝓝 1) := by
  have h2 : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos two_pos hs
  refine (tendsto_sinh_div.comp h2).congr fun s => ?_
  simp only [Function.comp_apply]
  rw [div_div]

/-- `λ(t) = a/s` with `s = t⁻²`, `a = tanh s`: `e^{-a|x|²/2} = e^{-(λ/2)|x/t|²}`. -/
def lamT (t : ℝ) : ℝ := Real.tanh (t⁻¹ ^ 2) / t⁻¹ ^ 2

/-- `μ(t) = b/s` with `s = t⁻²`, `b = sinh(2s)/2`: `e^{-b|ξ|²} = e^{-μ|ξ/t|²}`. -/
def muT (t : ℝ) : ℝ := Real.sinh (2 * t⁻¹ ^ 2) / 2 / t⁻¹ ^ 2

theorem tendsto_lamT : Tendsto lamT atTop (𝓝 1) := tendsto_tanh_div.comp tendsto_inv_sq_nhdsGT

theorem tendsto_muT : Tendsto muT atTop (𝓝 1) :=
  tendsto_sinh_two_div.comp tendsto_inv_sq_nhdsGT

theorem lamT_pos {t : ℝ} (ht : 0 < t) : 0 < lamT t := by
  have hs : 0 < t⁻¹ ^ 2 := by positivity
  rw [lamT, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (div_pos (Real.sinh_pos_iff.2 hs) (Real.cosh_pos _)) hs

theorem muT_pos {t : ℝ} (ht : 0 < t) : 0 < muT t := by
  have hs : 0 < t⁻¹ ^ 2 := by positivity
  exact div_pos (div_pos (Real.sinh_pos_iff.2 (by positivity)) two_pos) hs

/-! #### `E_s = e^{-s(2N-n)}` -/

variable (n) in
/-- `E_s = e^{-s(2N - n)}` on `Λ_n`. -/
def expDeg (s : ℝ) : Λ n →L[ℂ] Λ n :=
  diag fun K => (Real.exp (-(s * (2 * (K.card : ℝ) - n))) : ℂ)

theorem diag_smul (c : ℂ) (d : Finset (Fin n) → ℂ) : diag (c • d) = c • diag d := by
  ext x K; simp [diag_apply, mul_assoc]

variable (n) in
/-- `diag` as a linear map. -/
def diagₗ : (Finset (Fin n) → ℂ) →ₗ[ℂ] (Λ n →L[ℂ] Λ n) where
  toFun := diag
  map_add' d d' := (diag_add d d').symm
  map_smul' c d := diag_smul c d

theorem compLpL_sub (S T : Λ n →L[ℂ] Λ n) :
    (S - T).compLpL 2 (volume : Measure (V n)) = S.compLpL 2 volume - T.compLpL 2 volume := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [(S - T).coeFn_compLpL (p := 2) (μ := volume) ξ,
    S.coeFn_compLpL (p := 2) (μ := volume) ξ, T.coeFn_compLpL (p := 2) (μ := volume) ξ,
    Lp.coeFn_sub (S.compLpL 2 volume ξ) (T.compLpL 2 volume ξ)] with x h1 h2 h3 h4
  rw [_root_.sub_apply, h4, Pi.sub_apply, h1, h2, h3,
    _root_.sub_apply]

theorem tendsto_expDeg :
    Tendsto (fun t : ℝ => (expDeg n (t⁻¹ ^ 2)).compLpL 2 (volume : Measure (V n))) atTop
      (𝓝 1) := by
  have hd : Tendsto (fun t : ℝ => fun K : Finset (Fin n) =>
      (Real.exp (-(t⁻¹ ^ 2 * (2 * (K.card : ℝ) - n))) : ℂ)) atTop (𝓝 fun _ => 1) := by
    rw [tendsto_pi_nhds]
    intro K
    have h0 : Tendsto (fun t : ℝ => t⁻¹ ^ 2) atTop (𝓝 0) :=
      tendsto_nhdsWithin_iff.1 tendsto_inv_sq_nhdsGT |>.1
    have h1 := ((h0.mul_const (2 * (K.card : ℝ) - n)).neg.rexp)
    rw [zero_mul, neg_zero, Real.exp_zero] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rw [Complex.ofReal_one] at h2
    exact h2
  have hc := ((diagₗ n).continuous_of_finiteDimensional.tendsto _).comp hd
  have hone : diagₗ n (fun _ => 1) = 1 := diag_one
  rw [hone] at hc
  rw [tendsto_iff_norm_sub_tendsto_zero] at hc ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hc
  rw [← compLpL_one, ← compLpL_sub]
  exact ContinuousLinearMap.norm_compLpL_le _

/-! #### The Mehler factorization of `u(t⁻¹B)` -/

theorem ext_oscBasis {A B : ℋ n →L[ℂ] ℋ n} (h : ∀ p, A (oscBasis n p) = B (oscBasis n p)) :
    A = B := by
  ext1 x
  have hA := ((oscBasis n).hasSum_repr x).mapL A
  have hB := ((oscBasis n).hasSum_repr x).mapL B
  simp only [map_smul, h] at hA hB
  exact hA.unique hB

/-- `ω ⊗ v` for a scalar Schwartz function `ω` and `v ∈ Λ_n`. -/
def tensorS (ω : 𝓢(V n, ℂ)) (v : Λ n) : 𝓢(V n, Λ n) :=
  SchwartzMap.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) ω

theorem tensorS_apply (ω : 𝓢(V n, ℂ)) (v : Λ n) (x : V n) : tensorS ω v x = ω x • v := rfl

theorem toLp_tensorS (ω : 𝓢(V n, ℂ)) (v : Λ n) :
    (tensorS ω v).toLp 2 = embL v (ω.toLp 2) := by
  refine Lp.ext ?_
  filter_upwards [(tensorS ω v).coeFn_toLp two_ne_zero (volume : Measure (V n)),
    coeFn_embL v (ω.toLp 2),
    ω.coeFn_toLp two_ne_zero (volume : Measure (V n))] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

theorem oscBasis_eq (α : Fin n → ℕ) (I : Finset (Fin n)) :
    oscBasis n (α, I) = embL (basisVec I) (Hermite.hermiteLp α) := by
  rw [coe_oscBasis, hermiteVecLp]
  exact toLp_tensorS _ _

theorem evenPart_of_even {g : ℝ → ℂ} (hg : ∀ x, g (-x) = g x) (r : ℝ) : evenPart g r = g r := by
  rw [evenPart, hg]; ring

theorem oddPart_of_even {g : ℝ → ℂ} (hg : ∀ x, g (-x) = g x) (r : ℝ) : oddPart g r = 0 := by
  rw [oddPart, hg, sub_self, zero_div]

theorem oscCalc_oscBasis_of_even (g : C₀(ℝ, ℂ)) (hg : ∀ x, g (-x) = g x)
    (p : (Fin n → ℕ) × Finset (Fin n)) :
    oscCalc n g (oscBasis n p) = g √(2 * (deg p : ℝ)) • oscBasis n p := by
  rw [oscCalc_apply, oscCalcFun_apply_of_mem g (oscBasis_mem_E p), block,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    P_eq_self (oscBasis_mem_E p), evenPart_of_even hg, oddPart_of_even hg, zero_smul, add_zero]

theorem expDeg_basisVec (s : ℝ) (I : Finset (Fin n)) :
    expDeg n s (basisVec I) = (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ) • basisVec I :=
  diag_basisVec _ _

theorem gaussC0_even (β : ℝ) : ∀ x, gaussC0 β (-x) = gaussC0 β x := fun x => by
  rw [gaussC0_neg, pow_zero, one_mul]

theorem xgaussC0_odd (β : ℝ) : ∀ x, xgaussC0 β (-x) = -xgaussC0 β x := fun x => by
  rw [xgaussC0_neg, pow_one, neg_one_mul]

/-- `e^{-sB²} = e^{-sH} ⊗ E_s`. -/
theorem oscCalc_gauss_eq {s : ℝ} (hs : 0 < s) :
    oscCalc n (gaussC0 s) = ampl (expNegSH n s) * (expDeg n s).compLpL 2 volume := by
  refine ext_oscBasis fun p => ?_
  obtain ⟨α, I⟩ := p
  rw [oscCalc_oscBasis_of_even _ (gaussC0_even _), mul_apply_eq_comp, oscBasis_eq,
    compLpL_embL, expDeg_basisVec, embL_smul, map_smul, ampl_embL, expNegSH_hermiteLp hs.le,
    map_smul, smul_smul, gaussC0_apply hs]
  congr 1
  rw [deg, oscEigen, Real.sq_sqrt (by positivity), ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- `u(t⁻¹B) = e^{-sH} ⊗ E_s` with `s = t⁻²`. -/
theorem oscCalcScaled_u_eq {t : ℝ} (ht : 0 < t) :
    oscCalcScaled n uC0 t =
      ampl (expNegSH n (t⁻¹ ^ 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume := by
  have hs : 0 < t⁻¹ ^ 2 := by positivity
  rw [oscCalcScaled_eq uC0 (gaussC0 (t⁻¹ ^ 2)) fun x => by
    rw [gaussC0_apply hs, uC0_apply]; congr 3; ring_nf]
  exact oscCalc_gauss_eq hs

theorem calcC_gauss (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    calcC n t (gaussC0 β) = ampl (mulOp (gaussianBCF n (β * t⁻¹ ^ 2))) := by
  rw [calcC, posCalc_of_even _ _ (gaussC0_even β)]
  congr 2
  ext x
  rw [rescale_apply, gaussianBCF_apply (by positivity)]
  change evenPart (gaussC0 β) ‖t⁻¹ • x‖ = _
  rw [evenPart_of_even (gaussC0_even β), gaussC0_apply hβ, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  congr 2; ring

theorem calcD_gauss (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    calcD n t (gaussC0 β) = ampl (heatOp n (β * t⁻¹ ^ 2)) := by
  rw [calcD, freqCalc_of_even _ _ (gaussC0_even β), heatOp]
  congr 2
  ext x
  rw [rescale_apply, gaussianBCF_apply (by positivity)]
  change evenPart (gaussC0 β) ‖t⁻¹ • x‖ = _
  rw [evenPart_of_even (gaussC0_even β), gaussC0_apply hβ, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  congr 2; ring

/-- `u(t⁻¹B) = W_a e^{bΔ} W_a ⊗ E_s` (Mehler), written with the dilated operators:
`u(t⁻¹B) = g_{λ/2}(C_t) g_μ(D_t) g_{λ/2}(C_t) E_s` with `g_β(x) = e^{-βx²}`. -/
theorem oscCalcScaled_u_eq_mehler {t : ℝ} (ht : 0 < t) :
    oscCalcScaled n uC0 t = calcC n t (gaussC0 (lamT t / 2)) * calcD n t (gaussC0 (muT t)) *
      calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume := by
  have hs : 0 < t⁻¹ ^ 2 := by positivity
  rw [oscCalcScaled_u_eq ht, mehler hs, calcC_gauss t (half_pos (lamT_pos ht)),
    calcD_gauss t (muT_pos ht)]
  have e1 : lamT t / 2 * t⁻¹ ^ 2 = Real.tanh (t⁻¹ ^ 2) / 2 := by
    rw [lamT]; field_simp
  have e2 : muT t * t⁻¹ ^ 2 = Real.sinh (2 * t⁻¹ ^ 2) / 2 := by
    rw [muT]; field_simp
  rw [e1, e2, ← amplHom_apply, ← amplHom_apply, ← amplHom_apply, ← map_mul, ← map_mul]
  rfl

/-! #### The odd generator `v(t⁻¹B)` on the Hermite basis -/

theorem oddPart_of_odd {g : ℝ → ℂ} (hg : ∀ x, g (-x) = -g x) (r : ℝ) : oddPart g r = g r := by
  rw [oddPart, hg]; ring

theorem oddC0_xgauss_apply {β : ℝ} (hβ : 0 < β) (j : Fin n) (y : V n) :
    oddC0 (xgaussC0 β) j y = ((y j : ℝ) : ℂ) * gaussianBCF n β y := by
  rw [oddC0_apply, oddPart_of_odd (xgaussC0_odd β), xgaussC0_apply hβ,
    gaussianBCF_apply hβ.le]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
    push_cast
    field_simp

/-- `x ↦ x_j e^{-c|x|²}` as a bounded continuous function (for `c > 0`). -/
def XG (c : ℝ) (j : Fin n) : V n →ᵇ ℂ := (oddC0 (xgaussC0 c) j).toBCF

theorem XG_apply {c : ℝ} (hc : 0 < c) (j : Fin n) (y : V n) :
    XG c j y = ((y j : ℝ) : ℂ) * gaussianBCF n c y :=
  oddC0_xgauss_apply hc j y

theorem coe_XG {c : ℝ} (hc : 0 < c) (j : Fin n) :
    ⇑(XG c j) = fun y : V n => ((y j : ℝ) : ℂ) * gaussianBCF n c y :=
  funext (XG_apply hc j)

theorem rescale_XG {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) (j : Fin n) :
    rescale t⁻¹ (oddC0 (xgaussC0 β) j).toBCF = ((t⁻¹ : ℝ) : ℂ) • XG (β * t⁻¹ ^ 2) j := by
  ext y
  rw [rescale_apply, _root_.smul_apply, XG_apply (by positivity),
    smul_eq_mul]
  change oddC0 (xgaussC0 β) j (t⁻¹ • y) = _
  rw [oddC0_xgauss_apply hβ, gaussianBCF_apply hβ.le, gaussianBCF_apply (by positivity),
    PiLp.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  push_cast
  ring_nf

theorem hasTemperateGrowth_gaussianBCF {c : ℝ} (hc : 0 ≤ c) :
    (⇑(gaussianBCF n c)).HasTemperateGrowth := by
  have h1 := (Hermite.gaussianC (V n)).hasTemperateGrowth
  have h2 := h1.comp (f := fun y : V n => Real.sqrt (2 * c) • y) (by fun_prop)
  convert h2 using 1
  ext y
  rw [gaussianBCF_apply hc, Function.comp_apply, Hermite.gaussianC_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  congr 3; ring_nf

theorem hasTemperateGrowth_XG {c : ℝ} (hc : 0 < c) (j : Fin n) :
    (⇑(XG c j)).HasTemperateGrowth := by
  rw [coe_XG hc]
  exact (Hermite.hasTemperateGrowth_coord j).mul (hasTemperateGrowth_gaussianBCF hc.le)

theorem toLp_smulLeftCLM (φ : V n →ᵇ ℂ) (hφ : (⇑φ).HasTemperateGrowth) (ζ : 𝓢(V n, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ ⇑φ ζ).toLp 2 = mulOp φ (ζ.toLp 2) := by
  refine Lp.ext ?_
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ ⇑φ ζ).coeFn_toLp two_ne_zero (volume : Measure (V n)),
    coeFn_mulOp φ (ζ.toLp 2), ζ.coeFn_toLp two_ne_zero (volume : Measure (V n))] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hφ, smul_eq_mul]

/-- `B (ω ⊗ v) = ∑ⱼ (x_j ω ⊗ c₊(e_j) v + ∂_j ω ⊗ c₋(e_j) v)`. -/
theorem B_tensorS (ω : 𝓢(V n, ℂ)) (v : Λ n) :
    B n (tensorS ω v) = ∑ j, (tensorS (SchwartzMap.smulLeftCLM ℂ
      (fun y : V n => ((y j : ℝ) : ℂ)) ω) (cPlus n (stdVec j) v) +
      tensorS (LineDeriv.lineDerivOp (stdVec j) ω) (cMinus n (stdVec j) v)) := by
  refine SchwartzMap.ext fun y => ?_
  rw [B_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : fderiv ℝ (tensorS ω v) y (stdVec j) = LineDeriv.lineDerivOp (stdVec j) ω y • v := by
    rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, tensorS, lineDerivOp_postcompCLM]; rfl
  rw [_root_.add_apply, tensorS_apply, tensorS_apply, tensorS_apply, hd,
    SchwartzMap.smulLeftCLM_apply_apply (Hermite.hasTemperateGrowth_coord j), map_smul, map_smul,
    smul_smul, smul_eq_mul]

theorem hasFDerivAt_gaussianBCF {c : ℝ} (hc : 0 ≤ c) (y : V n) :
    HasFDerivAt (⇑(gaussianBCF n c)) (Complex.ofRealCLM.comp
      ((-(2 * c) * Real.exp (-(c * ‖y‖ ^ 2))) • innerSL ℝ y)) y := by
  have h1 := ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_mul c).neg).exp
  have h2 := (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (-(c * ‖y‖ ^ 2)))).comp y h1
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      _root_.neg_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      Pi.neg_apply]
    push_cast
    ring_nf
  · rw [gaussianBCF_apply hc x]; simp

/-- Product rule: `∂_j (e^{-c|x|²} χ) = e^{-c|x|²} ∂_j χ - 2c x_j e^{-c|x|²} χ`. -/
theorem lineDeriv_smulLeft_gaussianBCF {c : ℝ} (hc : 0 < c) (j : Fin n) (χ : 𝓢(V n, ℂ)) :
    LineDeriv.lineDerivOp (stdVec j) (SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n c) χ) =
      SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n c) (LineDeriv.lineDerivOp (stdVec j) χ) -
        ((2 * c : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ ⇑(XG c j) χ := by
  have hG := hasTemperateGrowth_gaussianBCF (n := n) hc.le
  ext y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, _root_.sub_apply, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hG,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_XG hc j),
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (⇑(SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n c) χ))
      (gaussianBCF n c y • fderiv ℝ χ y + (Complex.ofRealCLM.comp
        ((-(2 * c) * Real.exp (-(c * ‖y‖ ^ 2))) • innerSL ℝ y)).smulRight (χ y)) y := by
    have := (hasFDerivAt_gaussianBCF hc.le y).smul (χ.hasFDerivAt y)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact SchwartzMap.smulLeftCLM_apply_apply hG χ y
  rw [hf.fderiv, XG_apply hc, gaussianBCF_apply hc.le]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [stdVec, EuclideanSpace.inner_single_right]
  simp only [conj_trivial]
  push_cast
  ring

theorem hasTemperateGrowth_two_pi_comp {g : V n → ℂ} (hg : g.HasTemperateGrowth) :
    (fun ξ : V n => g ((2 * Real.pi) • ξ)).HasTemperateGrowth :=
  hg.comp (f := fun ξ : V n => (2 * Real.pi) • ξ) (by fun_prop)

/-- `∂_j e^{bΔ} ω = i (ξ_j e^{-b|ξ|²})(D) ω` on Schwartz functions. -/
theorem lineDeriv_heat {b : ℝ} (hb : 0 < b) (j : Fin n) (ω : 𝓢(V n, ℂ)) :
    LineDeriv.lineDerivOp (stdVec j) (schwartzFourierMult (gaussianBCF n b) ω) =
      Complex.I • schwartzFourierMult (XG b j) ω := by
  have h := schwartzFourierMult_coord j (schwartzFourierMult (gaussianBCF n b) ω)
  have hcomp : schwartzFourierMult (fun ξ => ((ξ j : ℝ) : ℂ))
      (schwartzFourierMult (gaussianBCF n b) ω) = schwartzFourierMult (XG b j) ω := by
    rw [schwartzFourierMult, schwartzFourierMult, schwartzFourierMult,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_two_pi_comp (Hermite.hasTemperateGrowth_coord j))
        (hasTemperateGrowth_two_pi_comp (hasTemperateGrowth_gaussianBCF hb.le)), coe_XG hb]
    rfl
  rw [hcomp] at h
  rw [h, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rfl

theorem toLp_sub_s (f g : 𝓢(V n, ℂ)) :
    (f - g).toLp 2 (volume : Measure (V n)) = f.toLp 2 volume - g.toLp 2 volume :=
  map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (V n))) f g

theorem toLp_smul_s (c : ℂ) (f : 𝓢(V n, ℂ)) :
    (c • f).toLp 2 (volume : Measure (V n)) = c • f.toLp 2 volume :=
  map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (V n))) c f

theorem toLp_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(V n, Λ n)) :
    (∑ i ∈ s, f i).toLp 2 (volume : Measure (V n)) = ∑ i ∈ s, (f i).toLp 2 volume :=
  map_sum (toL2 n) f s

theorem toLp_add (f g : 𝓢(V n, Λ n)) :
    (f + g).toLp 2 (volume : Measure (V n)) = f.toLp 2 volume + g.toLp 2 volume :=
  map_add (toL2 n) f g

theorem hermiteVec_toLp (α : Fin n → ℕ) (v : Λ n) :
    (hermiteVec α v).toLp 2 = embL v (Hermite.hermiteLp α) :=
  toLp_tensorS _ _

theorem posCalc_xgauss {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) {t β : ℝ}
    (ht : 0 < t) (hβ : 0 < β) :
    posCalc hL t (xgaussC0 β) = ∑ j, ((t⁻¹ : ℝ) : ℂ) •
      (ampl (mulOp (XG (β * t⁻¹ ^ 2) j)) * (L (stdVec j)).compLpL 2 volume) := by
  rw [posCalc_of_odd hL t (xgaussC0_odd β)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rescale_XG ht hβ, mulOp_smul, ← amplHom_apply, map_smul, amplHom_apply, smul_mul_assoc]

theorem freqCalc_xgauss {L : V n →ₗ[ℝ] (Λ n →L[ℂ] Λ n)} (hL : IsCliffordSymbol L) {t β : ℝ}
    (ht : 0 < t) (hβ : 0 < β) :
    freqCalc hL t (xgaussC0 β) = ∑ j, ((t⁻¹ : ℝ) : ℂ) •
      (ampl (fourierMult (XG (β * t⁻¹ ^ 2) j)) * (L (stdVec j)).compLpL 2 volume) := by
  rw [freqCalc_of_odd hL t (xgaussC0_odd β)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rescale_XG ht hβ, fourierMult_smul, ← amplHom_apply, map_smul, amplHom_apply,
    smul_mul_assoc]

theorem calcC_xgauss {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    calcC n t (xgaussC0 β) = ∑ j, ((t⁻¹ : ℝ) : ℂ) •
      (ampl (mulOp (XG (β * t⁻¹ ^ 2) j)) * (cPlus n (stdVec j)).compLpL 2 volume) :=
  posCalc_xgauss _ ht hβ

theorem calcD_xgauss {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    calcD n t (xgaussC0 β) = ∑ j, ((t⁻¹ : ℝ) : ℂ) •
      (ampl (fourierMult (XG (β * t⁻¹ ^ 2) j)) *
        (Complex.I • cMinus n (stdVec j)).compLpL 2 volume) :=
  freqCalc_xgauss _ ht hβ

theorem posCalcD_xgauss {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 β) = ∑ j, ((t⁻¹ : ℝ) : ℂ) •
      (ampl (mulOp (XG (β * t⁻¹ ^ 2) j)) *
        (Complex.I • cMinus n (stdVec j)).compLpL 2 volume) :=
  posCalc_xgauss _ ht hβ

theorem toLp_heat {b : ℝ} (hb : 0 ≤ b) (ω : 𝓢(V n, ℂ)) :
    (schwartzFourierMult (gaussianBCF n b) ω).toLp 2 = heatOp n b (ω.toLp 2) :=
  (fourierMult_toLp _ (hasTemperateGrowth_gaussianBCF hb) ω).symm

theorem toLp_coord_gauss {c : ℝ} (hc : 0 < c) (j : Fin n) (χ : 𝓢(V n, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ (fun y : V n => ((y j : ℝ) : ℂ))
      (SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n c) χ)).toLp 2 = mulOp (XG c j) (χ.toLp 2) := by
  rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply (Hermite.hasTemperateGrowth_coord j)
      (hasTemperateGrowth_gaussianBCF hc.le),
    show ((fun y : V n => ((y j : ℝ) : ℂ)) * ⇑(gaussianBCF n c)) = ⇑(XG c j) by
      rw [coe_XG hc]; rfl,
    toLp_smulLeftCLM _ (hasTemperateGrowth_XG hc j)]

theorem toLp_lineDeriv_gauss_heat {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (j : Fin n)
    (ω : 𝓢(V n, ℂ)) :
    (LineDeriv.lineDerivOp (stdVec j) (SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n c)
      (schwartzFourierMult (gaussianBCF n b) ω))).toLp 2 =
      mulOp (gaussianBCF n c) (Complex.I • fourierMult (XG b j) (ω.toLp 2)) -
        ((2 * c : ℝ) : ℂ) • mulOp (XG c j) (heatOp n b (ω.toLp 2)) := by
  rw [lineDeriv_smulLeft_gaussianBCF hc, lineDeriv_heat hb, toLp_sub_s, toLp_smul_s,
    toLp_smulLeftCLM _ (hasTemperateGrowth_gaussianBCF hc.le), toLp_smul_s,
    toLp_smulLeftCLM _ (hasTemperateGrowth_XG hc j), toLp_heat hb.le,
    ← fourierMult_toLp _ (hasTemperateGrowth_XG hb j)]

theorem B_smul_tensorS_toLp (c : ℂ) (ω : 𝓢(V n, ℂ)) (v : Λ n) :
    (B n (c • tensorS ω v)).toLp 2 = c • ∑ j,
      (embL (cPlus n (stdVec j) v)
          ((SchwartzMap.smulLeftCLM ℂ (fun y : V n => ((y j : ℝ) : ℂ)) ω).toLp 2) +
        embL (cMinus n (stdVec j) v) ((LineDeriv.lineDerivOp (stdVec j) ω).toLp 2)) := by
  rw [ContinuousLinearMap.map_smul, toLp_smul, B_tensorS, toLp_sum]
  simp only [toLp_add, toLp_tensorS]

set_option maxHeartbeats 400000 in
-- the proof elaborates several large Schwartz-space and `L²` expressions
/-- The left side of the exact identity for `v(t⁻¹B)` on the basis vector `h_α ⊗ e_I`,
computed with `B = C + D` on a Schwartz representative of `t⁻¹ u(t⁻¹B)(h_α ⊗ e_I)`. -/
theorem oscCalcScaled_v_apply {t s a b : ℝ} (ht : 0 < t) (hs : s = t⁻¹ ^ 2)
    (ha : a = Real.tanh s) (hb : b = Real.sinh (2 * s) / 2) (α : Fin n → ℕ)
    (I : Finset (Fin n)) :
    oscCalcScaled n vC0 t (embL (basisVec I) (Hermite.hermiteLp α)) =
      (((t⁻¹ : ℝ) : ℂ) * (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ)) • ∑ j,
        (embL (cPlus n (stdVec j) (basisVec I)) (mulOp (XG (a / 2) j)
            (heatOp n b (mulOp (gaussianBCF n (a / 2)) (Hermite.hermiteLp α)))) +
          embL (cMinus n (stdVec j) (basisVec I)) (mulOp (gaussianBCF n (a / 2))
              (Complex.I • fourierMult (XG b j) (mulOp (gaussianBCF n (a / 2))
                (Hermite.hermiteLp α))) -
            ((2 * (a / 2) : ℝ) : ℂ) • mulOp (XG (a / 2) j)
              (heatOp n b (mulOp (gaussianBCF n (a / 2)) (Hermite.hermiteLp α))))) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have ha0 : 0 < a / 2 := by
    rw [ha, Real.tanh_eq_sinh_div_cosh]
    exact half_pos (div_pos (Real.sinh_pos_iff.2 hs0) (Real.cosh_pos _))
  have hb0 : 0 < b := by rw [hb]; exact div_pos (Real.sinh_pos_iff.2 (by positivity)) two_pos
  have hGa' := hasTemperateGrowth_gaussianBCF (n := n) ha0.le
  have hfh : ∀ x, (((t⁻¹ : ℝ) : ℂ) • xgaussC0 s) x = x * (((t⁻¹ : ℝ) : ℂ) • gaussC0 s) x :=
    fun x => by
      rw [_root_.smul_apply, _root_.smul_apply,
        xgaussC0_apply hs0, gaussC0_apply hs0, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  rw [oscCalcScaled_eq vC0 (((t⁻¹ : ℝ) : ℂ) • xgaussC0 s) fun x => by
    rw [_root_.smul_apply, xgaussC0_apply hs0, vC0_apply, smul_eq_mul, hs]
    push_cast; ring_nf]
  have hmem : (hermiteVec α (basisVec I)).toLp 2 volume ∈ ⨆ k, E n k := by
    have h1 : oscBasis n (α, I) = (hermiteVec α (basisVec I)).toLp 2 := by
      rw [coe_oscBasis]; rfl
    rw [← h1]; exact Submodule.mem_iSup_of_mem _ (oscBasis_mem_E (α, I))
  obtain ⟨ψ, -, hψ1, hψ2, -⟩ := oscCalc_mul_id _ _ hfh hmem
  rw [← hermiteVec_toLp, hψ2]
  -- the Schwartz representative `ψ = t⁻¹ E_s W_a e^{bΔ} W_a (h_α ⊗ e_I)`
  have hψ : ψ = (((t⁻¹ : ℝ) : ℂ) * (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ)) •
      tensorS (SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n (a / 2)) (schwartzFourierMult
        (gaussianBCF n b) (SchwartzMap.smulLeftCLM ℂ ⇑(gaussianBCF n (a / 2))
          (Hermite.hermite α)))) (basisVec I) := by
    apply toL2_injective
    have hm := mehler (n := n) hs0
    rw [← ha, ← hb] at hm
    rw [toL2_apply, toL2_apply, hψ1, toLp_smul, toLp_tensorS, toLp_smulLeftCLM _ hGa',
      toLp_heat hb0.le, toLp_smulLeftCLM _ hGa', map_smul, oscCalc_gauss_eq hs0,
      _root_.smul_apply, hermiteVec_toLp, mul_apply_eq_comp,
      compLpL_embL, expDeg_basisVec, embL_smul, map_smul, ampl_embL, hm, smul_smul]
    rfl
  rw [hψ, B_smul_tensorS_toLp, show Hermite.hermiteLp α = (Hermite.hermite α).toLp 2 from rfl]
  simp only [toLp_coord_gauss ha0, toLp_lineDeriv_gauss_heat ha0 hb0, toLp_heat hb0.le,
    toLp_smulLeftCLM _ hGa']

/-- The three terms of the exact identity for `v(t⁻¹B)` on basis vectors. -/
theorem vTerm1_apply {t s a b : ℝ} (ht : 0 < t) (hs : s = t⁻¹ ^ 2)
    (ha : a = Real.tanh s) (hb : b = Real.sinh (2 * s) / 2) (α : Fin n → ℕ)
    (I : Finset (Fin n)) :
    (calcC n t (xgaussC0 (lamT t / 2)) * calcD n t (gaussC0 (muT t)) *
        calcC n t (gaussC0 (lamT t / 2)) * (expDeg n s).compLpL 2 volume : ℋ n →L[ℂ] ℋ n)
        (embL (basisVec I) (Hermite.hermiteLp α)) =
      ∑ j, (((t⁻¹ : ℝ) : ℂ) * (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ)) •
        embL (cPlus n (stdVec j) (basisVec I)) (mulOp (XG (a / 2) j)
          (heatOp n b (mulOp (gaussianBCF n (a / 2)) (Hermite.hermiteLp α)))) := by
  have hl : 0 < lamT t / 2 := half_pos (lamT_pos ht)
  have hm : 0 < muT t := muT_pos ht
  have e1 : lamT t / 2 * t⁻¹ ^ 2 = a / 2 := by rw [lamT, ha, hs]; field_simp
  have e2 : muT t * t⁻¹ ^ 2 = b := by rw [muT, hb, hs]; field_simp
  rw [calcC_gauss t hl, calcD_gauss t hm, calcC_xgauss ht hl, e1, e2]
  simp only [mul_apply_eq_comp, _root_.sum_apply,
    _root_.smul_apply, compLpL_embL, expDeg_basisVec, embL_smul, map_smul,
    ampl_embL, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem vTerm2_apply {t s a b : ℝ} (ht : 0 < t) (hs : s = t⁻¹ ^ 2)
    (ha : a = Real.tanh s) (hb : b = Real.sinh (2 * s) / 2) (α : Fin n → ℕ)
    (I : Finset (Fin n)) :
    (calcC n t (gaussC0 (lamT t / 2)) * calcD n t (xgaussC0 (muT t)) *
        calcC n t (gaussC0 (lamT t / 2)) * (expDeg n s).compLpL 2 volume : ℋ n →L[ℂ] ℋ n)
        (embL (basisVec I) (Hermite.hermiteLp α)) =
      ∑ j, (((t⁻¹ : ℝ) : ℂ) * (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ) * Complex.I) •
        embL (cMinus n (stdVec j) (basisVec I)) (mulOp (gaussianBCF n (a / 2))
          (fourierMult (XG b j) (mulOp (gaussianBCF n (a / 2)) (Hermite.hermiteLp α)))) := by
  have hl : 0 < lamT t / 2 := half_pos (lamT_pos ht)
  have hm : 0 < muT t := muT_pos ht
  have e1 : lamT t / 2 * t⁻¹ ^ 2 = a / 2 := by rw [lamT, ha, hs]; field_simp
  have e2 : muT t * t⁻¹ ^ 2 = b := by rw [muT, hb, hs]; field_simp
  rw [calcC_gauss t hl, calcD_xgauss ht hm, e1, e2]
  simp only [mul_apply_eq_comp, _root_.sum_apply,
    _root_.smul_apply, compLpL_embL, expDeg_basisVec, embL_smul, map_smul,
    ampl_embL, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem vTerm3_apply {t s a b : ℝ} (ht : 0 < t) (hs : s = t⁻¹ ^ 2)
    (ha : a = Real.tanh s) (hb : b = Real.sinh (2 * s) / 2) (α : Fin n → ℕ)
    (I : Finset (Fin n)) :
    (posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 (lamT t / 2)) *
        calcD n t (gaussC0 (muT t)) * calcC n t (gaussC0 (lamT t / 2)) *
        (expDeg n s).compLpL 2 volume : ℋ n →L[ℂ] ℋ n) (embL (basisVec I) (Hermite.hermiteLp α)) =
      ∑ j, (((t⁻¹ : ℝ) : ℂ) * (Real.exp (-(s * (2 * (I.card : ℝ) - n))) : ℂ) * Complex.I) •
        embL (cMinus n (stdVec j) (basisVec I)) (mulOp (XG (a / 2) j)
          (heatOp n b (mulOp (gaussianBCF n (a / 2)) (Hermite.hermiteLp α)))) := by
  have hl : 0 < lamT t / 2 := half_pos (lamT_pos ht)
  have hm : 0 < muT t := muT_pos ht
  have e1 : lamT t / 2 * t⁻¹ ^ 2 = a / 2 := by rw [lamT, ha, hs]; field_simp
  have e2 : muT t * t⁻¹ ^ 2 = b := by rw [muT, hb, hs]; field_simp
  rw [calcC_gauss t hl, calcD_gauss t hm, posCalcD_xgauss ht hl, e1, e2]
  simp only [mul_apply_eq_comp, _root_.sum_apply,
    _root_.smul_apply, compLpL_embL, expDeg_basisVec, embL_smul, map_smul,
    ampl_embL, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

theorem I_mul_mul_I (x y : ℂ) : Complex.I * x * (y * Complex.I) = -(x * y) := by
  ring_nf; rw [Complex.I_sq]; ring

/-- **The exact identity for `v(t⁻¹B)`** (vault proof, item 3, second identity): with
`s = t⁻²`, `a = tanh s`, `R_t = P_t e^{bΔ} W_a E_s + W_a Q_t W_a E_s - (a/t) Ĉ_a e^{bΔ} W_a E_s`
where `P_t = (x e^{-λx²/2})(C_t)`, `Q_t = (x e^{-μx²})(D_t)` and
`t⁻¹ ĉ(x) e^{-a|x|²/2} = -i (x e^{-λx²/2})(i ĉ(x)/t)`. -/
theorem oscCalcScaled_v_eq {t : ℝ} (ht : 0 < t) :
    oscCalcScaled n vC0 t =
      calcC n t (xgaussC0 (lamT t / 2)) * calcD n t (gaussC0 (muT t)) *
        calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume +
      calcC n t (gaussC0 (lamT t / 2)) * calcD n t (xgaussC0 (muT t)) *
        calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume +
      (Complex.I * (Real.tanh (t⁻¹ ^ 2) : ℂ)) •
        (posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 (lamT t / 2)) *
          calcD n t (gaussC0 (muT t)) * calcC n t (gaussC0 (lamT t / 2)) *
          (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume) := by
  refine ext_oscBasis fun p => ?_
  obtain ⟨α, I⟩ := p
  rw [oscBasis_eq, _root_.add_apply, _root_.add_apply,
    _root_.smul_apply,
    oscCalcScaled_v_apply ht rfl rfl rfl α I, vTerm1_apply ht rfl rfl rfl α I,
    vTerm2_apply ht rfl rfl rfl α I, vTerm3_apply ht rfl rfl rfl α I]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul]
  rw [I_mul_mul_I]
  push_cast
  module

/-! #### Asymptotic estimates -/

theorem tendsto_mul_sub_mul {R : Type*} [NormedRing R] {l : Filter ℝ} {A A' B B' : ℝ → R}
    {C : ℝ} (hA : Tendsto (fun t => A t - A' t) l (𝓝 0))
    (hB : Tendsto (fun t => B t - B' t) l (𝓝 0)) (hAC : ∀ᶠ t in l, ‖A t‖ ≤ C)
    (hBC : ∀ᶠ t in l, ‖B' t‖ ≤ C) :
    Tendsto (fun t => A t * B t - A' t * B' t) l (𝓝 0) := by
  have e : ∀ t, A t * B t - A' t * B' t = A t * (B t - B' t) + (A t - A' t) * B' t :=
    fun t => by noncomm_ring
  simp_rw [e]
  rw [← add_zero (0 : R)]
  exact (isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of_eventually_le hAC) hB).add
    (hA.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hBC))

theorem norm_mul_le_one {R : Type*} [NormedRing R] {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ 1 :=
  (norm_mul_le_of_le ha hb).trans (le_of_eq (one_mul 1))

theorem norm_calcC_sub_le (t : ℝ) (f g : C₀(ℝ, ℂ)) :
    ‖calcC n t f - calcC n t g‖ ≤ ‖f - g‖ := by
  rw [← map_sub]; exact NonUnitalStarAlgHom.norm_apply_le _ _

theorem norm_calcD_sub_le (t : ℝ) (f g : C₀(ℝ, ℂ)) :
    ‖calcD n t f - calcD n t g‖ ≤ ‖f - g‖ := by
  rw [← map_sub]; exact NonUnitalStarAlgHom.norm_apply_le _ _

theorem tendsto_calcC_sub {F : ℝ → C₀(ℝ, ℂ)} {f : C₀(ℝ, ℂ)} (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun t => calcC n t (F t) - calcC n t f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_calcC_sub_le t _ _) hF

theorem tendsto_calcD_sub {F : ℝ → C₀(ℝ, ℂ)} {f : C₀(ℝ, ℂ)} (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun t => calcD n t (F t) - calcD n t f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_calcD_sub_le t _ _) hF

theorem tendsto_gauss_lamT :
    Tendsto (fun t => gaussC0 (lamT t / 2)) atTop (𝓝 (gaussC0 (1 / 2))) :=
  (continuousAt_gaussC0 (half_pos one_pos)).tendsto.comp (tendsto_lamT.div_const 2)

theorem tendsto_xgauss_lamT :
    Tendsto (fun t => xgaussC0 (lamT t / 2)) atTop (𝓝 (xgaussC0 (1 / 2))) :=
  (continuousAt_xgaussC0 (half_pos one_pos)).tendsto.comp (tendsto_lamT.div_const 2)

theorem tendsto_gauss_muT : Tendsto (fun t => gaussC0 (muT t)) atTop (𝓝 (gaussC0 1)) :=
  (continuousAt_gaussC0 one_pos).tendsto.comp tendsto_muT

theorem tendsto_xgauss_muT : Tendsto (fun t => xgaussC0 (muT t)) atTop (𝓝 (xgaussC0 1)) :=
  (continuousAt_xgaussC0 one_pos).tendsto.comp tendsto_muT

theorem norm_calcC_le (t : ℝ) (f : C₀(ℝ, ℂ)) : ‖calcC n t f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ _

theorem norm_calcD_le (t : ℝ) (f : C₀(ℝ, ℂ)) : ‖calcD n t f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ _

theorem tendsto_expDeg_sub :
    Tendsto (fun t : ℝ => (expDeg n (t⁻¹ ^ 2)).compLpL 2 (volume : Measure (V n)) - 1) atTop
      (𝓝 0) :=
  tendsto_sub_nhds_zero_iff.2 tendsto_expDeg

/-- Graded commutators of the Gaussians (item 2 with `p = q = 0`). -/
theorem tendsto_comm_gauss (β β' : ℝ) :
    Tendsto (fun t => calcD n t (gaussC0 β) * calcC n t (gaussC0 β') -
      calcC n t (gaussC0 β') * calcD n t (gaussC0 β)) atTop (𝓝 0) := by
  have h := tendsto_gradedCommutator (n := n) (gaussC0 β) (gaussC0 β') 0 0 (gaussC0_neg β)
    (gaussC0_neg β')
  rw [← tendsto_zero_iff_norm_tendsto_zero] at h
  simpa using h

/-- Vault `oscillator_asymptotic_factorization`, item 3, first identity:
`‖u(t⁻¹B) - u(D_t) u(C_t)‖ → 0` as `t → ∞`. -/
theorem tendsto_oscCalcScaled_u :
    Tendsto (fun t => ‖oscCalcScaled n uC0 t - calcD n t uC0 * calcC n t uC0‖) atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hb : ∀ β t, ‖calcC n t (gaussC0 β)‖ ≤ 1 := fun β t =>
    (norm_calcC_le t _).trans (norm_gaussC0_le β)
  have hbD : ∀ β t, ‖calcD n t (gaussC0 β)‖ ≤ 1 := fun β t =>
    (norm_calcD_le t _).trans (norm_gaussC0_le β)
  -- replace `a, b, E_s` by `s, s, 1`
  have h1 := tendsto_mul_sub_mul (C := 1) (tendsto_calcC_sub (n := n) tendsto_gauss_lamT)
    (tendsto_calcD_sub (n := n) tendsto_gauss_muT) (Eventually.of_forall fun t => hb _ t)
    (Eventually.of_forall fun t => hbD _ t)
  have h2 := tendsto_mul_sub_mul (C := 1) h1 (tendsto_calcC_sub (n := n) tendsto_gauss_lamT)
    (Eventually.of_forall fun t => norm_mul_le_one (hb _ t) (hbD _ t))
    (Eventually.of_forall fun t => hb _ t)
  have h3 := tendsto_mul_sub_mul (C := 1) h2 (tendsto_expDeg_sub (n := n))
    (Eventually.of_forall fun t => norm_mul_le_one (norm_mul_le_one (hb _ t) (hbD _ t)) (hb _ t))
    (Eventually.of_forall fun t => ContinuousLinearMap.norm_id_le)
  -- commute `g_{1/2}(C_t)` past `g_1(D_t)`
  have h4 : Tendsto (fun t => calcC n t (gaussC0 (1 / 2)) * calcD n t (gaussC0 1) *
      calcC n t (gaussC0 (1 / 2)) - calcD n t (gaussC0 1) * calcC n t (gaussC0 (1 / 2)) *
      calcC n t (gaussC0 (1 / 2))) atTop (𝓝 0) := by
    have h := (tendsto_comm_gauss (n := n) 1 (1 / 2)).neg
    rw [neg_zero] at h
    have := h.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => hb (1 / 2) t))
    refine (this.congr fun t => ?_)
    noncomm_ring
  have h5 := h3.add h4
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [oscCalcScaled_u_eq_mehler ht, uC0_eq, mul_one, mul_assoc (calcD n t (gaussC0 1)),
    ← map_mul, gaussC0_mul_gaussC0 (half_pos one_pos) (half_pos one_pos), add_halves]
  abel

theorem norm_calcC_gauss_le (β t : ℝ) : ‖calcC n t (gaussC0 β)‖ ≤ 1 :=
  (norm_calcC_le t _).trans (norm_gaussC0_le β)

theorem norm_calcD_gauss_le (β t : ℝ) : ‖calcD n t (gaussC0 β)‖ ≤ 1 :=
  (norm_calcD_le t _).trans (norm_gaussC0_le β)

theorem norm_xgaussC0_le_five {β : ℝ} (hβ : 1 / 4 ≤ β) : ‖xgaussC0 β‖ ≤ 5 := by
  have hβ0 : 0 < β := by linarith
  refine (norm_xgaussC0_le hβ0).trans ?_
  have : 1 / β ≤ 4 := by rw [div_le_iff₀ hβ0]; linarith
  linarith

theorem eventually_lamT : ∀ᶠ t in atTop, 1 / 4 ≤ lamT t / 2 :=
  (tendsto_lamT.div_const 2).eventually (Ici_mem_nhds (by norm_num))

theorem eventually_muT : ∀ᶠ t in atTop, 1 / 4 ≤ muT t :=
  tendsto_muT.eventually (Ici_mem_nhds (by norm_num))

theorem eventually_norm_expDeg_le :
    ∀ᶠ t in atTop, ‖(expDeg n (t⁻¹ ^ 2)).compLpL 2 (volume : Measure (V n))‖ ≤ 2 := by
  filter_upwards [(tendsto_expDeg_sub (n := n)).norm.eventually (Iic_mem_nhds
    (show ‖(0 : ℋ n →L[ℂ] ℋ n)‖ < 1 by simp))] with t ht
  calc _ = ‖((expDeg n (t⁻¹ ^ 2)).compLpL 2 (volume : Measure (V n)) - 1) + 1‖ := by
        rw [sub_add_cancel]
    _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add ht ContinuousLinearMap.norm_id_le)
    _ = 2 := by norm_num

theorem norm_one_le_five : ‖(1 : ℋ n →L[ℂ] ℋ n)‖ ≤ 5 :=
  ContinuousLinearMap.norm_id_le.trans (by norm_num)

/-- First term: `P_t e^{bΔ} W_a E_s ≈ v_{1/2}(C_t) u(D_t) u_{1/2}(C_t)`. -/
theorem tendsto_vTerm1 : Tendsto (fun t =>
    calcC n t (xgaussC0 (lamT t / 2)) * calcD n t (gaussC0 (muT t)) *
      calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume -
    calcC n t (xgaussC0 (1 / 2)) * calcD n t (gaussC0 1) * calcC n t (gaussC0 (1 / 2)) * 1)
    atTop (𝓝 0) := by
  have hxC : ∀ᶠ t in atTop, ‖calcC n t (xgaussC0 (lamT t / 2))‖ ≤ 5 :=
    eventually_lamT.mono fun t ht => (norm_calcC_le t _).trans (norm_xgaussC0_le_five ht)
  exact tendsto_mul_sub_mul (C := 5)
    (tendsto_mul_sub_mul (C := 5)
      (tendsto_mul_sub_mul (C := 5) (tendsto_calcC_sub (n := n) tendsto_xgauss_lamT)
        (tendsto_calcD_sub (n := n) tendsto_gauss_muT) hxC
        (Eventually.of_forall fun t => (norm_calcD_gauss_le 1 t).trans (by norm_num)))
      (tendsto_calcC_sub (n := n) tendsto_gauss_lamT)
      (hxC.mono fun t ht => (norm_mul_le_of_le ht (norm_calcD_gauss_le _ t)).trans (by norm_num))
      (Eventually.of_forall fun t => (norm_calcC_gauss_le _ t).trans (by norm_num)))
    (tendsto_expDeg_sub (n := n))
    (hxC.mono fun t ht => (norm_mul_le_of_le (norm_mul_le_of_le ht (norm_calcD_gauss_le _ t))
      (norm_calcC_gauss_le _ t)).trans (by norm_num))
    (Eventually.of_forall fun _ => norm_one_le_five)

/-- Second term: `W_a Q_t W_a E_s ≈ u_{1/2}(C_t) v(D_t) u_{1/2}(C_t)`. -/
theorem tendsto_vTerm2 : Tendsto (fun t =>
    calcC n t (gaussC0 (lamT t / 2)) * calcD n t (xgaussC0 (muT t)) *
      calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume -
    calcC n t (gaussC0 (1 / 2)) * calcD n t (xgaussC0 1) * calcC n t (gaussC0 (1 / 2)) * 1)
    atTop (𝓝 0) := by
  have hyD : ∀ᶠ t in atTop, ‖calcD n t (xgaussC0 (muT t))‖ ≤ 5 :=
    eventually_muT.mono fun t ht => (norm_calcD_le t _).trans (norm_xgaussC0_le_five ht)
  exact tendsto_mul_sub_mul (C := 5)
    (tendsto_mul_sub_mul (C := 5)
      (tendsto_mul_sub_mul (C := 5) (tendsto_calcC_sub (n := n) tendsto_gauss_lamT)
        (tendsto_calcD_sub (n := n) tendsto_xgauss_muT)
        (Eventually.of_forall fun t => (norm_calcC_gauss_le _ t).trans (by norm_num))
        (Eventually.of_forall fun t => (norm_calcD_le t _).trans
          (norm_xgaussC0_le_five (by norm_num))))
      (tendsto_calcC_sub (n := n) tendsto_gauss_lamT)
      (hyD.mono fun t ht => (norm_mul_le_of_le (norm_calcC_gauss_le _ t) ht).trans
        (by norm_num))
      (Eventually.of_forall fun t => (norm_calcC_gauss_le _ t).trans (by norm_num)))
    (tendsto_expDeg_sub (n := n))
    (hyD.mono fun t ht => (norm_mul_le_of_le (norm_mul_le_of_le (norm_calcC_gauss_le _ t) ht)
      (norm_calcC_gauss_le _ t)).trans (by norm_num))
    (Eventually.of_forall fun _ => norm_one_le_five)

theorem tendsto_tanh_inv_sq : Tendsto (fun t : ℝ => Real.tanh (t⁻¹ ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => t⁻¹ ^ 2) atTop (𝓝 0) :=
    tendsto_nhdsWithin_iff.1 tendsto_inv_sq_nhdsGT |>.1
  have := tendsto_lamT.mul h0
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [lamT]; field_simp

/-- Third term: `(a/t) Ĉ_a e^{bΔ} W_a E_s → 0`. -/
theorem tendsto_vTerm3 : Tendsto (fun t => (Complex.I * (Real.tanh (t⁻¹ ^ 2) : ℂ)) •
    (posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 (lamT t / 2)) *
      calcD n t (gaussC0 (muT t)) * calcC n t (gaussC0 (lamT t / 2)) *
      (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume)) atTop (𝓝 0) := by
  have htanh : Tendsto (fun t : ℝ => Complex.I * (Real.tanh (t⁻¹ ^ 2) : ℂ)) atTop (𝓝 0) := by
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_tanh_inv_sq).const_mul
      Complex.I
    rwa [Complex.ofReal_zero, mul_zero] at h3
  have hzC : ∀ᶠ t in atTop,
      ‖posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 (lamT t / 2))‖ ≤ 5 :=
    eventually_lamT.mono fun t ht =>
      (NonUnitalStarAlgHom.norm_apply_le _ _).trans (norm_xgaussC0_le_five ht)
  refine htanh.zero_smul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := 5 * 2) ?_)
  filter_upwards [hzC, eventually_norm_expDeg_le (n := n)] with t h1 h2
  exact (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h1
    (norm_calcD_gauss_le (muT t) t)) (norm_calcC_gauss_le (lamT t / 2) t)) h2).trans
    (by norm_num)

/-- Graded commutation of `v_{1/2}(C_t)` with `u(D_t)` (item 2). -/
theorem tendsto_vComm1 : Tendsto (fun t => (calcC n t (xgaussC0 (1 / 2)) *
    calcD n t (gaussC0 1) - calcD n t (gaussC0 1) * calcC n t (xgaussC0 (1 / 2))) *
    calcC n t (gaussC0 (1 / 2))) atTop (𝓝 0) := by
  have h := tendsto_gradedCommutator (n := n) (gaussC0 1) (xgaussC0 (1 / 2)) 0 1 (gaussC0_neg 1)
    (xgaussC0_neg (1 / 2))
  rw [← tendsto_zero_iff_norm_tendsto_zero] at h
  have h' := h.neg
  rw [neg_zero] at h'
  refine (h'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun t => norm_calcC_gauss_le (n := n) (1 / 2) t))).congr fun t => ?_
  simp only [zero_mul, pow_zero, one_smul, neg_sub]

/-- Graded commutation of `u_{1/2}(C_t)` with `v(D_t)` (item 2). -/
theorem tendsto_vComm2 : Tendsto (fun t => (calcC n t (gaussC0 (1 / 2)) *
    calcD n t (xgaussC0 1) - calcD n t (xgaussC0 1) * calcC n t (gaussC0 (1 / 2))) *
    calcC n t (gaussC0 (1 / 2))) atTop (𝓝 0) := by
  have h := tendsto_gradedCommutator (n := n) (xgaussC0 1) (gaussC0 (1 / 2)) 1 0
    (xgaussC0_neg 1) (gaussC0_neg (1 / 2))
  rw [← tendsto_zero_iff_norm_tendsto_zero] at h
  have h' := h.neg
  rw [neg_zero] at h'
  refine (h'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun t => norm_calcC_gauss_le (n := n) (1 / 2) t))).congr fun t => ?_
  simp only [mul_zero, pow_zero, one_smul, neg_sub]

theorem calcC_gauss_one (t : ℝ) :
    calcC n t (gaussC0 1) = calcC n t (gaussC0 (1 / 2)) * calcC n t (gaussC0 (1 / 2)) := by
  have h : gaussC0 1 = gaussC0 (1 / 2) * gaussC0 (1 / 2) := by
    rw [gaussC0_mul_gaussC0 (half_pos one_pos) (half_pos one_pos), add_halves]
  rw [h, map_mul]

theorem calcC_xgauss_one (t : ℝ) :
    calcC n t (xgaussC0 1) = calcC n t (xgaussC0 (1 / 2)) * calcC n t (gaussC0 (1 / 2)) := by
  have h : xgaussC0 1 = xgaussC0 (1 / 2) * gaussC0 (1 / 2) := by
    rw [xgaussC0_mul_gaussC0 (half_pos one_pos) (half_pos one_pos), add_halves]
  rw [h, map_mul]

theorem v_decomp {t : ℝ} (ht : 0 < t) :
    oscCalcScaled n vC0 t - calcD n t vC0 * calcC n t uC0 - calcD n t uC0 * calcC n t vC0 =
      calcC n t (xgaussC0 (lamT t / 2)) * calcD n t (gaussC0 (muT t)) *
          calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume -
        calcC n t (xgaussC0 (1 / 2)) * calcD n t (gaussC0 1) * calcC n t (gaussC0 (1 / 2)) * 1 +
      (calcC n t (gaussC0 (lamT t / 2)) * calcD n t (xgaussC0 (muT t)) *
          calcC n t (gaussC0 (lamT t / 2)) * (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume -
        calcC n t (gaussC0 (1 / 2)) * calcD n t (xgaussC0 1) * calcC n t (gaussC0 (1 / 2)) * 1) +
      (Complex.I * (Real.tanh (t⁻¹ ^ 2) : ℂ)) •
        (posCalc (isCliffordSymbol_dSym (n := n)) t (xgaussC0 (lamT t / 2)) *
          calcD n t (gaussC0 (muT t)) * calcC n t (gaussC0 (lamT t / 2)) *
          (expDeg n (t⁻¹ ^ 2)).compLpL 2 volume) +
      (calcC n t (xgaussC0 (1 / 2)) * calcD n t (gaussC0 1) -
          calcD n t (gaussC0 1) * calcC n t (xgaussC0 (1 / 2))) * calcC n t (gaussC0 (1 / 2)) +
      (calcC n t (gaussC0 (1 / 2)) * calcD n t (xgaussC0 1) -
          calcD n t (xgaussC0 1) * calcC n t (gaussC0 (1 / 2))) * calcC n t (gaussC0 (1 / 2)) := by
  rw [oscCalcScaled_v_eq ht, uC0_eq, vC0_eq]
  simp only [calcC_gauss_one, calcC_xgauss_one, sub_mul, mul_one, mul_assoc]
  abel

/-- Vault `oscillator_asymptotic_factorization`, item 3, second identity:
`‖v(t⁻¹B) - v(D_t) u(C_t) - u(D_t) v(C_t)‖ → 0` as `t → ∞`. -/
theorem tendsto_oscCalcScaled_v :
    Tendsto (fun t => ‖oscCalcScaled n vC0 t - calcD n t vC0 * calcC n t uC0 -
      calcD n t uC0 * calcC n t vC0‖) atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hsum := (((tendsto_vTerm1 (n := n)).add tendsto_vTerm2).add tendsto_vTerm3).add
    tendsto_vComm1 |>.add tendsto_vComm2
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (v_decomp ht).symm

end IndexTheory.Analysis.OscFactor
