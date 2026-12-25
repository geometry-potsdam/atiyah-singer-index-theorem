/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Hermite functions

Vault: `statements/hermite_functions.md` (items 1–3), `statements/hermite_generating_function.md`.

* `gaussian E : 𝓢(E, ℝ)`: the Gaussian `x ↦ e^{-‖x‖²/2}` on a real inner product space as a
  Schwartz function (`gaussianC E` its complex version).
* One variable: the ladder operators `creation = a† = (t - d/dt)/√2` and
  `annihilation = a = (t + d/dt)/√2` on `𝓢(ℝ, ℝ)`, `hermiteZero = h₀ = π^{-1/4} e^{-t²/2}` and the
  Hermite functions `hermite1D m = h_m = (m!)^{-1/2} (a†)^m h₀ : 𝓢(ℝ, ℝ)`.
* `n` variables: `hermite α : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, `hermite α y = ∏ⱼ h_{αⱼ}(yⱼ)`
  (`hermite_apply`), for `α : Fin n → ℕ`, and its class `hermiteLp α` in `L²(ℝⁿ)`.
* Item 1: `exists_hermite1D_eq` (`h_m = p_m(t) e^{-t²/2}`, `deg p_m = m`) and
  `mem_span_hermite_iff` (the span of `{h_α : |α| ≤ d}` is `{p(y) e^{-|y|²/2} : deg p ≤ d}`).
* Item 2: `laplacian_hermite` / `laplacian_hermite_apply`: `(-Δ + |y|²) h_α = (2|α| + n) h_α`,
  together with the ladder relations `coord_mul_hermite`, `lineDeriv_hermite`.
* Item 3: `hermiteBasis n : HilbertBasis (Fin n → ℕ) ℂ L²(ℝⁿ)` with
  `⇑(hermiteBasis n) = fun α => (hermite α).toLp 2` (`coe_hermiteBasis`); orthonormality
  `orthonormal_hermiteLp` and completeness `orthogonal_span_hermiteLp_eq_bot` (vault route:
  vanishing moments, power series of `e^{-2πi⟨y,ξ⟩}`, Fourier inversion on Schwartz space, and
  `ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* Generating function: `generatingFunction z`, `summable_generating`,
  `hasSum_generatingFunction`.

Here `L²(ℝⁿ) = Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))` (only a local notation).

## Deviations
* `n = 0` is allowed (the vault assumes `n ≥ 1`); all statements hold trivially there.
* The span statement of item 1 is phrased with `MvPolynomial (Fin n) ℂ` evaluated at the real point
  `y` and `MvPolynomial.totalDegree`.
* In the generating function the point `z` ranges over `EuclideanSpace ℝ (Fin n)` so that `x · z`
  is the inner product; `z^α = ∏ⱼ zⱼ^{αⱼ}` and `α! = ∏ⱼ αⱼ!`.
* The one-variable operators `a`, `a†` and the functions `h_m` live on the real Schwartz space
  `𝓢(ℝ, ℝ)` (the vault's `𝓢(ℝ)`), while `h_α` is complex-valued (`𝓢(ℝⁿ, ℂ)`, to land in the
  complex `L²(ℝⁿ)`); `hermite_apply` records that `h_α` is real-valued.
* Item 2 is stated on Schwartz space (`laplacian_hermite`, with `|y|²` acting by `smulLeftCLM`);
  `laplacian_hermite_apply` is the pointwise form with the Laplacian of functions.
* `G_z` is modelled as a Schwartz map (`generatingFunction`), with `generatingFunction_apply` giving
  the vault's formula; its `L²`-class is `(generatingFunction z).toLp 2`.
* Convergence of the generating series is stated as an unconditional `HasSum` over `Fin n → ℕ` in
  `L²(ℝⁿ)` (this implies the convergence of the vault's partial sums ordered by `|α| ≤ N`).
-/

noncomputable section

open MeasureTheory SchwartzMap
open scoped Nat ContDiff RealInnerProductSpace Laplacian FourierTransform

namespace IndexTheory.Analysis.Hermite

/-- `L²(ℝⁿ)` (local notation only). -/
local notation "L²(" n ")" => MeasureTheory.Lp ℂ 2
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

/-! ### The Gaussian as a Schwartz function -/

section Gaussian

/-- `(1 + r)^m e^{-r²/2} ≤ e^{m²/2}` for `r ≥ 0`. -/
theorem one_add_pow_mul_exp_neg_sq_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-(r ^ 2 / 2)) ≤ Real.exp ((m : ℝ) ^ 2 / 2) := by
  have h1 : (1 + r) ^ m ≤ Real.exp (m * r) := by
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp r]
  calc (1 + r) ^ m * Real.exp (-(r ^ 2 / 2)) ≤ Real.exp (m * r) * Real.exp (-(r ^ 2 / 2)) := by
        gcongr
    _ = Real.exp (m * r - r ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((m : ℝ) ^ 2 / 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - m)])

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian `x ↦ exp(-‖x‖²/2)` as a real Schwartz function. -/
def gaussian : 𝓢(E, ℝ) where
  toFun x := Real.exp (-(‖x‖ ^ 2 / 2))
  smooth' := Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).div_const 2).neg
  decay' k n := by
    have hq : (fun x : E => -(‖x‖ ^ 2 / 2)).HasTemperateGrowth := by
      have : (fun x : E => -(‖x‖ ^ 2 / 2)) = fun x => (-(1 / 2 : ℝ)) * ‖x‖ ^ 2 := by
        ext; ring
      rw [this]; fun_prop
    obtain ⟨k', C, -, hC⟩ := hq.norm_iteratedFDeriv_le_uniform n
    refine ⟨n ! * max C 1 ^ n * Real.exp (((k + k' * n : ℕ) : ℝ) ^ 2 / 2), fun x => ?_⟩
    set D := max C 1 * (1 + ‖x‖) ^ k' with hD_def
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
      (one_le_pow₀ (by linarith [norm_nonneg x]))
    have hfaa := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := fun x : E => -(‖x‖ ^ 2 / 2))
      (N := ∞) (n := n) Real.contDiff_exp hq.1 (by exact_mod_cast le_top) x
      (C := Real.exp (-(‖x‖ ^ 2 / 2))) (D := D) (fun i _ => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
      (fun i hi hin => by
        calc ‖iteratedFDeriv ℝ i (fun x : E => -(‖x‖ ^ 2 / 2)) x‖
            ≤ C * (1 + ‖x‖) ^ k' := hC i hin x
          _ ≤ D := by rw [hD_def]; gcongr; exact le_max_left _ _
          _ ≤ D ^ i := le_self_pow₀ hD1 (by omega))
    have hx1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; linarith
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => Real.exp (-(‖x‖ ^ 2 / 2))) x‖
        ≤ (1 + ‖x‖) ^ k * (n ! * Real.exp (-(‖x‖ ^ 2 / 2)) * D ^ n) := by
          gcongr
          exact hfaa
      _ = n ! * max C 1 ^ n *
          ((1 + ‖x‖) ^ (k + k' * n) * Real.exp (-(‖x‖ ^ 2 / 2))) := by
          rw [hD_def, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ n ! * max C 1 ^ n * Real.exp (((k + k' * n : ℕ) : ℝ) ^ 2 / 2) := by
          gcongr
          calc (1 + ‖x‖) ^ (k + k' * n) * Real.exp (-(‖x‖ ^ 2 / 2))
              ≤ Real.exp (((k + k' * n : ℕ) : ℝ) ^ 2 / 2) :=
                one_add_pow_mul_exp_neg_sq_le _ (norm_nonneg x)
            _ = _ := rfl

@[simp]
theorem gaussian_apply (x : E) : gaussian E x = Real.exp (-(‖x‖ ^ 2 / 2)) := rfl

/-- The Gaussian `x ↦ exp(-‖x‖²/2)` as a complex Schwartz function. -/
def gaussianC : 𝓢(E, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (gaussian E)

@[simp]
theorem gaussianC_apply (x : E) : gaussianC E x = (Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) := rfl

end Gaussian

/-! ### One variable: ladder operators and Hermite functions -/

section OneDim

/-- Multiplication by the coordinate `t` on `𝓢(ℝ, ℝ)`. -/
def mulT : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := smulLeftCLM ℝ (fun t : ℝ => t)

theorem mulT_apply (f : 𝓢(ℝ, ℝ)) (t : ℝ) : mulT f t = t * f t := by
  simp [mulT, smulLeftCLM_apply_apply Function.HasTemperateGrowth.id']

theorem coe_mulT (f : 𝓢(ℝ, ℝ)) : ⇑(mulT f) = fun t => t * f t := funext (mulT_apply f)

/-- The creation operator `a† = (t - d/dt)/√2` on `𝓢(ℝ, ℝ)`. -/
def creation : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := (√2)⁻¹ • (mulT - derivCLM ℝ ℝ)

/-- The annihilation operator `a = (t + d/dt)/√2` on `𝓢(ℝ, ℝ)`. -/
def annihilation : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := (√2)⁻¹ • (mulT + derivCLM ℝ ℝ)

theorem creation_apply (f : 𝓢(ℝ, ℝ)) (t : ℝ) :
    creation f t = (t * f t - deriv f t) / √2 := by
  simp [creation, mulT_apply]; ring

theorem annihilation_apply (f : 𝓢(ℝ, ℝ)) (t : ℝ) :
    annihilation f t = (t * f t + deriv f t) / √2 := by
  simp [annihilation, mulT_apply]; ring

/-- The canonical commutation relation `[d/dt, t] = 1`. -/
theorem derivCLM_mul_mulT : derivCLM ℝ ℝ * mulT = mulT * derivCLM ℝ ℝ + 1 := by
  ext f t
  simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self, derivCLM_apply, mulT_apply,
    coe_mulT]
  rw [((hasDerivAt_id' t).fun_mul (f.hasDerivAt t)).deriv]
  ring

theorem sqrt_two_inv_mul_self : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `a a† = a† a + 1`. -/
theorem annihilation_mul_creation : annihilation * creation = creation * annihilation + 1 := by
  have h := derivCLM_mul_mulT
  simp only [annihilation, creation, smul_mul_smul_comm, sqrt_two_inv_mul_self, add_mul, mul_add,
    sub_mul, mul_sub, h]
  module

/-- `t² - d²/dt² = 2 a† a + 1`. -/
theorem mulT_sq_sub_derivCLM_sq :
    mulT * mulT - derivCLM ℝ ℝ * derivCLM ℝ ℝ = (2 : ℝ) • (creation * annihilation) + 1 := by
  have h := derivCLM_mul_mulT
  simp only [annihilation, creation, smul_mul_smul_comm, sqrt_two_inv_mul_self, mul_add,
    sub_mul, h, smul_smul]
  module

/-- `t = (a + a†)/√2`. -/
theorem mulT_eq : mulT = (√2)⁻¹ • (annihilation + creation) := by
  simp only [annihilation, creation, ← smul_add, smul_smul]
  rw [show mulT + derivCLM ℝ ℝ + (mulT - derivCLM ℝ ℝ) = (2 : ℝ) • mulT by module, smul_smul,
    show (√2)⁻¹ * (√2)⁻¹ * 2 = (1 : ℝ) by rw [sqrt_two_inv_mul_self]; norm_num, one_smul]

/-- `d/dt = (a - a†)/√2`. -/
theorem derivCLM_eq : derivCLM ℝ ℝ = (√2)⁻¹ • (annihilation - creation) := by
  simp only [annihilation, creation, ← smul_sub, smul_smul]
  rw [show mulT + derivCLM ℝ ℝ - (mulT - derivCLM ℝ ℝ) = (2 : ℝ) • derivCLM ℝ ℝ by module,
    smul_smul, show (√2)⁻¹ * (√2)⁻¹ * 2 = (1 : ℝ) by rw [sqrt_two_inv_mul_self]; norm_num,
    one_smul]

theorem gaussian_real_apply (t : ℝ) : gaussian ℝ t = Real.exp (-(t ^ 2 / 2)) := by
  simp [gaussian_apply, Real.norm_eq_abs, sq_abs]

theorem hasDerivAt_gaussian_real (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (-t * Real.exp (-(t ^ 2 / 2))) t := by
  have := (((hasDerivAt_pow 2 t).div_const 2).neg).exp
  convert this using 1
  simp; ring

/-- The ground state `h₀ = π^{-1/4} e^{-t²/2}`. -/
def hermiteZero : 𝓢(ℝ, ℝ) := (Real.pi ^ (-(1 / 4 : ℝ))) • gaussian ℝ

theorem hermiteZero_apply (t : ℝ) :
    hermiteZero t = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(t ^ 2 / 2)) := by
  simp [hermiteZero]

/-- The Hermite functions `h_m = (m!)^{-1/2} (a†)^m h₀` (vault `hermite_functions`). -/
def hermite1D (m : ℕ) : 𝓢(ℝ, ℝ) := (√(m ! : ℝ))⁻¹ • (creation ^ m) hermiteZero

theorem hermite1D_zero : hermite1D 0 = hermiteZero := by
  simp [hermite1D]

/-- `a h₀ = 0`. -/
theorem annihilation_hermiteZero : annihilation hermiteZero = 0 := by
  ext t
  have h : ⇑hermiteZero = fun s => Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(s ^ 2 / 2)) :=
    funext hermiteZero_apply
  rw [annihilation_apply, h, ((hasDerivAt_gaussian_real t).const_mul _).deriv]
  simp; ring

/-- The unnormalized states `(a†)^k h₀`. -/
abbrev ladderState (k : ℕ) : 𝓢(ℝ, ℝ) := (creation ^ k) hermiteZero

theorem ladderState_succ (k : ℕ) : ladderState (k + 1) = creation (ladderState k) := by
  simp [ladderState, pow_succ']

/-- `a (a†)^{k+1} h₀ = (k+1) (a†)^k h₀`. -/
theorem annihilation_ladderState_succ (k : ℕ) :
    annihilation (ladderState (k + 1)) = ((k : ℝ) + 1) • ladderState k := by
  induction k with
  | zero =>
    have := congrArg (fun T => T hermiteZero) annihilation_mul_creation
    simpa [ladderState, annihilation_hermiteZero] using this
  | succ k ih =>
    have := congrArg (fun T => T (ladderState (k + 1))) annihilation_mul_creation
    simp only [mul_apply_eq_comp, add_apply, one_apply_eq_self] at this
    rw [ladderState_succ (k + 1), this, ih, map_smul, ← ladderState_succ]
    push_cast; module

theorem hermite1D_eq_smul (m : ℕ) : hermite1D m = (√(m ! : ℝ))⁻¹ • ladderState m := rfl

theorem sqrt_factorial_succ (m : ℕ) :
    √(((m + 1)! : ℕ) : ℝ) = √((m : ℝ) + 1) * √(m ! : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; ring

/-- `a† h_m = √(m+1) h_{m+1}`. -/
theorem creation_hermite1D (m : ℕ) :
    creation (hermite1D m) = √((m : ℝ) + 1) • hermite1D (m + 1) := by
  rw [hermite1D_eq_smul, hermite1D_eq_smul, map_smul, ← ladderState_succ, smul_smul,
    sqrt_factorial_succ]
  congr 1
  have h1 : √((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : √(m ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- `a h_{m+1} = √(m+1) h_m`. -/
theorem annihilation_hermite1D_succ (m : ℕ) :
    annihilation (hermite1D (m + 1)) = √((m : ℝ) + 1) • hermite1D m := by
  rw [hermite1D_eq_smul, hermite1D_eq_smul, map_smul, annihilation_ladderState_succ, smul_smul,
    smul_smul, sqrt_factorial_succ]
  congr 1
  have h1 : √((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : √(m ! : ℝ) ≠ 0 := by positivity
  have h3 : √((m : ℝ) + 1) * √((m : ℝ) + 1) = (m : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  field_simp
  linear_combination (-1 : ℝ) * h3

theorem annihilation_hermite1D_zero : annihilation (hermite1D 0) = 0 := by
  rw [hermite1D_zero, annihilation_hermiteZero]

/-- `(a†)^k h₀ (t) = π^{-1/4} He_k(√2 t) e^{-t²/2}`. -/
theorem ladderState_apply (k : ℕ) (t : ℝ) :
    ladderState k t = Real.pi ^ (-(1 / 4 : ℝ)) * Polynomial.aeval (√2 * t) (Polynomial.hermite k) *
      Real.exp (-(t ^ 2 / 2)) := by
  induction k generalizing t with
  | zero => simp [ladderState, hermiteZero_apply]
  | succ k ih =>
    have hfun : ⇑(ladderState k) = fun s => Real.pi ^ (-(1 / 4 : ℝ)) *
        Polynomial.aeval (√2 * s) (Polynomial.hermite k) * Real.exp (-(s ^ 2 / 2)) := funext ih
    have hP : HasDerivAt (fun s => Polynomial.aeval (√2 * s) (Polynomial.hermite k))
        (Polynomial.aeval (√2 * t) (Polynomial.derivative (Polynomial.hermite k)) * √2) t := by
      have := (Polynomial.hasDerivAt_aeval (Polynomial.hermite k) (√2 * t)).comp t
        ((hasDerivAt_id' t).const_mul √2)
      convert this using 1
      · rfl
      · ring
    have hd : HasDerivAt (fun s => Real.pi ^ (-(1 / 4 : ℝ)) *
        Polynomial.aeval (√2 * s) (Polynomial.hermite k) * Real.exp (-(s ^ 2 / 2)))
        (Real.pi ^ (-(1 / 4 : ℝ)) * (√2 * Polynomial.aeval (√2 * t)
          (Polynomial.derivative (Polynomial.hermite k)) - t * Polynomial.aeval (√2 * t)
            (Polynomial.hermite k)) * Real.exp (-(t ^ 2 / 2))) t := by
      have := (hP.const_mul (Real.pi ^ (-(1 / 4 : ℝ)))).fun_mul (hasDerivAt_gaussian_real t)
      convert this using 1; ring
    rw [ladderState_succ, creation_apply, ih t, hfun, hd.deriv]
    simp only [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h2' : √2 ≠ 0 := by positivity
    set A := Polynomial.aeval (√2 * t) (Polynomial.hermite k)
    set A' := Polynomial.aeval (√2 * t) (Polynomial.derivative (Polynomial.hermite k))
    rw [div_eq_iff h2']
    linear_combination (-(Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(t ^ 2 / 2)) * t * A)) * h2

/-- Explicit formula: `h_m(t) = (m!)^{-1/2} π^{-1/4} He_m(√2 t) e^{-t²/2}`, with `He_m` the
probabilists' Hermite polynomial `Polynomial.hermite m`. -/
theorem hermite1D_apply (m : ℕ) (t : ℝ) :
    hermite1D m t = (√(m ! : ℝ))⁻¹ * Real.pi ^ (-(1 / 4 : ℝ)) *
      Polynomial.aeval (√2 * t) (Polynomial.hermite m) * Real.exp (-(t ^ 2 / 2)) := by
  rw [hermite1D_eq_smul, smul_apply, ladderState_apply, smul_eq_mul]; ring

/-- The polynomial factor `p_m` of `h_m`. -/
def hermitePoly1D (m : ℕ) : Polynomial ℝ :=
  Polynomial.C ((√(m ! : ℝ))⁻¹ * Real.pi ^ (-(1 / 4 : ℝ))) *
    Polynomial.aeval (Polynomial.C (√2) * Polynomial.X) (Polynomial.hermite m)

theorem aeval_C_mul_X_eq (m : ℕ) :
    Polynomial.aeval (Polynomial.C (√2) * Polynomial.X) (Polynomial.hermite m) =
      ((Polynomial.hermite m).map (Int.castRingHom ℝ)).comp (Polynomial.C (√2) * Polynomial.X) := by
  rw [Polynomial.aeval_def, Polynomial.comp, Polynomial.eval₂_map]
  congr 1

theorem eval_hermitePoly1D (m : ℕ) (t : ℝ) :
    (hermitePoly1D m).eval t = (√(m ! : ℝ))⁻¹ * Real.pi ^ (-(1 / 4 : ℝ)) *
      Polynomial.aeval (√2 * t) (Polynomial.hermite m) := by
  rw [hermitePoly1D, Polynomial.eval_mul, Polynomial.eval_C, aeval_C_mul_X_eq, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]

theorem hermite1D_eq_eval (m : ℕ) (t : ℝ) :
    hermite1D m t = (hermitePoly1D m).eval t * Real.exp (-(t ^ 2 / 2)) := by
  rw [hermite1D_apply, eval_hermitePoly1D]

theorem degree_hermitePoly1D (m : ℕ) : (hermitePoly1D m).degree = m := by
  have hc : ((√(m ! : ℝ))⁻¹ * Real.pi ^ (-(1 / 4 : ℝ))) ≠ 0 := by positivity
  rw [hermitePoly1D, Polynomial.degree_C_mul hc, aeval_C_mul_X_eq]
  have hq : (Polynomial.C (√2) * Polynomial.X : Polynomial ℝ).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (by positivity)
  have hmon : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).Monic :=
    (Polynomial.hermite_monic m).map _
  have hnd : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).natDegree = m := by
    rw [(Polynomial.hermite_monic m).natDegree_map, Polynomial.natDegree_hermite]
  have hne : ((Polynomial.hermite m).map (Int.castRingHom ℝ)).comp
      (Polynomial.C (√2) * Polynomial.X) ≠ 0 := by
    intro h
    have := congrArg Polynomial.leadingCoeff h
    rw [Polynomial.leadingCoeff_comp (by rw [hq]; norm_num), hmon.leadingCoeff,
      Polynomial.leadingCoeff_C_mul_X, Polynomial.leadingCoeff_zero, one_mul] at this
    exact pow_ne_zero _ (by positivity : √2 ≠ 0) this
  rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_comp, hnd, hq, mul_one]

/-- Vault `hermite_functions`, item 1 (one variable): `h_m = p_m(t) e^{-t²/2}` with `p_m` a real
polynomial of degree exactly `m`. -/
theorem exists_hermite1D_eq (m : ℕ) :
    ∃ p : Polynomial ℝ, p.degree = m ∧ ∀ t, hermite1D m t = p.eval t * Real.exp (-(t ^ 2 / 2)) :=
  ⟨hermitePoly1D m, degree_hermitePoly1D m, hermite1D_eq_eval m⟩

theorem sqrt_div_two (x : ℝ) : √(x / 2) = (√2)⁻¹ * √x := by
  rw [Real.sqrt_div' x (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Ladder relation `t h_m = √((m+1)/2) h_{m+1} + √(m/2) h_{m-1}` (for `m = 0` the second term
vanishes). -/
theorem mulT_hermite1D (m : ℕ) :
    mulT (hermite1D m) =
      √(((m : ℝ) + 1) / 2) • hermite1D (m + 1) + √((m : ℝ) / 2) • hermite1D (m - 1) := by
  rw [mulT_eq, smul_apply, add_apply, creation_hermite1D, sqrt_div_two, sqrt_div_two]
  cases m with
  | zero => simp [annihilation_hermite1D_zero]
  | succ m =>
    rw [annihilation_hermite1D_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    module

/-- Ladder relation `h_m' = √(m/2) h_{m-1} - √((m+1)/2) h_{m+1}`. -/
theorem derivCLM_hermite1D (m : ℕ) :
    derivCLM ℝ ℝ (hermite1D m) =
      √((m : ℝ) / 2) • hermite1D (m - 1) - √(((m : ℝ) + 1) / 2) • hermite1D (m + 1) := by
  rw [derivCLM_eq, smul_apply, sub_apply, creation_hermite1D, sqrt_div_two, sqrt_div_two]
  cases m with
  | zero => simp [annihilation_hermite1D_zero]
  | succ m =>
    rw [annihilation_hermite1D_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    module

/-- `a† a h_m = m h_m`. -/
theorem creation_annihilation_hermite1D (m : ℕ) :
    creation (annihilation (hermite1D m)) = (m : ℝ) • hermite1D m := by
  cases m with
  | zero => simp [annihilation_hermite1D_zero]
  | succ m =>
    rw [annihilation_hermite1D_succ, map_smul, creation_hermite1D, smul_smul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

/-- Item 2 in one variable: `-h_m'' + t² h_m = (2m+1) h_m`. -/
theorem deriv_deriv_hermite1D (m : ℕ) (t : ℝ) :
    -deriv (deriv (hermite1D m)) t + t ^ 2 * hermite1D m t = (2 * m + 1) * hermite1D m t := by
  have h := congrArg (fun T => T (hermite1D m) t) mulT_sq_sub_derivCLM_sq
  simp only [sub_apply, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self,
    creation_annihilation_hermite1D, smul_eq_mul, mulT_apply, derivCLM_apply] at h
  have h' : deriv (⇑(derivCLM ℝ ℝ (hermite1D m))) t = deriv (deriv (hermite1D m)) t := rfl
  rw [h'] at h
  linear_combination h

theorem integrable_mul_schwartz (f g : 𝓢(ℝ, ℝ)) : Integrable (fun t => f t * g t) :=
  (pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- `a†` is the formal adjoint of `a`. -/
theorem integral_creation_mul (f g : 𝓢(ℝ, ℝ)) :
    ∫ t, creation f t * g t = ∫ t, f t * annihilation g t := by
  have h1 : (fun t => creation f t * g t) = fun t =>
      (√2)⁻¹ * (mulT f t * g t) - (√2)⁻¹ * (derivCLM ℝ ℝ f t * g t) := by
    ext t; rw [creation_apply, mulT_apply, derivCLM_apply]; ring
  have h2 : (fun t => f t * annihilation g t) = fun t =>
      (√2)⁻¹ * (mulT f t * g t) + (√2)⁻¹ * (f t * derivCLM ℝ ℝ g t) := by
    ext t; rw [annihilation_apply, mulT_apply, derivCLM_apply]; ring
  rw [h1, h2, integral_sub ((integrable_mul_schwartz _ _).const_mul _)
      ((integrable_mul_schwartz _ _).const_mul _),
    integral_add ((integrable_mul_schwartz _ _).const_mul _)
      ((integrable_mul_schwartz _ _).const_mul _)]
  simp only [integral_const_mul, derivCLM_apply]
  rw [integral_mul_deriv_eq_neg_deriv_mul f g]; ring

theorem integral_hermiteZero_sq : ∫ t, hermiteZero t * hermiteZero t = 1 := by
  have h : ∀ t : ℝ, hermiteZero t * hermiteZero t =
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * t ^ 2) := by
    intro t
    rw [hermiteZero_apply, show -(1 / 2 : ℝ) = -(1 / 4) + -(1 / 4) by norm_num,
      Real.rpow_add Real.pi_pos, show -1 * t ^ 2 = -(t ^ 2 / 2) + -(t ^ 2 / 2) by ring,
      Real.exp_add]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, div_one, Real.sqrt_eq_rpow,
    ← Real.rpow_add Real.pi_pos]
  norm_num

theorem integral_ladderState_mul (m k : ℕ) :
    ∫ t, ladderState m t * ladderState k t = if m = k then (m ! : ℝ) else 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa [ladderState] using integral_hermiteZero_sq
    | succ k =>
      simp_rw [mul_comm (ladderState 0 _), ladderState_succ, integral_creation_mul]
      simp [ladderState, annihilation_hermiteZero]
  | succ m ih =>
    simp_rw [ladderState_succ, integral_creation_mul]
    cases k with
    | zero => simp [ladderState, annihilation_hermiteZero]
    | succ k =>
      simp_rw [annihilation_ladderState_succ, smul_apply, smul_eq_mul,
        mul_left_comm _ ((k : ℝ) + 1)]
      rw [integral_const_mul, ih k]
      by_cases hmk : m = k
      · subst hmk; simp [Nat.factorial_succ]
      · simp [hmk]

/-- Orthonormality in one variable. -/
theorem integral_hermite1D_mul (m k : ℕ) :
    ∫ t, hermite1D m t * hermite1D k t = if m = k then 1 else 0 := by
  simp_rw [hermite1D_eq_smul, smul_apply, smul_eq_mul]
  have : ∀ t, (√(m ! : ℝ))⁻¹ * ladderState m t * ((√(k ! : ℝ))⁻¹ * ladderState k t) =
      ((√(m ! : ℝ))⁻¹ * (√(k ! : ℝ))⁻¹) * (ladderState m t * ladderState k t) := fun t => by ring
  simp_rw [this]
  rw [integral_const_mul, integral_ladderState_mul]
  by_cases hmk : m = k
  · subst hmk
    have h : √(m ! : ℝ) * √(m ! : ℝ) = m ! := Real.mul_self_sqrt (by positivity)
    have h' : √(m ! : ℝ) ≠ 0 := by positivity
    simp only [ite_true]
    field_simp
    linear_combination -h
  · simp [hmk]

end OneDim

/-! ### `n` variables -/

section MultiDim

variable {n : ℕ}

/-- Evaluation of a complex polynomial in `n` variables at a point of `ℝⁿ`. -/
def polyEval (p : MvPolynomial (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MvPolynomial.eval (fun j => ((y j : ℝ) : ℂ)) p

theorem hasTemperateGrowth_coord (j : Fin n) :
    (fun y : EuclideanSpace ℝ (Fin n) => ((y j : ℝ) : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasTemperateGrowth

theorem polyEval_hasTemperateGrowth (p : MvPolynomial (Fin n) ℂ) :
    (polyEval p).HasTemperateGrowth := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyEval (n := n) (MvPolynomial.C a) = fun _ => a := by ext y; simp [polyEval]
    rw [this]; exact .const a
  | add p q hp hq =>
    have : polyEval (p + q) = polyEval p + polyEval q := by ext y; simp [polyEval]
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : polyEval (p * MvPolynomial.X j) =
        polyEval p * fun y : EuclideanSpace ℝ (Fin n) => ((y j : ℝ) : ℂ) := by
      ext y; simp [polyEval]
    rw [this]; exact hp.mul (hasTemperateGrowth_coord j)

/-- The Schwartz function `y ↦ p(y) e^{-|y|²/2}`. -/
def polyGauss (p : MvPolynomial (Fin n) ℂ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  smulLeftCLM ℂ (polyEval p) (gaussianC _)

theorem polyGauss_apply (p : MvPolynomial (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    polyGauss p y = polyEval p y * (Real.exp (-(‖y‖ ^ 2 / 2)) : ℂ) := by
  rw [polyGauss, smulLeftCLM_apply_apply (polyEval_hasTemperateGrowth p), smul_eq_mul,
    gaussianC_apply]

/-- The polynomial factor `∏ⱼ p_{αⱼ}(yⱼ)` of `h_α`. -/
def hermitePoly (α : Fin n → ℕ) : MvPolynomial (Fin n) ℂ :=
  ∏ j, Polynomial.aeval (MvPolynomial.X j) ((hermitePoly1D (α j)).map (algebraMap ℝ ℂ))

/-- The `n`-dimensional Hermite function `h_α(y) = ∏ⱼ h_{αⱼ}(yⱼ)` as a Schwartz function. -/
def hermite (α : Fin n → ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := polyGauss (hermitePoly α)

theorem polyEval_aeval_X (q : Polynomial ℂ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    polyEval (Polynomial.aeval (MvPolynomial.X j) q) y = q.eval ((y j : ℝ) : ℂ) := by
  have h := Polynomial.aeval_algHom_apply
    (MvPolynomial.aeval (R := ℂ) (fun i => ((y i : ℝ) : ℂ))) (MvPolynomial.X j) q
  rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  simp [polyEval, MvPolynomial.aeval_def]

theorem polyEval_hermitePoly (α : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    polyEval (hermitePoly α) y = ∏ j, (((hermitePoly1D (α j)).eval (y j) : ℝ) : ℂ) := by
  rw [hermitePoly, polyEval, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← polyEval, polyEval_aeval_X, Polynomial.eval_map, ← Complex.coe_algebraMap,
    Polynomial.eval₂_at_apply]

theorem exp_neg_norm_sq_eq_prod (y : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-(‖y‖ ^ 2 / 2)) = ∏ j, Real.exp (-((y j) ^ 2 / 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum, Finset.sum_div, ← Finset.sum_neg_distrib]

/-- `h_α(y) = ∏ⱼ h_{αⱼ}(yⱼ)`; in particular `h_α` is real-valued. -/
theorem hermite_apply (α : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    hermite α y = ((∏ j, hermite1D (α j) (y j) : ℝ) : ℂ) := by
  rw [hermite, polyGauss_apply, polyEval_hermitePoly, exp_neg_norm_sq_eq_prod, Complex.ofReal_prod,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hermite1D_eq_eval, Complex.ofReal_mul]

theorem coe_hermite (α : Fin n → ℕ) :
    ⇑(hermite α) = fun y => ((∏ j, hermite1D (α j) (y j) : ℝ) : ℂ) :=
  funext (hermite_apply α)

/-- The class of `h_α` in `L²(ℝⁿ)`. -/
def hermiteLp (α : Fin n → ℕ) : L²(n) := (hermite α).toLp 2

theorem natDegree_hermitePoly1D (m : ℕ) : (hermitePoly1D m).natDegree = m :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_hermitePoly1D m)

theorem totalDegree_aeval_X_le (q : Polynomial ℂ) (j : Fin n) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem totalDegree_hermitePoly (α : Fin n → ℕ) : (hermitePoly α).totalDegree ≤ ∑ j, α j := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (totalDegree_aeval_X_le _ _).trans ?_
  rw [Polynomial.natDegree_map, natDegree_hermitePoly1D]

theorem hermite1D_prod_update (α : Fin n → ℕ) (j : Fin n) (m : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∏ i, hermite1D (Function.update α j m i) (y i) =
      hermite1D m (y j) * ∏ i ∈ Finset.univ.erase j, hermite1D (α i) (y i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem hermite1D_prod_eq (α : Fin n → ℕ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ∏ i, hermite1D (α i) (y i) =
      hermite1D (α j) (y j) * ∏ i ∈ Finset.univ.erase j, hermite1D (α i) (y i) := by
  conv_lhs => rw [← Function.update_eq_self j α]
  exact hermite1D_prod_update α j (α j) y

/-- Ladder relation in `n` variables: `y_j h_α = √((α_j+1)/2) h_{α+e_j} + √(α_j/2) h_{α-e_j}`. -/
theorem coord_mul_hermite (α : Fin n → ℕ) (j : Fin n) :
    smulLeftCLM ℂ (fun y : EuclideanSpace ℝ (Fin n) => ((y j : ℝ) : ℂ)) (hermite α) =
      ((√(((α j : ℝ) + 1) / 2) : ℝ) : ℂ) • hermite (Function.update α j (α j + 1)) +
        ((√((α j : ℝ) / 2) : ℝ) : ℂ) • hermite (Function.update α j (α j - 1)) := by
  ext y
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_coord j), add_apply, smul_apply, smul_apply,
    hermite_apply, hermite_apply, hermite_apply, hermite1D_prod_update, hermite1D_prod_update,
    hermite1D_prod_eq α j]
  have h1 : y j * hermite1D (α j) (y j) = √(((α j : ℝ) + 1) / 2) * hermite1D (α j + 1) (y j) +
      √((α j : ℝ) / 2) * hermite1D (α j - 1) (y j) := by
    have := congrArg (fun f : 𝓢(ℝ, ℝ) => f (y j)) (mulT_hermite1D (α j))
    simpa [mulT_apply] using this
  set R := ∏ i ∈ Finset.univ.erase j, hermite1D (α i) (y i)
  have h1' := congrArg (fun r : ℝ => (r : ℂ) * (R : ℂ)) h1
  simp only [smul_eq_mul]
  push_cast at h1' ⊢
  linear_combination h1'

/-- The span `W_d` of `{h_α : |α| ≤ d}` in Schwartz space. -/
def hermiteSpan (n d : ℕ) : Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  Submodule.span ℂ (hermite '' {α : Fin n → ℕ | ∑ j, α j ≤ d})

theorem hermiteSpan_mono {d d' : ℕ} (h : d ≤ d') : hermiteSpan n d ≤ hermiteSpan n d' :=
  Submodule.span_mono (Set.image_mono fun _ hα => le_trans hα h)

theorem sum_update_succ (α : Fin n → ℕ) (j : Fin n) :
    ∑ i, Function.update α j (α j + 1) i = ∑ i, α i + 1 := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase]
  ring

theorem sum_update_pred_le (α : Fin n → ℕ) (j : Fin n) :
    ∑ i, Function.update α j (α j - 1) i ≤ ∑ i, α i := by
  classical
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase]
  omega

/-- Multiplication by a coordinate maps `W_d` into `W_{d+1}`. -/
theorem coordMul_mem_hermiteSpan {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : f ∈ hermiteSpan n d) (j : Fin n) :
    smulLeftCLM ℂ (fun y : EuclideanSpace ℝ (Fin n) => ((y j : ℝ) : ℂ)) f ∈
      hermiteSpan n (d + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    rw [coord_mul_hermite]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
    · simp only [Set.mem_ofPred_eq] at hα ⊢; rw [sum_update_succ]; omega
    · simp only [Set.mem_ofPred_eq] at hα ⊢; have := sum_update_pred_le α j; omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem polyGauss_add (p q : MvPolynomial (Fin n) ℂ) :
    polyGauss (p + q) = polyGauss p + polyGauss q := by
  ext y; simp only [polyGauss_apply, add_apply, polyEval, map_add]; ring

theorem polyGauss_smul (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    polyGauss (c • p) = c • polyGauss p := by
  ext y; simp only [polyGauss_apply, smul_apply, polyEval, MvPolynomial.smul_eval, smul_eq_mul]
  ring

/-- `p ↦ p(y) e^{-|y|²/2}` as a linear map. -/
def polyGaussₗ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) where
  toFun := polyGauss
  map_add' := polyGauss_add
  map_smul' := polyGauss_smul

theorem polyGauss_mul_X (p : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    polyGauss (p * MvPolynomial.X j) =
      smulLeftCLM ℂ (fun y : EuclideanSpace ℝ (Fin n) => ((y j : ℝ) : ℂ)) (polyGauss p) := by
  ext y
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_coord j), polyGauss_apply, polyGauss_apply]
  simp only [polyEval, map_mul, MvPolynomial.eval_X, smul_eq_mul]; ring

theorem polyGauss_one : polyGauss (1 : MvPolynomial (Fin n) ℂ) =
    (((Real.pi ^ (-(1 / 4 : ℝ)))⁻¹ ^ n : ℝ) : ℂ) • hermite 0 := by
  ext y
  rw [polyGauss_apply, smul_apply, hermite_apply, smul_eq_mul, ← Complex.ofReal_mul]
  simp only [polyEval, map_one, one_mul]
  congr 1
  simp only [Pi.zero_apply, hermite1D_zero, hermiteZero_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : Real.pi ^ (-(1 / 4 : ℝ)) ≠ 0 := by positivity
  rw [exp_neg_norm_sq_eq_prod, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h, one_pow, one_mul]

theorem polyGauss_mul_X_pow_mem {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : polyGauss p ∈ hermiteSpan n d) (j : Fin n) (k : ℕ) :
    polyGauss (p * MvPolynomial.X j ^ k) ∈ hermiteSpan n (d + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, polyGauss_mul_X, ← add_assoc]
    exact coordMul_mem_hermiteSpan ih j

theorem polyGauss_monomial_mem (s : Fin n →₀ ℕ) :
    polyGauss (MvPolynomial.monomial s 1) ∈ hermiteSpan n (s.sum fun _ e => e) := by
  induction s using Finsupp.induction₂ with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]
    simp only [Finsupp.sum_zero_index, polyGauss_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
  | add_single a b f _ _ ih =>
    rw [MvPolynomial.monomial_add_single, Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    exact polyGauss_mul_X_pow_mem ih a b

theorem polyGauss_mem_hermiteSpan (p : MvPolynomial (Fin n) ℂ) :
    polyGauss p ∈ hermiteSpan n p.totalDegree := by
  have h : polyGauss p = polyGaussₗ (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) := by
    rw [← MvPolynomial.as_sum]; rfl
  rw [h, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [← mul_one (p.coeff s), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul]
  exact Submodule.smul_mem _ _
    (hermiteSpan_mono (MvPolynomial.le_totalDegree hs) (polyGauss_monomial_mem s))

theorem polyGauss_mem_span_hermite (p : MvPolynomial (Fin n) ℂ) :
    polyGauss p ∈ Submodule.span ℂ (Set.range (hermite (n := n))) :=
  Submodule.span_mono (Set.image_subset_range _ _) (polyGauss_mem_hermiteSpan p)

/-- Vault `hermite_functions`, item 1 (Schwartz-level form): the span of `{h_α : |α| ≤ d}` consists
exactly of the functions `p(y) e^{-|y|²/2}` with `p` a complex polynomial of total degree `≤ d`. -/
theorem mem_span_hermite_schwartz_iff (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    f ∈ Submodule.span ℂ (hermite '' {α : Fin n → ℕ | ∑ j, α j ≤ d}) ↔
      ∃ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ d ∧ f = polyGauss p := by
  constructor
  · intro hf
    have hle : Submodule.span ℂ (hermite '' {α : Fin n → ℕ | ∑ j, α j ≤ d}) ≤
        (MvPolynomial.restrictTotalDegree (Fin n) ℂ d).map polyGaussₗ := by
      rw [Submodule.span_le]
      rintro _ ⟨α, hα, rfl⟩
      exact ⟨hermitePoly α, (MvPolynomial.mem_restrictTotalDegree (Fin n) d _).2
        ((totalDegree_hermitePoly α).trans hα), rfl⟩
    obtain ⟨p, hp, rfl⟩ := hle hf
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d _).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact hermiteSpan_mono hp (polyGauss_mem_hermiteSpan p)

/-- The coercion `𝓢(ℝⁿ, ℂ) → (ℝⁿ → ℂ)` as a linear map. -/
def coeFnₗ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] (EuclideanSpace ℝ (Fin n) → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vault `hermite_functions`, item 1: for each `d`, the span of `{h_α : |α| ≤ d}` is the space of
functions `p(y) e^{-|y|²/2}` with `p` a complex polynomial on `ℝⁿ` of total degree `≤ d`. -/
theorem mem_span_hermite_iff (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    f ∈ Submodule.span ℂ
        ((fun α => (hermite α : EuclideanSpace ℝ (Fin n) → ℂ)) '' {α | ∑ j, α j ≤ d}) ↔
      ∃ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ d ∧
        f = fun y => MvPolynomial.eval (fun j => ((y j : ℝ) : ℂ)) p *
          (Real.exp (-(‖y‖ ^ 2 / 2)) : ℂ) := by
  have himg : ((fun α => (hermite α : EuclideanSpace ℝ (Fin n) → ℂ)) '' {α | ∑ j, α j ≤ d}) =
      coeFnₗ '' (hermite '' {α : Fin n → ℕ | ∑ j, α j ≤ d}) := by
    rw [Set.image_image]; rfl
  rw [himg, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_span_hermite_schwartz_iff d g).1 hg
    exact ⟨p, hp, funext fun y => polyGauss_apply p y⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨polyGauss p, (mem_span_hermite_schwartz_iff d _).2 ⟨p, hp, rfl⟩,
      funext fun y => polyGauss_apply p y⟩

/-- Line derivative of a product of functions of the separate coordinates, in the direction of
the `j`-th basis vector. -/
theorem hasLineDerivAt_prod (F : Fin n → ℝ → ℂ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n))
    {d : ℂ} (h : HasDerivAt (F j) d (y j)) :
    HasLineDerivAt ℝ (fun z : EuclideanSpace ℝ (Fin n) => ∏ i, F i (z i))
      (d * ∏ i ∈ Finset.univ.erase j, F i (y i)) y (EuclideanSpace.single j 1) := by
  have hfun : (fun t : ℝ => ∏ i, F i ((y + t • EuclideanSpace.single j (1 : ℝ)) i)) =
      fun t => F j (y j + t) * ∏ i ∈ Finset.univ.erase j, F i (y i) := by
    ext t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
  have h' : HasDerivAt (fun t => F j (y j + t)) d 0 :=
    HasDerivAt.comp_const_add (y j) 0 (by simpa using h)
  change HasDerivAt (fun t : ℝ => ∏ i, F i ((y + t • EuclideanSpace.single j (1 : ℝ)) i)) _ 0
  rw [hfun]
  exact h'.mul_const _

theorem coe_hermite' (α : Fin n → ℕ) :
    ⇑(hermite α) = fun y => ∏ i, ((hermite1D (α i) (y i) : ℝ) : ℂ) := by
  rw [coe_hermite]; ext y; rw [Complex.ofReal_prod]

theorem lineDerivOp_hermite_apply (α : Fin n → ℕ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (hermite α)) y =
      ((deriv (hermite1D (α j)) (y j) : ℝ) : ℂ) *
        ∏ i ∈ Finset.univ.erase j, ((hermite1D (α i) (y i) : ℝ) : ℂ) := by
  rw [lineDerivOp_apply, coe_hermite']
  exact (hasLineDerivAt_prod (fun i t => ((hermite1D (α i) t : ℝ) : ℂ)) j y
    ((hermite1D (α j)).hasDerivAt (y j)).ofReal_comp).lineDeriv

theorem lineDerivOp_lineDerivOp_hermite_apply (α : Fin n → ℕ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (hermite α))) y =
      ((deriv (deriv (hermite1D (α j))) (y j) : ℝ) : ℂ) *
        ∏ i ∈ Finset.univ.erase j, ((hermite1D (α i) (y i) : ℝ) : ℂ) := by
  set F : Fin n → ℝ → ℂ := Function.update (fun i t => ((hermite1D (α i) t : ℝ) : ℂ)) j
    (fun t => ((deriv (hermite1D (α j)) t : ℝ) : ℂ)) with hF
  have herase : ∀ z : EuclideanSpace ℝ (Fin n), ∏ i ∈ Finset.univ.erase j, F i (z i) =
      ∏ i ∈ Finset.univ.erase j, ((hermite1D (α i) (z i) : ℝ) : ℂ) := fun z =>
    Finset.prod_congr rfl fun i hi => by rw [hF, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hfun : ⇑(LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (hermite α)) =
      fun z => ∏ i, F i (z i) := by
    ext z
    rw [lineDerivOp_hermite_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), herase, hF,
      Function.update_self]
  have hd : HasDerivAt (F j) ((deriv (deriv (hermite1D (α j))) (y j) : ℝ) : ℂ) (y j) := by
    rw [hF, Function.update_self]
    exact ((derivCLM ℝ ℝ (hermite1D (α j))).hasDerivAt (y j)).ofReal_comp
  rw [lineDerivOp_apply, hfun, (hasLineDerivAt_prod F j y hd).lineDeriv, herase]

/-- Ladder relation in `n` variables: `∂_j h_α = √(α_j/2) h_{α-e_j} - √((α_j+1)/2) h_{α+e_j}`. -/
theorem lineDeriv_hermite (α : Fin n → ℕ) (j : Fin n) :
    LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (hermite α) =
      ((√((α j : ℝ) / 2) : ℝ) : ℂ) • hermite (Function.update α j (α j - 1)) -
        ((√(((α j : ℝ) + 1) / 2) : ℝ) : ℂ) • hermite (Function.update α j (α j + 1)) := by
  ext y
  rw [lineDerivOp_hermite_apply, sub_apply, smul_apply, smul_apply, hermite_apply, hermite_apply,
    hermite1D_prod_update, hermite1D_prod_update]
  have h1 : deriv (hermite1D (α j)) (y j) = √((α j : ℝ) / 2) * hermite1D (α j - 1) (y j) -
      √(((α j : ℝ) + 1) / 2) * hermite1D (α j + 1) (y j) := by
    have := congrArg (fun f : 𝓢(ℝ, ℝ) => f (y j)) (derivCLM_hermite1D (α j))
    simpa using this
  rw [h1]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem hasTemperateGrowth_norm_sq_complex :
    (fun y : EuclideanSpace ℝ (Fin n) => ((‖y‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  have : (fun y : EuclideanSpace ℝ (Fin n) => ((‖y‖ ^ 2 : ℝ) : ℂ)) =
      polyEval (∑ j, MvPolynomial.X j ^ 2) := by
    ext y
    simp [polyEval, EuclideanSpace.real_norm_sq_eq]
  rw [this]
  exact polyEval_hasTemperateGrowth _

/-- Vault `hermite_functions`, item 2: `(-Δ + |y|²) h_α = (2|α| + n) h_α` (on Schwartz space). -/
theorem laplacian_hermite (α : Fin n → ℕ) :
    -Δ (hermite α) +
        smulLeftCLM ℂ (fun y : EuclideanSpace ℝ (Fin n) => ((‖y‖ ^ 2 : ℝ) : ℂ)) (hermite α) =
      ((2 * ∑ j, α j + n : ℕ) : ℂ) • hermite α := by
  ext y
  rw [add_apply, neg_apply, smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex,
    smul_apply, SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ), _root_.sum_apply]
  simp only [EuclideanSpace.basisFun_apply, lineDerivOp_lineDerivOp_hermite_apply]
  have hj : ∀ j, ((deriv (deriv (hermite1D (α j))) (y j) : ℝ) : ℂ) *
      ∏ i ∈ Finset.univ.erase j, ((hermite1D (α i) (y i) : ℝ) : ℂ) =
        ((y j ^ 2 - (2 * α j + 1) : ℝ) : ℂ) * hermite α y := by
    intro j
    have h1 := deriv_deriv_hermite1D (α j) (y j)
    have h2 : deriv (deriv (hermite1D (α j))) (y j) =
        (y j ^ 2 - (2 * α j + 1)) * hermite1D (α j) (y j) := by linear_combination -h1
    rw [hermite_apply, Complex.ofReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), h2]
    push_cast; ring
  have hsum : ∑ j, ((y j ^ 2 - (2 * α j + 1) : ℝ) : ℂ) =
      ((‖y‖ ^ 2 : ℝ) : ℂ) - ((2 * ∑ j, α j + n : ℕ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  simp_rw [hj]
  rw [← Finset.sum_mul, hsum]
  simp only [smul_eq_mul]
  ring

/-- Vault `hermite_functions`, item 2, pointwise with the Laplacian of functions. -/
theorem laplacian_hermite_apply (α : Fin n → ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    -Δ (hermite α : EuclideanSpace ℝ (Fin n) → ℂ) y + ((‖y‖ ^ 2 : ℝ) : ℂ) * hermite α y =
      ((2 * ∑ j, α j + n : ℕ) : ℂ) * hermite α y := by
  have h := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) => f y) (laplacian_hermite α)
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, SchwartzMap.laplacian_apply,
    smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex] at h
  exact h

/-- Fubini for products of functions of the separate coordinates of `ℝⁿ`. -/
theorem integral_prod_coord (f : Fin n → ℝ → ℂ) :
    ∫ y : EuclideanSpace ℝ (Fin n), ∏ j, f j (y j) = ∏ j, ∫ t, f j t := by
  rw [← ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm).integral_comp']
  exact integral_fintype_prod_volume_eq_prod f

/-- Orthonormality of the Hermite functions in `L²(ℝⁿ)`. -/
theorem orthonormal_hermiteLp : Orthonormal ℂ (hermiteLp (n := n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  rw [hermiteLp, hermiteLp, SchwartzMap.inner_toL2_toL2_eq (hermite α) (hermite β) volume]
  have h : ∀ y : EuclideanSpace ℝ (Fin n), inner ℂ (hermite α y) (hermite β y) =
      ∏ j, (((hermite1D (α j) (y j) * hermite1D (β j) (y j) : ℝ)) : ℂ) := by
    intro y
    rw [hermite_apply, hermite_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm,
      ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  simp_rw [h]
  rw [integral_prod_coord (fun j t => (((hermite1D (α j) t * hermite1D (β j) t : ℝ)) : ℂ))]
  simp_rw [integral_complex_ofReal, integral_hermite1D_mul, apply_ite (fun x : ℝ => (x : ℂ)),
    Complex.ofReal_one, Complex.ofReal_zero]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

/-- `⟨f, g⟩_{L²} = ∫ conj(f) g` for a Schwartz function `f`. -/
theorem inner_toLp_eq_integral (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g : L²(n)) :
    inner ℂ (f.toLp 2) g = ∫ y, (starRingEnd ℂ) (f y) * g y := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume] with y hy
  rw [hy, RCLike.inner_apply, mul_comm]

/-- Vanishing moments: if `g ⊥ h_α` for all `α`, then `∫ ⟨y,ξ⟩^k e^{-|y|²/2} g(y) dy = 0`. -/
theorem integral_inner_pow_mul_eq_zero {g : L²(n)}
    (hg : g ∈ (Submodule.span ℂ (Set.range (hermiteLp (n := n))))ᗮ)
    (ξ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ y, ((⟪y, ξ⟫ ^ k * Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) * g y = 0 := by
  set p : MvPolynomial (Fin n) ℂ :=
    (∑ j, MvPolynomial.C ((ξ j : ℝ) : ℂ) * MvPolynomial.X j) ^ k with hp
  have hmem : (polyGauss p).toLp 2 volume ∈
      Submodule.span ℂ (Set.range (hermiteLp (n := n))) := by
    let T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] L²(n) :=
      SchwartzMap.toLpCLM ℂ ℂ 2 (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    have h := Submodule.mem_map_of_mem (f := T.toLinearMap) (polyGauss_mem_span_hermite p)
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  have h0 := Submodule.inner_right_of_mem_orthogonal hmem hg
  rw [inner_toLp_eq_integral] at h0
  rw [← h0]
  congr 1; ext y
  have hpe : polyEval p y = ((⟪y, ξ⟫ ^ k : ℝ) : ℂ) := by
    simp only [hp, polyEval, map_pow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.inner_apply]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [polyGauss_apply, hpe, ← Complex.ofReal_mul, Complex.conj_ofReal]

/-- `∫ e^{c|⟨y,ξ⟩|} e^{-|y|²/2} |g(y)| dy < ∞` for `g ∈ L²`. -/
theorem integrable_exp_mul_gauss_mul (g : L²(n)) (ξ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) =>
      Real.exp (c * |⟪y, ξ⟫|) * (Real.exp (-(‖y‖ ^ 2 / 2)) * ‖g y‖) := by
  have he4 : MemLp (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-(‖y‖ ^ 2 / 4))) 2 := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    refine (gaussian (EuclideanSpace ℝ (Fin n))).integrable.congr (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [gaussian_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    ring_nf
  have hD : Integrable fun y : EuclideanSpace ℝ (Fin n) =>
      Real.exp ((|c| * ‖ξ‖) ^ 2) * (Real.exp (-(‖y‖ ^ 2 / 4)) * ‖g y‖) :=
    (he4.integrable_mul (Lp.memLp g).norm).const_mul _
  refine hD.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      Real.exp (c * |⟪y, ξ⟫|) * Real.exp (-(‖y‖ ^ 2 / 2))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g).norm).congr (ae_of_all _ fun y => by
          simp only [Pi.mul_apply]; ring)
  · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : c * |⟪y, ξ⟫| ≤ |c| * (‖y‖ * ‖ξ‖) := by
      calc c * |⟪y, ξ⟫| ≤ |c| * |⟪y, ξ⟫| := by gcongr; exact le_abs_self c
        _ ≤ |c| * (‖y‖ * ‖ξ‖) := by gcongr; exact abs_real_inner_le_norm y ξ
    nlinarith [sq_nonneg (‖y‖ / 2 - |c| * ‖ξ‖)]

/-- If `g ⊥ h_α` for all `α`, the Fourier transform of `e^{-|y|²/2} g` vanishes identically. -/
theorem fourier_gauss_mul_eq_zero {g : L²(n)}
    (hg : g ∈ (Submodule.span ℂ (Set.range (hermiteLp (n := n))))ᗮ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun y => ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) * g y) ξ = 0 := by
  set G : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) * g y
    with hG
  set w : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I
    with hw
  have hGm : AEStronglyMeasurable G :=
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hnormG : ∀ y, ‖G y‖ = Real.exp (-(‖y‖ ^ 2 / 2)) * ‖g y‖ := fun y => by
    rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnormw : ∀ y, ‖w y‖ = 2 * Real.pi * |⟪y, ξ⟫| := fun y => by
    rw [hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
  have hsum := hasSum_integral_of_dominated_convergence
    (F := fun (k : ℕ) y => w y ^ k / (k ! : ℂ) * G y)
    (f := fun y => Complex.exp (w y) * G y)
    (fun k y => (2 * Real.pi * |⟪y, ξ⟫|) ^ k / (k ! : ℝ) * ‖G y‖)
    (fun k => ((by fun_prop : Continuous fun y => w y ^ k / (k ! : ℂ)).aestronglyMeasurable.mul
      hGm))
    (fun k => ae_of_all _ fun y => by
      rw [norm_mul, norm_div, norm_pow, hnormw, Complex.norm_natCast])
    (ae_of_all _ fun y => (Real.summable_pow_div_factorial _).mul_right _)
    (by
      have h : ∀ y, ∑' k : ℕ, (2 * Real.pi * |⟪y, ξ⟫|) ^ k / (k ! : ℝ) * ‖G y‖ =
          Real.exp (2 * Real.pi * |⟪y, ξ⟫|) * (Real.exp (-(‖y‖ ^ 2 / 2)) * ‖g y‖) := fun y => by
        rw [tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
          ← Real.exp_eq_exp_ℝ, hnormG]
      simp_rw [h]
      exact integrable_exp_mul_gauss_mul g ξ (2 * Real.pi))
    (ae_of_all _ fun y => by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (w y)).mul_right (G y))
  have hzero : ∀ k : ℕ, ∫ y, w y ^ k / (k ! : ℂ) * G y = 0 := by
    intro k
    have h : (fun y => w y ^ k / (k ! : ℂ) * G y) = fun y =>
        ((((-2 * Real.pi : ℝ) : ℂ) * Complex.I) ^ k / (k ! : ℂ)) *
          (((⟪y, ξ⟫ ^ k * Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) * g y) := by
      ext y; rw [hw, hG]; push_cast; ring
    rw [h, integral_const_mul, integral_inner_pow_mul_eq_zero hg ξ k, mul_zero]
  simp only [hzero] at hsum
  have h0 : ∫ y, Complex.exp (w y) * G y = 0 := hsum.unique hasSum_zero
  rw [Real.fourier_eq', ← h0]
  rfl

/-- Completeness of the Hermite functions in `L²(ℝⁿ)`. -/
theorem orthogonal_span_hermiteLp_eq_bot :
    (Submodule.span ℂ (Set.range (hermiteLp (n := n))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  set G : EuclideanSpace ℝ (Fin n) → ℂ := fun y => ((Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) * g y
    with hG
  have hGint : Integrable G :=
    ((gaussianC (EuclideanSpace ℝ (Fin n))).memLp 2 two_ne_zero).integrable_mul (Lp.memLp g)
  have hF : ∀ ξ, 𝓕 G ξ = 0 := fourier_gauss_mul_eq_zero hg
  have hflip : (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ (EuclideanSpace ℝ (Fin n)) := by
    ext x y; simp
  have hG0 : ∀ᵐ y, G y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hGint.locallyIntegrable ?_
    intro u hu huc
    let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      (huc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hu)
    have hψ : ∀ y, ψ y = (u y : ℂ) := fun y => rfl
    let χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ψ
    have hχ : 𝓕 χ = ψ := FourierTransform.fourier_fourierInv_eq ψ
    have hL : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        innerₗ (EuclideanSpace ℝ (Fin n)) p.1 p.2 := by
      simp only [innerₗ_apply_apply]; exact continuous_inner
    calc ∫ y, u y • G y = ∫ y, (𝓕 χ) y • G y := by
          congr 1; ext y; rw [hχ, hψ, Complex.real_smul, smul_eq_mul]
      _ = ∫ y, VectorFourier.fourierIntegral Real.fourierChar volume
            (innerₗ (EuclideanSpace ℝ (Fin n))) χ y • G y := by
          rw [SchwartzMap.fourier_coe]; rfl
      _ = ∫ x, χ x • VectorFourier.fourierIntegral Real.fourierChar volume
            (innerₗ (EuclideanSpace ℝ (Fin n))).flip G x :=
          VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
            hL χ.integrable hGint
      _ = 0 := by
          rw [hflip]
          have : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume
              (innerₗ (EuclideanSpace ℝ (Fin n))) G x = 0 := hF
          simp [this]
  have hg0 : (g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hG0] with y hy
    simp only [hG, mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos _).ne', false_or] at hy
    simpa using hy
  exact Lp.eq_zero_iff_ae_eq_zero.2 hg0

variable (n) in
/-- Vault `hermite_functions`, item 3: the Hermite functions form a Hilbert basis of `L²(ℝⁿ)`. -/
def hermiteBasis : HilbertBasis (Fin n → ℕ) ℂ (L²(n)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteLp orthogonal_span_hermiteLp_eq_bot

@[simp]
theorem coe_hermiteBasis : ⇑(hermiteBasis n) = fun α => (hermite α).toLp 2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem hermiteBasis_apply (α : Fin n → ℕ) : hermiteBasis n α = hermiteLp α := by
  rw [coe_hermiteBasis]; rfl

/-! ### The generating function -/

/-- `G_z(x) = exp(-|x|²/2 + √2 x·z - |z|²/2) = e^{|z|²/2} e^{-|x - √2 z|²/2}`. -/
def generatingFunction (z : EuclideanSpace ℝ (Fin n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((Real.exp (‖z‖ ^ 2 / 2) : ℝ) : ℂ) • compSubConstCLM ℂ (√2 • z) (gaussianC _)

theorem generatingFunction_apply (z x : EuclideanSpace ℝ (Fin n)) :
    generatingFunction z x =
      (Real.exp (-(1 / 2) * ‖x‖ ^ 2 + √2 * ⟪x, z⟫ - (1 / 2) * ‖z‖ ^ 2) : ℂ) := by
  rw [generatingFunction, smul_apply, compSubConstCLM_apply, gaussianC_apply, smul_eq_mul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The one-variable factor `g_s(t) = exp(-t²/2 + √2 t s - s²/2)` of the generating function. -/
def generating1D (s : ℝ) : 𝓢(ℝ, ℝ) :=
  Real.exp (s ^ 2 / 2) • compSubConstCLM ℝ (√2 * s) (gaussian ℝ)

theorem generating1D_apply (s t : ℝ) :
    generating1D s t = Real.exp (-(t ^ 2 / 2) + √2 * t * s - s ^ 2 / 2) := by
  rw [generating1D, smul_apply, compSubConstCLM_apply, gaussian_real_apply, smul_eq_mul,
    ← Real.exp_add]
  congr 1
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(1 / 2 : ℝ) * s ^ 2) * h2

/-- `a g_s = s g_s` (the generating function is a coherent state). -/
theorem annihilation_generating1D (s : ℝ) : annihilation (generating1D s) = s • generating1D s := by
  ext t
  have hfun : ⇑(generating1D s) = fun t => Real.exp (-(t ^ 2 / 2) + √2 * t * s - s ^ 2 / 2) :=
    funext (generating1D_apply s)
  have hd : HasDerivAt (fun t => Real.exp (-(t ^ 2 / 2) + √2 * t * s - s ^ 2 / 2))
      ((-t + √2 * s) * Real.exp (-(t ^ 2 / 2) + √2 * t * s - s ^ 2 / 2)) t := by
    have := ((((hasDerivAt_pow 2 t).div_const 2).neg.add
      (((hasDerivAt_id' t).const_mul √2).mul_const s)).sub_const (s ^ 2 / 2)).exp
    convert this using 1; simp; ring
  rw [annihilation_apply, smul_apply, smul_eq_mul, hfun, hd.deriv]
  have h2' : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  field_simp
  ring

theorem integral_hermiteZero_mul_generating1D (s : ℝ) :
    ∫ t, hermiteZero t * generating1D s t = Real.pi ^ (1 / 4 : ℝ) := by
  have h : ∀ t, hermiteZero t * generating1D s t =
      Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-1 * (t - s / √2) ^ 2) := by
    intro t
    rw [hermiteZero_apply, generating1D_apply, mul_assoc, ← Real.exp_add]
    congr 2
    have h2' : √2 ≠ 0 := by positivity
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hA : s / √2 * √2 = s := div_mul_cancel₀ s h2'
    linear_combination (t * (s / √2) - (s / √2) ^ 2 / 2) * h2 +
      (-√2 * t + s / √2 * √2 - (s / √2 * √2 - s) / 2) * hA
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-1 * t ^ 2)) (s / √2),
    integral_gaussian, div_one, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

theorem integral_ladderState_mul_generating1D (m : ℕ) (s : ℝ) :
    ∫ t, ladderState m t * generating1D s t = s ^ m * Real.pi ^ (1 / 4 : ℝ) := by
  induction m with
  | zero => simpa [ladderState] using integral_hermiteZero_mul_generating1D s
  | succ m ih =>
    rw [ladderState_succ, integral_creation_mul, annihilation_generating1D]
    simp_rw [smul_apply, smul_eq_mul, mul_left_comm _ s]
    rw [integral_const_mul, ih]; ring

theorem integral_hermite1D_mul_generating1D (m : ℕ) (s : ℝ) :
    ∫ t, hermite1D m t * generating1D s t =
      Real.pi ^ (1 / 4 : ℝ) * s ^ m / √(m ! : ℝ) := by
  simp_rw [hermite1D_eq_smul, smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_ladderState_mul_generating1D]
  field_simp

theorem generatingFunction_apply_eq_prod (z y : EuclideanSpace ℝ (Fin n)) :
    generatingFunction z y = ∏ j, ((generating1D (z j) (y j) : ℝ) : ℂ) := by
  rw [generatingFunction_apply, ← Complex.ofReal_prod]
  congr 1
  simp_rw [generating1D_apply]
  rw [← Real.exp_sum]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The Hermite coefficients of the generating function. -/
theorem inner_hermiteLp_generatingFunction (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    inner ℂ (hermiteLp α) ((generatingFunction z).toLp 2) =
      ((Real.pi ^ ((n : ℝ) / 4) * (∏ j, z j ^ α j) / √(∏ j, ((α j)! : ℝ)) : ℝ) : ℂ) := by
  rw [hermiteLp, SchwartzMap.inner_toL2_toL2_eq (hermite α) (generatingFunction z) volume]
  have h : ∀ y : EuclideanSpace ℝ (Fin n), inner ℂ (hermite α y) (generatingFunction z y) =
      ∏ j, (((hermite1D (α j) (y j) * generating1D (z j) (y j) : ℝ)) : ℂ) := by
    intro y
    rw [hermite_apply, generatingFunction_apply_eq_prod, RCLike.inner_apply, Complex.conj_ofReal,
      Complex.ofReal_prod, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [h]
  rw [integral_prod_coord (fun j t => (((hermite1D (α j) t * generating1D (z j) t : ℝ)) : ℂ))]
  simp_rw [integral_complex_ofReal, integral_hermite1D_mul_generating1D]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
    Real.sqrt_prod _ (fun j _ => by positivity)]
  congr 3
  ring

/-- Vault `hermite_generating_function`: `∑_α |z^α|²/α! < ∞`. -/
theorem summable_generating (z : EuclideanSpace ℝ (Fin n)) :
    Summable fun α : Fin n → ℕ => |∏ j, z j ^ α j| ^ 2 / ∏ j, ((α j)! : ℝ) := by
  have hs : Summable fun α : Fin n → ℕ =>
      ‖inner ℂ (hermiteLp α) ((generatingFunction z).toLp 2 volume)‖ ^ 2 :=
    Orthonormal.inner_products_summable _ orthonormal_hermiteLp
  simp_rw [inner_hermiteLp_generatingFunction, Complex.norm_real, Real.norm_eq_abs] at hs
  refine (hs.mul_left ((Real.pi ^ ((n : ℝ) / 4))⁻¹ ^ 2)).congr fun α => ?_
  have hp : Real.pi ^ ((n : ℝ) / 4) ≠ 0 := by positivity
  have hf : (0 : ℝ) < ∏ j, ((α j)! : ℝ) := by positivity
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ ((n : ℝ) / 4)),
    abs_of_pos (Real.sqrt_pos.2 hf), div_pow, mul_pow, Real.sq_sqrt hf.le]
  field_simp

/-- Vault `hermite_generating_function`: `G_z = π^{n/4} ∑_α z^α/√(α!) h_α` in `L²(ℝⁿ)`. -/
theorem hasSum_generatingFunction (z : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun α : Fin n → ℕ =>
        ((Real.pi ^ ((n : ℝ) / 4) * (∏ j, z j ^ α j) / √(∏ j, ((α j)! : ℝ)) : ℝ) : ℂ) •
          hermiteLp α)
      ((generatingFunction z).toLp 2) := by
  have hb := (hermiteBasis n).hasSum_repr ((generatingFunction z).toLp 2)
  simp only [HilbertBasis.repr_apply_apply, coe_hermiteBasis] at hb
  have hc : ∀ α : Fin n → ℕ, inner ℂ ((hermite α).toLp 2) ((generatingFunction z).toLp 2) =
      ((Real.pi ^ ((n : ℝ) / 4) * (∏ j, z j ^ α j) / √(∏ j, ((α j)! : ℝ)) : ℝ) : ℂ) :=
    fun α => inner_hermiteLp_generatingFunction α z
  simp only [hc] at hb
  exact hb

end MultiDim

end IndexTheory.Analysis.Hermite
