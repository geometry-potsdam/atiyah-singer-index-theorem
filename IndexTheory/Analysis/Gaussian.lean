/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The Gaussian vanishes at infinity

`x² → ∞` and `e^{-c x²} → 0` as `|x| → ∞`, for `c > 0`.
-/

open Filter Topology

namespace IndexTheory.Analysis

lemma tendsto_mul_sq_cocompact {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * x ^ 2) (cocompact ℝ) atTop := by
  have h : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  simpa [Real.norm_eq_abs, sq_abs] using h.const_mul_atTop hc

/-- `e^{-c x²} → 0` as `|x| → ∞`, for `c > 0`. -/
lemma tendsto_gauss_cocompact {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x ^ 2))) (cocompact ℝ) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_mul_sq_cocompact hc)

end IndexTheory.Analysis
