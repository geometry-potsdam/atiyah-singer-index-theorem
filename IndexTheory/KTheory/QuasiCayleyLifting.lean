/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.ClosedRange
public import IndexTheory.KTheory.QuasiCayley
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Lifting quasi-Cayley elements along a surjection

Vault: `statements/spectral_homomorphism_path_lifting.md`, `statements/cayley_symmetrization.md`.

The vault lifts a path of Cayley elements in small steps and restores unitarity by a polar
decomposition `b (b⋆ b)^{-1/2}`. Here the unitization is avoided and unitarity is obtained from
an exponential instead, so this file deviates from the vault proof:

* `uOf r = 1 + r` in the unitization is used only as a device to verify algebraic identities
  between quasi-unitary elements (`isQuasiUnitary_iff_uOf`).
* `qconj r : D → D`, `x ↦ (1 + r) x (1 + r)⋆ = x + r x + x r⋆ + r x r⋆`, a ⋆-automorphism for
  quasi-unitary `r`.
* `argFun z = arg (1 + z)` and `expFun z = exp (i z) - 1`: a quasi-unitary `q` with `‖q‖ < 2`
  is `cfcₙ expFun k` for the self-adjoint `k = cfcₙ argFun q`.
* `exists_isQuasiCayley_lift`: the lifting step. If `R` is quasi-Cayley and `R'` is a
  quasi-Cayley element near `Q R`, then `R'` lifts to a quasi-Cayley element
  `R₁ = R + ê + R ê` (i.e. `1 + R₁ = (1 + R) exp(i k̂)`), where `k̂` is a symmetrized
  self-adjoint lift of the logarithm of `(1 + Q R)⋆ (1 + R')`. A pair of auxiliary
  homomorphisms `e`, `e'` keeps track of a base point. The pieces are named: the logarithm
  `stepLog`, the symmetrization `symLog` and the lift `stepLift`, and
  `isQuasiCayley_lift_spec` states that `stepLift R (symLog R k₀)` works for every admissible
  lift `k₀` of the logarithm.

Plain version only.
-/

open scoped Topology

open Filter Complex

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

/-! ### The unitization as a device -/

section QuasiUnitary

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

/-- `1 + r` in the unitization of `D`. -/
def uOf (r : D) : Unitization ℂ D := 1 + (r : Unitization ℂ D)

lemma uOf_injective : Function.Injective (uOf : D → Unitization ℂ D) := fun _ _ h =>
  Unitization.inr_injective (add_left_cancel h)

lemma uOf_zero : uOf (0 : D) = 1 := by simp [uOf]

lemma uOf_star (r : D) : uOf (star r) = star (uOf r) := by simp [uOf]

/-- `(1 + a)(1 + b) = 1 + (a + b + a b)`. -/
lemma uOf_qmul (a b : D) : uOf (a + b + a * b) = uOf a * uOf b := by
  simp only [uOf, Unitization.inr_add, Unitization.inr_mul, mul_add, add_mul, one_mul, mul_one]
  abel

lemma isQuasiUnitary_iff_uOf {r : D} :
    IsQuasiUnitary r ↔ star (uOf r) * uOf r = 1 ∧ uOf r * star (uOf r) = 1 := by
  have h1 : star (uOf r) * uOf r = uOf (star r * r + r + star r) := by
    rw [← uOf_star, ← uOf_qmul]; congr 1; abel
  have h2 : uOf r * star (uOf r) = uOf (r * star r + r + star r) := by
    rw [← uOf_star, ← uOf_qmul]; congr 1; abel
  rw [h1, h2, ← uOf_zero, uOf_injective.eq_iff, uOf_injective.eq_iff]
  exact ⟨fun h => ⟨h.star_mul, h.mul_star⟩, fun h => ⟨h.1, h.2⟩⟩

/-- `x ↦ (1 + r) x (1 + r)⋆`, written without the unit. -/
def qconjFun (r x : D) : D := x + r * x + x * star r + r * x * star r

lemma inr_qconjFun (r x : D) :
    ((qconjFun r x : D) : Unitization ℂ D) = uOf r * (x : Unitization ℂ D) * star (uOf r) := by
  simp only [qconjFun, uOf, Unitization.inr_add, Unitization.inr_mul, Unitization.inr_star,
    star_add, star_one, mul_add, add_mul, one_mul, mul_one]
  abel

lemma qconjFun_zero (r : D) : qconjFun r 0 = 0 := by simp [qconjFun]

lemma qconjFun_add (r x y : D) : qconjFun r (x + y) = qconjFun r x + qconjFun r y := by
  simp only [qconjFun, mul_add, add_mul]; abel

lemma qconjFun_neg (r x : D) : qconjFun r (-x) = -qconjFun r x := by
  simp only [qconjFun, mul_neg, neg_mul]; abel

lemma qconjFun_sub (r x y : D) : qconjFun r (x - y) = qconjFun r x - qconjFun r y := by
  simp only [qconjFun, mul_sub, sub_mul]; abel

lemma qconjFun_smul (c : ℂ) (r x : D) : qconjFun r (c • x) = c • qconjFun r x := by
  simp only [qconjFun, mul_smul_comm, smul_mul_assoc, smul_add]

lemma star_qconjFun (r x : D) : star (qconjFun r x) = qconjFun r (star x) := by
  simp only [qconjFun, star_add, star_mul, star_star, mul_assoc]; abel

lemma map_qconjFun {F : Type*} [FunLike F D D'] [NonUnitalAlgHomClass F ℂ D D']
    [StarHomClass F D D'] (φ : F) (r x : D) : φ (qconjFun r x) = qconjFun (φ r) (φ x) := by
  simp only [qconjFun, map_add, map_mul, map_star]

namespace IsQuasiUnitary

variable {r a b : D}

lemma star_uOf_mul (hr : IsQuasiUnitary r) : star (uOf r) * uOf r = 1 :=
  (isQuasiUnitary_iff_uOf.1 hr).1

lemma uOf_mul_star (hr : IsQuasiUnitary r) : uOf r * star (uOf r) = 1 :=
  (isQuasiUnitary_iff_uOf.1 hr).2

/-- The quasi-product `a + b + a b` (i.e. `(1 + a)(1 + b) - 1`) of quasi-unitaries is
quasi-unitary. -/
lemma qmul (ha : IsQuasiUnitary a) (hb : IsQuasiUnitary b) : IsQuasiUnitary (a + b + a * b) := by
  rw [isQuasiUnitary_iff_uOf, uOf_qmul, StarMul.star_mul]
  constructor
  · rw [mul_assoc, ← mul_assoc (star (uOf a)), ha.star_uOf_mul, one_mul, hb.star_uOf_mul]
  · rw [mul_assoc, ← mul_assoc (uOf b), hb.uOf_mul_star, one_mul, ha.uOf_mul_star]

lemma qconjFun_mul (hr : IsQuasiUnitary r) (x y : D) :
    qconjFun r (x * y) = qconjFun r x * qconjFun r y := by
  apply Unitization.inr_injective (R := ℂ)
  rw [Unitization.inr_mul, inr_qconjFun, inr_qconjFun, inr_qconjFun, Unitization.inr_mul]
  calc uOf r * ((x : Unitization ℂ D) * (y : Unitization ℂ D)) * star (uOf r)
      = uOf r * (x : Unitization ℂ D) * 1 * (y : Unitization ℂ D) * star (uOf r) := by
        simp only [mul_assoc, one_mul]
    _ = uOf r * (x : Unitization ℂ D) * star (uOf r)
          * (uOf r * (y : Unitization ℂ D) * star (uOf r)) := by
        rw [← hr.star_uOf_mul]; simp only [mul_assoc]

lemma qconjFun_star_qconjFun (hr : IsQuasiUnitary r) (x : D) :
    qconjFun (star r) (qconjFun r x) = x := by
  apply Unitization.inr_injective (R := ℂ)
  rw [inr_qconjFun, inr_qconjFun, uOf_star, star_star]
  calc star (uOf r) * (uOf r * (x : Unitization ℂ D) * star (uOf r)) * uOf r
      = (star (uOf r) * uOf r) * (x : Unitization ℂ D) * (star (uOf r) * uOf r) := by
        simp only [mul_assoc]
    _ = x := by rw [hr.star_uOf_mul, one_mul, mul_one]

lemma qconjFun_qconjFun_star (hr : IsQuasiUnitary r) (x : D) :
    qconjFun r (qconjFun (star r) x) = x := by
  apply Unitization.inr_injective (R := ℂ)
  rw [inr_qconjFun, inr_qconjFun, uOf_star, star_star]
  calc uOf r * (star (uOf r) * (x : Unitization ℂ D) * uOf r) * star (uOf r)
      = (uOf r * star (uOf r)) * (x : Unitization ℂ D) * (uOf r * star (uOf r)) := by
        simp only [mul_assoc]
    _ = x := by rw [hr.uOf_mul_star, one_mul, mul_one]

end IsQuasiUnitary

/-- Conjugation `x ↦ (1 + r) x (1 + r)⋆` by a quasi-unitary, as a ⋆-homomorphism. -/
def qconj (r : D) (hr : IsQuasiUnitary r) : D →⋆ₙₐ[ℂ] D where
  toFun := qconjFun r
  map_smul' c x := qconjFun_smul c r x
  map_zero' := qconjFun_zero r
  map_add' := qconjFun_add r
  map_mul' := hr.qconjFun_mul
  map_star' x := (star_qconjFun r x).symm

lemma qconj_apply (r : D) (hr : IsQuasiUnitary r) (x : D) : qconj r hr x = qconjFun r x := rfl

/-! ### Three identities for the lifting step -/

/-- `u u₁⋆ = 1 + u (u₁⋆ u - 1) u⋆` for `u = 1 + s`, `u₁ = 1 + R'`. -/
lemma grading_step_aux {s : D} (hs : IsQuasiUnitary s) (R' : D) :
    s + star R' + s * star R' = qconjFun s (star (star s + R' + star s * R')) := by
  apply uOf_injective
  have e : ((star (star s + R' + star s * R') : D) : Unitization ℂ D)
      = star (uOf R') * uOf s - 1 := by
    rw [eq_sub_iff_add_eq, add_comm]
    change uOf (star (star s + R' + star s * R')) = _
    rw [uOf_star, uOf_qmul, uOf_star, star_mul, star_star]
  rw [uOf_qmul, uOf_star]
  change uOf s * star (uOf R')
    = 1 + ((qconjFun s (star (star s + R' + star s * R')) : D) : Unitization ℂ D)
  rw [inr_qconjFun, e]
  simp only [mul_sub, sub_mul, mul_one, mul_assoc, hs.uOf_mul_star]
  abel

/-- `u⋆ (1 + u y u⋆) = (1 + y) u⋆` for `u = 1 + r`. -/
lemma symm_step_aux {r : D} (hr : IsQuasiUnitary r) (y : D) :
    star r + qconjFun r y + star r * qconjFun r y = y + star r + y * star r := by
  apply uOf_injective
  rw [uOf_qmul, uOf_qmul, uOf_star]
  change star (uOf r) * (1 + ((qconjFun r y : D) : Unitization ℂ D))
    = (1 + (y : Unitization ℂ D)) * star (uOf r)
  rw [inr_qconjFun, mul_add, mul_one, add_mul, one_mul, ← mul_assoc, ← mul_assoc,
    hr.star_uOf_mul, one_mul]

/-- `u (u⋆ u₁) = u₁` for `u = 1 + s`, `u₁ = 1 + R'`. -/
lemma cancel_step_aux {s : D} (hs : IsQuasiUnitary s) (R' : D) :
    s + (star s + R' + star s * R') + s * (star s + R' + star s * R') = R' := by
  apply uOf_injective
  rw [uOf_qmul, uOf_qmul, uOf_star, ← mul_assoc, hs.uOf_mul_star, one_mul]

end QuasiUnitary

/-! ### Logarithm and exponential on the Cayley circle -/

/-- `z ↦ arg (1 + z)`, the logarithm of `1 + z` on the circle `|1 + z| = 1`, divided by `i`. -/
def argFun (z : ℂ) : ℂ := ((1 + z).arg : ℝ)

/-- `z ↦ exp (i z) - 1`. -/
def expFun (z : ℂ) : ℂ := Complex.exp (I * z) - 1

@[simp] lemma argFun_zero : argFun 0 = 0 := by simp [argFun]

@[simp] lemma expFun_zero : expFun 0 = 0 := by simp [expFun]

@[fun_prop] lemma continuous_expFun : Continuous expFun := by unfold expFun; fun_prop

lemma star_argFun (z : ℂ) : star (argFun z) = argFun z := Complex.conj_ofReal _

/-- A point `z ≠ -2` of the Cayley circle has `1 + z` in the slit plane. -/
lemma one_add_mem_slitPlane {z : ℂ} (hz : z ∈ cayleyCircle) (h2 : ‖z‖ < 2) :
    1 + z ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  rw [not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  have hn := norm_add_one_of_mem_cayleyCircle hz
  have h1 : (z + 1).re * (z + 1).re + (z + 1).im * (z + 1).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  simp only [add_re, one_re, add_im, one_im, add_zero, zero_add] at h1 hre him
  rw [him] at h1
  have h3 : (z.re + 2) * z.re = 0 := by nlinarith
  have hzre : z.re = -2 := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · rw [h] at hre; norm_num at hre
  have h4 := Complex.abs_re_le_norm z
  rw [hzre] at h4
  norm_num at h4
  linarith

lemma continuousOn_argFun : ContinuousOn argFun {z | 1 + z ∈ slitPlane} := fun _ hz =>
  (Complex.continuous_ofReal.continuousAt.comp
    ((Complex.continuousAt_arg hz).comp
      (continuous_const.add continuous_id).continuousAt)).continuousWithinAt

lemma argFun_star {z : ℂ} (hz : 1 + z ∈ slitPlane) : argFun (star z) = -argFun z := by
  have h : 1 + star z = (starRingEnd ℂ) (1 + z) := by simp
  unfold argFun
  rw [h, Complex.arg_conj]
  simp only [(Complex.mem_slitPlane_iff_arg.1 hz).1, ↓reduceIte, Complex.ofReal_neg]

lemma expFun_argFun {z : ℂ} (hz : z ∈ cayleyCircle) : expFun (argFun z) = z := by
  have hn : ‖1 + z‖ = 1 := by rw [add_comm]; exact norm_add_one_of_mem_cayleyCircle hz
  have h := Complex.norm_mul_exp_arg_mul_I (1 + z)
  rw [hn, Complex.ofReal_one, one_mul] at h
  unfold expFun argFun
  rw [mul_comm, h, add_sub_cancel_left]

lemma star_expFun_ofReal (t : ℝ) : star (expFun t) = expFun (-(t : ℂ)) := by
  simp only [expFun, Complex.star_def, map_sub, map_one, ← Complex.exp_conj, map_mul, conj_I,
    conj_ofReal, mul_neg, neg_mul]

lemma expFun_ofReal_mem (t : ℝ) : expFun t ∈ cayleyCircle := by
  change star (expFun t) * expFun t + expFun t + star (expFun t) = 0
  rw [star_expFun_ofReal]
  have h : Complex.exp (I * -(t : ℂ)) * Complex.exp (I * t) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold expFun
  linear_combination h

/-! ### Functional calculus -/

section Calculus

variable {D : Type*} [NonUnitalCStarAlgebra D]

lemma _root_.IsSelfAdjoint.exists_ofReal_of_mem_quasispectrum {k : D} (hk : IsSelfAdjoint k)
    {z : ℂ} (hz : z ∈ quasispectrum ℂ k) : ∃ t : ℝ, z = t :=
  ⟨z.re, (hk.quasispectrumRestricts.rightInvOn hz).symm⟩

/-- `exp(i k) - 1` is quasi-unitary for self-adjoint `k`. -/
lemma isQuasiUnitary_cfcₙ_expFun {k : D} (hk : IsSelfAdjoint k) :
    IsQuasiUnitary (cfcₙ expFun k) := by
  have hn : IsStarNormal k := hk.isStarNormal
  have key : cfcₙ (fun z : ℂ => star (expFun z) * expFun z + expFun z + star (expFun z)) k
      = 0 := by
    refine (cfcₙ_congr fun z hz => ?_).trans (cfcₙ_zero ℂ k)
    obtain ⟨t, rfl⟩ := hk.exists_ofReal_of_mem_quasispectrum hz
    exact expFun_ofReal_mem t
  have h1 : cfcₙ (fun z : ℂ => star (expFun z) * expFun z + expFun z + star (expFun z)) k =
      star (cfcₙ expFun k) * cfcₙ expFun k + cfcₙ expFun k + star (cfcₙ expFun k) := by
    rw [cfcₙ_add (fun z : ℂ => star (expFun z) * expFun z + expFun z)
        (fun z : ℂ => star (expFun z)) k,
      cfcₙ_add (fun z : ℂ => star (expFun z) * expFun z) expFun k,
      cfcₙ_mul (fun z : ℂ => star (expFun z)) expFun k, cfcₙ_star expFun k]
  have hcomm : cfcₙ expFun k * star (cfcₙ expFun k) = star (cfcₙ expFun k) * cfcₙ expFun k := by
    rw [← cfcₙ_star expFun k]; exact (cfcₙ_commute_cfcₙ _ _ k).eq
  exact ⟨h1.symm.trans key, by rw [hcomm]; exact h1.symm.trans key⟩

/-- `exp(-i k) - 1 = (exp(i k) - 1)⋆` for self-adjoint `k`. -/
lemma cfcₙ_expFun_neg {k : D} (hk : IsSelfAdjoint k) :
    cfcₙ expFun (-k) = star (cfcₙ expFun k) := by
  have hn : IsStarNormal k := hk.isStarNormal
  rw [← cfcₙ_comp_neg expFun k continuous_expFun.continuousOn expFun_zero hn,
    ← cfcₙ_star expFun k]
  refine cfcₙ_congr fun z hz => ?_
  obtain ⟨t, rfl⟩ := hk.exists_ofReal_of_mem_quasispectrum hz
  exact (star_expFun_ofReal t).symm

lemma isSelfAdjoint_cfcₙ_argFun (r : D) : IsSelfAdjoint (cfcₙ argFun r) := by
  rw [isSelfAdjoint_iff, ← cfcₙ_star argFun r]
  exact cfcₙ_congr fun z _ => star_argFun z

namespace IsQuasiUnitary

variable {r : D}

lemma one_add_mem_slitPlane (hr : IsQuasiUnitary r) (h2 : ‖r‖ < 2) {z : ℂ}
    (hz : z ∈ quasispectrum ℂ r) : 1 + z ∈ slitPlane :=
  IndexTheory.KTheory.one_add_mem_slitPlane (hr.quasispectrum_subset hz)
    ((quasispectrum.norm_le_norm_of_mem hz).trans_lt h2)

lemma continuousOn_argFun (hr : IsQuasiUnitary r) (h2 : ‖r‖ < 2) :
    ContinuousOn argFun (quasispectrum ℂ r) :=
  IndexTheory.KTheory.continuousOn_argFun.mono fun _ hz => hr.one_add_mem_slitPlane h2 hz

/-- A quasi-unitary `r` with `‖r‖ < 2` is `exp(i k) - 1` for `k = arg(1 + r)`. -/
lemma cfcₙ_expFun_argFun (hr : IsQuasiUnitary r) (h2 : ‖r‖ < 2) :
    cfcₙ expFun (cfcₙ argFun r) = r := by
  have hn := hr.isStarNormal
  have hc := hr.continuousOn_argFun h2
  rw [← cfcₙ_comp expFun argFun r continuous_expFun.continuousOn expFun_zero hc argFun_zero hn]
  exact (cfcₙ_congr fun z hz => expFun_argFun (hr.quasispectrum_subset hz)).trans (cfcₙ_id' ℂ r)

/-- `arg(1 + r⋆) = -arg(1 + r)`. -/
lemma cfcₙ_argFun_star (hr : IsQuasiUnitary r) (h2 : ‖r‖ < 2) :
    cfcₙ argFun (star r) = -cfcₙ argFun r := by
  have hn := hr.isStarNormal
  have hcs : ContinuousOn argFun (star '' quasispectrum ℂ r) := by
    refine IndexTheory.KTheory.continuousOn_argFun.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    refine IndexTheory.KTheory.one_add_mem_slitPlane
      (star_mem_cayleyCircle (hr.quasispectrum_subset hz)) ?_
    rw [norm_star]
    exact (quasispectrum.norm_le_norm_of_mem hz).trans_lt h2
  rw [← cfcₙ_comp_star argFun r hcs argFun_zero hn, ← cfcₙ_neg argFun r]
  exact cfcₙ_congr fun z hz => argFun_star (hr.one_add_mem_slitPlane h2 hz)

end IsQuasiUnitary

end Calculus

/-! ### The lifting step -/

section Step

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D']
  [Grading D']

/-! #### The logarithm `k = arg((1 + S)⋆ (1 + R'))` -/

/-- `q = S⋆ + R' + S⋆ R'`, i.e. `1 + q = (1 + S)⋆ (1 + R')`. -/
def stepQuot (S R' : D) : D := star S + R' + star S * R'

/-- The logarithm `k = arg(1 + q)` of `(1 + S)⋆ (1 + R')`. -/
def stepLog (S R' : D) : D := cfcₙ argFun (stepQuot S R')

variable {S R' : D}

omit [Grading D] in
lemma isQuasiUnitary_stepQuot (hS : IsQuasiUnitary S) (hR' : IsQuasiUnitary R') :
    IsQuasiUnitary (stepQuot S R') :=
  hS.star.qmul hR'

omit [Grading D] in
lemma norm_stepQuot_lt (hS : IsQuasiUnitary S) (hnorm : ‖R' - S‖ < 2 / 3) :
    ‖stepQuot S R'‖ < 2 := by
  have hqd : stepQuot S R' = (R' - S) + star S * (R' - S) := by
    calc star S + R' + star S * R'
        = (R' - S) + star S * (R' - S) + (star S * S + S + star S) := by
          simp only [mul_sub]; abel
      _ = _ := by rw [hS.star_mul, add_zero]
  calc ‖stepQuot S R'‖ ≤ ‖R' - S‖ + ‖star S‖ * ‖R' - S‖ := by
        rw [hqd]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ ‖R' - S‖ + 2 * ‖R' - S‖ := by
        rw [norm_star]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hS.norm_le (norm_nonneg _))
    _ < 2 := by linarith

omit [Grading D] in
lemma isSelfAdjoint_stepLog : IsSelfAdjoint (stepLog S R') := isSelfAdjoint_cfcₙ_argFun _

omit [Grading D] in
/-- `exp(i k) - 1 = q`. -/
lemma cfcₙ_expFun_stepLog (hS : IsQuasiUnitary S) (hR' : IsQuasiUnitary R')
    (hnorm : ‖R' - S‖ < 2 / 3) : cfcₙ expFun (stepLog S R') = stepQuot S R' :=
  (isQuasiUnitary_stepQuot hS hR').cfcₙ_expFun_argFun (norm_stepQuot_lt hS hnorm)

/-- `ε(q) = (1 + S) q⋆ (1 + S)⋆`. -/
lemma grading_stepQuot (hS : IsQuasiCayley S) (hR' : IsQuasiCayley R') :
    grading (stepQuot S R') = qconjFun S (star (stepQuot S R')) := by
  rw [stepQuot, map_add, map_add, map_mul, map_star, hS.grading_eq, star_star, hR'.grading_eq]
  exact grading_step_aux hS.isQuasiUnitary R'

omit [Grading D] in
/-- `arg((1 + S)(1 + q⋆)(1 + S)⋆) = -(1 + S) arg(1 + q) (1 + S)⋆` for quasi-unitary `S` and `q`
with `‖q‖ < 2`. -/
lemma cfcₙ_argFun_qconjFun_star {q : D} (hS : IsQuasiUnitary S) (hq : IsQuasiUnitary q)
    (hq2 : ‖q‖ < 2) : cfcₙ argFun (qconjFun S (star q)) = -qconjFun S (cfcₙ argFun q) := by
  have hqs : IsQuasiUnitary (star q) := hq.star
  have hqs2 : ‖star q‖ < 2 := by rw [norm_star]; exact hq2
  have h2 : qconj S hS (cfcₙ argFun (star q)) = cfcₙ argFun (qconj S hS (star q)) :=
    (qconj S hS).map_cfcₙ argFun _ (hqs.continuousOn_argFun hqs2) argFun_zero
      (qconj S hS).continuous_of_cstar' hqs.isStarNormal (hqs.map (qconj S hS)).isStarNormal
  rw [← qconj_apply S hS, ← h2, qconj_apply, hq.cfcₙ_argFun_star hq2, qconjFun_neg]

/-- `ε(k) = -(1 + S) k (1 + S)⋆`. -/
lemma grading_stepLog (hS : IsQuasiCayley S) (hR' : IsQuasiCayley R')
    (hnorm : ‖R' - S‖ < 2 / 3) : grading (stepLog S R') = -qconjFun S (stepLog S R') := by
  have hsu := hS.isQuasiUnitary
  have hqu := isQuasiUnitary_stepQuot hsu hR'.isQuasiUnitary
  have hq2 := norm_stepQuot_lt hsu hnorm
  have h1 : grading (stepLog S R') = cfcₙ argFun (grading (stepQuot S R')) :=
    (grading : D →⋆ₙₐ[ℂ] D).map_cfcₙ argFun _ (hqu.continuousOn_argFun hq2)
      argFun_zero continuous_grading hqu.isStarNormal
      (hqu.map (grading : D →⋆ₙₐ[ℂ] D)).isStarNormal
  rw [h1, grading_stepQuot hS hR', cfcₙ_argFun_qconjFun_star hsu hqu hq2, stepLog]

/-- `φ(k) = 0` for a graded ⋆-homomorphism `φ` with `φ(R') = φ(S)`. -/
lemma map_stepLog_eq_zero (φ : D →⋆ᵍ D') (hS : IsQuasiUnitary S) (hR' : IsQuasiUnitary R')
    (hnorm : ‖R' - S‖ < 2 / 3) (he : φ R' = φ S) : φ (stepLog S R') = 0 := by
  have hqu := isQuasiUnitary_stepQuot hS hR'
  have hq2 := norm_stepQuot_lt hS hnorm
  have h : φ (stepLog S R') = cfcₙ argFun (φ (stepQuot S R')) :=
    φ.toNonUnitalStarAlgHom.map_cfcₙ argFun _ (hqu.continuousOn_argFun hq2) argFun_zero
      φ.continuous hqu.isStarNormal (hqu.map φ).isStarNormal
  have h0 : φ (stepQuot S R') = 0 := by
    rw [stepQuot, map_add, map_add, map_mul, map_star, he]
    exact (by abel : star (φ S) + φ S + star (φ S) * φ S
      = star (φ S) * φ S + φ S + star (φ S)).trans (hS.map φ).star_mul
  rw [h, h0]; exact cfcₙ_apply_zero

/-! #### The symmetrized lift and the lifted element -/

/-- The symmetrization `k̂ = (k₀ - (1 + R)⋆ ε(k₀) (1 + R))/2`, which satisfies
`ε(k̂) = -(1 + R) k̂ (1 + R)⋆` (`grading_symLog`). -/
def symLog (R k₀ : D) : D := (2⁻¹ : ℂ) • (k₀ - qconjFun (star R) (grading k₀))

variable {R k₀ k : D}

lemma isSelfAdjoint_symLog (hk₀ : IsSelfAdjoint k₀) : IsSelfAdjoint (symLog R k₀) := by
  rw [isSelfAdjoint_iff, symLog, star_smul, star_sub, star_qconjFun, ← map_star, hk₀.star_eq]
  congr 1
  rw [Complex.star_def, map_inv₀, map_ofNat]

lemma grading_symLog (hR : IsQuasiCayley R) (k₀ : D) :
    grading (symLog R k₀) = -qconjFun R (symLog R k₀) := by
  rw [symLog, map_smul, map_sub, map_qconjFun, map_star, hR.grading_eq, star_star,
    Grading.grading_grading, qconjFun_smul, qconjFun_sub,
    hR.isQuasiUnitary.qconjFun_qconjFun_star, ← smul_neg, neg_sub]

lemma map_symLog (φ : D →⋆ᵍ D') (R k₀ : D) : φ (symLog R k₀) = symLog (φ R) (φ k₀) := by
  rw [symLog, symLog, map_smul, map_sub, map_qconjFun, map_star, φ.map_grading]

/-- An element already satisfying `ε(k) = -(1 + R) k (1 + R)⋆` is its own symmetrization. -/
lemma symLog_of_grading (hR : IsQuasiUnitary R) (hk : grading k = -qconjFun R k) :
    symLog R k = k := by
  rw [symLog, hk, qconjFun_neg, sub_neg_eq_add, hR.qconjFun_star_qconjFun, ← two_smul ℂ k,
    inv_smul_smul₀ two_ne_zero]

@[simp] lemma symLog_zero (R : D) : symLog R 0 = 0 := by
  simp [symLog, qconjFun_zero]

/-- The lifted element `R + ê + R ê`, i.e. `1 + R₁ = (1 + R) exp(i k)`, with `1 + ê = exp(i k)`. -/
def stepLift (R k : D) : D := R + cfcₙ expFun k + R * cfcₙ expFun k

omit [Grading D] in
@[simp] lemma stepLift_zero (R : D) : stepLift R 0 = R := by
  simp [stepLift, cfcₙ_apply_zero]

lemma map_stepLift (φ : D →⋆ᵍ D') (R : D) (hk : IsSelfAdjoint k) :
    φ (stepLift R k) = stepLift (φ R) (φ k) := by
  have h : φ (cfcₙ expFun k) = cfcₙ expFun (φ k) :=
    φ.toNonUnitalStarAlgHom.map_cfcₙ expFun k continuous_expFun.continuousOn expFun_zero
      φ.continuous hk.isStarNormal (hk.map φ).isStarNormal
  rw [stepLift, stepLift, map_add, map_add, map_mul, h]

omit [Grading D] in
/-- `(1 + S) exp(i k) = 1 + R'` for the logarithm `k` of `(1 + S)⋆ (1 + R')`. -/
lemma stepLift_stepLog (hS : IsQuasiUnitary S) (hR' : IsQuasiUnitary R')
    (hnorm : ‖R' - S‖ < 2 / 3) : stepLift S (stepLog S R') = R' := by
  rw [stepLift, cfcₙ_expFun_stepLog hS hR' hnorm]
  exact cancel_step_aux hS R'

omit [Grading D] in
/-- `exp(-i (1 + R) k (1 + R)⋆) - 1 = (1 + R) (exp(i k) - 1)⋆ (1 + R)⋆` for quasi-unitary `R` and
self-adjoint `k`. -/
lemma cfcₙ_expFun_neg_qconjFun (hR : IsQuasiUnitary R) (hk : IsSelfAdjoint k) :
    cfcₙ expFun (-qconjFun R k) = qconjFun R (star (cfcₙ expFun k)) := by
  have hneg : IsSelfAdjoint (-k) := hk.neg
  have h2 : qconj R hR (cfcₙ expFun (-k)) = cfcₙ expFun (qconj R hR (-k)) :=
    (qconj R hR).map_cfcₙ expFun (-k) continuous_expFun.continuousOn expFun_zero
      (qconj R hR).continuous_of_cstar' hneg.isStarNormal (hneg.map (qconj R hR)).isStarNormal
  rw [← qconjFun_neg, ← qconj_apply R hR, ← h2, qconj_apply, cfcₙ_expFun_neg hk]

/-- `ε(ê) = (1 + R) ê⋆ (1 + R)⋆` for `1 + ê = exp(i k)`, if `ε(k) = -(1 + R) k (1 + R)⋆`. -/
lemma grading_cfcₙ_expFun (hR : IsQuasiUnitary R) (hk : IsSelfAdjoint k)
    (hgk : grading k = -qconjFun R k) :
    grading (cfcₙ expFun k) = qconjFun R (star (cfcₙ expFun k)) := by
  have h1 : grading (cfcₙ expFun k) = cfcₙ expFun (grading k) :=
    (grading : D →⋆ₙₐ[ℂ] D).map_cfcₙ expFun k continuous_expFun.continuousOn expFun_zero
      continuous_grading hk.isStarNormal (hk.map (grading : D →⋆ₙₐ[ℂ] D)).isStarNormal
  rw [h1, hgk, cfcₙ_expFun_neg_qconjFun hR hk]

/-- `(1 + R) exp(i k)` is a Cayley element if `ε(k) = -(1 + R) k (1 + R)⋆`. -/
lemma isQuasiCayley_stepLift (hR : IsQuasiCayley R) (hk : IsSelfAdjoint k)
    (hgk : grading k = -qconjFun R k) : IsQuasiCayley (stepLift R k) := by
  have hRu := hR.isQuasiUnitary
  have hehu := isQuasiUnitary_cfcₙ_expFun hk
  refine ⟨(hRu.qmul hehu).star_mul, (hRu.qmul hehu).mul_star, ?_⟩
  rw [stepLift, map_add, map_add, map_mul, hR.grading_eq, grading_cfcₙ_expFun hRu hk hgk,
    symm_step_aux hRu, star_add, star_add, star_mul]
  abel

/-- **Lifting step for quasi-Cayley elements.** Let `Q : D → D'` be a graded ⋆-homomorphism
and `e : D → E`, `e' : D' → E'` graded ⋆-homomorphisms ("base point evaluations") such that
every self-adjoint `k ∈ D'` with `e'(k) = 0` has a self-adjoint lift `k₀` with `e(k₀) = 0`.
If `R ∈ D` is quasi-Cayley and `R' ∈ D'` is quasi-Cayley with `‖R' - Q(R)‖ < 2/3` and
`e'(R') = e'(Q(R))`, then `R'` has a quasi-Cayley lift `R₁` with `e(R₁) = e(R)`.

With `u = 1 + Q(R)`, `u₁ = 1 + R'`, `V = 1 + R`: the unitary `u⋆ u₁ = 1 + q` has `‖q‖ < 2`, so
`1 + q = exp(i k)` for the self-adjoint `k = arg(1 + q)` (`stepLog`), and `ε(k) = -u k u⋆`. A
self-adjoint lift `k₀` of `k` is symmetrized to `k̂ = (k₀ - V⋆ ε(k₀) V)/2` (`symLog`), which
still lifts `k` and satisfies `ε(k̂) = -V k̂ V⋆`. Then `V exp(i k̂) = 1 + R₁` (`stepLift`) is a
Cayley element lifting `u₁`. The lift is `stepLift R (symLog R k₀)` for any such `k₀`
(`isQuasiCayley_lift_spec`). -/
theorem isQuasiCayley_lift_spec {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    (Q : D →⋆ᵍ D') (e : D →⋆ᵍ E)
    {R : D} (hR : IsQuasiCayley R) {R' : D'} (hR' : IsQuasiCayley R')
    (hnorm : ‖R' - Q R‖ < 2 / 3) {k₀ : D} (hk₀ : IsSelfAdjoint k₀)
    (hQk₀ : Q k₀ = stepLog (Q R) R') (hek₀ : e k₀ = 0) :
    IsQuasiCayley (stepLift R (symLog R k₀)) ∧ Q (stepLift R (symLog R k₀)) = R' ∧
      e (stepLift R (symLog R k₀)) = e R := by
  have hs : IsQuasiCayley (Q R) := hR.map Q
  have hkh := isSelfAdjoint_symLog (R := R) hk₀
  refine ⟨isQuasiCayley_stepLift hR hkh (grading_symLog hR k₀), ?_, ?_⟩
  · rw [map_stepLift Q R hkh, map_symLog, hQk₀,
      symLog_of_grading hs.isQuasiUnitary (grading_stepLog hs hR' hnorm),
      stepLift_stepLog hs.isQuasiUnitary hR'.isQuasiUnitary hnorm]
  · rw [map_stepLift e R hkh, map_symLog, hek₀, symLog_zero, stepLift_zero]

theorem exists_isQuasiCayley_lift {E E' : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    [NonUnitalCStarAlgebra E'] [Grading E'] (Q : D →⋆ᵍ D') (e : D →⋆ᵍ E) (e' : D' →⋆ᵍ E')
    (H : ∀ k : D', IsSelfAdjoint k → e' k = 0 →
      ∃ k₀ : D, IsSelfAdjoint k₀ ∧ Q k₀ = k ∧ e k₀ = 0)
    {R : D} (hR : IsQuasiCayley R) {R' : D'} (hR' : IsQuasiCayley R')
    (hnorm : ‖R' - Q R‖ < 2 / 3) (he : e' R' = e' (Q R)) :
    ∃ R₁ : D, IsQuasiCayley R₁ ∧ Q R₁ = R' ∧ e R₁ = e R := by
  have hs : IsQuasiCayley (Q R) := hR.map Q
  obtain ⟨k₀, hk₀, hQk₀, hek₀⟩ := H (stepLog (Q R) R') isSelfAdjoint_stepLog
    (map_stepLog_eq_zero e' hs.isQuasiUnitary hR'.isQuasiUnitary hnorm he)
  exact ⟨_, isQuasiCayley_lift_spec Q e hR hR' hnorm hk₀ hQk₀ hek₀⟩

end Step

end IndexTheory.KTheory

end
