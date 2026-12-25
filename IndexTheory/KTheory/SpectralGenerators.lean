/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.FunctionAlgebras
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# The standard generators of `𝒮`

Vault: `definitions/graded_spectral_algebra.md` (standard elements),
`statements/generators_of_the_spectral_algebra.md`,
`proofs/spectral_comultiplication_existence_proof.md` (the curve `Γ`).

* The standard elements `u(x) = e^{-x²}` (even) and `v(x) = x e^{-x²}` (odd) of `𝒮`.
* The compact curve `Γ = {s + i t : 0 ≤ s, t² = h(s)} ⊆ ℂ`, `h(s) = -s² log s`, which is
  `{c(x) : x ∈ ℝ} ∪ {0}` for `c(x) = u(x) + i v(x)`.
* For `f ∈ 𝒮` the function `Gfun f` on `ℂ`, `Gfun f (c(x)) = f(x)`, `Gfun f 0 = 0`, continuous on
  `Γ` (`continuousOn_Gfun`). Pulling back along `c` is a surjective ⋆-homomorphism
  `C(Γ, ℂ)₀ → 𝒮` (`pullback`), sending the identity to `w = u + i v`.
* Vault `generators_of_the_spectral_algebra`: since the identity generates `C(Γ, ℂ)₀`
  (Mathlib's Stone–Weierstrass theorem `ContinuousMapZero.adjoin_id_dense`), `w` generates `𝒮`
  (`dense_adjoin_w`). Consequently ⋆-homomorphisms out of `𝒮` are determined by their values on
  `u, v` (`ext_of_u_v`), and land in any closed ⋆-subalgebra containing the images of `u, v`
  (`mem_of_u_v`).
-/

open scoped ZeroAtInfty Topology ContinuousMapZero

open Filter Complex

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

namespace SpectralAlgebra

/-! ### Basic API for `𝒮` -/

/-- View a function in `C₀(ℝ, ℂ)` as an element of `𝒮`. -/
def ofC₀ (f : C₀(ℝ, ℂ)) : 𝒮 := f

@[simp] lemma ofC₀_apply (f : C₀(ℝ, ℂ)) (x : ℝ) : ofC₀ f x = f x := rfl

/-- An element of `𝒮` from a continuous function vanishing at infinity. -/
def mk (f : ℝ → ℂ) (hf : Continuous f) (h0 : Tendsto f (cocompact ℝ) (𝓝 0)) : 𝒮 :=
  ofC₀ ⟨⟨f, hf⟩, h0⟩

@[simp] lemma mk_apply (f : ℝ → ℂ) (hf) (h0) (x : ℝ) : mk f hf h0 x = f x := rfl

@[ext] lemma ext {f g : 𝒮} (h : ∀ x, f x = g x) : f = g :=
  ZeroAtInftyContinuousMap.ext (f := (show C₀(ℝ, ℂ) from f)) (g := show C₀(ℝ, ℂ) from g) h

@[simp] lemma add_apply (f g : 𝒮) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply (f g : 𝒮) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply (f : 𝒮) (x : ℝ) : (-f) x = -f x := rfl
@[simp] lemma mul_apply (f g : 𝒮) (x : ℝ) : (f * g) x = f x * g x := rfl
@[simp] lemma smul_apply (c : ℂ) (f : 𝒮) (x : ℝ) : (c • f) x = c * f x := rfl
@[simp] lemma star_apply (f : 𝒮) (x : ℝ) : (star f) x = star (f x) := rfl
@[simp] lemma zero_apply (x : ℝ) : (0 : 𝒮) x = 0 := rfl
@[simp] lemma grading_apply (f : 𝒮) (x : ℝ) : grading f x = f (-x) := rfl

lemma continuous (f : 𝒮) : Continuous f := (show C₀(ℝ, ℂ) from f).continuous

lemma tendsto_cocompact (f : 𝒮) : Tendsto f (cocompact ℝ) (𝓝 0) :=
  (show C₀(ℝ, ℂ) from f).zero_at_infty'

lemma dist_le_of_forall {f g : 𝒮} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, dist (f x) (g x) ≤ C) :
    dist f g ≤ C := by
  change dist (show C₀(ℝ, ℂ) from f) (show C₀(ℝ, ℂ) from g) ≤ C
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  exact (BoundedContinuousFunction.dist_le hC).mpr h

lemma norm_le_of_forall {f : 𝒮} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  change ‖(show C₀(ℝ, ℂ) from f)‖ ≤ C
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

lemma norm_apply_le (f : 𝒮) (x : ℝ) : ‖f x‖ ≤ ‖f‖ := by
  have := BoundedContinuousFunction.norm_coe_le_norm
    (ZeroAtInftyContinuousMap.toBCF (show C₀(ℝ, ℂ) from f)) x
  rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this

/-- A `C₀` function is eventually small at `±∞`. -/
lemma eventually_norm_le (f : 𝒮) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ y, R ≤ |y| → ‖f y‖ ≤ ε := by
  have h := (tendsto_cocompact f).norm
  rw [norm_zero, cocompact_eq_atBot_atTop] at h
  have h₁ := (h.mono_left (le_sup_right : atTop ≤ atBot ⊔ atTop)).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε from hε))
  have h₂ := (h.mono_left (le_sup_left : atBot ≤ atBot ⊔ atTop)).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε from hε))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp h₁
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp h₂
  refine ⟨max R₁ (-R₂), fun y hy => ?_⟩
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy; exact hR₁ y ((le_max_left _ _).trans hy)
  · rw [abs_of_neg h0] at hy; exact hR₂ y (by linarith [le_max_right R₁ (-R₂)])

/-- `‖f(s)‖ → 0` as `s → ±∞`. -/
lemma tendsto_atTop (f : 𝒮) : Tendsto f atTop (𝓝 0) :=
  (tendsto_cocompact f).mono_left atTop_le_cocompact

lemma tendsto_atBot (f : 𝒮) : Tendsto f atBot (𝓝 0) :=
  (tendsto_cocompact f).mono_left atBot_le_cocompact

/-! ### The standard elements -/

lemma tendsto_sq_cocompact : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
  have := (tendsto_pow_atTop (n := 2) (by norm_num)).comp
    (tendsto_norm_cocompact_atTop (E := ℝ))
  refine this.congr fun x => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `e^{-c x²} → 0` at infinity for `c > 0`. -/
lemma tendsto_gauss {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x ^ 2))) (cocompact ℝ) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_sq_cocompact.const_mul_atTop hc))

lemma abs_mul_exp_le (x : ℝ) : |x * Real.exp (-x ^ 2)| ≤ Real.exp (-(1 / 2 * x ^ 2)) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |x| ≤ Real.exp (1 / 2 * x ^ 2) := by
    have := Real.add_one_le_exp (1 / 2 * x ^ 2)
    nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
  calc |x| * Real.exp (-x ^ 2) ≤ Real.exp (1 / 2 * x ^ 2) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 * x ^ 2)) := by rw [← Real.exp_add]; ring_nf

/-- The standard even element `u(x) = e^{-x²}`. -/
def u : 𝒮 :=
  mk (fun x => (Real.exp (-x ^ 2) : ℂ)) (by fun_prop)
    (by
      have h := (continuous_ofReal.tendsto 0).comp (tendsto_gauss (c := 1) one_pos)
      rw [ofReal_zero] at h
      exact h.congr fun x => by simp)

/-- The standard odd element `v(x) = x e^{-x²}`. -/
def v : 𝒮 :=
  mk (fun x => ((x * Real.exp (-x ^ 2) : ℝ) : ℂ)) (by fun_prop)
    (by
      have h : Tendsto (fun x : ℝ => x * Real.exp (-x ^ 2)) (cocompact ℝ) (𝓝 0) :=
        squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact abs_mul_exp_le x)
          (tendsto_gauss (by norm_num))
      have h' := (continuous_ofReal.tendsto 0).comp h
      rw [ofReal_zero] at h'
      exact h')

/-- `√u`, `x ↦ e^{-x²/2}`. -/
def sqrtU : 𝒮 :=
  mk (fun x => (Real.exp (-(1 / 2 * x ^ 2)) : ℂ)) (by fun_prop)
    (by
      have h := (continuous_ofReal.tendsto 0).comp (tendsto_gauss (c := 1 / 2) (by norm_num))
      rw [ofReal_zero] at h
      exact h)

@[simp] lemma u_apply (x : ℝ) : u x = (Real.exp (-x ^ 2) : ℂ) := rfl
@[simp] lemma v_apply (x : ℝ) : v x = ((x * Real.exp (-x ^ 2) : ℝ) : ℂ) := rfl
@[simp] lemma sqrtU_apply (x : ℝ) : sqrtU x = (Real.exp (-(1 / 2 * x ^ 2)) : ℂ) := rfl

lemma sqrtU_mul_sqrtU : sqrtU * sqrtU = u := by
  ext x
  simp only [mul_apply, sqrtU_apply, u_apply, ← ofReal_mul, ← Real.exp_add]
  ring_nf

lemma star_u : star u = u := by ext x; simp only [star_apply, u_apply, star_def, conj_ofReal]
lemma star_v : star v = v := by ext x; simp only [star_apply, v_apply, star_def, conj_ofReal]
lemma star_sqrtU : star sqrtU = sqrtU := by
  ext x; simp only [star_apply, sqrtU_apply, star_def, conj_ofReal]

lemma isEven_u : IsEven u := by ext x; simp [even_two]
lemma isEven_sqrtU : IsEven sqrtU := by ext x; simp [even_two]
lemma isOdd_v : IsOdd v := by ext x; simp [even_two]

/-- `w = u + i v`, the pullback of the identity function on `Γ`. -/
def w : 𝒮 := u + I • v

/-! ### The curve `Γ` -/

/-- `h(s) = -s² log s`. -/
def hfun (s : ℝ) : ℝ := s * Real.negMulLog s

lemma continuous_hfun : Continuous hfun := continuous_id.mul Real.continuous_negMulLog

@[simp] lemma hfun_zero : hfun 0 = 0 := by simp [hfun]

/-- `h(st) = h(s) t² + s² h(t)` for all real `s, t`. -/
lemma hfun_mul (s t : ℝ) : hfun (s * t) = hfun s * t ^ 2 + s ^ 2 * hfun t := by
  simp only [hfun, Real.negMulLog_mul]; ring

lemma hfun_exp (x : ℝ) : hfun (Real.exp (-x ^ 2)) = (x * Real.exp (-x ^ 2)) ^ 2 := by
  simp only [hfun, Real.negMulLog, Real.log_exp]; ring

/-- The curve `Γ = {s + i t : 0 ≤ s, t² = h(s)}`. -/
def Γ : Set ℂ := {z | 0 ≤ z.re ∧ z.im ^ 2 = hfun z.re}

lemma zero_mem_Γ : (0 : ℂ) ∈ Γ := by simp [Γ]

instance : Fact ((0 : ℂ) ∈ Γ) := ⟨zero_mem_Γ⟩

lemma star_mem_Γ {z : ℂ} (hz : z ∈ Γ) : star z ∈ Γ := by
  obtain ⟨h1, h2⟩ := hz
  exact ⟨by simpa using h1, by simpa using h2⟩

lemma isClosed_Γ : IsClosed Γ :=
  (isClosed_le continuous_const continuous_re).inter
    (isClosed_eq (continuous_im.pow 2) (continuous_hfun.comp continuous_re))

lemma re_le_one_of_mem_Γ {z : ℂ} (hz : z ∈ Γ) : z.re ≤ 1 := by
  by_contra h
  replace h := lt_of_not_ge h
  have hlog : 0 < Real.log z.re := Real.log_pos h
  have : hfun z.re < 0 := by
    simp only [hfun, Real.negMulLog]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < z.re) hlog]
  nlinarith [hz.2, sq_nonneg z.im]

lemma hfun_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : hfun s ≤ 1 := by
  rcases eq_or_lt_of_le h0 with rfl | hs
  · simp
  · have hlog := Real.one_sub_inv_le_log_of_pos hs
    have : -(s * Real.log s) ≤ 1 - s := by
      have := mul_le_mul_of_nonneg_left hlog hs.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hs.ne'] at this; linarith
    simp only [hfun, Real.negMulLog]
    nlinarith

lemma isCompact_Γ : IsCompact Γ := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Γ ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre := re_le_one_of_mem_Γ hz
  have him : z.im ^ 2 ≤ 1 := hz.2 ▸ hfun_le_one hz.1 hre
  have him' : |z.im| ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
  calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
    _ ≤ 2 := by rw [abs_of_nonneg hz.1]; linarith

instance : CompactSpace Γ := isCompact_iff_compactSpace.mp isCompact_Γ

/-- The parametrisation `c(x) = u(x) + i v(x)` of `Γ ∖ {0}`. -/
def c (x : ℝ) : ℂ := ⟨Real.exp (-x ^ 2), x * Real.exp (-x ^ 2)⟩

@[simp] lemma c_re (x : ℝ) : (c x).re = Real.exp (-x ^ 2) := rfl
@[simp] lemma c_im (x : ℝ) : (c x).im = x * Real.exp (-x ^ 2) := rfl

lemma c_eq' (x : ℝ) : c x = (Real.exp (-x ^ 2) : ℂ) + ((x * Real.exp (-x ^ 2) : ℝ) : ℂ) * I :=
  Complex.ext (by simp only [c_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]) (by simp only [c_im, add_im, ofReal_im, mul_im, ofReal_re,
    I_im, mul_one, I_re, mul_zero, add_zero, zero_add])

lemma continuous_c : Continuous c := by
  rw [show c = fun x : ℝ => (Real.exp (-x ^ 2) : ℂ) + ((x * Real.exp (-x ^ 2) : ℝ) : ℂ) * I from
    funext c_eq']
  fun_prop

lemma c_mem_Γ (x : ℝ) : c x ∈ Γ := ⟨by simp [(Real.exp_pos _).le], by simp [hfun_exp]⟩

lemma c_eq (x : ℝ) : c x = u x + I * v x := by rw [c_eq', u_apply, v_apply, mul_comm]

lemma eq_zero_of_mem_Γ_of_re_eq_zero {z : ℂ} (hz : z ∈ Γ) (hre : z.re = 0) : z = 0 := by
  have him : z.im ^ 2 = 0 := by rw [hz.2, hre, hfun_zero]
  exact Complex.ext hre (by simpa using him)

/-- Every nonzero point of `Γ` is `c(im/re)`. -/
lemma eq_c_of_mem_Γ {z : ℂ} (hz : z ∈ Γ) (hre : z.re ≠ 0) : z = c (z.im / z.re) := by
  have hpos : 0 < z.re := lt_of_le_of_ne hz.1 (Ne.symm hre)
  set x := z.im / z.re
  have hx : x ^ 2 = -Real.log z.re := by
    have h2 := hz.2
    simp only [hfun, Real.negMulLog] at h2
    rw [div_pow, h2]
    field_simp
  have hre' : Real.exp (-x ^ 2) = z.re := by rw [hx, neg_neg, Real.exp_log hpos]
  apply Complex.ext
  · rw [c_re, hre']
  · rw [c_im, hre']; exact (div_mul_cancel₀ z.im hre).symm

lemma tendsto_c : Tendsto c (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_cocompact u).add ((tendsto_cocompact v).const_mul I)
  simp only [add_zero, mul_zero] at h
  exact h.congr fun x => (c_eq x).symm

/-! ### The functions `Gfun f` on `Γ` -/

/-- For `f ∈ 𝒮`, the function on `ℂ` with `Gfun f (c x) = f x` and value `0` on `re = 0`. -/
def Gfun (f : 𝒮) (z : ℂ) : ℂ := if z.re = 0 then 0 else f (z.im / z.re)

@[simp] lemma Gfun_zero (f : 𝒮) : Gfun f 0 = 0 := by simp [Gfun]

@[simp] lemma Gfun_c (f : 𝒮) (x : ℝ) : Gfun f (c x) = f x := by
  have h := (Real.exp_pos (-x ^ 2)).ne'
  simp [Gfun, h]

lemma Gfun_add (f g : 𝒮) (z : ℂ) : Gfun (f + g) z = Gfun f z + Gfun g z := by
  unfold Gfun; split_ifs <;> simp

lemma Gfun_mul (f g : 𝒮) (z : ℂ) : Gfun (f * g) z = Gfun f z * Gfun g z := by
  unfold Gfun; split_ifs <;> simp

lemma Gfun_smul (a : ℂ) (f : 𝒮) (z : ℂ) : Gfun (a • f) z = a * Gfun f z := by
  unfold Gfun; split_ifs <;> simp

lemma Gfun_star (f : 𝒮) (z : ℂ) : Gfun (star f) z = star (Gfun f z) := by
  unfold Gfun; split_ifs <;> simp

lemma Gfun_grading (f : 𝒮) (z : ℂ) : Gfun (grading f) z = Gfun f (star z) := by
  unfold Gfun; simp [neg_div]

lemma Gfun_u {z : ℂ} (hz : z ∈ Γ) : Gfun u z = (z.re : ℂ) := by
  by_cases hre : z.re = 0
  · simp [Gfun, hre]
  · obtain ⟨x, rfl⟩ : ∃ x, z = c x := ⟨_, eq_c_of_mem_Γ hz hre⟩
    rw [Gfun_c, u_apply, c_re]

lemma Gfun_v {z : ℂ} (hz : z ∈ Γ) : Gfun v z = (z.im : ℂ) := by
  by_cases hre : z.re = 0
  · simp [eq_zero_of_mem_Γ_of_re_eq_zero hz hre]
  · obtain ⟨x, rfl⟩ : ∃ x, z = c x := ⟨_, eq_c_of_mem_Γ hz hre⟩
    rw [Gfun_c, v_apply, c_im]

/-- `Gfun f` is continuous on `Γ`: away from `0` it is `f ∘ (im/re)`, and near `0` on `Γ` the
parameter `x = im/re` satisfies `e^{-x²} = re ≤ ‖z‖`, so `|x|` is large and `f(x)` small. -/
lemma continuousOn_Gfun (f : 𝒮) : ContinuousOn (Gfun f) Γ := by
  intro z hz
  by_cases hre : z.re = 0
  · obtain rfl := eq_zero_of_mem_Γ_of_re_eq_zero hz hre
    rw [ContinuousWithinAt, Gfun_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_norm_le f (half_pos hε)
    refine ⟨Real.exp (-R ^ 2), Real.exp_pos _, fun y hy hdist => ?_⟩
    rw [dist_zero_right]
    by_cases hyre : y.re = 0
    · simp [Gfun, hyre, hε]
    · rw [dist_zero_right] at hdist
      obtain ⟨x, rfl⟩ : ∃ x, y = c x := ⟨_, eq_c_of_mem_Γ hy hyre⟩
      rw [Gfun_c]
      refine lt_of_le_of_lt (hR x ?_) (half_lt_self hε)
      have h1 : Real.exp (-x ^ 2) < Real.exp (-R ^ 2) := by
        rw [← c_re x]
        exact lt_of_le_of_lt ((le_abs_self _).trans (abs_re_le_norm _)) hdist
      rw [Real.exp_lt_exp, neg_lt_neg_iff] at h1
      exact (le_abs_self R).trans (sq_lt_sq.mp h1).le
  · have hev : Gfun f =ᶠ[𝓝 z] fun y => f (y.im / y.re) := by
      filter_upwards [(isOpen_ne_fun continuous_re continuous_const).mem_nhds hre] with y hy
      simp [Gfun, hy]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    exact (continuous f).continuousAt.comp
      ((continuous_im.continuousAt).div continuous_re.continuousAt hre)

/-! ### `𝒮` as a quotient of `C(Γ, ℂ)₀`; generators -/

/-- The point `c(x) ∈ Γ`. -/
def cΓ (x : ℝ) : Γ := ⟨c x, c_mem_Γ x⟩

lemma continuous_cΓ : Continuous cΓ := continuous_c.subtype_mk _

lemma tendsto_cΓ : Tendsto cΓ (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_subtype_rng]; exact tendsto_c

/-- Pulling back along `c`: the ⋆-homomorphism `C(Γ, ℂ)₀ → 𝒮`, `g ↦ g ∘ c`. -/
def pullback : C(Γ, ℂ)₀ →⋆ₙₐ[ℂ] 𝒮 where
  toFun g := mk (fun x => g (cΓ x)) (g.continuous.comp continuous_cΓ)
    (by
      have h := ((map_continuous g).tendsto 0).comp tendsto_cΓ
      rw [map_zero] at h
      exact h)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] lemma pullback_apply (g : C(Γ, ℂ)₀) (x : ℝ) : pullback g x = g (cΓ x) := rfl

lemma pullback_id : pullback (.id Γ) = w := by
  ext x; simp [w, cΓ, c_eq]

lemma pullback_surjective : Function.Surjective pullback := fun f =>
  ⟨⟨⟨fun z : Γ => Gfun f z,
    (continuousOn_Gfun f).comp_continuous continuous_subtypeVal fun z => z.2⟩,
    Gfun_zero f⟩, by ext x; exact Gfun_c f x⟩

/-- ⋆-homomorphisms between C⋆-algebras are continuous. -/
lemma _root_.NonUnitalStarAlgHom.continuous_of_cstar {C D : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] (φ : C →⋆ₙₐ[ℂ] D) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ x

/-- Vault `generators_of_the_spectral_algebra`, part 1: `w = u + i v` generates `𝒮`. -/
lemma dense_adjoin_w : Dense (NonUnitalStarAlgebra.adjoin ℂ {w} : Set 𝒮) := by
  have hc : Continuous pullback := by
    have key : ∀ g g' : C(Γ, ℂ)₀,
        dist (pullback g) (pullback g') ≤
          dist (.ofClass g : C(Γ, ℂ)) (.ofClass g' : C(Γ, ℂ)) := fun g g' =>
      dist_le_of_forall dist_nonneg fun x =>
        ContinuousMap.dist_apply_le_dist (f := (.ofClass g : C(Γ, ℂ)))
          (g := (.ofClass g' : C(Γ, ℂ))) (cΓ x)
    rw [continuous_iff_continuousAt]
    intro g
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun g' => key g' g) ?_
    exact tendsto_iff_dist_tendsto_zero.mp
      (ContinuousMapZero.isEmbedding_toContinuousMap.continuous.tendsto g)
  have h := pullback_surjective.denseRange.dense_image hc
    (ContinuousMapZero.adjoin_id_dense (𝕜 := ℂ) Γ)
  rwa [← NonUnitalStarSubalgebra.coe_map, NonUnitalStarAlgHom.map_adjoin_singleton,
    pullback_id] at h

lemma w_mem_of {C : Type*} [NonUnitalCStarAlgebra C] (ρ : 𝒮 →⋆ₙₐ[ℂ] C)
    (S : NonUnitalStarSubalgebra ℂ C) (hu : ρ u ∈ S) (hv : ρ v ∈ S) : ρ w ∈ S := by
  rw [w, map_add, map_smul]; exact add_mem hu (SMulMemClass.smul_mem _ hv)

/-- Vault `generators_of_the_spectral_algebra`, part 3 (for closed ⋆-subalgebras): a
⋆-homomorphism out of `𝒮` lands in any closed ⋆-subalgebra containing the images of `u, v`. -/
theorem mem_of_u_v {C : Type*} [NonUnitalCStarAlgebra C] (ρ : 𝒮 →⋆ₙₐ[ℂ] C)
    (S : NonUnitalStarSubalgebra ℂ C) (hS : IsClosed (S : Set C)) (hu : ρ u ∈ S) (hv : ρ v ∈ S)
    (f : 𝒮) : ρ f ∈ S := by
  have hle : NonUnitalStarAlgebra.adjoin ℂ {w} ≤ S.comap ρ :=
    NonUnitalStarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (w_mem_of ρ S hu hv))
  have hclosed : IsClosed ((S.comap ρ : NonUnitalStarSubalgebra ℂ 𝒮) : Set 𝒮) :=
    hS.preimage ρ.continuous_of_cstar
  have := (dense_adjoin_w.mono hle).closure_eq
  rw [hclosed.closure_eq] at this
  exact (this ▸ Set.mem_univ f : f ∈ (S.comap ρ : Set 𝒮))

/-- Vault `generators_of_the_spectral_algebra`, part 2: ⋆-homomorphisms out of `𝒮` agreeing on
`u` and `v` are equal. -/
theorem ext_of_u_v {C : Type*} [NonUnitalCStarAlgebra C] {ρ₁ ρ₂ : 𝒮 →⋆ₙₐ[ℂ] C}
    (hu : ρ₁ u = ρ₂ u) (hv : ρ₁ v = ρ₂ v) : ρ₁ = ρ₂ := by
  have hw : ρ₁ w = ρ₂ w := by simp only [w, map_add, map_smul, hu, hv]
  have heq : Set.EqOn ρ₁ ρ₂ (NonUnitalStarAlgebra.adjoin ℂ {w} : Set 𝒮) := by
    intro f hf
    induction hf using NonUnitalStarAlgebra.adjoin_induction with
    | mem f hf => rw [Set.mem_singleton_iff.mp hf]; exact hw
    | add f g _ _ hf hg => rw [map_add, map_add, hf, hg]
    | zero => rw [map_zero, map_zero]
    | mul f g _ _ hf hg => rw [map_mul, map_mul, hf, hg]
    | smul r f _ hf => rw [map_smul, map_smul, hf]
    | star f _ hf => rw [map_star, map_star, hf]
  exact NonUnitalStarAlgHom.ext fun f => congrFun
    (Continuous.ext_on dense_adjoin_w ρ₁.continuous_of_cstar ρ₂.continuous_of_cstar heq) f

end SpectralAlgebra

end IndexTheory.KTheory

end
