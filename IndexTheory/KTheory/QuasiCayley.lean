/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.KTheory.Comultiplication
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

@[expose] public section

/-!
# Cayley elements and graded ⋆-homomorphisms out of the spectral algebra

Vault: `definitions/cayley_elements.md`, `statements/cayley_correspondence.md`, adapted from
Lemma 3.1 of Datta, *The spectral model of (Real) K-theory*,
[arXiv:2410.21606v1](https://arxiv.org/abs/2410.21606v1). The proof there uses the universal
property of `C(𝕊¹)`, the proof here the continuous functional calculus.

The vault describes graded ⋆-homomorphisms `φ : 𝒮 → D` by their Cayley elements
`w_φ = 1 + φ(κ - 1)`, unitaries in the unitization with `ε(w) = w⋆`, where
`κ(x) = (x - i)/(x + i)`. Here the unitization is avoided: we use the element
`r = φ(κ - 1) ∈ D` itself.

* `cayley ∈ 𝒮`: the function `κ - 1`, `x ↦ -2i/(x + i)`.
* `IsQuasiCayley r`: `r⋆ r + r + r⋆ = 0 = r r⋆ + r + r⋆` (i.e. `1 + r` is unitary) and
  `ε(r) = r⋆`. Then `r` is normal with quasispectrum in the circle
  `cayleyCircle = {z | |z + 1| = 1}`.
* `homOfQuasiCayley r : 𝒮 →⋆ᵍ D`, `f ↦ cfcₙ (Gc f) r`, where `Gc f (κ(x) - 1) = f(x)`
  (`cayley_correspondence`, item 2); `homOfQuasiCayley_map_cayley`: `φ_{φ(κ - 1)} = φ`;
  naturality (item 4) and continuity in `r` (item 3).

Plain version only.
-/

open scoped Topology

open Filter Complex

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules SpectralAlgebra

/-! ### The Cayley function -/

/-- `x ↦ -2i/(x + i) = κ(x) - 1`. -/
def cayleyFun (x : ℝ) : ℂ := (-2 * I) / ((x : ℂ) + I)

lemma ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

lemma ofReal_sub_I_ne_zero (x : ℝ) : (x : ℂ) - I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

lemma cayleyFun_ne_zero (x : ℝ) : cayleyFun x ≠ 0 :=
  div_ne_zero (by simp) (ofReal_add_I_ne_zero x)

lemma continuous_cayleyFun : Continuous cayleyFun :=
  continuous_const.div (continuous_ofReal.add continuous_const) ofReal_add_I_ne_zero

lemma norm_cayleyFun (x : ℝ) : ‖cayleyFun x‖ = 2 / ‖(x : ℂ) + I‖ := by
  rw [cayleyFun, norm_div]; simp

lemma tendsto_cayleyFun : Tendsto cayleyFun (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : Tendsto (fun x : ℝ => 2 * ‖x‖⁻¹) (cocompact ℝ) (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with x hx
  have hxpos : 0 < ‖x‖ := by linarith
  have h : ‖x‖ ≤ ‖(x : ℂ) + I‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) + I)
    simpa using this
  rw [norm_cayleyFun, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hxpos h

/-- The element `κ - 1 ∈ 𝒮`, `x ↦ -2i/(x + i)`. -/
def cayley : 𝒮 := SpectralAlgebra.mk cayleyFun continuous_cayleyFun tendsto_cayleyFun

@[simp] lemma cayley_apply (x : ℝ) : cayley x = cayleyFun x := rfl

lemma star_cayleyFun (x : ℝ) : star (cayleyFun x) = (2 * I) / ((x : ℂ) - I) := by
  rw [cayleyFun, Complex.star_def, map_div₀, map_mul, map_neg, map_add, conj_ofReal, conj_I,
    map_ofNat]
  ring

lemma cayleyFun_neg (x : ℝ) : cayleyFun (-x) = star (cayleyFun x) := by
  rw [star_cayleyFun, cayleyFun]
  have h1 := ofReal_add_I_ne_zero (-x)
  have h2 := ofReal_sub_I_ne_zero x
  push_cast at h1 ⊢
  field_simp
  ring

/-- `(κ - 1)⋆ (κ - 1) + (κ - 1) + (κ - 1)⋆ = 0`, i.e. `|κ| = 1`. -/
lemma star_cayleyFun_mul (x : ℝ) :
    star (cayleyFun x) * cayleyFun x + cayleyFun x + star (cayleyFun x) = 0 := by
  rw [star_cayleyFun, cayleyFun]
  have h1 := ofReal_add_I_ne_zero x
  have h2 := ofReal_sub_I_ne_zero x
  field_simp
  ring

/-- The parameter of a point of the Cayley circle: `x(z) = Re(-i (2 + z)/z)`, so that
`x(κ(x) - 1) = x`. -/
def cayleyInv (z : ℂ) : ℝ := (-I * (2 + z) / z).re

lemma cayleyInv_cayleyFun (x : ℝ) : cayleyInv (cayleyFun x) = x := by
  have h : -I * (2 + cayleyFun x) / cayleyFun x = (x : ℂ) := by
    rw [div_eq_iff (cayleyFun_ne_zero x), cayleyFun]
    have h1 := ofReal_add_I_ne_zero x
    field_simp
    ring
  rw [cayleyInv, h, ofReal_re]

lemma cayleyInv_star (z : ℂ) : cayleyInv (star z) = -cayleyInv z := by
  have h : -I * (2 + star z) / star z = -star (-I * (2 + z) / z) := by
    simp only [Complex.star_def, map_div₀, map_mul, map_neg, map_add, conj_I, map_ofNat]
    ring
  rw [cayleyInv, h, neg_re, Complex.star_def, conj_re, cayleyInv]

/-- The circle `{z | z̄ z + z + z̄ = 0} = {z | |z + 1| = 1}`, the image of `κ - 1` together with
`0`. -/
def cayleyCircle : Set ℂ := {z | star z * z + z + star z = 0}

lemma zero_mem_cayleyCircle : (0 : ℂ) ∈ cayleyCircle := by simp [cayleyCircle]

lemma cayleyFun_mem_cayleyCircle (x : ℝ) : cayleyFun x ∈ cayleyCircle := star_cayleyFun_mul x

lemma norm_add_one_of_mem_cayleyCircle {z : ℂ} (hz : z ∈ cayleyCircle) : ‖z + 1‖ = 1 := by
  have h : (z + 1) * (starRingEnd ℂ) (z + 1) = 1 := by
    have hz' : star z * z + z + star z = 0 := hz
    rw [Complex.star_def] at hz'
    rw [map_add, map_one]
    linear_combination hz'
  rw [Complex.mul_conj] at h
  have h1 : Complex.normSq (z + 1) = 1 := by exact_mod_cast h
  rw [← Real.sqrt_one, ← h1]
  exact Complex.norm_def _

lemma isCompact_cayleyCircle : IsCompact cayleyCircle := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z + 1) - 1‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_add_one_of_mem_cayleyCircle hz, norm_one]; norm_num

/-- A nonzero point of the Cayley circle is `κ(x) - 1` for `x = cayleyInv z`. -/
lemma eq_cayleyFun_of_mem {z : ℂ} (hz : z ∈ cayleyCircle) (hz0 : z ≠ 0) :
    z = cayleyFun (cayleyInv z) := by
  set w := -I * (2 + z) / z with hw
  -- `w` is real, by the equation of the circle
  have hreal : (starRingEnd ℂ) w = w := by
    have hz' : star z * z + z + star z = 0 := hz
    rw [Complex.star_def] at hz'
    have hz0' : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
    rw [hw, map_div₀, map_mul, map_neg, map_add, conj_I, map_ofNat]
    field_simp
    linear_combination (2 : ℂ) * hz'
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 hreal
  have hxinv : cayleyInv z = x := by rw [cayleyInv, ← hw, hx, ofReal_re]
  rw [hxinv, cayleyFun, ← hx, hw]
  have hne : -I * (2 + z) / z + I ≠ 0 := by
    rw [← hw, hx]; exact ofReal_add_I_ne_zero x
  rw [eq_div_iff hne]
  field_simp
  ring

/-! ### The functions `Gc f` -/

/-- For `f ∈ 𝒮`, the function on `ℂ` with `Gc f (κ(x) - 1) = f x` and `Gc f 0 = 0` (vault
`cayley_correspondence`, item 2: the function `g_f`, shifted by `1`). -/
def Gc (f : 𝒮) (z : ℂ) : ℂ := if z = 0 then 0 else f (cayleyInv z)

@[simp] lemma Gc_zero (f : 𝒮) : Gc f 0 = 0 := by simp [Gc]

@[simp] lemma Gc_cayleyFun (f : 𝒮) (x : ℝ) : Gc f (cayleyFun x) = f x := by
  simp [Gc, cayleyFun_ne_zero, cayleyInv_cayleyFun]

lemma Gc_add (f g : 𝒮) (z : ℂ) : Gc (f + g) z = Gc f z + Gc g z := by
  unfold Gc; split_ifs <;> simp

lemma Gc_mul (f g : 𝒮) (z : ℂ) : Gc (f * g) z = Gc f z * Gc g z := by
  unfold Gc; split_ifs <;> simp

lemma Gc_smul (a : ℂ) (f : 𝒮) (z : ℂ) : Gc (a • f) z = a * Gc f z := by
  unfold Gc; split_ifs <;> simp

lemma Gc_star (f : 𝒮) (z : ℂ) : Gc (star f) z = star (Gc f z) := by
  unfold Gc; split_ifs <;> simp

lemma Gc_grading (f : 𝒮) (z : ℂ) : Gc (grading f) z = Gc f (star z) := by
  unfold Gc
  by_cases hz : z = 0
  · simp [hz]
  · have hz' : star z ≠ 0 := by simpa using hz
    simp only [hz, hz', ite_false, grading_apply]
    rw [cayleyInv_star]

lemma Gc_zero_fun : Gc (0 : 𝒮) = fun _ => 0 := by funext z; simp [Gc]

/-- `Gc f` is continuous on the Cayley circle: away from `0` it is `f ∘ cayleyInv`, and near `0`
the parameter `x = cayleyInv z` satisfies `|z| = 2/|x + i|`, so `|x|` is large and `f(x)`
small. -/
lemma continuousOn_Gc (f : 𝒮) : ContinuousOn (Gc f) cayleyCircle := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousWithinAt, Gc_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_norm_le f (half_pos hε)
    refine ⟨2 / (|R| + 2), by positivity, fun y hy hdist => ?_⟩
    rw [dist_zero_right] at hdist ⊢
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · rw [eq_cayleyFun_of_mem hy hy0, Gc_cayleyFun]
      refine lt_of_le_of_lt (hR _ ?_) (half_lt_self hε)
      set x := cayleyInv y
      have hy' : ‖y‖ = 2 / ‖(x : ℂ) + I‖ := by
        rw [eq_cayleyFun_of_mem hy hy0, norm_cayleyFun]
      have hpos : 0 < ‖(x : ℂ) + I‖ := norm_pos_iff.2 (ofReal_add_I_ne_zero x)
      have h1 : |R| + 2 < ‖(x : ℂ) + I‖ := by
        rw [hy', div_lt_div_iff_of_pos_left (by norm_num) hpos (by positivity)] at hdist
        exact hdist
      have h2 : ‖(x : ℂ) + I‖ ≤ |x| + 1 := by
        calc ‖(x : ℂ) + I‖ ≤ ‖(x : ℂ)‖ + ‖I‖ := norm_add_le _ _
          _ = |x| + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, norm_I]
      linarith [le_abs_self R]
  · have hev : Gc f =ᶠ[𝓝 z] fun y => f (cayleyInv y) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
      simp [Gc, hy]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    refine (SpectralAlgebra.continuous f).continuousAt.comp ?_
    exact continuous_re.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div continuousAt_id hz0)

lemma star_mem_cayleyCircle {z : ℂ} (hz : z ∈ cayleyCircle) : star z ∈ cayleyCircle := by
  have hz' : star z * z + z + star z = 0 := hz
  change star (star z) * star z + star z + star (star z) = 0
  rw [star_star]
  linear_combination hz'

/-- `Gc f ∘ (κ - 1) = f` in `𝒮`, computed pointwise through the characters `evalAt x`. -/
lemma cfcₙ_Gc_cayley (f : 𝒮) : cfcₙ (Gc f) cayley = f := by
  have hn : IsStarNormal cayley := isStarNormal_𝒮 cayley
  have hsub : quasispectrum ℂ cayley ⊆ cayleyCircle := by
    have heq : cfcₙ (fun z : ℂ => star z * z + z + star z) cayley =
        cfcₙ (fun _ : ℂ => (0 : ℂ)) cayley := by
      rw [cfcₙ_add (fun z : ℂ => star z * z + z) (fun z : ℂ => star z) cayley,
        cfcₙ_add (fun z : ℂ => star z * z) (fun z : ℂ => z) cayley,
        cfcₙ_mul (fun z : ℂ => star z) (fun z : ℂ => z) cayley, cfcₙ_star_id (a := cayley),
        cfcₙ_id' ℂ cayley]
      have h0 : star cayley * cayley + cayley + star cayley = 0 := SpectralAlgebra.ext fun x => by
        simp only [SpectralAlgebra.add_apply, SpectralAlgebra.mul_apply,
          SpectralAlgebra.star_apply, cayley_apply, SpectralAlgebra.zero_apply]
        exact star_cayleyFun_mul x
      rw [h0]
      exact (cfcₙ_zero ℂ cayley).symm
    have h3 := eqOn_of_cfcₙ_eq_cfcₙ heq
    exact fun z hz => h3 hz
  have hcont : ContinuousOn (Gc f) (quasispectrum ℂ cayley) := (continuousOn_Gc f).mono hsub
  ext x
  have hx : IsStarNormal (evalAt x cayley) := ⟨mul_comm _ _⟩
  have h := (evalAt x).map_cfcₙ (Gc f) cayley hcont (Gc_zero f) (evalAt x).continuous_of_cstar
    hn hx
  have hsub' : quasispectrum ℂ (evalAt x cayley) ⊆ quasispectrum ℂ cayley :=
    NonUnitalAlgHom.quasispectrum_apply_subset' (R := ℂ) ℂ (evalAt x) cayley
  change evalAt x (cfcₙ (Gc f) cayley) = f x
  rw [h, cfcₙ_eq_cfc (hf := hcont.mono hsub') (hf0 := Gc_zero f)]
  change cfc (Gc f) (algebraMap ℂ ℂ (cayley x)) = _
  rw [cfc_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, cayley_apply, Gc_cayleyFun]

/-! ### Quasi-unitary elements -/

section QuasiUnitary

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra D']

/-- `r ∈ D` is **quasi-unitary** if `1 + r` is unitary in the unitization:
`r⋆ r + r + r⋆ = 0 = r r⋆ + r + r⋆`. -/
structure IsQuasiUnitary (r : D) : Prop where
  star_mul : star r * r + r + star r = 0
  mul_star : r * star r + r + star r = 0

namespace IsQuasiUnitary

variable {r : D}

lemma isStarNormal (hr : IsQuasiUnitary r) : IsStarNormal r :=
  ⟨add_right_cancel (add_right_cancel (hr.star_mul.trans hr.mul_star.symm))⟩

protected lemma star (hr : IsQuasiUnitary r) : IsQuasiUnitary (star r) :=
  ⟨by rw [star_star]
      exact (by abel : r * star r + star r + r = r * star r + r + star r).trans hr.mul_star,
    by rw [star_star]
       exact (by abel : star r * r + star r + r = star r * r + r + star r).trans hr.star_mul⟩

/-- ⋆-homomorphisms preserve quasi-unitary elements. -/
lemma map {F : Type*} [FunLike F D D'] [NonUnitalAlgHomClass F ℂ D D'] [StarHomClass F D D']
    (hr : IsQuasiUnitary r) (φ : F) : IsQuasiUnitary (φ r) :=
  ⟨by rw [← map_star, ← map_mul, ← map_add, ← map_add, hr.star_mul, map_zero],
    by rw [← map_star, ← map_mul, ← map_add, ← map_add, hr.mul_star, map_zero]⟩

/-- The quasispectrum of a quasi-unitary element lies in the Cayley circle. -/
lemma quasispectrum_subset (hr : IsQuasiUnitary r) : quasispectrum ℂ r ⊆ cayleyCircle := by
  have hn := hr.isStarNormal
  have heq : cfcₙ (fun z : ℂ => star z * z + z + star z) r = cfcₙ (fun _ : ℂ => (0 : ℂ)) r := by
    rw [cfcₙ_add (fun z : ℂ => star z * z + z) (fun z : ℂ => star z) r,
      cfcₙ_add (fun z : ℂ => star z * z) (fun z : ℂ => z) r,
      cfcₙ_mul (fun z : ℂ => star z) (fun z : ℂ => z) r, cfcₙ_star_id (a := r), cfcₙ_id' ℂ r,
      hr.star_mul]
    exact (cfcₙ_zero ℂ r).symm
  have h3 := eqOn_of_cfcₙ_eq_cfcₙ heq
  exact fun z hz => h3 hz

/-- `‖r‖ ≤ 2` for a quasi-unitary `r` (as `‖1 + r‖ = 1`). -/
lemma norm_le (hr : IsQuasiUnitary r) : ‖r‖ ≤ 2 := by
  have h1 : star r * r = -(r + star r) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hr.star_mul
  have h2 : ‖r‖ * ‖r‖ ≤ 2 * ‖r‖ := by
    calc ‖r‖ * ‖r‖ = ‖star r * r‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖r + star r‖ := by rw [h1, norm_neg]
      _ ≤ ‖r‖ + ‖star r‖ := norm_add_le _ _
      _ = 2 * ‖r‖ := by rw [norm_star]; ring
  by_contra h
  rw [not_le] at h
  nlinarith [norm_nonneg r]

end IsQuasiUnitary

end QuasiUnitary

/-! ### Quasi-Cayley elements -/

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D']
  [Grading D']

/-- `r ∈ D` is **quasi-Cayley** if `1 + r` is a Cayley element of `D` in the sense of vault
`cayley_elements`: `1 + r` is unitary, i.e. `r⋆ r + r + r⋆ = 0 = r r⋆ + r + r⋆`, and
`ε(r) = r⋆`. -/
structure IsQuasiCayley (r : D) : Prop where
  star_mul : star r * r + r + star r = 0
  mul_star : r * star r + r + star r = 0
  grading_eq : grading r = star r

namespace IsQuasiCayley

variable {r : D}

lemma isStarNormal (hr : IsQuasiCayley r) : IsStarNormal r :=
  ⟨add_right_cancel (add_right_cancel (hr.star_mul.trans hr.mul_star.symm))⟩

/-- Graded ⋆-homomorphisms preserve quasi-Cayley elements. -/
lemma map (hr : IsQuasiCayley r) (φ : D →⋆ᵍ D') : IsQuasiCayley (φ r) :=
  ⟨by rw [← map_star, ← map_mul, ← map_add, ← map_add, hr.star_mul, map_zero],
    by rw [← map_star, ← map_mul, ← map_add, ← map_add, hr.mul_star, map_zero],
    by rw [← φ.map_grading, hr.grading_eq, map_star]⟩

lemma isQuasiUnitary (hr : IsQuasiCayley r) : IsQuasiUnitary r := ⟨hr.star_mul, hr.mul_star⟩

/-- The quasispectrum of a quasi-Cayley element lies in the Cayley circle. -/
lemma quasispectrum_subset (hr : IsQuasiCayley r) : quasispectrum ℂ r ⊆ cayleyCircle :=
  hr.isQuasiUnitary.quasispectrum_subset

lemma continuousOn_Gc (hr : IsQuasiCayley r) (f : 𝒮) :
    ContinuousOn (Gc f) (quasispectrum ℂ r) :=
  (IndexTheory.KTheory.continuousOn_Gc f).mono hr.quasispectrum_subset

end IsQuasiCayley

/-- `κ - 1` is a quasi-Cayley element of `𝒮`. -/
lemma isQuasiCayley_cayley : IsQuasiCayley (cayley : 𝒮) where
  star_mul := SpectralAlgebra.ext fun x => by
    simp only [SpectralAlgebra.add_apply, SpectralAlgebra.mul_apply, SpectralAlgebra.star_apply,
      cayley_apply, SpectralAlgebra.zero_apply]
    exact star_cayleyFun_mul x
  mul_star := SpectralAlgebra.ext fun x => by
    simp only [SpectralAlgebra.add_apply, SpectralAlgebra.mul_apply, SpectralAlgebra.star_apply,
      cayley_apply, SpectralAlgebra.zero_apply]
    rw [mul_comm]
    exact star_cayleyFun_mul x
  grading_eq := SpectralAlgebra.ext fun x => by
    rw [grading_apply, SpectralAlgebra.star_apply, cayley_apply, cayley_apply, cayleyFun_neg]

/-! ### The homomorphism of a quasi-Cayley element -/

/-- Vault `cayley_correspondence`, item 2: the graded ⋆-homomorphism `φ_r : 𝒮 → D`,
`f ↦ cfcₙ (Gc f) r`, of a quasi-Cayley element `r`. -/
def homOfQuasiCayley (r : D) (hr : IsQuasiCayley r) : 𝒮 →⋆ᵍ D where
  toFun f := cfcₙ (Gc f) r
  map_smul' c f := by
    have hn := hr.isStarNormal
    have hcont := hr.continuousOn_Gc f
    change cfcₙ (Gc (c • f)) r = c • cfcₙ (Gc f) r
    rw [show Gc (c • f) = fun z => c * Gc f z from funext (Gc_smul c f),
      cfcₙ_const_mul c (Gc f) r]
  map_zero' := by
    change cfcₙ (Gc 0) r = 0
    rw [Gc_zero_fun]; exact cfcₙ_zero ℂ _
  map_add' f g := by
    have hn := hr.isStarNormal
    have hf := hr.continuousOn_Gc f
    have hg := hr.continuousOn_Gc g
    change cfcₙ (Gc (f + g)) r = cfcₙ (Gc f) r + cfcₙ (Gc g) r
    rw [show Gc (f + g) = fun z => Gc f z + Gc g z from funext (Gc_add f g),
      cfcₙ_add (Gc f) (Gc g) r]
  map_mul' f g := by
    have hn := hr.isStarNormal
    have hf := hr.continuousOn_Gc f
    have hg := hr.continuousOn_Gc g
    change cfcₙ (Gc (f * g)) r = cfcₙ (Gc f) r * cfcₙ (Gc g) r
    rw [show Gc (f * g) = fun z => Gc f z * Gc g z from funext (Gc_mul f g),
      cfcₙ_mul (Gc f) (Gc g) r]
  map_star' f := by
    have hn := hr.isStarNormal
    have hf := hr.continuousOn_Gc f
    change cfcₙ (Gc (star f)) r = star (cfcₙ (Gc f) r)
    rw [show Gc (star f) = fun z => star (Gc f z) from funext (Gc_star f),
      cfcₙ_star (Gc f) r]
  map_grading' f := by
    have hn := hr.isStarNormal
    have hf := hr.continuousOn_Gc f
    change cfcₙ (Gc (grading f)) r = grading (cfcₙ (Gc f) r)
    have hstar : ContinuousOn (Gc f) (star '' quasispectrum ℂ r) := by
      refine (IndexTheory.KTheory.continuousOn_Gc f).mono ?_
      rintro _ ⟨z, hz, rfl⟩; exact star_mem_cayleyCircle (hr.quasispectrum_subset hz)
    rw [(grading : D →⋆ₙₐ[ℂ] D).map_cfcₙ (Gc f) r (hφ := continuous_grading)
      (hφa := by rw [hr.grading_eq]; exact hn.star), hr.grading_eq,
      ← cfcₙ_comp_star (Gc f) r]
    congr 1; funext z; exact Gc_grading f z

lemma homOfQuasiCayley_apply (r : D) (hr : IsQuasiCayley r) (f : 𝒮) :
    homOfQuasiCayley r hr f = cfcₙ (Gc f) r := rfl

lemma homOfQuasiCayley_congr {r r' : D} (h : r = r') (hr : IsQuasiCayley r)
    (hr' : IsQuasiCayley r') : homOfQuasiCayley r hr = homOfQuasiCayley r' hr' := by
  subst h; rfl

/-- Vault `cayley_correspondence`, item 2: `φ_{w_φ} = φ`. -/
theorem homOfQuasiCayley_map_cayley (φ : 𝒮 →⋆ᵍ D) :
    homOfQuasiCayley (φ cayley) (isQuasiCayley_cayley.map φ) = φ := GradedHom.ext fun f => by
  have h := φ.toNonUnitalStarAlgHom.map_cfcₙ (Gc f) cayley (isQuasiCayley_cayley.continuousOn_Gc f)
    (Gc_zero f) φ.continuous isQuasiCayley_cayley.isStarNormal
    (isQuasiCayley_cayley.map φ).isStarNormal
  rw [homOfQuasiCayley_apply]
  exact h.symm.trans (congrArg φ (cfcₙ_Gc_cayley f))

/-- Vault `cayley_correspondence`, item 4 (naturality): `Q ∘ φ_r = φ_{Q r}`. -/
theorem comp_homOfQuasiCayley (Q : D →⋆ᵍ D') (r : D) (hr : IsQuasiCayley r) :
    Q.comp (homOfQuasiCayley r hr) = homOfQuasiCayley (Q r) (hr.map Q) :=
  GradedHom.ext fun f =>
    Q.toNonUnitalStarAlgHom.map_cfcₙ (Gc f) r (hr.continuousOn_Gc f) (Gc_zero f) Q.continuous
      hr.isStarNormal (hr.map Q).isStarNormal

/-- Vault `cayley_correspondence`, item 3: `φ_r(f)` depends continuously on `r`. -/
theorem continuous_homOfQuasiCayley {X : Type*} [TopologicalSpace X] (r : X → D)
    (hr : ∀ s, IsQuasiCayley (r s)) (hc : Continuous r) (f : 𝒮) :
    Continuous fun s => homOfQuasiCayley (r s) (hr s) f :=
  continuous_iff_continuousAt.2 fun s₀ =>
    Filter.Tendsto.cfcₙ isCompact_cayleyCircle (Gc f) (hc.tendsto s₀)
      (Eventually.of_forall fun s => (hr s).quasispectrum_subset)
      (Eventually.of_forall fun s => (hr s).isStarNormal) (hr s₀).quasispectrum_subset
      (hr s₀).isStarNormal (continuousOn_Gc f) (Gc_zero f)

end IndexTheory.KTheory

end
