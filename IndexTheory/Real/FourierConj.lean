/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Analysis.FourierMultipliers

@[expose] public section

/-!
# Complex conjugation and the Fourier transform on `L²(ℝⁿ)`

Vault: `content/bott_periodicity_guide.md` ("Which conjugation does the Dirac operator need?"):
`𝓕 K = R K 𝓕` for the pointwise conjugation `K` and the reflection `R ξ = -ξ`; hence
`K g(D) K = ğ(D)` with `ğ(ξ) = conj g(-ξ)`.

* `conjL2 u = ū` (Mathlib's `star` on `Lp`), `reflL2 u = u ∘ (-·)`.
* `fourierL2_star`: `𝓕 ū = R(conj 𝓕 u)` for every `u ∈ L²` (from the Fourier integral on `L¹ ∩ L²`,
  `fourier_Lp_ae_eq`, and density of Schwartz functions).
* `star_symbolOp_star`, `star_fourierMult_star`: `K h(D) K = ȟ(D)`, `ȟ(ξ) = conj h(-ξ)`.
-/

noncomputable section

open MeasureTheory Filter FourierTransform ComplexConjugate
open scoped ENNReal SchwartzMap BoundedContinuousFunction RealInnerProductSpace

namespace IndexTheory.Real.FourierConj

open IndexTheory.Analysis.FourierMult

local notation "L²(" n ")" =>
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

variable {n : ℕ}

/-! ### Conjugation and reflection on `L²` -/

lemma measurePreserving_neg :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => -x) volume volume :=
  Measure.measurePreserving_neg volume

/-- The reflection `u ↦ u(-·)` on `L²(ℝⁿ)`. -/
def reflL2 : L²(n) →ₗᵢ[ℂ] L²(n) := Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_neg

lemma coeFn_reflL2 (u : L²(n)) : (reflL2 u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
    fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_neg

lemma norm_star_L2 (u : L²(n)) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star u), eLpNorm_star]

lemma star_sub_L2 (u v : L²(n)) : star (u - v) = star u - star v := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (u - v), Lp.coeFn_sub u v, Lp.coeFn_sub (star u) (star v),
    Lp.coeFn_star u, Lp.coeFn_star v] with x h1 h2 h3 h4 h5
  simp only [Pi.star_apply, Pi.sub_apply] at h1 h2 h3 h4 h5 ⊢
  rw [h1, h3, h2, h4, h5, star_sub]

lemma continuous_star_L2 : Continuous (star : L²(n) → L²(n)) :=
  (LipschitzWith.of_dist_le_mul fun u v => by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub_L2, norm_star_L2, NNReal.coe_one,
      one_mul]).continuous

lemma star_reflL2 (u : L²(n)) : star (reflL2 u) = reflL2 (star u) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (reflL2 u), coeFn_reflL2 u, coeFn_reflL2 (star u),
    measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star u)]
    with x h1 h2 h3 h4
  simp only [h1, h3, Pi.star_apply, h2]
  exact (h4.trans rfl).symm

/-! ### `𝓕 ū = R(conj 𝓕u)` -/

lemma fourier_star_apply {f : EuclideanSpace ℝ (Fin n) → ℂ} (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x => conj (f x)) w = conj (𝓕 f (-w)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [smul_eq_mul, map_mul, Circle.smul_def, inner_neg_right, neg_neg]
  congr 1
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

lemma fourierL2_star_of_integrable (u : L²(n))
    (hu : Integrable (u : EuclideanSpace ℝ (Fin n) → ℂ)) :
    fourierL2 n (star u) = reflL2 (star (fourierL2 n u)) := by
  have hsu : Integrable ((star u : L²(n)) : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (Integrable.mono hu hu.1.star (ae_of_all _ fun x => by simp)).congr (Lp.coeFn_star u).symm
  have h0 : ((star (fourierL2 n u) : L²(n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun w => conj (𝓕 (u : EuclideanSpace ℝ (Fin n) → ℂ) w) := by
    filter_upwards [Lp.coeFn_star (fourierL2 n u), fourier_Lp_ae_eq u hu] with w h1 h2
    rw [h1, Pi.star_apply, h2]; rfl
  have h3 := measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp h0
  refine Lp.ext ?_
  filter_upwards [fourier_Lp_ae_eq (star u) hsu, coeFn_reflL2 (star (fourierL2 n u)), h3]
    with w h1 h2 h3
  rw [h1, h2, Real.fourier_congr_ae (Lp.coeFn_star u) w]
  simp only [Function.comp_apply] at h3
  rw [h3]
  exact fourier_star_apply w

lemma fourierL2_star (u : L²(n)) : fourierL2 n (star u) = reflL2 (star (fourierL2 n u)) := by
  have hcl : IsClosed {u : L²(n) | fourierL2 n (star u) = reflL2 (star (fourierL2 n u))} :=
    isClosed_eq ((fourierL2 n).continuous.comp continuous_star_L2)
      (reflL2.continuous.comp (continuous_star_L2.comp (fourierL2 n).continuous))
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := EuclideanSpace ℝ (Fin n))
    (p := 2) ENNReal.ofNat_ne_top (μ := volume)
  refine hd.induction_on u hcl fun f => ?_
  exact fourierL2_star_of_integrable _ ((f.integrable (μ := volume)).congr
    (f.coeFn_toLp two_ne_zero volume).symm)

lemma fourierL2_symm_reflL2_star (w : L²(n)) :
    (fourierL2 n).symm (reflL2 (star w)) = star ((fourierL2 n).symm w) := by
  have h := fourierL2_star ((fourierL2 n).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

/-! ### Multipliers -/

/-- `ȟ(ξ) = conj h(-ξ)`. -/
def checkConj (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : EuclideanSpace ℝ (Fin n) →ᵇ ℂ :=
  star (h.compContinuous ⟨fun x => -x, continuous_neg⟩)

@[simp] lemma checkConj_apply (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    checkConj h x = conj (h (-x)) := rfl

lemma mulOp_reflL2_star (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (v : L²(n)) :
    mulOp h (reflL2 (star v)) = reflL2 (star (mulOp (checkConj h) v)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp h (reflL2 (star v)), coeFn_reflL2 (star v),
    coeFn_reflL2 (star (mulOp (checkConj h) v)),
    measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp
      ((Lp.coeFn_star (mulOp (checkConj h) v)).trans
        ((coeFn_mulOp (checkConj h) v).fun_comp star)),
    measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  simp only [Function.comp_apply] at h4 h5
  rw [h4, h5]
  simp [neg_neg]

/-- `K h(D)_{Mathlib} K = ȟ(D)_{Mathlib}`. -/
theorem star_symbolOp_star (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (u : L²(n)) :
    star (symbolOp h (star u)) = symbolOp (checkConj h) u := by
  change star ((fourierL2 n).symm (mulOp h (fourierL2 n (star u)))) =
    (fourierL2 n).symm (mulOp (checkConj h) (fourierL2 n u))
  rw [fourierL2_star, mulOp_reflL2_star, fourierL2_symm_reflL2_star, star_star]

lemma checkConj_rescale (c : ℝ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    checkConj (rescale c g) = rescale c (checkConj g) := by
  ext x; simp [smul_neg]

/-- `K g(D) K = ğ(D)`, `ğ(ξ) = conj g(-ξ)`. -/
theorem star_fourierMult_star (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (u : L²(n)) :
    star (fourierMult g (star u)) = fourierMult (checkConj g) u := by
  rw [fourierMult, fourierMult, ← checkConj_rescale]
  exact star_symbolOp_star _ u

end IndexTheory.Real.FourierConj
