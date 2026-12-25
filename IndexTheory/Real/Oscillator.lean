/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Exterior
public import IndexTheory.Analysis.HarmonicOscillator

@[expose] public section

/-!
# The conjugation of `ℋ_k = L²(ℝᵏ, Λ_k)` and the Real oscillator calculus

Vault: `content/bott_periodicity_guide.md` ("Which conjugation does the Dirac operator need?"):
`B = ∑ⱼ (y_j c₊(e_j) + c₋(e_j) ∂_j)` commutes with the pointwise conjugation `K` of
`L²(ℝᵏ, Λ_k)` (conjugation fixing the real wedges), so `K f(B) K = f̄(B)`.

* `conjΛ` as a `Star` on `Λ_k` (local instances), `K = star` on `ℋ_k` (`Lp` star).
* Hermite vectors `h_α ⊗ e_I` and `B(h_α ⊗ e_I)` are real-valued; hence `K P_k K = P_k`,
  `K X_k K = X_k` and `K f(B) K = f̄(B)` for `f ∈ C₀(ℝ)` (`star_oscCalc_star`).
-/

noncomputable section

open MeasureTheory SchwartzMap ComplexConjugate
open scoped InnerProductSpace ZeroAtInfty

namespace IndexTheory.Real.Oscillator

open IndexTheory.Analysis.Exterior IndexTheory.Analysis.Oscillator IndexTheory.Analysis.Hermite
open IndexTheory.Real.Exterior (conjΛ conjΛ_apply conjΛ_conjΛ conjΛ_add conjΛ_smul inner_conjΛ
  conjΛ_basisVec isRealOp_cPlus isRealOp_cMinus conjΛ_sum)

variable {n : ℕ}

/-! ### `conjΛ` as a star structure -/

lemma norm_conjΛ (x : Λ n) : ‖conjΛ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [conjΛ_apply]

/-- `Λ_k` with `conjΛ` as star (local instances only). -/
instance (priority := 10) starΛ : Star (Λ n) := ⟨conjΛ⟩

lemma star_eq_conjΛ (x : Λ n) : star x = conjΛ x := rfl

instance (priority := 10) involutiveStarΛ : InvolutiveStar (Λ n) := ⟨conjΛ_conjΛ⟩

instance (priority := 10) starAddMonoidΛ : StarAddMonoid (Λ n) := ⟨conjΛ_add⟩

instance (priority := 10) normedStarGroupΛ : NormedStarGroup (Λ n) :=
  ⟨fun x => (norm_conjΛ x).le⟩

/-! ### The conjugation `K` of `ℋ_n` -/

/-- `K ξ = ξ̄` (pointwise `conjΛ`). -/
def starH : ℋ n →ₗ⋆[ℂ] ℋ n where
  toFun ξ := (star ξ : ℋ n)
  map_add' ξ η := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (ξ + η), Lp.coeFn_add ξ η, Lp.coeFn_add (star ξ) (star η),
      Lp.coeFn_star ξ, Lp.coeFn_star η] with x h1 h2 h3 h4 h5
    simp only [Pi.star_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h3, h2, h4, h5, star_add]
  map_smul' c ξ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (c • ξ), Lp.coeFn_smul c ξ, Lp.coeFn_smul (conj c) (star ξ),
      Lp.coeFn_star ξ] with x h1 h2 h3 h4
    simp only [Pi.star_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h3, h2, h4, star_eq_conjΛ, star_eq_conjΛ, conjΛ_smul]

lemma coeFn_starH (ξ : ℋ n) : (starH ξ : V n → Λ n) =ᵐ[volume] fun y => conjΛ (ξ y) :=
  Lp.coeFn_star ξ

lemma starH_starH (ξ : ℋ n) : starH (starH ξ) = ξ := star_star ξ

lemma norm_starH (ξ : ℋ n) : ‖starH ξ‖ = ‖ξ‖ := by
  change ‖(star ξ : ℋ n)‖ = ‖ξ‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star ξ), eLpNorm_star]

lemma continuous_starH : Continuous (starH : ℋ n → ℋ n) :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_starH, NNReal.coe_one, one_mul]).continuous

lemma inner_starH (ξ η : ℋ n) : ⟪starH ξ, starH η⟫_ℂ = conj ⟪ξ, η⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_starH ξ, coeFn_starH η] with y h1 h2
  rw [h1, h2]
  exact inner_conjΛ _ _

/-- Schwartz functions with real values (`conjΛ φ(y) = φ(y)`) are `K`-fixed. -/
lemma starH_toLp {φ : 𝓢(V n, Λ n)} (hφ : ∀ y, conjΛ (φ y) = φ y) :
    starH (φ.toLp 2 : ℋ n) = φ.toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_starH (φ.toLp 2 : ℋ n), φ.coeFn_toLp two_ne_zero volume] with y h1 h2
  rw [h1, h2, hφ]

/-! ### Real-valued Schwartz functions -/

lemma conj_hermite (α : Fin n → ℕ) (y : V n) : conj (hermite α y) = hermite α y := by
  rw [hermite, polyGauss_apply, map_mul, Complex.conj_ofReal]
  congr 1
  simp only [hermitePoly, polyEval, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← polyEval, polyEval_aeval_X, Polynomial.eval_map,
    show ((y j : ℝ) : ℂ) = algebraMap ℝ ℂ (y j) from rfl, Polynomial.eval₂_at_apply]
  exact Complex.conj_ofReal _

lemma conjΛ_hermiteVec (α : Fin n → ℕ) (I : Finset (Fin n)) (y : V n) :
    conjΛ (hermiteVec α (basisVec I) y) = hermiteVec α (basisVec I) y := by
  rw [hermiteVec_apply, conjΛ_smul, conj_hermite, conjΛ_basisVec]

/-- `conjΛ` as a real-linear continuous equivalence. -/
def conjΛCLE : Λ n ≃L[ℝ] Λ n where
  toFun := conjΛ
  invFun := conjΛ
  map_add' := conjΛ_add
  map_smul' c x := by
    rw [RingHom.id_apply, show (c • x : Λ n) = (c : ℂ) • x from rfl, conjΛ_smul,
      Complex.conj_ofReal]; rfl
  left_inv := conjΛ_conjΛ
  right_inv := conjΛ_conjΛ
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, show conjΛ x - conjΛ y =
      conjΛ (x - y) by ext K; simp [conjΛ_apply]]
    exact (norm_conjΛ _).le).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, show conjΛ x - conjΛ y =
      conjΛ (x - y) by ext K; simp [conjΛ_apply]]
    exact (norm_conjΛ _).le).continuous

/-- Derivatives of real-valued functions are real. -/
lemma conjΛ_fderiv {φ : V n → Λ n} (hφ : ∀ y, conjΛ (φ y) = φ y) (y v : V n) :
    conjΛ (fderiv ℝ φ y v) = fderiv ℝ φ y v := by
  have h : (conjΛCLE (n := n) : Λ n → Λ n) ∘ φ = φ := funext fun y => hφ y
  have := conjΛCLE.comp_fderiv (f := φ) (x := y)
  rw [h] at this
  change conjΛCLE (fderiv ℝ φ y v) = _
  exact (congrArg (fun L : V n →L[ℝ] Λ n => L v) this).symm

/-- `B` preserves real-valued Schwartz functions. -/
lemma conjΛ_B {φ : 𝓢(V n, Λ n)} (hφ : ∀ y, conjΛ (φ y) = φ y) (y : V n) :
    conjΛ (B n φ y) = B n φ y := by
  rw [B_apply, conjΛ_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjΛ_add, conjΛ_smul, Complex.conj_ofReal, ← isRealOp_cPlus, hφ, ← isRealOp_cMinus,
    conjΛ_fderiv hφ]

/-! ### `P_k`, `X_k` -/

lemma starH_oscBasis (p : (Fin n → ℕ) × Finset (Fin n)) : starH (oscBasis n p) = oscBasis n p := by
  rw [coe_oscBasis]
  exact starH_toLp (conjΛ_hermiteVec p.1 p.2)

lemma inner_oscBasis_starH (p : (Fin n → ℕ) × Finset (Fin n)) (ξ : ℋ n) :
    ⟪oscBasis n p, starH ξ⟫_ℂ = conj ⟪oscBasis n p, ξ⟫_ℂ := by
  rw [← inner_starH, starH_oscBasis]

lemma starH_P (k : ℕ) (ξ : ℋ n) : starH (P n k (starH ξ)) = P n k ξ := by
  rw [P_apply, P_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [starH.map_smulₛₗ, inner_oscBasis_starH, starH_oscBasis, Complex.conj_conj]

lemma starH_BE (k : ℕ) (ξ : ℋ n) : starH (BE n k (starH ξ)) = BE n k ξ := by
  simp only [BE, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [starH.map_smulₛₗ, inner_oscBasis_starH, Complex.conj_conj,
    starH_toLp (conjΛ_B (conjΛ_hermiteVec p.1 p.2))]

lemma starH_X (k : ℕ) (ξ : ℋ n) : starH (X n k (starH ξ)) = X n k ξ := by
  rw [X, smul_apply, starH.map_smulₛₗ, Complex.conj_ofReal, starH_BE,
    smul_apply]

lemma starH_block (f : ℝ → ℂ) (k : ℕ) (ξ : ℋ n) :
    starH (block n f k (starH ξ)) = block n (fun t => conj (f t)) k ξ := by
  rw [block, block, add_apply, add_apply,
    smul_apply, smul_apply, map_add, starH.map_smulₛₗ,
    starH.map_smulₛₗ, starH_P, starH_X, smul_apply,
    smul_apply]
  congr 2 <;> simp [evenPart, oddPart, map_add, map_sub, map_div₀, map_ofNat]

/-- **`K f(B) K = f̄(B)`** for `f ∈ C₀(ℝ, ℂ)`. -/
theorem starH_oscCalc (f : C₀(ℝ, ℂ)) (ξ : ℋ n) :
    starH (oscCalc n f (starH ξ)) = oscCalc n (star f) ξ := by
  have h1 : HasSum (fun k => starH (block n f k (starH ξ))) (starH (oscCalc n f (starH ξ))) :=
    (((hasSum_block f).mapL (ContinuousLinearMap.apply ℂ _ (starH ξ))).map
      starH.toAddMonoidHom continuous_starH)
  have h2 : HasSum (fun k => block n (star f) k ξ) (oscCalc n (star f) ξ) :=
    (hasSum_block (star f)).mapL (ContinuousLinearMap.apply ℂ _ ξ)
  refine h1.unique ?_
  convert h2 using 1
  funext k
  rw [starH_block]
  rfl

end IndexTheory.Real.Oscillator
