/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import IndexTheory.Analysis.ExteriorAlgebra
public import IndexTheory.Analysis.Hermite

/-!
# The harmonic oscillator on forms and its functional calculus

Vault: `definitions/harmonic_oscillator_operator.md`, `statements/harmonic_oscillator_spectrum.md`
(items 1–4), `definitions/oscillator_functional_calculus.md`,
`statements/oscillator_functional_calculus_properties.md` (items 1–4); plain (complex) versions.

## Model

* `ℋ n := Lp (Λ n) 2 volume` is `L²(ℝⁿ, Λ_n)`, graded by the pointwise grading
  `gradingH n = γ_Λ ∘ ·` (`ContinuousLinearMap.compLpL`).
* `B n : 𝓢(ℝⁿ, Λ n) →L[ℂ] 𝓢(ℝⁿ, Λ n)` is `B = ∑ⱼ (y_j c₊(e_j) + c₋(e_j) ∂_j)` (`B_apply`).
* `hermiteVec α v = h_α ⊗ v`; `oscBasis n : HilbertBasis ((Fin n → ℕ) × Finset (Fin n)) ℂ (ℋ n)`
  is the basis `h_α ⊗ e_I`.
* `E n k` is the span of the `h_α ⊗ e_I` with `|α| + |I| = k` (index set `idx n k`), `P n k` the
  orthogonal projection onto it, `BE n k = B ∘ P_k` (a bounded operator, since `E n k` is
  finite-dimensional and consists of Schwartz functions) and `X n k = (2k)^{-1/2} B P_k`.
* `R g` is the unitary `(R g φ)(y) = Λ(g) φ(g⁻¹ y)` on `ℋ n`, `RS g` the same on Schwartz space.
* The functional calculus: `block n f k = f₀(√(2k)) P_k + f₁(√(2k)) X_k P_k` and
  `oscCalcFun n f = ∑' k, block n f k` (sum in operator norm); `oscCalc n` is the resulting
  non-unital ⋆-homomorphism `C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n)`, and
  `f(s⁻¹B) = oscCalcScaled n f s = oscCalcFun n (fun t => f (t / s))`.

## Deviations

* Only the plain (complex) versions: statements about complex conjugation are omitted.
* `n = 0` is not treated separately: `V 0` is a point, `Λ 0 = ℂ`, all sums over `Fin 0` are empty,
  so `B 0 = 0` and the statements specialize to the vault's conventions for `n = 0`.
* `B` acts on Schwartz space only. "`E_k` is `B`-invariant" is stated for Schwartz representatives
  (`B_mem_E`), together with `exists_schwartz_of_mem_E` (every element of `E_k` is a Schwartz
  function); `B|_{E_k}` is represented by the bounded operator `BE n k = B ∘ P_k` on `ℋ n`
  (`BE_toLp`), and "`B|_{E_k}` is self-adjoint and odd with square `2k`" becomes
  `isSelfAdjoint_BE`, `gradingH_mul_BE`, `BE_mul_BE`.
  Likewise in item 4 of the calculus properties, `B f(B) ξ` is formulated with a Schwartz
  representative `ψ` of `f(B) ξ`.
* The calculus is defined for any function `f : ℝ → ℂ` by the vault formula, summed in operator
  norm (`oscCalcFun`); for `f ∈ C₀(ℝ, ℂ)` the vault's pointwise series converges to it
  (`hasSum_oscCalcFun_apply`); for other `f` the `tsum` may be the junk value `0`.
  `f(s⁻¹B)` is `oscCalcScaled n f s := oscCalcFun n (fun t => f (t / s))` (`oscCalcScaled_eq`
  identifies it with `oscCalc n g` for `g = f(·/s) ∈ C₀`), and the grading statement uses
  `oscCalcFun n (fun t => f (-t))` for `(f ∘ neg)(B)` (`gradingH_mul_oscCalc_mul_gradingH'` is the
  version with `g = f ∘ neg ∈ C₀`).
* "`f ↦ f(B)` is a graded ⋆-homomorphism into `𝒦(ℋ_n)`" is stated with plain Mathlib notions:
  a `NonUnitalStarAlgHom` into `ℋ n →L[ℂ] ℋ n`, `IsCompactOperator` of the values, and the grading
  identity `gradingH_mul_oscCalc_mul_gradingH`.
* `sup_{|t| ≥ c} |f t|` is written `⨆ t : {t : ℝ // c ≤ |t|}, ‖f t‖`.
* The invariance of `E_k` under `R(g)` is derived from `R(g)B = BR(g)`, `R(g)` unitary and the
  eigenvalue characterization `mem_E_iff` of `E_k` (instead of the vault's polynomial argument).
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Filter Topology
open scoped InnerProductSpace LineDeriv Laplacian ZeroAtInfty
open Finset hiding sum_apply

namespace IndexTheory.Analysis.Oscillator

open IndexTheory.Analysis.Exterior IndexTheory.Analysis.Hermite

variable {n : ℕ}

/-- `ℋ_n = L²(ℝⁿ, Λ_n)`. -/
abbrev ℋ (n : ℕ) : Type := Lp (Λ n) 2 (volume : Measure (V n))

/-! ### The harmonic oscillator on Schwartz space -/

/-- Multiplication by the coordinate `y_j` on `𝓢(ℝⁿ, Λ_n)`. -/
def coordMul (j : Fin n) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) :=
  smulLeftCLM (Λ n) (fun y : V n => ((y j : ℝ) : ℂ))

/-- The partial derivative `∂_j` on `𝓢(ℝⁿ, Λ_n)`. -/
def partialDeriv (j : Fin n) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(V n, Λ n) (stdVec j)

/-- Pointwise application of a constant operator `T : Λ_n → Λ_n` on `𝓢(ℝⁿ, Λ_n)`. -/
def constOp (T : Λ n →L[ℂ] Λ n) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := postcompCLM T

variable (n) in
/-- Vault `harmonic_oscillator_operator`: the harmonic oscillator
`B = ∑ⱼ (y_j c₊(e_j) + c₋(e_j) ∂_j)` on `𝓢(ℝⁿ, Λ_n)`. -/
def B : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) :=
  ∑ j, (constOp (cPlus n (stdVec j)) * coordMul j + constOp (cMinus n (stdVec j)) * partialDeriv j)

theorem hasTemperateGrowth_coordC (j : Fin n) :
    (fun y : V n => ((y j : ℝ) : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_coord j

theorem coordMul_apply (j : Fin n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    coordMul j φ y = ((y j : ℝ) : ℂ) • φ y :=
  smulLeftCLM_apply_apply (hasTemperateGrowth_coordC j) φ y

theorem partialDeriv_apply (j : Fin n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    partialDeriv j φ y = fderiv ℝ φ y (stdVec j) :=
  lineDerivOp_apply_eq_fderiv _ _ _

theorem constOp_apply (T : Λ n →L[ℂ] Λ n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    constOp T φ y = T (φ y) := rfl

/-- The vault formula `(Bφ)(y) = ∑ⱼ (y_j c₊(e_j) φ(y) + c₋(e_j) ∂_jφ(y))`. -/
theorem B_apply (φ : 𝓢(V n, Λ n)) (y : V n) :
    B n φ y = ∑ j, (((y j : ℝ) : ℂ) • cPlus n (stdVec j) (φ y) +
      cMinus n (stdVec j) (fderiv ℝ φ y (stdVec j))) := by
  simp only [B, sum_apply, add_apply, mul_apply_eq_comp, constOp_apply, coordMul_apply,
    partialDeriv_apply, map_smul]

/-! ### Commutation relations on Schwartz space -/

theorem constOp_mul (S T : Λ n →L[ℂ] Λ n) : constOp (S * T) = constOp S * constOp T := rfl

theorem constOp_add (S T : Λ n →L[ℂ] Λ n) : constOp (S + T) = constOp S + constOp T := by
  ext φ y; simp [constOp_apply]

theorem constOp_sub (S T : Λ n →L[ℂ] Λ n) : constOp (S - T) = constOp S - constOp T := by
  ext φ y; simp [constOp_apply]

theorem constOp_neg (T : Λ n →L[ℂ] Λ n) : constOp (-T) = -constOp T := by
  ext φ y; simp [constOp_apply]

theorem constOp_smul (c : ℂ) (T : Λ n →L[ℂ] Λ n) : constOp (c • T) = c • constOp T := by
  ext φ y; simp [constOp_apply]

theorem constOp_zero : constOp (0 : Λ n →L[ℂ] Λ n) = 0 := by
  ext φ y; simp [constOp_apply]

theorem constOp_one : constOp (1 : Λ n →L[ℂ] Λ n) = 1 := by
  ext φ y; simp [constOp_apply]

theorem constOp_sum {ι : Type*} (s : Finset ι) (T : ι → Λ n →L[ℂ] Λ n) :
    constOp (∑ i ∈ s, T i) = ∑ i ∈ s, constOp (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constOp_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, constOp_add, ih]

theorem constOp_mul_coordMul (T : Λ n →L[ℂ] Λ n) (j : Fin n) :
    constOp T * coordMul j = coordMul j * constOp T := by
  ext φ y; simp [constOp_apply, coordMul_apply]

theorem hasFDerivAt_constOp (T : Λ n →L[ℂ] Λ n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    HasFDerivAt (constOp T φ) ((T.restrictScalars ℝ).comp (fderiv ℝ φ y)) y :=
  (T.restrictScalars ℝ).hasFDerivAt.comp y (φ.hasFDerivAt y)

theorem constOp_mul_partialDeriv (T : Λ n →L[ℂ] Λ n) (j : Fin n) :
    constOp T * partialDeriv j = partialDeriv j * constOp T := by
  ext φ y
  simp only [mul_apply_eq_comp, constOp_apply, partialDeriv_apply,
    (hasFDerivAt_constOp T φ y).fderiv]
  rfl

theorem coordMul_comm (j k : Fin n) : coordMul j * coordMul k = coordMul k * coordMul j := by
  ext φ y; simp only [mul_apply_eq_comp, coordMul_apply, smul_smul, mul_comm]

theorem stdVec_apply (j k : Fin n) : (stdVec k : V n) j = if j = k then 1 else 0 := by
  simp [stdVec, PiLp.single_apply]

theorem hasFDerivAt_coordMul (j : Fin n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    HasFDerivAt (coordMul j φ) (((y j : ℝ) : ℂ) • fderiv ℝ φ y +
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : V n →L[ℝ] ℝ))).smulRight (φ y)) y := by
  have hc : HasFDerivAt (fun x : V n => ((x j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : V n →L[ℝ] ℝ)) y :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : V n →L[ℝ] ℝ)).hasFDerivAt
  have := hc.smul (φ.hasFDerivAt y)
  have hfun : (coordMul j φ : V n → Λ n) = fun x => ((x j : ℝ) : ℂ) • φ x :=
    funext (coordMul_apply j φ)
  rwa [hfun]

/-- The product rule `∂_k (y_j φ) = y_j ∂_k φ + δ_{jk} φ`. -/
theorem partialDeriv_mul_coordMul (j k : Fin n) :
    partialDeriv k * coordMul j = coordMul j * partialDeriv k + if j = k then 1 else 0 := by
  ext φ y
  simp only [mul_apply_eq_comp, add_apply, partialDeriv_apply,
    (hasFDerivAt_coordMul j φ y).fderiv, coordMul_apply]
  split_ifs with h
  · subst h; simp [stdVec_apply]
  · simp [stdVec_apply, h]

theorem partialDeriv_comm (j k : Fin n) :
    partialDeriv j * partialDeriv k = partialDeriv k * partialDeriv j := by
  ext φ y
  have key : ∀ a b : Fin n, (partialDeriv a * partialDeriv b) φ y =
      fderiv ℝ (fderiv ℝ φ) y (stdVec a) (stdVec b) := by
    intro a b
    have h1 : ⇑(partialDeriv b φ) = fun x => fderiv ℝ φ x (stdVec b) :=
      funext (partialDeriv_apply b φ)
    have hd : HasFDerivAt (fun x => fderiv ℝ φ x (stdVec b))
        ((ContinuousLinearMap.apply ℝ (Λ n) (stdVec b)).comp (fderiv ℝ (fderiv ℝ φ) y)) y :=
      (ContinuousLinearMap.apply ℝ (Λ n) (stdVec b)).hasFDerivAt.comp y
        (((φ.smooth ⊤).fderiv_right (m := 1) (by norm_num)).differentiable
          (by norm_num) y).hasFDerivAt
    rw [mul_apply_eq_comp, partialDeriv_apply, h1, hd.fderiv]
    rfl
  have hs : IsSymmSndFDerivAt ℝ (⇑φ) y :=
    ((φ.smooth ⊤).contDiffAt).isSymmSndFDerivAt (by simp)
  rw [key, key, hs]

theorem stdVec_eq_basisFun (j : Fin n) : stdVec j = EuclideanSpace.basisFun (Fin n) ℝ j := by
  rw [EuclideanSpace.basisFun_apply]; rfl

/-- `Δ = ∑ⱼ ∂_j²`. -/
theorem laplacian_eq_sum_partialDeriv (φ : 𝓢(V n, Λ n)) :
    Δ φ = ∑ j, (partialDeriv j * partialDeriv j) φ := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [mul_apply_eq_comp, partialDeriv, LineDeriv.lineDerivOpCLM_apply, stdVec_eq_basisFun]

/-- The multiplication operator by `|y|²` on `𝓢(ℝⁿ, Λ_n)`. -/
def normSqMul (n : ℕ) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) :=
  smulLeftCLM (Λ n) (fun y : V n => ((‖y‖ ^ 2 : ℝ) : ℂ))

/-- `|y|² = ∑ⱼ y_j²`. -/
theorem normSqMul_eq_sum : normSqMul n = ∑ j, coordMul j * coordMul j := by
  ext φ y : 2
  rw [normSqMul, smulLeftCLM_apply_apply hasTemperateGrowth_norm_sq_complex, sum_apply,
    sum_apply]
  simp only [mul_apply_eq_comp, coordMul_apply, smul_smul, ← sum_smul]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]; push_cast; simp [sq]

/-- `2 ∑_{jk} a_{jk} m_{jk} = ∑_{jk} (a_{jk} + a_{kj}) m_{jk}` for symmetric `m`. -/
theorem sum_sum_symm {R : Type*} [Ring R] (a m : Fin n → Fin n → R)
    (hm : ∀ j k, m j k = m k j) :
    ∑ j, ∑ k, a j k * m j k + ∑ j, ∑ k, a j k * m j k = ∑ j, ∑ k, (a j k + a k j) * m j k := by
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← sum_add_distrib, add_mul, hm]

/-- The pointwise grading `γ_Λ` on `𝓢(ℝⁿ, Λ_n)`. -/
def gradingS (n : ℕ) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := constOp (grading n)

/-- The (pointwise) grading of `ℋ_n`, `(γ ξ)(y) = γ_Λ (ξ y)`. -/
def gradingH (n : ℕ) : ℋ n →L[ℂ] ℋ n := (grading n).compLpL 2 volume

/-! ### Item 1 of `harmonic_oscillator_spectrum` -/

/-- Vault `harmonic_oscillator_spectrum`, item 1: `B` anticommutes with the grading. -/
theorem B_mul_gradingS : B n * gradingS n = -(gradingS n * B n) := by
  have hC : ∀ v, constOp (cPlus n v) * gradingS n = -(gradingS n * constOp (cPlus n v)) :=
    fun v => by rw [gradingS, ← constOp_mul, ← constOp_mul, grading_mul_cPlus, constOp_neg, neg_neg]
  have hD : ∀ v, constOp (cMinus n v) * gradingS n = -(gradingS n * constOp (cMinus n v)) :=
    fun v => by
      rw [gradingS, ← constOp_mul, ← constOp_mul, grading_mul_cMinus, constOp_neg, neg_neg]
  simp only [B, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set c := constOp (cPlus n (stdVec j))
  set d := constOp (cMinus n (stdVec j))
  set γ := gradingS n
  have hM : coordMul j * γ = γ * coordMul j := (constOp_mul_coordMul _ j).symm
  have hQ : partialDeriv j * γ = γ * partialDeriv j := (constOp_mul_partialDeriv _ j).symm
  calc (c * coordMul j + d * partialDeriv j) * γ
      = c * (coordMul j * γ) + d * (partialDeriv j * γ) := by noncomm_ring
    _ = (c * γ) * coordMul j + (d * γ) * partialDeriv j := by rw [hM, hQ]; noncomm_ring
    _ = -(γ * (c * coordMul j + d * partialDeriv j)) := by rw [hC, hD]; noncomm_ring

/-- The inner product of `Λ_n` as a real bilinear map. -/
def innerBilin (n : ℕ) : Λ n →L[ℝ] Λ n →L[ℝ] ℂ :=
  (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := Λ n)).toContinuousLinearMap

theorem innerBilin_apply (u v : Λ n) : innerBilin n u v = ⟪u, v⟫_ℂ := rfl

theorem inner_toLp_toLp (φ ψ : 𝓢(V n, Λ n)) :
    ⟪φ.toLp 2, ψ.toLp 2⟫_ℂ = ∫ y, ⟪φ y, ψ y⟫_ℂ :=
  SchwartzMap.inner_toL2_toL2_eq _ _ volume

/-- Integration by parts: `c₋(e_j) ∂_j` is symmetric if `T* = -T`. -/
theorem inner_constOp_partialDeriv (T : Λ n →L[ℂ] Λ n) (hT : star T = -T) (j : Fin n)
    (φ ψ : 𝓢(V n, Λ n)) :
    ⟪(constOp T (partialDeriv j φ)).toLp 2, ψ.toLp 2⟫_ℂ =
      ⟪φ.toLp 2, (constOp T (partialDeriv j ψ)).toLp 2⟫_ℂ := by
  rw [inner_toLp_toLp, inner_toLp_toLp]
  have h1 : ∀ y, ⟪constOp T (partialDeriv j φ) y, ψ y⟫_ℂ =
      -innerBilin n (∂_{stdVec j} φ y) (constOp T ψ y) := by
    intro y
    rw [constOp_apply, innerBilin_apply, constOp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hT, neg_apply, inner_neg_right]
    rfl
  have h2 : ∀ y, ⟪φ y, constOp T (partialDeriv j ψ) y⟫_ℂ =
      innerBilin n (φ y) (∂_{stdVec j} (constOp T ψ) y) := by
    intro y
    rw [← mul_apply_eq_comp, constOp_mul_partialDeriv]
    rfl
  simp_rw [h1, h2]
  rw [integral_neg, integral_bilinear_lineDerivOp_right_eq_neg_left]

/-- `y_j c₊(e_j)` is symmetric. -/
theorem inner_constOp_coordMul (T : Λ n →L[ℂ] Λ n) (hT : star T = T) (j : Fin n)
    (φ ψ : 𝓢(V n, Λ n)) :
    ⟪(constOp T (coordMul j φ)).toLp 2, ψ.toLp 2⟫_ℂ =
      ⟪φ.toLp 2, (constOp T (coordMul j ψ)).toLp 2⟫_ℂ := by
  rw [inner_toLp_toLp, inner_toLp_toLp]
  congr 1; ext y
  rw [constOp_apply, constOp_apply, coordMul_apply, coordMul_apply, map_smul, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hT]

/-- Vault `harmonic_oscillator_spectrum`, item 1: `B` is symmetric for the `L²` inner product. -/
theorem inner_B_toLp (φ ψ : 𝓢(V n, Λ n)) :
    ⟪(B n φ).toLp 2, ψ.toLp 2⟫_ℂ = ⟪φ.toLp 2, (B n ψ).toLp 2⟫_ℂ := by
  have hT : ∀ χ : 𝓢(V n, Λ n), χ.toLp 2 = toLpCLM ℂ (Λ n) 2 (volume : Measure (V n)) χ :=
    fun _ => rfl
  rw [hT, hT, hT, hT, B, sum_apply, sum_apply, map_sum, map_sum, sum_inner, inner_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [add_apply, mul_apply_eq_comp, map_add, inner_add_left, inner_add_right]
  simp only [← hT]
  rw [inner_constOp_coordMul _ (star_cPlus _), inner_constOp_partialDeriv _ (star_cMinus _)]

/-- `B² = -∑ⱼ ∂_j² + |y|² + 2N - n` on `𝓢(ℝⁿ, Λ_n)`, as an identity of operators. -/
theorem B_mul_B : B n * B n = -(∑ j, partialDeriv j * partialDeriv j) + normSqMul n +
    constOp ((2 : ℂ) • degree n - (n : ℂ) • 1) := by
  set C : Fin n → 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := fun j => constOp (cPlus n (stdVec j))
    with hCdef
  set D : Fin n → 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := fun j => constOp (cMinus n (stdVec j))
    with hDdef
  set M : Fin n → 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := fun j => coordMul j with hMdef
  set Q : Fin n → 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) := fun j => partialDeriv j with hQdef
  have hMC : ∀ j k, M j * C k = C k * M j := fun j k => (constOp_mul_coordMul _ _).symm
  have hMD : ∀ j k, M j * D k = D k * M j := fun j k => (constOp_mul_coordMul _ _).symm
  have hQC : ∀ j k, Q j * C k = C k * Q j := fun j k => (constOp_mul_partialDeriv _ _).symm
  have hQD : ∀ j k, Q j * D k = D k * Q j := fun j k => (constOp_mul_partialDeriv _ _).symm
  have hQM : ∀ j k, Q j * M k = M k * Q j + if k = j then 1 else 0 := fun j k =>
    partialDeriv_mul_coordMul k j
  have hB : B n = ∑ j, (C j * M j + D j * Q j) := rfl
  have hterm : ∀ j k, (C j * M j + D j * Q j) * (C k * M k + D k * Q k) =
      (C j * C k) * (M j * M k) + (D j * D k) * (Q j * Q k) +
      ((C j * D k) * (M j * Q k) + (D j * C k) * (M k * Q j)) +
      if k = j then D j * C k else 0 := by
    intro j k
    calc _ = C j * (M j * C k) * M k + C j * (M j * D k) * Q k + D j * (Q j * C k) * M k +
          D j * (Q j * D k) * Q k := by noncomm_ring
      _ = (C j * C k) * (M j * M k) + (C j * D k) * (M j * Q k) + (D j * C k) * (Q j * M k) +
          (D j * D k) * (Q j * Q k) := by rw [hMC, hMD, hQC, hQD]; noncomm_ring
      _ = _ := by rw [hQM]; split_ifs <;> noncomm_ring
  have hcancel : ∀ x y : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n), x + x = (2 : ℂ) • y → x = y := by
    intro x y h
    rw [← two_smul ℂ x] at h
    exact smul_right_injective _ two_ne_zero h
  -- the `|y|²` term
  have hS1 : ∑ j, ∑ k, (C j * C k) * (M j * M k) = normSqMul n := by
    have h2 := sum_sum_symm (fun j k => C j * C k) (fun j k => M j * M k) coordMul_comm
    have hcc : ∀ j k, C j * C k + C k * C j = if j = k then (2 : ℂ) • 1 else 0 := by
      intro j k
      simp only [hCdef, ← constOp_mul, ← constOp_add, cPlus_anticomm, real_inner_stdVec]
      split_ifs <;> simp [constOp_smul, constOp_one, constOp_zero]
    simp only [hcc, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, smul_mul_assoc, one_mul,
      ← smul_sum] at h2
    rw [hcancel _ _ h2, normSqMul_eq_sum]
  -- the Laplacian term
  have hS4 : ∑ j, ∑ k, (D j * D k) * (Q j * Q k) = -∑ j, Q j * Q j := by
    have h2 := sum_sum_symm (fun j k => D j * D k) (fun j k => Q j * Q k) partialDeriv_comm
    have hdd : ∀ j k, D j * D k + D k * D j = if j = k then (-2 : ℂ) • 1 else 0 := by
      intro j k
      simp only [hDdef, ← constOp_mul, ← constOp_add, cMinus_anticomm, real_inner_stdVec]
      split_ifs <;> simp [constOp_smul, constOp_one, constOp_zero, constOp_neg]
    simp only [hdd, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, smul_mul_assoc, one_mul,
      ← smul_sum] at h2
    refine hcancel _ _ (h2.trans ?_)
    rw [smul_neg, neg_smul]
  -- the mixed terms cancel
  have hS23 : ∑ j, ∑ k, (C j * D k) * (M j * Q k) + ∑ j, ∑ k, (D j * C k) * (M k * Q j) = 0 := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← sum_add_distrib, ← add_mul]
    refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    simp only [hCdef, hDdef, ← constOp_mul, ← constOp_add, cPlus_cMinus_anticomm, constOp_zero,
      zero_mul]
  -- the zeroth order term
  have hS5 : ∑ j, ∑ k, (if k = j then D j * C k else 0) =
      constOp ((2 : ℂ) • degree n - (n : ℂ) • 1) := by
    simp only [sum_ite_eq', mem_univ, ite_true, hCdef, hDdef, ← constOp_mul, ← constOp_sum,
      sum_cMinus_mul_cPlus]
  rw [hB, Finset.sum_mul_sum]
  simp only [hterm, sum_add_distrib]
  rw [hS1, hS4, hS23, hS5, hQdef]
  abel

/-- Vault `harmonic_oscillator_spectrum`, item 1: `B² = -Δ + |y|² + 2N - n` on `𝓢(ℝⁿ, Λ_n)`. -/
theorem B_B (φ : 𝓢(V n, Λ n)) : B n (B n φ) =
    -Δ φ + normSqMul n φ + constOp ((2 : ℂ) • degree n - (n : ℂ) • 1) φ := by
  rw [laplacian_eq_sum_partialDeriv, ← sum_apply, ← mul_apply_eq_comp, B_mul_B]
  simp only [add_apply, neg_apply]

/-! ### Pointwise operators on `ℋ_n` -/

/-- A constant operator applied pointwise to a Schwartz function commutes with `toLp`. -/
theorem compLpL_toLp (T : Λ n →L[ℂ] Λ n) (φ : 𝓢(V n, Λ n)) :
    T.compLpL 2 volume (φ.toLp 2) = (constOp T φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := volume) (φ.toLp 2),
    φ.coeFn_toLp two_ne_zero volume,
    (constOp T φ).coeFn_toLp two_ne_zero volume] with y h1 h2 h3
  rw [h1, h2, h3, constOp_apply]

theorem compLpL_mul (S T : Λ n →L[ℂ] Λ n) :
    (S * T).compLpL 2 (volume : Measure (V n)) = S.compLpL 2 volume * T.compLpL 2 volume := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [(S * T).coeFn_compLpL (p := 2) (μ := volume) ξ,
    S.coeFn_compLpL (p := 2) (μ := volume) (T.compLpL 2 volume ξ),
    T.coeFn_compLpL (p := 2) (μ := volume) ξ] with y h1 h2 h3
  rw [mul_apply_eq_comp, h1, h2, h3, mul_apply_eq_comp]

theorem compLpL_one : (1 : Λ n →L[ℂ] Λ n).compLpL 2 (volume : Measure (V n)) = 1 := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [(1 : Λ n →L[ℂ] Λ n).coeFn_compLpL (p := 2) (μ := volume) ξ] with y h1
  rw [h1, one_apply_eq_self, one_apply_eq_self]

theorem inner_compLpL (T : Λ n →L[ℂ] Λ n) (ξ η : ℋ n) :
    ⟪T.compLpL 2 volume ξ, η⟫_ℂ = ⟪ξ, (star T).compLpL 2 volume η⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := volume) ξ,
    (star T).coeFn_compLpL (p := 2) (μ := volume) η] with y h1 h2
  rw [h1, h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem star_compLpL (T : Λ n →L[ℂ] Λ n) :
    star (T.compLpL 2 (volume : Measure (V n))) = (star T).compLpL 2 volume := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [inner_compLpL, star_star]

/-- The grading of `ℋ_n` is a self-adjoint involution. -/
theorem gradingH_mul_self : gradingH n * gradingH n = 1 := by
  rw [gradingH, ← compLpL_mul, grading_mul_self, compLpL_one]

theorem isSelfAdjoint_gradingH : IsSelfAdjoint (gradingH n) := by
  rw [IsSelfAdjoint, gradingH, star_compLpL, grading_isSelfAdjoint.star_eq]

theorem gradingH_toLp (φ : 𝓢(V n, Λ n)) :
    gradingH n (φ.toLp 2) = (gradingS n φ).toLp 2 :=
  compLpL_toLp _ _

theorem gradingH_mem_unitary : gradingH n ∈ unitary (ℋ n →L[ℂ] ℋ n) := by
  rw [Unitary.mem_iff, isSelfAdjoint_gradingH.star_eq, gradingH_mul_self]; simp

/-! ### Postcomposition and derivatives -/

section Postcomp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

theorem lineDerivOp_postcompCLM (L : F →L[ℂ] G) (v : V n) (f : 𝓢(V n, F)) :
    ∂_{v} (postcompCLM L f) = postcompCLM L (∂_{v} f) := by
  ext1 y
  have h : HasFDerivAt (postcompCLM L f) ((L.restrictScalars ℝ).comp (fderiv ℝ f y)) y :=
    (L.restrictScalars ℝ).hasFDerivAt.comp y (f.hasFDerivAt y)
  rw [lineDerivOp_apply_eq_fderiv, postcompCLM_apply, lineDerivOp_apply_eq_fderiv, h.fderiv]
  rfl

theorem laplacian_postcompCLM (L : F →L[ℂ] G) (f : 𝓢(V n, F)) :
    Δ (postcompCLM L f) = postcompCLM L (Δ f) := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
    laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ), map_sum]
  simp only [lineDerivOp_postcompCLM]

theorem smulLeftCLM_postcompCLM (L : F →L[ℂ] G) {g : V n → ℂ} (hg : g.HasTemperateGrowth)
    (f : 𝓢(V n, F)) :
    smulLeftCLM G g (postcompCLM L f) = postcompCLM L (smulLeftCLM F g f) := by
  ext1 y
  simp [smulLeftCLM_apply_apply hg]

end Postcomp

/-! ### The orthonormal basis `h_α ⊗ e_I` (item 2) -/

/-- `h_α ⊗ v`, `y ↦ h_α(y) v`. -/
def hermiteVec (α : Fin n → ℕ) (v : Λ n) : 𝓢(V n, Λ n) :=
  postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) (hermite α)

theorem hermiteVec_apply (α : Fin n → ℕ) (v : Λ n) (y : V n) :
    hermiteVec α v y = hermite α y • v := rfl

/-- The `L²`-class of `h_α ⊗ e_I`, indexed by `p = (α, I)`. -/
def hermiteVecLp (n : ℕ) (p : (Fin n → ℕ) × Finset (Fin n)) : ℋ n :=
  (hermiteVec p.1 (basisVec p.2)).toLp 2

theorem inner_hermiteVec_toLp (α : Fin n → ℕ) (v : Λ n) (ξ : ℋ n) :
    ⟪(hermiteVec α v).toLp 2, ξ⟫_ℂ = ∫ y, (starRingEnd ℂ) (hermite α y) * ⟪v, ξ y⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hermiteVec α v).coeFn_toLp two_ne_zero volume] with y hy
  rw [hy, hermiteVec_apply, inner_smul_left]

theorem inner_hermiteVecLp (p q : (Fin n → ℕ) × Finset (Fin n)) :
    ⟪hermiteVecLp n p, hermiteVecLp n q⟫_ℂ =
      ⟪hermiteLp p.1, hermiteLp q.1⟫_ℂ * ⟪basisVec p.2, basisVec q.2⟫_ℂ := by
  rw [hermiteVecLp, hermiteVecLp, SchwartzMap.inner_toL2_toL2_eq _ _ volume, hermiteLp, hermiteLp,
    SchwartzMap.inner_toL2_toL2_eq _ _ volume, ← integral_mul_const]
  congr 1; ext y
  rw [hermiteVec_apply, hermiteVec_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

theorem inner_basisVec (I J : Finset (Fin n)) :
    ⟪basisVec I, basisVec J⟫_ℂ = if I = J then 1 else 0 := by
  classical
  rw [basisVec, basisVec]
  exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single I J

theorem orthonormal_hermiteVecLp : Orthonormal ℂ (hermiteVecLp n) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_hermiteVecLp, orthonormal_iff_ite.mp orthonormal_hermiteLp, inner_basisVec]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

/-- The `K`-th coordinate of `ξ ∈ ℋ_n`, an element of `L²(ℝⁿ)`. -/
def coordLp (K : Finset (Fin n)) (ξ : ℋ n) : Lp ℂ 2 (volume : Measure (V n)) :=
  (EuclideanSpace.proj K : Λ n →L[ℂ] ℂ).compLpL 2 volume ξ

theorem inner_hermiteLp_coordLp (α : Fin n → ℕ) (K : Finset (Fin n)) (ξ : ℋ n) :
    ⟪hermiteLp α, coordLp K ξ⟫_ℂ = ⟪(hermiteVec α (basisVec K)).toLp 2, ξ⟫_ℂ := by
  rw [inner_hermiteVec_toLp, hermiteLp, inner_toLp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(EuclideanSpace.proj K : Λ n →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := volume) ξ]
    with y hy
  rw [coordLp, hy, ← apply_eq_inner]
  rfl

theorem orthogonal_span_hermiteVecLp_eq_bot :
    (Submodule.span ℂ (Set.range (hermiteVecLp n)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  have hK : ∀ K, coordLp K ξ = 0 := by
    intro K
    have hmem : coordLp K ξ ∈ (Submodule.span ℂ (Set.range (hermiteLp (n := n))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨α, rfl⟩ := hx
        rw [inner_hermiteLp_coordLp]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (s := Set.range (hermiteVecLp n)) ⟨(α, K), rfl⟩) hξ
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [orthogonal_span_hermiteLp_eq_bot] at hmem
    exact (Submodule.mem_bot ℂ).1 hmem
  have hae : ∀ K, ∀ᵐ y ∂(volume : Measure (V n)), ξ y K = 0 := by
    intro K
    filter_upwards [(EuclideanSpace.proj K : Λ n →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := volume) ξ,
      Lp.eq_zero_iff_ae_eq_zero.1 (hK K)] with y h1 h2
    simpa using h1.symm.trans h2
  have hae' : ∀ᵐ y ∂(volume : Measure (V n)), ∀ K, ξ y K = 0 := ae_all_iff.2 hae
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [hae'] with y hy
  ext K
  simp [hy K]

variable (n) in
/-- Vault `harmonic_oscillator_spectrum`, item 2: the functions `h_α ⊗ e_I` form an orthonormal
basis of `ℋ_n`. -/
def oscBasis : HilbertBasis ((Fin n → ℕ) × Finset (Fin n)) ℂ (ℋ n) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteVecLp orthogonal_span_hermiteVecLp_eq_bot

@[simp]
theorem coe_oscBasis : ⇑(oscBasis n) = hermiteVecLp n :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The degree `|α| + |I|` of the index `(α, I)`. -/
def deg (p : (Fin n → ℕ) × Finset (Fin n)) : ℕ := ∑ j, p.1 j + #p.2

/-- Vault `harmonic_oscillator_spectrum`, item 2: `B²(h_α ⊗ e_I) = 2(|α| + |I|) (h_α ⊗ e_I)`. -/
theorem B_B_hermiteVec (α : Fin n → ℕ) (I : Finset (Fin n)) :
    B n (B n (hermiteVec α (basisVec I))) =
      ((2 * deg (α, I) : ℕ) : ℂ) • hermiteVec α (basisVec I) := by
  rw [B_B]
  have h1 : -Δ (hermiteVec α (basisVec I)) + normSqMul n (hermiteVec α (basisVec I)) =
      ((2 * ∑ j, α j + n : ℕ) : ℂ) • hermiteVec α (basisVec I) := by
    rw [hermiteVec, laplacian_postcompCLM, normSqMul,
      smulLeftCLM_postcompCLM _ hasTemperateGrowth_norm_sq_complex, ← map_neg, ← map_add,
      laplacian_hermite, map_smul]
  have h2 : constOp ((2 : ℂ) • degree n - (n : ℂ) • 1) (hermiteVec α (basisVec I)) =
      (2 * (#I : ℂ) - n) • hermiteVec α (basisVec I) := by
    ext1 y
    simp only [constOp_apply, hermiteVec_apply, map_smul, sub_apply, smul_apply,
      degree_basisVec, one_apply_eq_self]
    module
  rw [h1, h2, ← add_smul]
  congr 1
  simp only [deg]
  push_cast
  ring

/-! ### The subspaces `E_k` (item 3) -/

variable (n) in
/-- The (finite) set of indices `(α, I)` with `|α| + |I| = k`. -/
def idx (k : ℕ) : Finset ((Fin n → ℕ) × Finset (Fin n)) :=
  ((Fintype.piFinset fun _ => range (k + 1)) ×ˢ univ).filter fun p => deg p = k

theorem mem_idx {k : ℕ} {p : (Fin n → ℕ) × Finset (Fin n)} : p ∈ idx n k ↔ deg p = k := by
  simp only [idx, mem_filter, mem_product, Fintype.mem_piFinset, mem_range, mem_univ, and_true]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  have : p.1 j ≤ ∑ i, p.1 i := single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
  simp only [deg] at h
  omega

variable (n) in
/-- `E_k`: the span of the `h_α ⊗ e_I` with `|α| + |I| = k`. -/
def E (k : ℕ) : Submodule ℂ (ℋ n) :=
  Submodule.span ℂ (oscBasis n '' (idx n k : Set ((Fin n → ℕ) × Finset (Fin n))))

/-- Vault `harmonic_oscillator_spectrum`, item 3: `E_k` is finite-dimensional. -/
instance finiteDimensional_E (k : ℕ) : FiniteDimensional ℂ (E n k) :=
  FiniteDimensional.span_of_finite ℂ ((idx n k).finite_toSet.image _)

theorem oscBasis_mem_E (p : (Fin n → ℕ) × Finset (Fin n)) : oscBasis n p ∈ E n (deg p) :=
  Submodule.subset_span ⟨p, mem_idx.2 rfl, rfl⟩

/-- The `L²`-class of a Schwartz function, as a continuous linear map. -/
abbrev toL2 (n : ℕ) : 𝓢(V n, Λ n) →L[ℂ] ℋ n := toLpCLM ℂ (Λ n) 2 (volume : Measure (V n))

theorem toL2_apply (φ : 𝓢(V n, Λ n)) : toL2 n φ = φ.toLp 2 := rfl

theorem toL2_injective : Function.Injective (toL2 n) :=
  injective_toLp (E := V n) (F := Λ n) two_ne_zero volume

variable (n) in
/-- The span `W_k ⊆ 𝓢(ℝⁿ, Λ_n)` of the `h_α ⊗ e_I` with `|α| + |I| = k`. -/
def W (k : ℕ) : Submodule ℂ 𝓢(V n, Λ n) :=
  Submodule.span ℂ ((fun p => hermiteVec p.1 (basisVec p.2)) ''
    (idx n k : Set ((Fin n → ℕ) × Finset (Fin n))))

theorem E_eq_map_W (k : ℕ) : E n k = (W n k).map (toL2 n).toLinearMap := by
  rw [W, Submodule.map_span, E, coe_oscBasis, ← Set.image_comp]
  rfl

theorem B_B_of_mem_W {k : ℕ} {φ : 𝓢(V n, Λ n)} (hφ : φ ∈ W n k) :
    B n (B n φ) = ((2 * k : ℕ) : ℂ) • φ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    rw [B_B_hermiteVec, mem_idx.1 hp]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_comm]

/-- Vault `harmonic_oscillator_spectrum`, item 3: `ℋ_n` is the orthogonal Hilbert sum of the `E_k`
(orthogonality). -/
theorem orthogonalFamily_E : OrthogonalFamily ℂ (fun k => E n k) fun k => (E n k).subtypeₗᵢ := by
  rw [orthogonalFamily_iff_pairwise]
  intro j k hjk
  refine Submodule.isOrtho_span.2 ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hpq : p ≠ q := by
    rintro rfl; exact hjk ((mem_idx.1 hp).symm.trans (mem_idx.1 hq))
  exact (oscBasis n).orthonormal.inner_eq_zero hpq

/-- The span of the `E_k` is dense. -/
theorem iSup_E_dense : (⨆ k, E n k).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (oscBasis n).dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨p, rfl⟩
  exact Submodule.mem_iSup_of_mem (deg p) (oscBasis_mem_E p)

/-- Vault `harmonic_oscillator_spectrum`, item 3: `ℋ_n` is the orthogonal Hilbert sum of the `E_k`.
-/
theorem isHilbertSum_E : IsHilbertSum ℂ (fun k => E n k) fun k => (E n k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ orthogonalFamily_E iSup_E_dense.ge

/-- Every element of `E_k` is (the class of) a Schwartz function. -/
theorem exists_schwartz_of_mem_E {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) :
    ∃ φ : 𝓢(V n, Λ n), φ.toLp 2 volume = ξ := by
  rw [E_eq_map_W] at hξ
  obtain ⟨φ, -, rfl⟩ := hξ
  exact ⟨φ, rfl⟩

theorem toLp_smul (c : ℂ) (φ : 𝓢(V n, Λ n)) : (c • φ).toLp 2 = c • φ.toLp 2 volume :=
  map_smul (toL2 n) c φ

/-- The eigenvalue characterization of `E_k` among Schwartz functions:
`φ ∈ E_k ↔ B²φ = 2kφ`. -/
theorem mem_E_iff {k : ℕ} (φ : 𝓢(V n, Λ n)) :
    φ.toLp 2 volume ∈ E n k ↔ B n (B n φ) = ((2 * k : ℕ) : ℂ) • φ := by
  classical
  constructor
  · intro h
    rw [E_eq_map_W] at h
    obtain ⟨ψ, hψ, hψφ⟩ := h
    obtain rfl : ψ = φ := toL2_injective hψφ
    exact B_B_of_mem_W hψ
  · intro h
    have hc : ∀ p ∉ idx n k, (oscBasis n).repr (φ.toLp 2) p = 0 := by
      intro p hp
      rw [mem_idx] at hp
      rw [HilbertBasis.repr_apply_apply, coe_oscBasis]
      have h1 : ⟪(B n (B n (hermiteVec p.1 (basisVec p.2)))).toLp 2, φ.toLp 2⟫_ℂ =
          ⟪hermiteVecLp n p, (B n (B n φ)).toLp 2⟫_ℂ := by
        rw [inner_B_toLp, inner_B_toLp]; rfl
      rw [B_B_hermiteVec, h, toLp_smul, toLp_smul, inner_smul_left, inner_smul_right,
        Complex.conj_natCast] at h1
      have hne : ((2 * deg (p.1, p.2) : ℕ) : ℂ) ≠ ((2 * k : ℕ) : ℂ) := by
        exact_mod_cast fun h' => hp (by simpa using h')
      by_contra h0
      exact hne (mul_right_cancel₀ h0 h1)
    have hs := (oscBasis n).hasSum_repr (φ.toLp 2)
    rw [hs.unique (hasSum_sum_of_ne_finset_zero (s := idx n k) (fun p hp => by
      rw [hc p hp, zero_smul]))]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨p, hp, rfl⟩

/-- Vault `harmonic_oscillator_spectrum`, item 3: `E_k` is invariant under `B`. -/
theorem B_mem_E {k : ℕ} {φ : 𝓢(V n, Λ n)} (hφ : φ.toLp 2 volume ∈ E n k) :
    (B n φ).toLp 2 volume ∈ E n k := by
  rw [mem_E_iff] at hφ ⊢
  rw [hφ, map_smul]

/-- Vault `harmonic_oscillator_spectrum`, item 3: `E_k` is invariant under the grading. -/
theorem gradingH_mem_E {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) : gradingH n ξ ∈ E n k := by
  obtain ⟨φ, rfl⟩ := exists_schwartz_of_mem_E hξ
  rw [mem_E_iff] at hξ
  rw [gradingH_toLp, mem_E_iff]
  have h1 : ∀ ψ, B n (gradingS n ψ) = -gradingS n (B n ψ) := fun ψ => by
    rw [← mul_apply_eq_comp, B_mul_gradingS, neg_apply, mul_apply_eq_comp]
  rw [h1, map_neg, h1, neg_neg, hξ, map_smul]

/-- The Gaussian `γ_n` as a Schwartz function. -/
def gaussVec (n : ℕ) : 𝓢(V n, Λ n) := hermiteVec 0 (basisVec ∅)

/-- `γ_n(y) = π^{-n/4} e^{-|y|²/2} · 1`. -/
theorem gaussVec_apply (y : V n) :
    gaussVec n y = ((Real.pi ^ (-(n : ℝ) / 4) * Real.exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) •
      basisVec ∅ := by
  rw [gaussVec, hermiteVec_apply, hermite_apply]
  congr 1
  simp only [Pi.zero_apply, hermite1D_zero, hermiteZero_apply, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, ← exp_neg_norm_sq_eq_prod]
  rw [← Real.rpow_mul_natCast (Real.pi_pos.le)]
  congr 3
  ring

/-- The Gaussian `γ_n ∈ ℋ_n`. -/
def gaussH (n : ℕ) : ℋ n := (gaussVec n).toLp 2

theorem idx_zero : (idx n 0 : Set ((Fin n → ℕ) × Finset (Fin n))) = {(0, ∅)} := by
  ext p
  simp only [mem_coe, mem_idx, deg, Set.mem_singleton_iff, Nat.add_eq_zero_iff, sum_eq_zero_iff,
    mem_univ, true_implies, card_eq_zero, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨funext h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun j => by simp [h1], h2⟩

/-- Vault `harmonic_oscillator_spectrum`, item 3: `E_0 = ℂ γ_n`. -/
theorem E_zero : E n 0 = ℂ ∙ gaussH n := by
  rw [E, idx_zero, Set.image_singleton, coe_oscBasis]
  rfl

/-! ### The operators `P_k`, `B|_{E_k}`, `X_k` -/

variable (n) in
/-- The orthogonal projection `P_k` onto `E_k`. -/
def P (k : ℕ) : ℋ n →L[ℂ] ℋ n := (E n k).starProjection

variable (n) in
/-- `B ∘ P_k`: `ξ ↦ ∑_{|α|+|I|=k} ⟨h_α ⊗ e_I, ξ⟩ B(h_α ⊗ e_I)`. It represents `B|_{E_k}`. -/
def BE (k : ℕ) : ℋ n →L[ℂ] ℋ n :=
  ∑ p ∈ idx n k, (innerSL ℂ (oscBasis n p)).smulRight ((B n (hermiteVec p.1 (basisVec p.2))).toLp 2)

theorem P_mem (k : ℕ) (ξ : ℋ n) : P n k ξ ∈ E n k := (E n k).starProjection_apply_mem ξ

theorem P_eq_self {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) : P n k ξ = ξ :=
  (E n k).starProjection_eq_self_iff.2 hξ

theorem isSelfAdjoint_P (k : ℕ) : IsSelfAdjoint (P n k) :=
  (isStarProjection_starProjection (U := E n k)).isSelfAdjoint

theorem P_mul_P (k : ℕ) : P n k * P n k = P n k := by
  ext1 ξ; rw [mul_apply_eq_comp, P_eq_self (P_mem k ξ)]

theorem inner_P_left {k : ℕ} (ξ : ℋ n) {η : ℋ n} (hη : η ∈ E n k) : ⟪P n k ξ, η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [P, Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hη]

theorem inner_P_right {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) (η : ℋ n) : ⟪ξ, P n k η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [P, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hξ]

/-- `P_k ξ = ∑_{|α| + |I| = k} ⟨h_α ⊗ e_I, ξ⟩ h_α ⊗ e_I`. -/
theorem P_apply (k : ℕ) (ξ : ℋ n) :
    P n k ξ = ∑ p ∈ idx n k, ⟪oscBasis n p, ξ⟫_ℂ • oscBasis n p := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩))
    fun w hw => ?_
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    rw [inner_sub_left, sum_inner, sum_eq_single q]
    · rw [inner_smul_left, orthonormal_iff_ite.mp (oscBasis n).orthonormal q q]
      simp
    · intro p _ hpq
      rw [inner_smul_left, (oscBasis n).orthonormal.inner_eq_zero hpq, mul_zero]
    · intro h; exact absurd hq h
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- A self-adjoint-pair `T, T*` preserving `E_k` commutes with `P_k`. -/
theorem P_mul_comm {k : ℕ} (T : ℋ n →L[ℂ] ℋ n) (hT : ∀ x ∈ E n k, T x ∈ E n k)
    (hT' : ∀ x ∈ E n k, star T x ∈ E n k) : P n k * T = T * P n k := by
  ext1 ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hT _ (P_mem k ξ)) fun w hw => ?_
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero ξ _ (hT' w hw)

theorem P_mul_gradingH (k : ℕ) : P n k * gradingH n = gradingH n * P n k :=
  P_mul_comm _ (fun _ hx => gradingH_mem_E hx)
    (fun _ hx => by rw [isSelfAdjoint_gradingH.star_eq]; exact gradingH_mem_E hx)

variable (n) in
/-- The Schwartz function `∑_{|α|+|I|=k} ⟨h_α ⊗ e_I, ξ⟩ h_α ⊗ e_I` representing `P_k ξ`. -/
def lift (k : ℕ) (ξ : ℋ n) : 𝓢(V n, Λ n) :=
  ∑ p ∈ idx n k, ⟪oscBasis n p, ξ⟫_ℂ • hermiteVec p.1 (basisVec p.2)

theorem toLp_lift (k : ℕ) (ξ : ℋ n) : (lift n k ξ).toLp 2 = P n k ξ := by
  rw [P_apply, ← toL2_apply, lift, map_sum]
  simp only [map_smul, coe_oscBasis]
  rfl

theorem toLp_lift_mem (k : ℕ) (ξ : ℋ n) : (lift n k ξ).toLp 2 volume ∈ E n k := by
  rw [toLp_lift]; exact P_mem k ξ

theorem lift_toLp {k : ℕ} {φ : 𝓢(V n, Λ n)} (hφ : φ.toLp 2 volume ∈ E n k) :
    lift n k (φ.toLp 2) = φ :=
  toL2_injective (by rw [toL2_apply, toL2_apply, toLp_lift, P_eq_self hφ])

theorem BE_apply (k : ℕ) (ξ : ℋ n) : BE n k ξ = (B n (lift n k ξ)).toLp 2 := by
  rw [BE, lift, map_sum, ← toL2_apply, map_sum, sum_apply]
  simp only [map_smul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rfl

/-- `BE` agrees with `B` on `E_k`. -/
theorem BE_toLp {k : ℕ} {φ : 𝓢(V n, Λ n)} (hφ : φ.toLp 2 volume ∈ E n k) :
    BE n k (φ.toLp 2) = (B n φ).toLp 2 := by
  rw [BE_apply, lift_toLp hφ]

theorem BE_mem (k : ℕ) (ξ : ℋ n) : BE n k ξ ∈ E n k := by
  rw [BE_apply]; exact B_mem_E (toLp_lift_mem k ξ)

/-- `BE` vanishes on `E_k^⊥`. -/
theorem BE_mul_P (k : ℕ) : BE n k * P n k = BE n k := by
  ext1 ξ
  rw [mul_apply_eq_comp, ← toLp_lift, BE_toLp (toLp_lift_mem k ξ), BE_apply]

theorem P_mul_BE (k : ℕ) : P n k * BE n k = BE n k := by
  ext1 ξ
  rw [mul_apply_eq_comp, P_eq_self (BE_mem k ξ)]

/-- Vault `harmonic_oscillator_spectrum`, item 3: `B|_{E_k}` is self-adjoint. -/
theorem isSelfAdjoint_BE (k : ℕ) : IsSelfAdjoint (BE n k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ξ η
  change ⟪BE n k ξ, η⟫_ℂ = ⟪ξ, BE n k η⟫_ℂ
  rw [← inner_P_right (BE_mem k ξ), ← inner_P_left ξ (BE_mem k η), ← toLp_lift, ← toLp_lift,
    BE_apply, BE_apply, inner_B_toLp]

/-- Vault `harmonic_oscillator_spectrum`, item 3: `B|_{E_k}` is odd. -/
theorem gradingH_mul_BE (k : ℕ) : gradingH n * BE n k = -(BE n k * gradingH n) := by
  ext1 ξ
  have hl : lift n k (gradingH n ξ) = gradingS n (lift n k ξ) :=
    toL2_injective (by
      rw [toL2_apply, toL2_apply, toLp_lift, ← gradingH_toLp, toLp_lift, ← mul_apply_eq_comp,
        P_mul_gradingH, mul_apply_eq_comp])
  rw [mul_apply_eq_comp, neg_apply, mul_apply_eq_comp, BE_apply, BE_apply, hl, gradingH_toLp,
    ← mul_apply_eq_comp (B n), B_mul_gradingS, neg_apply, ← toL2_apply, ← toL2_apply, map_neg,
    neg_neg]
  rfl

/-- Vault `harmonic_oscillator_spectrum`, item 3: `(B|_{E_k})² = 2k`. -/
theorem BE_mul_BE (k : ℕ) : BE n k * BE n k = ((2 * k : ℕ) : ℂ) • P n k := by
  ext1 ξ
  rw [mul_apply_eq_comp, BE_apply k ξ, BE_toLp (B_mem_E (toLp_lift_mem k ξ)),
    (mem_E_iff _).1 (toLp_lift_mem k ξ), toLp_smul, toLp_lift]
  rfl

variable (n) in
/-- `X_k P_k = (2k)^{-1/2} B P_k` (zero for `k = 0`). -/
def X (k : ℕ) : ℋ n →L[ℂ] ℋ n := (((√(2 * k : ℝ))⁻¹ : ℝ) : ℂ) • BE n k

/-! ### The orthogonal action `R(g)` (item 4) -/

/-- `R(g)` on Schwartz space: `(R(g) φ)(y) = Λ(g) φ(g⁻¹ y)`. -/
def RS (g : V n ≃ₗᵢ[ℝ] V n) : 𝓢(V n, Λ n) →L[ℂ] 𝓢(V n, Λ n) :=
  constOp (extMapOp g) * compCLMOfContinuousLinearEquiv ℂ g.symm.toContinuousLinearEquiv

theorem RS_apply (g : V n ≃ₗᵢ[ℝ] V n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    RS g φ y = extMap g (φ (g.symm y)) := rfl

/-- Composition with `g⁻¹` on `ℋ_n`. -/
def U (g : V n ≃ₗᵢ[ℝ] V n) : ℋ n →L[ℂ] ℋ n :=
  (Lp.compMeasurePreservingₗᵢ ℂ ⇑g.symm g.symm.measurePreserving).toContinuousLinearMap

/-- Vault `harmonic_oscillator_operator`: the operator `R(g)` on `ℋ_n`,
`(R(g) φ)(y) = Λ(g) φ(g⁻¹ y)`. -/
def R (g : V n ≃ₗᵢ[ℝ] V n) : ℋ n →L[ℂ] ℋ n :=
  ((extMapOp g).compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ ⇑g.symm g.symm.measurePreserving).toContinuousLinearMap

theorem R_eq (g : V n ≃ₗᵢ[ℝ] V n) : R g = (extMapOp g).compLpL 2 volume * U g := rfl

theorem U_ae_eq (g : V n ≃ₗᵢ[ℝ] V n) (ξ : ℋ n) : U g ξ =ᵐ[volume] fun y => ξ (g.symm y) :=
  Lp.coeFn_compMeasurePreserving ξ g.symm.measurePreserving

theorem ae_eq_comp_symm (g : V n ≃ₗᵢ[ℝ] V n) {f₁ f₂ : V n → Λ n} (h : f₁ =ᵐ[volume] f₂) :
    (fun y => f₁ (g.symm y)) =ᵐ[volume] fun y => f₂ (g.symm y) :=
  g.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp h

theorem U_mul_compLpL (g : V n ≃ₗᵢ[ℝ] V n) (T : Λ n →L[ℂ] Λ n) :
    U g * T.compLpL 2 volume = T.compLpL 2 volume * U g := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [U_ae_eq g (T.compLpL 2 volume ξ),
    ae_eq_comp_symm g (T.coeFn_compLpL (p := 2) (μ := volume) ξ),
    T.coeFn_compLpL (p := 2) (μ := volume) (U g ξ), U_ae_eq g ξ] with y h1 h2 h3 h4
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, h3, h4]

theorem U_mul (g h : V n ≃ₗᵢ[ℝ] V n) : U (g * h) = U g * U h := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [U_ae_eq (g * h) ξ, U_ae_eq g (U h ξ), ae_eq_comp_symm g (U_ae_eq h ξ)]
    with y h1 h2 h3
  rw [mul_apply_eq_comp, h1, h2, h3]
  rfl

theorem U_one : U (1 : V n ≃ₗᵢ[ℝ] V n) = 1 := by
  ext1 ξ
  refine Lp.ext ?_
  filter_upwards [U_ae_eq 1 ξ] with y h1
  rw [h1, one_apply_eq_self]
  rfl

theorem inner_U_U (g : V n ≃ₗᵢ[ℝ] V n) (ξ η : ℋ n) : ⟪U g ξ, U g η⟫_ℂ = ⟪ξ, η⟫_ℂ :=
  LinearIsometry.inner_map_map _ ξ η

theorem star_U (g : V n ≃ₗᵢ[ℝ] V n) : star (U g) = U g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [← inner_U_U g, ← mul_apply_eq_comp, ← U_mul, mul_inv_cancel, U_one, one_apply_eq_self]

theorem R_ae_eq (g : V n ≃ₗᵢ[ℝ] V n) (ξ : ℋ n) :
    R g ξ =ᵐ[volume] fun y => extMap g (ξ (g.symm y)) := by
  filter_upwards [(extMapOp g).coeFn_compLpL (p := 2) (μ := volume) (U g ξ), U_ae_eq g ξ]
    with y h1 h2
  rw [R_eq, mul_apply_eq_comp, h1, h2]
  rfl

theorem R_toLp (g : V n ≃ₗᵢ[ℝ] V n) (φ : 𝓢(V n, Λ n)) :
    R g (φ.toLp 2) = (RS g φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [R_ae_eq g (φ.toLp 2), ae_eq_comp_symm g (φ.coeFn_toLp two_ne_zero volume),
    (RS g φ).coeFn_toLp two_ne_zero volume] with y h1 h2 h3
  rw [h1, h3, RS_apply, h2]

/-- `R(gh) = R(g) R(h)`. -/
theorem R_mul (g h : V n ≃ₗᵢ[ℝ] V n) : R (g * h) = R g * R h := by
  rw [R_eq, R_eq, R_eq, U_mul, extMapOp_mul, compLpL_mul]
  calc (extMapOp g).compLpL 2 volume * (extMapOp h).compLpL 2 volume * (U g * U h)
      = (extMapOp g).compLpL 2 volume * ((extMapOp h).compLpL 2 volume * U g) * U h := by
        noncomm_ring
    _ = (extMapOp g).compLpL 2 volume * (U g * (extMapOp h).compLpL 2 volume) * U h := by
        rw [U_mul_compLpL]
    _ = _ := by noncomm_ring

theorem R_one : R (1 : V n ≃ₗᵢ[ℝ] V n) = 1 := by
  rw [R_eq, U_one, extMapOp_one, compLpL_one, mul_one]

theorem star_R (g : V n ≃ₗᵢ[ℝ] V n) : star (R g) = R g⁻¹ := by
  rw [R_eq, R_eq, star_mul, star_U, star_compLpL, star_extMapOp, U_mul_compLpL]

/-- Vault `harmonic_oscillator_spectrum`, item 4 (and vault definition): `R(g)` is unitary, with
inverse `R(g⁻¹)`. -/
theorem R_mem_unitary (g : V n ≃ₗᵢ[ℝ] V n) : R g ∈ unitary (ℋ n →L[ℂ] ℋ n) := by
  rw [Unitary.mem_iff, star_R, ← R_mul, ← R_mul, inv_mul_cancel, mul_inv_cancel, R_one]
  exact ⟨rfl, rfl⟩

theorem R_mul_R_inv (g : V n ≃ₗᵢ[ℝ] V n) : R g * R g⁻¹ = 1 := by
  rw [← R_mul, mul_inv_cancel, R_one]

/-- Vault `harmonic_oscillator_spectrum`, item 4: `R(g)` is even. -/
theorem R_mul_gradingH (g : V n ≃ₗᵢ[ℝ] V n) : R g * gradingH n = gradingH n * R g := by
  rw [R_eq, gradingH, mul_assoc, U_mul_compLpL, ← mul_assoc, ← compLpL_mul,
    extMapOp_mul_grading, compLpL_mul, mul_assoc]

/-- `∑ⱼ (v_j) c(e_j) = c(v)` for an `ℝ`-linear family of the form `ofBasisOps`. -/
theorem ofBasisOps_eq_sum (T : Fin n → Λ n →L[ℂ] Λ n) (v : V n) :
    ofBasisOps T v = ∑ j, ((v j : ℝ) : ℂ) • ofBasisOps T (stdVec j) := by
  simp only [ofBasisOps_stdVec]; rfl

theorem cPlus_eq_sum (v : V n) : cPlus n v = ∑ j, ((v j : ℝ) : ℂ) • cPlus n (stdVec j) := by
  simp only [cPlus, LinearMap.add_apply, eps, iota, ofBasisOps_eq_sum epsB v,
    ofBasisOps_eq_sum iotaB v, ← sum_add_distrib, smul_add]

theorem cMinus_eq_sum (v : V n) : cMinus n v = ∑ j, ((v j : ℝ) : ℂ) • cMinus n (stdVec j) := by
  simp only [cMinus, LinearMap.sub_apply, eps, iota, ofBasisOps_eq_sum epsB v,
    ofBasisOps_eq_sum iotaB v, ← sum_sub_distrib, smul_sub]

theorem eq_sum_stdVec (v : V n) : v = ∑ j, v j • stdVec j := by
  ext i
  simp [stdVec_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- `∑ⱼ c₋(h e_j) L(h e_j) = ∑ⱼ c₋(e_j) L(e_j)` for every orthogonal `h`. -/
theorem sum_cMinus_orth (h : V n ≃ₗᵢ[ℝ] V n) (L : V n →L[ℝ] Λ n) :
    ∑ j, cMinus n (h (stdVec j)) (L (h (stdVec j))) = ∑ j, cMinus n (stdVec j) (L (stdVec j)) := by
  have hcoord : ∀ j k, (h (stdVec j) : V n) k = (h.symm (stdVec k) : V n) j := by
    intro j k
    have h1 : ⟪stdVec k, h (stdVec j)⟫_ℝ = ⟪h.symm (stdVec k), stdVec j⟫_ℝ := by
      rw [← h.inner_map_map (h.symm (stdVec k)) (stdVec j), h.apply_symm_apply]
    have h2 : ∀ (v : V n) (i : Fin n), ⟪stdVec i, v⟫_ℝ = v i := fun v i => by
      simp [stdVec, EuclideanSpace.inner_single_left]
    rw [h2, real_inner_comm, h2] at h1
    exact h1
  have horth : ∀ k l, ∑ j, (h.symm (stdVec k) : V n) j * (h.symm (stdVec l) : V n) j =
      if k = l then 1 else 0 := by
    intro k l
    rw [← real_inner_eq_sum, LinearIsometryEquiv.inner_map_map, real_inner_stdVec]
  have hL : ∀ v : V n, L v = ∑ l, v l • L (stdVec l) := by
    intro v; conv_lhs => rw [eq_sum_stdVec v]
    simp [map_sum, map_smul]
  calc ∑ j, cMinus n (h (stdVec j)) (L (h (stdVec j)))
      = ∑ j, ∑ k, ∑ l, (((h.symm (stdVec k) : V n) j * (h.symm (stdVec l) : V n) j : ℝ) : ℂ) •
          cMinus n (stdVec k) (L (stdVec l)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [cMinus_eq_sum, hL, sum_apply]
        refine sum_congr rfl fun k _ => ?_
        rw [smul_apply, map_sum, smul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [← Complex.coe_smul, map_smul, smul_smul, hcoord, hcoord]
        congr 1
        push_cast; ring
    _ = ∑ k, ∑ l, ((∑ j, (h.symm (stdVec k) : V n) j * (h.symm (stdVec l) : V n) j : ℝ) : ℂ) •
          cMinus n (stdVec k) (L (stdVec l)) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [Complex.ofReal_sum, sum_smul]
    _ = _ := by
        simp only [horth]
        simp

theorem hasFDerivAt_RS (g : V n ≃ₗᵢ[ℝ] V n) (φ : 𝓢(V n, Λ n)) (y : V n) :
    HasFDerivAt (RS g φ) (((extMapOp g).restrictScalars ℝ).comp
      ((fderiv ℝ φ (g.symm y)).comp (g.symm.toContinuousLinearEquiv : V n →L[ℝ] V n))) y :=
  ((extMapOp g).restrictScalars ℝ).hasFDerivAt.comp y
    ((φ.hasFDerivAt (g.symm y)).comp y g.symm.toContinuousLinearEquiv.hasFDerivAt)

/-- Vault `harmonic_oscillator_spectrum`, item 4: `R(g) B = B R(g)` on `𝓢(ℝⁿ, Λ_n)`. -/
theorem B_mul_RS (g : V n ≃ₗᵢ[ℝ] V n) : B n * RS g = RS g * B n := by
  ext1 φ
  ext1 y
  have h1 : ∀ u : Λ n, ∑ j, ((y j : ℝ) : ℂ) • cPlus n (stdVec j) (extMap g u) =
      ∑ j, extMap g ((((g.symm y : V n) j : ℝ) : ℂ) • cPlus n (stdVec j) u) := by
    intro u
    have := congrArg (fun T : Λ n →L[ℂ] Λ n => T u) (extMapOp_mul_cPlus g (g.symm y))
    simp only [mul_apply_eq_comp, LinearIsometryEquiv.apply_symm_apply, extMapOp_apply] at this
    rw [cPlus_eq_sum (g.symm y), cPlus_eq_sum y] at this
    simp only [sum_apply, smul_apply, map_sum] at this
    exact this.symm
  have h2 : ∀ j, cMinus n (stdVec j) (extMap g (fderiv ℝ φ (g.symm y) (g.symm (stdVec j)))) =
      extMap g (cMinus n (g.symm (stdVec j)) (fderiv ℝ φ (g.symm y) (g.symm (stdVec j)))) := by
    intro j
    have := congrArg (fun T : Λ n →L[ℂ] Λ n => T (fderiv ℝ φ (g.symm y) (g.symm (stdVec j))))
      (extMapOp_mul_cMinus g (g.symm (stdVec j)))
    simp only [mul_apply_eq_comp, LinearIsometryEquiv.apply_symm_apply, extMapOp_apply] at this
    exact this.symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, RS_apply g (B n φ), B_apply (RS g φ), B_apply φ,
    (hasFDerivAt_RS g φ y).fderiv, map_sum]
  simp only [map_add, sum_add_distrib]
  congr 1
  · exact h1 _
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, extMapOp_apply, h2]
    rw [← map_sum, ← map_sum, sum_cMinus_orth g.symm (fderiv ℝ φ (g.symm y))]

theorem B_RS (g : V n ≃ₗᵢ[ℝ] V n) (φ : 𝓢(V n, Λ n)) : B n (RS g φ) = RS g (B n φ) := by
  rw [← mul_apply_eq_comp, B_mul_RS, mul_apply_eq_comp]

/-- Vault `harmonic_oscillator_spectrum`, item 3: `E_k` is invariant under `R(g)`. -/
theorem R_mem_E (g : V n ≃ₗᵢ[ℝ] V n) {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) : R g ξ ∈ E n k := by
  obtain ⟨φ, rfl⟩ := exists_schwartz_of_mem_E hξ
  rw [mem_E_iff] at hξ
  rw [R_toLp, mem_E_iff, B_RS, B_RS, hξ, map_smul]

theorem P_mul_R (g : V n ≃ₗᵢ[ℝ] V n) (k : ℕ) : P n k * R g = R g * P n k :=
  P_mul_comm _ (fun _ hx => R_mem_E g hx) (fun _ hx => by rw [star_R]; exact R_mem_E _ hx)

theorem BE_mul_R (g : V n ≃ₗᵢ[ℝ] V n) (k : ℕ) : BE n k * R g = R g * BE n k := by
  ext1 ξ
  have hl : lift n k (R g ξ) = RS g (lift n k ξ) :=
    toL2_injective (by
      rw [toL2_apply, toL2_apply, toLp_lift, ← R_toLp, toLp_lift, ← mul_apply_eq_comp,
        P_mul_R, mul_apply_eq_comp])
  rw [mul_apply_eq_comp, mul_apply_eq_comp, BE_apply, BE_apply, hl, R_toLp, B_RS]

/-! ### Algebra of the operators `P_k`, `X_k` -/

theorem P_mul_P_of_ne {j k : ℕ} (h : j ≠ k) : P n j * P n k = 0 := by
  ext1 ξ
  rw [mul_apply_eq_comp, zero_apply, P, Submodule.starProjection_apply_eq_zero_iff]
  exact (orthogonalFamily_E.pairwise h).ge (P_mem k ξ)

theorem P_apply_eq_zero {j k : ℕ} (h : j ≠ k) {ξ : ℋ n} (hξ : ξ ∈ E n k) : P n j ξ = 0 := by
  rw [← P_eq_self hξ, ← mul_apply_eq_comp, P_mul_P_of_ne h, zero_apply]

theorem X_zero : X n 0 = 0 := by simp [X]

theorem X_mul_P (k : ℕ) : X n k * P n k = X n k := by rw [X, smul_mul_assoc, BE_mul_P]

theorem P_mul_X (k : ℕ) : P n k * X n k = X n k := by rw [X, mul_smul_comm, P_mul_BE]

theorem isSelfAdjoint_X (k : ℕ) : IsSelfAdjoint (X n k) := by
  rw [IsSelfAdjoint, X, star_smul, (isSelfAdjoint_BE k).star_eq, Complex.star_def,
    Complex.conj_ofReal]

theorem X_mul_X {k : ℕ} (hk : k ≠ 0) : X n k * X n k = P n k := by
  have hk' : (0 : ℝ) < 2 * k := mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))
  have hc : (√(2 * k : ℝ))⁻¹ * (√(2 * k : ℝ))⁻¹ * (2 * k : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hk'.le, inv_mul_cancel₀ hk'.ne']
  rw [X, smul_mul_smul_comm, BE_mul_BE, smul_smul]
  convert one_smul ℂ (P n k)
  have := congrArg (fun r : ℝ => (r : ℂ)) hc
  push_cast at this ⊢
  exact this

/-- `B|_{E_k} = √(2k) X_k`. -/
theorem BE_eq (k : ℕ) : BE n k = ((√(2 * k : ℝ) : ℝ) : ℂ) • X n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- `BE₀² = 0` and `BE₀` is self-adjoint
    simp only [CharP.cast_eq_zero, mul_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    ext1 ξ
    have h0 : BE n 0 * BE n 0 = 0 := by rw [BE_mul_BE]; simp
    have : ⟪BE n 0 ξ, BE n 0 ξ⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (isSelfAdjoint_BE 0).star_eq, ← mul_apply_eq_comp, h0, zero_apply, inner_zero_right]
    rw [inner_self_eq_zero] at this
    rw [this, zero_apply]
  · have hk' : (0 : ℝ) < 2 * k := mul_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))
    rw [X, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hk').ne',
      Complex.ofReal_one, one_smul]

theorem gradingH_mul_X (k : ℕ) : gradingH n * X n k = -(X n k * gradingH n) := by
  rw [X, mul_smul_comm, gradingH_mul_BE, smul_mul_assoc, smul_neg]

theorem R_mul_X (g : V n ≃ₗᵢ[ℝ] V n) (k : ℕ) : R g * X n k = X n k * R g := by
  rw [X, mul_smul_comm, smul_mul_assoc, BE_mul_R]

theorem gradingH_P_gradingH (k : ℕ) : gradingH n * P n k * gradingH n = P n k := by
  rw [← P_mul_gradingH, mul_assoc, gradingH_mul_self, mul_one]

theorem gradingH_X_gradingH (k : ℕ) : gradingH n * X n k * gradingH n = -X n k := by
  rw [gradingH_mul_X, neg_mul, mul_assoc, gradingH_mul_self, mul_one]

theorem R_P_R_inv (g : V n ≃ₗᵢ[ℝ] V n) (k : ℕ) : R g * P n k * R g⁻¹ = P n k := by
  rw [← P_mul_R, mul_assoc, R_mul_R_inv, mul_one]

theorem R_X_R_inv (g : V n ≃ₗᵢ[ℝ] V n) (k : ℕ) : R g * X n k * R g⁻¹ = X n k := by
  rw [R_mul_X, mul_assoc, R_mul_R_inv, mul_one]

/-- The block `a P_k + b X_k P_k`. -/
def blk (n : ℕ) (a b : ℂ) (k : ℕ) : ℋ n →L[ℂ] ℋ n := a • P n k + b • X n k

theorem blk_mul_P (a b : ℂ) (k : ℕ) : blk n a b k * P n k = blk n a b k := by
  rw [blk, add_mul, smul_mul_assoc, smul_mul_assoc, P_mul_P, X_mul_P]

theorem P_mul_blk (a b : ℂ) (k : ℕ) : P n k * blk n a b k = blk n a b k := by
  rw [blk, mul_add, mul_smul_comm, mul_smul_comm, P_mul_P, P_mul_X]

theorem blk_apply_mem (a b : ℂ) (k : ℕ) (ξ : ℋ n) : blk n a b k ξ ∈ E n k := by
  rw [← P_mul_blk, mul_apply_eq_comp]; exact P_mem k _

theorem blk_apply_of_ne (a b : ℂ) {j k : ℕ} (h : j ≠ k) {ξ : ℋ n} (hξ : ξ ∈ E n k) :
    blk n a b j ξ = 0 := by
  rw [← blk_mul_P, mul_apply_eq_comp, P_apply_eq_zero h hξ, map_zero]

theorem blk_mul_blk_of_ne {j k : ℕ} (h : j ≠ k) (a b a' b' : ℂ) :
    blk n a b j * blk n a' b' k = 0 := by
  rw [← blk_mul_P a b j, ← P_mul_blk a' b' k, mul_assoc, ← mul_assoc (P n j), P_mul_P_of_ne h,
    zero_mul, mul_zero]

theorem blk_mul_blk (a b a' b' : ℂ) {k : ℕ} (hk : k ≠ 0) :
    blk n a b k * blk n a' b' k = blk n (a * a' + b * b') (a * b' + b * a') k := by
  simp only [blk, add_mul, mul_add, smul_mul_smul_comm, P_mul_P, P_mul_X, X_mul_P, X_mul_X hk,
    add_smul]
  abel

theorem blk_zero (a b : ℂ) : blk n a b 0 = a • P n 0 := by simp [blk, X_zero]

theorem star_blk (a b : ℂ) (k : ℕ) :
    star (blk n a b k) = blk n (starRingEnd ℂ a) (starRingEnd ℂ b) k := by
  rw [blk, blk, star_add, star_smul, star_smul, (isSelfAdjoint_P k).star_eq,
    (isSelfAdjoint_X k).star_eq]
  rfl

theorem blk_add (a b a' b' : ℂ) (k : ℕ) :
    blk n a b k + blk n a' b' k = blk n (a + a') (b + b') k := by
  simp only [blk, add_smul]; abel

theorem smul_blk (c a b : ℂ) (k : ℕ) : c • blk n a b k = blk n (c * a) (c * b) k := by
  simp only [blk, smul_add, smul_smul]

theorem gradingH_blk_gradingH (a b : ℂ) (k : ℕ) :
    gradingH n * blk n a b k * gradingH n = blk n a (-b) k := by
  simp only [blk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, gradingH_P_gradingH,
    gradingH_X_gradingH, smul_neg, neg_smul]

theorem R_blk_R_inv (g : V n ≃ₗᵢ[ℝ] V n) (a b : ℂ) (k : ℕ) :
    R g * blk n a b k * R g⁻¹ = blk n a b k := by
  simp only [blk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, R_P_R_inv, R_X_R_inv]

theorem isCompactOperator_P (k : ℕ) : IsCompactOperator (P n k) :=
  (isCompactOperator_of_locallyCompactSpace_dom (E n k).orthogonalProjectionOnto).clm_comp
    (E n k).subtypeL

theorem isCompactOperator_blk (a b : ℂ) (k : ℕ) : IsCompactOperator (blk n a b k) := by
  rw [← blk_mul_P a b k]
  exact (isCompactOperator_P k).clm_comp (blk n a b k)

/-! ### Norm estimates for the blocks -/

/-- If `T` is self-adjoint and `T² η = η`, then `‖a η + b T η‖ ≤ max(|a + b|, |a - b|) ‖η‖`. -/
theorem norm_smul_add_smul_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) {η : H} (hη : T (T η) = η)
    (a b : ℂ) : ‖a • η + b • T η‖ ≤ max ‖a + b‖ ‖a - b‖ * ‖η‖ := by
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  have h1 : ⟪T η, η⟫_ℂ = ⟪η, T η⟫_ℂ := hsymm η η
  have h2 : ⟪T η, T η⟫_ℂ = ⟪η, η⟫_ℂ := by
    have := hsymm η (T η)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [hη] at this
    exact this
  set ζ := T η
  set u := (2⁻¹ : ℂ) • (η + ζ)
  set w := (2⁻¹ : ℂ) • (η - ζ)
  have huw : ⟪u, w⟫_ℂ = 0 := by
    simp only [u, w, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, h1, h2]
    ring
  have hη' : η = u + w := by simp only [u, w]; module
  have hab : a • η + b • ζ = (a + b) • u + (a - b) • w := by simp only [u, w]; module
  have hpy : ‖(a + b) • u + (a - b) • w‖ ^ 2 = ‖a + b‖ ^ 2 * ‖u‖ ^ 2 + ‖a - b‖ ^ 2 * ‖w‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((a + b) • u) ((a - b) • w)
      (by rw [inner_smul_left, inner_smul_right, huw, mul_zero, mul_zero])
    rw [sq, this, norm_smul (a + b) u, norm_smul (a - b) w]; ring
  have hη2 : ‖η‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hη', sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w huw]; ring
  have hM1 : ‖a + b‖ ≤ max ‖a + b‖ ‖a - b‖ := le_max_left _ _
  have hM2 : ‖a - b‖ ≤ max ‖a + b‖ ‖a - b‖ := le_max_right _ _
  have hM0 : 0 ≤ max ‖a + b‖ ‖a - b‖ := (norm_nonneg _).trans hM1
  rw [hab]
  have key : ‖(a + b) • u + (a - b) • w‖ ^ 2 ≤ (max ‖a + b‖ ‖a - b‖ * ‖η‖) ^ 2 := by
    rw [hpy, mul_pow, hη2]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hM1 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hM2 2
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    two_ne_zero).1 key

theorem norm_blk_apply_le (a b : ℂ) (k : ℕ) (ξ : ℋ n) :
    ‖blk n a b k ξ‖ ≤ max ‖a + b‖ ‖a - b‖ * ‖P n k ξ‖ := by
  have hb : blk n a b k ξ = a • P n k ξ + b • X n k (P n k ξ) := by
    rw [← blk_mul_P, mul_apply_eq_comp, blk, add_apply, smul_apply, smul_apply,
      P_eq_self (P_mem k ξ)]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [hb, X_zero, zero_apply, smul_zero, add_zero, norm_smul]
    gcongr
    have : (2 : ℝ) * ‖a‖ ≤ ‖a + b‖ + ‖a - b‖ := by
      calc (2 : ℝ) * ‖a‖ = ‖(a + b) + (a - b)‖ := by
            rw [show (a + b) + (a - b) = 2 * a by ring, norm_mul]; simp
        _ ≤ _ := norm_add_le _ _
    linarith [le_max_left ‖a + b‖ ‖a - b‖, le_max_right ‖a + b‖ ‖a - b‖]
  · rw [hb]
    exact norm_smul_add_smul_le (X n k) (isSelfAdjoint_X k)
      (by rw [← mul_apply_eq_comp, X_mul_X hk, P_eq_self (P_mem k ξ)]) a b

/-- Bessel's inequality for the `E_k`. -/
theorem sum_norm_P_sq_le (s : Finset ℕ) (ξ : ℋ n) : ∑ k ∈ s, ‖P n k ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  set w := ∑ k ∈ s, P n k ξ
  have hw : ‖w‖ ^ 2 = ∑ k ∈ s, ‖P n k ξ‖ ^ 2 :=
    orthogonalFamily_E.norm_sum (fun k => (⟨P n k ξ, P_mem k ξ⟩ : E n k)) s
  have hinner : ⟪w, ξ⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner]; push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [← inner_P_right (P_mem k ξ), inner_self_eq_norm_sq_to_K]
    rfl
  have hle : ‖w‖ ^ 2 ≤ ‖w‖ * ‖ξ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) w ξ
    rwa [hinner, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have : ‖w‖ ≤ ‖ξ‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h | h
    · rw [← h]; exact norm_nonneg _
    · nlinarith
  rw [← hw]; exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- The basic estimate: `‖∑_{k ∈ s} (a_k P_k + b_k X_k)‖ ≤ max_k max(|a_k + b_k|, |a_k - b_k|)`. -/
theorem norm_sum_blk_le (s : Finset ℕ) (a b : ℕ → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k ∈ s, max ‖a k + b k‖ ‖a k - b k‖ ≤ C) :
    ‖∑ k ∈ s, blk n (a k) (b k) k‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun ξ => ?_
  rw [sum_apply]
  have h1 : ‖∑ k ∈ s, blk n (a k) (b k) k ξ‖ ^ 2 = ∑ k ∈ s, ‖blk n (a k) (b k) k ξ‖ ^ 2 :=
    orthogonalFamily_E.norm_sum
      (fun k => (⟨blk n (a k) (b k) k ξ, blk_apply_mem _ _ k ξ⟩ : E n k)) s
  have h2 : ∑ k ∈ s, ‖blk n (a k) (b k) k ξ‖ ^ 2 ≤ ∑ k ∈ s, C ^ 2 * ‖P n k ξ‖ ^ 2 := by
    refine sum_le_sum fun k hk => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_blk_apply_le _ _ k ξ).trans
      (mul_le_mul_of_nonneg_right (hC k hk) (norm_nonneg _))) 2
  have h3 : ∑ k ∈ s, C ^ 2 * ‖P n k ξ‖ ^ 2 ≤ C ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_norm_P_sq_le s ξ) (sq_nonneg C)
  have key : ‖∑ k ∈ s, blk n (a k) (b k) k ξ‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
    rw [h1, mul_pow]; exact h2.trans h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)) two_ne_zero).1 key

theorem summable_blk (a b : ℕ → ℂ)
    (h : Tendsto (fun k => max ‖a k + b k‖ ‖a k - b k‖) atTop (𝓝 0)) :
    Summable fun k => blk n (a k) (b k) k := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  refine ⟨range K, fun t ht => lt_of_le_of_lt (norm_sum_blk_le t a b (C := ε / 2) (by positivity)
    fun k hk => ?_) (by linarith)⟩
  have hkK : K ≤ k := by
    by_contra h'
    exact disjoint_left.1 ht hk (mem_range.2 (by omega))
  have := hK k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))] at this
  exact this.le

/-! ### The functional calculus (vault `oscillator_functional_calculus`) -/

/-- The even part `f₀(t) = (f(t) + f(-t))/2`. -/
def evenPart (f : ℝ → ℂ) (t : ℝ) : ℂ := (f t + f (-t)) / 2

/-- The odd part `f₁(t) = (f(t) - f(-t))/2`. -/
def oddPart (f : ℝ → ℂ) (t : ℝ) : ℂ := (f t - f (-t)) / 2

theorem evenPart_add_oddPart (f : ℝ → ℂ) (t : ℝ) : evenPart f t + oddPart f t = f t := by
  simp only [evenPart, oddPart]; ring

theorem evenPart_sub_oddPart (f : ℝ → ℂ) (t : ℝ) : evenPart f t - oddPart f t = f (-t) := by
  simp only [evenPart, oddPart]; ring

theorem evenPart_zero (f : ℝ → ℂ) : evenPart f 0 = f 0 := by simp only [evenPart, neg_zero]; ring

theorem oddPart_zero (f : ℝ → ℂ) : oddPart f 0 = 0 := by simp [oddPart]

variable (n) in
/-- The `k`-th summand `f₀(√(2k)) P_k + f₁(√(2k)) X_k P_k` of `f(B)`. For `k = 0` it is
`f(0) P_0` (`block_zero`). -/
def block (f : ℝ → ℂ) (k : ℕ) : ℋ n →L[ℂ] ℋ n :=
  evenPart f √(2 * k) • P n k + oddPart f √(2 * k) • X n k

variable (n) in
/-- Vault `oscillator_functional_calculus`: `f(B) = f(0) P_0 + ∑_{k ≥ 1} (f₀(√(2k)) P_k +
f₁(√(2k)) X_k P_k)`, summed in operator norm. It is defined for any `f : ℝ → ℂ`, but it is only
meaningful when the blocks are norm-summable, e.g. for `f ∈ C₀(ℝ, ℂ)` (`hasSum_block`) or a
dilation of such an `f`; otherwise (e.g. for `f = 1`) the `tsum` is the junk value `0`. -/
def oscCalcFun (f : ℝ → ℂ) : ℋ n →L[ℂ] ℋ n := ∑' k, block n f k

theorem block_eq (f : ℝ → ℂ) (k : ℕ) :
    block n f k = blk n (evenPart f √(2 * k)) (oddPart f √(2 * k)) k := rfl

theorem block_zero (f : ℝ → ℂ) : block n f 0 = f 0 • P n 0 := by
  rw [block_eq, blk_zero]; simp [evenPart_zero]

/-- `g(t) → 0` as `|t| → ∞`. -/
def VanishesAtInfty (g : ℝ → ℂ) : Prop := ∀ ε > 0, ∃ R, ∀ t, R ≤ |t| → ‖g t‖ < ε

theorem vanishesAtInfty_of_tendsto {g : ℝ → ℂ} (hg : Tendsto g (cocompact ℝ) (𝓝 0)) :
    VanishesAtInfty g := by
  intro ε hε
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop] at hg
  have := hg.eventually (Metric.ball_mem_nhds 0 hε)
  rw [eventually_comap, eventually_atTop] at this
  obtain ⟨R, hR⟩ := this
  exact ⟨R, fun t ht => by simpa using hR |t| ht t rfl⟩

theorem vanishesAtInfty_C₀ (f : C₀(ℝ, ℂ)) : VanishesAtInfty f :=
  vanishesAtInfty_of_tendsto (ZeroAtInftyContinuousMapClass.zero_at_infty f)

theorem VanishesAtInfty.comp_div {g : ℝ → ℂ} (hg : VanishesAtInfty g) {s : ℝ} (hs : 0 < s) :
    VanishesAtInfty fun t => g (t / s) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hg ε hε
  refine ⟨R * s, fun t ht => hR _ ?_⟩
  rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
  exact ht

theorem VanishesAtInfty.sub {g g' : ℝ → ℂ} (hg : VanishesAtInfty g) (hg' : VanishesAtInfty g') :
    VanishesAtInfty (g - g') := by
  intro ε hε
  obtain ⟨R, hR⟩ := hg (ε / 2) (by positivity)
  obtain ⟨R', hR'⟩ := hg' (ε / 2) (by positivity)
  refine ⟨max R R', fun t ht => ?_⟩
  calc ‖(g - g') t‖ ≤ ‖g t‖ + ‖g' t‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hR t ((le_max_left _ _).trans ht))
        (hR' t ((le_max_right _ _).trans ht))
    _ = ε := by ring

theorem tendsto_max_norm {g : ℝ → ℂ} (hg : VanishesAtInfty g) :
    Tendsto (fun k : ℕ => max ‖g √(2 * k)‖ ‖g (-√(2 * k))‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := hg ε hε
  refine ⟨⌈R ^ 2⌉₊, fun k hk => ?_⟩
  have hk' : R ^ 2 ≤ 2 * k := by
    have := Nat.le_ceil (R ^ 2)
    have h2 : (⌈R ^ 2⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hRk : R ≤ |√(2 * k)| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (le_abs_self R).trans (Real.abs_le_sqrt hk')
  have hRk' : R ≤ |-√(2 * k)| := by rwa [abs_neg]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))]
  exact max_lt (hR _ hRk) (hR _ hRk')

theorem summable_block {g : ℝ → ℂ} (hg : VanishesAtInfty g) : Summable (block n g) := by
  refine summable_blk (n := n) _ _ ?_
  simp only [evenPart_add_oddPart, evenPart_sub_oddPart]
  exact tendsto_max_norm hg

/-- For `f ∈ C₀(ℝ, ℂ)` the series defining `f(B)` converges in operator norm. -/
theorem hasSum_block (f : C₀(ℝ, ℂ)) : HasSum (fun k => block n f k) (oscCalcFun n f) :=
  (summable_block (vanishesAtInfty_C₀ f)).hasSum

/-- The vault formula: `f(B) ξ = f(0) P_0 ξ + ∑_{k ≥ 1} (f₀(√(2k)) P_k ξ + f₁(√(2k)) X_k P_k ξ)`,
converging in `ℋ_n`. -/
theorem hasSum_oscCalcFun_apply (f : C₀(ℝ, ℂ)) (ξ : ℋ n) :
    HasSum (fun k => block n f k ξ) (oscCalcFun n f ξ) :=
  (hasSum_block f).mapL (ContinuousLinearMap.apply ℂ (ℋ n) ξ)

theorem block_add (f g : ℝ → ℂ) (k : ℕ) : block n (f + g) k = block n f k + block n g k := by
  rw [block_eq, block_eq, block_eq, blk_add]
  congr 1 <;> simp only [evenPart, oddPart, Pi.add_apply] <;> ring

theorem block_smul (c : ℂ) (f : ℝ → ℂ) (k : ℕ) : block n (c • f) k = c • block n f k := by
  rw [block_eq, block_eq, smul_blk]
  congr 1 <;> simp only [evenPart, oddPart, Pi.smul_apply, smul_eq_mul] <;> ring

theorem block_mul (f g : ℝ → ℂ) (k : ℕ) : block n (f * g) k = block n f k * block n g k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [block_zero, block_zero, block_zero, smul_mul_smul_comm, P_mul_P, Pi.mul_apply]
  · rw [block_eq, block_eq, block_eq, blk_mul_blk _ _ _ _ hk]
    congr 1 <;> simp only [evenPart, oddPart, Pi.mul_apply] <;> ring

theorem star_block (f : ℝ → ℂ) (k : ℕ) :
    star (block n f k) = block n (fun t => starRingEnd ℂ (f t)) k := by
  rw [block_eq, block_eq, star_blk]
  congr 1 <;> simp only [evenPart, oddPart, map_div₀, map_add, map_sub, map_ofNat]

theorem block_mul_block_of_ne (f g : ℝ → ℂ) {j k : ℕ} (h : j ≠ k) :
    block n f j * block n g k = 0 :=
  blk_mul_blk_of_ne h _ _ _ _

theorem tsum_mul_tsum_of_orth (A C : ℕ → ℋ n →L[ℂ] ℋ n) (hA : Summable A) (hC : Summable C)
    (h : ∀ j k, j ≠ k → A j * C k = 0) :
    (∑' k, A k) * (∑' k, C k) = ∑' k, A k * C k := by
  rw [← hA.tsum_mul_right]
  congr 1
  funext k
  rw [← hC.tsum_mul_left, tsum_eq_single k fun l hl => h k l (Ne.symm hl)]

theorem oscCalcFun_add {f g : ℝ → ℂ} (hf : VanishesAtInfty f) (hg : VanishesAtInfty g) :
    oscCalcFun n (f + g) = oscCalcFun n f + oscCalcFun n g := by
  simp only [oscCalcFun, block_add]
  exact (summable_block hf).tsum_add (summable_block hg)

theorem oscCalcFun_sub {f g : ℝ → ℂ} (hf : VanishesAtInfty f) (hg : VanishesAtInfty g) :
    oscCalcFun n (f - g) = oscCalcFun n f - oscCalcFun n g := by
  have h : ∀ k, block n (f - g) k = block n f k - block n g k := fun k => by
    rw [sub_eq_add_neg, block_add, ← neg_one_smul ℂ g, block_smul, neg_one_smul, sub_eq_add_neg]
  simp only [oscCalcFun, h]
  exact (summable_block hf).tsum_sub (summable_block hg)

/-! ### Properties of the calculus (vault `oscillator_functional_calculus_properties`) -/

variable (n) in
/-- Vault `oscillator_functional_calculus_properties`, item 1: `f ↦ f(B)` is a ⋆-homomorphism
`C₀(ℝ, ℂ) → B(ℋ_n)`. -/
def oscCalc : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] (ℋ n →L[ℂ] ℋ n) where
  toFun f := oscCalcFun n f
  map_smul' c f := by
    simp only [oscCalcFun, FunLike.coe_smul, block_smul, MonoidHom.id_apply]
    exact (summable_block (vanishesAtInfty_C₀ f)).tsum_const_smul c
  map_zero' := by
    simp only [oscCalcFun, FunLike.coe_zero]
    have : ∀ k, block n (0 : ℝ → ℂ) k = 0 := fun k => by
      rw [← zero_smul ℂ (0 : ℝ → ℂ), block_smul, zero_smul]
    simp [this]
  map_add' f g := by
    simp only [FunLike.coe_add]
    exact oscCalcFun_add (vanishesAtInfty_C₀ f) (vanishesAtInfty_C₀ g)
  map_mul' f g := by
    simp only [oscCalcFun, FunLike.coe_mul, block_mul]
    exact (tsum_mul_tsum_of_orth _ _ (summable_block (vanishesAtInfty_C₀ f))
      (summable_block (vanishesAtInfty_C₀ g)) fun j k h => block_mul_block_of_ne _ _ h).symm
  map_star' f := by
    simp only [oscCalcFun, tsum_star, star_block]
    rfl

theorem oscCalc_apply (f : C₀(ℝ, ℂ)) : oscCalc n f = oscCalcFun n f := rfl

theorem isCompactOperator_block (f : ℝ → ℂ) (k : ℕ) : IsCompactOperator (block n f k) :=
  isCompactOperator_blk _ _ k

/-- Vault `oscillator_functional_calculus_properties`, item 1: `f(B)` is compact. -/
theorem isCompactOperator_oscCalc (f : C₀(ℝ, ℂ)) : IsCompactOperator (oscCalc n f) := by
  refine isCompactOperator_of_tendsto (hasSum_block f).tendsto_sum_nat
    (Eventually.of_forall fun N => ?_)
  induction N with
  | zero => simpa using isCompactOperator_zero
  | succ N ih => rw [sum_range_succ]; exact ih.add (isCompactOperator_block _ N)

/-- Vault `oscillator_functional_calculus_properties`, item 1: the calculus is graded,
`γ f(B) γ = (f ∘ (-·))(B)`. -/
theorem gradingH_mul_oscCalc_mul_gradingH (f : C₀(ℝ, ℂ)) :
    gradingH n * oscCalc n f * gradingH n = oscCalcFun n (fun t => f (-t)) := by
  have hs := summable_block (n := n) (vanishesAtInfty_C₀ f)
  rw [oscCalc_apply, oscCalcFun, oscCalcFun, ← hs.tsum_mul_left,
    ← (hs.mul_left (gradingH n)).tsum_mul_right]
  congr 1
  funext k
  rw [block_eq, block_eq, gradingH_blk_gradingH]
  congr 1 <;> simp only [evenPart, oddPart, neg_neg] <;> ring

/-- Item 1, gradedness with the reflected function as an element of `C₀(ℝ, ℂ)`:
`γ f(B) γ = g(B)` for `g(t) = f(-t)`. -/
theorem gradingH_mul_oscCalc_mul_gradingH' (f g : C₀(ℝ, ℂ)) (hg : ∀ t, g t = f (-t)) :
    gradingH n * oscCalc n f * gradingH n = oscCalc n g := by
  rw [gradingH_mul_oscCalc_mul_gradingH, oscCalc_apply]
  congr 1
  exact (funext hg).symm

/-- Vault `oscillator_functional_calculus_properties`, item 2: `P_0 = θ_{γ_n, γ_n}`. -/
theorem P_zero_apply (ξ : ℋ n) : P n 0 ξ = ⟪gaussH n, ξ⟫_ℂ • gaussH n := by
  have h : idx n 0 = {(0, ∅)} := by
    rw [← Finset.coe_inj, idx_zero, Finset.coe_singleton]
  rw [P_apply, h, sum_singleton, coe_oscBasis]
  rfl

theorem gaussH_mem : gaussH n ∈ E n 0 := by
  rw [E_zero]; exact Submodule.mem_span_singleton_self _

theorem oscCalcFun_apply_of_mem (f : C₀(ℝ, ℂ)) {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) :
    oscCalcFun n f ξ = block n f k ξ :=
  (hasSum_oscCalcFun_apply f ξ).unique (hasSum_single k fun j hj => by
    rw [block_eq, blk_apply_of_ne _ _ hj hξ])

/-- Vault `oscillator_functional_calculus_properties`, item 2: `f(B) γ_n = f(0) γ_n`. -/
theorem oscCalc_gaussH (f : C₀(ℝ, ℂ)) : oscCalc n f (gaussH n) = f 0 • gaussH n := by
  rw [oscCalc_apply, oscCalcFun_apply_of_mem f gaussH_mem, block_zero, smul_apply,
    P_eq_self gaussH_mem]

variable (n) in
/-- Vault `oscillator_functional_calculus`: `f(s⁻¹B) := f_s(B)` with `f_s(t) = f(t/s)`. -/
def oscCalcScaled (f : C₀(ℝ, ℂ)) (s : ℝ) : ℋ n →L[ℂ] ℋ n := oscCalcFun n fun t => f (t / s)

/-- `f(s⁻¹B)` is `f_s(B)` for any `f_s ∈ C₀(ℝ, ℂ)` with `f_s(t) = f(t/s)`. -/
theorem oscCalcScaled_eq (f g : C₀(ℝ, ℂ)) {s : ℝ} (hg : ∀ t, g t = f (t / s)) :
    oscCalcScaled n f s = oscCalc n g := by
  rw [oscCalcScaled, oscCalc_apply]
  congr 1
  exact (funext hg).symm

theorem norm_oscCalcFun_sub_le {g : ℝ → ℂ} (hg : VanishesAtInfty g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k : ℕ, k ≠ 0 → max ‖g √(2 * k)‖ ‖g (-√(2 * k))‖ ≤ C) :
    ‖oscCalcFun n g - g 0 • P n 0‖ ≤ C := by
  classical
  have hs := (summable_block (n := n) hg).hasSum.update 0 0
  have hfam : Function.update (block n g) 0 0 = fun k : ℕ =>
      blk n (if k = 0 then 0 else evenPart g √(2 * (k : ℝ)))
        (if k = 0 then 0 else oddPart g √(2 * (k : ℝ))) k := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [blk]
    · simp [hk, block_eq]
  rw [hfam, block_zero, zero_sub, neg_add_eq_sub] at hs
  refine le_of_tendsto' hs.tendsto_sum_nat.norm fun N => norm_sum_blk_le _ _ _ hC0 fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hC0
  · simp only [hk, ite_false, evenPart_add_oddPart, evenPart_sub_oddPart]
    exact hC k hk

theorem bddAbove_norm (f : C₀(ℝ, ℂ)) (S : Set ℝ) :
    BddAbove (Set.range fun t : S => ‖f t‖) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (f.toBCF.norm_coe_le_norm t).trans_eq ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

theorem sqrt_two_le_sqrt {k : ℕ} (hk : k ≠ 0) : √2 ≤ √(2 * k) := by
  refine Real.sqrt_le_sqrt ?_
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  linarith

/-- Vault `oscillator_functional_calculus_properties`, item 2:
`‖f(B) - f(0) P_0‖ ≤ sup_{|t| ≥ √2} |f t|`. -/
theorem norm_oscCalc_sub_le (f : C₀(ℝ, ℂ)) :
    ‖oscCalc n f - f 0 • P n 0‖ ≤ ⨆ t : {t : ℝ // √2 ≤ |t|}, ‖f t‖ := by
  have hb := bddAbove_norm f {t : ℝ | √2 ≤ |t|}
  refine norm_oscCalcFun_sub_le (vanishesAtInfty_C₀ f)
    (le_ciSup_of_le hb ⟨√2, by simp [abs_of_nonneg (Real.sqrt_nonneg _)]⟩ (norm_nonneg _))
    fun k hk => max_le (le_ciSup_of_le hb ⟨_, ?_⟩ le_rfl) (le_ciSup_of_le hb ⟨_, ?_⟩ le_rfl)
  · simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_two_le_sqrt hk
  · simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_two_le_sqrt hk

/-- Vault `oscillator_functional_calculus_properties`, item 2, scaled:
`‖f(s⁻¹B) - f(0) P_0‖ ≤ sup_{|t| ≥ √2/s} |f t|` for `s > 0`. -/
theorem norm_oscCalc_scaled_sub_le (f : C₀(ℝ, ℂ)) {s : ℝ} (hs : 0 < s) :
    ‖oscCalcScaled n f s - f 0 • P n 0‖ ≤ ⨆ t : {t : ℝ // √2 / s ≤ |t|}, ‖f t‖ := by
  rw [oscCalcScaled]
  have hb := bddAbove_norm f {t : ℝ | √2 / s ≤ |t|}
  have h0 : (fun t => f (t / s)) 0 = f 0 := by simp
  rw [← h0]
  have hk' : ∀ k : ℕ, k ≠ 0 → √2 / s ≤ |√(2 * k) / s| ∧ √2 / s ≤ |-√(2 * k) / s| := by
    intro k hk
    have h1 : √2 / s ≤ √(2 * k) / s := div_le_div_of_nonneg_right (sqrt_two_le_sqrt hk) hs.le
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.le)]
    exact ⟨h1, h1⟩
  refine norm_oscCalcFun_sub_le ((vanishesAtInfty_C₀ f).comp_div hs)
    (le_ciSup_of_le hb ⟨√2 / s, by
      simp [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.le)]⟩ (norm_nonneg _))
    fun k hk => max_le (le_ciSup_of_le hb ⟨_, (hk' k hk).1⟩ le_rfl)
      (le_ciSup_of_le hb ⟨_, (hk' k hk).2⟩ le_rfl)

/-- Vault `oscillator_functional_calculus_properties`, item 2: `f(s⁻¹B) → f(0) P_0` in norm as
`s ↓ 0`. -/
theorem tendsto_oscCalc_scaled (f : C₀(ℝ, ℂ)) :
    Tendsto (fun s => oscCalcScaled n f s) (𝓝[>] 0) (𝓝 (f 0 • P n 0)) := by
  simp only [oscCalcScaled]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := vanishesAtInfty_C₀ f (ε / 2) (by positivity)
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < √2 / R' by positivity)] with s hs
  rw [dist_eq_norm]
  have h0 : (fun t => f (t / s)) 0 = f 0 := by simp
  rw [← h0]
  refine lt_of_le_of_lt (norm_oscCalcFun_sub_le ((vanishesAtInfty_C₀ f).comp_div hs.1)
    (C := ε / 2) (by positivity) fun k hk => ?_) (by linarith)
  have hRs : R ≤ √(2 * k) / s := by
    have h1 : √2 / R' ≤ √(2 * k) / R' := div_le_div_of_nonneg_right (sqrt_two_le_sqrt hk) hR'.le
    have h2 : s * R' < √(2 * k) := by
      have := hs.2
      rw [lt_div_iff₀ hR'] at this
      linarith [(div_le_div_iff_of_pos_right hR').1 h1]
    rw [le_div_iff₀ hs.1]
    nlinarith [le_max_left R 1, hs.1]
  refine max_le (hR _ ?_).le (hR _ ?_).le
  · rwa [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.1.le)]
  · rwa [neg_div, abs_neg, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.1.le)]

theorem norm_oscCalcFun_le {g : ℝ → ℂ} (hg : VanishesAtInfty g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, ‖g t‖ ≤ C) : ‖oscCalcFun n g‖ ≤ C :=
  le_of_tendsto' (summable_block (n := n) hg).hasSum.tendsto_sum_nat.norm fun N =>
    norm_sum_blk_le _ _ _ hC0 fun k _ => by
      simp only [evenPart_add_oddPart, evenPart_sub_oddPart]
      exact max_le (hC _) (hC _)

/-- Vault `oscillator_functional_calculus_properties`, item 2: `s ↦ f(s⁻¹B)` is norm-continuous on
`(0, ∞)`. -/
theorem continuousOn_oscCalc_scaled (f : C₀(ℝ, ℂ)) :
    ContinuousOn (fun s => oscCalcScaled n f s) (Set.Ioi 0) := by
  simp only [oscCalcScaled]
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  have hs₀' : 0 < s₀ := hs₀
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (by positivity)
  obtain ⟨R, hR⟩ := vanishesAtInfty_C₀ f (ε / 4) (by positivity)
  set R' := max R 1
  have hR'1 : 1 ≤ R' := le_max_right _ _
  have hRR' : R ≤ R' := le_max_left _ _
  set η := min (1 / 2 : ℝ) (δ₁ / (2 * R'))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * (2 * R') ≤ δ₁ := by
    have := min_le_right (1 / 2 : ℝ) (δ₁ / (2 * R'))
    rwa [le_div_iff₀ (by positivity)] at this
  -- the uniform estimate `sup_u ‖f(cu) - f(u)‖ ≤ ε/2` for `c` close to `1`
  have key : ∀ c : ℝ, |c - 1| < η → ∀ u : ℝ, ‖f (c * u) - f u‖ ≤ ε / 2 := by
    intro c hc u
    have hc2 : 1 / 2 ≤ c := by have := (abs_lt.1 hc).1; linarith
    by_cases hu : 2 * R' ≤ |u|
    · have h1 : R ≤ |c * u| := by
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith
      have h2 : R ≤ |u| := by linarith
      calc ‖f (c * u) - f u‖ ≤ ‖f (c * u)‖ + ‖f u‖ := norm_sub_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add (hR _ h1).le (hR _ h2).le
        _ = ε / 2 := by ring
    · rw [not_le] at hu
      have hd : dist (c * u) u < δ₁ := by
        rw [Real.dist_eq, show c * u - u = (c - 1) * u by ring, abs_mul]
        calc |c - 1| * |u| ≤ |c - 1| * (2 * R') := mul_le_mul_of_nonneg_left hu.le (abs_nonneg _)
          _ < η * (2 * R') := mul_lt_mul_of_pos_right hc (by positivity)
          _ ≤ δ₁ := hη2
      rw [← dist_eq_norm]
      exact (hU hd).le
  refine ⟨s₀ * η / 2, by positivity, fun s hs hds => ?_⟩
  have hs' : 0 < s := hs
  rw [Real.dist_eq] at hds
  have hs2 : s₀ / 2 < s := by have := (abs_lt.1 hds).1; nlinarith
  have hc : |s₀ / s - 1| < η := by
    rw [div_sub_one hs'.ne', abs_div, abs_of_pos hs', div_lt_iff₀ hs', abs_sub_comm]
    nlinarith
  rw [dist_eq_norm, ← oscCalcFun_sub ((vanishesAtInfty_C₀ f).comp_div hs')
    ((vanishesAtInfty_C₀ f).comp_div hs₀')]
  refine lt_of_le_of_lt (norm_oscCalcFun_le (C := ε / 2)
    (((vanishesAtInfty_C₀ f).comp_div hs').sub ((vanishesAtInfty_C₀ f).comp_div hs₀'))
    (by positivity) fun t => ?_) (by linarith)
  have ht : t / s = s₀ / s * (t / s₀) := by field_simp
  simpa only [Pi.sub_apply, ht] using key _ hc (t / s₀)

/-- Vault `oscillator_functional_calculus_properties`, item 3: `R(g) f(B) R(g)⁻¹ = f(B)`. -/
theorem R_mul_oscCalc_mul_R_inv (g : V n ≃ₗᵢ[ℝ] V n) (f : C₀(ℝ, ℂ)) :
    R g * oscCalc n f * R g⁻¹ = oscCalc n f := by
  have hs := summable_block (n := n) (vanishesAtInfty_C₀ f)
  rw [oscCalc_apply, oscCalcFun, ← hs.tsum_mul_left, ← (hs.mul_left (R g)).tsum_mul_right]
  congr 1
  funext k
  rw [block_eq, R_blk_R_inv]

/-- Vault `oscillator_functional_calculus_properties`, item 4: `f(B)` maps `E_k` into itself. -/
theorem oscCalc_mem_E (f : C₀(ℝ, ℂ)) {k : ℕ} {ξ : ℋ n} (hξ : ξ ∈ E n k) :
    oscCalc n f ξ ∈ E n k := by
  rw [oscCalc_apply, oscCalcFun_apply_of_mem f hξ, block_eq]
  exact blk_apply_mem _ _ k ξ

theorem P_oscCalcFun (f : C₀(ℝ, ℂ)) (k : ℕ) (ξ : ℋ n) :
    P n k (oscCalcFun n f ξ) = block n f k ξ := by
  have h := ((hasSum_oscCalcFun_apply f ξ).mapL (P n k)).unique
    (hasSum_single (f := fun j => P n k (block n f j ξ)) k fun j hj => by
      rw [block_eq]; exact P_apply_eq_zero (Ne.symm hj) (blk_apply_mem _ _ j ξ))
  rw [h, block_eq, P_eq_self (blk_apply_mem _ _ k ξ)]

/-- `P_k (Bχ) = B P_k χ` for every Schwartz function `χ`. -/
theorem P_toLp_B (k : ℕ) (χ : 𝓢(V n, Λ n)) :
    P n k ((B n χ).toLp 2) = BE n k (χ.toLp 2) := by
  refine ext_inner_left ℂ fun η => ?_
  rw [P, ← Submodule.inner_starProjection_left_eq_right, ← P, ← toLp_lift, ← inner_B_toLp,
    ← BE_apply]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_BE k) η _

theorem eq_of_P_eq {v w : ℋ n} (h : ∀ k, P n k v = P n k w) : v = w := by
  rw [← sub_eq_zero]
  have hmem : v - w ∈ (⨆ k, E n k)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro k
    rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub]
    change P n k v - P n k w = 0
    rw [h k, sub_self]
  rw [← Submodule.orthogonal_closure, iSup_E_dense, Submodule.top_orthogonal_eq_bot] at hmem
  exact (Submodule.mem_bot ℂ).1 hmem

theorem exists_schwartz_of_mem_iSup {ξ : ℋ n} (hξ : ξ ∈ ⨆ k, E n k) :
    ∃ φ : 𝓢(V n, Λ n), φ.toLp 2 volume = ξ := by
  induction hξ using Submodule.iSup_induction' with
  | mem k x hx => exact exists_schwartz_of_mem_E hx
  | zero => exact ⟨0, map_zero (toL2 n)⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, rfl⟩ := hx
    obtain ⟨ψ, rfl⟩ := hy
    exact ⟨φ + ψ, map_add (toL2 n) φ ψ⟩

theorem evenPart_mul_id {f h : ℝ → ℂ} (hfh : ∀ t, h t = t * f t) (t : ℝ) :
    evenPart h t = t * oddPart f t := by
  simp only [evenPart, oddPart, hfh]; push_cast; ring

theorem oddPart_mul_id {f h : ℝ → ℂ} (hfh : ∀ t, h t = t * f t) (t : ℝ) :
    oddPart h t = t * evenPart f t := by
  simp only [evenPart, oddPart, hfh]; push_cast; ring

/-- `h(B) = B f(B)` blockwise. -/
theorem block_mul_id {f h : ℝ → ℂ} (hfh : ∀ t, h t = t * f t) (k : ℕ) :
    block n h k = BE n k * block n f k := by
  rw [BE_eq, block_eq, block_eq, blk, blk, evenPart_mul_id hfh, oddPart_mul_id hfh]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [mul_add, mul_smul_comm, smul_mul_assoc, X_mul_P, X_mul_X hk, smul_smul]
    module

theorem block_mul_P (f : ℝ → ℂ) (k : ℕ) : block n f k * P n k = block n f k := blk_mul_P _ _ _

theorem block_mul_BE (f : ℝ → ℂ) (k : ℕ) : block n f k * BE n k = BE n k * block n f k := by
  simp only [BE_eq, block_eq, blk, add_mul, mul_add, smul_mul_smul_comm, X_mul_P, P_mul_X]
  module

/-- Vault `oscillator_functional_calculus_properties`, item 4: if `h(t) = t f(t)`, then
`h(B) ξ = B f(B) ξ = f(B) B ξ` for `ξ` in the span `𝒲` of
the `E_k` (`B f(B) ξ` is computed on the Schwartz representative `ψ` of `f(B) ξ`). -/
theorem oscCalc_mul_id (f h : C₀(ℝ, ℂ)) (hfh : ∀ t, h t = t * f t) {φ : 𝓢(V n, Λ n)}
    (hφ : φ.toLp 2 volume ∈ ⨆ k, E n k) :
    ∃ ψ : 𝓢(V n, Λ n), ψ.toLp 2 volume ∈ ⨆ k, E n k ∧ ψ.toLp 2 = oscCalc n f (φ.toLp 2) ∧
      oscCalc n h (φ.toLp 2) = (B n ψ).toLp 2 ∧
      oscCalc n h (φ.toLp 2) = oscCalc n f ((B n φ).toLp 2) := by
  have key : ∀ ξ ∈ ⨆ k, E n k, oscCalc n f ξ ∈ ⨆ k, E n k := by
    intro ξ hξ
    induction hξ using Submodule.iSup_induction' with
    | mem k x hx => exact Submodule.mem_iSup_of_mem k (oscCalc_mem_E f hx)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  have hmem := key _ hφ
  obtain ⟨ψ, hψ⟩ := exists_schwartz_of_mem_iSup hmem
  refine ⟨ψ, hψ ▸ hmem, hψ, eq_of_P_eq fun k => ?_, eq_of_P_eq fun k => ?_⟩
  · rw [oscCalc_apply, P_oscCalcFun, P_toLp_B, hψ, ← BE_mul_P, mul_apply_eq_comp, oscCalc_apply,
      P_oscCalcFun, ← mul_apply_eq_comp, ← block_mul_id hfh]
  · rw [oscCalc_apply, P_oscCalcFun, oscCalc_apply, P_oscCalcFun, ← block_mul_P f k,
      mul_apply_eq_comp, P_toLp_B, ← mul_apply_eq_comp, block_mul_BE, ← block_mul_id hfh]

end IndexTheory.Analysis.Oscillator
