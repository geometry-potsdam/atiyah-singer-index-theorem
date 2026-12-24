/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

/-!
# Fourier multipliers, multiplication operators and dilations on `L²(ℝⁿ)`

Vault: `definitions/fourier_multipliers.md`, `statements/fourier_multiplier_estimates.md`
(items 1–5, without the statements involving the complex conjugation `J`),
`proofs/fourier_multiplier_estimates_proof.md`.

## Model

* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and `L²(ℝⁿ)` is
  `MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))` (local notation `L²(n)`).
* `mulOp φ` is the multiplication operator `M_φ` by a bounded continuous function `φ`.
* `symbolOp h = 𝓕⁻ ∘ M_h ∘ 𝓕`, where `𝓕` is Mathlib's unitary Fourier transform on `L²`
  (`MeasureTheory.Lp.fourierTransformₗᵢ`), which uses the kernel `e^{-2πi⟨x,ξ⟩}`.
* **Normalization** (campaign design decision 3). The vault uses Taylor's Fourier transform with
  kernel `(2π)^{-n/2} e^{-i⟨x,ξ⟩}`, for which `D_j = -i∂_j` has symbol `ξ_j`. In Mathlib's
  variables `D_j` has symbol `2πξ_j`. Hence the vault's `g(D)` is
  `fourierMult g := symbolOp (g(2π ·))`, and `g(εD)` is `fourierMult (rescale ε g)`.
  The bridge lemmas `fourierMult_toLp` (agreement with Mathlib's Schwartz-space Fourier
  multipliers), `schwartzFourierMult_coord` (`ξ_j(D) = -i∂_j`), `schwartzFourierMult_normSq`
  (`|ξ|²(D) = -Δ`) and `fourierMult_gaussian_ae_eq` (`e^{-b|ξ|²}(D) = e^{bΔ}` is convolution with
  the heat kernel `(4πb)^{-n/2} e^{-|x|²/4b}`) record that this is the right scaling.
* `dilation λ` is `U_λ ψ (x) = λ^{-n/2} ψ(x/λ)` for `λ > 0` (and the identity for `λ ≤ 0`, a
  junk value).

## Deviations

* The vault's `g(εD)` is written `fourierMult (rescale ε g)`, the vault's `φ(λ·)` is
  `rescale λ φ`.
* Functions in `C₀(ℝⁿ)` enter the operators through `ZeroAtInftyContinuousMap.toBCF`.
* `U_λ` is defined for all real `λ` (junk value `1` for `λ ≤ 0`); all statements assume `0 < λ`.
* Item 2's "`U_λ` is unitary" is `dilation_mem_unitary`; `U_λ⁻¹ = U_{1/λ}` is
  `dilation_inv_comp_dilation` / `dilation_comp_dilation_inv`.
* No hypothesis `n ≥ 1` is needed anywhere (for `n = 0` everything holds trivially).
* `gaussianBCF n b` is the symbol `e^{-b|ξ|²}`, total in `b` (junk value `1` for `b < 0`).
* The heat-kernel formula (vault `mehler_formula`, last sentence) is proved for every `f ∈ L²`
  (`fourierMult_gaussian_ae_eq`), which contains the vault's `L¹ ∩ L²` and Schwartz cases.

## Proof routes (all proofs are complete)

* **Lemma A** (`fourier_Lp_ae_eq`, `fourierInv_Lp_ae_eq`): on `L¹ ∩ L²` the unitary Fourier
  transform is the Fourier integral. Proof by pairing with test functions through Mathlib's
  tempered distributions and `ae_eq_of_integral_contDiff_smul_eq`.
* **Item 3** (compactness): Hilbert–Schmidt criterion `isCompactOperator_of_sum_sq_le` (bounded
  partial sums of `‖T bᵢ‖²` along an arbitrary Hilbert basis ⇒ compact; finite-rank truncations
  and Cauchy–Schwarz). For `a, h ∈ C_c`, `M_a 𝓕^{±1} M_h` satisfies it by Lemma A and Bessel's
  inequality (`sum_sq_mulOp_comp_comp_mulOp_le`); then cutoffs (`tendsto_mul_cutoff`) and
  closedness of compact operators. No `L²`-kernel theory and no adjoint argument are needed.
* **Kernel representation** (`symbolOp_ae_eq_integral`): for `h ∈ L¹ ∩ L²`, `h(D)` is
  convolution with `𝓕⁻ h`, for every `f ∈ L²` (from Lemma A and unitarity).
* **Item 4**: Young/Schur bound `lintegral_conv_sq_le` (`‖m ⋆ g‖₂ ≤ ‖m‖₁ ‖g‖₂`) gives
  `‖[h(D), M_χ]‖ ≤ ∫ |𝓕⁻ h(z)| ω_χ(z) dz` (`norm_commutator_le`) with the modulus of continuity
  `ω_χ`; the scaling identity of item 2 (`norm_commutator_rescale_le`) and dominated convergence
  give the limit for Schwartz `h`; density of Schwartz functions in `C₀`
  (`exists_schwartz_near`, by cutoff and mollification) concludes.
-/

noncomputable section

open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal NNReal SchwartzMap ZeroAtInfty BoundedContinuousFunction InnerProductSpace
  Convolution

namespace IndexTheory.Analysis.FourierMult

/-- `L²(ℝⁿ)`. -/
local notation "L²(" n ")" =>
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

variable {n : ℕ}

/-! ### Hilbert–Schmidt criterion for compactness -/

section HilbertSchmidt

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The truncation `T ∘ P_s` of an operator along a finite part `s` of a Hilbert basis. -/
def hsTruncation (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] K) (s : Finset ι) : H →L[ℂ] K :=
  ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (T (b i))

omit [CompleteSpace K] in
theorem hsTruncation_apply (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] K) (s : Finset ι) (x : H) :
    hsTruncation b T s x = ∑ i ∈ s, ⟪b i, x⟫_ℂ • T (b i) := by
  simp [hsTruncation]

omit [CompleteSpace K] in
theorem isCompactOperator_hsTruncation (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] K)
    (s : Finset ι) : IsCompactOperator (hsTruncation b T s) := by
  classical
  unfold hsTruncation
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, FunLike.coe_add]
    refine IsCompactOperator.add ?_ ih
    have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (T (b i)))
    convert h using 1
    ext x
    simp

omit [CompleteSpace K] in
theorem norm_sub_hsTruncation_le (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] K)
    (hT : Summable fun i ↦ ‖T (b i)‖ ^ 2) (s : Finset ι) :
    ‖T - hsTruncation b T s‖ ≤ √(∑' i, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  set c : ι → ℂ := fun i ↦ ⟪b i, x⟫_ℂ with hc
  have hT' : HasSum (fun i ↦ c i • T (b i)) (T x) := by
    have := (b.hasSum_repr x).mapL T
    simpa [c, b.repr_apply_apply] using this
  have hS : HasSum (fun i ↦ if i ∈ s then 0 else c i • T (b i))
      ((T - hsTruncation b T s) x) := by
    have h2 : HasSum (fun i ↦ if i ∈ s then c i • T (b i) else 0)
        (∑ i ∈ s, c i • T (b i)) := by
      convert hasSum_sum_of_ne_finset_zero (s := s)
        (f := fun i ↦ if i ∈ s then c i • T (b i) else 0) (fun i hi ↦ ite_eq_right hi) using 1
      · exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
      · infer_instance
    convert hT'.sub h2 using 1
    · ext i
      split_ifs <;> simp
    · rw [sub_apply, hsTruncation_apply]
  refine le_of_tendsto' hS.norm fun t ↦ ?_
  set u : ι → ℝ := fun i ↦ if i ∈ s then 0 else ‖c i‖ with hu
  set v : ι → ℝ := fun i ↦ if i ∈ s then 0 else ‖T (b i)‖ with hv
  have hu2 : ∑ i ∈ t, u i ^ 2 ≤ ‖x‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (b.orthonormal.sum_inner_products_le x)
    by_cases hi : i ∈ s <;> simp [u, hi, c]
  have hv2 : ∑ i ∈ t, v i ^ 2 ≤ ∑' i, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
    have h1 : ∑ i ∈ t, v i ^ 2 ≤ ∑ i ∈ t ∪ s, v i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ ↦ sq_nonneg _)
    have h2 : ∑ i ∈ t ∪ s, v i ^ 2 =
        ∑ i ∈ t ∪ s, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
      have h3 : ∑ i ∈ t ∪ s, (if i ∈ s then ‖T (b i)‖ ^ 2 else 0) =
          ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
      rw [← h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s <;> simp [v, hi]
    have h4 : ∑ i ∈ t ∪ s, ‖T (b i)‖ ^ 2 ≤ ∑' i, ‖T (b i)‖ ^ 2 :=
      hT.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)
    linarith
  calc ‖∑ i ∈ t, (if i ∈ s then 0 else c i • T (b i))‖
      ≤ ∑ i ∈ t, ‖(if i ∈ s then 0 else c i • T (b i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ t, u i * v i := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ s <;> simp [u, v, hi, norm_smul]
    _ ≤ √(∑ i ∈ t, u i ^ 2) * √(∑ i ∈ t, v i ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(‖x‖ ^ 2) * √(∑' i, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
        gcongr
    _ = √(∑' i, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2) * ‖x‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), mul_comm]

/-- **Hilbert–Schmidt criterion.** An operator whose Hilbert–Schmidt sums
`∑_{i ∈ s} ‖T bᵢ‖²` along a Hilbert basis are bounded is compact. -/
theorem isCompactOperator_of_sum_sq_le (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] K) (C : ℝ)
    (hC : ∀ s : Finset ι, ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ C) : IsCompactOperator T := by
  have hT : Summable fun i ↦ ‖T (b i)‖ ^ 2 := summable_of_sum_le (fun i ↦ sq_nonneg _) hC
  refine isCompactOperator_of_tendsto (l := atTop) (F := hsTruncation b T) ?_
    (Eventually.of_forall (isCompactOperator_hsTruncation b T))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_) (g := fun s : Finset ι ↦
    √(∑' i, ‖T (b i)‖ ^ 2 - ∑ i ∈ s, ‖T (b i)‖ ^ 2)) ?_
  · rw [norm_sub_rev]
    exact norm_sub_hsTruncation_le b T hT s
  · have h2 := (tendsto_const_nhds (x := ∑' i, ‖T (b i)‖ ^ 2)).sub hT.hasSum
    rw [sub_self] at h2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3

end HilbertSchmidt

/-! ### Definitions -/

/-- Rescaling of a bounded continuous function: `rescale c φ = φ(c ·)`. -/
def rescale (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : EuclideanSpace ℝ (Fin n) →ᵇ ℂ :=
  φ.compContinuous ⟨fun x ↦ c • x, by fun_prop⟩

@[simp]
theorem rescale_apply (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    rescale c φ x = φ (c • x) :=
  rfl

/-- A bounded continuous function as an element of `L^∞`. -/
def toLinfty (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)).toLp φ

theorem norm_toLinfty_le (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : ‖toLinfty φ‖ ≤ ‖φ‖ := by
  rw [toLinfty, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x)
  · exact φ.continuous.aestronglyMeasurable

/-- The multiplication operator `M_φ` on `L²(ℝⁿ)` by a bounded continuous function `φ`
(vault `fourier_multipliers`, item 1). -/
def mulOp (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : L²(n) →L[ℂ] L²(n) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (toLinfty φ • f : L²(n))
      map_add' := fun _ _ ↦ Lp.add_smul _ _ _
      map_smul' := fun c f ↦ (Lp.smul_comm c (toLinfty φ) f).symm }
    ‖φ‖ (fun _ ↦ (Lp.norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_toLinfty_le φ) (norm_nonneg _)))

theorem coeFn_mulOp (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (f : L²(n)) :
    (mulOp φ f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x ↦ φ x * f x := by
  change ((toLinfty φ • f : L²(n)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (toLinfty φ) f,
    MemLp.coeFn_toLp (memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun x ↦ φ.norm_coe_le_norm x))] with x hx h2
  rw [hx, Pi.smul_apply', toLinfty, h2, smul_eq_mul]

/-- Two operators on `L²` agree if they agree almost everywhere on every vector. -/
theorem ext_ae {A B : L²(n) →L[ℂ] L²(n)}
    (h : ∀ f : L²(n), (A f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] B f) : A = B :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext (h f)

theorem inner_L2_eq (f g : L²(n)) : ⟪f, g⟫_ℂ = ∫ x, (starRingEnd ℂ) (f x) * g x := by
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply, mul_comm]

/-- The Fourier transform on `L²(ℝⁿ)` (Mathlib's normalization, Plancherel unitary). -/
abbrev fourierL2 (n : ℕ) : L²(n) ≃ₗᵢ[ℂ] L²(n) :=
  Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ

/-- The Fourier transform on `L²(ℝⁿ)` as a continuous linear map. -/
abbrev fourierL2CLM (n : ℕ) : L²(n) →L[ℂ] L²(n) :=
  ((fourierL2 n : L²(n) ≃ₗᵢ[ℂ] L²(n)) : L²(n) →L[ℂ] L²(n))

/-- The inverse Fourier transform on `L²(ℝⁿ)` as a continuous linear map. -/
abbrev fourierInvL2CLM (n : ℕ) : L²(n) →L[ℂ] L²(n) :=
  (((fourierL2 n).symm : L²(n) ≃ₗᵢ[ℂ] L²(n)) : L²(n) →L[ℂ] L²(n))

/-- The Fourier multiplier with symbol `h` in Mathlib's frequency variable:
`symbolOp h = 𝓕⁻ ∘ M_h ∘ 𝓕`. -/
def symbolOp (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : L²(n) →L[ℂ] L²(n) :=
  fourierInvL2CLM n ∘L mulOp h ∘L fourierL2CLM n

/-- The Fourier multiplier `g(D)` of the vault (`fourier_multipliers`, item 2), with
`D_j = -i∂_j`: in Mathlib's normalization of `𝓕`, the symbol is `ξ ↦ g(2πξ)`. The vault's
`g(εD)` is `fourierMult (rescale ε g)`. -/
def fourierMult (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : L²(n) →L[ℂ] L²(n) :=
  symbolOp (rescale (2 * Real.pi) g)

theorem map_smul_volume {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) volume =
      ENNReal.ofReal |(c ^ n)⁻¹| • volume := by
  rw [Measure.map_addHaar_smul volume hc, finrank_euclideanSpace_fin]

theorem quasiMeasurePreserving_smul_volume {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hc

theorem eLpNorm_comp_smul {c : ℝ} (hc : c ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x ↦ f (c • x)) 2 volume =
      ENNReal.ofReal |(c ^ n)⁻¹| ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have hmeas : AEStronglyMeasurable f (Measure.map (fun x ↦ c • x) volume) := by
    rw [map_smul_volume hc]; exact hf.smul_measure _
  have := eLpNorm_map_measure (p := 2) hmeas (measurable_const_smul c).aemeasurable
  rw [map_smul_volume hc, eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf] at this
  change eLpNorm (f ∘ fun x ↦ c • x) 2 volume = _
  rw [← this]
  norm_num

theorem memLp_comp_smul {c : ℝ} (hc : c ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2) : MemLp (fun x ↦ f (c • x)) 2 := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_comp_smul hc hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top

/-- Composition with `x ↦ c • x` on `L²` (linear map, `c ≠ 0`). -/
def compSmulₗ (c : ℝ) (hc : c ≠ 0) : L²(n) →ₗ[ℂ] L²(n) where
  toFun f := (memLp_comp_smul hc (Lp.memLp f)).toLp (fun x ↦ f (c • x))
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [(quasiMeasurePreserving_smul_volume hc).tendsto_ae.eventually
      (Lp.coeFn_add f g)] with x hx
    simpa using hx
  map_smul' a f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [(quasiMeasurePreserving_smul_volume hc).tendsto_ae.eventually
      (Lp.coeFn_smul a f)] with x hx
    simpa using hx

theorem coeFn_compSmulₗ {c : ℝ} (hc : c ≠ 0) (f : L²(n)) :
    (compSmulₗ c hc f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x ↦ f (c • x) :=
  (memLp_comp_smul hc (Lp.memLp f)).coeFn_toLp

theorem norm_compSmulₗ {c : ℝ} (hc : c ≠ 0) (f : L²(n)) :
    ‖compSmulₗ c hc f‖ = (|(c ^ n)⁻¹| ^ (1 / 2 : ℝ)) * ‖f‖ := by
  change ‖(memLp_comp_smul hc (Lp.memLp f)).toLp (fun x ↦ f (c • x))‖ = _
  rw [Lp.norm_toLp, eLpNorm_comp_smul hc (Lp.aestronglyMeasurable f), ENNReal.toReal_mul,
    Lp.norm_def, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The dilation `U_λ ψ(x) = λ^{-n/2} ψ(x/λ)` as a continuous linear map, for `λ ≠ 0`. -/
def dilationCLM (n : ℕ) (l : ℝ) (hl : l ≠ 0) : L²(n) →L[ℂ] L²(n) :=
  LinearMap.mkContinuous (((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • compSmulₗ l⁻¹ (inv_ne_zero hl))
    (|l ^ (-(n : ℝ) / 2)| * |((l⁻¹) ^ n)⁻¹| ^ (1 / 2 : ℝ)) fun f ↦ by
      rw [LinearMap.smul_apply, norm_smul, norm_compSmulₗ, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc]

theorem coeFn_dilationCLM {l : ℝ} (hl : l ≠ 0) (f : L²(n)) :
    (dilationCLM n l hl f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * f (l⁻¹ • x) := by
  change ((((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • compSmulₗ l⁻¹ (inv_ne_zero hl) f : L²(n)) :
    EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ))
    (compSmulₗ l⁻¹ (inv_ne_zero hl) f), coeFn_compSmulₗ (inv_ne_zero hl) f] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

theorem norm_dilationCLM {l : ℝ} (hl : 0 < l) (f : L²(n)) : ‖dilationCLM n l hl.ne' f‖ = ‖f‖ := by
  change ‖(((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • compSmulₗ l⁻¹ (inv_ne_zero hl.ne') f : L²(n))‖ = _
  rw [norm_smul, norm_compSmulₗ, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  have : |l ^ (-(n : ℝ) / 2)| * |((l⁻¹) ^ n)⁻¹| ^ (1 / 2 : ℝ) = 1 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), abs_of_pos (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl,
      show -(n : ℝ) / 2 + n * (1 / 2) = 0 by ring, Real.rpow_zero]
  rw [this, one_mul]

theorem dilation_const_mul {l : ℝ} (hl : 0 < l) :
    ((l⁻¹) ^ (-(n : ℝ) / 2) : ℝ) * l ^ (-(n : ℝ) / 2) = 1 := by
  rw [Real.inv_rpow hl.le, inv_mul_cancel₀ (by positivity)]

theorem dilationCLM_inv_comp {l : ℝ} (hl : 0 < l) :
    dilationCLM n l⁻¹ (inv_ne_zero hl.ne') ∘L dilationCLM n l hl.ne' =
      ContinuousLinearMap.id ℂ _ := by
  refine ext_ae fun f ↦ ?_
  have hq := (quasiMeasurePreserving_smul_volume (n := n)
    (inv_ne_zero (inv_ne_zero hl.ne'))).tendsto_ae.eventually (coeFn_dilationCLM hl.ne' f)
  filter_upwards [coeFn_dilationCLM (inv_ne_zero hl.ne') (dilationCLM n l hl.ne' f), hq]
    with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2, ContinuousLinearMap.id_apply]
  simp only [inv_inv, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, dilation_const_mul hl, Complex.ofReal_one, one_mul]

/-- The dilation `U_λ ψ(x) = λ^{-n/2} ψ(x/λ)` as a linear isometry equivalence, for `0 < λ`
(vault `fourier_multipliers`, item 3). -/
def dilationEquiv (n : ℕ) (l : ℝ) (hl : 0 < l) : L²(n) ≃ₗᵢ[ℂ] L²(n) where
  toFun := dilationCLM n l hl.ne'
  invFun := dilationCLM n l⁻¹ (inv_ne_zero hl.ne')
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by
    simpa using congr($(dilationCLM_inv_comp hl) f)
  right_inv f := by
    simpa using congr($(dilationCLM_inv_comp (inv_pos.2 hl)) f)
  norm_map' := norm_dilationCLM hl

theorem coeFn_dilationEquiv (l : ℝ) (hl : 0 < l) (f : L²(n)) :
    (dilationEquiv n l hl f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * f (l⁻¹ • x) :=
  coeFn_dilationCLM hl.ne' f

/-- The dilation `U_λ` (vault `fourier_multipliers`, item 3); junk value `1` for `λ ≤ 0`. -/
def dilation (n : ℕ) (l : ℝ) : L²(n) →L[ℂ] L²(n) :=
  if hl : 0 < l then (dilationEquiv n l hl).toContinuousLinearEquiv.toContinuousLinearMap
  else ContinuousLinearMap.id ℂ _

/-! ### The `L²` Fourier transform of integrable functions -/

/-- Fubini for the Fourier transform: `∫ 𝓕ψ · f = ∫ ψ · 𝓕f` for Schwartz `ψ` and integrable
`f`. -/
theorem integral_fourier_smul_eq_of_integrable (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    ∫ x, 𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x • f x = ∫ ξ, ψ ξ • 𝓕 f ξ := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ (EuclideanSpace ℝ (Fin n)))
    Real.continuous_fourierChar continuous_inner ψ.integrable hf
  convert this using 4
  simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
    innerₗ_apply_apply, real_inner_comm]

/-- Fubini for the inverse Fourier transform. -/
theorem integral_fourierInv_smul_eq_of_integrable (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f) :
    ∫ x, 𝓕⁻ (ψ : EuclideanSpace ℝ (Fin n) → ℂ) x • f x = ∫ ξ, ψ ξ • 𝓕⁻ f ξ := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := -innerₗ (EuclideanSpace ℝ (Fin n)))
    Real.continuous_fourierChar continuous_inner.neg ψ.integrable hf
  convert this using 4
  simp only [Real.fourierInv_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
    LinearMap.neg_apply, innerₗ_apply_apply, real_inner_comm, neg_neg]

/-- **Lemma A.** On `L² ∩ L¹`, the unitary Fourier transform is given by the Fourier integral. -/
theorem fourier_Lp_ae_eq (f : L²(n)) (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    (fourierL2 n f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierL2 n f)).locallyIntegrable (by norm_num)) ?_ ?_
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp g_smooth
  set ψ := hg₁.toSchwartzMap hg₂
  have h1 : ∫ x, g x • (fourierL2 n f) x = Lp.toTemperedDistribution (fourierL2 n f) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ψ, Complex.real_smul]
  have h2 : Lp.toTemperedDistribution (fourierL2 n f) ψ = 𝓕 (Lp.toTemperedDistribution f) ψ := by
    rw [Lp.fourier_toTemperedDistribution_eq f]
    rfl
  rw [h1, h2, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have h3 : ∫ x, (𝓕 ψ) x • f x = ∫ ξ, ψ ξ • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    rw [SchwartzMap.fourier_coe]
    exact integral_fourier_smul_eq_of_integrable ψ hf
  rw [h3]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ψ, Complex.real_smul]

/-- **Lemma A** for the inverse Fourier transform. -/
theorem fourierInv_Lp_ae_eq (f : L²(n)) (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    ((fourierL2 n).symm f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      𝓕⁻ (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((fourierL2 n).symm f)).locallyIntegrable (by norm_num)) ?_ ?_
  · have hc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf
    rw [show 𝓕⁻ (f : EuclideanSpace ℝ (Fin n) → ℂ) = fun w ↦ 𝓕 (f : _ → ℂ) (-w) from
      funext (Real.fourierInv_eq_fourier_neg _)]
    exact (hc.comp continuous_neg).locallyIntegrable
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp g_smooth
  set ψ := hg₁.toSchwartzMap hg₂
  have h1 : ∫ x, g x • ((fourierL2 n).symm f) x =
      Lp.toTemperedDistribution ((fourierL2 n).symm f) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ψ, Complex.real_smul]
  have h2 : Lp.toTemperedDistribution ((fourierL2 n).symm f) ψ =
      𝓕⁻ (Lp.toTemperedDistribution f) ψ := by
    rw [Lp.fourierInv_toTemperedDistribution_eq f]
    rfl
  rw [h1, h2, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have h3 : ∫ x, (𝓕⁻ ψ) x • f x = ∫ ξ, ψ ξ • 𝓕⁻ (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
    rw [SchwartzMap.fourierInv_coe]
    exact integral_fourierInv_smul_eq_of_integrable ψ hf
  rw [h3]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ψ, Complex.real_smul]

/-! ### Hilbert–Schmidt bounds for `M_a ∘ 𝓕^{±1} ∘ M_h` -/

theorem norm_sq_L2_eq_integral (u : L²(n)) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪u, u⟫_ℂ = ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [inner_self_eq_norm_sq_to_K]; simp
  exact_mod_cast h1.trans h2

theorem integral_norm_sq_eq_of_memLp {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf, norm_sq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Hilbert–Schmidt bound for `M_a ∘ U ∘ M_h`, when `U` is given on `L¹ ∩ L²` by an integral
operator whose kernel has modulus one (e.g. `U = 𝓕^{±1}`). -/
theorem sum_sq_mulOp_comp_comp_mulOp_le (U : L²(n) →L[ℂ] L²(n))
    (χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ)
    (hχ : ∀ ξ x, ‖χ ξ x‖ = 1) (hχc : ∀ ξ, Continuous (χ ξ))
    (hU : ∀ u : L²(n), Integrable (u : EuclideanSpace ℝ (Fin n) → ℂ) →
      (U u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ ∫ x, χ ξ x * u x)
    (a h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (ha : MemLp a 2) (hh : MemLp h 2)
    {ι : Type*} (b : HilbertBasis ι ℂ L²(n)) (s : Finset ι) :
    ∑ i ∈ s, ‖(mulOp a ∘L U ∘L mulOp h) (b i)‖ ^ 2 ≤
      (eLpNorm a 2 volume).toReal ^ 2 * (eLpNorm h 2 volume).toReal ^ 2 := by
  have hw : ∀ ξ, MemLp (fun x ↦ (starRingEnd ℂ) (χ ξ x * h x)) 2 volume := by
    intro ξ
    refine hh.congr_norm ?_ (ae_of_all _ fun x ↦ by simp [hχ])
    exact (Complex.continuous_conj.comp ((hχc ξ).mul h.continuous)).aestronglyMeasurable
  set w : EuclideanSpace ℝ (Fin n) → L²(n) := fun ξ ↦ (hw ξ).toLp _ with hw_def
  have hwn : ∀ ξ, ‖w ξ‖ = (eLpNorm h 2 volume).toReal := by
    intro ξ
    rw [hw_def, Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae (hw ξ).aestronglyMeasurable hh.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [hχ])
  have hinner : ∀ i ξ, ⟪w ξ, b i⟫_ℂ = ∫ x, χ ξ x * (h x * b i x) := by
    intro i ξ
    rw [inner_L2_eq]
    refine integral_congr_ae ?_
    filter_upwards [(hw ξ).coeFn_toLp] with x hx
    rw [hx]
    simp only [map_mul, Complex.conj_conj]
    ring
  have hint : ∀ i, Integrable ((mulOp h (b i) : L²(n)) : EuclideanSpace ℝ (Fin n) → ℂ) := by
    intro i
    have : Integrable (fun x ↦ h x * b i x) := hh.integrable_mul (Lp.memLp (b i))
    exact this.congr (coeFn_mulOp h (b i)).symm
  have hae : ∀ i, ((mulOp a ∘L U ∘L mulOp h) (b i) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ a ξ * ⟪w ξ, b i⟫_ℂ := by
    intro i
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_mulOp a (U (mulOp h (b i))), hU _ (hint i)] with ξ h1 h2
    rw [h1, h2, hinner]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp h (b i)] with x hx
    rw [hx]
  calc ∑ i ∈ s, ‖(mulOp a ∘L U ∘L mulOp h) (b i)‖ ^ 2
      = ∑ i ∈ s, ∫ ξ, ‖a ξ‖ ^ 2 * ‖⟪b i, w ξ⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_sq_L2_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hae i] with ξ hξ
        rw [hξ, norm_mul, mul_pow, norm_inner_symm]
    _ = ∫ ξ, ∑ i ∈ s, ‖a ξ‖ ^ 2 * ‖⟪b i, w ξ⟫_ℂ‖ ^ 2 := by
        rw [integral_finsetSum]
        intro i _
        refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
          (Lp.memLp ((mulOp a ∘L U ∘L mulOp h) (b i)))).congr ?_
        filter_upwards [hae i] with ξ hξ
        rw [hξ, norm_mul, mul_pow, norm_inner_symm]
    _ ≤ ∫ ξ, ‖a ξ‖ ^ 2 * (eLpNorm h 2 volume).toReal ^ 2 := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun ξ ↦ Finset.sum_nonneg fun i _ ↦ by positivity) ?_
          (ae_of_all _ fun ξ ↦ ?_)
        · exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha).mul_const _
        · dsimp only
          rw [← Finset.mul_sum, ← hwn ξ]
          exact mul_le_mul_of_nonneg_left (b.orthonormal.sum_inner_products_le (w ξ))
            (by positivity)
    _ = _ := by rw [integral_mul_const, integral_norm_sq_eq_of_memLp ha]

/-! ### Item 1: ⋆-homomorphism properties -/

/-- `M_1 = 1`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem mulOp_one : mulOp (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) = ContinuousLinearMap.id ℂ _ := by
  refine ext_ae fun f ↦ ?_
  filter_upwards [coeFn_mulOp 1 f] with x hx
  simp [hx]

/-- `M_{φψ} = M_φ M_ψ`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem mulOp_mul (φ ψ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    mulOp (φ * ψ) = mulOp φ ∘L mulOp ψ := by
  refine ext_ae fun f ↦ ?_
  filter_upwards [coeFn_mulOp (φ * ψ) f, coeFn_mulOp φ (mulOp ψ f), coeFn_mulOp ψ f]
    with x h1 h2 h3
  simp [h1, h2, h3, mul_assoc]

/-- `φ ↦ M_φ` is additive. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem mulOp_add (φ ψ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    mulOp (φ + ψ) = mulOp φ + mulOp ψ := by
  refine ext_ae fun f ↦ ?_
  filter_upwards [coeFn_mulOp (φ + ψ) f, coeFn_mulOp φ f, coeFn_mulOp ψ f,
    Lp.coeFn_add (mulOp φ f) (mulOp ψ f)] with x h1 h2 h3 h4
  rw [add_apply, h4, Pi.add_apply, h1, h2, h3,
    add_apply, add_mul]

/-- `φ ↦ M_φ` is complex linear. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem mulOp_smul (c : ℂ) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    mulOp (c • φ) = c • mulOp φ := by
  refine ext_ae fun f ↦ ?_
  filter_upwards [coeFn_mulOp (c • φ) f, coeFn_mulOp φ f,
    Lp.coeFn_smul c (mulOp φ f)] with x h1 h2 h3
  simp [h1, h2, h3, mul_assoc]

/-- `M_{φ̄} = M_φ*`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem mulOp_star (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    mulOp (star φ) = ContinuousLinearMap.adjoint (mulOp φ) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [inner_L2_eq, inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp (star φ) f, coeFn_mulOp φ g] with x h1 h2
  simp [h1, h2]
  ring

/-- `‖M_φ‖ ≤ ‖φ‖_∞`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem norm_mulOp_le (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : ‖mulOp φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- `φ ↦ M_φ` as a unital ⋆-homomorphism (vault `fourier_multiplier_estimates`, item 1). -/
def mulOpStarAlgHom (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →ᵇ ℂ) →⋆ₐ[ℂ] (L²(n) →L[ℂ] L²(n)) where
  toFun := mulOp
  map_one' := mulOp_one
  map_mul' := mulOp_mul
  map_zero' := by simpa using mulOp_smul (0 : ℂ) 0
  map_add' := mulOp_add
  commutes' c := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (mulOp_smul c (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)).trans (by rw [mulOp_one]; rfl)
  map_star' φ := mulOp_star φ

theorem rescale_one (c : ℝ) :
    rescale c (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) = 1 := by
  ext x; simp

theorem rescale_mul (c : ℝ) (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (g * h) = rescale c g * rescale c h := by
  ext x; simp

theorem rescale_add (c : ℝ) (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (g + h) = rescale c g + rescale c h := by
  ext x; simp

theorem rescale_smul (c : ℝ) (a : ℂ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (a • g) = a • rescale c g := by
  ext x; simp

theorem rescale_star (c : ℝ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (star g) = star (rescale c g) := by
  ext x; simp

theorem rescale_rescale (c d : ℝ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (rescale d g) = rescale (d * c) g := by
  ext x; simp [mul_smul]

theorem norm_rescale_le (c : ℝ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    ‖rescale c g‖ ≤ ‖g‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun _ ↦ g.norm_coe_le_norm _

theorem fourierInvCLM_comp_fourierCLM :
    fourierInvL2CLM n ∘L fourierL2CLM n = ContinuousLinearMap.id ℂ _ := by
  ext1 f; simp

theorem fourierCLM_comp_fourierInvCLM :
    fourierL2CLM n ∘L fourierInvL2CLM n = ContinuousLinearMap.id ℂ _ := by
  ext1 f; simp

theorem symbolOp_one : symbolOp (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) =
    ContinuousLinearMap.id ℂ _ := by
  rw [symbolOp, mulOp_one, ContinuousLinearMap.id_comp, fourierInvCLM_comp_fourierCLM]

theorem symbolOp_mul (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    symbolOp (g * h) = symbolOp g ∘L symbolOp h := by
  ext1 f
  simp [symbolOp, mulOp_mul]

theorem symbolOp_add (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    symbolOp (g + h) = symbolOp g + symbolOp h := by
  simp [symbolOp, mulOp_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem symbolOp_smul (c : ℂ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    symbolOp (c • g) = c • symbolOp g := by
  simp [symbolOp, mulOp_smul, ContinuousLinearMap.smul_comp]

theorem symbolOp_star (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    symbolOp (star g) = ContinuousLinearMap.adjoint (symbolOp g) := by
  simp only [symbolOp, ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, mulOp_star, ContinuousLinearMap.comp_assoc]

theorem norm_symbolOp_le (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : ‖symbolOp g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have h1 : ‖symbolOp g f‖ = ‖mulOp g (fourierL2CLM n f)‖ :=
    LinearIsometryEquiv.norm_map (fourierL2 n).symm (mulOp g (fourierL2CLM n f))
  have h2 : ‖fourierL2CLM n f‖ = ‖f‖ := LinearIsometryEquiv.norm_map (fourierL2 n) f
  rw [h1]
  calc _ ≤ ‖mulOp g‖ * ‖fourierL2CLM n f‖ := (mulOp g).le_opNorm _
    _ ≤ ‖g‖ * ‖f‖ := by
      rw [h2]; exact mul_le_mul_of_nonneg_right (norm_mulOp_le g) (norm_nonneg _)

/-- `1(D) = 1`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem fourierMult_one :
    fourierMult (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) = ContinuousLinearMap.id ℂ _ := by
  rw [fourierMult, rescale_one, symbolOp_one]

/-- `(gh)(D) = g(D) h(D)`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem fourierMult_mul (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    fourierMult (g * h) = fourierMult g ∘L fourierMult h := by
  rw [fourierMult, rescale_mul, symbolOp_mul]; rfl

/-- `g ↦ g(D)` is additive. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem fourierMult_add (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    fourierMult (g + h) = fourierMult g + fourierMult h := by
  rw [fourierMult, rescale_add, symbolOp_add]; rfl

/-- `g ↦ g(D)` is complex linear. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem fourierMult_smul (c : ℂ) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    fourierMult (c • g) = c • fourierMult g := by
  rw [fourierMult, rescale_smul, symbolOp_smul]; rfl

/-- `ḡ(D) = g(D)*`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem fourierMult_star (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    fourierMult (star g) = ContinuousLinearMap.adjoint (fourierMult g) := by
  rw [fourierMult, rescale_star, symbolOp_star]; rfl

/-- `‖g(D)‖ ≤ ‖g‖_∞`. Vault: `statements/fourier_multiplier_estimates.md`, item 1. -/
theorem norm_fourierMult_le (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : ‖fourierMult g‖ ≤ ‖g‖ :=
  (norm_symbolOp_le _).trans (norm_rescale_le _ _)

/-- `g ↦ g(D)` as a unital ⋆-homomorphism (vault `fourier_multiplier_estimates`, item 1). -/
def fourierMultStarAlgHom (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →ᵇ ℂ) →⋆ₐ[ℂ] (L²(n) →L[ℂ] L²(n)) where
  toFun := fourierMult
  map_one' := fourierMult_one
  map_mul' := fourierMult_mul
  map_zero' := by simpa using fourierMult_smul (0 : ℂ) 0
  map_add' := fourierMult_add
  commutes' c := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (fourierMult_smul c (1 : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)).trans
        (by rw [fourierMult_one]; rfl)
  map_star' g := fourierMult_star g

/-! ### Continuity in the symbol -/

/-- A function vanishing at infinity is small outside a large ball. -/
theorem exists_norm_lt_of_zeroAtInfty (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ R, ∀ x, R ≤ ‖x‖ → ‖g x‖ < δ := by
  have h := g.zero_at_infty'
  rw [← Metric.cobounded_eq_cocompact] at h
  have h2 := h.eventually (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm).eventually_iff.1 h2
  exact ⟨R, fun x hx ↦ by simpa using hR hx⟩

/-- `ε ↦ g(ε·)` is norm-continuous on `(0, ∞)` for `g ∈ C₀`. -/
theorem continuousOn_rescale (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    ContinuousOn (fun ε : ℝ ↦ rescale ε g.toBCF) (Set.Ioi 0) := by
  intro ε₀ hε₀
  rw [Set.mem_Ioi] at hε₀
  refine Metric.tendsto_nhdsWithin_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨R, hR⟩ := exists_norm_lt_of_zeroAtInfty g (show 0 < δ / 4 by positivity)
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous g) (δ / 2) (by positivity)
  set ρ := 2 * (|R| + 1) / ε₀ with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨min (ε₀ / 2) (η / (ρ + 1)), by positivity, fun ε _ hdist ↦ ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hdist
  have hε : ε₀ / 2 < ε := by linarith [abs_lt.1 hdist.1]
  have key : ∀ x, dist (rescale ε g.toBCF x) (rescale ε₀ g.toBCF x) ≤ δ / 2 := by
    intro x
    simp only [rescale_apply, ZeroAtInftyContinuousMap.toBCF_apply]
    by_cases hx : ‖x‖ ≤ ρ
    · refine (hηg ?_).le
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      calc |ε - ε₀| * ‖x‖ ≤ η / (ρ + 1) * ρ :=
            mul_le_mul hdist.2.le hx (norm_nonneg _) (by positivity)
        _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    · push Not at hx
      have h1 : R ≤ ‖ε • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have : ε₀ / 2 * ρ = |R| + 1 := by rw [hρ]; field_simp
        nlinarith [le_abs_self R, norm_nonneg x]
      have h2 : R ≤ ‖ε₀ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε₀.le]
        have : ε₀ * ρ = 2 * (|R| + 1) := by rw [hρ]; field_simp
        nlinarith [le_abs_self R, norm_nonneg x]
      calc dist (g (ε • x)) (g (ε₀ • x)) ≤ ‖g (ε • x)‖ + ‖g (ε₀ • x)‖ := dist_le_norm_add_norm _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add (hR _ h1).le (hR _ h2).le
        _ = δ / 2 := by ring
  exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 key)
    (half_lt_self hδ)

theorem fourierMult_sub (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    fourierMult (g - h) = fourierMult g - fourierMult h :=
  map_sub (fourierMultStarAlgHom n) g h

theorem mulOp_sub (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    mulOp (g - h) = mulOp g - mulOp h :=
  map_sub (mulOpStarAlgHom n) g h

theorem lipschitzWith_fourierMult :
    LipschitzWith 1 (fourierMult : (EuclideanSpace ℝ (Fin n) →ᵇ ℂ) → _) :=
  LipschitzWith.of_dist_le_mul fun g h ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← fourierMult_sub, NNReal.coe_one, one_mul]
    exact norm_fourierMult_le _

theorem lipschitzWith_mulOp :
    LipschitzWith 1 (mulOp : (EuclideanSpace ℝ (Fin n) →ᵇ ℂ) → _) :=
  LipschitzWith.of_dist_le_mul fun g h ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← mulOp_sub, NNReal.coe_one, one_mul]
    exact norm_mulOp_le _


/-! ### Item 2: dilations -/

theorem dilation_of_pos {l : ℝ} (hl : 0 < l) : dilation n l = dilationCLM n l hl.ne' := by
  rw [dilation, dite_eq_left hl]
  rfl

theorem coeFn_dilation {l : ℝ} (hl : 0 < l) (f : L²(n)) :
    (dilation n l f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * f (l⁻¹ • x) := by
  rw [dilation_of_pos hl]
  exact coeFn_dilationCLM hl.ne' f

/-- The dilation composed with a rescaling, almost everywhere. -/
theorem coeFn_dilation_comp_smul {l : ℝ} (hl : 0 < l) (f : L²(n)) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      dilation n l f (c • x) = ((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * f (l⁻¹ • c • x) :=
  (quasiMeasurePreserving_smul_volume hc).tendsto_ae.eventually (coeFn_dilation hl f)

/-- `U_λ` is unitary. Vault: `statements/fourier_multiplier_estimates.md`, item 2. -/
theorem dilation_mem_unitary {l : ℝ} (hl : 0 < l) :
    dilation n l ∈ unitary (L²(n) →L[ℂ] L²(n)) := by
  rw [dilation, dite_eq_left hl]
  exact (Unitary.linearIsometryEquiv.symm (dilationEquiv n l hl)).property

/-- `U_{1/λ} U_λ = 1`, i.e. `U_λ⁻¹ = U_{1/λ}`.
Vault: `statements/fourier_multiplier_estimates.md`, item 2. -/
theorem dilation_inv_comp_dilation {l : ℝ} (hl : 0 < l) :
    dilation n l⁻¹ ∘L dilation n l = ContinuousLinearMap.id ℂ _ := by
  refine ext_ae fun f ↦ ?_
  filter_upwards [coeFn_dilation (inv_pos.2 hl) (dilation n l f),
    coeFn_dilation_comp_smul hl f (inv_ne_zero (inv_ne_zero hl.ne'))] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2, ContinuousLinearMap.id_apply]
  simp only [inv_inv, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, dilation_const_mul hl, Complex.ofReal_one, one_mul]

/-- `U_λ U_{1/λ} = 1`, i.e. `U_λ⁻¹ = U_{1/λ}`.
Vault: `statements/fourier_multiplier_estimates.md`, item 2. -/
theorem dilation_comp_dilation_inv {l : ℝ} (hl : 0 < l) :
    dilation n l ∘L dilation n l⁻¹ = ContinuousLinearMap.id ℂ _ := by
  have := dilation_inv_comp_dilation (n := n) (inv_pos.2 hl)
  rwa [inv_inv] at this

/-- `U_λ⁻¹ M_φ U_λ = M_{φ(λ·)}`. Vault: `statements/fourier_multiplier_estimates.md`, item 2. -/
theorem dilation_conj_mulOp {l : ℝ} (hl : 0 < l) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    dilation n l⁻¹ ∘L mulOp φ ∘L dilation n l = mulOp (rescale l φ) := by
  refine ext_ae fun f ↦ ?_
  have hc : (l⁻¹)⁻¹ ≠ 0 := inv_ne_zero (inv_ne_zero hl.ne')
  filter_upwards [coeFn_dilation (inv_pos.2 hl) (mulOp φ (dilation n l f)),
    (quasiMeasurePreserving_smul_volume hc).tendsto_ae.eventually
      (coeFn_mulOp φ (dilation n l f)),
    coeFn_dilation_comp_smul hl f hc, coeFn_mulOp (rescale l φ) f] with x h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, h3, h4]
  simp only [inv_inv, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, rescale_apply]
  have hc' : (((l⁻¹) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((l ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, dilation_const_mul hl, Complex.ofReal_one]
  linear_combination (φ (l • x) * f x) * hc'

theorem fourier_const_mul (c : ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : 𝓕 (fun x ↦ c * g x) ξ = c * 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  congr 1
  ext x
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Fourier transform of a dilated function: `𝓕(ψ(l⁻¹·))(ξ) = lⁿ 𝓕ψ(lξ)`. -/
theorem fourier_comp_smul_inv {l : ℝ} (hl : 0 < l) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ ψ (l⁻¹ • x)) ξ = ((l ^ n : ℝ) : ℂ) * 𝓕 ψ (l • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun x ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • ψ (l⁻¹ • x)) l
  rw [finrank_euclideanSpace_fin] at h
  have h2 : ∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • ψ (l⁻¹ • x) =
      ((l ^ n : ℝ) : ℂ) * ∫ y, Real.fourierChar (-⟪l • y, ξ⟫_ℝ) • ψ (l⁻¹ • l • y) := by
    rw [h, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  rw [h2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul, real_inner_smul_left,
    real_inner_smul_right]

theorem fourierCLM_comp_dilation {l : ℝ} (hl : 0 < l) :
    fourierL2CLM n ∘L dilation n l = dilation n l⁻¹ ∘L fourierL2CLM n := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := EuclideanSpace ℝ (Fin n))
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have := hd.equalizer (fourierL2CLM n ∘L dilation n l).continuous
    (dilation n l⁻¹ ∘L fourierL2CLM n).continuous ?_
  · exact ContinuousLinearMap.ext (congrFun this)
  funext ψ
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  set f : L²(n) := ψ.toLp 2 with hf
  have hfi : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) :=
    ψ.integrable.congr (ψ.coeFn_toLp two_ne_zero volume).symm
  have hUfi : Integrable (dilation n l f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    refine Integrable.congr ?_ (coeFn_dilation hl f).symm
    refine (Integrable.comp_smul (hfi) (inv_ne_zero hl.ne')).const_mul _
  refine Lp.ext ?_
  have hF1 := fourier_Lp_ae_eq _ hUfi
  filter_upwards [hF1, coeFn_dilation (inv_pos.2 hl) (fourierL2CLM n f),
    (quasiMeasurePreserving_smul_volume (inv_ne_zero (inv_ne_zero hl.ne'))).tendsto_ae.eventually
      (fourier_Lp_ae_eq f hfi)] with ξ h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply]
  rw [show fourierL2CLM n (dilation n l f) = fourierL2 n (dilation n l f) from rfl, h1, h2,
    show fourierL2CLM n f = fourierL2 n f from rfl, h3,
    Real.fourier_congr_ae (coeFn_dilation hl f) ξ]
  simp only [inv_inv]
  rw [fourier_const_mul, fourier_comp_smul_inv hl, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.inv_rpow hl.le, ← Real.rpow_natCast, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
  ring_nf

theorem fourierInvCLM_comp_dilation {l : ℝ} (hl : 0 < l) :
    fourierInvL2CLM n ∘L dilation n l = dilation n l⁻¹ ∘L fourierInvL2CLM n := by
  have h := fourierCLM_comp_dilation (n := n) (inv_pos.2 hl)
  rw [inv_inv] at h
  -- `𝓕⁻ U_l = 𝓕⁻ U_l 𝓕 𝓕⁻ = 𝓕⁻ 𝓕 U_{l⁻¹} 𝓕⁻ = U_{l⁻¹} 𝓕⁻`
  calc fourierInvL2CLM n ∘L dilation n l
      = fourierInvL2CLM n ∘L (dilation n l ∘L fourierL2CLM n) ∘L fourierInvL2CLM n := by
        rw [ContinuousLinearMap.comp_assoc, fourierCLM_comp_fourierInvCLM,
          ContinuousLinearMap.comp_id]
    _ = fourierInvL2CLM n ∘L (fourierL2CLM n ∘L dilation n l⁻¹) ∘L fourierInvL2CLM n := by rw [h]
    _ = dilation n l⁻¹ ∘L fourierInvL2CLM n := by
        rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
          fourierInvCLM_comp_fourierCLM, ContinuousLinearMap.id_comp]

theorem dilation_conj_symbolOp {l : ℝ} (hl : 0 < l) (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    dilation n l⁻¹ ∘L symbolOp h ∘L dilation n l = symbolOp (rescale l⁻¹ h) := by
  have h1 := fourierInvCLM_comp_dilation (n := n) hl
  have hF := fourierCLM_comp_dilation (n := n) hl
  have h2 := dilation_conj_mulOp (n := n) (inv_pos.2 hl) h
  rw [inv_inv] at h2
  ext1 f
  have e1 := congr($hF f)
  have e2 := congr($h1 (mulOp h (dilation n l⁻¹ (fourierL2CLM n f))))
  have e3 := congr($h2 (fourierL2CLM n f))
  simp only [ContinuousLinearMap.comp_apply] at e1 e2 e3 ⊢
  simp only [symbolOp, ContinuousLinearMap.comp_apply]
  rw [e1, ← e2, e3]

/-- `U_λ⁻¹ g(D) U_λ = g(λ⁻¹D)`. Vault: `statements/fourier_multiplier_estimates.md`, item 2. -/
theorem dilation_conj_fourierMult {l : ℝ} (hl : 0 < l) (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    dilation n l⁻¹ ∘L fourierMult g ∘L dilation n l = fourierMult (rescale l⁻¹ g) := by
  rw [fourierMult, dilation_conj_symbolOp hl, fourierMult, rescale_rescale, rescale_rescale,
    mul_comm]

/-! ### Item 3: compactness -/

/-- `M_g ∘ 𝓕 ∘ M_φ` is Hilbert–Schmidt, hence compact, for `g, φ ∈ L²`. -/
theorem isCompactOperator_mulOp_comp_fourier_comp_mulOp (a h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)
    (ha : MemLp a 2) (hh : MemLp h 2) :
    IsCompactOperator (mulOp a ∘L fourierL2CLM n ∘L mulOp h) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ L²(n)
  refine isCompactOperator_of_sum_sq_le b _ _ (sum_sq_mulOp_comp_comp_mulOp_le (fourierL2CLM n)
    (fun ξ x ↦ (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)) (fun ξ x ↦ by simp)
    (fun ξ ↦ by fun_prop) (fun u hu ↦ ?_) a h ha hh b)
  filter_upwards [fourier_Lp_ae_eq u hu] with ξ hξ
  rw [show fourierL2CLM n u = fourierL2 n u from rfl, hξ, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul]

/-- `M_g ∘ 𝓕⁻ ∘ M_φ` is Hilbert–Schmidt, hence compact, for `g, φ ∈ L²`. -/
theorem isCompactOperator_mulOp_comp_fourierInv_comp_mulOp
    (a h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (ha : MemLp a 2) (hh : MemLp h 2) :
    IsCompactOperator (mulOp a ∘L fourierInvL2CLM n ∘L mulOp h) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ L²(n)
  refine isCompactOperator_of_sum_sq_le b _ _ (sum_sq_mulOp_comp_comp_mulOp_le (fourierInvL2CLM n)
    (fun ξ x ↦ (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ)) (fun ξ x ↦ by simp)
    (fun ξ ↦ by fun_prop) (fun u hu ↦ ?_) a h ha hh b)
  filter_upwards [fourierInv_Lp_ae_eq u hu] with ξ hξ
  rw [show fourierInvL2CLM n u = (fourierL2 n).symm u from rfl, hξ, Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul]

theorem isCompactOperator_symbolOp_comp_mulOp_of_memLp (g φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)
    (hg : MemLp g 2) (hφ : MemLp φ 2) : IsCompactOperator (symbolOp g ∘L mulOp φ) := by
  have h := (isCompactOperator_mulOp_comp_fourier_comp_mulOp g φ hg hφ).clm_comp
    (fourierInvL2CLM n)
  convert h using 1
  rfl

theorem isCompactOperator_mulOp_comp_symbolOp_of_memLp (g φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ)
    (hg : MemLp g 2) (hφ : MemLp φ 2) : IsCompactOperator (mulOp φ ∘L symbolOp g) := by
  have h := (isCompactOperator_mulOp_comp_fourierInv_comp_mulOp φ g hφ hg).comp_clm
    (fourierL2CLM n)
  convert h using 1
  rfl

/-- A continuous cutoff function: `1` on the closed ball of radius `R`, `0` outside the ball of
radius `R + 1`, with values in `[0, 1]`. -/
def cutoff (n : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin n) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ)) (by fun_prop) 1 (fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

theorem hasCompactSupport_cutoff (R : ℝ) : HasCompactSupport (cutoff n R) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp only [cutoff, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [max_eq_left (min_le_of_right_le (by linarith))]
  simp

theorem hasCompactSupport_rescale {c : ℝ} (hc : c ≠ 0) {g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (rescale c g) :=
  hg.comp_homeomorph (Homeomorph.smulOfNeZero c hc)

theorem memLp_of_hasCompactSupport {g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ}
    (hg : HasCompactSupport g) : MemLp g 2 :=
  g.continuous.memLp_of_hasCompactSupport hg

/-- Functions in `C₀` are uniform limits of compactly supported ones. -/
theorem tendsto_mul_cutoff (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun R : ℝ ↦ g.toBCF * cutoff n R) atTop (𝓝 g.toBCF) := by
  refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
  obtain ⟨R₀, hR₀⟩ := exists_norm_lt_of_zeroAtInfty g (show 0 < δ / 2 by positivity)
  refine ⟨R₀, fun R hR ↦ lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_
  simp only [FunLike.coe_mul, Pi.mul_apply, cutoff,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, ZeroAtInftyContinuousMap.toBCF_apply,
    dist_eq_norm]
  by_cases hx : ‖x‖ ≤ R
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp only [Complex.ofReal_one, mul_one, sub_self, norm_zero]
    positivity
  · push Not at hx
    have h1 : ‖(((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ)) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> [linarith [le_max_left 0 (min 1 (R + 1 - ‖x‖))];
        linarith [max_le zero_le_one (min_le_left 1 (R + 1 - ‖x‖))]]
    calc ‖g x * ((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ) - g x‖
        = ‖g x‖ * ‖(((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ)) - 1‖ := by
          rw [← norm_mul, mul_sub, mul_one]
      _ ≤ ‖g x‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ δ / 2 := by rw [mul_one]; exact (hR₀ x (by linarith)).le

theorem tendsto_comp_of_tendsto {α : Type*} {l : Filter α} {A : α → L²(n) →L[ℂ] L²(n)}
    {B : α → L²(n) →L[ℂ] L²(n)} {A₀ B₀ : L²(n) →L[ℂ] L²(n)} (hA : Tendsto A l (𝓝 A₀))
    (hB : Tendsto B l (𝓝 B₀)) : Tendsto (fun a ↦ A a ∘L B a) l (𝓝 (A₀ ∘L B₀)) :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := L²(n)) (F := L²(n)) (G := L²(n))).continuous.tendsto
    (A₀, B₀)).comp (hA.prodMk_nhds hB)



/-- **Compactness.** `g(D) M_φ` is compact for `g, φ ∈ C₀(ℝⁿ)`.
Vault: `statements/fourier_multiplier_estimates.md`, item 3. -/
theorem isCompactOperator_fourierMult_comp_mulOp (g φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsCompactOperator (fourierMult g.toBCF ∘L mulOp φ.toBCF) := by
  refine isCompactOperator_of_tendsto (tendsto_comp_of_tendsto
    ((lipschitzWith_fourierMult.continuous.tendsto _).comp (tendsto_mul_cutoff g))
    ((lipschitzWith_mulOp.continuous.tendsto _).comp (tendsto_mul_cutoff φ)))
    (Eventually.of_forall fun R ↦ ?_)
  exact isCompactOperator_symbolOp_comp_mulOp_of_memLp _ _
    (memLp_of_hasCompactSupport (hasCompactSupport_rescale (by positivity)
      (hasCompactSupport_cutoff R).mul_left))
    (memLp_of_hasCompactSupport (hasCompactSupport_cutoff R).mul_left)

/-- **Compactness.** `M_φ g(D)` is compact for `g, φ ∈ C₀(ℝⁿ)`.
Vault: `statements/fourier_multiplier_estimates.md`, item 3. -/
theorem isCompactOperator_mulOp_comp_fourierMult (g φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsCompactOperator (mulOp φ.toBCF ∘L fourierMult g.toBCF) := by
  refine isCompactOperator_of_tendsto (tendsto_comp_of_tendsto
    ((lipschitzWith_mulOp.continuous.tendsto _).comp (tendsto_mul_cutoff φ))
    ((lipschitzWith_fourierMult.continuous.tendsto _).comp (tendsto_mul_cutoff g)))
    (Eventually.of_forall fun R ↦ ?_)
  exact isCompactOperator_mulOp_comp_symbolOp_of_memLp _ _
    (memLp_of_hasCompactSupport (hasCompactSupport_rescale (by positivity)
      (hasCompactSupport_cutoff R).mul_left))
    (memLp_of_hasCompactSupport (hasCompactSupport_cutoff R).mul_left)

/-! ### Kernel representation of Fourier multipliers -/

theorem fourierChar_mul_conj (a b : ℝ) :
    (Real.fourierChar a : ℂ) * (starRingEnd ℂ) (Real.fourierChar b : ℂ) =
      (Real.fourierChar (a - b) : ℂ) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- **Kernel representation.** For a bounded continuous symbol `h ∈ L¹ ∩ L²`, the Fourier
multiplier `symbolOp h` is the integral operator with kernel `k(x - y)`, `k = 𝓕⁻ h`. -/
theorem symbolOp_ae_eq_integral (h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (hh1 : Integrable h)
    (hh2 : MemLp h 2) (u : L²(n)) :
    (symbolOp h u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) * u y := by
  set v : L²(n) := mulOp h (fourierL2CLM n u) with hv_def
  have hv : Integrable (v : EuclideanSpace ℝ (Fin n) → ℂ) := by
    have : Integrable (fun ξ ↦ h ξ * (fourierL2CLM n u) ξ) := hh2.integrable_mul (Lp.memLp _)
    exact this.congr (coeFn_mulOp h _).symm
  have hcont : ∀ x : EuclideanSpace ℝ (Fin n),
      Continuous (fun ξ ↦ (starRingEnd ℂ) ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * h ξ)) := by
    intro x
    exact Complex.continuous_conj.comp (by fun_prop)
  have hw : ∀ x, MemLp (fun ξ ↦ (starRingEnd ℂ) ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * h ξ)) 2 :=
    fun x ↦ hh2.congr_norm (hcont x).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by simp)
  have hw1 : ∀ x, Integrable
      (fun ξ ↦ (starRingEnd ℂ) ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * h ξ)) :=
    fun x ↦ hh1.norm.mono' (hcont x).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by simp)
  set w : EuclideanSpace ℝ (Fin n) → L²(n) := fun x ↦ (hw x).toLp _ with hw_def
  have h1 : (symbolOp h u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ) := fourierInv_Lp_ae_eq v hv
  filter_upwards [h1] with x hx
  rw [hx]
  have h2 : 𝓕⁻ (v : EuclideanSpace ℝ (Fin n) → ℂ) x = ⟪w x, fourierL2CLM n u⟫_ℂ := by
    rw [Real.fourierInv_eq, inner_L2_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp h (fourierL2CLM n u), (hw x).coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ2, hξ1, Circle.smul_def, smul_eq_mul, Complex.conj_conj, mul_assoc]
  have h3 : ⟪w x, fourierL2CLM n u⟫_ℂ = ⟪fourierInvL2CLM n (w x), u⟫_ℂ := by
    rw [← (fourierL2 n).symm.inner_map_map (w x) (fourierL2CLM n u)]
    simp
  have h4 : ((fourierInvL2CLM n (w x)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun y ↦ (starRingEnd ℂ) (𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y)) := by
    filter_upwards [fourierInv_Lp_ae_eq (w x) ((hw1 x).congr (hw x).coeFn_toLp.symm)] with y hy
    rw [show fourierInvL2CLM n (w x) = (fourierL2 n).symm (w x) from rfl, hy,
      Real.fourierInv_congr_ae (hw x).coeFn_toLp y, Real.fourierInv_eq, Real.fourierInv_eq,
      ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul]
    have e1 := fourierChar_mul_conj ⟪ξ, y⟫_ℝ ⟪ξ, x⟫_ℝ
    have e2 := fourierChar_mul_conj 0 ⟪ξ, x - y⟫_ℝ
    rw [AddChar.map_zero_eq_one, Circle.coe_one, one_mul, inner_sub_right, zero_sub,
      neg_sub] at e2
    rw [inner_sub_right]
    linear_combination ((starRingEnd ℂ) (h ξ)) * e1 - ((starRingEnd ℂ) (h ξ)) * e2
  rw [h2, h3, inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [h4] with y hy
  rw [hy, Complex.conj_conj]

/-! ### A Young-type inequality `‖m ⋆ g‖₂ ≤ ‖m‖₁ ‖g‖₂` -/

/-- Pointwise Cauchy–Schwarz for a convolution against a positive weight. -/
theorem lintegral_conv_sq_le_pointwise (m g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hm : Measurable m) (hg : AEMeasurable g) (x : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ y, m (x - y) * g y) ^ 2 ≤ (∫⁻ z, m z) * ∫⁻ y, m (x - y) * g y ^ 2 := by
  have hm' : Measurable fun y ↦ m (x - y) := hm.comp (measurable_const.sub measurable_id)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun y ↦ m (x - y) ^ (1 / 2 : ℝ)) (g := fun y ↦ m (x - y) ^ (1 / 2 : ℝ) * g y)
    (hm'.pow_const _).aemeasurable ((hm'.pow_const _).aemeasurable.mul hg)
  have e1 : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, ← mul_assoc, e1, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, e2]
    at h
  rw [lintegral_sub_left_eq_self] at h
  calc (∫⁻ y, m (x - y) * g y) ^ 2
      ≤ ((∫⁻ z, m z) ^ (1 / 2 : ℝ) * (∫⁻ y, m (x - y) * g y ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = (∫⁻ z, m z) * ∫⁻ y, m (x - y) * g y ^ 2 := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Young's inequality** for `L¹ ⋆ L²`, in `lintegral` form. -/
theorem lintegral_conv_sq_le (m g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (hm : Measurable m)
    (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, m (x - y) * g y) ^ 2 ≤ (∫⁻ z, m z) ^ 2 * ∫⁻ y, g y ^ 2 := by
  have hF : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
      m (x - y) * g y ^ 2) :=
    (hm.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const 2)
  calc ∫⁻ x, (∫⁻ y, m (x - y) * g y) ^ 2
      ≤ ∫⁻ x, (∫⁻ z, m z) * ∫⁻ y, m (x - y) * g y ^ 2 :=
        lintegral_mono fun x ↦ lintegral_conv_sq_le_pointwise m g hm hg.aemeasurable x
    _ = (∫⁻ z, m z) * ∫⁻ x, ∫⁻ y, m (x - y) * g y ^ 2 :=
        lintegral_const_mul _ hF.lintegral_prod_right'
    _ = (∫⁻ z, m z) * ∫⁻ y, ∫⁻ x, m (x - y) * g y ^ 2 := by
        rw [lintegral_lintegral_swap hF.aemeasurable]
    _ = (∫⁻ z, m z) * ∫⁻ y, (∫⁻ z, m z) * g y ^ 2 := by
        congr 1
        refine lintegral_congr fun y ↦ ?_
        have hmy : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ m (x - y) :=
          hm.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hmy, lintegral_sub_right_eq_self]
    _ = (∫⁻ z, m z) ^ 2 * ∫⁻ y, g y ^ 2 := by
        rw [lintegral_const_mul _ (hg.pow_const 2), ← mul_assoc, sq]

/-! ### Commutator estimate (Schur/Young bound) -/

theorem memLp_fourierInv {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh1 : Integrable h)
    (hh2 : MemLp h 2) : MemLp (𝓕⁻ h) 2 := by
  have := fourierInv_Lp_ae_eq (hh2.toLp h) (hh1.congr hh2.coeFn_toLp.symm)
  refine (Lp.memLp ((fourierL2 n).symm (hh2.toLp h))).ae_eq ?_
  filter_upwards [this] with x hx
  rw [hx]
  exact Real.fourierInv_congr_ae hh2.coeFn_toLp x

theorem continuous_fourierInv {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh1 : Integrable h) :
    Continuous (𝓕⁻ h) := by
  have hc : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hh1
  rw [show 𝓕⁻ h = fun w ↦ 𝓕 h (-w) from funext (Real.fourierInv_eq_fourier_neg _)]
  exact hc.comp continuous_neg

/-- The commutator `[h(D), M_χ]` as an integral operator. -/
theorem commutator_ae_eq (h χ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (hh1 : Integrable h)
    (hh2 : MemLp h 2) (u : L²(n)) :
    ((symbolOp h ∘L mulOp χ - mulOp χ ∘L symbolOp h) u : EuclideanSpace ℝ (Fin n) → ℂ)
      =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) *
        ((χ y - χ x) * u y) := by
  have hk2 := memLp_fourierInv hh1 hh2
  have hint : ∀ x, Integrable
      (fun y ↦ 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) * u y) := fun x ↦
    (hk2.comp_measurePreserving
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_sub_left x)).integrable_mul
      (Lp.memLp u)
  filter_upwards [Lp.coeFn_sub ((symbolOp h ∘L mulOp χ) u) ((mulOp χ ∘L symbolOp h) u),
    symbolOp_ae_eq_integral h hh1 hh2 (mulOp χ u), coeFn_mulOp χ (symbolOp h u),
    symbolOp_ae_eq_integral h hh1 hh2 u] with x h1 h2 h3 h4
  rw [sub_apply, h1, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h2, h3, h4]
  have e1 : ∫ y, 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) * (mulOp χ u) y =
      ∫ y, χ y * (𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) * u y) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOp χ u] with y hy
    rw [hy]
    ring
  have hi2 : Integrable (fun y ↦ χ y * (𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) (x - y) * u y)) :=
    (hint x).bdd_mul χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ χ.norm_coe_le_norm y)
  rw [e1, ← integral_const_mul, ← integral_sub hi2 ((hint x).const_mul _)]
  congr 1
  ext y
  ring

/-- **Commutator estimate.** If `‖χ(x - z) - χ(x)‖ ≤ ω(z)` with `ω` bounded continuous, then
`‖[h(D), M_χ]‖ ≤ ∫ |𝓕⁻h(z)| ω(z) dz`. -/
theorem norm_commutator_le (h χ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (hh1 : Integrable h)
    (hh2 : MemLp h 2) (hk1 : Integrable (𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ)))
    (ω : EuclideanSpace ℝ (Fin n) → ℝ) (hωc : Continuous ω) (B : ℝ) (hωB : ∀ z, ω z ≤ B)
    (hω : ∀ x z, ‖χ (x - z) - χ x‖ ≤ ω z) :
    ‖symbolOp h ∘L mulOp χ - mulOp χ ∘L symbolOp h‖ ≤
      (∫⁻ z, ‖𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) z‖ₑ * ENNReal.ofReal (ω z)).toReal := by
  set k := 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) with hk_def
  set m : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ‖k z‖ₑ * ENNReal.ofReal (ω z) with hm_def
  have hkc : Continuous k := continuous_fourierInv hh1
  have hm : Measurable m :=
    hkc.measurable.eNorm.mul (ENNReal.measurable_ofReal.comp hωc.measurable)
  have hmfin : ∫⁻ z, m z ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ z, ‖k z‖ₑ * ENNReal.ofReal B) ?_
      (lintegral_mono fun z ↦ by
        change ‖k z‖ₑ * ENNReal.ofReal (ω z) ≤ ‖k z‖ₑ * ENNReal.ofReal B
        gcongr
        exact hωB z)
    rw [lintegral_mul_const _ hkc.measurable.eNorm]
    exact ENNReal.mul_ne_top hk1.2.ne ENNReal.ofReal_ne_top
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun u ↦ ?_
  set C := symbolOp h ∘L mulOp χ - mulOp χ ∘L symbolOp h
  have hu := Lp.aestronglyMeasurable u
  set ũ := hu.mk (u : EuclideanSpace ℝ (Fin n) → ℂ)
  have hũ : StronglyMeasurable ũ := hu.stronglyMeasurable_mk
  have hũe : (u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] ũ := hu.ae_eq_mk
  set M : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ∫⁻ y, m (x - y) * ‖ũ y‖ₑ
  have hMm : Measurable M :=
    ((hm.comp (measurable_fst.sub measurable_snd)).mul
      (hũ.measurable.eNorm.comp measurable_snd)).lintegral_prod_right'
  have hpt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖C u x‖ₑ ≤ ‖M x‖ₑ := by
    filter_upwards [commutator_ae_eq h χ hh1 hh2 u] with x hx
    rw [hx, eNorm_eq_self]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hũe] with y hy
    rw [hy, eNorm_mul, eNorm_mul, hm_def, mul_assoc]
    gcongr
    have := hω x (x - y)
    rw [sub_sub_cancel] at this
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  have h1 : eLpNorm (C u) 2 volume ≤ eLpNorm M 2 volume :=
    eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) hpt
  have h2 : eLpNorm M 2 volume ≤ (∫⁻ z, m z) * eLpNorm ũ 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hMm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hũ.aestronglyMeasurable]
    simp only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two]
    calc (∫⁻ x, M x ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((∫⁻ z, m z) ^ 2 * ∫⁻ y, ‖ũ y‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (lintegral_conv_sq_le m _ hm hũ.measurable.eNorm) (by norm_num)
      _ = (∫⁻ z, m z) * (∫⁻ y, ‖ũ y‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          norm_num
  have h3 : eLpNorm ũ 2 volume = eLpNorm u 2 volume := (eLpNorm_congr_ae hũe).symm
  rw [h3] at h2
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hmfin (Lp.eLpNorm_ne_top u)) (h1.trans h2)

/-! ### Modulus of continuity, scaling, density of Schwartz functions in `C₀` -/

/-- Translation of a bounded continuous function: `translate z φ = φ(· - z)`. -/
def translate (z : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    EuclideanSpace ℝ (Fin n) →ᵇ ℂ :=
  φ.compContinuous ⟨fun x ↦ x - z, by fun_prop⟩

/-- The modulus of continuity `ω_φ(z) = sup_x |φ(x - z) - φ(x)|`. -/
def modulus (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dist (translate z φ) φ

theorem norm_sub_le_modulus (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (x z : EuclideanSpace ℝ (Fin n)) :
    ‖φ (x - z) - φ x‖ ≤ modulus φ z := by
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := translate z φ) (g := φ) x

theorem modulus_le (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (z : EuclideanSpace ℝ (Fin n)) :
    modulus φ z ≤ 2 * ‖φ‖ := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖translate z φ x‖ ≤ ‖φ‖ := φ.norm_coe_le_norm _
  linarith [φ.norm_coe_le_norm x]

theorem modulus_zero (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) : modulus φ 0 = 0 := by
  rw [modulus, dist_eq_zero]
  ext x
  simp [translate]

theorem continuous_modulus (φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (modulus φ.toBCF) := by
  have : Continuous fun z ↦ translate z φ.toBCF := by
    rw [Metric.continuous_iff]
    intro z δ hδ
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
      (ZeroAtInftyContinuousMap.uniformContinuous φ) (δ / 2) (by positivity)
    refine ⟨η, hη, fun z' hz' ↦ lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ (hη' ?_).le)
      (half_lt_self hδ)⟩
    change dist (x - z') (x - z) < η
    rw [dist_sub_left]
    exact hz'
  exact this.dist continuous_const

theorem norm_rescale_sub_le_modulus (φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (ε : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    ‖rescale ε φ (x - z) - rescale ε φ x‖ ≤ modulus φ (ε • z) := by
  rw [rescale_apply, rescale_apply, smul_sub]
  exact norm_sub_le_modulus φ _ _

theorem norm_commutator_le_two_mul (A M : L²(n) →L[ℂ] L²(n)) :
    ‖A ∘L M - M ∘L A‖ ≤ 2 * ‖A‖ * ‖M‖ := by
  calc ‖A ∘L M - M ∘L A‖ ≤ ‖A ∘L M‖ + ‖M ∘L A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖M‖ + ‖M‖ * ‖A‖ := add_le_add (A.opNorm_comp_le M) (M.opNorm_comp_le A)
    _ = 2 * ‖A‖ * ‖M‖ := by ring

theorem symbolOp_sub (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    symbolOp (g - h) = symbolOp g - symbolOp h := by
  rw [sub_eq_add_neg, symbolOp_add, ← neg_one_smul ℂ h, symbolOp_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem norm_dilation_le {l : ℝ} (hl : 0 < l) : ‖dilation n l‖ ≤ 1 := by
  rw [dilation_of_pos hl]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [norm_dilationCLM hl, one_mul]

/-- Conjugating both entries of a commutator by `V ⋯ W` with `W V = 1` and `‖V‖, ‖W‖ ≤ 1` does
not increase its norm. -/
theorem norm_conj_commutator_le (V W A B : L²(n) →L[ℂ] L²(n))
    (hWV : W ∘L V = ContinuousLinearMap.id ℂ _) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) :
    ‖(V ∘L A ∘L W) ∘L (V ∘L B ∘L W) - (V ∘L B ∘L W) ∘L (V ∘L A ∘L W)‖ ≤
      ‖A ∘L B - B ∘L A‖ := by
  have e : (V ∘L A ∘L W) ∘L (V ∘L B ∘L W) - (V ∘L B ∘L W) ∘L (V ∘L A ∘L W) =
      V ∘L (A ∘L B - B ∘L A) ∘L W := by
    ext1 x
    have h1 : ∀ y, W (V y) = y := fun y ↦ congr($hWV y)
    simp [h1]
  rw [e]
  calc ‖V ∘L (A ∘L B - B ∘L A) ∘L W‖ ≤ ‖V‖ * (‖A ∘L B - B ∘L A‖ * ‖W‖) :=
        (V.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _)) (norm_nonneg _))
    _ ≤ 1 * (‖A ∘L B - B ∘L A‖ * 1) := by gcongr
    _ = _ := by ring

/-- **Scaling.** `‖[h(εξ)(D), M_φ]‖ ≤ ‖[h(D), M_{φ(ε·)}]‖` (equality in fact). -/
theorem norm_commutator_rescale_le (h φ : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) {ε : ℝ} (hε : 0 < ε) :
    ‖symbolOp (rescale ε h) ∘L mulOp φ - mulOp φ ∘L symbolOp (rescale ε h)‖ ≤
      ‖symbolOp h ∘L mulOp (rescale ε φ) - mulOp (rescale ε φ) ∘L symbolOp h‖ := by
  have hl : 0 < ε⁻¹ := inv_pos.2 hε
  have hS := dilation_conj_symbolOp (n := n) hl h
  have hM := dilation_conj_mulOp (n := n) hl (rescale ε φ)
  rw [inv_inv] at hS hM
  rw [rescale_rescale, mul_inv_cancel₀ hε.ne'] at hM
  have hφ1 : rescale 1 φ = φ := by ext x; simp
  rw [hφ1] at hM
  rw [← hS, ← hM]
  have hWV := dilation_comp_dilation_inv (n := n) hl
  rw [inv_inv] at hWV
  exact norm_conj_commutator_le _ _ _ _ hWV (norm_dilation_le hε) (norm_dilation_le hl)

/-- Schwartz functions are dense in `C₀(ℝⁿ)` for the supremum norm. -/
theorem exists_schwartz_near (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∀ x, dist (s x) (g x) < δ := by
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 (tendsto_mul_cutoff g)) (δ / 2) (by positivity)
  set F := g.toBCF * cutoff n R with hF
  have hFc : HasCompactSupport (F : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (hasCompactSupport_cutoff R).mul_left
  have hFu : UniformContinuous (F : EuclideanSpace ℝ (Fin n) → ℂ) :=
    F.continuous.uniformContinuous_of_tendsto_cocompact hFc.is_zero_at_infty
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1 hFu (δ / 4) (by positivity)
  set ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  set s₀ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (F : EuclideanSpace ℝ (Fin n) → ℂ)
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s₀ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      F.continuous.locallyIntegrable
  have hsc : HasCompactSupport s₀ := ρ.hasCompactSupport_normed.convolution _ hFc
  refine ⟨hsc.toSchwartzMap hsm, fun x ↦ ?_⟩
  have h1 : dist (s₀ x) (F x) ≤ δ / 4 :=
    ρ.dist_normed_convolution_le F.continuous.aestronglyMeasurable
      fun y hy ↦ (hη' (Metric.mem_ball.1 hy)).le
  have h2 : dist (F x) (g x) < δ / 2 :=
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := F) (g := g.toBCF) x)
      (hR R le_rfl)
  calc dist ((hsc.toSchwartzMap hsm) x) (g x) ≤ dist (s₀ x) (F x) + dist (F x) (g x) :=
        dist_triangle _ _ _
    _ < δ / 4 + δ / 2 := by linarith
    _ < δ := by linarith

/-- The commutator `[h(D), M_{φ(ε·)}]` tends to `0` for a Schwartz symbol `h`. -/
theorem tendsto_norm_commutator_schwartz (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun ε : ℝ ↦ ‖symbolOp s.toBoundedContinuousFunction ∘L mulOp (rescale ε φ.toBCF) -
      mulOp (rescale ε φ.toBCF) ∘L symbolOp s.toBoundedContinuousFunction‖) (𝓝 0) (𝓝 0) := by
  set h := s.toBoundedContinuousFunction
  have hh1 : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) := s.integrable
  have hh2 : MemLp (h : EuclideanSpace ℝ (Fin n) → ℂ) 2 :=
    s.memLp 2 two_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hk1 : Integrable (𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    have : 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ) =
        ⇑(𝓕⁻ s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :=
      (SchwartzMap.fourierInv_coe s).symm
    rw [this]
    exact (𝓕⁻ s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable
  set k := 𝓕⁻ (h : EuclideanSpace ℝ (Fin n) → ℂ)
  have hkc : Continuous k := continuous_fourierInv hh1
  set bnd : ℝ → ℝ := fun ε ↦ (∫⁻ z, ‖k z‖ₑ * ENNReal.ofReal (modulus φ.toBCF (ε • z))).toReal
  have hbound : ∀ ε, ‖symbolOp h ∘L mulOp (rescale ε φ.toBCF) -
      mulOp (rescale ε φ.toBCF) ∘L symbolOp h‖ ≤ bnd ε := fun ε ↦
    norm_commutator_le h (rescale ε φ.toBCF) hh1 hh2 hk1 (fun z ↦ modulus φ.toBCF (ε • z))
      ((continuous_modulus φ).comp (continuous_const_smul ε)) (2 * ‖φ.toBCF‖)
      (fun z ↦ modulus_le _ _) (fun x z ↦ norm_rescale_sub_le_modulus _ ε x z)
  refine squeeze_zero (fun ε ↦ norm_nonneg _) hbound ?_
  have hlim : Tendsto (fun ε : ℝ ↦ ∫⁻ z, ‖k z‖ₑ * ENNReal.ofReal (modulus φ.toBCF (ε • z)))
      (𝓝 0) (𝓝 (∫⁻ _z : EuclideanSpace ℝ (Fin n), 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun z ↦ ‖k z‖ₑ * ENNReal.ofReal (2 * ‖φ.toBCF‖)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε ↦ hkc.measurable.eNorm.mul
        (ENNReal.measurable_ofReal.comp ((continuous_modulus φ).comp
          (continuous_const_smul ε)).measurable)
    · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun z ↦ by
        gcongr
        exact modulus_le _ _
    · rw [lintegral_mul_const _ hkc.measurable.eNorm]
      exact ENNReal.mul_ne_top hk1.2.ne ENNReal.ofReal_ne_top
    · refine ae_of_all _ fun z ↦ ?_
      have hc : Tendsto (fun ε : ℝ ↦ modulus φ.toBCF (ε • z)) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous fun ε : ℝ ↦ modulus φ.toBCF (ε • z) :=
          (continuous_modulus φ).comp (continuous_id.smul continuous_const)
        have := hcont.tendsto (0 : ℝ)
        simpa [modulus_zero] using this
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hc)
        (Or.inr (eNorm_ne_top (x := k z)))
      simpa using h2
  rw [lintegral_zero] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-! ### Item 4: asymptotic commutation -/

/-- `g(c ·)` as a function vanishing at infinity (`c ≠ 0`). -/
def rescaleC0 (c : ℝ) (hc : c ≠ 0) (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    C₀(EuclideanSpace ℝ (Fin n), ℂ) :=
  g.comp (Homeomorph.smulOfNeZero c hc).toCocompactMap

theorem rescaleC0_toBCF {c : ℝ} (hc : c ≠ 0) (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    (rescaleC0 c hc g).toBCF = rescale c g.toBCF := by
  ext x
  rfl

theorem rescale_sub (c : ℝ) (g h : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) :
    rescale c (g - h) = rescale c g - rescale c h := by
  ext x; simp

/-- **Asymptotic commutation.** `‖[g(εD), M_φ]‖ → 0` as `ε → 0+`, for `g, φ ∈ C₀(ℝⁿ)`.
Vault: `statements/fourier_multiplier_estimates.md`, item 4. -/
theorem tendsto_norm_commutator_nhdsGT (g φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun ε : ℝ ↦ ‖fourierMult (rescale ε g.toBCF) ∘L mulOp φ.toBCF -
      mulOp φ.toBCF ∘L fourierMult (rescale ε g.toBCF)‖) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  set G := rescaleC0 (2 * Real.pi) h2π g
  set c := 2 * ‖φ.toBCF‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨s, hs⟩ := exists_schwartz_near G (show 0 < δ / (2 * c) by positivity)
  set s' := s.toBoundedContinuousFunction
  have hGs : ‖G.toBCF - s'‖ ≤ δ / (2 * c) := by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ by
      rw [dist_comm]; exact (hs x).le
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖symbolOp s' ∘L mulOp (rescale ε φ.toBCF) -
      mulOp (rescale ε φ.toBCF) ∘L symbolOp s'‖ < δ / 2 :=
    nhdsWithin_le_nhds ((tendsto_norm_commutator_schwartz s φ).eventually
      (gt_mem_nhds (half_pos hδ)))
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hεpos
  rw [Set.mem_Ioi] at hεpos
  rw [dist_zero_right, norm_norm]
  have e1 : fourierMult (rescale ε g.toBCF) = symbolOp (rescale ε G.toBCF) := by
    rw [fourierMult, rescaleC0_toBCF, rescale_rescale, rescale_rescale, mul_comm]
  rw [e1]
  set M := mulOp φ.toBCF
  set A := symbolOp (rescale ε G.toBCF)
  set S := symbolOp (rescale ε s')
  have hAS : A - S = symbolOp (rescale ε (G.toBCF - s')) := by
    rw [rescale_sub, symbolOp_sub]
  have hdecomp : A ∘L M - M ∘L A = ((A - S) ∘L M - M ∘L (A - S)) + (S ∘L M - M ∘L S) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have hb1 : ‖(A - S) ∘L M - M ∘L (A - S)‖ < δ / 2 := by
    refine (norm_commutator_le_two_mul _ _).trans_lt ?_
    have h1 : ‖A - S‖ ≤ δ / (2 * c) := by
      rw [hAS]
      exact (norm_symbolOp_le _).trans ((norm_rescale_le _ _).trans hGs)
    have h2 : ‖M‖ ≤ ‖φ.toBCF‖ := norm_mulOp_le _
    calc 2 * ‖A - S‖ * ‖M‖ ≤ 2 * (δ / (2 * c)) * ‖φ.toBCF‖ := by gcongr
      _ = δ * (‖φ.toBCF‖ / c) := by field_simp
      _ < δ * (1 / 2) := mul_lt_mul_of_pos_left (by rw [div_lt_iff₀ hc0]; linarith) hδ
      _ = δ / 2 := by ring
  have hb2 : ‖S ∘L M - M ∘L S‖ < δ / 2 :=
    (norm_commutator_rescale_le s' φ.toBCF hεpos).trans_lt hε
  calc ‖A ∘L M - M ∘L A‖ ≤ ‖(A - S) ∘L M - M ∘L (A - S)‖ + ‖S ∘L M - M ∘L S‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hb1 hb2
    _ = δ := by ring

/-- **Asymptotic commutation**, rescaled form: `‖[g(t⁻¹D), M_{φ(t⁻¹·)}]‖ → 0` as
`t → ∞`, for `g, φ ∈ C₀(ℝⁿ)`. Vault: `statements/fourier_multiplier_estimates.md`, item 4. -/
theorem tendsto_norm_commutator_atTop (g φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun t : ℝ ↦ ‖fourierMult (rescale t⁻¹ g.toBCF) ∘L mulOp (rescale t⁻¹ φ.toBCF) -
      mulOp (rescale t⁻¹ φ.toBCF) ∘L fourierMult (rescale t⁻¹ g.toBCF)‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t⁻¹ * t⁻¹) atTop (𝓝[>] 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h0, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_pos (inv_pos.2 ht) (inv_pos.2 ht)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_
    ((tendsto_norm_commutator_nhdsGT g φ).comp hsq)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hl : 0 < t⁻¹ := inv_pos.2 ht
  have hF := dilation_conj_fourierMult (n := n) hl (rescale (t⁻¹ * t⁻¹) g.toBCF)
  have hM := dilation_conj_mulOp (n := n) hl φ.toBCF
  rw [inv_inv, rescale_rescale] at hF
  rw [inv_inv] at hM
  have e : t⁻¹ * t⁻¹ * t = t⁻¹ := by field_simp
  rw [e] at hF
  rw [← hF, ← hM]
  have hWV := dilation_inv_comp_dilation (n := n) ht
  exact norm_conj_commutator_le _ _ _ _ hWV (norm_dilation_le ht) (norm_dilation_le hl)

/-! ### Item 5: norm continuity -/

/-- **Continuity.** `ε ↦ g(εD)` is norm continuous on `(0, ∞)` for `g ∈ C₀(ℝⁿ)`.
Vault: `statements/fourier_multiplier_estimates.md`, item 5. -/
theorem continuousOn_fourierMult_rescale (g : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    ContinuousOn (fun ε : ℝ ↦ fourierMult (rescale ε g.toBCF)) (Set.Ioi 0) :=
  lipschitzWith_fourierMult.continuous.comp_continuousOn (continuousOn_rescale g)

/-- **Continuity.** `ε ↦ M_{φ(ε·)}` is norm continuous on `(0, ∞)` for `φ ∈ C₀(ℝⁿ)`.
Vault: `statements/fourier_multiplier_estimates.md`, item 5. -/
theorem continuousOn_mulOp_rescale (φ : C₀(EuclideanSpace ℝ (Fin n), ℂ)) :
    ContinuousOn (fun ε : ℝ ↦ mulOp (rescale ε φ.toBCF)) (Set.Ioi 0) :=
  lipschitzWith_mulOp.continuous.comp_continuousOn (continuousOn_rescale φ)

/-! ### Normalization: `D_j = -i∂_j` and the heat semigroup -/

/-- The vault's `g(D)` on Schwartz functions, for a symbol `g` of temperate growth:
the Mathlib Fourier multiplier with symbol `ξ ↦ g(2πξ)`. -/
def schwartzFourierMult (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ g ((2 * Real.pi) • ξ))

/-- `g(D)` on `L²` agrees with the Schwartz-space multiplier for bounded symbols of temperate
growth. -/
theorem fourierMult_toLp (g : EuclideanSpace ℝ (Fin n) →ᵇ ℂ) (hg : (⇑g).HasTemperateGrowth)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fourierMult g (ψ.toLp 2) = (schwartzFourierMult g ψ).toLp 2 := by
  have hg' : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ((2 * Real.pi) • ξ)).HasTemperateGrowth :=
    hg.comp (f := fun ξ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi) • ξ) (by fun_prop)
  rw [schwartzFourierMult, SchwartzMap.fourierMultiplierCLM_apply,
    ← SchwartzMap.toLp_fourierInv_eq]
  change 𝓕⁻ (mulOp (rescale (2 * Real.pi) g) (𝓕 (ψ.toLp 2 volume))) = _
  rw [SchwartzMap.toLp_fourier_eq]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOp (rescale (2 * Real.pi) g) ((𝓕 ψ).toLp 2),
    (𝓕 ψ).coeFn_toLp two_ne_zero volume,
    (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g ((2 * Real.pi) • ξ)) (𝓕 ψ)).coeFn_toLp two_ne_zero volume]
    with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hg', rescale_apply, smul_eq_mul]

/-- `D_j = -i∂_j`: the symbol `ξ ↦ ξ_j` gives `-i` times the partial derivative in direction
`e_j`. -/
theorem schwartzFourierMult_coord (j : Fin n) (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzFourierMult (fun ξ ↦ (ξ j : ℂ)) ψ =
      (-Complex.I) • LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ := by
  have h := SchwartzMap.lineDeriv_eq_fourierMultiplierCLM (EuclideanSpace.single j (1 : ℝ)) ψ
  have hsym : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((((2 * Real.pi) • ξ) j : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) • fun ξ ↦
        (((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ)) : ℂ) := by
    ext ξ
    simp [EuclideanSpace.inner_single_right]
  have h2 := SchwartzMap.fourierMultiplierCLM_ofReal ℂ
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x (EuclideanSpace.single j (1 : ℝ)))
    (by fun_prop) ψ
  rw [schwartzFourierMult, hsym, SchwartzMap.fourierMultiplierCLM_smul (by fun_prop),
    smul_apply, h, ← h2, smul_smul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `|D|² = -Δ`: the symbol `ξ ↦ |ξ|²` gives minus the Laplacian. -/
theorem schwartzFourierMult_normSq (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzFourierMult (fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ψ = -(Laplacian.laplacian ψ) := by
  have h := SchwartzMap.laplacian_eq_fourierMultiplierCLM ψ
  have hsym : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • fun ξ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ
    simp [norm_smul, mul_pow, abs_of_pos Real.pi_pos]
  have h2 := SchwartzMap.fourierMultiplierCLM_ofReal ℂ
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (by fun_prop) ψ
  rw [schwartzFourierMult, hsym, SchwartzMap.fourierMultiplierCLM_smul (by fun_prop),
    smul_apply, h, ← h2, neg_smul, neg_neg, Complex.coe_smul]
  rfl

/-- The Gaussian symbol `ξ ↦ e^{-b|ξ|²}` as a bounded continuous function, for `0 ≤ b`
(junk value: `b` is replaced by `max b 0`, so the function is `1` for `b < 0`). -/
def gaussianBCF (n : ℕ) (b : ℝ) : EuclideanSpace ℝ (Fin n) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ ↦ ((Real.exp (-(max b 0) * ‖ξ‖ ^ 2) : ℝ) : ℂ)) (by fun_prop) 1 (fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have := mul_nonneg (le_max_right b 0) (sq_nonneg ‖ξ‖)
      linarith)

theorem gaussianBCF_apply {b : ℝ} (hb : 0 ≤ b) (ξ : EuclideanSpace ℝ (Fin n)) :
    gaussianBCF n b ξ = ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  simp [gaussianBCF, max_eq_left hb]

/-- The heat kernel `p_b(x) = (4πb)^{-n/2} e^{-|x|²/4b}`. -/
def heatKernel (n : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((4 * Real.pi * b) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * b)) : ℝ) : ℂ)

/-- The heat semigroup: `e^{-b|ξ|²}(D) = e^{bΔ}` is convolution with the heat kernel
(vault `mehler_formula`, last sentence, and `taylor_gaussian_integrals` (3.11), (3.13)); the
formula holds for every `f ∈ L²` since `p_b ∈ L²`. -/
theorem fourierMult_gaussian_ae_eq {b : ℝ} (hb : 0 < b) (f : L²(n)) :
    (fourierMult (gaussianBCF n b) f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y, heatKernel n b (x - y) * f y := by
  set a : ℝ := 4 * Real.pi ^ 2 * b with ha_def
  have ha : 0 < a := by positivity
  have hac : 0 < ((a : ℂ)).re := by simpa using ha
  have hfun : ⇑(rescale (2 * Real.pi) (gaussianBCF n b)) =
      fun ξ ↦ Complex.exp (-(a : ℂ) * ‖ξ‖ ^ 2) := by
    ext ξ
    rw [rescale_apply, gaussianBCF_apply hb.le, Complex.ofReal_exp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    congr 1
    rw [ha_def]
    push_cast
    ring
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(a : ℂ) * ‖ξ‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hac 0
      (0 : EuclideanSpace ℝ (Fin n))
  have hL2 : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-(a : ℂ) * ‖ξ‖ ^ 2)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
    have h2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-((2 * a : ℝ) : ℂ) * ‖ξ‖ ^ 2)) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := ((2 * a : ℝ) : ℂ)) (by simpa using ha) 0 (0 : EuclideanSpace ℝ (Fin n))
    refine h2.norm.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [Complex.norm_exp]
    rw [← Real.exp_natCast_mul]
    congr 1
    simp
    ring
  have hk : ∀ z, 𝓕⁻ (⇑(rescale (2 * Real.pi) (gaussianBCF n b))) z =
      heatKernel n b z := by
    intro z
    rw [hfun, Real.fourierInv_eq_fourier_neg, fourier_gaussian_innerProductSpace hac,
      finrank_euclideanSpace_fin, norm_neg]
    have e1 : ((Real.pi : ℂ) / (a : ℂ)) = (((4 * Real.pi * b)⁻¹ : ℝ) : ℂ) := by
      rw [ha_def]; push_cast; field_simp
    have e2 : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : -(Real.pi : ℂ) ^ 2 * ((‖z‖ : ℝ) : ℂ) ^ 2 / (a : ℂ) =
        ((-‖z‖ ^ 2 / (4 * b) : ℝ) : ℂ) := by
      rw [ha_def]; push_cast; field_simp
    rw [e1, e2, e3, ← Complex.ofReal_cpow (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Complex.ofReal_exp, ← Complex.ofReal_mul, heatKernel,
      neg_div, neg_div]
  rw [fourierMult]
  filter_upwards [symbolOp_ae_eq_integral _ (hfun ▸ hint) (hfun ▸ hL2) f] with x hx
  rw [hx]
  simp_rw [hk]

end IndexTheory.Analysis.FourierMult
