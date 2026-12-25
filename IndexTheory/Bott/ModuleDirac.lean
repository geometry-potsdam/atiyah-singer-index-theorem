/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Analysis.FourierMultipliers
public import IndexTheory.Analysis.OscillatorFactorization
public import IndexTheory.KTheory.GradedHilbertSpaces
public import IndexTheory.HilbertModules.HilbertSpaceTensorIdentities
public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.KTheory.AsymptoticMorphism

@[expose] public section

/-!
# Multiplication operators and dilated Dirac operators on `L²(ℝᵏ) ⊗ F`

Vault: `statements/vector_valued_multiplication_operators.md` (items 1–3),
`definitions/module_dirac_operators.md` (items 1–4 and the explicit formula),
`statements/module_dirac_estimates.md` (items 1–6), with the proofs in
`proofs/vector_valued_multiplication_operators_proof.md`, `proofs/module_dirac_estimates_proof.md`.
Plain (complex) versions only.

## Model

* `ℝᵏ = EuclideanSpace ℝ (Fin k)` (`Rk k`), `L²(ℝᵏ) = Lp ℂ 2 volume` (`L2 k`), trivially graded as
  the Hilbert `ℂ`-module `L2H k = ScalarHilb (L2 k)` (the carrier of `GHilb.L2 k`), and
  `L²(ℝᵏ) ⊗ F = L2H k ⊗ᴴ[C] F` (`L2F C F k`), for a graded Hilbert `C`-module `F`.
* `X ⊗ 1` is `ampl X` (`HilbTensor.tensorOne` of `ScalarHilb.toAdjointable X`) for
  `X : L2 k →L[ℂ] L2 k`; `1 ⊗ T` is `idT T = HilbTensor.oneTensor … T` (no Koszul sign, as `L²` is
  trivially graded: `idT_tmul`); `M_φ ⊗ 1` is `mulL φ = ampl (mulOp φ)`.
* `φ x ∈ C₀(ℝᵏ, X)` (`φ ∈ C₀(ℝᵏ)`, `x ∈ X`) is `elem φ x`.
* `M_h` for `h ∈ C₀(ℝᵏ, 𝓛_C(F))` is `mulHom h` (a graded ⋆-homomorphism, built as the continuous
  extension `mulCLM` of `φ T ↦ (M_φ ⊗ 1)(1 ⊗ T)` from formal combinations, with
  `LinearMap.extendOfNorm`).
* A Clifford system is `CliffordSystem k C F`; `d(ξ) = δ.dOp ξ`; the graded commutant
  `𝓛_C(F)^δ` is `δ.commutant : GradedSubalgebra 𝓛[C](F)`.
* `f(d(ξ)) = δ.cliffFun f ξ`, `ξ ↦ f(d(ξ)) = δ.symbHom f`, `h_t = dil t h`,
  `f(d/t) = δ.diracSymbol t f = dil t (δ.symbHom f)`, and
  `f(D_t) = δ.diracCalc t f = (𝓕 ⊗ 1)⋆ M_{f(d/t)} (𝓕 ⊗ 1)` with the vault's unitary Fourier
  transform `𝓕 = fourierT k` (Mathlib's `𝓕` followed by the dilation `U_{2π}`, so that
  `𝓕⁻¹ M_g 𝓕 = g(D) = fourierMult g`, `fourierT_conj_mulOp`), `𝓕 ⊗ 1 = fourierU C F`. The explicit
  formula is `diracCalc_eq`.
* For the Dirac morphism: `δ.diracAsymp : 𝒮 →⋆ᵍ 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)` (`f ↦ [t ↦ f(D_t)]`) and
  `mulAsymp : C₀(ℝᵏ, 𝓛_C(F)) →⋆ᵍ 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)` (`h ↦ [t ↦ M_{h_t}]`), built with
  `AsymptoticAlgebra.ofHomFamily`; `gradedCommute_diracAsymp_mulAsymp` (item 4, on
  `C₀(ℝᵏ, 𝓛_C(F)^δ)`) and `diracAsymp_mul_mulAsymp_mem` (item 3) are the hypotheses `h`, `hK` of
  `exists_suspAsymptoticHom_of_pair` (after restricting `mulAsymp` to the coefficient algebra).

## Proof routes

* **Norm bound** (vault item 2, `norm_sum_mulL_mul_idT_le`). Instead of the vault's `C`-valued
  Riemann integrals: approximate all `φᵢ` simultaneously by `∑_y φᵢ(y) ρ_y` for a fine partition of
  unity `(ρ_y)` (`exists_isPartition`, `exists_approx_param`); the main term is
  `∑_y M_{√ρ_y} (1 ⊗ h(y)) M_{√ρ_y}` with `h = ∑ φᵢ Tᵢ`, bounded by `sup ‖h‖` through the C⋆-algebra
  inequality `norm_sum_conj_le` (`Y⋆Y ≤ ∑ R_y B_y⋆ B_y R_y` from
  `0 ≤ ∑ (B_y R_y - R_y Y)⋆ (B_y R_y - R_y Y)`); the error is bounded crudely.
* **Density** (item 1, `exists_approx`, `dense_span_elem`): as in the vault, with approximants
  `∑_y ρ_y h(y)` whose coefficients are values of `h`. This approximation is reused for the
  compactness (item 3), the asymptotic commutation (item 4) and item 6, since the coefficients
  `h(y)` inherit compactness, membership in the commutant and parity from `h`.
* **Item 4** reduces (`tendsto_twisted_commutator`) to the scalar commutator estimate
  `FourierMult.tendsto_norm_commutator_atTop`.

## Deviations

* The generators of vault item 2/3 are `φ ∈ C₀(ℝᵏ)` (containing the vault's `C_c(ℝᵏ)`); the
  density statement (item 1) uses `φ ∈ C_c(ℝᵏ)` as in the vault (`HasCompactSupport φ`), for an
  arbitrary normed space `X` (the vault's `C₀(ℝᵏ, X₀)` is the case `X := X₀`). The approximation
  `exists_approx` is the constructive form used in the proofs.
* The norm bound is stated as `(∀ x, ‖∑ᵢ φᵢ(x) Tᵢ‖ ≤ S) → ‖∑ᵢ (M_{φᵢ} ⊗ 1)(1 ⊗ Tᵢ)‖ ≤ S`.
* `h ∈ C₀(ℝᵏ, 𝒦_C(F))` (item 3) is `h : C₀(ℝᵏ, 𝓛_C(F))` with `∀ x, h x ∈ 𝒦[C](F)`;
  `h ∈ C₀(ℝᵏ, 𝓛_C(F)^δ)` (item 4) likewise with `∀ x, h x ∈ δ.commutant`.
* Item 4 (`(-1)^{∂f ∂h}`-graded commutator for homogeneous `f`, `h`) is stated as the three cases
  of `GradedHom.GradedCommute`: `tendsto_commutator_of_isEven_left` (`f` even, any `h`; stronger
  than the vault), `tendsto_commutator_of_isEven_right` (`h` with even values in `𝓛_C(F)^δ`, any
  `f`; this is the even case plus linearity in `f`), `tendsto_anticommutator_of_isOdd` (both odd).
  "Homogeneous `h`" means all values have the same parity (the pointwise grading of `C₀`).
* Item 6 is stated as `(1 ⊗ S) X = X (1 ⊗ S)` (`S` commuting with the `δ_j`, resp. with the
  values of `h`) and `(1 ⊗ S) X = ε(X) (1 ⊗ S)` (`S` anticommuting with the `δ_j`, resp.
  `S h(x) = ε(h(x)) S`); this is the vault's graded commutation for homogeneous `S` and `X`, and the
  parity of `S` is not needed as a hypothesis.
* `t` is an arbitrary real in the definitions (`dil 0 = id`, a junk value); statements assume
  `0 < t` where needed. `k = 0` is allowed.
* `f(D_t)` uses Taylor's normalization of `𝓕` through `fourierT k`; the explicit formula is in
  terms of `FourierMult.fourierMult` (`g(D)` with `D_j = -i∂_j`, campaign design decision 3).
* The vault's commutant `𝓛_C(F)^δ` is defined as `{T | T δ_j = δ_j ε(T)}`; `mem_commutant_iff` is
  the vault's form (even part commutes, odd part anticommutes).
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology ComplexOrder

open Filter MeasureTheory

noncomputable section

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory HilbTensor
open IndexTheory.Analysis.FourierMult

universe u

variable {k : ℕ}

/-- `ℝᵏ`. -/
abbrev Rk (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- `L²(ℝᵏ)` as a Mathlib Hilbert space. -/
abbrev L2 (k : ℕ) : Type := Lp ℂ 2 (volume : Measure (Rk k))

/-- `L²(ℝᵏ)` as a trivially graded Hilbert `ℂ`-module (the carrier of `GHilb.L2 k`). -/
abbrev L2H (k : ℕ) : Type := ScalarHilb (L2 k)

example : (GHilb.L2 k : Type) = L2H k := rfl

/-! ### Elementary functions `φ x` -/

section Elem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The function `φ x : y ↦ φ(y) x` in `C₀(ℝᵏ, X)` for `φ ∈ C₀(ℝᵏ)` and `x ∈ X`. -/
def elem (φ : C₀(Rk k, ℂ)) (x : X) : C₀(Rk k, X) where
  toFun y := φ y • x
  continuous_toFun := φ.continuous.smul continuous_const
  zero_at_infty' := by
    simpa using (ZeroAtInftyContinuousMapClass.zero_at_infty φ).smul_const x

@[simp] lemma elem_apply (φ : C₀(Rk k, ℂ)) (x : X) (y : Rk k) : elem φ x y = φ y • x := rfl

lemma elem_add_left (φ ψ : C₀(Rk k, ℂ)) (x : X) : elem (φ + ψ) x = elem φ x + elem ψ x :=
  ZeroAtInftyContinuousMap.ext fun _ => add_smul _ _ _

lemma elem_smul_left (c : ℂ) (φ : C₀(Rk k, ℂ)) (x : X) : elem (c • φ) x = c • elem φ x :=
  ZeroAtInftyContinuousMap.ext fun y => smul_assoc c (φ y) x

lemma elem_add_right (φ : C₀(Rk k, ℂ)) (x x' : X) : elem φ (x + x') = elem φ x + elem φ x' :=
  ZeroAtInftyContinuousMap.ext fun _ => smul_add _ _ _

lemma elem_smul_right (c : ℂ) (φ : C₀(Rk k, ℂ)) (x : X) : elem φ (c • x) = c • elem φ x :=
  ZeroAtInftyContinuousMap.ext fun y => smul_comm (φ y) c x

omit [NormedSpace ℂ X] in
lemma c0_sum_apply {ι : Type*} (s : Finset ι) (f : ι → C₀(Rk k, X)) (x : Rk k) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- A real compactly supported continuous function as an element of `C₀(ℝᵏ)`. -/
def ofRealCc (ρ : C(Rk k, ℝ)) (hρ : HasCompactSupport ρ) : C₀(Rk k, ℂ) where
  toFun y := (ρ y : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp ρ.continuous
  zero_at_infty' := (hρ.comp_left Complex.ofReal_zero).is_zero_at_infty

@[simp] lemma ofRealCc_apply (ρ : C(Rk k, ℝ)) (hρ : HasCompactSupport ρ) (y : Rk k) :
    ofRealCc ρ hρ y = (ρ y : ℂ) := rfl

lemma hasCompactSupport_ofRealCc (ρ : C(Rk k, ℝ)) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (ofRealCc ρ hρ) :=
  hρ.comp_left Complex.ofReal_zero

end Elem

/-! ### Partitions of unity and approximation by elementary functions -/

section Partition

/-- A finite partition of unity `(ρ_y)_{y ∈ t}` on `ℝᵏ`, equal to `1` on `K`, with
`supp ρ_y ⊆ B(y, δ)`, compactly supported, nonnegative, with `∑ ρ_y ≤ 1`. -/
structure IsPartition (t : Finset (Rk k)) (ρ : Rk k → C(Rk k, ℝ)) (K : Set (Rk k)) (δ : ℝ) :
    Prop where
  hasCompactSupport : ∀ y, HasCompactSupport (ρ y)
  nonneg : ∀ y x, 0 ≤ ρ y x
  sum_le_one : ∀ x, ∑ y ∈ t, ρ y x ≤ 1
  sum_eq_one : ∀ x ∈ K, ∑ y ∈ t, ρ y x = 1
  dist_lt : ∀ y x, ρ y x ≠ 0 → dist x y < δ

/-- Partitions of unity exist for every compact `K` and `δ > 0`. -/
theorem exists_isPartition {K : Set (Rk k)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ρ, IsPartition t ρ K δ := by
  classical
  obtain ⟨s, -, hsfin, hcover⟩ := hK.finite_cover_balls hδ
  set t := hsfin.toFinset with ht
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate hK.isClosed
    (fun y : t => Metric.ball (y : Rk k) δ) (fun _ => Metric.isOpen_ball) (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover hx)
      exact Set.mem_iUnion.2 ⟨⟨y, by simpa [t] using hy⟩, hxy⟩)
  let ρ : Rk k → C(Rk k, ℝ) := fun y => if hy : y ∈ t then f ⟨y, hy⟩ else 0
  have hsum : ∀ x, ∑ y ∈ t, ρ y x = ∑ᶠ i : t, f i x := by
    intro x
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort t]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ρ, dite_eq_left y.2]
  have hsub : ∀ y x, ρ y x ≠ 0 → x ∈ Metric.ball y δ := by
    intro y x hx
    by_cases hy : y ∈ t
    · simp only [ρ, dite_eq_left hy] at hx
      exact hf ⟨y, hy⟩ (subset_tsupport _ hx)
    · simp [ρ, dite_eq_right hy] at hx
  refine ⟨t, ρ, ⟨fun y => ?_, fun y x => ?_, fun x => ?_, fun x hx => ?_, fun y x hx => ?_⟩⟩
  · by_cases hy : y ∈ t
    · simp only [ρ, dite_eq_left hy]
      exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        (Metric.isBounded_ball.subset (hf ⟨y, hy⟩))
    · simp only [ρ, dite_eq_right hy]
      exact HasCompactSupport.zero
  · by_cases hy : y ∈ t
    · simp only [ρ, dite_eq_left hy]; exact f.nonneg _ x
    · simp [ρ, dite_eq_right hy]
  · rw [hsum]; exact f.sum_le_one x
  · rw [hsum]; exact f.sum_eq_one hx
  · exact Metric.mem_ball.1 (hsub y x hx)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Approximation by partitions of unity: for `g ∈ C₀(ℝᵏ, X)` and `ε > 0` there are `R`, `δ`
such that `‖g x - ∑_y ρ_y(x) g(y)‖ ≤ ε` for every partition `(ρ_y)` equal to `1` on the ball
of radius `R` and subordinate to balls of radius `δ`. -/
theorem exists_approx_param (g : C₀(Rk k, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ, 0 < δ ∧ ∀ t ρ, IsPartition t ρ (Metric.closedBall 0 R) δ →
      ∀ x, ‖g x - ∑ y ∈ t, ((ρ y x : ℝ) : ℂ) • g y‖ ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, hR⟩ : ∃ R, ∀ x : Rk k, R ≤ ‖x‖ → ‖g x‖ < ε / 2 := by
    have h := g.zero_at_infty'
    rw [← Metric.cobounded_eq_cocompact] at h
    have h2 := h.eventually (Metric.ball_mem_nhds 0 hε2)
    obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm).eventually_iff.1 h2
    exact ⟨R, fun x hx => by simpa using hR hx⟩
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous g) (ε / 2) hε2
  refine ⟨R, δ, hδ, fun t ρ hP x => ?_⟩
  set σ := ∑ y ∈ t, ρ y x with hσ
  have key : g x - ∑ y ∈ t, ((ρ y x : ℝ) : ℂ) • g y =
      ∑ y ∈ t, ((ρ y x : ℝ) : ℂ) • (g x - g y) + (((1 - σ : ℝ)) : ℂ) • g x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hσ, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_sum, sub_smul, one_smul]
    abel
  have h1 : ‖∑ y ∈ t, ((ρ y x : ℝ) : ℂ) • (g x - g y)‖ ≤ ε / 2 := by
    calc _ ≤ ∑ y ∈ t, ‖((ρ y x : ℝ) : ℂ) • (g x - g y)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ t, ρ y x * (ε / 2) := Finset.sum_le_sum fun y _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hP.nonneg y x)]
          by_cases h0 : ρ y x = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left
              (by rw [← dist_eq_norm]; exact (hδg (hP.dist_lt y x h0)).le) (hP.nonneg y x)
      _ = σ * (ε / 2) := by rw [hσ, Finset.sum_mul]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (hP.sum_le_one x) hε2.le
      _ = ε / 2 := one_mul _
  have h2 : ‖(((1 - σ : ℝ)) : ℂ) • g x‖ ≤ ε / 2 := by
    rw [norm_smul, Complex.norm_real]
    by_cases hx : x ∈ Metric.closedBall (0 : Rk k) R
    · rw [hσ, hP.sum_eq_one x hx, sub_self, norm_zero, zero_mul]; exact hε2.le
    · have hxR : R ≤ ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
      have hs0 : 0 ≤ 1 - σ := sub_nonneg.2 (hP.sum_le_one x)
      have hs1 : 1 - σ ≤ 1 := by
        have : 0 ≤ σ := Finset.sum_nonneg fun y _ => hP.nonneg y x
        linarith
      rw [Real.norm_of_nonneg hs0]
      calc (1 - σ) * ‖g x‖ ≤ 1 * (ε / 2) :=
            mul_le_mul hs1 (hR x hxR).le (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
  rw [key]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Vault `vector_valued_multiplication_operators`, item 1 (constructive form): every
`g ∈ C₀(ℝᵏ, X)` is uniformly approximated by `∑_y ρ_y g(y)` with `ρ_y ∈ C_c(ℝᵏ)` real, and with
coefficients `g(y)` that are values of `g`. -/
theorem exists_approx (g : C₀(Rk k, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset (Rk k)) (ρ : Rk k → C(Rk k, ℝ)) (hρ : ∀ y, HasCompactSupport (ρ y)),
      ‖g - ∑ y ∈ t, elem (ofRealCc (ρ y) (hρ y)) (g y)‖ ≤ ε := by
  obtain ⟨R, δ, hδ, h⟩ := exists_approx_param g hε
  obtain ⟨t, ρ, hP⟩ := exists_isPartition (isCompact_closedBall (0 : Rk k) R) hδ
  refine ⟨t, ρ, hP.hasCompactSupport, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hε.le).2 fun x => ?_
  have := h t ρ hP x
  simpa [c0_sum_apply] using this

/-- Vault `vector_valued_multiplication_operators`, item 1: the span of the functions `φ x`
(`φ ∈ C_c(ℝᵏ)`, `x ∈ X`) is dense in `C₀(ℝᵏ, X)`. (For a closed subspace `X₀ ⊆ X`, apply this
to `X := X₀`.) -/
theorem dense_span_elem :
    Dense (Submodule.span ℂ {f : C₀(Rk k, X) | ∃ (φ : C₀(Rk k, ℂ)) (x : X),
      HasCompactSupport φ ∧ f = elem φ x} : Set C₀(Rk k, X)) := by
  refine Metric.dense_iff.2 fun g ε hε => ?_
  obtain ⟨t, ρ, hρ, h⟩ := exists_approx g (half_pos hε)
  refine ⟨∑ y ∈ t, elem (ofRealCc (ρ y) (hρ y)) (g y), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)
  · exact Submodule.sum_mem _ fun y _ => Submodule.subset_span
      ⟨_, _, hasCompactSupport_ofRealCc _ _, rfl⟩

/-- Density principle: a closed property of `h ∈ C₀(ℝᵏ, X)`, stable under linear
combinations and true for the elementary functions `φ x` (`φ ∈ C_c(ℝᵏ)`), holds everywhere. -/
theorem induction_elem {P : C₀(Rk k, X) → Prop} (hcl : IsClosed {h | P h}) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    (hgen : ∀ (φ : C₀(Rk k, ℂ)) (x : X), HasCompactSupport φ → P (elem φ x))
    (h : C₀(Rk k, X)) : P h := by
  let S : Submodule ℂ C₀(Rk k, X) :=
    { carrier := {h | P h}
      add_mem' := fun ha hb => hadd _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ ha => hsmul c _ ha }
  have hle : Submodule.span ℂ {f : C₀(Rk k, X) | ∃ (φ : C₀(Rk k, ℂ)) (x : X),
      HasCompactSupport φ ∧ f = elem φ x} ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨φ, x, hφ, rfl⟩
    exact hgen φ x hφ
  have : closure (Submodule.span ℂ {f : C₀(Rk k, X) | ∃ (φ : C₀(Rk k, ℂ)) (x : X),
      HasCompactSupport φ ∧ f = elem φ x} : Set C₀(Rk k, X)) ⊆ {h | P h} :=
    closure_minimal hle hcl
  exact this ((dense_span_elem (k := k) (X := X)).closure_eq ▸ Set.mem_univ h)

end Partition

/-! ### An operator inequality -/

/-- If `R_i` are self-adjoint with `‖∑ R_i²‖ ≤ 1` and `‖B_i‖ ≤ S`, then `‖∑ R_i B_i R_i‖ ≤ S`.
(Proof: `Y⋆Y ≤ ∑ R_i B_i⋆ B_i R_i ≤ S²`, from `0 ≤ ∑ (B_i R_i - R_i Y)⋆ (B_i R_i - R_i Y)`.) -/
theorem norm_sum_conj_le {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    {ι : Type*} (t : Finset ι) (R B : ι → 𝒜) (hR : ∀ i, IsSelfAdjoint (R i))
    (hRsum : ‖∑ i ∈ t, R i * R i‖ ≤ 1) {S : ℝ} (hS : 0 ≤ S) (hB : ∀ i ∈ t, ‖B i‖ ≤ S) :
    ‖∑ i ∈ t, R i * B i * R i‖ ≤ S := by
  set Y := ∑ i ∈ t, R i * B i * R i with hY
  set Z := ∑ i ∈ t, R i * R i with hZ
  set Q := ∑ i ∈ t, R i * (star (B i) * B i) * R i with hQ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => by
    have := star_mul_self_nonneg (R i); rwa [(hR i).star_eq] at this
  have hZ1 : Z ≤ 1 := by
    have := (CStarAlgebra.norm_le_iff_le_algebraMap Z zero_le_one hZ0).1 hRsum
    rwa [map_one] at this
  have hYs : star Y = ∑ i ∈ t, R i * star (B i) * R i := by
    rw [hY, star_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_mul, (hR i).star_eq, mul_assoc]
  have hP : 0 ≤ ∑ i ∈ t, star (B i * R i - R i * Y) * (B i * R i - R i * Y) :=
    Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  have hPeq : ∑ i ∈ t, star (B i * R i - R i * Y) * (B i * R i - R i * Y) =
      Q - star Y * Y - star Y * Y + star Y * Z * Y := by
    have e : ∀ i, star (B i * R i - R i * Y) * (B i * R i - R i * Y) =
        R i * (star (B i) * B i) * R i - (R i * star (B i) * R i) * Y -
          star Y * (R i * B i * R i) + star Y * (R i * R i) * Y := by
      intro i
      rw [star_sub, star_mul, star_mul, (hR i).star_eq]
      noncomm_ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hYs]
  have hconj : star Y * Z * Y ≤ star Y * Y := by
    have := star_left_conjugate_le_conjugate hZ1 Y; rwa [mul_one] at this
  have hYY : star Y * Y ≤ Q := by
    have h1 : 0 ≤ Q - star Y * Y := by
      refine (hPeq ▸ hP).trans ?_
      calc Q - star Y * Y - star Y * Y + star Y * Z * Y
          ≤ Q - star Y * Y - star Y * Y + star Y * Y := by gcongr
        _ = Q - star Y * Y := by abel
    exact sub_nonneg.1 h1
  have hQle : Q ≤ algebraMap ℝ 𝒜 (S ^ 2) := by
    have hle : ∀ i ∈ t, R i * (star (B i) * B i) * R i ≤ (S ^ 2 : ℝ) • (R i * R i) := by
      intro i hi
      have h1 : star (B i) * B i ≤ algebraMap ℝ 𝒜 (S ^ 2) :=
        (CStarAlgebra.star_mul_le_algebraMap_norm_sq (B i)).trans
          (algebraMap_mono 𝒜 (pow_le_pow_left₀ (norm_nonneg _) (hB i hi) 2))
      have := star_left_conjugate_le_conjugate h1 (R i)
      rw [(hR i).star_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_mul_assoc] at this
      exact this
    calc Q ≤ ∑ i ∈ t, (S ^ 2 : ℝ) • (R i * R i) := Finset.sum_le_sum hle
      _ = (S ^ 2 : ℝ) • Z := (Finset.smul_sum ..).symm
      _ ≤ (S ^ 2 : ℝ) • (1 : 𝒜) := smul_le_smul_of_nonneg_left hZ1 (sq_nonneg S)
      _ = algebraMap ℝ 𝒜 (S ^ 2) := (Algebra.algebraMap_eq_smul_one _).symm
  have hn : ‖star Y * Y‖ ≤ S ^ 2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg S) (star_mul_self_nonneg Y)).2
      (hYY.trans hQle)
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg Y]

/-! ### Operators on `L²(ℝᵏ) ⊗ F` -/

variable (C : Type u) [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]

/-- `L²(ℝᵏ) ⊗ F` (vault `hilbert_space_tensor_identities`, with `L²(ℝᵏ)` trivially graded). -/
abbrev L2F (k : ℕ) : Type u := L2H k ⊗ᴴ[C] F

example : GHilb C := GHilb.of (L2F C F k)

variable {C F}

section Basic

/-- `X ⊗ 1` for a bounded operator `X` on `L²(ℝᵏ)`. -/
def ampl (X : L2 k →L[ℂ] L2 k) : 𝓛[C](L2F C F k) :=
  tensorOne C (L2H k) F (ScalarHilb.toAdjointable _ X)

/-- `1 ⊗ T = 1 ⊗̂ T` (the Koszul sign is trivial, as `L²(ℝᵏ)` is trivially graded). -/
def idT (T : 𝓛[C](F)) : 𝓛[C](L2F C F k) := oneTensor C (L2H k) F T

lemma idT_tmul (T : 𝓛[C](F)) (ξ : L2H k) (x : F) :
    idT (k := k) T (tmul C ξ x) = tmul C ξ (T x) :=
  oneTensor_tmul_of_even C T rfl x

lemma ampl_tmul (X : L2 k →L[ℂ] L2 k) (ξ : L2H k) (x : F) :
    ampl (C := C) X (tmul C ξ x) = tmul C (show L2H k from X ξ) x :=
  tensorOne_tmul C _ ξ x

/-- `X ⊗ 1` and `1 ⊗ T` commute. -/
lemma ampl_mul_idT (X : L2 k →L[ℂ] L2 k) (T : 𝓛[C](F)) :
    ampl (C := C) X * idT T = idT T * ampl X :=
  adjointable_ext_tmul C fun ξ x => by
    rw [Adjointable.mul_apply, Adjointable.mul_apply, idT_tmul, ampl_tmul, ampl_tmul, idT_tmul]

lemma ampl_mul (X Y : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (X * Y) = ampl (C := C) (F := F) X * ampl Y := by
  simp only [ampl, map_mul]

lemma ampl_add (X Y : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (X + Y) = ampl (C := C) (F := F) X + ampl Y := by
  simp only [ampl, map_add]

lemma ampl_sub (X Y : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (X - Y) = ampl (C := C) (F := F) X - ampl Y := by
  simp only [ampl, map_sub]

lemma ampl_smul (c : ℂ) (X : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (c • X) = c • ampl (C := C) (F := F) X := by
  simp only [ampl, map_smul]

lemma ampl_zero : ampl (C := C) (F := F) (0 : L2 k →L[ℂ] L2 k) = 0 := by
  simp only [ampl, map_zero]

lemma ampl_sum {ι : Type*} (s : Finset ι) (X : ι → L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (∑ i ∈ s, X i) = ∑ i ∈ s, ampl (C := C) (F := F) (X i) := by
  simp only [ampl, map_sum]

lemma ampl_star (X : L2 k →L[ℂ] L2 k) :
    ampl (C := C) (F := F) (star X) = star (ampl (C := C) (F := F) X) := by
  simp only [ampl, map_star]

lemma norm_ampl_le (X : L2 k →L[ℂ] L2 k) : ‖ampl (C := C) (F := F) X‖ ≤ ‖X‖ :=
  (NonUnitalStarAlgHom.norm_apply_le (tensorOne C (L2H k) F).toNonUnitalStarAlgHom _).trans
    (ScalarHilb.norm_toAdjointable X).le

lemma ampl_one : ampl (C := C) (F := F) (1 : L2 k →L[ℂ] L2 k) = 1 :=
  adjointable_ext_tmul C fun ξ x => by rw [ampl_tmul]; rfl

lemma grading_ampl (X : L2 k →L[ℂ] L2 k) : grading (ampl (C := C) (F := F) X) = ampl X := by
  have h : grading (ScalarHilb.toAdjointable (HilbGrading.trivial (L2 k)) X) =
      ScalarHilb.toAdjointable _ X := Adjointable.ext fun _ => rfl
  rw [ampl, ← (tensorOne C (L2H k) F).map_grading, h]

lemma idT_one : idT (k := k) (1 : 𝓛[C](F)) = 1 :=
  adjointable_ext_tmul C fun ξ x => by rw [idT_tmul]; rfl

lemma norm_idT_le (T : 𝓛[C](F)) : ‖idT (k := k) T‖ ≤ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le (oneTensor C (L2H k) F).toNonUnitalStarAlgHom _

lemma idT_mul (S T : 𝓛[C](F)) : idT (k := k) (S * T) = idT S * idT T :=
  map_mul (oneTensor C (L2H k) F) S T

lemma idT_add (S T : 𝓛[C](F)) : idT (k := k) (S + T) = idT S + idT T :=
  map_add (oneTensor C (L2H k) F) S T

lemma idT_smul (c : ℂ) (T : 𝓛[C](F)) : idT (k := k) (c • T) = c • idT T :=
  map_smul (oneTensor C (L2H k) F) c T

lemma idT_star (T : 𝓛[C](F)) : idT (k := k) (star T) = star (idT T) :=
  map_star (oneTensor C (L2H k) F) T

lemma idT_neg (T : 𝓛[C](F)) : idT (k := k) (-T) = -idT T :=
  map_neg (oneTensor C (L2H k) F) T

lemma idT_sum {ι : Type*} (s : Finset ι) (T : ι → 𝓛[C](F)) :
    idT (k := k) (∑ i ∈ s, T i) = ∑ i ∈ s, idT (T i) :=
  map_sum (oneTensor C (L2H k) F) T s

lemma idT_grading (T : 𝓛[C](F)) : idT (k := k) (grading T) = grading (idT T) :=
  (oneTensor C (L2H k) F).map_grading T

/-- `M_φ ⊗ 1` for a bounded continuous function `φ` on `ℝᵏ`. -/
abbrev mulL (φ : Rk k →ᵇ ℂ) : 𝓛[C](L2F C F k) := ampl (mulOp φ)

end Basic

/-! ### The norm bound -/

lemma bcf_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Rk k →ᵇ ℂ) (x : Rk k) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

lemma mulL_mul (φ ψ : Rk k →ᵇ ℂ) :
    mulL (C := C) (F := F) (φ * ψ) = mulL (C := C) (F := F) φ * mulL ψ := by
  rw [mulL, mulOp_mul]; exact ampl_mul _ _

lemma mulL_sub (φ ψ : Rk k →ᵇ ℂ) :
    mulL (C := C) (F := F) (φ - ψ) = mulL (C := C) (F := F) φ - mulL ψ := by
  rw [mulL, mulOp_sub]; exact ampl_sub _ _

lemma mulL_smul (c : ℂ) (φ : Rk k →ᵇ ℂ) :
    mulL (C := C) (F := F) (c • φ) = c • mulL (C := C) (F := F) φ := by
  rw [mulL, mulOp_smul]; exact ampl_smul _ _

lemma mulL_sum {ι : Type*} (s : Finset ι) (φ : ι → Rk k →ᵇ ℂ) :
    mulL (C := C) (F := F) (∑ i ∈ s, φ i) = ∑ i ∈ s, mulL (C := C) (F := F) (φ i) := by
  rw [mulL, show mulOp (∑ i ∈ s, φ i) = ∑ i ∈ s, mulOp (φ i) from
    map_sum (mulOpStarAlgHom k) φ s]
  exact ampl_sum _ _

lemma mulL_star (φ : Rk k →ᵇ ℂ) :
    mulL (C := C) (F := F) (star φ) = star (mulL (C := C) (F := F) φ) := by
  rw [mulL, mulOp_star]; exact ampl_star _

lemma norm_mulL_le (φ : Rk k →ᵇ ℂ) : ‖mulL (C := C) (F := F) φ‖ ≤ ‖φ‖ :=
  (norm_ampl_le _).trans (norm_mulOp_le φ)

/-- Vault `vector_valued_multiplication_operators`, item 2 (**norm bound**), for
`φ_i ∈ C₀(ℝᵏ)` (this contains the vault's `φ_i ∈ C_c(ℝᵏ)`):
`‖∑ᵢ (M_{φᵢ} ⊗ 1)(1 ⊗ Tᵢ)‖ ≤ sup_x ‖∑ᵢ φᵢ(x) Tᵢ‖`.

Proof: approximate all `φᵢ` simultaneously by `∑_y φᵢ(y) ρ_y` for a partition of unity
`(ρ_y)`; the main term is `∑_y M_{√ρ_y} (1 ⊗ h(y)) M_{√ρ_y}` (`h = ∑ φᵢ Tᵢ`), bounded by
`norm_sum_conj_le`; the error is bounded crudely. -/
theorem norm_sum_mulL_mul_idT_le {ι : Type*} (s : Finset ι) (φ : ι → C₀(Rk k, ℂ))
    (T : ι → 𝓛[C](F)) {S : ℝ} (hS : ∀ x, ‖∑ i ∈ s, φ i x • T i‖ ≤ S) :
    ‖∑ i ∈ s, mulL (C := C) (F := F) (φ i).toBCF * idT (T i)‖ ≤ S := by
  classical
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  set c := ∑ i ∈ s, ‖T i‖ with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := ε / (c + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by linarith)
  let G : C₀(Rk k, s → ℂ) :=
    { toFun := fun x i => φ i x
      continuous_toFun := continuous_pi fun i => (φ i).continuous
      zero_at_infty' := tendsto_pi_nhds.2 fun i => (φ i).zero_at_infty' }
  obtain ⟨R, δ₀, hδ₀, happ⟩ := exists_approx_param G hε'0
  obtain ⟨t, ρ, hP⟩ := exists_isPartition (isCompact_closedBall (0 : Rk k) R) hδ₀
  -- the partition functions and their square roots
  let r : Rk k → C₀(Rk k, ℂ) := fun y => ofRealCc (ρ y) (hP.hasCompactSupport y)
  let q : Rk k → C₀(Rk k, ℂ) := fun y =>
    ofRealCc ((⟨Real.sqrt, Real.continuous_sqrt⟩ : C(ℝ, ℝ)).comp (ρ y))
      ((hP.hasCompactSupport y).comp_left Real.sqrt_zero)
  have hq : ∀ y, (q y).toBCF * (q y).toBCF = (r y).toBCF := fun y => by
    ext x
    change ((Real.sqrt (ρ y x) : ℝ) : ℂ) * ((Real.sqrt (ρ y x) : ℝ) : ℂ) = ((ρ y x : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.nonneg y x)]
  have hqs : ∀ y, star (q y).toBCF = (q y).toBCF := fun y => by
    ext x
    change star ((Real.sqrt (ρ y x) : ℝ) : ℂ) = ((Real.sqrt (ρ y x) : ℝ) : ℂ)
    exact Complex.conj_ofReal _
  -- the error functions
  let e : ι → Rk k →ᵇ ℂ := fun i => (φ i).toBCF - ∑ y ∈ t, φ i y • (r y).toBCF
  have he : ∀ i ∈ s, ‖e i‖ ≤ ε' := by
    intro i hi
    refine (BoundedContinuousFunction.norm_le hε'0.le).2 fun x => ?_
    have h1 := happ t ρ hP x
    have h2 := norm_le_pi_norm (G x - ∑ y ∈ t, ((ρ y x : ℝ) : ℂ) • G y) ⟨i, hi⟩
    refine le_trans (le_of_eq ?_) (h2.trans h1)
    congr 1
    simp only [e, sub_apply, bcf_sum_apply,
      FunLike.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [mul_comm]; rfl
  -- decomposition
  let hy : Rk k → 𝓛[C](F) := fun y => ∑ i ∈ s, φ i y • T i
  set X := ∑ i ∈ s, mulL (C := C) (F := F) (φ i).toBCF * idT (T i) with hX
  set Y := ∑ y ∈ t, mulL (C := C) (F := F) (r y).toBCF * idT (hy y) with hY
  have hXY : X = ∑ i ∈ s, mulL (C := C) (F := F) (e i) * idT (T i) + Y := by
    have h1 : ∀ i, mulL (C := C) (F := F) (e i) * idT (T i) =
        mulL (φ i).toBCF * idT (T i) - ∑ y ∈ t, φ i y • (mulL (r y).toBCF * idT (T i)) := by
      intro i
      simp only [e, mulL_sub, mulL_sum, mulL_smul, sub_mul, Finset.sum_mul, smul_mul_assoc]
    have h2 : Y = ∑ i ∈ s, ∑ y ∈ t, φ i y • (mulL (C := C) (F := F) (r y).toBCF * idT (T i)) := by
      rw [hY, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hy, idT, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, h2, sub_add_cancel]
  -- the main term
  have hYb : ‖Y‖ ≤ S := by
    let _ := CStarAlgebra.spectralOrder 𝓛[C](L2F C F k)
    let _ := CStarAlgebra.spectralOrderedRing 𝓛[C](L2F C F k)
    have hY' : Y = ∑ y ∈ t, mulL (C := C) (F := F) (q y).toBCF * idT (hy y) *
        mulL (q y).toBCF := by
      refine Finset.sum_congr rfl fun y _ => ?_
      calc mulL (C := C) (F := F) (r y).toBCF * idT (hy y)
          = mulL (q y).toBCF * mulL (q y).toBCF * idT (hy y) := by rw [← mulL_mul, hq]
        _ = mulL (q y).toBCF * (mulL (q y).toBCF * idT (hy y)) := mul_assoc _ _ _
        _ = mulL (q y).toBCF * (idT (hy y) * mulL (q y).toBCF) :=
            congrArg _ (ampl_mul_idT _ _)
        _ = _ := (mul_assoc _ _ _).symm
    rw [hY']
    refine norm_sum_conj_le t _ _ (fun y => ?_) ?_ hS0 (fun y _ => (norm_idT_le _).trans (hS y))
    · change star (mulL (C := C) (F := F) (q y).toBCF) = mulL (q y).toBCF
      rw [← mulL_star, hqs]
    · have h1 : ∑ y ∈ t, mulL (C := C) (F := F) (q y).toBCF * mulL (q y).toBCF =
          mulL (C := C) (F := F) (∑ y ∈ t, (r y).toBCF) := by
        rw [mulL_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [← mulL_mul, hq]
      rw [h1]
      refine (norm_mulL_le _).trans ((BoundedContinuousFunction.norm_le zero_le_one).2
        fun x => ?_)
      rw [bcf_sum_apply]
      have h2 : ∑ y ∈ t, (r y).toBCF x = ((∑ y ∈ t, ρ y x : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; rfl
      rw [h2, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun y _ => hP.nonneg y x)]
      exact hP.sum_le_one x
  -- the error term
  have hEb : ‖∑ i ∈ s, mulL (C := C) (F := F) (e i) * idT (T i)‖ ≤ ε' * c := by
    calc _ ≤ ∑ i ∈ s, ‖mulL (C := C) (F := F) (e i) * idT (T i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ε' * ‖T i‖ := Finset.sum_le_sum fun i hi =>
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mulL_le _).trans (he i hi))
            (norm_idT_le _) (norm_nonneg _) hε'0.le)
      _ = ε' * c := by rw [hc, Finset.mul_sum]
  have hε'c : ε' * c ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  rw [hXY]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε' * c + S := add_le_add hEb hYb
    _ ≤ S + ε := by linarith

/-! ### Multiplication by operator-valued functions -/

section MulOp

variable (C F k) in
/-- Formal finite linear combinations of pairs `(φ, T)`. -/
abbrev Gen : Type u := (C₀(Rk k, ℂ) × 𝓛[C](F)) →₀ ℂ

/-- `∑ c (φ, T) ↦ ∑ c (M_φ ⊗ 1)(1 ⊗ T)`. -/
def genOp : Gen k C F →ₗ[ℂ] 𝓛[C](L2F C F k) :=
  Finsupp.linearCombination ℂ fun p => mulL p.1.toBCF * idT p.2

/-- `∑ c (φ, T) ↦ ∑ c φ T ∈ C₀(ℝᵏ, 𝓛_C(F))`. -/
def genFun : Gen k C F →ₗ[ℂ] C₀(Rk k, 𝓛[C](F)) :=
  Finsupp.linearCombination ℂ fun p => elem p.1 p.2

lemma norm_genOp_le (z : Gen k C F) : ‖genOp z‖ ≤ 1 * ‖genFun z‖ := by
  rw [one_mul]
  have h1 : genOp z = ∑ p ∈ z.support, mulL (C := C) (F := F) (z p • p.1).toBCF * idT p.2 := by
    rw [genOp, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (z p • p.1).toBCF = z p • p.1.toBCF from rfl, mulL_smul, smul_mul_assoc]
  have h2 : ∀ x, genFun z x = ∑ p ∈ z.support, (z p • p.1) x • p.2 := by
    intro x
    rw [genFun, Finsupp.linearCombination_apply, Finsupp.sum, c0_sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_apply, elem_apply, smul_apply,
      smul_eq_mul, mul_smul]
  rw [h1]
  refine norm_sum_mulL_mul_idT_le _ _ _ fun x => ?_
  rw [← h2, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (genFun z).toBCF.norm_coe_le_norm x

omit [Grading C] [GradedHilbertModule C F] in
lemma denseRange_genFun : DenseRange (genFun (C := C) (F := F) (k := k)) := by
  refine (dense_span_elem (k := k) (X := 𝓛[C](F))).mono ?_
  intro f hf
  have : f ∈ LinearMap.range (genFun (C := C) (F := F) (k := k)) := by
    rw [genFun, Finsupp.range_linearCombination]
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨φ, x, -, rfl⟩
    exact ⟨(φ, x), rfl⟩
  exact LinearMap.mem_range.1 this

/-- Vault `vector_valued_multiplication_operators`, item 3: the bounded linear map
`h ↦ M_h`, `C₀(ℝᵏ, 𝓛_C(F)) → 𝓛_C(L²(ℝᵏ) ⊗ F)`, extending `φ T ↦ (M_φ ⊗ 1)(1 ⊗ T)`. -/
def mulCLM : C₀(Rk k, 𝓛[C](F)) →L[ℂ] 𝓛[C](L2F C F k) := genOp.extendOfNorm genFun

/-- `M_{φ T} = (M_φ ⊗ 1)(1 ⊗ T)`. -/
theorem mulCLM_elem (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)) :
    mulCLM (elem φ T) = mulL (C := C) (F := F) φ.toBCF * idT T := by
  have h := LinearMap.extendOfNorm_eq (f := genOp (C := C) (F := F) (k := k))
    (e := genFun (C := C) (F := F) (k := k)) denseRange_genFun ⟨1, norm_genOp_le⟩
    (Finsupp.single (φ, T) (1 : ℂ))
  have h1 : genFun (C := C) (F := F) (k := k) (Finsupp.single (φ, T) 1) = elem φ T := by
    rw [genFun, Finsupp.linearCombination_single, one_smul]
  have h2 : genOp (C := C) (F := F) (k := k) (Finsupp.single (φ, T) 1) =
      mulL φ.toBCF * idT T := by
    rw [genOp, Finsupp.linearCombination_single, one_smul]
  rw [h1, h2] at h
  exact h

/-- `‖M_h‖ ≤ sup_x ‖h(x)‖`. -/
theorem norm_mulCLM_apply_le (h : C₀(Rk k, 𝓛[C](F))) :
    ‖mulCLM (C := C) (F := F) h‖ ≤ ‖h‖ := by
  have := LinearMap.norm_extendOfNorm_apply_le (f := genOp (C := C) (F := F) (k := k))
    (e := genFun (C := C) (F := F) (k := k)) denseRange_genFun 1 norm_genOp_le h
  rwa [one_mul] at this

/-- Uniqueness in vault `vector_valued_multiplication_operators`, item 3. -/
theorem mulCLM_unique (L : C₀(Rk k, 𝓛[C](F)) →L[ℂ] 𝓛[C](L2F C F k))
    (hL : ∀ (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)), HasCompactSupport φ →
      L (elem φ T) = mulL φ.toBCF * idT T) : L = mulCLM := by
  ext1 h
  refine induction_elem (P := fun h => L h = mulCLM h)
    (isClosed_eq L.continuous (mulCLM (C := C) (F := F) (k := k)).continuous) (by simp)
    (fun a b ha hb => ?_)
    (fun c a ha => ?_) (fun φ T hφ => ?_) h
  · simp only [map_add, ha, hb]
  · simp only [map_smul, ha]
  · rw [hL φ T hφ, mulCLM_elem]

omit [Grading C] [GradedHilbertModule C F] in
lemma elem_mul_elem (φ ψ : C₀(Rk k, ℂ)) (S T : 𝓛[C](F)) :
    elem φ S * elem ψ T = elem (φ * ψ) (S * T) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    change (φ x • S) * (ψ x • T) = (φ x * ψ x) • (S * T)
    rw [smul_mul_smul]

omit [Grading C] [GradedHilbertModule C F] in
lemma star_elem (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)) : star (elem φ T) = elem (star φ) (star T) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    change star (φ x • T) = star (φ x) • star T
    rw [star_smul]

lemma grading_elem (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)) : grading (elem φ T) = elem φ (grading T) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    change grading (φ x • T) = φ x • grading T
    rw [map_smul]

/-- `(M_φ ⊗ 1)(1 ⊗ S)(M_ψ ⊗ 1)(1 ⊗ T) = (M_{φψ} ⊗ 1)(1 ⊗ ST)`. -/
lemma mulL_idT_mul_mulL_idT (φ ψ : Rk k →ᵇ ℂ) (S T : 𝓛[C](F)) :
    mulL (C := C) (F := F) φ * idT S * (mulL ψ * idT T) = mulL (φ * ψ) * idT (S * T) := by
  rw [mulL_mul, idT_mul]
  calc mulL (C := C) (F := F) φ * idT S * (mulL ψ * idT T)
      = mulL φ * (idT S * mulL ψ) * idT T := by simp only [mul_assoc]
    _ = mulL φ * (mulL ψ * idT S) * idT T := by rw [ampl_mul_idT]
    _ = _ := by simp only [mul_assoc]

theorem mulCLM_mul (h g : C₀(Rk k, 𝓛[C](F))) :
    mulCLM (C := C) (F := F) (h * g) = mulCLM h * mulCLM g := by
  have hcont : Continuous fun p : 𝓛[C](L2F C F k) × 𝓛[C](L2F C F k) => p.1 * p.2 :=
    continuous_mul
  have step : ∀ (φ : C₀(Rk k, ℂ)) (S : 𝓛[C](F)) (g : C₀(Rk k, 𝓛[C](F))),
      mulCLM (C := C) (F := F) (elem φ S * g) = mulCLM (elem φ S) * mulCLM g := by
    intro φ S g
    refine induction_elem (P := fun g => mulCLM (C := C) (F := F) (elem φ S * g) =
        mulCLM (elem φ S) * mulCLM g)
      (isClosed_eq ((mulCLM (C := C) (F := F) (k := k)).continuous.comp
          (continuous_const.mul continuous_id))
        (continuous_const.mul (mulCLM (C := C) (F := F) (k := k)).continuous)) (by simp)
      (fun a b ha hb => ?_)
      (fun c a ha => ?_) (fun ψ T _ => ?_) g
    · simp only [mul_add, map_add, ha, hb]
    · simp only [mul_smul_comm, map_smul, ha]
    · rw [elem_mul_elem, mulCLM_elem, mulCLM_elem, mulCLM_elem, mulL_idT_mul_mulL_idT]; rfl
  refine induction_elem (P := fun h => mulCLM (C := C) (F := F) (h * g) = mulCLM h * mulCLM g)
    (isClosed_eq ((mulCLM (C := C) (F := F) (k := k)).continuous.comp
        (continuous_id.mul continuous_const))
      ((mulCLM (C := C) (F := F) (k := k)).continuous.mul continuous_const)) (by simp)
    (fun a b ha hb => ?_)
    (fun c a ha => ?_) (fun φ S _ => step φ S g) h
  · simp only [add_mul, map_add, ha, hb]
  · simp only [smul_mul_assoc, map_smul, ha]

theorem mulCLM_star (h : C₀(Rk k, 𝓛[C](F))) :
    mulCLM (C := C) (F := F) (star h) = star (mulCLM h) := by
  refine induction_elem (P := fun h => mulCLM (C := C) (F := F) (star h) = star (mulCLM h))
    (isClosed_eq ((mulCLM (C := C) (F := F) (k := k)).continuous.comp continuous_star)
      (continuous_star.comp (mulCLM (C := C) (F := F) (k := k)).continuous)) (by simp)
    (fun a b ha hb => ?_)
    (fun c a ha => ?_) (fun φ T _ => ?_) h
  · simp only [star_add, map_add, ha, hb]
  · simp only [star_smul, map_smul, ha]
  · rw [star_elem, mulCLM_elem, mulCLM_elem, star_mul, ← idT_star, ← mulL_star,
      ← ampl_mul_idT]
    rfl

theorem mulCLM_grading (h : C₀(Rk k, 𝓛[C](F))) :
    mulCLM (C := C) (F := F) (grading h) = grading (mulCLM h) := by
  refine induction_elem (P := fun h => mulCLM (C := C) (F := F) (grading h) = grading (mulCLM h))
    (isClosed_eq ((mulCLM (C := C) (F := F) (k := k)).continuous.comp continuous_grading)
      (continuous_grading.comp (mulCLM (C := C) (F := F) (k := k)).continuous)) (by simp)
    (fun a b ha hb => ?_)
    (fun c a ha => ?_) (fun φ T _ => ?_) h
  · simp only [map_add, ha, hb]
  · simp only [map_smul, ha]
  · rw [grading_elem, mulCLM_elem, mulCLM_elem, map_mul, grading_ampl, idT_grading]

/-- Vault `vector_valued_multiplication_operators`, item 3, and `module_dirac_estimates`,
item 1: `h ↦ M_h` is a graded ⋆-homomorphism `C₀(ℝᵏ, 𝓛_C(F)) → 𝓛_C(L²(ℝᵏ) ⊗ F)` (pointwise
grading on the source). -/
def mulHom : C₀(Rk k, 𝓛[C](F)) →⋆ᵍ 𝓛[C](L2F C F k) where
  toFun := mulCLM
  map_smul' := mulCLM.map_smul
  map_zero' := mulCLM.map_zero
  map_add' := mulCLM.map_add
  map_mul' := mulCLM_mul
  map_star' := mulCLM_star
  map_grading' h := mulCLM_grading h

lemma mulHom_apply (h : C₀(Rk k, 𝓛[C](F))) : mulHom (C := C) (F := F) h = mulCLM h := rfl

/-- `M_{φ T} = (M_φ ⊗ 1)(1 ⊗ T)` (vault `module_dirac_operators`, item 1). -/
theorem mulHom_elem (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)) :
    mulHom (elem φ T) = mulL (C := C) (F := F) φ.toBCF * idT T :=
  mulCLM_elem φ T

/-- Vault `module_dirac_estimates`, item 1: `‖M_h‖ ≤ sup_x ‖h(x)‖`. -/
theorem norm_mulHom_le (h : C₀(Rk k, 𝓛[C](F))) : ‖mulHom (C := C) (F := F) h‖ ≤ ‖h‖ :=
  norm_mulCLM_apply_le h

end MulOp

/-! ### Clifford systems -/

variable (k C F) in
/-- Vault `module_dirac_operators`, item 2: a **Clifford system** on `F`, a tuple
`δ = (δ_1, …, δ_k)` of odd self-adjoint operators with `δ_i δ_j + δ_j δ_i = 2 δ_{ij}`. -/
structure CliffordSystem where
  /-- The operators `δ_j`. -/
  δ : Fin k → 𝓛[C](F)
  isOdd : ∀ j, IsOdd (δ j)
  isSelfAdjoint : ∀ j, IsSelfAdjoint (δ j)
  anticomm : ∀ i j, δ i * δ j + δ j * δ i = if i = j then 2 else 0

namespace CliffordSystem

/-- Clifford systems are determined by their operators. -/
theorem ext_δ {δ δ' : CliffordSystem k C F} (h : δ.δ = δ'.δ) : δ = δ' := by
  cases δ; cases δ'; cases h; rfl

variable (δ : CliffordSystem k C F)

/-- `d(ξ) = ∑_j ξ_j δ_j` (vault `module_dirac_operators`, item 2). -/
def dOp (ξ : Rk k) : 𝓛[C](F) := ∑ j, ((ξ j : ℝ) : ℂ) • δ.δ j

/-- `d(ξ)² = |ξ|²`. -/
theorem dOp_mul_self (ξ : Rk k) : δ.dOp ξ * δ.dOp ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have e : δ.dOp ξ * δ.dOp ξ = ∑ i, ∑ j, ((ξ i * ξ j : ℝ) : ℂ) • (δ.δ i * δ.δ j) := by
    simp only [dOp, Finset.sum_mul_sum, smul_mul_smul, Complex.ofReal_mul]
  have e2 : δ.dOp ξ * δ.dOp ξ = ∑ i, ∑ j, ((ξ i * ξ j : ℝ) : ℂ) • (δ.δ j * δ.δ i) := by
    rw [e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (ξ j)]
  have key : δ.dOp ξ * δ.dOp ξ + δ.dOp ξ * δ.dOp ξ =
      ∑ i, ((ξ i * ξ i : ℝ) : ℂ) • (2 : 𝓛[C](F)) := by
    nth_rewrite 1 [e]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← smul_add, δ.anticomm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hn : ∑ i, ξ i * ξ i = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have h2 : (2 : ℂ) • (δ.dOp ξ * δ.dOp ξ) = (2 : ℂ) • (((‖ξ‖ ^ 2 : ℝ) : ℂ) • 1) := by
    rw [two_smul, key, ← Finset.sum_smul, ← Complex.ofReal_sum, hn, smul_comm,
      show (2 : 𝓛[C](F)) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two]]
  exact smul_right_injective _ two_ne_zero h2

theorem isSelfAdjoint_dOp (ξ : Rk k) : IsSelfAdjoint (δ.dOp ξ) := by
  refine isSelfAdjoint_sum _ fun j _ => ?_
  rw [IsSelfAdjoint, star_smul, (δ.isSelfAdjoint j).star_eq, Complex.star_def,
    Complex.conj_ofReal]

theorem isOdd_dOp (ξ : Rk k) : IsOdd (δ.dOp ξ) := by
  simp only [IsOdd, dOp, map_sum, map_smul, (δ.isOdd _).grading_eq, smul_neg,
    Finset.sum_neg_distrib]

/-! #### The graded commutant `𝓛_C(F)^δ` -/

lemma grading_mul_δ {T : 𝓛[C](F)} (hT : ∀ j, T * δ.δ j = δ.δ j * grading T) (j : Fin k) :
    grading T * δ.δ j = δ.δ j * T := by
  have h := congrArg grading (hT j)
  rw [map_mul, map_mul, (δ.isOdd j).grading_eq, Grading.grading_grading, mul_neg,
    neg_mul] at h
  exact neg_injective h

/-- Vault `module_dirac_operators`, item 4: the graded commutant `𝓛_C(F)^δ` of the Clifford
system, `{T | T δ_j = δ_j ε(T) for all j}` (equivalently `T₀ δ_j = δ_j T₀` and
`T₁ δ_j = -δ_j T₁`, see `mem_commutant_iff`), a closed graded ⋆-subalgebra. -/
def commutant : GradedSubalgebra 𝓛[C](F) where
  carrier := {T | ∀ j, T * δ.δ j = δ.δ j * grading T}
  add_mem' {S T} hS hT j := by
    simp only [Set.mem_ofPred_eq] at hS hT ⊢
    rw [add_mul, hS j, hT j, map_add, mul_add]
  zero_mem' j := by simp
  mul_mem' {S T} hS hT j := by
    simp only [Set.mem_ofPred_eq] at hS hT ⊢
    rw [mul_assoc, hT j, ← mul_assoc, hS j, mul_assoc, map_mul]
  smul_mem' c T hT j := by
    simp only [Set.mem_ofPred_eq] at hT ⊢
    rw [smul_mul_assoc, hT j, map_smul, mul_smul_comm]
  star_mem' {T} hT j := by
    simp only [Set.mem_ofPred_eq] at hT ⊢
    have h := congrArg star (δ.grading_mul_δ hT j)
    rw [star_mul, star_mul, (δ.isSelfAdjoint j).star_eq] at h
    rw [← h, map_star]
  isClosed' := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_grading)
  grading_mem' {T} hT j := by
    simp only [Set.mem_ofPred_eq] at hT ⊢
    rw [Grading.grading_grading]
    exact δ.grading_mul_δ hT j

theorem mem_commutant {T : 𝓛[C](F)} : T ∈ δ.commutant ↔ ∀ j, T * δ.δ j = δ.δ j * grading T :=
  Iff.rfl

/-- The vault's definition of the graded commutant: the even part commutes and the odd part
anticommutes with every `δ_j`. -/
theorem mem_commutant_iff {T : 𝓛[C](F)} : T ∈ δ.commutant ↔
    ∀ j, Grading.evenPart T * δ.δ j = δ.δ j * Grading.evenPart T ∧
      Grading.oddPart T * δ.δ j = -(δ.δ j * Grading.oddPart T) := by
  constructor
  · intro hT j
    have h1 := hT j
    have h2 := δ.grading_mul_δ hT j
    refine ⟨?_, ?_⟩
    · simp only [Grading.evenPart, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h1, h2]
      rw [add_comm]
    · simp only [Grading.oddPart, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h1, h2,
        ← smul_neg, neg_sub]
  · intro h j
    have e1 := Grading.evenPart_add_oddPart T
    have e2 := Grading.evenPart_sub_oddPart T
    rw [← e2]
    conv_lhs => rw [← e1]
    rw [add_mul, (h j).1, (h j).2, mul_sub, sub_eq_add_neg]

/-! #### The Clifford calculus `f ↦ f(d(ξ))` -/

/-- `f(d(ξ)) = f₀(|ξ|) + f₁(|ξ|) d(ξ)/|ξ|` (vault `scalar_clifford_homomorphisms` applied to the
odd self-adjoint unitary `d(ξ)/|ξ|`; `f(0)` at `ξ = 0`). -/
def cliffFun (f : 𝒮) (ξ : Rk k) : 𝓛[C](F) :=
  KTheory.evenPart f ‖ξ‖ • 1 + (KTheory.oddPart f ‖ξ‖ * ((‖ξ‖ : ℝ) : ℂ)⁻¹) • δ.dOp ξ

omit [Grading C] [CompleteSpace F] [GradedHilbertModule C F] in
lemma smul_one_add_smul_mul' {T : 𝓛[C](F)} {r2 : ℂ} (hT : T * T = r2 • 1) (a b c d : ℂ) :
    (a • 1 + b • T) * (c • 1 + d • T) = (a * c + b * d * r2) • 1 + (a * d + b * c) • T := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hT, smul_smul]
  module

lemma cliffFun_zero (f : 𝒮) : δ.cliffFun f 0 = f 0 • 1 := by
  simp [cliffFun, KTheory.evenPart, dOp]

/-- `f ↦ f(d(ξ))` is a graded ⋆-homomorphism `𝒮 → 𝓛_C(F)`. -/
def cliffHom (ξ : Rk k) : 𝒮 →⋆ᵍ 𝓛[C](F) where
  toFun f := δ.cliffFun f ξ
  map_smul' c f := by
    simp only [cliffFun, KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.smul_apply,
      smul_add, smul_smul, MonoidHom.id_apply]
    congr 2 <;> ring
  map_zero' := by simp [cliffFun, KTheory.evenPart, KTheory.oddPart]
  map_add' f g := by
    simp only [cliffFun, KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.add_apply]
    rw [show (f ‖ξ‖ + g ‖ξ‖ + (f (-‖ξ‖) + g (-‖ξ‖))) / 2 =
        (f ‖ξ‖ + f (-‖ξ‖)) / 2 + (g ‖ξ‖ + g (-‖ξ‖)) / 2 by ring,
      show (f ‖ξ‖ + g ‖ξ‖ - (f (-‖ξ‖) + g (-‖ξ‖))) / 2 * ((‖ξ‖ : ℝ) : ℂ)⁻¹ =
        (f ‖ξ‖ - f (-‖ξ‖)) / 2 * ((‖ξ‖ : ℝ) : ℂ)⁻¹ +
          (g ‖ξ‖ - g (-‖ξ‖)) / 2 * ((‖ξ‖ : ℝ) : ℂ)⁻¹ by ring, add_smul, add_smul]
    abel
  map_mul' f g := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [cliffFun_zero, SpectralAlgebra.mul_apply, smul_mul_smul_comm, mul_one]
    · have hr : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
      simp only [cliffFun]
      rw [smul_one_add_smul_mul' (δ.dOp_mul_self ξ)]
      simp only [KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.mul_apply]
      congr 2
      · push_cast; field_simp; ring
      · ring
  map_star' f := by
    simp only [cliffFun, star_add, star_smul, star_one, (δ.isSelfAdjoint_dOp ξ).star_eq,
      KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.star_apply, star_div₀, star_sub,
      star_add, star_ofNat, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  map_grading' f := by
    simp only [cliffFun, KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.grading_apply,
      neg_neg, map_add, map_smul, grading_one, (δ.isOdd_dOp ξ).grading_eq, smul_neg]
    rw [add_comm (f (-‖ξ‖)) (f ‖ξ‖), show (f (-‖ξ‖) - f ‖ξ‖) / 2 * ((‖ξ‖ : ℝ) : ℂ)⁻¹ =
      -((f ‖ξ‖ - f (-‖ξ‖)) / 2 * ((‖ξ‖ : ℝ) : ℂ)⁻¹) by ring, neg_smul, sub_eq_add_neg]

lemma cliffHom_apply (ξ : Rk k) (f : 𝒮) : δ.cliffHom ξ f = δ.cliffFun f ξ := rfl

/-- The symbol `ξ ↦ f(d(ξ)) = g₀(ξ) + ∑_j g_j(ξ) δ_j` in `C₀(ℝᵏ, 𝓛_C(F))`, with
`g₀(ξ) = f₀(|ξ|)`, `g_j(ξ) = f₁(|ξ|) ξ_j/|ξ|` (vault `module_dirac_operators`, item 3). -/
def symb (f : 𝒮) : C₀(Rk k, 𝓛[C](F)) :=
  elem (Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)) 1 +
    ∑ j, elem (Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j) (δ.δ j)

theorem symb_apply (f : 𝒮) (ξ : Rk k) : δ.symb f ξ = δ.cliffFun f ξ := by
  rw [symb, add_apply, c0_sum_apply, elem_apply, cliffFun, dOp,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [elem_apply, smul_smul]
  rfl

/-- `f ↦ (ξ ↦ f(d(ξ)))`, a graded ⋆-homomorphism `𝒮 → C₀(ℝᵏ, 𝓛_C(F))`. -/
def symbHom : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)) where
  toFun := δ.symb
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb (c • f) ξ = c • δ.symb f ξ
    rw [symb_apply, symb_apply]; exact map_smul (δ.cliffHom ξ) c f
  map_zero' := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb 0 ξ = 0
    rw [symb_apply]; exact map_zero (δ.cliffHom ξ)
  map_add' f g := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb (f + g) ξ = δ.symb f ξ + δ.symb g ξ
    rw [symb_apply, symb_apply, symb_apply]; exact map_add (δ.cliffHom ξ) f g
  map_mul' f g := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb (f * g) ξ = δ.symb f ξ * δ.symb g ξ
    rw [symb_apply, symb_apply, symb_apply]; exact map_mul (δ.cliffHom ξ) f g
  map_star' f := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb (star f) ξ = star (δ.symb f ξ)
    rw [symb_apply, symb_apply]; exact map_star (δ.cliffHom ξ) f
  map_grading' f := ZeroAtInftyContinuousMap.ext fun ξ => by
    change δ.symb (grading f) ξ = grading (δ.symb f ξ)
    rw [symb_apply, symb_apply]; exact (δ.cliffHom ξ).map_grading f

lemma symbHom_apply (f : 𝒮) : δ.symbHom f = δ.symb f := rfl

end CliffordSystem

/-! ### Dilations `h ↦ h_t = h(·/t)` -/

section Dilation

variable {D : Type*} [NonUnitalCStarAlgebra D] [Grading D]

/-- The dilation `h ↦ h_t`, `h_t(x) = h(x/t)`, a graded ⋆-homomorphism of `C₀(ℝᵏ, D)` (junk
value `id` for `t = 0`). -/
def dil (t : ℝ) : C₀(Rk k, D) →⋆ᵍ C₀(Rk k, D) :=
  if ht : t = 0 then GradedHom.id _
  else C0.pullbackHomeomorph D (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht))

theorem dil_apply {t : ℝ} (ht : t ≠ 0) (h : C₀(Rk k, D)) (x : Rk k) :
    dil t h x = h (t⁻¹ • x) := by
  simp only [dil, dite_eq_right ht]
  rfl

theorem norm_dil_le (t : ℝ) (h : C₀(Rk k, D)) : ‖dil t h‖ ≤ ‖h‖ :=
  NonUnitalStarAlgHom.norm_apply_le (dil t).toNonUnitalStarAlgHom h

/-- `t ↦ h_t` is norm continuous on `(0, ∞)`. -/
theorem continuousOn_dil (h : C₀(Rk k, D)) :
    ContinuousOn (fun t : ℝ => dil t h) (Set.Ioi 0) := by
  -- uniform closeness of `h(c ·)` and `h(c₀ ·)` for `c` near `c₀ > 0`
  have key : ∀ c₀ : ℝ, 0 < c₀ → ∀ δ > 0, ∀ᶠ c in 𝓝 c₀,
      ∀ x : Rk k, dist (h (c • x)) (h (c₀ • x)) ≤ δ / 2 := by
    intro c₀ hc₀ δ hδ
    obtain ⟨R, hR⟩ : ∃ R, ∀ x : Rk k, R ≤ ‖x‖ → ‖h x‖ < δ / 4 := by
      have h0 := h.zero_at_infty'
      rw [← Metric.cobounded_eq_cocompact] at h0
      have h2 := h0.eventually (Metric.ball_mem_nhds 0 (show 0 < δ / 4 by positivity))
      obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm).eventually_iff.1 h2
      exact ⟨R, fun x hx => by simpa using hR hx⟩
    obtain ⟨η, hη, hηh⟩ := Metric.uniformContinuous_iff.1
      (ZeroAtInftyContinuousMap.uniformContinuous h) (δ / 2) (by positivity)
    set ρ := 2 * (|R| + 1) / c₀ with hρ
    have hρ0 : 0 < ρ := by positivity
    filter_upwards [Metric.ball_mem_nhds c₀ (show 0 < min (c₀ / 2) (η / (ρ + 1)) by positivity)]
      with c hc x
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hc
    have hc' : c₀ / 2 < c := by linarith [abs_lt.1 hc.1]
    by_cases hx : ‖x‖ ≤ ρ
    · refine (hηh ?_).le
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      calc |c - c₀| * ‖x‖ ≤ η / (ρ + 1) * ρ :=
            mul_le_mul hc.2.le hx (norm_nonneg _) (by positivity)
        _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    · push Not at hx
      have h1 : R ≤ ‖c • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have : c₀ / 2 * ρ = |R| + 1 := by rw [hρ]; field_simp
        nlinarith [le_abs_self R, norm_nonneg x]
      have h2 : R ≤ ‖c₀ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc₀.le]
        have : c₀ * ρ = 2 * (|R| + 1) := by rw [hρ]; field_simp
        nlinarith [le_abs_self R, norm_nonneg x]
      calc dist (h (c • x)) (h (c₀ • x)) ≤ ‖h (c • x)‖ + ‖h (c₀ • x)‖ :=
            dist_le_norm_add_norm _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add (hR _ h1).le (hR _ h2).le
        _ = δ / 2 := by ring
  intro t₀ ht₀
  rw [Set.mem_Ioi] at ht₀
  refine Metric.tendsto_nhdsWithin_nhds.2 fun δ hδ => ?_
  have hev := ((continuousAt_inv₀ ht₀.ne').eventually (key t₀⁻¹ (inv_pos.2 ht₀) δ hδ))
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun t ht hdist => ?_⟩
  rw [Set.mem_Ioi] at ht
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_)
    (half_lt_self hδ)
  change dist (dil t h x) (dil t₀ h x) ≤ δ / 2
  rw [dil_apply ht.ne', dil_apply ht₀.ne']
  exact hηb hdist x

theorem dil_elem {t : ℝ} (ht : t ≠ 0) (φ : C₀(Rk k, ℂ)) (T : D) :
    dil t (elem φ T) = elem (rescaleC0 t⁻¹ (inv_ne_zero ht) φ) T := by
  ext x
  rw [dil_apply ht, elem_apply, elem_apply]
  rfl

end Dilation

/-! ### The dilated Dirac operators `f(D_t)` -/

/-- The unitary Fourier transform in the vault's normalization, `(𝓕 u)(ξ) =
(2π)^{-k/2} ∫ e^{-i⟨x, ξ⟩} u(x) dx`: Mathlib's `𝓕` followed by the dilation `U_{2π}`. -/
def fourierT (k : ℕ) : L2 k ≃ₗᵢ[ℂ] L2 k :=
  (fourierL2 k).trans (dilationEquiv k (2 * Real.pi) Real.two_pi_pos)

/-- `𝓕⁻¹ M_g 𝓕 = g(D)` for the vault's normalization (campaign design decision 3). -/
theorem fourierT_conj_mulOp (g : Rk k →ᵇ ℂ) :
    ((fourierT k).symm : L2 k →L[ℂ] L2 k) ∘L mulOp g ∘L (fourierT k : L2 k →L[ℂ] L2 k) =
      fourierMult g := by
  ext1 f
  have hl := Real.two_pi_pos
  have e1 : ∀ y, dilation k (2 * Real.pi) y = dilationEquiv k (2 * Real.pi) hl y := fun y => by
    rw [dilation_of_pos hl]; rfl
  have e2 : ∀ y, dilation k (2 * Real.pi)⁻¹ y = (dilationEquiv k (2 * Real.pi) hl).symm y :=
    fun y => by rw [dilation_of_pos (inv_pos.2 hl)]; rfl
  have h := congr($(dilation_conj_mulOp (n := k) hl g) (fourierL2CLM k f))
  simp only [ContinuousLinearMap.comp_apply, e1, e2] at h
  simp only [fourierMult, symbolOp, ContinuousLinearMap.comp_apply]
  change (fourierL2 k).symm ((dilationEquiv k (2 * Real.pi) hl).symm
    (mulOp g (dilationEquiv k (2 * Real.pi) hl (fourierL2CLM k f)))) = _
  rw [h]
  rfl

variable (C F) in
/-- `𝓕 ⊗ 1`, an even unitary of `L²(ℝᵏ) ⊗ F`. -/
def fourierU : EvenUnitary C (L2F C F k) (L2F C F k) :=
  InteriorTensor.unitaryTensor (scalarHom C F)
    (ScalarHilb.evenUnitary (γ := HilbGrading.trivial _) (γ' := HilbGrading.trivial _)
      (fourierT k) fun _ => rfl)

/-- `(X ⊗ 1)(1 ⊗ S)(Y ⊗ 1)(1 ⊗ T) = (XY ⊗ 1)(1 ⊗ ST)`. -/
lemma ampl_idT_mul_ampl_idT (X Y : L2 k →L[ℂ] L2 k) (S T : 𝓛[C](F)) :
    ampl (C := C) (F := F) X * idT S * (ampl Y * idT T) = ampl (X * Y) * idT (S * T) := by
  rw [ampl_mul, idT_mul]
  calc ampl (C := C) (F := F) X * idT S * (ampl Y * idT T)
      = ampl X * (idT S * ampl Y) * idT T := by simp only [mul_assoc]
    _ = ampl X * (ampl Y * idT S) * idT T := by rw [ampl_mul_idT]
    _ = _ := by simp only [mul_assoc]

/-- `(X ⊗ 1)(1 ⊗ T)` is compact for compact `X` and `T` (vault
`hilbert_space_tensor_identities`, item 3). -/
lemma ampl_mul_idT_mem_compacts {X : L2 k →L[ℂ] L2 k} (hX : IsCompactOperator X)
    {T : 𝓛[C](F)} (hT : T ∈ 𝒦[C](F)) : ampl (C := C) (F := F) X * idT T ∈ 𝒦[C](L2F C F k) :=
  tensorOne_mul_oneTensor_mem_compacts C ((ScalarHilb.toAdjointable_mem_compacts_iff X).2 hX) hT

/-- Every value of `h_t` is a value of `h`. -/
lemma exists_dil_apply_eq {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] (t : ℝ)
    (h : C₀(Rk k, D)) (x : Rk k) : ∃ y, dil t h x = h y := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨x, by simp only [dil, dite_eq_left]; rfl⟩
  · exact ⟨t⁻¹ • x, dil_apply ht h x⟩

/-- `M_q = ∑_y (M_{ρ_y} ⊗ 1)(1 ⊗ h(y))` for the approximants `q = ∑_y ρ_y h(y)`. -/
lemma mulHom_sum_elem (t' : Finset (Rk k)) (ρ : Rk k → C₀(Rk k, ℂ)) (h : C₀(Rk k, 𝓛[C](F))) :
    mulHom (∑ y ∈ t', elem (ρ y) (h y)) =
      ∑ y ∈ t', mulL (C := C) (F := F) (ρ y).toBCF * idT (h y) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => mulHom_elem _ _

/-- Vault `module_dirac_estimates`, item 6 (`S` even): if `S` commutes with every value of `h`,
then `1 ⊗ S` commutes with `M_h`. -/
theorem idT_mul_mulHom_of_commute (S : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F)))
    (hh : ∀ x, S * h x = h x * S) : idT S * mulHom h = mulHom h * idT S := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε' : 0 < ε / (2 * ‖S‖ + 1) := by positivity
  obtain ⟨t', ρ, hρ, hq⟩ := exists_approx h hε'
  set q := ∑ y ∈ t', elem (ofRealCc (ρ y) (hρ y)) (h y) with hqdef
  have hq' : idT (k := k) S * mulHom q = mulHom q * idT S := by
    rw [hqdef, mulHom_sum_elem, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← ampl_mul_idT, mul_assoc, ← idT_mul, hh, idT_mul, mul_assoc]
  have hM : mulHom (C := C) (F := F) (k := k) h = mulHom (h - q) + mulHom q := by
    rw [map_sub, sub_add_cancel]
  rw [dist_eq_norm, hM, mul_add, add_mul, hq',
    show ∀ a b c : 𝓛[C](L2F C F k), a + c - (b + c) = a - b from fun a b c => by abel]
  calc _ ≤ ‖idT (k := k) S * mulHom (h - q)‖ + ‖mulHom (h - q) * idT S‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖h - q‖ + ‖h - q‖ * ‖S‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (norm_idT_le _) (norm_mulHom_le _)
          (norm_nonneg _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul (norm_mulHom_le _) (norm_idT_le _)
          (norm_nonneg _) (norm_nonneg _)))
    _ = (2 * ‖S‖) * ‖h - q‖ := by ring
    _ ≤ (2 * ‖S‖ + 1) * (ε / (2 * ‖S‖ + 1)) :=
        mul_le_mul (by linarith) hq (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

/-- Vault `module_dirac_estimates`, item 6 (`S` odd): if `S h(x) = ε(h(x)) S` for every `x`
(graded commutation with the odd `S`), then `(1 ⊗ S) M_h = ε(M_h) (1 ⊗ S)`. -/
theorem idT_mul_mulHom_of_gradedCommute (S : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F)))
    (hh : ∀ x, S * h x = grading (h x) * S) :
    idT S * mulHom h = grading (mulHom h) * idT S := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε' : 0 < ε / (2 * ‖S‖ + 1) := by positivity
  obtain ⟨t', ρ, hρ, hq⟩ := exists_approx h hε'
  set q := ∑ y ∈ t', elem (ofRealCc (ρ y) (hρ y)) (h y) with hqdef
  have hq' : idT (k := k) S * mulHom q = grading (mulHom q) * idT S := by
    rw [hqdef, mulHom_sum_elem, Finset.mul_sum,
      map_sum (grading : 𝓛[C](L2F C F k) →⋆ₙₐ[ℂ] 𝓛[C](L2F C F k)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc idT (k := k) S * (mulL (C := C) (F := F) (ofRealCc (ρ y) (hρ y)).toBCF * idT (h y))
        = mulL (ofRealCc (ρ y) (hρ y)).toBCF * idT (S * h y) := by
          rw [← mul_assoc, ← ampl_mul_idT, mul_assoc, ← idT_mul]
      _ = mulL (ofRealCc (ρ y) (hρ y)).toBCF * idT (grading (h y)) * idT S := by
          rw [hh, idT_mul, mul_assoc]
      _ = grading (mulL (ofRealCc (ρ y) (hρ y)).toBCF * idT (h y)) * idT S := by
          rw [map_mul (grading : 𝓛[C](L2F C F k) →⋆ₙₐ[ℂ] 𝓛[C](L2F C F k)), grading_ampl,
            idT_grading]
  have hM : mulHom (C := C) (F := F) (k := k) h = mulHom (h - q) + mulHom q := by
    rw [map_sub, sub_add_cancel]
  rw [dist_eq_norm, hM, mul_add,
    map_add (grading : 𝓛[C](L2F C F k) →⋆ₙₐ[ℂ] 𝓛[C](L2F C F k)), add_mul, hq',
    show ∀ a b c : 𝓛[C](L2F C F k), a + c - (b + c) = a - b from fun a b c => by abel]
  calc _ ≤ ‖idT (k := k) S * mulHom (h - q)‖ + ‖grading (mulHom (h - q)) * idT S‖ :=
        norm_sub_le _ _
    _ ≤ ‖S‖ * ‖h - q‖ + ‖h - q‖ * ‖S‖ := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul (norm_idT_le _) (norm_mulHom_le _)
          (norm_nonneg _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_grading _).trans_le (norm_mulHom_le _))
          (norm_idT_le _) (norm_nonneg _) (norm_nonneg _)))
    _ = (2 * ‖S‖) * ‖h - q‖ := by ring
    _ ≤ (2 * ‖S‖ + 1) * (ε / (2 * ‖S‖ + 1)) :=
        mul_le_mul (by linarith) hq (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

lemma mulHom_dil_sum_elem {t : ℝ} (ht : t ≠ 0) (t' : Finset (Rk k)) (ρ : Rk k → C₀(Rk k, ℂ))
    (T : Rk k → 𝓛[C](F)) :
    mulHom (dil t (∑ y ∈ t', elem (ρ y) (T y))) =
      ∑ y ∈ t', mulL (C := C) (F := F) (rescale t⁻¹ (ρ y).toBCF) * idT (T y) := by
  rw [map_sum (dil t), map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dil_elem ht, mulHom_elem, rescaleC0_toBCF]

lemma ampl_fourierMult_rescale_zero (c : ℝ) :
    ampl (C := C) (F := F) (fourierMult (rescale c ((0 : C₀(Rk k, ℂ)).toBCF))) = 0 := by
  have h1 : rescale c ((0 : C₀(Rk k, ℂ)).toBCF) = 0 := by ext x; rfl
  rw [h1, show fourierMult (0 : Rk k →ᵇ ℂ) = 0 from map_zero (fourierMultStarAlgHom k), ampl_zero]

omit [CStarModule Cᵐᵒᵖ F] in
lemma twisted_split {R : Type*} [Ring R] [Module ℂ R] (P A B : R) (c : ℂ) :
    P * A - c • (A * P) = (P * (A - B) - c • ((A - B) * P)) + (P * B - c • (B * P)) := by
  simp only [mul_sub, sub_mul, smul_sub]
  abel

set_option maxHeartbeats 800000 in
-- long proof through `𝓛[C](L²(ℝᵏ) ⊗ F)` (many elaborations of operator products)
/-- The core of vault `module_dirac_estimates`, item 4: if `P_t = ∑ᵢ gᵢ(t⁻¹D) ⊗ Sᵢ` with
`Sᵢ h(x) = c h(x) Sᵢ`, then `‖P_t M_{h_t} - c M_{h_t} P_t‖ → 0` as `t → ∞`. -/
theorem tendsto_twisted_commutator {ι : Type*} (s : Finset ι) (g : ι → C₀(Rk k, ℂ))
    (S : ι → 𝓛[C](F)) (c : ℂ) (h : C₀(Rk k, 𝓛[C](F)))
    (hc : ∀ i ∈ s, ∀ x, S i * h x = c • (h x * S i)) (P : ℝ → 𝓛[C](L2F C F k))
    (hP : ∀ t, 0 < t →
      P t = ∑ i ∈ s, ampl (fourierMult (rescale t⁻¹ (g i).toBCF)) * idT (S i)) :
    Tendsto (fun t : ℝ => ‖P t * mulHom (dil t h) - c • (mulHom (dil t h) * P t)‖) atTop
      (𝓝 0) := by
  set B := ∑ i ∈ s, ‖g i‖ * ‖S i‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hPb : ∀ t, 0 < t → ‖P t‖ ≤ B := by
    intro t ht
    rw [hP t ht]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_idT_le _) (norm_nonneg _)
      (norm_nonneg _))
    refine (norm_ampl_le _).trans ((norm_fourierMult_le _).trans ((norm_rescale_le _ _).trans ?_))
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := (1 + ‖c‖) * B + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨t', ρ, hρ, hq⟩ := exists_approx h (show 0 < ε / (2 * K) by positivity)
  let ρ' : Rk k → C₀(Rk k, ℂ) := fun y => ofRealCc (ρ y) (hρ y)
  have hlim : Tendsto (fun t : ℝ => ∑ i ∈ s, ∑ y ∈ t',
      ‖fourierMult (rescale t⁻¹ (g i).toBCF) ∘L mulOp (rescale t⁻¹ (ρ' y).toBCF) -
        mulOp (rescale t⁻¹ (ρ' y).toBCF) ∘L fourierMult (rescale t⁻¹ (g i).toBCF)‖ *
        ‖S i * h y‖) atTop (𝓝 0) := by
    have := tendsto_finsetSum s fun i _ => tendsto_finsetSum t' fun y _ =>
      (tendsto_norm_commutator_atTop (g i) (ρ' y)).mul_const ‖S i * h y‖
    simpa using this
  have hqb : ∀ t, 0 < t →
      ‖P t * mulHom (dil t (∑ y ∈ t', elem (ρ' y) (h y))) -
        c • (mulHom (dil t (∑ y ∈ t', elem (ρ' y) (h y))) * P t)‖ ≤
      ∑ i ∈ s, ∑ y ∈ t',
        ‖fourierMult (rescale t⁻¹ (g i).toBCF) ∘L mulOp (rescale t⁻¹ (ρ' y).toBCF) -
          mulOp (rescale t⁻¹ (ρ' y).toBCF) ∘L fourierMult (rescale t⁻¹ (g i).toBCF)‖ *
        ‖S i * h y‖ := by
    intro t ht
    have e2 : mulHom (C := C) (F := F) (dil t (∑ y ∈ t', elem (ρ' y) (h y))) * P t =
        ∑ i ∈ s, ∑ y ∈ t', mulL (rescale t⁻¹ (ρ' y).toBCF) * idT (h y) *
          (ampl (fourierMult (rescale t⁻¹ (g i).toBCF)) * idT (S i)) := by
      rw [hP t ht, mulHom_dil_sum_elem ht.ne', Finset.sum_mul_sum, Finset.sum_comm]
    rw [e2, hP t ht, mulHom_dil_sum_elem ht.ne', Finset.sum_mul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [ampl_idT_mul_ampl_idT, ampl_idT_mul_ampl_idT, ← mul_smul_comm, ← idT_smul, ← hc i hi y,
      ← sub_mul, ← ampl_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_ampl_le _) (norm_idT_le _) (norm_nonneg _)
      (norm_nonneg _))
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0]
    with t h1 ht
  rw [dist_zero_right, norm_norm]
  set q := ∑ y ∈ t', elem (ρ' y) (h y) with hqdef
  have hAB : mulHom (C := C) (F := F) (dil t h) - mulHom (dil t q) = mulHom (dil t (h - q)) := by
    rw [map_sub (dil (k := k) (D := 𝓛[C](F)) t), map_sub (mulHom (C := C) (F := F) (k := k))]
  have hdiff : P t * mulHom (C := C) (F := F) (dil t h) -
        c • (mulHom (C := C) (F := F) (dil t h) * P t) =
      (P t * mulHom (C := C) (F := F) (dil t (h - q)) -
          c • (mulHom (C := C) (F := F) (dil t (h - q)) * P t)) +
        (P t * mulHom (C := C) (F := F) (dil t q) -
          c • (mulHom (C := C) (F := F) (dil t q) * P t)) := by
    rw [← hAB]
    exact twisted_split _ _ _ c
  have hhq : ‖mulHom (C := C) (F := F) (dil t (h - q))‖ ≤ ε / (2 * K) :=
    ((norm_mulHom_le _).trans (norm_dil_le t _)).trans hq
  have hb1 : ‖P t * mulHom (C := C) (F := F) (dil t (h - q)) -
      c • (mulHom (C := C) (F := F) (dil t (h - q)) * P t)‖ ≤
      (1 + ‖c‖) * B * (ε / (2 * K)) := by
    calc _ ≤ ‖P t * mulHom (C := C) (F := F) (dil t (h - q))‖ +
          ‖c • (mulHom (C := C) (F := F) (dil t (h - q)) * P t)‖ :=
          norm_sub_le _ _
      _ ≤ B * (ε / (2 * K)) + ‖c‖ * ((ε / (2 * K)) * B) := by
          refine add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hPb t ht) hhq (norm_nonneg _)
            hB0)) ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hhq (hPb t ht)
            (norm_nonneg _) (by positivity))) (norm_nonneg _)
      _ = _ := by ring
  have hb2 : (1 + ‖c‖) * B * (ε / (2 * K)) ≤ ε / 2 := by
    have e : ε / 2 * (2 * K) = (1 + ‖c‖) * B * ε + ε := by rw [hK]; ring
    rw [mul_div_assoc', div_le_iff₀ (by positivity), e]
    exact le_add_of_nonneg_right hε.le
  rw [hdiff]
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hb1.trans hb2) ((hqb t ht).trans_lt h1)
    _ = ε := add_halves ε

lemma fourierU_conj_ampl (X : L2 k →L[ℂ] L2 k) :
    (fourierU C F).conj (ampl (((fourierT k).symm : L2 k →L[ℂ] L2 k) ∘L X ∘L
      (fourierT k : L2 k →L[ℂ] L2 k))) = ampl (C := C) (F := F) X := by
  rw [ampl, fourierU, HilbTensor.unitaryTensor_conj_tensorOne, ampl]
  congr 1
  refine (EvenUnitary.conj_eq_iff _).mpr fun x => ?_
  change fourierT k ((fourierT k).symm (X (fourierT k x))) = X (fourierT k x)
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- `(𝓕 ⊗ 1)⋆ (M_g ⊗ 1) (𝓕 ⊗ 1) = g(D) ⊗ 1`. -/
lemma fourierU_symm_conj_mulL (g : Rk k →ᵇ ℂ) :
    (fourierU C F).symm.conj (mulL g) = ampl (C := C) (F := F) (fourierMult g) :=
  EvenUnitary.symm_conj_eq_of_conj_eq _ (by
    rw [← fourierT_conj_mulOp, fourierU_conj_ampl])

/-- `(𝓕 ⊗ 1)⋆ (1 ⊗ T) (𝓕 ⊗ 1) = 1 ⊗ T`. -/
lemma fourierU_symm_conj_idT (T : 𝓛[C](F)) :
    (fourierU C F).symm.conj (idT (k := k) T) = idT T :=
  EvenUnitary.symm_conj_eq_of_conj_eq _ (HilbTensor.unitaryTensor_conj_oneTensor C _ T)

namespace CliffordSystem

variable (δ : CliffordSystem k C F)

/-- `f ↦ f(d/t)`, `ξ ↦ f(d(ξ)/t)`, a graded ⋆-homomorphism `𝒮 → C₀(ℝᵏ, 𝓛_C(F))` (vault
`module_dirac_operators`, item 3). -/
def diracSymbol (t : ℝ) : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)) := (dil t).comp δ.symbHom

/-- Vault `module_dirac_operators`, item 3: the **dilated Dirac operator**
`f(D_t) = (𝓕 ⊗ 1)⋆ M_{f(d/t)} (𝓕 ⊗ 1)`, as a graded ⋆-homomorphism `𝒮 → 𝓛_C(L²(ℝᵏ) ⊗ F)`
(vault `module_dirac_estimates`, item 2). -/
def diracCalc (t : ℝ) : 𝒮 →⋆ᵍ 𝓛[C](L2F C F k) :=
  (fourierU C F).symm.conj.comp (mulHom.comp (δ.diracSymbol t))

theorem diracCalc_apply (t : ℝ) (f : 𝒮) :
    δ.diracCalc t f = (fourierU C F).symm.conj (mulHom (δ.diracSymbol t f)) := rfl

/-- The explicit formula `f(D_t) = g₀(t⁻¹D) ⊗ 1 + ∑_j (g_j(t⁻¹D) ⊗ 1)(1 ⊗ δ_j)` of vault
`module_dirac_operators`. -/
theorem diracCalc_eq {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    δ.diracCalc t f =
      ampl (fourierMult (rescale t⁻¹
        (Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)).toBCF)) +
      ∑ j, ampl (fourierMult (rescale t⁻¹
        (Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j).toBCF)) * idT (δ.δ j) := by
  have ht' : t ≠ 0 := ht.ne'
  rw [diracCalc_apply, diracSymbol, GradedHom.comp_apply, symbHom_apply, symb,
    map_add (dil t), map_sum (dil t), dil_elem ht', map_add (mulHom (C := C) (F := F) (k := k)),
    map_sum (mulHom (C := C) (F := F) (k := k)), mulHom_elem,
    idT_one, mul_one, map_add (fourierU (k := k) C F).symm.conj,
    map_sum (fourierU (k := k) C F).symm.conj,
    rescaleC0_toBCF, fourierU_symm_conj_mulL]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dil_elem ht', mulHom_elem, map_mul (fourierU (k := k) C F).symm.conj, rescaleC0_toBCF,
    fourierU_symm_conj_mulL, fourierU_symm_conj_idT]

theorem norm_diracCalc_le (t : ℝ) (f : 𝒮) : ‖δ.diracCalc t f‖ ≤ ‖f‖ :=
  NonUnitalStarAlgHom.norm_apply_le (δ.diracCalc t).toNonUnitalStarAlgHom f

/-! ### The estimates (vault `module_dirac_estimates`) -/

/-- Vault `module_dirac_estimates`, item 2: `t ↦ f(D_t)` is norm continuous on `(0, ∞)`. -/
theorem continuousOn_diracCalc (f : 𝒮) :
    ContinuousOn (fun t : ℝ => δ.diracCalc t f) (Set.Ioi 0) :=
  (lipschitzWith_one_starHom ((fourierU (k := k) C F).symm.conj.comp
    (mulHom (C := C) (F := F) (k := k))).toNonUnitalStarAlgHom).continuous.comp_continuousOn
    (continuousOn_dil (δ.symb f))

/-- Vault `module_dirac_estimates`, item 3: `f(D_t) M_h` is compact for
`h ∈ C₀(ℝᵏ, 𝒦_C(F))`. -/
theorem diracCalc_mul_mulHom_mem_compacts {t : ℝ} (ht : 0 < t) (f : 𝒮)
    (h : C₀(Rk k, 𝓛[C](F))) (hh : ∀ x, h x ∈ 𝒦[C](F)) :
    δ.diracCalc t f * mulHom h ∈ 𝒦[C](L2F C F k) := by
  have hK : IsClosed ((𝒦[C](L2F C F k) : Set 𝓛[C](L2F C F k))) := ClosedStarIdeal.isClosed _
  have ht' : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  rw [← SetLike.mem_coe, ← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε' : 0 < ε / (‖f‖ + 1) := by positivity
  obtain ⟨t', ρ, hρ, hq⟩ := exists_approx h hε'
  set q := ∑ y ∈ t', elem (ofRealCc (ρ y) (hρ y)) (h y) with hqdef
  refine ⟨δ.diracCalc t f * mulHom q, ?_, ?_⟩
  · rw [SetLike.mem_coe, hqdef, mulHom_sum_elem, Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    rw [δ.diracCalc_eq ht, add_mul, Finset.sum_mul]
    refine add_mem ?_ (sum_mem fun j _ => ?_)
    · rw [← mul_assoc, ← ampl_mul]
      refine ampl_mul_idT_mem_compacts ?_ (hh y)
      have := isCompactOperator_fourierMult_comp_mulOp
        (rescaleC0 t⁻¹ ht' (Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)))
        (ofRealCc (ρ y) (hρ y))
      rwa [rescaleC0_toBCF] at this
    · rw [ampl_idT_mul_ampl_idT]
      refine ampl_mul_idT_mem_compacts ?_ (ClosedStarIdeal.mul_mem_left _ (hh y))
      have := isCompactOperator_fourierMult_comp_mulOp
        (rescaleC0 t⁻¹ ht' (Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j))
        (ofRealCc (ρ y) (hρ y))
      rwa [rescaleC0_toBCF] at this
  · rw [dist_eq_norm, ← mul_sub, ← map_sub]
    calc _ ≤ ‖δ.diracCalc t f‖ * ‖mulHom (C := C) (F := F) (k := k) (h - q)‖ := norm_mul_le _ _
      _ ≤ ‖f‖ * (ε / (‖f‖ + 1)) := mul_le_mul (δ.norm_diracCalc_le t f)
          ((norm_mulHom_le _).trans hq) (norm_nonneg _) (norm_nonneg _)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg f]

/-- Vault `module_dirac_estimates`, item 3: `M_h f(D_t)` is compact for
`h ∈ C₀(ℝᵏ, 𝒦_C(F))`. -/
theorem mulHom_mul_diracCalc_mem_compacts {t : ℝ} (ht : 0 < t) (f : 𝒮)
    (h : C₀(Rk k, 𝓛[C](F))) (hh : ∀ x, h x ∈ 𝒦[C](F)) :
    mulHom h * δ.diracCalc t f ∈ 𝒦[C](L2F C F k) := by
  have h1 := star_mem (δ.diracCalc_mul_mulHom_mem_compacts ht (star f) (star h)
    fun x => star_mem (hh x))
  rwa [star_mul, map_star, map_star, star_star, star_star] at h1

lemma oddC0_eq_zero_of_isEven {f : 𝒮} (hf : IsEven f) (j : Fin k) :
    Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j = 0 :=
  ZeroAtInftyContinuousMap.ext fun v => by
    rw [Analysis.OscFactor.oddC0_apply]
    have h1 : f (-‖v‖) = f ‖v‖ := by
      have := congrArg (fun g : 𝒮 => g ‖v‖) hf
      simpa using this
    change (f ‖v‖ - f (-‖v‖)) / 2 * _ * _ = 0
    rw [h1, sub_self, zero_div, zero_mul, zero_mul]

lemma evenC0_eq_zero_of_isOdd {f : 𝒮} (hf : IsOdd f) :
    Analysis.OscFactor.evenC0 (n := k) (show C₀(ℝ, ℂ) from f) = 0 :=
  ZeroAtInftyContinuousMap.ext fun v => by
    rw [Analysis.OscFactor.evenC0_apply]
    have h1 : f (-‖v‖) = -f ‖v‖ := by
      have := congrArg (fun g : 𝒮 => g ‖v‖) hf
      simpa using this
    change (f ‖v‖ + f (-‖v‖)) / 2 = 0
    rw [h1, add_neg_cancel, zero_div]

/-- For even `f`: `f(D_t) = g₀(t⁻¹D) ⊗ 1`. -/
lemma diracCalc_eq_of_isEven {f : 𝒮} (hf : IsEven f) {t : ℝ} (ht : 0 < t) :
    δ.diracCalc t f = ∑ _i ∈ (Finset.univ : Finset Unit),
      ampl (fourierMult (rescale t⁻¹
        (Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)).toBCF)) * idT 1 := by
  rw [δ.diracCalc_eq ht]
  simp only [oddC0_eq_zero_of_isEven hf, ampl_fourierMult_rescale_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  simp only [Finset.univ_unique, Finset.sum_singleton, idT_one, mul_one]

/-- For odd `f`: `f(D_t) = ∑_j (g_j(t⁻¹D) ⊗ 1)(1 ⊗ δ_j)`. -/
lemma diracCalc_eq_of_isOdd {f : 𝒮} (hf : IsOdd f) {t : ℝ} (ht : 0 < t) :
    δ.diracCalc t f = ∑ j ∈ (Finset.univ : Finset (Fin k)),
      ampl (fourierMult (rescale t⁻¹
        (Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j).toBCF)) * idT (δ.δ j) := by
  rw [δ.diracCalc_eq ht, evenC0_eq_zero_of_isOdd hf, ampl_fourierMult_rescale_zero,
    zero_add]

/-- Vault `module_dirac_estimates`, item 4, for even `f` (then `h` is arbitrary):
`‖[f(D_t), M_{h_t}]‖ → 0`. -/
theorem tendsto_commutator_of_isEven_left {f : 𝒮} (hf : IsEven f) (h : C₀(Rk k, 𝓛[C](F))) :
    Tendsto (fun t : ℝ => ‖δ.diracCalc t f * mulHom (dil t h) -
      mulHom (dil t h) * δ.diracCalc t f‖) atTop (𝓝 0) := by
  have := tendsto_twisted_commutator (Finset.univ : Finset Unit)
    (fun _ => Analysis.OscFactor.evenC0 (show C₀(ℝ, ℂ) from f)) (fun _ => 1) 1 h
    (fun _ _ x => by rw [one_mul, mul_one, one_smul]) (fun t => δ.diracCalc t f)
    (fun t ht => δ.diracCalc_eq_of_isEven hf ht)
  simpa only [one_smul] using this

/-- Vault `module_dirac_estimates`, item 4, for odd `f`: if `δ_j h(x) = c h(x) δ_j` for all `j`
and `x`, then `‖f(D_t) M_{h_t} - c M_{h_t} f(D_t)‖ → 0`. -/
theorem tendsto_twisted_commutator_of_isOdd {f : 𝒮} (hf : IsOdd f) (c : ℂ)
    (h : C₀(Rk k, 𝓛[C](F))) (hc : ∀ j x, δ.δ j * h x = c • (h x * δ.δ j)) :
    Tendsto (fun t : ℝ => ‖δ.diracCalc t f * mulHom (dil t h) -
      c • (mulHom (dil t h) * δ.diracCalc t f)‖) atTop (𝓝 0) :=
  tendsto_twisted_commutator Finset.univ
    (fun j => Analysis.OscFactor.oddC0 (show C₀(ℝ, ℂ) from f) j) δ.δ c h
    (fun j _ x => hc j x) (fun t => δ.diracCalc t f) (fun _ ht => δ.diracCalc_eq_of_isOdd hf ht)

/-- Vault `module_dirac_estimates`, item 4, for `h` with even values in `𝓛_C(F)^δ` (then `f`
is arbitrary): `‖[f(D_t), M_{h_t}]‖ → 0`. -/
theorem tendsto_commutator_of_isEven_right (f : 𝒮) (h : C₀(Rk k, 𝓛[C](F)))
    (hh : ∀ x, h x ∈ δ.commutant ∧ IsEven (h x)) :
    Tendsto (fun t : ℝ => ‖δ.diracCalc t f * mulHom (dil t h) -
      mulHom (dil t h) * δ.diracCalc t f‖) atTop (𝓝 0) := by
  have h0 := δ.tendsto_commutator_of_isEven_left (Grading.isEven_evenPart f) h
  have h1 := δ.tendsto_twisted_commutator_of_isOdd (Grading.isOdd_oddPart f) 1 h
    (fun j x => by
      have e := (hh x).1 j
      rw [(hh x).2.grading_eq] at e
      rw [one_smul, e])
  simp only [one_smul] at h1
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa using h0.add h1)
  have e : δ.diracCalc t f = δ.diracCalc t (Grading.evenPart f) +
      δ.diracCalc t (Grading.oddPart f) := by
    rw [← map_add, Grading.evenPart_add_oddPart]
  rw [e, add_mul, mul_add]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  abel

/-- Vault `module_dirac_estimates`, item 4, for odd `f` and `h` with odd values in
`𝓛_C(F)^δ`: `‖f(D_t) M_{h_t} + M_{h_t} f(D_t)‖ → 0`. -/
theorem tendsto_anticommutator_of_isOdd {f : 𝒮} (hf : IsOdd f) (h : C₀(Rk k, 𝓛[C](F)))
    (hh : ∀ x, h x ∈ δ.commutant ∧ IsOdd (h x)) :
    Tendsto (fun t : ℝ => ‖δ.diracCalc t f * mulHom (dil t h) +
      mulHom (dil t h) * δ.diracCalc t f‖) atTop (𝓝 0) := by
  have h1 := δ.tendsto_twisted_commutator_of_isOdd hf (-1) h (fun j x => by
    have e := (hh x).1 j
    rw [(hh x).2.grading_eq, mul_neg] at e
    rw [neg_one_smul, e, neg_neg])
  simpa only [neg_one_smul, sub_neg_eq_add] using h1

lemma dOp_commute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = δ.δ j * S) (ξ : Rk k) :
    S * δ.dOp ξ = δ.dOp ξ * S := by
  simp only [dOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hS]

lemma dOp_anticommute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = -(δ.δ j * S)) (ξ : Rk k) :
    S * δ.dOp ξ = -(δ.dOp ξ * S) := by
  simp only [dOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hS, smul_neg,
    Finset.sum_neg_distrib]

lemma cliffFun_commute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = δ.δ j * S) (f : 𝒮) (ξ : Rk k) :
    S * δ.cliffFun f ξ = δ.cliffFun f ξ * S := by
  simp only [cliffFun, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    δ.dOp_commute S hS]

lemma cliffFun_anticommute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = -(δ.δ j * S)) (f : 𝒮)
    (ξ : Rk k) : S * δ.cliffFun f ξ = grading (δ.cliffFun f ξ) * S := by
  simp only [cliffFun, map_add, map_smul, grading_one, (δ.isOdd_dOp ξ).grading_eq, mul_add,
    add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, δ.dOp_anticommute S hS, smul_neg,
    neg_mul]

/-- Vault `module_dirac_estimates`, item 6 (`S` even): if `S` commutes with every `δ_j`, then
`1 ⊗ S` commutes with `f(D_t)`. -/
theorem idT_mul_diracCalc_of_commute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = δ.δ j * S)
    (t : ℝ) (f : 𝒮) : idT S * δ.diracCalc t f = δ.diracCalc t f * idT S := by
  have hX := idT_mul_mulHom_of_commute (k := k) S (δ.diracSymbol t f) fun x => by
    obtain ⟨y, hy⟩ := exists_dil_apply_eq t (δ.symb f) x
    change S * dil t (δ.symb f) x = dil t (δ.symb f) x * S
    rw [hy, symb_apply]
    exact δ.cliffFun_commute S hS f y
  rw [diracCalc_apply]
  calc idT S * (fourierU C F).symm.conj (mulHom (δ.diracSymbol t f))
      = (fourierU C F).symm.conj (idT S) * (fourierU C F).symm.conj
          (mulHom (δ.diracSymbol t f)) := by rw [fourierU_symm_conj_idT]
    _ = (fourierU C F).symm.conj (idT S * mulHom (δ.diracSymbol t f)) := (map_mul _ _ _).symm
    _ = (fourierU C F).symm.conj (mulHom (δ.diracSymbol t f) * idT S) := by rw [hX]
    _ = (fourierU C F).symm.conj (mulHom (δ.diracSymbol t f)) *
          (fourierU C F).symm.conj (idT S) := map_mul _ _ _
    _ = _ := by rw [fourierU_symm_conj_idT]

/-- Vault `module_dirac_estimates`, item 6 (`S` odd): if `S` anticommutes with every `δ_j`, then
`(1 ⊗ S) f(D_t) = ε(f(D_t)) (1 ⊗ S)`. -/
theorem idT_mul_diracCalc_of_anticommute (S : 𝓛[C](F)) (hS : ∀ j, S * δ.δ j = -(δ.δ j * S))
    (t : ℝ) (f : 𝒮) : idT S * δ.diracCalc t f = grading (δ.diracCalc t f) * idT S := by
  have hX := idT_mul_mulHom_of_gradedCommute (k := k) S (δ.diracSymbol t f) fun x => by
    obtain ⟨y, hy⟩ := exists_dil_apply_eq t (δ.symb f) x
    change S * dil t (δ.symb f) x = grading (dil t (δ.symb f) x) * S
    rw [hy, symb_apply]
    exact δ.cliffFun_anticommute S hS f y
  rw [diracCalc_apply]
  calc idT S * (fourierU C F).symm.conj (mulHom (δ.diracSymbol t f))
      = (fourierU C F).symm.conj (idT S) * (fourierU C F).symm.conj
          (mulHom (δ.diracSymbol t f)) := by rw [fourierU_symm_conj_idT]
    _ = (fourierU C F).symm.conj (idT S * mulHom (δ.diracSymbol t f)) := (map_mul _ _ _).symm
    _ = (fourierU C F).symm.conj (grading (mulHom (δ.diracSymbol t f)) * idT S) := by rw [hX]
    _ = grading ((fourierU C F).symm.conj (mulHom (δ.diracSymbol t f))) *
          (fourierU C F).symm.conj (idT S) :=
        (map_mul _ _ _).trans (congrArg (· * _) (GradedHom.map_grading _ _))
    _ = _ := by rw [fourierU_symm_conj_idT]

end CliffordSystem

/-- Vault `module_dirac_estimates`, item 5: `t ↦ M_{h_t}` is norm continuous on `(0, ∞)`. -/
theorem continuousOn_mulHom_dil (h : C₀(Rk k, 𝓛[C](F))) :
    ContinuousOn (fun t : ℝ => mulHom (C := C) (F := F) (dil t h)) (Set.Ioi 0) :=
  (lipschitzWith_one_starHom (mulHom (C := C) (F := F) (k := k)).toNonUnitalStarAlgHom
    ).continuous.comp_continuousOn (continuousOn_dil h)

/-- Vault `module_dirac_estimates`, item 5: `‖M_{h_t}‖ ≤ sup ‖h‖`. -/
theorem norm_mulHom_dil_le (t : ℝ) (h : C₀(Rk k, 𝓛[C](F))) :
    ‖mulHom (C := C) (F := F) (dil t h)‖ ≤ ‖h‖ :=
  (norm_mulHom_le _).trans (norm_dil_le t h)

namespace CliffordSystem

variable (δ : CliffordSystem k C F)

/-! ### Asymptotic morphisms -/

/-- `t ↦ f(D_t)` is continuous on `T = [1, ∞)`. -/
lemma continuous_diracCalc_ray (f : 𝒮) : Continuous fun t : Ray => δ.diracCalc t f :=
  (δ.continuousOn_diracCalc f).comp_continuous continuous_subtypeVal
    fun t => lt_of_lt_of_le one_pos t.2

/-- `f ↦ [t ↦ f(D_t)]`, a graded ⋆-homomorphism `𝒮 → 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)`. -/
def diracAsymp : 𝒮 →⋆ᵍ 𝔄 𝓛[C](L2F C F k) :=
  AsymptoticAlgebra.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray

/-- `[f(D_t)] = [t ↦ f(D_t)]`. -/
lemma diracAsymp_apply (f : 𝒮) : δ.diracAsymp f = AsymptoticAlgebra.mk _
    (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray f) :=
  rfl

end CliffordSystem

/-- `t ↦ M_{h_t}` is continuous on `T = [1, ∞)`. -/
lemma continuous_mulHom_dil_ray (h : C₀(Rk k, 𝓛[C](F))) :
    Continuous fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp (dil t) h :=
  (continuousOn_mulHom_dil h).comp_continuous continuous_subtypeVal
    fun t => lt_of_lt_of_le one_pos t.2

/-- `h ↦ [t ↦ M_{h_t}]`, a graded ⋆-homomorphism `C₀(ℝᵏ, 𝓛_C(F)) → 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)`. -/
def mulAsymp : C₀(Rk k, 𝓛[C](F)) →⋆ᵍ 𝔄 𝓛[C](L2F C F k) :=
  AsymptoticAlgebra.ofHomFamily (fun t : Ray => mulHom.comp (dil t)) continuous_mulHom_dil_ray

/-- `[M_{h_t}] = [t ↦ M_{h_t}]`. -/
lemma mulAsymp_apply (h : C₀(Rk k, 𝓛[C](F))) : mulAsymp h = AsymptoticAlgebra.mk _
    (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp (dil t))
      continuous_mulHom_dil_ray h) :=
  rfl

/-- A bounded path of operators with compact values defines an element of `𝔄 𝒦`. -/
lemma mk_mem_range_map_incl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Cᵐᵒᵖ E] [CStarModule Cᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule C E]
    (p : Ray →ᵇ 𝓛[C](E)) (hp : ∀ t, p t ∈ 𝒦[C](E)) :
    AsymptoticAlgebra.mk _ p ∈ Set.range (AsymptoticAlgebra.map (𝒦[C](E)).incl) := by
  let p' : Ray →ᵇ 𝒦[C](E) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => ⟨p t, hp t⟩) (p.continuous.subtype_mk _) ‖p‖ (fun t => p.norm_coe_le_norm t)
  refine ⟨AsymptoticAlgebra.mk _ p', ?_⟩
  rw [AsymptoticAlgebra.map_mk]
  congr 1

lemma tendsto_coe_ray : Tendsto (fun t : Ray => (t : ℝ)) atTop atTop :=
  tendsto_Ici_atTop.1 tendsto_id

namespace CliffordSystem

variable (δ : CliffordSystem k C F)

/-- Vault `module_dirac_estimates`, item 4, in the asymptotic algebra, for any graded
⋆-homomorphism `ψ : A' → C₀(ℝᵏ, 𝓛_C(F))` with values in functions with values in `𝓛_C(F)^δ`:
`f ↦ [f(D_t)]` and `a ↦ [M_{ψ(a)_t}]` graded-commute. -/
theorem gradedCommute_diracAsymp_mulAsymp_comp {A' : Type*} [NonUnitalCStarAlgebra A']
    [Grading A'] (ψ : A' →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hψ : ∀ a x, ψ a x ∈ δ.commutant) :
    GradedHom.GradedCommute δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp ψ) := by
  have hev : ∀ b : A', IsEven b → ∀ x, ψ b x ∈ δ.commutant ∧ IsEven (ψ b x) :=
    fun b hb x => ⟨hψ b x, congrArg (fun g : C₀(Rk k, 𝓛[C](F)) => g x) (IsEven.map ψ hb)⟩
  have hod : ∀ b : A', IsOdd b → ∀ x, ψ b x ∈ δ.commutant ∧ IsOdd (ψ b x) :=
    fun b hb x => ⟨hψ b x, congrArg (fun g : C₀(Rk k, 𝓛[C](F)) => g x) (IsOdd.map ψ hb)⟩
  have e1 : ∀ a b, (mulAsymp (C := C) (F := F) (k := k)).comp ψ b * δ.diracAsymp a =
      AsymptoticAlgebra.mk _
        (BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp
          (dil t)) continuous_mulHom_dil_ray (ψ b) *
        BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray a) :=
    fun a b => (map_mul (AsymptoticAlgebra.mk _) _ _).symm
  have e2 : ∀ a b, δ.diracAsymp a * (mulAsymp (C := C) (F := F) (k := k)).comp ψ b =
      AsymptoticAlgebra.mk _
        (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray a *
        BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp
          (dil t)) continuous_mulHom_dil_ray (ψ b)) :=
    fun a b => (map_mul (AsymptoticAlgebra.mk _) _ _).symm
  refine ⟨fun a b ha => ?_, fun a b hb => ?_, fun a b ha hb => ?_⟩
  · rw [e1, e2, AsymptoticAlgebra.mk_eq_mk_iff]
    exact ((δ.tendsto_commutator_of_isEven_left ha _).comp tendsto_coe_ray).congr
      fun t => norm_sub_rev _ _
  · rw [e1, e2, AsymptoticAlgebra.mk_eq_mk_iff]
    exact ((δ.tendsto_commutator_of_isEven_right a _ (hev b hb)).comp tendsto_coe_ray).congr
      fun t => norm_sub_rev _ _
  · rw [e1, e2, ← map_neg, AsymptoticAlgebra.mk_eq_mk_iff]
    exact ((δ.tendsto_anticommutator_of_isOdd ha _ (hod b hb)).comp tendsto_coe_ray).congr
      fun t => by
        rw [Function.comp_apply]
        exact (show ∀ x y : 𝓛[C](L2F C F k), ‖x + y‖ = ‖y - -x‖ from fun x y => by
          rw [sub_neg_eq_add, add_comm]) _ _

/-- Vault `module_dirac_estimates`, item 4, in the asymptotic algebra: `f ↦ [f(D_t)]` and
`h ↦ [M_{h_t}]` (on `C₀(ℝᵏ, 𝓛_C(F)^δ)`) graded-commute. -/
theorem gradedCommute_diracAsymp_mulAsymp :
    GradedHom.GradedCommute δ.diracAsymp
      ((mulAsymp (C := C) (F := F) (k := k)).comp (C0.map δ.commutant.incl)) :=
  δ.gradedCommute_diracAsymp_mulAsymp_comp _ fun b x => (b x).2

/-- Vault `module_dirac_estimates`, item 3, in the asymptotic algebra: `[f(D_t)] [M_{h_t}]`
lies in `𝔄 𝒦_C(L²(ℝᵏ) ⊗ F)` for `h ∈ C₀(ℝᵏ, 𝒦_C(F))`. -/
theorem diracAsymp_mul_mulAsymp_mem (f : 𝒮) (h : C₀(Rk k, 𝓛[C](F)))
    (hh : ∀ x, h x ∈ 𝒦[C](F)) :
    δ.diracAsymp f * mulAsymp h ∈
      Set.range (AsymptoticAlgebra.map (𝒦[C](L2F C F k)).incl) := by
  have hmem : ∀ t : Ray, δ.diracCalc t f * mulHom (dil t h) ∈ 𝒦[C](L2F C F k) := fun t =>
    δ.diracCalc_mul_mulHom_mem_compacts (lt_of_lt_of_le one_pos t.2) f (dil t h) fun x => by
      obtain ⟨y, hy⟩ := exists_dil_apply_eq (t : ℝ) h x
      rw [hy]
      exact hh y
  have e : δ.diracAsymp f * mulAsymp h = AsymptoticAlgebra.mk _
      (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray f *
        BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp
          (dil t)) continuous_mulHom_dil_ray h) :=
    (map_mul (AsymptoticAlgebra.mk _) _ _).symm
  rw [e]
  exact mk_mem_range_map_incl _ hmem

/-- The interface to `exists_suspAsymptoticHom_of_pair`: a graded ⋆-homomorphism
`ψ : A' → C₀(ℝᵏ, 𝓛_C(F))` with values in `𝓛_C(F)^δ ∩ 𝒦_C(F)` and the Clifford system `δ`
define a suspended asymptotic morphism `𝒮 ⊗̂ A' ⇢ 𝒦_C(L²(ℝᵏ) ⊗ F)` lifting
`f ⊗̂ a ↦ [f(D_t) M_{ψ(a)_t}]`. -/
theorem exists_suspAsymptoticHom {A' : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [Grading A'] (ψ : A' →⋆ᵍ C₀(Rk k, 𝓛[C](F)))
    (hc : ∀ a x, ψ a x ∈ δ.commutant) (hK : ∀ a x, ψ a x ∈ 𝒦[C](F)) :
    ∃ d : SuspAsymptoticHom A' 𝒦[C](GHilb.of (A := C) (L2F C F k)),
      (AsymptoticAlgebra.map (𝒦[C](GHilb.of (A := C) (L2F C F k))).incl).comp d =
        MaxGradedTensor.lift δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp ψ)
          (δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hc) :=
  exists_suspAsymptoticHom_of_pair (F := GHilb.of (A := C) (L2F C F k)) δ.diracAsymp
    ((mulAsymp (C := C) (F := F) (k := k)).comp ψ) (δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hc)
    (fun f a => δ.diracAsymp_mul_mulAsymp_mem f (ψ a) (hK a))

end CliffordSystem

end IndexTheory.Bott
