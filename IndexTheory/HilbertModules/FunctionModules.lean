/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.KTheory.IntervalModules
public import IndexTheory.KTheory.Functoriality
public import IndexTheory.HilbertModules.HilbertSpaceTensorIdentities
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

@[expose] public section

/-!
# Modules of continuous families over `C₀(Y, A)`

Vault: `definitions/continuous_family_module.md`, `statements/continuous_families_of_compacts.md`
(items 1–3), `statements/evaluation_of_continuous_families.md`,
`statements/standard_module_over_function_algebra.md` (items 1–3), plain versions, with the
proofs in `proofs/`. This generalizes `KTheory/IntervalModules.lean` and
`KTheory/IntervalCompacts.lean` (`Y = [0,1]`) to a locally compact Hausdorff space `Y`.

Throughout, `A` is a graded C⋆-algebra, `E` a graded Hilbert `A`-module, `B = C₀(Y, A)`.

## Main definitions

* `C0.instPartialOrder`, `C0.instStarOrderedRing`: the pointwise order on `C₀(Y, A)`; it makes
  `C₀(Y, A)` a star-ordered ring (needed to use it as the coefficient algebra of Hilbert modules).
* `C₀(Y, E)` is a graded Hilbert `C₀(Y, A)`-module (`C0.instCStarModule`,
  `C0.instGradedHilbertModule`) with the pointwise operations (vault `continuous_family_module`,
  `continuous_families_of_compacts`, item 1). Its norm is Mathlib's supremum norm.
* `C0.mulOp T`: the pointwise operator `M_T`, `(M_T f)(y) = T(y) f(y)`, for a bounded continuous
  family `T : Y →ᵇ 𝓛_A(E)`.
* `C0.famHom : C₀(Y, 𝒦_A(E)) →⋆ᵍ 𝒦_{C₀(Y,A)}(C₀(Y, E))`, `T ↦ M_T`, with inverse `C0.famInv`
  (vault `continuous_families_of_compacts`, item 2).
* `C0.evalUnitary E y₀ : C₀(Y, E) ⊗_{ev_{y₀}} A ≅ E`, `f ⊗ a ↦ f(y₀) a` (vault
  `evaluation_of_continuous_families`), with `V (M_T ⊗ 1) = T(y₀) V`
  (`C0.evalUnitary_tensorOne`, vault `continuous_families_of_compacts`, item 3).
* `C0.stdUnitary H : H ⊗ B ≅ C₀(Y, H ⊗ A)`, `ξ ⊗ f ↦ (y ↦ ξ ⊗ f(y))` (vault
  `standard_module_over_function_algebra`, item 1; naturality `stdUnitary_unitaryTensor`) and
  `C0.stdEvalUnitary A H y₀ : (H ⊗ B) ⊗_{ev_{y₀}} A ≅ H ⊗ A` (item 2).
* Item 3: `C0.familyOfHom Φ : C →⋆ᵍ C₀(Y, 𝒦_A(H ⊗ A))` (the family `y ↦ φ_y` of
  `Φ : C →⋆ᵍ 𝒦_B(H ⊗ B)`, as a single homomorphism; `φ_y = C0.evFamily (familyOfHom Φ) y`) and
  the inverse construction `C0.homOfFamily Ψ`, characterized by `Y_H Φ(f) Y_H⁻¹ = M_{Ψ f}`
  (`stdUnitary_conj_familyOfHom`, `familyOfHom_unique`, ...), with the intertwining relation
  `W_{y₀} (Φ(f) ⊗ 1) = φ_{y₀}(f) W_{y₀}` (`stdEvalUnitary_tensorOne`).
* Downstream interface: `C0.evalCycleIso` / `C0.evalCycleIsoOfFamily` (the cycle isomorphism
  `(ev_{y₀})_* (H ⊗ B, Φ) ≅ (H ⊗ A, φ_{y₀})`), `C0.K_map_ev_mk` / `C0.K_map_ev_mk_homOfFamily`
  (their K-theory forms), and for an arbitrary carrier `E`, `C0.evalCycleIsoModule` /
  `C0.K_map_ev_mk_module` (`(ev_{y₀})_* (C₀(Y, E), M ∘ Ψ) ≅ (E, ev_{y₀} ∘ Ψ)`).
* Auxiliary: `gradedHomInv` (inverse of a bijective graded ⋆-homomorphism),
  `C0.mem_of_forall_smulConst` (density of finite sums `∑ ρ_k x_k` in `C₀(Y, X)`).

## Deviations

* Plain (complex) versions only; no Real structures.
* The vault's `C₀(Y, 𝒦_A(E))`-isomorphism is stated as a bijective graded ⋆-homomorphism
  `famHom` together with an inverse graded ⋆-homomorphism `famInv` (the project has no bundled
  graded ⋆-isomorphisms); `famHom` is moreover isometric (`norm_famHom`).
* `M_T` is defined more generally for bounded continuous families `T : Y →ᵇ 𝓛_A(E)`
  (`mulOp`); `famHom` is its restriction to `C₀(Y, 𝒦_A(E))`.
* The family `(φ_y)` of item 3 of `standard_module_over_function_algebra` is packaged as one
  graded ⋆-homomorphism `C → C₀(Y, 𝒦_A(H ⊗ A))` (continuity and vanishing at infinity of
  `y ↦ φ_y(f)` are then automatic: `C0.continuous_evFamily`, `C0.tendsto_evFamily`); conversely a
  family with these properties is a homomorphism into `C₀` by `C0.ofHomFamily`. The source
  algebra is an arbitrary graded C⋆-algebra `C` (the vault takes `C = 𝒮`).
* Instances: the pointwise Hilbert-module instances on `C₀(Y, E)` have priority 100, so that at
  `E = A` the generic structure of `C₀(Y, A)` as a Hilbert module over itself
  (`instCStarModuleSelfOp`) is found first (it is the one used by generic code such as
  `H ⊗ᴴ[B] B`). The two structures agree pointwise.
* The Hilbert-space tensor products are `H ⊗ᴴ[B] B` (`HilbTensor`); the cycle-level statements
  take `Y : Type` so that `C₀(Y, A)` lives in the universe of `A`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction RightActions CStarAlgebra Topology ComplexOrder
  TensorProduct

open Filter Set

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

namespace C0

variable {Y : Type*} [TopologicalSpace Y]

/-! ### The pointwise order on `C₀(Y, A)` -/

section Order

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The pointwise order on `C₀(Y, A)`: `f ≤ g` iff `f y ≤ g y` for all `y`. -/
instance instPartialOrder : PartialOrder C₀(Y, A) :=
  PartialOrder.lift (fun f : C₀(Y, A) => (f : Y → A)) DFunLike.coe_injective

lemma le_def {f g : C₀(Y, A)} : f ≤ g ↔ ∀ y, f y ≤ g y := Iff.rfl

/-- The pointwise square root `y ↦ √(d y)` of a pointwise positive `d ∈ C₀(Y, A)`. -/
def sqrtOf (d : C₀(Y, A)) (hd : ∀ y, 0 ≤ d y) : C₀(Y, A) where
  toFun y := CFC.sqrt (d y)
  continuous_toFun := CFC.continuousOn_sqrt.comp_continuous d.continuous hd
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := ((Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_zero_iff_norm_tendsto_zero.1 (zero_at_infty d))))
    rw [Real.sqrt_zero] at h
    refine h.congr fun y => ?_
    exact (CFC.norm_sqrt (d y) (hd y)).symm

lemma sqrtOf_apply (d : C₀(Y, A)) (hd : ∀ y, 0 ≤ d y) (y : Y) :
    sqrtOf d hd y = CFC.sqrt (d y) := rfl

/-- `C₀(Y, A)` with the pointwise order is a star-ordered ring. -/
instance instStarOrderedRing : StarOrderedRing C₀(Y, A) :=
  StarOrderedRing.of_le_iff fun f g => by
    constructor
    · intro h
      have hd : ∀ y, 0 ≤ (g - f) y := fun y => sub_nonneg.2 (h y)
      refine ⟨sqrtOf (g - f) hd, ZeroAtInftyContinuousMap.ext fun y => ?_⟩
      change g y = f y + star (CFC.sqrt ((g - f) y)) * CFC.sqrt ((g - f) y)
      rw [(CFC.sqrt_nonneg ((g - f) y)).isSelfAdjoint.star_eq,
        CFC.sqrt_mul_sqrt_self _ (hd y)]
      change g y = f y + (g y - f y)
      abel
    · rintro ⟨s, rfl⟩ y
      change f y ≤ f y + star (s y) * s y
      exact le_add_of_nonneg_right (star_mul_self_nonneg _)

end Order

/-! ### Elementary facts on `C₀(Y, X)` -/

section Normed

variable {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X']
  [NormedSpace ℂ X']

lemma norm_apply_le {Z : Type*} [NormedAddCommGroup Z] (f : C₀(Y, Z)) (y : Y) : ‖f y‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm y

lemma norm_le_of_forall {Z : Type*} [NormedAddCommGroup Z] {f : C₀(Y, Z)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ‖f y‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

/-- A function dominated by a multiple of a function in `C₀` tends to zero at infinity. -/
lemma tendsto_zero_of_norm_le {Z : Type*} [NormedAddCommGroup Z] {g : Y → X'} (f : C₀(Y, Z))
    (K : ℝ)
    (h : ∀ y, ‖g y‖ ≤ K * ‖f y‖) : Tendsto g (cocompact Y) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hf := (tendsto_zero_iff_norm_tendsto_zero.1 (zero_at_infty f)).const_mul K
  rw [mul_zero] at hf
  exact squeeze_zero (fun y => norm_nonneg _) h hf

/-- The function `y ↦ ρ(y) x` for `ρ ∈ C₀(Y, ℝ)` and `x ∈ X`. -/
def smulConst (ρ : C₀(Y, ℝ)) (x : X) : C₀(Y, X) where
  toFun y := ((ρ y : ℝ) : ℂ) • x
  continuous_toFun := (Complex.continuous_ofReal.comp ρ.continuous).smul continuous_const
  zero_at_infty' := tendsto_zero_of_norm_le ρ ‖x‖ fun y => by
    rw [norm_smul, Complex.norm_real, mul_comm]

@[simp] lemma smulConst_apply (ρ : C₀(Y, ℝ)) (x : X) (y : Y) :
    smulConst ρ x y = ((ρ y : ℝ) : ℂ) • x := rfl

lemma norm_smulConst_le (ρ : C₀(Y, ℝ)) (x : X) : ‖smulConst ρ x‖ ≤ ‖ρ‖ * ‖x‖ :=
  norm_le_of_forall (by positivity) fun y => by
    rw [smulConst_apply, norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (norm_apply_le ρ y) (norm_nonneg _)

/-- `x ↦ (y ↦ ρ(y) x)` as a continuous linear map. -/
def smulConstL (ρ : C₀(Y, ℝ)) : X →L[ℂ] C₀(Y, X) :=
  LinearMap.mkContinuous
    { toFun := smulConst ρ
      map_add' := fun x x' => ZeroAtInftyContinuousMap.ext fun _ => smul_add _ x x'
      map_smul' := fun c x => ZeroAtInftyContinuousMap.ext fun _ => smul_comm _ c x }
    ‖ρ‖ (norm_smulConst_le ρ)

@[simp] lemma smulConstL_apply (ρ : C₀(Y, ℝ)) (x : X) : smulConstL ρ x = smulConst ρ x := rfl

/-- Postcomposition `f ↦ ℓ ∘ f` with a continuous linear map `ℓ : X → X'`. -/
def postCLM (ℓ : X →L[ℂ] X') : C₀(Y, X) →L[ℂ] C₀(Y, X') :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        { toFun := fun y => ℓ (f y)
          continuous_toFun := ℓ.continuous.comp f.continuous
          zero_at_infty' := tendsto_zero_of_norm_le f ‖ℓ‖ fun y => ℓ.le_opNorm (f y) }
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun y => map_add ℓ (f y) (g y)
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun y => map_smul ℓ c (f y) }
    ‖ℓ‖ fun f => norm_le_of_forall (by positivity) fun y =>
      (ℓ.le_opNorm (f y)).trans (mul_le_mul_of_nonneg_left (norm_apply_le f y) (norm_nonneg _))

@[simp] lemma postCLM_apply (ℓ : X →L[ℂ] X') (f : C₀(Y, X)) (y : Y) :
    postCLM ℓ f y = ℓ (f y) := rfl

/-- Evaluation `f ↦ f(y₀)` as a linear map. -/
def evalₗ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (y₀ : Y) : C₀(Y, X) →ₗ[ℂ] X where
  toFun f := f y₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalₗ_apply (y₀ : Y) (f : C₀(Y, X)) : evalₗ X y₀ f = f y₀ := rfl

variable [T2Space Y] [LocallyCompactSpace Y]

/-- Urysohn's lemma for locally compact Hausdorff spaces: a bump `ρ ∈ C₀(Y, [0,1])` with
`ρ(y₀) = 1`. -/
theorem exists_bump (y₀ : Y) : ∃ ρ : C₀(Y, ℝ), ρ y₀ = 1 ∧ ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1 := by
  obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y₀)) isClosed_empty (Set.disjoint_empty _)
  exact ⟨⟨f, hfc.is_zero_at_infty⟩, hf1 rfl, fun y => hf01 y⟩

/-- Every vector is the value at `y₀` of a section of no larger norm. -/
theorem exists_section (y₀ : Y) (x : X) : ∃ f : C₀(Y, X), f y₀ = x ∧ ‖f‖ ≤ ‖x‖ := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_bump y₀
  refine ⟨smulConst ρ x, by simp [hρ1], norm_le_of_forall (norm_nonneg _) fun y => ?_⟩
  rw [smulConst_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hρ y).2

lemma evalₗ_surjective (y₀ : Y) : Function.Surjective (evalₗ X y₀ : C₀(Y, X) → X) :=
  fun x => (exists_section y₀ x).imp fun _ h => h.1

/-- **Density of finite sums `∑ ρ_k x_k`** (vault `continuous_families_of_compacts_proof`,
`standard_module_over_function_algebra_proof`): a closed subspace of `C₀(Y, X)` containing all
functions `y ↦ ρ(y) x` with `ρ ∈ C₀(Y, ℝ)`, `ρ ≥ 0`, is everything. -/
theorem mem_of_forall_smulConst (P : Submodule ℂ C₀(Y, X)) (hP : IsClosed (P : Set C₀(Y, X)))
    (h : ∀ ρ : C₀(Y, ℝ), (∀ y, 0 ≤ ρ y) → ∀ x, smulConst ρ x ∈ P) (f : C₀(Y, X)) : f ∈ P := by
  refine hP.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  -- outside a compact set `K`, `‖f‖ < δ`
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.1 (zero_at_infty f (Metric.ball_mem_nhds 0 hδ0))
  have hKf' : ∀ y, y ∉ K → ‖f y‖ < δ := fun y hy => by
    simpa using hKf hy
  -- cover `K` by finitely many sets on which `f` varies by less than `δ`
  let U : Y → Set Y := fun x => {y | dist (f y) (f x) < δ}
  have hUo : ∀ x, IsOpen (U x) := fun x =>
    isOpen_lt (f.continuous.dist continuous_const) continuous_const
  obtain ⟨t, -, htc⟩ := hK.elim_nhds_subcover U fun x _ =>
    (hUo x).mem_nhds (by simp [U, hδ0])
  obtain ⟨ρ, hρs, hρc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK
    (fun i : t => U i) (fun i => hUo i) (locallyFinite_of_finite _) (by
      intro y hy
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (htc hy)
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩)
  let ρ' : t → C₀(Y, ℝ) := fun i => ⟨ρ i, (hρc i).is_zero_at_infty⟩
  refine ⟨∑ i : t, smulConst (ρ' i) (f i), Submodule.sum_mem _ fun i _ => h _ (ρ.nonneg i) _,
    ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_forall (by positivity : (0 : ℝ) ≤ 2 * δ) fun y => ?_)
    (by linarith)
  have hsum : ∑ᶠ i, ρ i y = ∑ i : t, ρ i y := finsum_eq_sum_of_fintype _
  set s := ∑ i : t, ρ i y with hs
  have hs1 : s ≤ 1 := hsum ▸ ρ.sum_le_one y
  have hdecomp : (f - ∑ i : t, smulConst (ρ' i) (f i)) y =
      ((1 - s : ℝ) : ℂ) • f y + ∑ i : t, ((ρ i y : ℝ) : ℂ) • (f y - f i) := by
    change f y - evalₗ X y (∑ i : t, smulConst (ρ' i) (f i)) = _
    rw [map_sum]
    simp only [evalₗ_apply, smulConst_apply, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← Complex.ofReal_sum, ← hs, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
    change f y - ∑ i : t, ((ρ i y : ℝ) : ℂ) • f i = _
    abel
  rw [hdecomp]
  have h1 : ‖((1 - s : ℝ) : ℂ) • f y‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real]
    by_cases hy : y ∈ K
    · have : s = 1 := by rw [← hsum]; exact ρ.sum_eq_one hy
      simp [this, hδ0.le]
    · have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => ρ.nonneg i y
      rw [Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hKf' y hy).le
  have h2 : ‖∑ i : t, ((ρ i y : ℝ) : ℂ) • (f y - f i)‖ ≤ δ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : t, ‖((ρ i y : ℝ) : ℂ) • (f y - f i)‖ ≤ ∑ i : t, ρ i y * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i y)]
          by_cases h0 : ρ i y = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i y)
            have hy : y ∈ U i := hρs i (subset_tsupport _ h0)
            rw [← dist_eq_norm]
            exact hy.le
      _ = s * δ := by rw [← Finset.sum_mul]
      _ ≤ δ := mul_le_of_le_one_left hδ0.le hs1
  linarith [norm_add_le (((1 - s : ℝ) : ℂ) • f y) (∑ i : t, ((ρ i y : ℝ) : ℂ) • (f y - f i))]

end Normed

/-! ### The Hilbert `C₀(Y, A)`-module `C₀(Y, E)` -/

section Module

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- The pointwise product `y ↦ f(y) b(y)` of `f ∈ C₀(Y, E)` and `b ∈ C₀(Y, A)`. -/
def smulOpFun (f : C₀(Y, E)) (b : C₀(Y, A)) : C₀(Y, E) where
  toFun y := f y <• b y
  continuous_toFun := continuous_smul_op₂.comp (f.continuous.prodMk b.continuous)
  zero_at_infty' := tendsto_zero_of_norm_le f ‖b‖ fun y =>
    (norm_smul_op_le _ _).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_apply_le b y) (norm_nonneg _))

/-- Vault `continuous_family_module`: the pointwise right action `(f b)(y) = f(y) b(y)` of
`C₀(Y, A)` on `C₀(Y, E)`. (Priority 100: see the module docstring.) -/
instance (priority := 100) instSMulOp : SMul (C₀(Y, A))ᵐᵒᵖ C₀(Y, E) where
  smul b f := smulOpFun f b.unop

@[simp] lemma smul_op_apply (f : C₀(Y, E)) (b : C₀(Y, A)) (y : Y) :
    (f <• b) y = f y <• b y := rfl

/-- The pointwise inner product `y ↦ ⟨f(y), g(y)⟩` as an element of `C₀(Y, A)`. -/
def hinnerFun (f g : C₀(Y, E)) : C₀(Y, A) where
  toFun y := ⟪f y, g y⟫_[A]
  continuous_toFun := f.continuous.hinner g.continuous
  zero_at_infty' := tendsto_zero_of_norm_le f ‖g‖ fun y => by
    rw [← norm_op, op_hinner]
    exact (CStarModule.norm_inner_le (A := Aᵐᵒᵖ) E).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_apply_le g y) (norm_nonneg _))

/-- Vault `continuous_family_module`: the `C₀(Y, A)`-valued inner product
`⟨f, g⟩(y) = ⟨f(y), g(y)⟩`. -/
instance (priority := 100) instInner : Inner (C₀(Y, A))ᵐᵒᵖ C₀(Y, E) where
  inner f g := op (hinnerFun f g)

@[simp] lemma hinner_apply (f g : C₀(Y, E)) (y : Y) :
    ⟪f, g⟫_[C₀(Y, A)] y = ⟪f y, g y⟫_[A] := rfl

lemma inner_eq_op (f g : C₀(Y, E)) : inner (C₀(Y, A))ᵐᵒᵖ f g = op (hinnerFun f g) := rfl

lemma norm_sq_eq (f : C₀(Y, E)) : ‖f‖ ^ 2 = ‖(hinnerFun f f : C₀(Y, A))‖ := by
  apply le_antisymm
  · have h : ‖f‖ ≤ √‖(hinnerFun f f : C₀(Y, A))‖ := by
      refine norm_le_of_forall (Real.sqrt_nonneg _) fun y => ?_
      rw [norm_eq_sqrt_norm_hinner (A := A)]
      exact Real.sqrt_le_sqrt (norm_apply_le (hinnerFun f f : C₀(Y, A)) y)
    calc ‖f‖ ^ 2 ≤ (√‖(hinnerFun f f : C₀(Y, A))‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := Real.sq_sqrt (norm_nonneg _)
  · refine norm_le_of_forall (by positivity) fun y => ?_
    change ‖⟪f y, f y⟫_[A]‖ ≤ ‖f‖ ^ 2
    rw [← norm_sq_eq_norm_hinner (A := A)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le f y) 2

/-- Vault `continuous_families_of_compacts`, item 1: `C₀(Y, E)` is a Hilbert `C₀(Y, A)`-module,
with norm `‖f‖ = sup_y ‖f(y)‖`. -/
instance (priority := 100) instCStarModule : CStarModule (C₀(Y, A))ᵐᵒᵖ C₀(Y, E) where
  inner_add_right {f g h} := by
    apply unop_injective; ext y
    exact hinner_add_right (A := A) _ _ _
  inner_self_nonneg {f} := by
    rw [inner_eq_op, MulOpposite.op_nonneg]
    intro y
    change (0 : A) ≤ unop (inner Aᵐᵒᵖ (f y) (f y))
    exact (MulOpposite.op_nonneg (a := unop (inner Aᵐᵒᵖ (f y) (f y)))).mp
      CStarModule.inner_self_nonneg
  inner_self {f} := by
    constructor
    · intro h
      ext y
      have hy : ⟪f y, f y⟫_[A] = 0 := by
        have := congrArg (fun b : (C₀(Y, A))ᵐᵒᵖ => unop b y) h
        exact this
      exact (CStarModule.inner_self (A := Aᵐᵒᵖ)).mp (by rw [← op_hinner, hy, op_zero])
    · rintro rfl; apply unop_injective; ext y
      exact hinner_zero_left (A := A) _
  inner_op_smul_right {b f g} := by
    induction b using MulOpposite.rec' with | _ b => ?_
    apply unop_injective; ext y
    change ⟪f y, g y <• b y⟫_[A] = ⟪f y, g y⟫_[A] * b y
    exact hinner_smul_op_right _ _ _
  inner_smul_right_complex {c f g} := by
    apply unop_injective; ext y
    change ⟪f y, c • g y⟫_[A] = c • ⟪f y, g y⟫_[A]
    exact hinner_smul_right _ _ _
  star_inner f g := by
    apply unop_injective; ext y
    change star ⟪f y, g y⟫_[A] = ⟪g y, f y⟫_[A]
    exact star_hinner _ _
  norm_eq_sqrt_norm_inner_self f := by
    rw [inner_eq_op, norm_op, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

variable [Grading A]

/-- Vault `continuous_family_module`: the pointwise grading `(γ f)(y) = γ_E(f(y))`, making
`C₀(Y, E)` a graded Hilbert `C₀(Y, A)`-module. -/
instance (priority := 100) instGradedHilbertModule [GradedHilbertModule A E] :
    GradedHilbertModule (C₀(Y, A)) C₀(Y, E) where
  gradingOp :=
    { toFun := fun f =>
        { toFun := fun y => gradingOp (A := A) (f y)
          continuous_toFun := continuous_gradingOp.comp f.continuous
          zero_at_infty' := tendsto_zero_of_norm_le f 1 fun y => by
            rw [one_mul, norm_gradingOp] }
      map_add' := fun f g => by ext y; simp
      map_smul' := fun c f => by ext y; simp }
  gradingOp_gradingOp f := by ext y; simp
  gradingOp_smul_op f b := by
    ext y
    exact GradedHilbertModule.gradingOp_smul_op (A := A) (f y) (b y)
  hinner_gradingOp f g := by
    ext y
    exact GradedHilbertModule.hinner_gradingOp (A := A) (f y) (g y)

@[simp] lemma gradingOp_apply [GradedHilbertModule A E] (f : C₀(Y, E)) (y : Y) :
    gradingOp (A := C₀(Y, A)) f y = gradingOp (A := A) (f y) := rfl

end Module

end C0

/-! ### Inverses of bijective graded ⋆-homomorphisms -/

/-- The inverse of a bijective graded ⋆-homomorphism, again a graded ⋆-homomorphism. -/
def gradedHomInv {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C] [NonUnitalCStarAlgebra D]
    [Grading D] (φ : C →⋆ᵍ D) (hφ : Function.Bijective φ) : D →⋆ᵍ C where
  toFun := Function.surjInv hφ.2
  map_smul' c d := hφ.1 (by
    simp only [MonoidHom.id_apply, map_smul, Function.surjInv_eq hφ.2])
  map_zero' := hφ.1 (by rw [map_zero, Function.surjInv_eq hφ.2])
  map_add' d d' := hφ.1 (by rw [map_add, Function.surjInv_eq hφ.2, Function.surjInv_eq hφ.2,
    Function.surjInv_eq hφ.2])
  map_mul' d d' := hφ.1 (by rw [map_mul, Function.surjInv_eq hφ.2, Function.surjInv_eq hφ.2,
    Function.surjInv_eq hφ.2])
  map_star' d := hφ.1 (by rw [map_star, Function.surjInv_eq hφ.2, Function.surjInv_eq hφ.2])
  map_grading' d := hφ.1 (by
    rw [GradedHom.map_grading, Function.surjInv_eq hφ.2, Function.surjInv_eq hφ.2])

lemma apply_gradedHomInv {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    [NonUnitalCStarAlgebra D] [Grading D] (φ : C →⋆ᵍ D) (hφ : Function.Bijective φ) (d : D) :
    φ (gradedHomInv φ hφ d) = d := Function.surjInv_eq hφ.2 d

lemma gradedHomInv_apply {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    [NonUnitalCStarAlgebra D] [Grading D] (φ : C →⋆ᵍ D) (hφ : Function.Bijective φ) (c : C) :
    gradedHomInv φ hφ (φ c) = c := hφ.1 (apply_gradedHomInv φ hφ (φ c))

namespace C0

variable {Y : Type*} [TopologicalSpace Y]

/-! ### Pointwise operators `M_T` -/

section Operators

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule A E]

/-- The function `y ↦ T(y) f(y)` for a bounded continuous family `T` of operators. -/
def mulOpFun (T : Y →ᵇ 𝓛[A](E)) (f : C₀(Y, E)) : C₀(Y, E) where
  toFun y := T y (f y)
  continuous_toFun := continuous_apply₂.comp (T.continuous.prodMk f.continuous)
  zero_at_infty' := tendsto_zero_of_norm_le f ‖T‖ fun y =>
    ((T y).norm_apply_le (f y)).trans
      (mul_le_mul_of_nonneg_right (T.norm_coe_le_norm y) (norm_nonneg _))

/-- Vault `continuous_family_module`: the pointwise operator `M_T`, `(M_T f)(y) = T(y) f(y)`, of a
bounded norm-continuous family `T : Y →ᵇ 𝓛_A(E)`; it is adjointable with adjoint `M_{T⋆}`. -/
def mulOp (T : Y →ᵇ 𝓛[A](E)) : 𝓛[C₀(Y, A)](C₀(Y, E)) :=
  ⟨mulOpFun T, mulOpFun (star T), fun f g => by
    ext y
    exact Adjointable.hinner_adjoint (T y) (f y) (g y)⟩

@[simp] lemma mulOp_apply_apply (T : Y →ᵇ 𝓛[A](E)) (f : C₀(Y, E)) (y : Y) :
    mulOp T f y = T y (f y) := rfl

lemma mulOp_adjoint_apply (T : Y →ᵇ 𝓛[A](E)) (f : C₀(Y, E)) (y : Y) :
    (mulOp T).adjoint f y = star (T y) (f y) := rfl

lemma mulOp_add (S T : Y →ᵇ 𝓛[A](E)) : mulOp (S + T) = mulOp S + mulOp T := by
  ext f y; rfl

lemma mulOp_smul (c : ℂ) (T : Y →ᵇ 𝓛[A](E)) : mulOp (c • T) = c • mulOp T := by
  ext f y; rfl

lemma mulOp_sub (S T : Y →ᵇ 𝓛[A](E)) : mulOp (S - T) = mulOp S - mulOp T := by
  ext f y; rfl

lemma mulOp_zero : mulOp (0 : Y →ᵇ 𝓛[A](E)) = 0 := by
  ext f y; rfl

lemma mulOp_mul (S T : Y →ᵇ 𝓛[A](E)) : mulOp (S * T) = mulOp S * mulOp T := by
  ext f y; rfl

lemma mulOp_star (T : Y →ᵇ 𝓛[A](E)) : mulOp (star T) = star (mulOp T) := by
  ext f y; rfl

/-- `T ↦ M_T` as a linear map. -/
def mulOpₗ : (Y →ᵇ 𝓛[A](E)) →ₗ[ℂ] 𝓛[C₀(Y, A)](C₀(Y, E)) where
  toFun := mulOp
  map_add' := mulOp_add
  map_smul' := mulOp_smul

lemma norm_mulOp_apply_le (T : Y →ᵇ 𝓛[A](E)) (f : C₀(Y, E)) : ‖mulOp T f‖ ≤ ‖T‖ * ‖f‖ :=
  norm_le_of_forall (by positivity) fun y =>
    ((T y).norm_apply_le (f y)).trans (mul_le_mul (T.norm_coe_le_norm y)
      (norm_apply_le f y) (norm_nonneg _) (norm_nonneg _))

/-- `‖M_T‖ ≤ ‖T‖ = sup_y ‖T(y)‖`. -/
lemma norm_mulOp_le (T : Y →ᵇ 𝓛[A](E)) : ‖mulOp T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_mulOp_apply_le T)

lemma continuous_mulOp : Continuous (mulOpₗ : (Y →ᵇ 𝓛[A](E)) →ₗ[ℂ] _) :=
  AddMonoidHomClass.continuous_of_bound mulOpₗ 1 fun T => by
    rw [one_mul]; exact norm_mulOp_le T

/-- The bounded continuous family `y ↦ T(y) ∈ 𝓛_A(E)` of `T ∈ C₀(Y, 𝒦_A(E))`. -/
def opsOf (T : C₀(Y, 𝒦[A](E))) : Y →ᵇ 𝓛[A](E) :=
  ⟨⟨fun y => (T y : 𝓛[A](E)), continuous_subtype_val.comp T.continuous⟩,
    ⟨‖T‖ + ‖T‖, fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (norm_apply_le T x) (norm_apply_le T y))⟩⟩

@[simp] lemma opsOf_apply (T : C₀(Y, 𝒦[A](E))) (y : Y) : opsOf T y = (T y : 𝓛[A](E)) := rfl

lemma norm_opsOf (T : C₀(Y, 𝒦[A](E))) : ‖opsOf T‖ = ‖T‖ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y => norm_apply_le T y)
    (norm_le_of_forall (norm_nonneg _) fun y => (opsOf T).norm_coe_le_norm y)

/-- The square root `y ↦ √ρ(y)` of a nonnegative `ρ ∈ C₀(Y, ℝ)`. -/
def realSqrt (ρ : C₀(Y, ℝ)) : C₀(Y, ℝ) where
  toFun y := √(ρ y)
  continuous_toFun := Real.continuous_sqrt.comp ρ.continuous
  zero_at_infty' := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (zero_at_infty ρ)
    rwa [Real.sqrt_zero] at h

/-- `M_{ρ θ_{e,e'}} = θ_{√ρ e, √ρ e'}` for `ρ ≥ 0`. -/
lemma mulOp_smulConst_θ (ρ : C₀(Y, ℝ)) (hρ : ∀ y, 0 ≤ ρ y) (e e' : E) :
    mulOp (smulConst ρ (θ A e e')).toBCF =
      θ (C₀(Y, A)) (smulConst (realSqrt ρ) e) (smulConst (realSqrt ρ) e') := by
  ext f y
  change ((ρ y : ℝ) : ℂ) • (e <• ⟪e', f y⟫_[A]) =
    (((√(ρ y) : ℝ) : ℂ) • e) <• ⟪((√(ρ y) : ℝ) : ℂ) • e', f y⟫_[A]
  rw [hinner_smul_left, smul_op_smul_complex, smul_op_smul_complex_right, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hρ y)]

lemma mulOp_smulConst_mem_compacts (ρ : C₀(Y, ℝ)) (hρ : ∀ y, 0 ≤ ρ y) {K : 𝓛[A](E)}
    (hK : K ∈ 𝒦[A](E)) : mulOp (smulConst ρ K).toBCF ∈ 𝒦[C₀(Y, A)](C₀(Y, E)) := by
  let c : 𝓛[A](E) →ₗ[ℂ] 𝓛[C₀(Y, A)](C₀(Y, E)) :=
    { toFun := fun K => mulOp (smulConst ρ K).toBCF
      map_add' := fun K K' => by ext f y; simp [smul_add]
      map_smul' := fun c K => by
        ext f y
        change (((ρ y : ℝ) : ℂ) • c • K) (f y) = c • (((ρ y : ℝ) : ℂ) • K) (f y)
        rw [smul_comm]; rfl }
  have hc : Continuous c := AddMonoidHomClass.continuous_of_bound c ‖ρ‖ fun K =>
    (norm_mulOp_le _).trans (by
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact norm_smulConst_le ρ K)
  exact map_mem_of_mem_closure_span (s := Set.range fun p : E × E => θ A p.1 p.2)
    (p := 𝒦[C₀(Y, A)](C₀(Y, E))) (ClosedStarIdeal.isClosed _) c hc
    (by rintro _ ⟨⟨e, e'⟩, rfl⟩
        change mulOp (smulConst ρ (θ A e e')).toBCF ∈ _
        rw [mulOp_smulConst_θ ρ hρ]
        exact θ_mem_compacts _ _)
    hK

variable [T2Space Y] [LocallyCompactSpace Y]

/-- `T ↦ M_T` is isometric (vault `continuous_families_of_compacts_proof`, item 2: injectivity
by a bump function at a point). -/
lemma norm_mulOp (T : Y →ᵇ 𝓛[A](E)) : ‖mulOp T‖ = ‖T‖ := by
  refine le_antisymm (norm_mulOp_le T)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun e => ?_
  change ‖T y e‖ ≤ ‖mulOp T‖ * ‖e‖
  obtain ⟨f, hfy, hf⟩ := exists_section y e
  calc ‖T y e‖ = ‖mulOp T f y‖ := by rw [mulOp_apply_apply, hfy]
    _ ≤ ‖mulOp T f‖ := norm_apply_le _ y
    _ ≤ ‖mulOp T‖ * ‖f‖ := Adjointable.norm_apply_le _ _
    _ ≤ ‖mulOp T‖ * ‖e‖ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)

lemma mulOp_injective : Function.Injective (mulOp : (Y →ᵇ 𝓛[A](E)) → _) := fun S T h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_mulOp, mulOp_sub, h, sub_self, norm_zero]

/-- Vault `continuous_families_of_compacts`, item 2: for `T ∈ C₀(Y, 𝒦_A(E))`, the operator `M_T`
is compact. -/
theorem mulOp_opsOf_mem_compacts (T : C₀(Y, 𝒦[A](E))) :
    mulOp (opsOf T) ∈ 𝒦[C₀(Y, A)](C₀(Y, E)) := by
  let P : Submodule ℂ C₀(Y, 𝒦[A](E)) :=
    { carrier := {T | mulOp (opsOf T) ∈ 𝒦[C₀(Y, A)](C₀(Y, E))}
      add_mem' := fun {S T} hS hT => by
        have : mulOp (opsOf (S + T)) = mulOp (opsOf S) + mulOp (opsOf T) := by ext f y; rfl
        change mulOp (opsOf (S + T)) ∈ 𝒦[C₀(Y, A)](C₀(Y, E))
        rw [this]; exact add_mem hS hT
      zero_mem' := by
        have : mulOp (opsOf (0 : C₀(Y, 𝒦[A](E)))) = 0 := by ext f y; rfl
        change mulOp (opsOf 0) ∈ 𝒦[C₀(Y, A)](C₀(Y, E))
        rw [this]; exact zero_mem _
      smul_mem' := fun c {T} hT => by
        have : mulOp (opsOf (c • T)) = c • mulOp (opsOf T) := by ext f y; rfl
        change mulOp (opsOf (c • T)) ∈ 𝒦[C₀(Y, A)](C₀(Y, E))
        rw [this]; exact SMulMemClass.smul_mem c hT }
  have hcont : Continuous fun T : C₀(Y, 𝒦[A](E)) => mulOp (opsOf T) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun S T => ?_)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← mulOp_sub]
    refine (norm_mulOp_le _).trans (le_of_eq ?_)
    rw [← norm_opsOf]; rfl
  refine mem_of_forall_smulConst P ((ClosedStarIdeal.isClosed _).preimage hcont)
    (fun ρ hρ K => ?_) T
  change mulOp (opsOf (smulConst ρ K)) ∈ 𝒦[C₀(Y, A)](C₀(Y, E))
  exact mulOp_smulConst_mem_compacts ρ hρ K.2

/-- Vault `continuous_families_of_compacts`, item 2: `T ↦ M_T`, a graded ⋆-homomorphism
`C₀(Y, 𝒦_A(E)) → 𝒦_{C₀(Y,A)}(C₀(Y, E))` (an isomorphism: `famHom_bijective`, `famInv`). -/
def famHom : C₀(Y, 𝒦[A](E)) →⋆ᵍ 𝒦[C₀(Y, A)](C₀(Y, E)) where
  toFun T := ⟨mulOp (opsOf T), mulOp_opsOf_mem_compacts T⟩
  map_smul' c T := Subtype.ext <| by ext f y; rfl
  map_zero' := Subtype.ext <| by ext f y; rfl
  map_add' S T := Subtype.ext <| by ext f y; rfl
  map_mul' S T := Subtype.ext <| by ext f y; rfl
  map_star' T := Subtype.ext <| by ext f y; rfl
  map_grading' T := Subtype.ext <| by ext f y; rfl

@[simp] lemma famHom_apply_apply (T : C₀(Y, 𝒦[A](E))) (f : C₀(Y, E)) (y : Y) :
    (famHom T : 𝓛[C₀(Y, A)](C₀(Y, E))) f y = (T y : 𝓛[A](E)) (f y) := rfl

lemma coe_famHom (T : C₀(Y, 𝒦[A](E))) :
    (famHom T : 𝓛[C₀(Y, A)](C₀(Y, E))) = mulOp (opsOf T) := rfl

/-- `T ↦ M_T` is isometric. -/
theorem norm_famHom (T : C₀(Y, 𝒦[A](E))) : ‖famHom T‖ = ‖T‖ :=
  (norm_mulOp (opsOf T)).trans (norm_opsOf T)

lemma famHom_injective : Function.Injective (famHom : C₀(Y, 𝒦[A](E)) → _) := fun S T h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_famHom, map_sub, h, sub_self, norm_zero]

/-- Every compact operator on `C₀(Y, E)` is `M_T` for some `T ∈ C₀(Y, 𝒦_A(E))` (vault
`continuous_families_of_compacts_proof`, item 2: rank-one operators are of this form, and the
image is closed). -/
theorem famHom_surjective : Function.Surjective (famHom : C₀(Y, 𝒦[A](E)) → _) := by
  let L : C₀(Y, 𝒦[A](E)) →ₗ[ℂ] 𝓛[C₀(Y, A)](C₀(Y, E)) :=
    { toFun := fun T => (famHom T : 𝓛[C₀(Y, A)](C₀(Y, E)))
      map_add' := fun S T => by rw [map_add]; rfl
      map_smul' := fun c T => by rw [map_smul]; rfl }
  have hiso : Isometry L := AddMonoidHomClass.isometry_of_norm L fun T => norm_famHom T
  have hclosed : IsClosed (LinearMap.range L : Set 𝓛[C₀(Y, A)](C₀(Y, E))) := by
    rw [LinearMap.coe_range]; exact hiso.isUniformInducing.isComplete_range.isClosed
  -- rank-one operators are in the range: `θ_{f,g} = M_{y ↦ θ_{f(y), g(y)}}`
  have hθ : ∀ x ∈ Set.range fun p : C₀(Y, E) × C₀(Y, E) => θ (C₀(Y, A)) p.1 p.2,
      (LinearMap.id : 𝓛[C₀(Y, A)](C₀(Y, E)) →ₗ[ℂ] _) x ∈ LinearMap.range L := by
    rintro _ ⟨⟨f, g⟩, rfl⟩
    refine ⟨⟨⟨fun y => ⟨θ A (f y) (g y), θ_mem_compacts _ _⟩,
      (EvenIsometry.continuous_θ f.continuous g.continuous).subtype_mk _⟩,
      tendsto_zero_of_norm_le f ‖g‖ fun y => (EvenIsometry.norm_θ_le (f y) (g y)).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_apply_le g y) (norm_nonneg _))⟩, ?_⟩
    ext h y
    rfl
  intro K
  obtain ⟨T, hT⟩ := map_mem_of_mem_closure_span (p := LinearMap.range L) hclosed
    (LinearMap.id : 𝓛[C₀(Y, A)](C₀(Y, E)) →ₗ[ℂ] _) continuous_id hθ K.2
  exact ⟨T, Subtype.ext hT⟩

/-- Vault `continuous_families_of_compacts`, item 2: `T ↦ M_T` is bijective. -/
theorem famHom_bijective : Function.Bijective (famHom : C₀(Y, 𝒦[A](E)) → _) :=
  ⟨famHom_injective, famHom_surjective⟩

/-- The inverse `𝒦_{C₀(Y,A)}(C₀(Y, E)) → C₀(Y, 𝒦_A(E))` of `T ↦ M_T`, a graded
⋆-homomorphism. -/
def famInv : 𝒦[C₀(Y, A)](C₀(Y, E)) →⋆ᵍ C₀(Y, 𝒦[A](E)) := gradedHomInv famHom famHom_bijective

@[simp] lemma famHom_famInv (K : 𝒦[C₀(Y, A)](C₀(Y, E))) : famHom (famInv K) = K :=
  apply_gradedHomInv _ _ K

@[simp] lemma famInv_famHom (T : C₀(Y, 𝒦[A](E))) : famInv (famHom T) = T :=
  gradedHomInv_apply _ _ T

lemma famHom_comp_famInv :
    famHom.comp famInv = GradedHom.id (𝒦[C₀(Y, A)](C₀(Y, E))) :=
  GradedHom.ext famHom_famInv

lemma famInv_comp_famHom : famInv.comp famHom = GradedHom.id (C₀(Y, 𝒦[A](E))) :=
  GradedHom.ext famInv_famHom

end Operators

/-! ### Evaluation at a point: `C₀(Y, E) ⊗_{ev_{y₀}} A ≅ E` -/

section Evaluation

variable [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule A E]

variable (E) in
/-- Vault `evaluation_of_continuous_families`: the even unitary
`V_{y₀} : C₀(Y, E) ⊗_{ev_{y₀}} A → E`, `f ⊗ a ↦ f(y₀) a` (`evalUnitary_tmul`); it is the unique
bounded linear map with these values (`evalUnitary_unique`). -/
def evalUnitary (y₀ : Y) : EvenUnitary A (C₀(Y, E) ⊗_[leftMulHom.comp (ev A y₀)] A) E :=
  InteriorTensor.pushUnitary (ψ := ev A y₀) (evalₗ E y₀) (fun _ _ => rfl) (fun _ => rfl)
    (dense_span_smul_op_of_surjective (evalₗ_surjective y₀))

@[simp] lemma evalUnitary_tmul (y₀ : Y) (f : C₀(Y, E)) (a : A) :
    evalUnitary E y₀ (InteriorTensor.tmul (leftMulHom.comp (ev A y₀)) f a) = f y₀ <• a :=
  InteriorTensor.pushUnitary_tmul _ _ _ _ f a

/-- Vault `evaluation_of_continuous_families` (uniqueness). -/
theorem evalUnitary_unique (y₀ : Y)
    (g : C₀(Y, E) ⊗_[leftMulHom.comp (ev A y₀)] A →L[ℂ] E)
    (hg : ∀ f a, g (InteriorTensor.tmul (leftMulHom.comp (ev A y₀)) f a) = f y₀ <• a)
    (u : C₀(Y, E) ⊗_[leftMulHom.comp (ev A y₀)] A) : g u = evalUnitary E y₀ u :=
  InteriorTensor.eq_of_tmul _ g.continuous (evalUnitary E y₀).continuous_coe (map_add g)
    (EvenUnitary.map_add _) (fun f a => by rw [hg, evalUnitary_tmul]) u

/-- `V_{y₀} (M_T ⊗ 1) = T(y₀) V_{y₀}` for a bounded continuous family `T`. -/
theorem evalUnitary_tensorOne_mulOp (y₀ : Y) (T : Y →ᵇ 𝓛[A](E))
    (u : C₀(Y, E) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    evalUnitary E y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀)) (mulOp T) u) =
      T y₀ (evalUnitary E y₀ u) :=
  InteriorTensor.pushUnitary_tensorOne _ _ _ _ (mulOp T) (T y₀) (fun _ => rfl) u

/-- Vault `continuous_families_of_compacts`, item 3: `V_{y₀} (M_T ⊗ 1) = T(y₀) V_{y₀}` for
`T ∈ C₀(Y, 𝒦_A(E))`. -/
theorem evalUnitary_tensorOne (y₀ : Y) (T : C₀(Y, 𝒦[A](E)))
    (u : C₀(Y, E) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    evalUnitary E y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀))
        (famHom T : 𝓛[C₀(Y, A)](C₀(Y, E))) u) =
      (T y₀ : 𝓛[A](E)) (evalUnitary E y₀ u) :=
  evalUnitary_tensorOne_mulOp y₀ (opsOf T) u

end Evaluation

/-! ### Hilbert-space modules over `C₀(Y, A)` -/

section Standard

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
variable {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [SMul ℂᵐᵒᵖ H']
  [CStarModule ℂᵐᵒᵖ H'] [CompleteSpace H'] [GradedHilbertModule ℂ H']

variable {H} in
/-- The section `y ↦ ξ ⊗ f(y)` of `C₀(Y, H ⊗ A)`. -/
def stdSection (ξ : H) (f : C₀(Y, A)) : C₀(Y, H ⊗ᴴ[A] A) :=
  postCLM (InteriorTensor.creation (scalarHom A A) ξ).toCLM f

@[simp] lemma stdSection_apply (ξ : H) (f : C₀(Y, A)) (y : Y) :
    stdSection ξ f y = HilbTensor.tmul A ξ (f y) := rfl

/-- `ξ ⊗ f ↦ (y ↦ ξ ⊗ f(y))` on the algebraic tensor product `H ⊗[ℂ] C₀(Y, A)`. -/
def stdLinear : H ⊗[ℂ] C₀(Y, A) →ₗ[ℂ] C₀(Y, H ⊗ᴴ[A] A) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ stdSection
    (fun ξ η f => ZeroAtInftyContinuousMap.ext fun y =>
      HilbTensor.tmul_add_left (B := A) ξ η (f y))
    (fun c ξ f => ZeroAtInftyContinuousMap.ext fun y =>
      HilbTensor.tmul_smul_left (B := A) c ξ (f y))
    (fun _ f g => map_add (postCLM _) f g)
    (fun c _ f => map_smul (postCLM _) c f)

@[simp] lemma stdLinear_tmul (ξ : H) (f : C₀(Y, A)) :
    stdLinear H (ξ ⊗ₜ f) = stdSection ξ f := rfl

lemma stdLinear_hinner (z w : H ⊗[ℂ] C₀(Y, A)) :
    ⟪stdLinear H z, stdLinear H w⟫_[C₀(Y, A)] =
      InteriorTensor.tinner (scalarHom C₀(Y, A) C₀(Y, A)) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ f =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η g =>
      rw [stdLinear_tmul, stdLinear_tmul, HilbTensor.tinner_tmul_tmul]
      ext y
      change ⟪HilbTensor.tmul A ξ (f y), HilbTensor.tmul A η (g y)⟫_[A] = _
      rw [HilbTensor.hinner_tmul_tmul]
      rfl

lemma stdLinear_rightAct (b : C₀(Y, A)) (z : H ⊗[ℂ] C₀(Y, A)) :
    stdLinear H (InteriorTensor.rightAct b z) = stdLinear H z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul ξ f =>
    rw [InteriorTensor.rightAct_tmul, stdLinear_tmul, stdLinear_tmul]
    ext y
    exact (InteriorTensor.tmul_smul_op _ ξ (f y) (b y)).symm

lemma stdLinear_gradingTensor (z : H ⊗[ℂ] C₀(Y, A)) :
    stdLinear H (InteriorTensor.gradingTensor ℂ C₀(Y, A) z) =
      gradingOp (A := C₀(Y, A)) (stdLinear H z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ f =>
    rw [InteriorTensor.gradingTensor_tmul, stdLinear_tmul, stdLinear_tmul]
    ext y
    exact (HilbTensor.gradingOp_tmul A ξ (f y)).symm

variable [T2Space Y] [LocallyCompactSpace Y]

/-- The range of `ξ ⊗ f ↦ (y ↦ ξ ⊗ f(y))` is dense (vault
`standard_module_over_function_algebra_proof`, item 1: approximation by `∑ ρ_k v_k`). -/
lemma dense_range_stdLinear : Dense (Set.range (stdLinear (Y := Y) (A := A) H)) := by
  let R := LinearMap.range (stdLinear (Y := Y) (A := A) H)
  let P := R.topologicalClosure
  have hall : ∀ g, g ∈ P := mem_of_forall_smulConst P R.isClosed_topologicalClosure
    (fun ρ _ x => by
      refine map_mem_of_mem_closure_span
        (s := Set.range fun p : H × A => HilbTensor.tmul A p.1 p.2) (p := P)
        R.isClosed_topologicalClosure (smulConstL ρ) (smulConstL ρ).continuous ?_ ?_
      · rintro _ ⟨⟨ξ, a⟩, rfl⟩
        refine R.le_topologicalClosure ⟨ξ ⊗ₜ smulConst ρ a, ?_⟩
        ext y
        exact HilbTensor.tmul_smul_right (B := A) _ ξ a
      · rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
          (InteriorTensor.dense_span_tmul (scalarHom A A)).closure_eq]
        trivial)
  intro g
  rw [← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  exact hall g

/-- Vault `standard_module_over_function_algebra`, item 1: the even unitary
`Y_H : H ⊗ C₀(Y, A) → C₀(Y, H ⊗ A)`, `ξ ⊗ f ↦ (y ↦ ξ ⊗ f(y))` (`stdUnitary_tmul_apply`), the
unique bounded linear map with these values (`stdUnitary_unique`). -/
def stdUnitary : EvenUnitary C₀(Y, A) (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) C₀(Y, H ⊗ᴴ[A] A) :=
  InteriorTensor.unitary (scalarHom C₀(Y, A) C₀(Y, A)) (stdLinear H) (stdLinear_hinner H)
    (stdLinear_rightAct H) (stdLinear_gradingTensor H) (dense_range_stdLinear H)

@[simp] lemma stdUnitary_tmul (ξ : H) (f : C₀(Y, A)) :
    stdUnitary H (HilbTensor.tmul C₀(Y, A) ξ f) = stdSection ξ f :=
  InteriorTensor.lift_tmul _ _ _ ξ f

lemma stdUnitary_tmul_apply (ξ : H) (f : C₀(Y, A)) (y : Y) :
    stdUnitary H (HilbTensor.tmul C₀(Y, A) ξ f) y = HilbTensor.tmul A ξ (f y) := by
  rw [stdUnitary_tmul]; rfl

/-- Vault `standard_module_over_function_algebra`, item 1 (uniqueness). -/
theorem stdUnitary_unique (g : H ⊗ᴴ[C₀(Y, A)] C₀(Y, A) →L[ℂ] C₀(Y, H ⊗ᴴ[A] A))
    (hg : ∀ ξ f, g (HilbTensor.tmul C₀(Y, A) ξ f) = stdSection ξ f)
    (u : H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) : g u = stdUnitary H u :=
  InteriorTensor.eq_of_tmul _ g.continuous (stdUnitary H).continuous_coe (map_add g)
    (EvenUnitary.map_add _) (fun ξ f => by rw [hg, stdUnitary_tmul]) u

/-- Vault `standard_module_over_function_algebra`, item 1 (naturality):
`Y_{H'} (w ⊗ 1) = (w ⊗ 1)_* Y_H` for an even unitary `w : H → H'`, where `(w ⊗ 1)_*` applies
`w ⊗ 1` pointwise. -/
theorem stdUnitary_unitaryTensor (w : EvenUnitary ℂ H H') (u : H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))
    (y : Y) :
    stdUnitary H' (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A)) w u) y =
      InteriorTensor.unitaryTensor (scalarHom A A) w (stdUnitary H u y) := by
  have hev : Continuous fun g : C₀(Y, H' ⊗ᴴ[A] A) => g y :=
    (AddMonoidHomClass.continuous_of_bound (evalₗ (H' ⊗ᴴ[A] A) y) 1 fun g => by
      rw [one_mul]; exact norm_apply_le g y)
  have hev' : Continuous fun g : C₀(Y, H ⊗ᴴ[A] A) => g y :=
    (AddMonoidHomClass.continuous_of_bound (evalₗ (H ⊗ᴴ[A] A) y) 1 fun g => by
      rw [one_mul]; exact norm_apply_le g y)
  refine InteriorTensor.eq_of_tmul _
    (f := fun u => stdUnitary H' (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A)) w u) y)
    (g := fun u => InteriorTensor.unitaryTensor (scalarHom A A) w (stdUnitary H u y))
    (hev.comp ((stdUnitary H').continuous_coe.comp
      (InteriorTensor.unitaryTensor (scalarHom C₀(Y, A) C₀(Y, A)) w).continuous_coe))
    ((InteriorTensor.unitaryTensor (scalarHom A A) w).continuous_coe.comp
      (hev'.comp (stdUnitary H).continuous_coe))
    (fun u v => by simp only [EvenUnitary.map_add, add_apply])
    (fun u v => by simp only [EvenUnitary.map_add, add_apply])
    (fun ξ f => ?_) u
  rw [InteriorTensor.unitaryTensor_tmul, stdUnitary_tmul_apply, stdUnitary_tmul_apply,
    InteriorTensor.unitaryTensor_tmul]

variable (A) in
/-- Vault `standard_module_over_function_algebra`, item 2: the even unitary
`W_{y₀} = V_{y₀} ∘ (Y_H ⊗ 1) : (H ⊗ C₀(Y, A)) ⊗_{ev_{y₀}} A → H ⊗ A`,
`(ξ ⊗ f) ⊗ a ↦ ξ ⊗ f(y₀) a` (`stdEvalUnitary_tmul`). -/
def stdEvalUnitary (y₀ : Y) :
    EvenUnitary A ((H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) (H ⊗ᴴ[A] A) :=
  (InteriorTensor.unitaryTensor (leftMulHom.comp (ev A y₀)) (stdUnitary H)).trans
    (evalUnitary (H ⊗ᴴ[A] A) y₀)

/-- Vault `standard_module_over_function_algebra`, item 2: `W_{y₀} = V_{y₀} ∘ (Y_H ⊗ 1)`. -/
lemma stdEvalUnitary_apply (y₀ : Y)
    (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ u = evalUnitary (H ⊗ᴴ[A] A) y₀
      (InteriorTensor.unitaryTensor (leftMulHom.comp (ev A y₀)) (stdUnitary H) u) := rfl

@[simp] lemma stdEvalUnitary_tmul (y₀ : Y) (ξ : H) (f : C₀(Y, A)) (a : A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tmul (leftMulHom.comp (ev A y₀))
      (HilbTensor.tmul C₀(Y, A) ξ f) a) = HilbTensor.tmul A ξ (f y₀ * a) := by
  rw [stdEvalUnitary_apply, InteriorTensor.unitaryTensor_tmul, evalUnitary_tmul,
    stdUnitary_tmul_apply]
  exact InteriorTensor.tmul_smul_op _ ξ (f y₀) a

/-- Vault `standard_module_over_function_algebra`, item 2 (uniqueness). -/
theorem stdEvalUnitary_unique (y₀ : Y)
    (g : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A →L[ℂ] H ⊗ᴴ[A] A)
    (hg : ∀ ξ f a, g (InteriorTensor.tmul (leftMulHom.comp (ev A y₀))
      (HilbTensor.tmul C₀(Y, A) ξ f) a) = HilbTensor.tmul A ξ (f y₀ * a))
    (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    g u = stdEvalUnitary A H y₀ u :=
  InteriorTensor.eq_of_tmul_tmul_left _ _ g.continuous (stdEvalUnitary A H y₀).continuous_coe
    (map_add g) (EvenUnitary.map_add _) (fun ξ f a => by rw [hg, stdEvalUnitary_tmul]) u

end Standard

/-! ### Homomorphisms into `𝒦_B(H ⊗ B)` and families (item 3) -/

section Families

variable [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- Vault `standard_module_over_function_algebra`, item 3: the family `(φ_y)_{y ∈ Y}` of a graded
⋆-homomorphism `Φ : C → 𝒦_B(H ⊗ B)`, `B = C₀(Y, A)`, packaged as the graded ⋆-homomorphism
`f ↦ T_f = (y ↦ φ_y(f))` into `C₀(Y, 𝒦_A(H ⊗ A))`, where `Y_H Φ(f) Y_H⁻¹ = M_{T_f}`
(`stdUnitary_conj_familyOfHom`). The individual maps are `φ_y = C0.evFamily (familyOfHom H Φ) y`;
`y ↦ φ_y(f)` is norm-continuous and vanishes at infinity (`C0.continuous_evFamily`,
`C0.tendsto_evFamily`). -/
def familyOfHom (Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A)) :=
  famInv.comp ((stdUnitary H).toIsometry.embCompacts.comp Φ)

/-- Vault `standard_module_over_function_algebra`, item 3 (converse): the graded ⋆-homomorphism
`Φ : C → 𝒦_B(H ⊗ B)`, `Φ(f) = Y_H⁻¹ M_{Ψ(f)} Y_H`, of a family `Ψ : C → C₀(Y, 𝒦_A(H ⊗ A))`
(a family `(φ_y)` of graded ⋆-homomorphisms with `y ↦ φ_y(f)` continuous and vanishing at
infinity is such a `Ψ` by `C0.ofHomFamily`). -/
def homOfFamily (Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) :
    C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) :=
  (stdUnitary H).symm.toIsometry.embCompacts.comp (famHom.comp Ψ)

/-- Vault `standard_module_over_function_algebra`, item 3: `Y_H Φ(f) Y_H⁻¹ = M_{T_f}` with
`T_f = familyOfHom H Φ f`. -/
theorem stdUnitary_conj_familyOfHom (Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (f : C) :
    (stdUnitary H).conj (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (famHom (familyOfHom H Φ f) : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A))) := by
  change _ = (famHom (famInv ((stdUnitary H).toIsometry.embCompacts (Φ f))) :
    𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A)))
  rw [famHom_famInv, EvenUnitary.embCompacts_toIsometry]

set_option maxHeartbeats 400000 in
-- the defeq checks through `homOfFamily` and `embCompacts` at `Y_H⁻¹` are slow
/-- `Y_H Φ(f) Y_H⁻¹ = M_{Ψ(f)}` for `Φ = homOfFamily H Ψ`. -/
theorem stdUnitary_conj_homOfFamily (Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (f : C) :
    (stdUnitary H).conj (homOfFamily H Ψ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (famHom (Ψ f) : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A))) := by
  refine (EvenUnitary.conj_eq_iff _).2 fun x => ?_
  have h := EvenIsometry.embCompacts_apply (stdUnitary H).symm.toIsometry (famHom (Ψ f))
    (stdUnitary H x)
  calc stdUnitary H ((homOfFamily H Ψ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) x)
      = stdUnitary H (((stdUnitary H).symm.toIsometry.embCompacts (famHom (Ψ f)) :
          𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) ((stdUnitary H).symm (stdUnitary H x))) := by
        rw [EvenUnitary.symm_apply_apply]; rfl
    _ = stdUnitary H ((stdUnitary H).symm
          ((famHom (Ψ f) : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A))) (stdUnitary H x))) :=
        congrArg (stdUnitary H) h
    _ = _ := EvenUnitary.apply_symm_apply _ _

/-- Vault `standard_module_over_function_algebra`, item 3 (uniqueness of the family): if
`Y_H Φ(f) Y_H⁻¹ = M_{Ψ(f)}` for all `f`, then `Ψ = familyOfHom H Φ`. -/
theorem familyOfHom_unique {Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))}
    {Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))}
    (h : ∀ f, (stdUnitary H).conj (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (famHom (Ψ f) : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A)))) :
    familyOfHom H Φ = Ψ :=
  GradedHom.ext fun f => famHom_injective (Subtype.ext
    ((stdUnitary_conj_familyOfHom H Φ f).symm.trans (h f)))

/-- Vault `standard_module_over_function_algebra`, item 3 ("conversely ... exactly one"): if
`Y_H Φ(f) Y_H⁻¹ = M_{Ψ(f)}` for all `f`, then `Φ = homOfFamily H Ψ`. -/
theorem homOfFamily_unique {Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))}
    {Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))}
    (h : ∀ f, (stdUnitary H).conj (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (famHom (Ψ f) : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A)))) :
    homOfFamily H Ψ = Φ :=
  GradedHom.ext fun f => Subtype.ext <| by
    rw [← EvenUnitary.conj_symm_conj (stdUnitary H)
      (homOfFamily H Ψ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))),
      stdUnitary_conj_homOfFamily, ← h f, EvenUnitary.conj_symm_conj]

/-- Vault `standard_module_over_function_algebra`, item 3 (uniqueness, elementwise): if
`Y_H Φ(f) Y_H⁻¹ = M_T` then `T = familyOfHom H Φ f`, i.e. `T(y) = φ_y(f)` for all `y`. -/
theorem familyOfHom_apply_eq {Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))} {f : C}
    {T : C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))}
    (h : (stdUnitary H).conj (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) =
      (famHom T : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A)))) :
    familyOfHom H Φ f = T :=
  famHom_injective (Subtype.ext ((stdUnitary_conj_familyOfHom H Φ f).symm.trans h))

@[simp] theorem homOfFamily_familyOfHom (Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    homOfFamily H (familyOfHom H Φ) = Φ :=
  homOfFamily_unique H (stdUnitary_conj_familyOfHom H Φ)

@[simp] theorem familyOfHom_homOfFamily (Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) :
    familyOfHom H (homOfFamily H Ψ) = Ψ :=
  familyOfHom_unique H (stdUnitary_conj_homOfFamily H Ψ)

/-- `W_{y₀} (S ⊗ 1) = T(y₀) W_{y₀}` whenever `Y_H S Y_H⁻¹ = M_T`. -/
theorem stdEvalUnitary_tensorOne_of_conj (y₀ : Y)
    {S : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))} {T : C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))}
    (h : (stdUnitary H).conj S = (famHom T : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A))))
    (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀)) S u) =
      (T y₀ : 𝓛[A](H ⊗ᴴ[A] A)) (stdEvalUnitary A H y₀ u) := by
  rw [stdEvalUnitary_apply, stdEvalUnitary_apply,
    InteriorTensor.unitaryTensor_tensorOne _ _ S (famHom T : 𝓛[C₀(Y, A)](C₀(Y, H ⊗ᴴ[A] A)))
      ((EvenUnitary.conj_eq_iff _).1 h), evalUnitary_tensorOne]

/-- Vault `standard_module_over_function_algebra`, item 3: `W_{y₀} (Φ(f) ⊗ 1) = φ_{y₀}(f) W_{y₀}`
with `φ_{y₀}(f) = familyOfHom H Φ f y₀`. -/
theorem stdEvalUnitary_tensorOne (Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y)
    (f : C) (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀))
        (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) u) =
      (evFamily (familyOfHom H Φ) y₀ f : 𝓛[A](H ⊗ᴴ[A] A)) (stdEvalUnitary A H y₀ u) :=
  stdEvalUnitary_tensorOne_of_conj H y₀ (stdUnitary_conj_familyOfHom H Φ f) u

/-- `W_{y₀} (Φ(f) ⊗ 1) = Ψ(f)(y₀) W_{y₀}` for `Φ = homOfFamily H Ψ`. -/
theorem stdEvalUnitary_tensorOne_homOfFamily (Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y)
    (f : C) (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀))
        (homOfFamily H Ψ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) u) =
      (evFamily Ψ y₀ f : 𝓛[A](H ⊗ᴴ[A] A)) (stdEvalUnitary A H y₀ u) :=
  stdEvalUnitary_tensorOne_of_conj H y₀ (stdUnitary_conj_homOfFamily H Ψ f) u

end Families

/-! ### Cycles: `(ev_{y₀})_* (H ⊗ B, Φ) ≅ (H ⊗ A, φ_{y₀})` -/

section Cycles

universe u

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (H : GHilb ℂ)

/-- Vault `standard_module_over_function_algebra`, item 3, for cycles: the pushforward along
`ev_{y₀}` of the cycle `(H ⊗ B, Φ)` over `B = C₀(Y, A)` is isomorphic (by `W_{y₀}`) to the cycle
`(H ⊗ A, φ_{y₀})` of the family `φ = familyOfHom H Φ`. -/
def evalCycleIso (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y) :
    ((⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩ : Cycle C₀(Y, A)).pushforward (ev A y₀)).Iso
      ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily (familyOfHom H Φ) y₀⟩ where
  U := stdEvalUnitary A H y₀
  conj f u := (stdEvalUnitary_tensorOne H Φ y₀ f u).symm

/-- The cycle `(H ⊗ B, Φ)` of a family `Ψ : 𝒮 → C₀(Y, 𝒦_A(H ⊗ A))` (with `Φ = homOfFamily H Ψ`)
pushes forward along `ev_{y₀}` to `(H ⊗ A, ev_{y₀} ∘ Ψ)`. -/
def evalCycleIsoOfFamily (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y) :
    ((⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), homOfFamily H Ψ⟩ : Cycle C₀(Y, A)).pushforward
      (ev A y₀)).Iso ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily Ψ y₀⟩ where
  U := stdEvalUnitary A H y₀
  conj f u := (stdEvalUnitary_tensorOne_homOfFamily H Ψ y₀ f u).symm

/-- K-theory form of `evalCycleIso`: `(ev_{y₀})_* [H ⊗ B, Φ] = [H ⊗ A, φ_{y₀}]`. -/
theorem K_map_ev_mk (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily (familyOfHom H Φ) y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIso H Φ y₀⟩)

/-- K-theory form of `evalCycleIsoOfFamily`:
`(ev_{y₀})_* [H ⊗ B, homOfFamily H Ψ] = [H ⊗ A, ev_{y₀} ∘ Ψ]`. -/
theorem K_map_ev_mk_homOfFamily (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), homOfFamily H Ψ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily Ψ y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIsoOfFamily H Ψ y₀⟩)

/-- `(ev_{y₀})_* (C₀(Y, E), M ∘ Ψ) ≅ (E, ev_{y₀} ∘ Ψ)` for a family `Ψ : 𝒮 → C₀(Y, 𝒦_A(E))` on an
arbitrary graded Hilbert `A`-module `E`, by `V_{y₀}` (vault `evaluation_of_continuous_families`,
`continuous_families_of_compacts`, item 3). -/
def evalCycleIsoModule (E : GHilb A) (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](E))) (y₀ : Y) :
    ((⟨GHilb.of C₀(Y, E), famHom.comp Ψ⟩ : Cycle C₀(Y, A)).pushforward (ev A y₀)).Iso
      ⟨E, evFamily Ψ y₀⟩ where
  U := evalUnitary E y₀
  conj f u := (evalUnitary_tensorOne y₀ (Ψ f) u).symm

/-- K-theory form of `evalCycleIsoModule`:
`(ev_{y₀})_* [C₀(Y, E), M ∘ Ψ] = [E, ev_{y₀} ∘ Ψ]`. -/
theorem K_map_ev_mk_module (E : GHilb A) (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](E))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of C₀(Y, E), famHom.comp Ψ⟩) = K.mk ⟨E, evFamily Ψ y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIsoModule E Ψ y₀⟩)

/-- The instances of `C₀(Y, A)` as a Hilbert module over itself used here are those of generic
code (checked by `with_reducible_and_instances rfl`). -/
example : (fun (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [Grading B] => Cycle B) C₀(Y, A) = Cycle C₀(Y, A) := by
  with_reducible_and_instances rfl

example (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    (fun (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [Grading B] (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) => (⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩ : Cycle B))
      C₀(Y, A) Φ = ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩ := by
  with_reducible_and_instances rfl

end Cycles

end C0

end IndexTheory.KTheory

end
