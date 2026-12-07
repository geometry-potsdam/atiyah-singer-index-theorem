/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Cycles
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# Continuous families: `C(I, H)` as a Hilbert `A[0,1]`-module

Vault: `definitions/continuous_family_module.md`,
`statements/continuous_family_module_structure.md`,
`statements/continuous_families_of_compacts.md`.

Let `I = [0,1]` and `H` a graded Hilbert `A`-module.

* `C(I, H)` is a graded Hilbert `C(I, A)`-module with the pointwise action
  `(ξ b)(s) = ξ(s) b(s)`, inner product `⟨ξ, η⟩(s) = ⟨ξ(s), η(s)⟩` and grading
  `(γ ξ)(s) = γ_H(ξ(s))`; its norm is Mathlib's supremum norm.
* For a norm-continuous family `T : C(I, 𝓛_A(H))`, the pointwise operator
  `M_T ∈ 𝓛_{C(I,A)}(C(I, H))`, `(M_T ξ)(s) = T(s) ξ(s)` (`pointwise`), with `‖M_T‖ ≤ ‖T‖`.
* `pointwise_mem_compacts` (vault `continuous_families_of_compacts`): if every `T(s)` is compact,
  `M_T` is compact. Proof: approximate `T` uniformly by `∑ᵢ ρᵢ(s) T(sᵢ)` for a partition of unity
  `(ρᵢ)` subordinate to a cover of `I` by small balls; constant compact families give compact
  operators (`θ_{x,y}` is carried to `θ_{x̂, ŷ}` for the constant sections `x̂, ŷ`).
* `familyHom`: a pointwise-continuous family `(φ_s)` of graded ⋆-homomorphisms `C → 𝒦_A(H)`
  gives a graded ⋆-homomorphism `C → 𝒦_{C(I,A)}(C(I, H))`, `f ↦ M_{s ↦ φ_s(f)}`.
-/

open scoped RightActions CStarAlgebra Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

local notation "I" => unitInterval

/-! ### Joint continuity of the module operations -/

section Bilinear

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]

lemma isBoundedBilinearMap_smul_op : IsBoundedBilinearMap ℂ (fun p : H × A => p.1 <• p.2) where
  add_left x₁ x₂ y := smul_op_add x₁ x₂ y
  smul_left c x y := smul_op_smul_complex c x y
  add_right x y₁ y₂ := smul_op_add_right x y₁ y₂
  smul_right c x y := smul_op_smul_complex_right x c y
  bound := ⟨1, one_pos, fun x y => by rw [one_mul]; exact norm_smul_op_le x y⟩

lemma continuous_smul_op₂ : Continuous fun p : H × A => p.1 <• p.2 :=
  isBoundedBilinearMap_smul_op.continuous

variable [CompleteSpace H]

lemma isBoundedBilinearMap_apply :
    IsBoundedBilinearMap ℂ (fun p : 𝓛[A](H) × H => p.1 p.2) where
  add_left S T x := rfl
  smul_left c T x := rfl
  add_right T x y := T.map_add x y
  smul_right c T x := T.map_smul c x
  bound := ⟨1, one_pos, fun T x => by rw [one_mul]; exact T.norm_apply_le x⟩

lemma continuous_apply₂ : Continuous fun p : 𝓛[A](H) × H => p.1 p.2 :=
  isBoundedBilinearMap_apply.continuous

end Bilinear

/-! ### The Hilbert `C(I, A)`-module `C(I, H)` -/

section Module

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]

/-- The pointwise right action `(ξ b)(s) = ξ(s) b(s)` of `C(I, A)` on `C(I, H)`. -/
instance IntervalModule.instSMul : SMul (C(I, A))ᵐᵒᵖ C(I, H) where
  smul b ξ := ⟨fun s => ξ s <• b.unop s,
    continuous_smul_op₂.comp (ξ.continuous.prodMk b.unop.continuous)⟩

@[simp] lemma IntervalModule.smul_op_apply (ξ : C(I, H)) (b : C(I, A)) (s : I) :
    (ξ <• b) s = ξ s <• b s := rfl

/-- The pointwise inner product `⟨ξ, η⟩(s) = ⟨ξ(s), η(s)⟩`. -/
def IntervalModule.hinnerMap (ξ η : C(I, H)) : C(I, A) :=
  ⟨fun s => ⟪ξ s, η s⟫_[A], ξ.continuous.hinner η.continuous⟩

instance IntervalModule.instInner : Inner (C(I, A))ᵐᵒᵖ C(I, H) where
  inner ξ η := op (IntervalModule.hinnerMap ξ η)

@[simp] lemma IntervalModule.hinner_apply (ξ η : C(I, H)) (s : I) :
    ⟪ξ, η⟫_[C(I, A)] s = ⟪ξ s, η s⟫_[A] := rfl

namespace IntervalModule

lemma inner_eq_op (ξ η : C(I, H)) :
    inner (C(I, A))ᵐᵒᵖ ξ η = op ⟨fun s => ⟪ξ s, η s⟫_[A], ξ.continuous.hinner η.continuous⟩ :=
  rfl

lemma norm_sq_eq (ξ : C(I, H)) :
    ‖ξ‖ ^ 2 = ‖(⟨fun s => ⟪ξ s, ξ s⟫_[A], ξ.continuous.hinner ξ.continuous⟩ : C(I, A))‖ := by
  apply le_antisymm
  · have h : ‖ξ‖ ≤ √‖(⟨fun s => ⟪ξ s, ξ s⟫_[A], ξ.continuous.hinner ξ.continuous⟩ : C(I, A))‖ := by
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun s => ?_
      rw [norm_eq_sqrt_norm_hinner (A := A)]
      exact Real.sqrt_le_sqrt (ContinuousMap.norm_coe_le_norm
        (⟨fun s => ⟪ξ s, ξ s⟫_[A], ξ.continuous.hinner ξ.continuous⟩ : C(I, A)) s)
    calc ‖ξ‖ ^ 2 ≤ (√‖(⟨fun s => ⟪ξ s, ξ s⟫_[A], ξ.continuous.hinner ξ.continuous⟩ :
          C(I, A))‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := Real.sq_sqrt (norm_nonneg _)
  · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
    change ‖⟪ξ s, ξ s⟫_[A]‖ ≤ ‖ξ‖ ^ 2
    rw [← norm_sq_eq_norm_hinner (A := A)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm ξ s) 2

/-- Vault `continuous_family_module_structure`: `C(I, H)` is a Hilbert `C(I, A)`-module. -/
instance instCStarModule : CStarModule (C(I, A))ᵐᵒᵖ C(I, H) where
  inner_add_right {ξ η ζ} := by
    apply unop_injective; ext s; simp [inner_eq_op]
  inner_self_nonneg {ξ} := by
    rw [inner_eq_op, MulOpposite.op_nonneg, ContinuousMap.le_def]
    intro s
    change (0 : A) ≤ unop (inner Aᵐᵒᵖ (ξ s) (ξ s))
    exact (MulOpposite.op_nonneg (a := unop (inner Aᵐᵒᵖ (ξ s) (ξ s)))).mp
      CStarModule.inner_self_nonneg
  inner_self {ξ} := by
    constructor
    · intro h
      ext s
      have hs : ⟪ξ s, ξ s⟫_[A] = 0 := by
        have := congrArg (fun b : (C(I, A))ᵐᵒᵖ => unop b s) h
        simpa [inner_eq_op] using this
      exact (CStarModule.inner_self (A := Aᵐᵒᵖ)).mp (by rw [← op_hinner, hs, op_zero])
    · rintro rfl; apply unop_injective; ext s; simp [inner_eq_op]
  inner_op_smul_right {b ξ η} := by
    induction b using MulOpposite.rec' with | _ b => ?_
    apply unop_injective; ext s
    change ⟪ξ s, η s <• b s⟫_[A] = ⟪ξ s, η s⟫_[A] * b s
    exact hinner_smul_op_right _ _ _
  inner_smul_right_complex {c ξ η} := by
    apply unop_injective; ext s
    change ⟪ξ s, c • η s⟫_[A] = c • ⟪ξ s, η s⟫_[A]
    exact hinner_smul_right _ _ _
  star_inner ξ η := by
    apply unop_injective; ext s
    change star ⟪ξ s, η s⟫_[A] = ⟪η s, ξ s⟫_[A]
    exact star_hinner _ _
  norm_eq_sqrt_norm_inner_self ξ := by
    rw [inner_eq_op, norm_op, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

/-- The pointwise grading `(γ ξ)(s) = γ_H(ξ(s))`. -/
instance instGradedHilbertModule [GradedHilbertModule A H] :
    GradedHilbertModule (C(I, A)) C(I, H) where
  gradingOp :=
    { toFun := fun ξ => ⟨fun s => gradingOp (A := A) (ξ s),
        continuous_gradingOp.comp ξ.continuous⟩
      map_add' := fun ξ η => by ext s; simp
      map_smul' := fun c ξ => by ext s; simp }
  gradingOp_gradingOp ξ := by ext s; simp
  gradingOp_smul_op ξ b := by
    ext s
    exact GradedHilbertModule.gradingOp_smul_op (A := A) (ξ s) (b s)
  hinner_gradingOp ξ η := by
    ext s
    exact GradedHilbertModule.hinner_gradingOp (A := A) (ξ s) (η s)

@[simp] lemma gradingOp_apply [GradedHilbertModule A H] (ξ : C(I, H)) (s : I) :
    gradingOp (A := C(I, A)) ξ s = gradingOp (A := A) (ξ s) := rfl

end IntervalModule

/-! ### Pointwise operators -/

variable [CompleteSpace H]

/-- The pointwise operator `M_T`, `(M_T ξ)(s) = T(s) ξ(s)`, of a norm-continuous family
`T : C(I, 𝓛_A(H))`, with adjoint `M_{T⋆}`. -/
def pointwise (T : C(I, 𝓛[A](H))) : 𝓛[C(I, A)](C(I, H)) :=
  ⟨fun ξ => ⟨fun s => T s (ξ s), continuous_apply₂.comp (T.continuous.prodMk ξ.continuous)⟩,
    fun ξ => ⟨fun s => star (T s) (ξ s),
      continuous_apply₂.comp ((continuous_star.comp T.continuous).prodMk ξ.continuous)⟩,
    fun ξ η => by
      ext s
      exact Adjointable.hinner_adjoint (T s) (ξ s) (η s)⟩

@[simp] lemma pointwise_apply (T : C(I, 𝓛[A](H))) (ξ : C(I, H)) (s : I) :
    pointwise T ξ s = T s (ξ s) := rfl

lemma pointwise_adjoint_apply (T : C(I, 𝓛[A](H))) (ξ : C(I, H)) (s : I) :
    (pointwise T).adjoint ξ s = star (T s) (ξ s) := rfl

lemma pointwise_add (S T : C(I, 𝓛[A](H))) : pointwise (S + T) = pointwise S + pointwise T := by
  ext ξ s; rfl

lemma pointwise_smul (c : ℂ) (T : C(I, 𝓛[A](H))) : pointwise (c • T) = c • pointwise T := by
  ext ξ s; rfl

lemma pointwise_sub (S T : C(I, 𝓛[A](H))) : pointwise (S - T) = pointwise S - pointwise T := by
  ext ξ s; rfl

lemma pointwise_zero : pointwise (0 : C(I, 𝓛[A](H))) = 0 := by
  ext ξ s; rfl

lemma pointwise_mul (S T : C(I, 𝓛[A](H))) : pointwise (S * T) = pointwise S * pointwise T := by
  ext ξ s; rfl

lemma pointwise_star (T : C(I, 𝓛[A](H))) : pointwise (star T) = star (pointwise T) := by
  ext ξ s; rfl

/-- `T ↦ M_T` as a linear map. -/
def pointwiseₗ : C(I, 𝓛[A](H)) →ₗ[ℂ] 𝓛[C(I, A)](C(I, H)) where
  toFun := pointwise
  map_add' := pointwise_add
  map_smul' := pointwise_smul

lemma norm_pointwise_apply_le (T : C(I, 𝓛[A](H))) (ξ : C(I, H)) :
    ‖pointwise T ξ‖ ≤ ‖T‖ * ‖ξ‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun s =>
    ((T s).norm_apply_le (ξ s)).trans (mul_le_mul (T.norm_coe_le_norm s)
      (ξ.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))

/-- `‖M_T‖ ≤ ‖T‖ = sup_s ‖T(s)‖`. -/
lemma norm_pointwise_le (T : C(I, 𝓛[A](H))) : ‖pointwise T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_pointwise_apply_le T)

lemma continuous_pointwise : Continuous (pointwiseₗ : C(I, 𝓛[A](H)) →ₗ[ℂ] _) :=
  AddMonoidHomClass.continuous_of_bound pointwiseₗ 1 fun T => by
    rw [one_mul]; exact norm_pointwise_le T

variable [GradedHilbertModule A H]

lemma grading_pointwise (T : C(I, 𝓛[A](H))) :
    grading (pointwise T) = pointwise ⟨fun s => grading (T s),
      (map_continuous (grading : 𝓛[A](H) →⋆ₙₐ[ℂ] 𝓛[A](H))).comp T.continuous⟩ := by
  ext ξ s; rfl

/-! ### Continuous families of compact operators -/

/-- The constant section `ŝ ↦ x`. -/
abbrev constSection (x : H) : C(I, H) := ContinuousMap.const I x

/-- `M_{const θ_{x,y}} = θ_{x̂, ŷ}`. -/
lemma pointwise_const_θ (x y : H) :
    pointwise (ContinuousMap.const I (θ A x y)) =
      θ (C(I, A)) (constSection x) (constSection y) := by
  ext ξ s; rfl

lemma pointwise_const_mem_compacts {K : 𝓛[A](H)} (hK : K ∈ 𝒦[A](H)) :
    pointwise (ContinuousMap.const I K) ∈ 𝒦[C(I, A)](C(I, H)) := by
  let c : 𝓛[A](H) →ₗ[ℂ] 𝓛[C(I, A)](C(I, H)) :=
    pointwiseₗ ∘ₗ
      { toFun := fun K => ContinuousMap.const I K, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
  have hc : Continuous c := continuous_pointwise.comp
    (ContinuousMap.continuous_const' : Continuous fun K : 𝓛[A](H) => ContinuousMap.const I K)
  exact map_mem_of_mem_closure_span (s := Set.range fun p : H × H => θ A p.1 p.2)
    (p := 𝒦[C(I, A)](C(I, H))) (ClosedStarIdeal.isClosed _) c hc
    (by rintro _ ⟨⟨x, y⟩, rfl⟩
        change pointwise (ContinuousMap.const I (θ A x y)) ∈ _
        rw [pointwise_const_θ]
        exact θ_mem_compacts _ _)
    hK

/-- The family `s ↦ ρ(s) K` for a real function `ρ`. -/
def scaledConst (ρ : C(I, ℝ)) (K : 𝓛[A](H)) : C(I, 𝓛[A](H)) :=
  ⟨fun s => ((ρ s : ℝ) : ℂ) • K,
    ((Complex.continuous_ofReal.comp ρ.continuous).smul continuous_const)⟩

lemma pointwise_scaledConst (ρ : C(I, ℝ)) (K : 𝓛[A](H)) :
    pointwise (scaledConst ρ K) =
      pointwise (scaledConst ρ 1) * pointwise (ContinuousMap.const I K) := by
  ext ξ s
  rfl

lemma pointwise_scaledConst_mem_compacts (ρ : C(I, ℝ)) {K : 𝓛[A](H)} (hK : K ∈ 𝒦[A](H)) :
    pointwise (scaledConst ρ K) ∈ 𝒦[C(I, A)](C(I, H)) := by
  rw [pointwise_scaledConst]
  exact (𝒦[C(I, A)](C(I, H))).mul_mem_left _ (pointwise_const_mem_compacts hK)

/-- Vault `continuous_families_of_compacts`, part 1: a norm-continuous family of compact
operators acts as a compact operator on `C(I, H)`. -/
lemma pointwise_mem_compacts (T : C(I, 𝓛[A](H))) (hT : ∀ s, T s ∈ 𝒦[A](H)) :
    pointwise T ∈ 𝒦[C(I, A)](C(I, H)) := by
  refine (ClosedStarIdeal.isClosed _).closure_subset_iff.mpr (fun _ h => h) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- uniform continuity of `T` on the compact interval
  obtain ⟨δ, hδ, hT'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous T.continuous) (ε / 2) (half_pos hε)
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := I)).elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) isClosed_univ
    (fun i => Metric.ball (i : I) δ) (fun _ => Metric.isOpen_ball)
    (fun s _ => by
      obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hs⟩)
  set S : C(I, 𝓛[A](H)) := ∑ i : t, scaledConst (ρ i) (T i)
  refine ⟨pointwise S, ?_, ?_⟩
  · change pointwiseₗ S ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => pointwise_scaledConst_mem_compacts _ (hT i)
  · rw [dist_eq_norm, ← pointwise_sub]
    refine (norm_pointwise_le _).trans_lt ?_
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun s => ?_)
      (half_lt_self hε)
    -- `T(s) - S(s) = ∑ᵢ ρᵢ(s) (T(s) - T(sᵢ))`
    have hsum : ∑ i : t, ρ i s = 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ s)
    have hdecomp : (T - S) s = ∑ i : t, ((ρ i s : ℝ) : ℂ) • (T s - T i) := by
      simp only [ContinuousMap.sub_apply, S, ContinuousMap.coe_sum, Finset.sum_apply, scaledConst,
        ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
    rw [hdecomp]
    calc ‖∑ i : t, ((ρ i s : ℝ) : ℂ) • (T s - T i)‖
        ≤ ∑ i : t, ‖((ρ i s : ℝ) : ℂ) • (T s - T i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, ρ i s * (ε / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i s)]
          by_cases h0 : ρ i s = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg i s)
            have hs : s ∈ Metric.ball (i : I) δ := hρ i (subset_tsupport _ h0)
            rw [← dist_eq_norm]
            exact (hT' (Metric.mem_ball.mp hs)).le
      _ = ε / 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Families of graded ⋆-homomorphisms -/

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- A family `(φ_s)_{s ∈ I}` of graded ⋆-homomorphisms `C → 𝒦_A(H)` such that `s ↦ φ_s(f)` is
norm-continuous for each `f` (a *fixed-carrier homotopy*, vault `homotopy_gives_concordance`). -/
structure HomFamily (C : Type*) [NonUnitalCStarAlgebra C] [Grading C] (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
    [GradedHilbertModule A H] where
  /-- The family `s ↦ φ_s`. -/
  toFun : I → C →⋆ᵍ 𝒦[A](H)
  continuous_apply : ∀ f, Continuous fun s => (toFun s f : 𝓛[A](H))

namespace HomFamily

/-- The continuous family `s ↦ φ_s(f) ∈ 𝓛_A(H)`. -/
def opFamily (φ : HomFamily C A H) (f : C) : C(I, 𝓛[A](H)) :=
  ⟨fun s => (φ.toFun s f : 𝓛[A](H)), φ.continuous_apply f⟩

/-- The constant family `φ_s = φ`. -/
def const (φ : C →⋆ᵍ 𝒦[A](H)) : HomFamily C A H := ⟨fun _ => φ, fun _ => continuous_const⟩

/-- Vault `continuous_families_of_compacts`, part 2 / `homotopy_gives_concordance`: the graded
⋆-homomorphism `Φ : C → 𝒦_{C(I,A)}(C(I, H))`, `Φ(f) = M_{s ↦ φ_s(f)}`. -/
def toHom (φ : HomFamily C A H) : C →⋆ᵍ 𝒦[C(I, A)](C(I, H)) where
  toFun f := ⟨pointwise (φ.opFamily f), pointwise_mem_compacts _ fun s => (φ.toFun s f).2⟩
  map_smul' c f := Subtype.ext <| by
    ext ξ s; simp [opFamily, map_smul]
  map_zero' := Subtype.ext <| by
    ext ξ s; simp [opFamily]
  map_add' f g := Subtype.ext <| by
    ext ξ s; simp [opFamily]
  map_mul' f g := Subtype.ext <| by
    ext ξ s; simp [opFamily]
  map_star' f := Subtype.ext <| by
    ext ξ s; simp [opFamily, map_star]; rfl
  map_grading' f := Subtype.ext <| by
    ext ξ s; simp [opFamily]; rfl

@[simp] lemma toHom_apply_apply (φ : HomFamily C A H) (f : C) (ξ : C(I, H)) (s : I) :
    ((φ.toHom f : 𝓛[C(I, A)](C(I, H))) ξ) s = (φ.toFun s f : 𝓛[A](H)) (ξ s) := rfl

end HomFamily

end Module

end IndexTheory.KTheory

end
