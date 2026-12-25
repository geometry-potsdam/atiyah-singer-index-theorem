/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import IndexTheory.KTheory.Cycles
public import IndexTheory.HilbertModules.HilbertSpaceTensor

@[expose] public section

/-!
# Complex Hilbert spaces as graded Hilbert `ℂ`-modules

Vault: `definitions/graded_hilbert_module.md` (item 5: graded Hilbert spaces; even unitaries),
`definitions/adjointable_and_compact_operators.md`.

This file is the bridge between Mathlib's complex Hilbert spaces (`InnerProductSpace ℂ E`, bounded
operators `E →L[ℂ] E` with `star = ContinuousLinearMap.adjoint`, `IsCompactOperator`, `Lp`) and the
project's graded Hilbert `ℂ`-modules (`CStarModule ℂᵐᵒᵖ`, `GradedHilbertModule ℂ`, `GHilb ℂ`,
`𝓛[ℂ](H)`, `𝒦[ℂ](H)`).

## Main definitions

* `HilbGrading E`: a grading of a Hilbert space, i.e. a linear isometric involution `γ`
  (equivalently a self-adjoint unitary with `γ² = 1`, see `HilbGrading.ofSelfAdjoint`,
  `HilbGrading.isSelfAdjoint_toCLM`, `HilbGrading.toCLM_mul_self`). `HilbGrading.trivial E` is
  `γ = id`.
* `ScalarHilb E γ` (with `γ` defaulting to the trivial grading): a type synonym of `E` carrying
  the same norm (definitionally), the same `InnerProductSpace ℂ` structure, the right action
  `x <• c = c • x`, the Hilbert `ℂ`-module structure `⟪x, y⟫_[ℂ] = inner ℂ x y`
  (`ScalarHilb.hinner_eq_inner`; both are conjugate-linear in the first variable) and the grading
  `γ` (`ScalarHilb.gradingOp_eq`).
* `GHilb.ofInner E γ : GHilb ℂ` (for `E : Type`).
* `ScalarHilb.toAdjointable : (E →L[ℂ] E) ≃⋆ₐ[ℂ] 𝓛[ℂ](ScalarHilb E γ)`, an isometry
  (`norm_toAdjointable`), sending `rankOne ℂ x y` to `θ ℂ x y`, compatible with the gradings
  (`grading_toAdjointable`: the grading of `𝓛` corresponds to conjugation by `γ`).
* `ScalarHilb.toAdjointable_mem_compacts_iff`: `toAdjointable T ∈ 𝒦[ℂ](ScalarHilb E γ) ↔
  IsCompactOperator T` (compact operators on a Hilbert space are norm limits of finite rank ones:
  project onto the span of a finite `ε`-net of `T (closedBall 0 1)`).
* `ScalarHilb.evenUnitary`, `ScalarHilb.evenIsometry`: even unitaries / isometries from linear
  isometries commuting with the gradings.
* Examples: `HilbGrading.ofSign s` on `EuclideanSpace ℂ ι` (`γ e_i = s i • e_i`),
  `HilbGrading.exterior n` (`γ e_I = (-1)^{|I|} e_I` on `EuclideanSpace ℂ (Finset (Fin n))`),
  the pointwise grading `HilbGrading.lp μ γ` on `Lp F 2 μ`, and the bundles `GHilb.ofSign`,
  `GHilb.exterior`, `GHilb.L2 n` (`L²(ℝⁿ)`, trivially graded), `GHilb.L2Sign n s`
  (`L²(ℝⁿ, EuclideanSpace ℂ ι)` with the pointwise sign grading), `GHilb.L2Exterior n`
  (`L²(ℝⁿ, Λ_n)`), all separable.

## Deviations

* A graded Hilbert space is presented by a Mathlib Hilbert space `E` plus a bundled grading
  `γ : HilbGrading E`; the graded Hilbert `ℂ`-module is the synonym `ScalarHilb E γ`, a type
  depending on `γ` (a type carries only one instance of each class).
* The grading is required to be a linear isometric involution (the vault's "self-adjoint unitary"),
  which is equivalent.
-/

open scoped RightActions ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

/-! ### Gradings of Hilbert spaces -/

/-- A **grading** of a complex Hilbert space `E`: a linear isometric involution `γ` (equivalently,
a self-adjoint unitary `γ` with `γ² = 1`). -/
structure HilbGrading (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The grading operator `γ` as a linear isometry. -/
  toLinearIsometry : E →ₗᵢ[ℂ] E
  involutive' : ∀ x, toLinearIsometry (toLinearIsometry x) = x

namespace HilbGrading

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

instance : CoeFun (HilbGrading E) (fun _ => E → E) := ⟨fun γ => γ.toLinearIsometry⟩

@[simp] lemma involutive (γ : HilbGrading E) (x : E) : γ (γ x) = x := γ.involutive' x

lemma inner_map_map (γ : HilbGrading E) (x y : E) : inner ℂ (γ x) (γ y) = inner ℂ x y :=
  γ.toLinearIsometry.inner_map_map x y

lemma norm_map (γ : HilbGrading E) (x : E) : ‖γ x‖ = ‖x‖ := γ.toLinearIsometry.norm_map x

/-- The grading operator as a bounded operator. -/
def toCLM (γ : HilbGrading E) : E →L[ℂ] E := γ.toLinearIsometry.toContinuousLinearMap

@[simp] lemma toCLM_apply (γ : HilbGrading E) (x : E) : γ.toCLM x = γ x := rfl

/-- The grading operator as a linear isometric equivalence (it is its own inverse). -/
def toLinearIsometryEquiv (γ : HilbGrading E) : E ≃ₗᵢ[ℂ] E where
  toFun := γ
  invFun := γ
  left_inv := γ.involutive
  right_inv := γ.involutive
  map_add' := γ.toLinearIsometry.map_add
  map_smul' := γ.toLinearIsometry.map_smul
  norm_map' := γ.norm_map

@[simp] lemma toLinearIsometryEquiv_apply (γ : HilbGrading E) (x : E) :
    γ.toLinearIsometryEquiv x = γ x := rfl

lemma toCLM_mul_self (γ : HilbGrading E) : γ.toCLM * γ.toCLM = 1 :=
  ContinuousLinearMap.ext fun x => γ.involutive x

/-- A grading operator is self-adjoint. -/
lemma isSelfAdjoint_toCLM [CompleteSpace E] (γ : HilbGrading E) : IsSelfAdjoint γ.toCLM := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff γ.toCLM γ.toCLM).2 fun x y => ?_).symm
  rw [toCLM_apply, toCLM_apply, ← γ.inner_map_map (γ x) y, γ.involutive]

/-- A linear involution with `‖γ x‖ ≤ ‖x‖` is a grading (it is then isometric). -/
def ofInvolution (T : E →ₗ[ℂ] E) (hT : ∀ x, T (T x) = x) (hn : ∀ x, ‖T x‖ ≤ ‖x‖) :
    HilbGrading E where
  toLinearIsometry :=
    { toLinearMap := T
      norm_map' := fun x => le_antisymm (hn x) (by
        calc ‖x‖ = ‖T (T x)‖ := by rw [hT]
          _ ≤ ‖T x‖ := hn _) }
  involutive' := hT

@[simp] lemma ofInvolution_apply (T : E →ₗ[ℂ] E) (hT) (hn) (x : E) :
    ofInvolution T hT hn x = T x := rfl

/-- A self-adjoint bounded operator `T` with `T² = 1` is a grading. -/
def ofSelfAdjoint [CompleteSpace E] (T : E →L[ℂ] E) (hsa : IsSelfAdjoint T) (hsq : T * T = 1) :
    HilbGrading E :=
  ofInvolution T (fun x => congrArg (fun S : E →L[ℂ] E => S x) hsq) fun x => by
    have h : inner ℂ (T x) (T x) = inner ℂ x x := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hsa.star_eq]
      exact congrArg (inner ℂ x) (congrArg (fun S : E →L[ℂ] E => S x) hsq)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h').le

@[simp] lemma ofSelfAdjoint_toCLM [CompleteSpace E] (T : E →L[ℂ] E) (hsa) (hsq) :
    (ofSelfAdjoint T hsa hsq).toCLM = T := rfl

variable (E) in
/-- The **trivial grading** `γ = id`. -/
def trivial : HilbGrading E := ⟨LinearIsometry.id, fun _ => rfl⟩

@[simp] lemma trivial_apply (x : E) : trivial E x = x := rfl

/-! #### Sign gradings of `EuclideanSpace ℂ ι` -/

/-- Multiplication by a sign `u ∈ {±1}` as a linear isometry of `ℂ`. -/
def signIso (u : ℤˣ) : ℂ ≃ₗᵢ[ℂ] ℂ := if u = 1 then LinearIsometryEquiv.refl ℂ ℂ else
  LinearIsometryEquiv.neg ℂ

lemma signIso_apply (u : ℤˣ) (z : ℂ) : signIso u z = ((u : ℤ) : ℂ) * z := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signIso]
  · simp [signIso]

lemma signIso_signIso (u : ℤˣ) (z : ℂ) : signIso u (signIso u z) = z := by
  rw [signIso_apply, signIso_apply, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- The **sign grading** `γ e_i = s(i) e_i` of `EuclideanSpace ℂ ι` for a sign function
`s : ι → ℤˣ`. -/
def ofSign {ι : Type*} [Fintype ι] (s : ι → ℤˣ) : HilbGrading (EuclideanSpace ℂ ι) where
  toLinearIsometry :=
    (LinearIsometryEquiv.piLpCongrRight 2 fun i => signIso (s i)).toLinearIsometry
  involutive' x := by
    ext i
    exact signIso_signIso (s i) (x i)

lemma ofSign_apply {ι : Type*} [Fintype ι] (s : ι → ℤˣ) (x : EuclideanSpace ℂ ι) (i : ι) :
    ofSign s x i = ((s i : ℤ) : ℂ) * x i :=
  signIso_apply (s i) (x i)

lemma ofSign_single {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) (i : ι) :
    ofSign s (EuclideanSpace.single i 1) = ((s i : ℤ) : ℂ) • EuclideanSpace.single i 1 := by
  ext j
  rw [ofSign_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h; rfl
  · simp [h]

/-- The grading `γ_Λ e_I = (-1)^{|I|} e_I` of `Λ_n = EuclideanSpace ℂ (Finset (Fin n))`
(DESIGN decision 4). -/
def exterior (n : ℕ) : HilbGrading (EuclideanSpace ℂ (Finset (Fin n))) :=
  ofSign fun I => (-1) ^ I.card

lemma exterior_apply (n : ℕ) (x : EuclideanSpace ℂ (Finset (Fin n))) (I : Finset (Fin n)) :
    exterior n x I = (-1) ^ I.card * x I := by
  rw [exterior, ofSign_apply]
  push_cast
  rfl

/-! #### Pointwise gradings of `L²` -/

section Lp

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The **pointwise grading** `(γ f)(a) = γ (f a)` of `L²(α, μ; F)` induced by a grading `γ`
of `F`. -/
def lp (μ : Measure α) (γ : HilbGrading F) : HilbGrading (Lp F 2 μ) :=
  ofInvolution ((γ.toCLM.compLpL 2 μ : Lp F 2 μ →L[ℂ] Lp F 2 μ) : Lp F 2 μ →ₗ[ℂ] Lp F 2 μ)
    (fun f => by
      apply Lp.ext
      filter_upwards [γ.toCLM.coeFn_compLpL (p := 2) (μ := μ) (γ.toCLM.compLpL 2 μ f),
        γ.toCLM.coeFn_compLpL (p := 2) (μ := μ) f] with a h1 h2
      change (γ.toCLM.compLpL 2 μ (γ.toCLM.compLpL 2 μ f)) a = f a
      rw [h1, h2, toCLM_apply, toCLM_apply, γ.involutive])
    (fun f => (γ.toCLM.norm_compLp_le f).trans
      (mul_le_of_le_one_left (norm_nonneg _) γ.toLinearIsometry.norm_toContinuousLinearMap_le))

lemma lp_coeFn (μ : Measure α) (γ : HilbGrading F) (f : Lp F 2 μ) :
    (lp μ γ f : α → F) =ᵐ[μ] fun a => γ (f a) :=
  γ.toCLM.coeFn_compLpL (p := 2) (μ := μ) f

/-- `L²(α, μ; F)` is separable when `μ` is separable and `F` is separable. -/
lemma separableSpace_lp_two (μ : Measure α) [IsSeparable μ]
    [TopologicalSpace.SeparableSpace F] : TopologicalSpace.SeparableSpace (Lp F 2 μ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

end Lp

end HilbGrading

/-! ### The graded Hilbert `ℂ`-module `ScalarHilb E γ` -/

/-- The Hilbert space `E` with grading `γ`, viewed as a graded Hilbert `ℂ`-module (a right Hilbert
`ℂ`-module, `CStarModule ℂᵐᵒᵖ`): a type synonym of `E`. The `ℂ`-valued inner product is Mathlib's
`inner ℂ x y` (conjugate-linear in the first variable, like the project's `⟪x, y⟫_[A]`), the
norm is the norm of `E`, and the right action is `x <• c = c • x`. -/
@[nolint unusedArguments]
def ScalarHilb (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (_γ : HilbGrading E := HilbGrading.trivial E) : Type _ := E

namespace ScalarHilb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {γ : HilbGrading E}

instance : NormedAddCommGroup (ScalarHilb E γ) := inferInstanceAs (NormedAddCommGroup E)

instance : InnerProductSpace ℂ (ScalarHilb E γ) := inferInstanceAs (InnerProductSpace ℂ E)

instance [CompleteSpace E] : CompleteSpace (ScalarHilb E γ) := inferInstanceAs (CompleteSpace E)

instance [TopologicalSpace.SeparableSpace E] : TopologicalSpace.SeparableSpace (ScalarHilb E γ) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace E)

variable (γ) in
/-- The identity `E ≃ ScalarHilb E γ` as a linear isometric equivalence. -/
def equiv : E ≃ₗᵢ[ℂ] ScalarHilb E γ := LinearIsometryEquiv.refl ℂ E

@[simp] lemma norm_equiv (x : E) : ‖equiv γ x‖ = ‖x‖ := rfl

/-- The right action `x <• c = c • x`. -/
instance : SMul ℂᵐᵒᵖ (ScalarHilb E γ) := ⟨fun c x => unop c • x⟩

lemma smul_op_def (x : ScalarHilb E γ) (c : ℂ) : x <• c = c • x := rfl

/-- The right Hilbert `ℂ`-module structure: `⟨x, y⟩ = op (inner ℂ x y)`. -/
instance instCStarModule : CStarModule ℂᵐᵒᵖ (ScalarHilb E γ) where
  inner x y := op (inner ℂ x y)
  inner_add_right {x y z} := by
    change op (inner ℂ x (y + z)) = op (inner ℂ x y) + op (inner ℂ x z)
    rw [_root_.inner_add_right, op_add]
  inner_self_nonneg {x} := by
    change (0 : ℂ) ≤ inner ℂ x x
    rw [← inner_self_ofReal_re, RCLike.ofReal_nonneg]
    exact inner_self_nonneg
  inner_self {x} := by
    change op (inner ℂ x x) = 0 ↔ x = 0
    rw [op_eq_zero_iff, inner_self_eq_zero]
  inner_smul_right {a x y} := by
    induction a using MulOpposite.rec' with | _ a => ?_
    change op (inner ℂ x (a • y)) = op a * op (inner ℂ x y)
    rw [_root_.inner_smul_right, ← op_mul, mul_comm]
  inner_smul_right_complex {z x y} := by
    change op (inner ℂ x (z • y)) = z • op (inner ℂ x y)
    rw [_root_.inner_smul_right, ← op_smul, smul_eq_mul]
  star_inner x y := by
    change star (op (inner ℂ x y)) = op (inner ℂ y x)
    exact congrArg op (inner_conj_symm (𝕜 := ℂ) y x)
  norm_eq_sqrt_norm_inner_self x := by
    rw [norm_op]
    simpa only [← inner_self_re_eq_norm] using norm_eq_sqrt_re_inner (𝕜 := ℂ) x

/-- The project's `ℂ`-valued inner product is Mathlib's: `⟪x, y⟫_[ℂ] = inner ℂ x y`
(both conjugate-linear in the first variable). -/
lemma hinner_eq_inner (x y : ScalarHilb E γ) : ⟪x, y⟫_[ℂ] = inner ℂ x y := rfl

lemma hinner_equiv (x y : E) : ⟪equiv γ x, equiv γ y⟫_[ℂ] = inner ℂ x y := rfl

/-- The grading `γ` as a graded Hilbert `ℂ`-module structure (`ℂ` trivially graded). -/
instance instGradedHilbertModule : GradedHilbertModule ℂ (ScalarHilb E γ) where
  gradingOp := (γ.toLinearIsometry.toLinearMap : E →ₗ[ℂ] E)
  gradingOp_gradingOp e := γ.involutive' e
  gradingOp_smul_op e a := γ.toLinearIsometry.map_smul a e
  hinner_gradingOp e f := γ.toLinearIsometry.inner_map_map e f

lemma gradingOp_eq (x : ScalarHilb E γ) : gradingOp (A := ℂ) x = γ (show E from x) := rfl

lemma isEvenElt_iff (x : ScalarHilb E γ) : IsEvenElt ℂ x ↔ γ (show E from x) = x := Iff.rfl

lemma isOddElt_iff (x : ScalarHilb E γ) : IsOddElt ℂ x ↔ γ (show E from x) = -x := Iff.rfl

/-! #### Even unitaries and isometries -/

section Unitaries

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] {γ' : HilbGrading E'}

/-- A unitary `U : E ≃ₗᵢ[ℂ] E'` with `U γ = γ' U` is an even unitary of graded Hilbert spaces. -/
def evenUnitary (U : E ≃ₗᵢ[ℂ] E') (hU : ∀ x, U (γ x) = γ' (U x)) :
    EvenUnitary ℂ (ScalarHilb E γ) (ScalarHilb E' γ') where
  toLinearMap := (U.toLinearEquiv.toLinearMap : E →ₗ[ℂ] E')
  map_smul_op' e a := U.map_smul a e
  hinner_map' e e' := U.inner_map_map e e'
  surjective' := U.surjective
  map_gradingOp' e := hU e

@[simp] lemma evenUnitary_apply (U : E ≃ₗᵢ[ℂ] E') (hU) (x : ScalarHilb E γ) :
    evenUnitary (γ := γ) (γ' := γ') U hU x = U (show E from x) := rfl

/-- A linear isometry `V : E →ₗᵢ[ℂ] E'` with `V γ = γ' V` is an even isometry. -/
def evenIsometry (V : E →ₗᵢ[ℂ] E') (hV : ∀ x, V (γ x) = γ' (V x)) :
    EvenIsometry ℂ (ScalarHilb E γ) (ScalarHilb E' γ') where
  toLinearMap := (V.toLinearMap : E →ₗ[ℂ] E')
  map_smul_op' e a := V.map_smul a e
  hinner_map' e e' := V.inner_map_map e e'
  map_gradingOp' e := hV e

@[simp] lemma evenIsometry_apply (V : E →ₗᵢ[ℂ] E') (hV) (x : ScalarHilb E γ) :
    evenIsometry (γ := γ) (γ' := γ') V hV x = V (show E from x) := rfl

end Unitaries

/-! #### Bounded operators -/

section Operators

variable [CompleteSpace E]

/-- A bounded operator on a Hilbert space is adjointable, with adjoint
`ContinuousLinearMap.adjoint T`. -/
def toAdjointableFun (T : E →L[ℂ] E) : 𝓛[ℂ](ScalarHilb E γ) :=
  ⟨T, ContinuousLinearMap.adjoint T, fun x y =>
    (ContinuousLinearMap.adjoint_inner_right T x y).symm⟩

variable (γ) in
/-- Bounded operators on `E` are the adjointable operators on `ScalarHilb E γ`, as a
⋆-algebra isomorphism (`star` on `E →L[ℂ] E` is the Hilbert space adjoint). -/
def toAdjointable : (E →L[ℂ] E) ≃⋆ₐ[ℂ] 𝓛[ℂ](ScalarHilb E γ) where
  toFun := toAdjointableFun
  invFun t := t.toCLM
  left_inv _ := ContinuousLinearMap.ext fun _ => rfl
  right_inv _ := Adjointable.ext fun _ => rfl
  map_mul' _ _ := Adjointable.ext fun _ => rfl
  map_add' _ _ := Adjointable.ext fun _ => rfl
  map_star' _ := Adjointable.ext fun _ => rfl
  map_smul' _ _ := Adjointable.ext fun _ => rfl

@[simp] lemma toAdjointable_apply (T : E →L[ℂ] E) (x : ScalarHilb E γ) :
    toAdjointable γ T x = T (show E from x) := rfl

lemma toAdjointable_adjoint (T : E →L[ℂ] E) (x : ScalarHilb E γ) :
    (toAdjointable γ T).adjoint x = ContinuousLinearMap.adjoint T (show E from x) := rfl

lemma toAdjointable_symm_apply (t : 𝓛[ℂ](ScalarHilb E γ)) (x : E) :
    (toAdjointable γ).symm t x = t x := rfl

lemma toCLM_toAdjointable (T : E →L[ℂ] E) :
    (toAdjointable γ T).toCLM = (T : ScalarHilb E γ →L[ℂ] ScalarHilb E γ) := rfl

/-- `toAdjointable` is isometric. -/
@[simp] lemma norm_toAdjointable (T : E →L[ℂ] E) : ‖toAdjointable γ T‖ = ‖T‖ := rfl

lemma isometry_toAdjointable : Isometry (toAdjointable γ : (E →L[ℂ] E) → 𝓛[ℂ](ScalarHilb E γ)) :=
  AddMonoidHomClass.isometry_of_norm (toAdjointable γ) norm_toAdjointable

/-- Rank-one operators correspond: `rankOne ℂ x y = θ_{x,y}`. -/
lemma toAdjointable_rankOne (x y : E) :
    toAdjointable γ (InnerProductSpace.rankOne ℂ x y) = θ ℂ (equiv γ x) (equiv γ y) :=
  Adjointable.ext fun _ => rfl

/-- The grading `T ↦ γ T γ` of `𝓛[ℂ](ScalarHilb E γ)` is conjugation by `γ`. -/
lemma grading_toAdjointable (T : E →L[ℂ] E) :
    grading (toAdjointable γ T) = toAdjointable γ (γ.toCLM * T * γ.toCLM) :=
  Adjointable.ext fun _ => rfl

/-! #### Compact operators -/

lemma isCompactOperator_θ (x y : ScalarHilb E γ) : IsCompactOperator (θ ℂ x y).toCLM := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ y : ScalarHilb E γ →L[ℂ] ℂ)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  convert h using 1
  funext z
  simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply]
  rfl

/-- Lance compacts are compact operators. -/
lemma isCompactOperator_of_mem_compacts {t : 𝓛[ℂ](ScalarHilb E γ)}
    (ht : t ∈ 𝒦[ℂ](ScalarHilb E γ)) : IsCompactOperator t.toCLM :=
  map_mem_of_mem_closure_span (s := Set.range fun p : ScalarHilb E γ × ScalarHilb E γ =>
      θ ℂ p.1 p.2)
    (p := compactOperator (RingHom.id ℂ) (ScalarHilb E γ) (ScalarHilb E γ))
    isClosed_setOfPred_isCompactOperator
    (Adjointable.toCLMₗ : 𝓛[ℂ](ScalarHilb E γ) →ₗ[ℂ] _) Adjointable.isometry_toCLM.continuous
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact isCompactOperator_θ x y) ht

/-- Compact operators on a Hilbert space are Lance compacts: `T` is the norm limit of `P T` for
orthogonal projections `P` onto the spans of finite `ε`-nets of `T (closedBall 0 1)`, and
`P = ∑ θ_{b_i, b_i}` for an orthonormal basis `(b_i)` of the range of `P`. -/
lemma toAdjointable_mem_compacts {T : E →L[ℂ] E} (hT : IsCompactOperator T) :
    toAdjointable γ T ∈ 𝒦[ℂ](ScalarHilb E γ) := by
  rw [mem_compacts_iff, ← SetLike.mem_coe, ← (isClosed_compactOperators (A := ℂ)
    (E := ScalarHilb E γ) (F := ScalarHilb E γ)).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    (hT.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t, htf, hcover⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε)
  let U : Submodule ℂ E := Submodule.span ℂ t
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ htf
  let b := stdOrthonormalBasis ℂ U
  let P : E →L[ℂ] E := U.starProjection
  have hP : toAdjointable γ P ∈ compactOperators ℂ (ScalarHilb E γ) (ScalarHilb E γ) := by
    have hPsum : P = ∑ i, InnerProductSpace.rankOne ℂ (b i : E) (b i : E) :=
      b.starProjection_eq_sum_rankOne
    rw [hPsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [toAdjointable_rankOne]
    exact θ_mem_compactOperators _ _
  refine ⟨toAdjointable γ (P * T), ?_, ?_⟩
  · rw [map_mul]
    exact comp_mem_compactOperators_right hP _
  · rw [dist_eq_norm, ← map_sub, norm_toAdjointable]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
      fun x hx => ?_) (half_lt_self hε)
    have hTx : T x ∈ T '' Metric.closedBall 0 1 :=
      ⟨x, by rw [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover hTx)
    have hyU : y ∈ U := Submodule.subset_span hy
    calc ‖(T - P * T) x‖ = dist (T x) (U.starProjection (T x)) := by
          rw [dist_eq_norm]; rfl
      _ = Metric.infDist (T x) U := U.dist_starProjection_eq_infDist _
      _ ≤ dist (T x) y := Metric.infDist_le_dist_of_mem hyU
      _ ≤ ε / 2 := (Metric.mem_ball.1 hxy).le

/-- **Compact operators.** A bounded operator `T` on a Hilbert space is in the Lance compacts
`𝒦[ℂ](ScalarHilb E γ)` iff it is a compact operator. -/
theorem toAdjointable_mem_compacts_iff (T : E →L[ℂ] E) :
    toAdjointable γ T ∈ 𝒦[ℂ](ScalarHilb E γ) ↔ IsCompactOperator T :=
  ⟨fun h => isCompactOperator_of_mem_compacts h, toAdjointable_mem_compacts⟩

/-- `t ∈ 𝒦[ℂ](ScalarHilb E γ)` iff `t` is a compact operator. -/
theorem mem_compacts_iff_isCompactOperator (t : 𝓛[ℂ](ScalarHilb E γ)) :
    t ∈ 𝒦[ℂ](ScalarHilb E γ) ↔ IsCompactOperator t.toCLM := by
  refine ⟨isCompactOperator_of_mem_compacts, fun h => ?_⟩
  rw [← (toAdjointable γ).apply_symm_apply t]
  exact toAdjointable_mem_compacts h

end Operators

end ScalarHilb

end IndexTheory.HilbertModules

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MeasureTheory

/-! ### Bundled graded Hilbert spaces -/

/-- A complex Hilbert space `E` with grading `γ` (trivial by default), bundled as a graded Hilbert
`ℂ`-module. -/
abbrev GHilb.ofInner (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (γ : HilbGrading E := HilbGrading.trivial E) : GHilb ℂ :=
  GHilb.of (ScalarHilb E γ)

/-- `EuclideanSpace ℂ ι` with the sign grading `γ e_i = s(i) e_i`. -/
abbrev GHilb.ofSign (ι : Type) [Fintype ι] (s : ι → ℤˣ) : GHilb ℂ :=
  GHilb.ofInner (EuclideanSpace ℂ ι) (HilbGrading.ofSign s)

/-- `Λ_n = EuclideanSpace ℂ (Finset (Fin n))` with `γ e_I = (-1)^{|I|} e_I`. -/
abbrev GHilb.exterior (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner (EuclideanSpace ℂ (Finset (Fin n))) (HilbGrading.exterior n)

/-- `L²(ℝⁿ) = Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin n)`, trivially graded. -/
abbrev GHilb.L2 (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- `L²(ℝⁿ, EuclideanSpace ℂ ι)` with the pointwise sign grading `(γ f)(x) = γ_s (f x)`. -/
abbrev GHilb.L2Sign (n : ℕ) {ι : Type} [Fintype ι] (s : ι → ℤˣ) : GHilb ℂ :=
  GHilb.ofInner (Lp (EuclideanSpace ℂ ι) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (HilbGrading.lp volume (HilbGrading.ofSign s))

/-- `ℋ_n = L²(ℝⁿ, Λ_n)` with the pointwise grading `γ_Λ`. -/
abbrev GHilb.L2Exterior (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner
    (Lp (EuclideanSpace ℂ (Finset (Fin n))) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (HilbGrading.lp volume (HilbGrading.exterior n))

instance (ι : Type) [Fintype ι] (s : ι → ℤˣ) :
    TopologicalSpace.SeparableSpace (GHilb.ofSign ι s) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ ι))

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.exterior n) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Finset (Fin n))))

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.L2 n) :=
  HilbGrading.separableSpace_lp_two (F := ℂ) _

instance (n : ℕ) {ι : Type} [Fintype ι] (s : ι → ℤˣ) :
    TopologicalSpace.SeparableSpace (GHilb.L2Sign n s) :=
  HilbGrading.separableSpace_lp_two (F := EuclideanSpace ℂ ι) _

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.L2Exterior n) :=
  HilbGrading.separableSpace_lp_two (F := EuclideanSpace ℂ (Finset (Fin n))) _

end IndexTheory.KTheory

end
