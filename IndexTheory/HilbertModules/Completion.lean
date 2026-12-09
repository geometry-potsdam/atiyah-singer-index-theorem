/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Continuity
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-!
# The completion of an inner-product module

Vault: `lance_completion_of_inner_product_modules` (Lance, p. 4).

For an inner-product `A`-module `M` (a `CStarModule Aᵐᵒᵖ M` that need not be complete),
`HilbertCompletion A M` is its completion, a Hilbert `A`-module: the right action and the inner
product are extended by continuity. If `M` is graded, so is the completion.

* `HilbertCompletion.toCompl : M →L[ℂ] HilbertCompletion A M`, with dense range, isometric,
  `A`-linear, inner-product and grading preserving.
* `HilbertCompletion.induction_on`: closed properties are checked on `M`.
* `HilbertCompletion.extend T`: the extension of a bounded linear map `T : M → G` into a Banach
  space.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite UniformSpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

/-- The completion of an inner-product `A`-module `M`, a Hilbert `A`-module. (The coefficient
algebra `A` is recorded in the type so that the instances can find it.) -/
@[nolint unusedArguments]
def HilbertCompletion (_A : Type*) (M : Type*) [UniformSpace M] : Type _ := Completion M

namespace HilbertCompletion

/-- The right action is bounded, `‖x a‖ ≤ ‖x‖ ‖a‖`, hence uniformly continuous. -/
lemma uniformContinuousConstSMul : UniformContinuousConstSMul Aᵐᵒᵖ M where
  uniformContinuous_const_smul b := by
    induction b using MulOpposite.rec' with | _ b => ?_
    let f : M →+ M :=
      { toFun := fun q => q <• b
        map_zero' := zero_smul_op (A := A) b
        map_add' := fun q q' => smul_op_add q q' b }
    exact AddMonoidHomClass.uniformContinuous_of_bound f ‖b‖ fun q => by
      rw [mul_comm]; exact norm_smul_op_le (A := A) q b

attribute [local instance] uniformContinuousConstSMul

instance : NormedAddCommGroup (HilbertCompletion A M) :=
  inferInstanceAs (NormedAddCommGroup (Completion M))
instance : NormedSpace ℂ (HilbertCompletion A M) :=
  inferInstanceAs (NormedSpace ℂ (Completion M))
instance : CompleteSpace (HilbertCompletion A M) :=
  inferInstanceAs (CompleteSpace (Completion M))

/-- The right `A`-action, extended by continuity. -/
instance : SMul Aᵐᵒᵖ (HilbertCompletion A M) :=
  inferInstanceAs (SMul Aᵐᵒᵖ (Completion M))

/-- The `A`-valued inner product, extended by continuity. -/
instance : Inner Aᵐᵒᵖ (HilbertCompletion A M) :=
  inferInstanceAs (Inner Aᵐᵒᵖ (Completion M))

instance : UniformContinuousConstSMul Aᵐᵒᵖ (HilbertCompletion A M) :=
  inferInstanceAs (UniformContinuousConstSMul Aᵐᵒᵖ (Completion M))

variable (A) in
/-- The inclusion `M → HilbertCompletion A M`. -/
def toCompl : M →L[ℂ] HilbertCompletion A M := Completion.toComplL

lemma denseRange_toCompl : DenseRange (toCompl A : M →L[ℂ] HilbertCompletion A M) :=
  Completion.denseRange_coe

lemma isUniformInducing_toCompl :
    IsUniformInducing (toCompl A : M →L[ℂ] HilbertCompletion A M) :=
  Completion.isUniformInducing_coe _

@[simp] lemma norm_toCompl (x : M) : ‖toCompl A x‖ = ‖x‖ := Completion.norm_coe x

lemma toCompl_smul_op (x : M) (a : A) : toCompl A (x <• a) = toCompl A x <• a :=
  Completion.coe_smul (MulOpposite.op a) x

lemma inner_toCompl (x y : M) :
    inner Aᵐᵒᵖ (toCompl A x) (toCompl A y) = inner Aᵐᵒᵖ x y :=
  (Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend_eq
    (CStarModule.continuous_inner : Continuous fun x : M × M => inner Aᵐᵒᵖ x.1 x.2) (x, y)

/-- The extended inner product is jointly continuous. -/
lemma continuous_inner : Continuous fun x : HilbertCompletion A M × HilbertCompletion A M =>
    inner Aᵐᵒᵖ x.1 x.2 := by
  let inner' : M →+ M →+ Aᵐᵒᵖ :=
    { toFun := fun x =>
        { toFun := fun y => inner Aᵐᵒᵖ x y
          map_zero' := CStarModule.inner_zero_right (A := Aᵐᵒᵖ) (E := M)
          map_add' := fun _ _ => CStarModule.inner_add_right (A := Aᵐᵒᵖ) (E := M) }
      map_zero' := by ext y; exact CStarModule.inner_zero_left (A := Aᵐᵒᵖ) (E := M)
      map_add' := fun x y => by
        ext z
        change inner Aᵐᵒᵖ (x + y) z = inner Aᵐᵒᵖ x z + inner Aᵐᵒᵖ y z
        exact CStarModule.inner_add_left (A := Aᵐᵒᵖ) (E := M) }
  have : Continuous fun p : M × M => inner' p.1 p.2 := CStarModule.continuous_inner
  change Continuous (Function.uncurry (inner Aᵐᵒᵖ : Completion M → _ → Aᵐᵒᵖ))
  rw [Completion.toInner, Inner.inner, Function.uncurry_curry _]
  change Continuous (((Completion.isDenseInducing_toCompl M).prodMap
    (Completion.isDenseInducing_toCompl M)).extend fun p : M × M => inner' p.1 p.2)
  exact (Completion.isDenseInducing_toCompl _).extend_Z_bilin
    (Completion.isDenseInducing_toCompl _) this

lemma continuous_inner' {α : Type*} [TopologicalSpace α] {f g : α → HilbertCompletion A M}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => inner Aᵐᵒᵖ (f a) (g a) :=
  continuous_inner.comp (hf.prodMk hg)

lemma continuous_smul_op' (a : A) : Continuous fun u : HilbertCompletion A M => u <• a :=
  continuous_const_smul (MulOpposite.op a)

/-- Induction principle for the completion: a closed property holding on `M` holds everywhere. -/
@[elab_as_elim]
lemma induction_on {P : HilbertCompletion A M → Prop} (u : HilbertCompletion A M)
    (hP : IsClosed {u | P u}) (h : ∀ x, P (toCompl A x)) : P u :=
  Completion.induction_on u hP h

@[elab_as_elim]
lemma induction_on₂ {P : HilbertCompletion A M → HilbertCompletion A M → Prop}
    (u v : HilbertCompletion A M)
    (hP : IsClosed {x : HilbertCompletion A M × HilbertCompletion A M | P x.1 x.2})
    (h : ∀ x y, P (toCompl A x) (toCompl A y)) : P u v :=
  Completion.induction_on₂ u v hP h

lemma norm_eq_sqrt_norm_inner (u : HilbertCompletion A M) : ‖u‖ = √‖inner Aᵐᵒᵖ u u‖ := by
  induction u using induction_on with
  | hP =>
      exact isClosed_eq continuous_norm
          (continuous_inner' continuous_id continuous_id).norm.sqrt
  | h x => rw [norm_toCompl, inner_toCompl, CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ)]

/-- Lance (vault `lance_completion_of_inner_product_modules`): the completion of an
inner-product module is a Hilbert module. Every axiom is reduced, by density and continuity, to
the corresponding axiom on `M`. -/
instance instCStarModule : CStarModule Aᵐᵒᵖ (HilbertCompletion A M) where
  inner_add_right {u v w} := by
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq (continuous_inner' continuous_fst
            (continuous_snd.add continuous_const)) ((continuous_inner' continuous_fst
              continuous_snd).add (continuous_inner' continuous_fst continuous_const))
    | h p q => ?_
    induction w using induction_on with
    | hP =>
      exact isClosed_eq (continuous_inner' continuous_const
            (continuous_const.add continuous_id)) ((continuous_inner' continuous_const
              continuous_const).add (continuous_inner' continuous_const continuous_id))
    | h r => ?_
    rw [← map_add, inner_toCompl, inner_toCompl, inner_toCompl, CStarModule.inner_add_right]
  inner_self_nonneg {u} := by
    induction u using induction_on with
    | hP =>
      exact isClosed_le continuous_const (continuous_inner' continuous_id continuous_id)
    | h q => rw [inner_toCompl]; exact CStarModule.inner_self_nonneg
  inner_self {u} := by
    constructor
    · intro h
      have := norm_eq_sqrt_norm_inner u
      rw [h, norm_zero, Real.sqrt_zero] at this
      exact norm_eq_zero.mp this
    · rintro rfl
      rw [← map_zero (toCompl A), inner_toCompl, CStarModule.inner_zero_left]
  inner_op_smul_right {b u v} := by
    induction b using MulOpposite.rec' with | _ b => ?_
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq (continuous_inner' continuous_fst
            ((continuous_smul_op' b).comp continuous_snd))
            ((continuous_inner' continuous_fst continuous_snd).const_mul _)
    | h p q => ?_
    rw [← toCompl_smul_op, inner_toCompl, inner_toCompl]
    exact CStarModule.inner_op_smul_right
  inner_smul_right_complex {c u v} := by
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq (continuous_inner' continuous_fst
            (continuous_snd.const_smul c)) ((continuous_inner' continuous_fst
              continuous_snd).const_smul c)
    | h p q => ?_
    rw [← map_smul, inner_toCompl, inner_toCompl, CStarModule.inner_smul_right_complex]
  star_inner u v := by
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq (continuous_inner' continuous_fst continuous_snd).star
            (continuous_inner' continuous_snd continuous_fst)
    | h p q => rw [inner_toCompl, inner_toCompl, CStarModule.star_inner]
  norm_eq_sqrt_norm_inner_self := norm_eq_sqrt_norm_inner

@[simp] lemma hinner_toCompl (x y : M) : ⟪toCompl A x, toCompl A y⟫_[A] = ⟪x, y⟫_[A] :=
  congrArg unop (inner_toCompl x y)

/-! ### Extending bounded maps -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

variable (A) in
/-- The extension of a bounded linear map `M → G` into a Banach space to the completion. -/
def extend (T : M →L[ℂ] G) : HilbertCompletion A M →L[ℂ] G := T.extend (toCompl A)

@[simp] lemma extend_toCompl (T : M →L[ℂ] G) (x : M) : extend A T (toCompl A x) = T x :=
  ContinuousLinearMap.extend_eq _ denseRange_toCompl isUniformInducing_toCompl x

/-! ### The grading -/

variable [Grading A] [GradedHilbertModule A M]

variable (A M) in
/-- The grading operator of `M`, extended to the completion. -/
def gradingCLM : HilbertCompletion A M →L[ℂ] HilbertCompletion A M :=
  extend A ((toCompl A).comp ⟨gradingOp A, continuous_gradingOp⟩)

@[simp] lemma gradingCLM_toCompl (x : M) :
    gradingCLM A M (toCompl A x) = toCompl A (gradingOp A x) :=
  extend_toCompl _ x

/-- The completion of a graded inner-product module is a graded Hilbert module. -/
instance instGradedHilbertModule : GradedHilbertModule A (HilbertCompletion A M) where
  gradingOp := (gradingCLM A M).toLinearMap
  gradingOp_gradingOp u := by
    change gradingCLM A M (gradingCLM A M u) = u
    induction u using induction_on with
    | hP =>
      exact isClosed_eq ((gradingCLM A M).continuous.comp (gradingCLM A M).continuous)
        continuous_id
    | h x => rw [gradingCLM_toCompl, gradingCLM_toCompl, GradedHilbertModule.gradingOp_gradingOp]
  gradingOp_smul_op u a := by
    change gradingCLM A M (u <• a) = gradingCLM A M u <• grading a
    induction u using induction_on with
    | hP =>
      exact isClosed_eq ((gradingCLM A M).continuous.comp (continuous_smul_op' a))
        ((continuous_smul_op' (grading a)).comp (gradingCLM A M).continuous)
    | h x =>
      rw [← toCompl_smul_op, gradingCLM_toCompl, gradingCLM_toCompl,
        GradedHilbertModule.gradingOp_smul_op, toCompl_smul_op]
  hinner_gradingOp u v := by
    change ⟪gradingCLM A M u, gradingCLM A M v⟫_[A] = grading ⟪u, v⟫_[A]
    induction u, v using induction_on₂ with
    | hP =>
      exact isClosed_eq
        (((gradingCLM A M).continuous.comp continuous_fst).hinner
          ((gradingCLM A M).continuous.comp continuous_snd))
        (continuous_grading.comp (continuous_fst.hinner continuous_snd))
    | h x y =>
      rw [gradingCLM_toCompl, gradingCLM_toCompl, hinner_toCompl, hinner_toCompl,
        GradedHilbertModule.hinner_gradingOp]

@[simp] lemma gradingOp_toCompl (x : M) :
    gradingOp A (toCompl A x) = toCompl A (gradingOp A x) := gradingCLM_toCompl x

end HilbertCompletion

end IndexTheory.HilbertModules

end
