/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Conj
public import IndexTheory.HilbertModules.Basic

@[expose] public section

/-!
# Real graded Hilbert modules

Vault: `definitions/graded_hilbert_module.md` (Real version).

A **Real structure** on a graded Hilbert `A`-module `E`, for a Real graded C⋆-algebra `A`, is a
conjugate-linear map `τ_E : E → E` with

`τ_E ∘ τ_E = id`, `τ_E (e a) = τ_E(e) τ_A(a)`, `⟨τ_E e, τ_E f⟩ = τ_A ⟨e, f⟩`, `τ_E γ_E = γ_E τ_E`.

## Encoding: the conjugate module

As for algebras (`RealStructure`), `τ_E` is encoded through the conjugate. For a Real `A`, the
conjugate `Ē = Conj E` is a graded Hilbert **`A`-module** (`instCStarModuleConj`,
`instGradedHilbertModuleConj`): the same additive group, norm and grading, with

`c • x = c̄ x`, `x •' a = x τ_A(a)`, `⟨x, y⟩' = τ_A ⟨x, y⟩`.

(Positivity of `⟨x, x⟩'` is `realConj_nonneg`.) The axioms above say exactly that `τ_E` is an
even unitary `E → Ē` in the plain sense, so a Real structure is an `EvenUnitary A E (Conj E)` of
order two (`RealHilbertModule.conjOp`). Plain constructions of even unitaries (lifts out of
interior tensor products, direct sums of unitaries, …) therefore apply to `τ_E`.

## Main definitions

* `RealHilbertModule A E`, its underlying conjugate-linear map `realOp : E →ₗ⋆[ℂ] E`, and the
  constructor `RealHilbertModule.ofRealOp` from the four axioms.
* Examples (vault `graded_hilbert_module`, items 1–4): `A` itself with `τ_A`, the zero module,
  direct sums `τ_E ⊕ τ_F`, and the opposite module (`RealHilbertModule.opposite`, the same
  Real structure).
* `hinner_realOp_left`: `⟨τ u, v⟩ = τ_A ⟨u, τ v⟩`.
-/

open scoped RightActions ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj MulOpposite

universe v

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

/-- `τ_A` preserves positivity. -/
lemma realConj_nonneg {a : A} (ha : 0 ≤ a) : 0 ≤ realConj a := by
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [realConj_mul, realConj_star]
    exact AddSubmonoid.subset_closure ⟨realConj s, rfl⟩
  | zero => rw [realConj_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [realConj_add]; exact add_mem hx hy

/-! ### The conjugate module -/

section ConjModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- The right action of `A` on `Ē`: `x •' a = x τ_A(a)`. -/
instance instSMulConj : SMul Aᵐᵒᵖ (Conj E) :=
  ⟨fun a x => toConj (ofConj x <• realConj (unop a))⟩

@[simp] lemma ofConj_smul_op (x : Conj E) (a : A) : ofConj (x <• a) = ofConj x <• realConj a :=
  rfl

/-- The conjugate `Ē` of a Hilbert `A`-module is a Hilbert `A`-module, with
`⟨x, y⟩' = τ_A ⟨x, y⟩`. -/
instance instCStarModuleConj : CStarModule Aᵐᵒᵖ (Conj E) where
  inner x y := op (realConj ⟪ofConj x, ofConj y⟫_[A])
  inner_add_right {x y z} := by
    change op (realConj ⟪ofConj x, ofConj y + ofConj z⟫_[A]) = _
    rw [hinner_add_right, realConj_add, op_add]
  inner_self_nonneg {x} := by
    change (0 : A) ≤ realConj ⟪ofConj x, ofConj x⟫_[A]
    exact realConj_nonneg (CStarModule.inner_self_nonneg (A := Aᵐᵒᵖ) (x := ofConj x))
  inner_self {x} := by
    change op (realConj ⟪ofConj x, ofConj x⟫_[A]) = 0 ↔ ofConj x = 0
    rw [op_eq_zero_iff, ← realConj_zero, realConj_involutive.injective.eq_iff, hinner,
      unop_eq_zero_iff, CStarModule.inner_self]
  inner_op_smul_right {a x y} := by
    induction a using MulOpposite.rec' with | _ a => ?_
    change op (realConj ⟪ofConj x, ofConj y <• realConj a⟫_[A]) =
      op a * op (realConj ⟪ofConj x, ofConj y⟫_[A])
    rw [hinner_smul_op_right, realConj_mul, realConj_realConj, ← op_mul]
  inner_smul_right_complex {z x y} := by
    change op (realConj ⟪ofConj x, conj z • ofConj y⟫_[A]) =
      z • op (realConj ⟪ofConj x, ofConj y⟫_[A])
    rw [hinner_smul_right, realConj_smul, Complex.conj_conj, op_smul]
  star_inner x y := by
    change star (op (realConj ⟪ofConj x, ofConj y⟫_[A])) = op (realConj ⟪ofConj y, ofConj x⟫_[A])
    rw [← op_star, ← realConj_star, star_hinner]
  norm_eq_sqrt_norm_inner_self x := by
    change ‖ofConj x‖ = √‖op (realConj ⟪ofConj x, ofConj x⟫_[A])‖
    rw [norm_op, norm_realConj, ← norm_eq_sqrt_norm_hinner (A := A)]

@[simp] lemma hinner_conj (x y : Conj E) :
    ⟪x, y⟫_[A] = realConj ⟪ofConj x, ofConj y⟫_[A] := rfl

variable [GradedHilbertModule A E]

/-- The conjugate `Ē` of a graded Hilbert `A`-module is graded by `γ_E`. -/
instance instGradedHilbertModuleConj : GradedHilbertModule A (Conj E) where
  gradingOp :=
    { toFun := fun x => toConj (gradingOp (A := A) (ofConj x))
      map_add' := fun x y => congrArg toConj (map_add (gradingOp (A := A)) (ofConj x) (ofConj y))
      map_smul' := fun c x => congrArg toConj ((gradingOp (A := A)).map_smul (conj c) (ofConj x)) }
  gradingOp_gradingOp x := GradedHilbertModule.gradingOp_gradingOp (A := A) (ofConj x)
  gradingOp_smul_op x a := by
    change toConj (gradingOp (A := A) (ofConj x <• realConj a)) =
      toConj (gradingOp (A := A) (ofConj x) <• realConj (grading a))
    rw [GradedHilbertModule.gradingOp_smul_op, realConj_grading]
  hinner_gradingOp x y := by
    change realConj ⟪gradingOp (A := A) (ofConj x), gradingOp (A := A) (ofConj y)⟫_[A] =
      grading (realConj ⟪ofConj x, ofConj y⟫_[A])
    rw [GradedHilbertModule.hinner_gradingOp, realConj_grading]

@[simp] lemma ofConj_gradingOp (x : Conj E) :
    ofConj (gradingOp (A := A) x) = gradingOp (A := A) (ofConj x) := rfl

end ConjModule

/-! ### Real structures on graded Hilbert modules -/

/-- A **Real structure** on a graded Hilbert `A`-module `E` (vault `graded_hilbert_module`, Real
version): an even unitary `τ_E : E → Ē` with `τ̄_E τ_E = id`. -/
class RealHilbertModule (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [RealStructure A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [GradedHilbertModule A E] where
  /-- The Real structure `τ_E`, as an even unitary into the conjugate module. -/
  conjOp : EvenUnitary A E (Conj E)
  conjOp_conjOp : ∀ e, ofConj (conjOp (ofConj (conjOp e))) = e

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E]

/-- Build a Real structure from a conjugate-linear `τ_E` satisfying the four axioms of the vault
definition. -/
@[instance_reducible]
def RealHilbertModule.ofRealOp (τ : E →ₗ⋆[ℂ] E) (h1 : ∀ e, τ (τ e) = e)
    (h2 : ∀ (e : E) (a : A), τ (e <• a) = τ e <• realConj a)
    (h3 : ∀ e f : E, ⟪τ e, τ f⟫_[A] = realConj ⟪e, f⟫_[A])
    (h4 : ∀ e, τ (gradingOp (A := A) e) = gradingOp (A := A) (τ e)) : RealHilbertModule A E where
  conjOp :=
    { toLinearMap :=
        { toFun := fun e => toConj (τ e)
          map_add' := fun x y => congrArg toConj (τ.map_add x y)
          map_smul' := fun c x => congrArg toConj (τ.map_smulₛₗ c x) }
      map_smul_op' := fun e a => congrArg toConj (h2 e a)
      hinner_map' := fun e f => by
        change realConj ⟪τ e, τ f⟫_[A] = _
        rw [h3, realConj_realConj]
      surjective' := fun y => ⟨τ (ofConj y), congrArg toConj (h1 _)⟩
      map_gradingOp' := fun e => congrArg toConj (h4 e) }
  conjOp_conjOp := h1

variable [RealHilbertModule A E]

/-- The Real structure `τ_E : E → E` as a conjugate-linear map. -/
def realOp : E →ₗ⋆[ℂ] E where
  toFun e := ofConj (RealHilbertModule.conjOp (A := A) e)
  map_add' x y := congrArg ofConj ((RealHilbertModule.conjOp (A := A)).toLinearMap.map_add x y)
  map_smul' c x := congrArg ofConj ((RealHilbertModule.conjOp (A := A)).toLinearMap.map_smul c x)

lemma ofConj_conjOp (e : E) : ofConj (RealHilbertModule.conjOp (A := A) e) = realOp (A := A) e :=
  rfl

@[simp] lemma RealHilbertModule.realOp_realOp (e : E) : realOp (A := A) (realOp (A := A) e) = e :=
  RealHilbertModule.conjOp_conjOp e

lemma RealHilbertModule.realOp_smul_op (e : E) (a : A) :
    realOp (A := A) (e <• a) = realOp (A := A) e <• realConj a :=
  congrArg ofConj ((RealHilbertModule.conjOp (A := A)).map_smul_op' e a)

lemma RealHilbertModule.hinner_realOp (e f : E) :
    ⟪realOp (A := A) e, realOp (A := A) f⟫_[A] = realConj ⟪e, f⟫_[A] := by
  have h := (RealHilbertModule.conjOp (A := A)).hinner_map e f
  change realConj ⟪realOp (A := A) e, realOp (A := A) f⟫_[A] = _ at h
  rw [← h, realConj_realConj]

lemma RealHilbertModule.realOp_gradingOp (e : E) :
    realOp (A := A) (gradingOp (A := A) e) = gradingOp (A := A) (realOp (A := A) e) :=
  congrArg ofConj ((RealHilbertModule.conjOp (A := A)).map_gradingOp' e)

lemma realOp_involutive : Function.Involutive (realOp (A := A) (E := E)) :=
  RealHilbertModule.realOp_realOp

/-- `⟨τ u, v⟩ = τ_A ⟨u, τ v⟩`. -/
lemma hinner_realOp_left (u v : E) :
    ⟪realOp (A := A) u, v⟫_[A] = realConj ⟪u, realOp (A := A) v⟫_[A] := by
  conv_lhs => rw [← RealHilbertModule.realOp_realOp (A := A) v]
  exact RealHilbertModule.hinner_realOp _ _

/-- `⟨u, τ v⟩ = τ_A ⟨τ u, v⟩`. -/
lemma hinner_realOp_right (u v : E) :
    ⟪u, realOp (A := A) v⟫_[A] = realConj ⟪realOp (A := A) u, v⟫_[A] := by
  rw [hinner_realOp_left, realConj_realConj]

/-- `τ_E` is isometric. -/
@[simp] lemma norm_realOp (e : E) : ‖realOp (A := A) e‖ = ‖e‖ := by
  rw [norm_eq_sqrt_norm_hinner (A := A), RealHilbertModule.hinner_realOp, norm_realConj,
    ← norm_eq_sqrt_norm_hinner (A := A)]

lemma continuous_realOp : Continuous (realOp (A := A) (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (realOp (A := A) (E := E)) 1 fun e => by
    rw [one_mul, norm_realOp]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F] [RealHilbertModule A F]

/-- An even unitary between Real modules is **Real** if it commutes with the Real structures
(vault `graded_hilbert_module`, Real version). -/
def _root_.IndexTheory.HilbertModules.EvenUnitary.IsReal (U : EvenUnitary A E F) : Prop :=
  ∀ e, U (realOp (A := A) e) = realOp (A := A) (U e)

end Basic

/-! ### Examples: `A` itself, the zero module, direct sums, opposite modules -/

section Examples

variable (A) in
/-- `A` as a Real graded Hilbert `A`-module, with `τ = τ_A` (vault `graded_hilbert_module`,
item 1). -/
instance instRealHilbertModuleSelf : RealHilbertModule A A :=
  RealHilbertModule.ofRealOp (realConjₛₗ A) realConj_realConj
    (fun e a => realConj_mul e (op a).unop)
    (fun e f => by
      change star (realConj e) * realConj f = realConj (star e * f)
      rw [realConj_mul, realConj_star])
    realConj_grading

@[simp] lemma realOp_self (a : A) : realOp (A := A) a = realConj a := rfl

variable (A) in
/-- The zero module (vault `graded_hilbert_module`, item 2). -/
instance instRealHilbertModulePUnit : RealHilbertModule A PUnit.{v + 1} :=
  RealHilbertModule.ofRealOp 0 (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => by
      change unop (0 : Aᵐᵒᵖ) = realConj (unop (0 : Aᵐᵒᵖ))
      simp only [unop_zero, realConj_zero])
    (fun _ => rfl)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F] [RealHilbertModule A F]

/-- The block-diagonal conjugate-linear map `S ⊕ T` on `E ⊕ F`. -/
def DirectSum.prodMapₛₗ (S : E →ₗ⋆[ℂ] E) (T : F →ₗ⋆[ℂ] F) : (E ⊕[A] F) →ₗ⋆[ℂ] (E ⊕[A] F) where
  toFun x := (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S x.1, T x.2)
  map_add' x y := (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
    (Prod.ext (S.map_add x.1 y.1) (T.map_add x.2 y.2))
  map_smul' c x := (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
    (Prod.ext (S.map_smulₛₗ c x.1) (T.map_smulₛₗ c x.2))

@[simp] lemma DirectSum.prodMapₛₗ_apply (S : E →ₗ⋆[ℂ] E) (T : F →ₗ⋆[ℂ] F) (x : E ⊕[A] F) :
    DirectSum.prodMapₛₗ S T x = (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S x.1, T x.2) := rfl

/-- The direct sum `E ⊕ F` with `τ = τ_E ⊕ τ_F` (vault `graded_hilbert_module`, item 3). -/
instance instRealHilbertModuleDirectSum : RealHilbertModule A (E ⊕[A] F) :=
  RealHilbertModule.ofRealOp (DirectSum.prodMapₛₗ (realOp (A := A)) (realOp (A := A)))
    (fun x => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
      (Prod.ext (RealHilbertModule.realOp_realOp (A := A) x.1)
        (RealHilbertModule.realOp_realOp (A := A) x.2)))
    (fun x a => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
      (Prod.ext (RealHilbertModule.realOp_smul_op (A := A) x.1 a)
        (RealHilbertModule.realOp_smul_op (A := A) x.2 a)))
    (fun x y => by
      change unop (inner Aᵐᵒᵖ (realOp (A := A) x.1) (realOp (A := A) y.1) +
          inner Aᵐᵒᵖ (realOp (A := A) x.2) (realOp (A := A) y.2)) =
        realConj (unop (inner Aᵐᵒᵖ x.1 y.1 + inner Aᵐᵒᵖ x.2 y.2))
      simp only [unop_add, unop_inner, RealHilbertModule.hinner_realOp, realConj_add])
    (fun x => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
      (Prod.ext (RealHilbertModule.realOp_gradingOp (A := A) x.1)
        (RealHilbertModule.realOp_gradingOp (A := A) x.2)))

lemma realOp_directSum (x : E ⊕[A] F) :
    realOp (A := A) x =
      (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (realOp (A := A) x.1, realOp (A := A) x.2) :=
  rfl

variable (A E) in
/-- The opposite module `Eᵒᵖ` (grading `-γ_E`) carries the same Real structure (vault
`graded_hilbert_module`, item 4). Not an instance, like `GradedHilbertModule.opposite`. -/
@[instance_reducible]
def RealHilbertModule.opposite :
    letI := GradedHilbertModule.opposite A E
    RealHilbertModule A E :=
  let τ : E →ₗ⋆[ℂ] E := realOp (A := A)
  have h1 : ∀ e, τ (τ e) = e := RealHilbertModule.realOp_realOp (A := A)
  have h2 : ∀ (e : E) (a : A), τ (e <• a) = τ e <• realConj a :=
    RealHilbertModule.realOp_smul_op
  have h3 : ∀ e f : E, ⟪τ e, τ f⟫_[A] = realConj ⟪e, f⟫_[A] := RealHilbertModule.hinner_realOp
  have h4 : ∀ e, τ (-gradingOp (A := A) e) = -gradingOp (A := A) (τ e) := fun e => by
    simp only [τ, map_neg, RealHilbertModule.realOp_gradingOp]
  letI := GradedHilbertModule.opposite A E
  RealHilbertModule.ofRealOp τ h1 h2 h3 h4

end Examples

end IndexTheory.Real
