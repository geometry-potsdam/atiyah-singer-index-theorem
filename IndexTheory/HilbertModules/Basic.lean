/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.GradedAlgebra
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

@[expose] public section

/-!
# Hilbert C⋆-modules (Lance's conventions) and graded Hilbert modules

Vault: `definitions/lance_hilbert_module.md`, `propositions/lance_direct_sums.md`,
`definitions/graded_hilbert_module.md`.

## Conventions: right modules via `Aᵐᵒᵖ`

Lance's Hilbert `A`-modules are *right* `A`-modules with an `A`-valued inner product that is
`A`-linear in the second variable: `⟨x, y a⟩ = ⟨x, y⟩ a`, and `⟨a, b⟩ = a⋆ b` on `A` itself.
Mathlib's `CStarModule A E` is the mirror image (left action, `⟪x, a • y⟫ = a * ⟪x, y⟫`).
A right Hilbert `A`-module in Lance's sense is *exactly* a Mathlib `CStarModule Aᵐᵒᵖ E`:
the right action is `x <• a = op a • x` and Lance's inner product is `unop ⟪x, y⟫_{Aᵐᵒᵖ}`.
So throughout, a **Hilbert `A`-module** is a type `E` with

```
[NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
```

(`CStarModule` includes `‖x‖ = √‖⟨x,x⟩‖`, so `CompleteSpace E` is Lance's completeness).
The compatibilities `λ(xa) = (λx)a = x(λa)`, additivity and associativity of the right action,
which Lance builds into the definition, follow from the inner product axioms and
nondegeneracy; see `smul_op_add` and `smul_op_smul_complex` below.

As in Mathlib, a C⋆-algebra used as coefficients carries `[PartialOrder A] [StarOrderedRing A]`
(for C⋆-algebras this order is the canonical one).
-/

open scoped RightActions

set_option linter.unusedSectionVars false

universe v

namespace IndexTheory.HilbertModules

open CStarModule MulOpposite

/-- Lance's `A`-valued inner product `⟨x, y⟩ ∈ A` on a Hilbert `A`-module, i.e. the `Aᵐᵒᵖ`-valued
inner product of the underlying Mathlib `CStarModule Aᵐᵒᵖ E`, read in `A`. -/
def hinner (A : Type*) {E : Type*} [Inner Aᵐᵒᵖ E] (x y : E) : A := unop (inner Aᵐᵒᵖ x y)

@[inherit_doc] scoped notation "⟪" x ", " y "⟫_[" A "]" => hinner A x y

section HilbertModule

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

lemma op_hinner (x y : E) : op ⟪x, y⟫_[A] = inner Aᵐᵒᵖ x y := rfl

lemma unop_inner (x y : E) : unop (inner Aᵐᵒᵖ x y) = ⟪x, y⟫_[A] := rfl

/-- Lance (1.1)(ii): `⟨x, y a⟩ = ⟨x, y⟩ a`. -/
@[simp] lemma hinner_smul_op_right (x y : E) (a : A) : ⟪x, y <• a⟫_[A] = ⟪x, y⟫_[A] * a := by
  simp [hinner]

@[simp] lemma hinner_add_right (x y z : E) : ⟪x, y + z⟫_[A] = ⟪x, y⟫_[A] + ⟪x, z⟫_[A] := by
  simp [hinner]

@[simp] lemma hinner_add_left (x y z : E) : ⟪x + y, z⟫_[A] = ⟪x, z⟫_[A] + ⟪y, z⟫_[A] := by
  simp [hinner]

@[simp] lemma hinner_sub_right (x y z : E) : ⟪x, y - z⟫_[A] = ⟪x, y⟫_[A] - ⟪x, z⟫_[A] := by
  simp [hinner]

@[simp] lemma hinner_smul_right (x y : E) (c : ℂ) : ⟪x, c • y⟫_[A] = c • ⟪x, y⟫_[A] := by
  simp [hinner]

/-- Lance (1.1)(iii): `⟨y, x⟩ = ⟨x, y⟩⋆`. -/
@[simp] lemma star_hinner (x y : E) : star ⟪x, y⟫_[A] = ⟪y, x⟫_[A] := by
  simp only [hinner, ← unop_star, star_inner]

@[simp] lemma hinner_sub_left (x y z : E) : ⟪x - y, z⟫_[A] = ⟪x, z⟫_[A] - ⟪y, z⟫_[A] := by
  simp [hinner]

@[simp] lemma hinner_zero_left (x : E) : ⟪(0 : E), x⟫_[A] = 0 := by simp [hinner]

@[simp] lemma hinner_zero_right (x : E) : ⟪x, (0 : E)⟫_[A] = 0 := by simp [hinner]

@[simp] lemma hinner_neg_left (x y : E) : ⟪-x, y⟫_[A] = -⟪x, y⟫_[A] := by simp [hinner]

@[simp] lemma hinner_neg_right (x y : E) : ⟪x, -y⟫_[A] = -⟪x, y⟫_[A] := by simp [hinner]

@[simp] lemma hinner_smul_left (x y : E) (c : ℂ) : ⟪c • x, y⟫_[A] = star c • ⟪x, y⟫_[A] := by
  simp [hinner]

@[simp] lemma hinner_smul_op_left (x y : E) (a : A) : ⟪x <• a, y⟫_[A] = star a * ⟪x, y⟫_[A] := by
  simp [hinner]

/-- Nondegeneracy: an element is determined by its inner products. -/
lemma hinner_ext {x y : E} (h : ∀ z, ⟪z, x⟫_[A] = ⟪z, y⟫_[A]) : x = y := by
  have := h (x - y)
  rw [← sub_eq_zero, ← hinner_sub_right] at this
  have h0 : inner Aᵐᵒᵖ (x - y) (x - y) = 0 := by
    rw [← op_hinner, this, op_zero]
  exact sub_eq_zero.mp (CStarModule.inner_self.mp h0)

/-- Nondegeneracy, tested in the first variable. -/
lemma hinner_ext_left {x y : E} (h : ∀ z, ⟪x, z⟫_[A] = ⟪y, z⟫_[A]) : x = y :=
  hinner_ext (A := A) fun z => by rw [← star_hinner, h, star_hinner]

lemma smul_op_add (x y : E) (a : A) : (x + y) <• a = x <• a + y <• a :=
  hinner_ext (A := A) fun z => by simp [add_mul]

lemma smul_op_smul_complex (c : ℂ) (x : E) (a : A) : (c • x) <• a = c • (x <• a) :=
  hinner_ext (A := A) fun z => by simp [smul_mul_assoc]

lemma neg_smul_op (x : E) (a : A) : (-x) <• a = -(x <• a) :=
  hinner_ext (A := A) fun z => by simp

lemma smul_op_add_right (x : E) (a b : A) : x <• (a + b) = x <• a + x <• b :=
  hinner_ext (A := A) fun z => by
    rw [hinner_add_right, hinner_smul_op_right, hinner_smul_op_right, hinner_smul_op_right,
      mul_add]

lemma smul_op_smul_complex_right (x : E) (c : ℂ) (a : A) : x <• (c • a) = c • (x <• a) :=
  hinner_ext (A := A) fun z => by
    rw [hinner_smul_right, hinner_smul_op_right, hinner_smul_op_right, mul_smul_comm]

@[simp] lemma smul_op_zero_right (x : E) : x <• (0 : A) = 0 :=
  hinner_ext (A := A) fun z => by rw [hinner_smul_op_right, mul_zero, hinner_zero_right]

@[simp] lemma zero_smul_op (a : A) : (0 : E) <• a = 0 :=
  hinner_ext (A := A) fun z => by simp

lemma smul_op_smul_op (x : E) (a b : A) : (x <• a) <• b = x <• (a * b) :=
  hinner_ext (A := A) fun z => by
    rw [hinner_smul_op_right, hinner_smul_op_right, hinner_smul_op_right, mul_assoc]

lemma sub_smul_op (x y : E) (a : A) : (x - y) <• a = x <• a - y <• a :=
  hinner_ext (A := A) fun z => by
    rw [hinner_smul_op_right, hinner_sub_right, hinner_sub_right, hinner_smul_op_right,
      hinner_smul_op_right, sub_mul]

lemma smul_op_sub_right (x : E) (a b : A) : x <• (a - b) = x <• a - x <• b :=
  hinner_ext (A := A) fun z => by
    rw [hinner_sub_right, hinner_smul_op_right, hinner_smul_op_right, hinner_smul_op_right,
      mul_sub]

lemma norm_sq_eq_norm_hinner (x : E) : ‖x‖ ^ 2 = ‖⟪x, x⟫_[A]‖ := by
  rw [CStarModule.norm_sq_eq Aᵐᵒᵖ, ← op_hinner, norm_op]

lemma norm_eq_sqrt_norm_hinner (x : E) : ‖x‖ = √‖⟪x, x⟫_[A]‖ := by
  rw [← norm_sq_eq_norm_hinner (A := A), Real.sqrt_sq (norm_nonneg _)]

/-- The right action is bounded: `‖x a‖ ≤ ‖x‖ ‖a‖`. -/
lemma norm_smul_op_le (x : E) (a : A) : ‖x <• a‖ ≤ ‖x‖ * ‖a‖ := by
  have h : ‖x <• a‖ ^ 2 ≤ (‖x‖ * ‖a‖) ^ 2 := by
    rw [norm_sq_eq_norm_hinner (A := A), hinner_smul_op_left, hinner_smul_op_right, mul_pow,
      norm_sq_eq_norm_hinner (A := A)]
    calc ‖star a * (⟪x, x⟫_[A] * a)‖ ≤ ‖star a‖ * (‖⟪x, x⟫_[A]‖ * ‖a‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖⟪x, x⟫_[A]‖ * ‖a‖ ^ 2 := by rw [norm_star]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

variable (A E) in
/-- The right action `y ↦ y a` is complex-linear. -/
def rightMul (a : A) : E →ₗ[ℂ] E where
  toFun y := y <• a
  map_add' x y := smul_op_add x y a
  map_smul' c x := smul_op_smul_complex c x a

@[simp] lemma rightMul_apply (a : A) (y : E) : rightMul A E a y = y <• a := rfl

end HilbertModule

/-! ### Graded Hilbert modules -/

/-- A **graded Hilbert `A`-module** structure on a Hilbert `A`-module `E`: a complex-linear grading
operator `γ_E` with `γ_E ∘ γ_E = id`, `γ_E (e a) = γ_E(e) ε_A(a)` and
`⟨γ_E e, γ_E f⟩ = ε_A ⟨e, f⟩`. -/
class GradedHilbertModule (A E : Type*) [NonUnitalCStarAlgebra A] [Grading A]
    [AddCommGroup E] [Module ℂ E] [SMul Aᵐᵒᵖ E] [Inner Aᵐᵒᵖ E] where
  /-- The grading operator `γ_E`. -/
  gradingOp : E →ₗ[ℂ] E
  gradingOp_gradingOp : ∀ e, gradingOp (gradingOp e) = e
  gradingOp_smul_op : ∀ (e : E) (a : A), gradingOp (e <• a) = gradingOp e <• grading a
  hinner_gradingOp : ∀ e f : E, ⟪gradingOp e, gradingOp f⟫_[A] = grading ⟪e, f⟫_[A]

export GradedHilbertModule (gradingOp)

attribute [simp] GradedHilbertModule.gradingOp_gradingOp

/-- The **opposite grading** `-γ_E` (vault `graded_hilbert_module`, item 4: the opposite module
`Eᵒᵖ` is the same Hilbert module with grading operator `-γ_E`). Not an instance: it is installed on
the bundled opposite module `GHilb.op`. -/
@[instance_reducible]
def GradedHilbertModule.opposite (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
    [CStarModule Aᵐᵒᵖ E] [GradedHilbertModule A E] : GradedHilbertModule A E where
  gradingOp := -gradingOp (A := A)
  gradingOp_gradingOp e := by simp
  gradingOp_smul_op e a := by
    simp [GradedHilbertModule.gradingOp_smul_op, neg_smul_op]
  hinner_gradingOp e f := by
    simp [GradedHilbertModule.hinner_gradingOp]

section Graded

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

-- Graded Hilbert `A`-modules `E`, `F`.
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F]

variable (A) in
/-- An element `e` is even: `γ_E e = e`. -/
def IsEvenElt (e : E) : Prop := gradingOp (A := A) e = e

variable (A) in
/-- An element `e` is odd: `γ_E e = -e`. -/
def IsOddElt (e : E) : Prop := gradingOp (A := A) e = -e

variable (A E F) in
/-- An **even unitary** `U : E → F` between graded Hilbert `A`-modules: a surjective `A`-linear
map (complex-linear with `U (e a) = U(e) a`) preserving inner products, with `U γ_E = γ_F U`. -/
structure EvenUnitary where
  /-- The underlying complex-linear map. -/
  toLinearMap : E →ₗ[ℂ] F
  map_smul_op' : ∀ (e : E) (a : A), toLinearMap (e <• a) = toLinearMap e <• a
  hinner_map' : ∀ e e' : E, ⟪toLinearMap e, toLinearMap e'⟫_[A] = ⟪e, e'⟫_[A]
  surjective' : Function.Surjective toLinearMap
  map_gradingOp' : ∀ e : E, toLinearMap (gradingOp (A := A) e) = gradingOp (A := A) (toLinearMap e)

namespace EvenUnitary

instance : FunLike (EvenUnitary A E F) E F where
  coe U := U.toLinearMap
  coe_injective U V h := by
    cases U; cases V; congr; exact LinearMap.coe_injective h

@[simp] lemma hinner_map (U : EvenUnitary A E F) (e e' : E) : ⟪U e, U e'⟫_[A] = ⟪e, e'⟫_[A] :=
  U.hinner_map' e e'

lemma injective (U : EvenUnitary A E F) : Function.Injective U := by
  intro x y h
  have hxy : ⟪U (x - y), U (x - y)⟫_[A] = 0 := by
    rw [show U (x - y) = U x - U y from U.toLinearMap.map_sub x y, h, sub_self]
    simp [hinner]
  rw [hinner_map] at hxy
  exact sub_eq_zero.mp ((CStarModule.inner_self (A := Aᵐᵒᵖ)).mp
    (by rw [← op_hinner, hxy, op_zero]))

end EvenUnitary

end Graded

/-! ### Examples: `A` itself, the zero module, direct sums -/

section Examples

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `A` as a (right) Hilbert `A`-module: `⟨a, b⟩ = a⋆ b`, right multiplication. -/
noncomputable instance instCStarModuleSelfOp : CStarModule Aᵐᵒᵖ A where
  inner a b := op (star a * b)
  inner_add_right := by simp [mul_add]
  inner_self_nonneg {x} := by
    change (0 : A) ≤ star x * x
    exact star_mul_self_nonneg x
  inner_self {x} := by
    change op (star x * x) = 0 ↔ x = 0
    rw [op_eq_zero_iff]
    exact star_mul_self_eq_zero
  inner_op_smul_right {a x y} := by
    induction a using MulOpposite.rec' with | _ a => ?_
    change op (star x * (y * a)) = op a * op (star x * y)
    rw [← op_mul, mul_assoc]
  inner_smul_right_complex {z x y} := by
    change op (star x * (z • y)) = z • op (star x * y)
    rw [mul_smul_comm, op_smul]
  star_inner x y := by
    change star (op (star x * y)) = op (star y * x)
    simp [star_mul]
  norm_eq_sqrt_norm_inner_self x := by
    rw [norm_op, CStarRing.norm_star_mul_self, Real.sqrt_mul_self (norm_nonneg _)]

@[simp] lemma hinner_self_def (a b : A) : ⟪a, b⟫_[A] = star a * b := rfl

variable [Grading A]

/-- `A` as a graded Hilbert `A`-module, with `γ_A = ε_A`. -/
noncomputable instance instGradedHilbertModuleSelf : GradedHilbertModule A A where
  gradingOp :=
    { toFun := grading
      map_add' := map_add _
      map_smul' := map_smul _ }
  gradingOp_gradingOp := Grading.grading_grading
  gradingOp_smul_op e a := by
    change grading (e * a) = grading e * grading a
    exact map_mul _ _ _
  hinner_gradingOp e f := by
    change star (grading e) * grading f = grading (star e * f)
    simp [map_star]

/-- The zero module `0` (we use `PUnit`). -/
instance instCStarModulePUnit : CStarModule Aᵐᵒᵖ PUnit.{v + 1} where
  inner _ _ := 0
  inner_add_right := by simp
  inner_self_nonneg := le_rfl
  inner_self := by simp
  inner_op_smul_right := by simp
  inner_smul_right_complex := by simp
  star_inner _ _ := star_zero _
  norm_eq_sqrt_norm_inner_self _ := by simp

instance instGradedHilbertModulePUnit : GradedHilbertModule A PUnit.{v + 1} where
  gradingOp := LinearMap.id
  gradingOp_gradingOp _ := rfl
  gradingOp_smul_op _ _ := rfl
  hinner_gradingOp _ _ := by
    change unop (0 : Aᵐᵒᵖ) = grading (unop (0 : Aᵐᵒᵖ))
    simp only [unop_zero, map_zero]

variable {A}

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F]

/-- The direct sum `E ⊕ F` of graded Hilbert `A`-modules: Mathlib's `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, E × F)` with
`⟨(e,f),(e',f')⟩ = ⟨e,e'⟩ + ⟨f,f'⟩` (Lance's finite direct sum) and `γ = γ_E ⊕ γ_F`. -/
abbrev DirectSum (A E F : Type*) := WithCStarModule Aᵐᵒᵖ (E × F)

@[inherit_doc] scoped notation:35 E " ⊕[" A "] " F:35 => DirectSum A E F

/-- The block-diagonal map `S ⊕ T` on `E ⊕ F`. -/
def DirectSum.prodMap (S : E →ₗ[ℂ] E) (T : F →ₗ[ℂ] F) : (E ⊕[A] F) →ₗ[ℂ] (E ⊕[A] F) :=
  (WithCStarModule.linearEquiv ℂ Aᵐᵒᵖ (E × F)).symm.toLinearMap ∘ₗ (S.prodMap T) ∘ₗ
    (WithCStarModule.linearEquiv ℂ Aᵐᵒᵖ (E × F)).toLinearMap

@[simp] lemma DirectSum.prodMap_apply (S : E →ₗ[ℂ] E) (T : F →ₗ[ℂ] F) (x : E ⊕[A] F) :
    DirectSum.prodMap S T x = (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S x.1, T x.2) := rfl

noncomputable instance instGradedHilbertModuleDirectSum : GradedHilbertModule A (E ⊕[A] F) where
  gradingOp := DirectSum.prodMap (gradingOp (A := A)) (gradingOp (A := A))
  gradingOp_gradingOp x := by simp; rfl
  gradingOp_smul_op x a :=
    (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective
      (Prod.ext (GradedHilbertModule.gradingOp_smul_op (A := A) x.1 a)
        (GradedHilbertModule.gradingOp_smul_op (A := A) x.2 a))
  hinner_gradingOp x y := by
    show unop (inner Aᵐᵒᵖ (gradingOp (A := A) x.1) (gradingOp (A := A) y.1) +
        inner Aᵐᵒᵖ (gradingOp (A := A) x.2) (gradingOp (A := A) y.2)) =
      grading (unop (inner Aᵐᵒᵖ x.1 y.1 + inner Aᵐᵒᵖ x.2 y.2))
    simp only [unop_add, unop_inner, GradedHilbertModule.hinner_gradingOp, map_add]

end Examples

end IndexTheory.HilbertModules
