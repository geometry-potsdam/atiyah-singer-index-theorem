/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.Parity
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import Mathlib.Algebra.Star.TensorProduct

@[expose] public section

/-!
# The algebraic graded tensor product

Vault: `definitions/algebraic_graded_tensor_product.md`, `statements/koszul_tensor_formulas.md`.

For **unital** graded C⋆-algebras `A, B`, the algebraic graded tensor product `A ⊙̂ B`
(`AlgGradedTensor A B`) is the algebraic tensor product `A ⊗[ℂ] B` with the Koszul signs
```
(a ⊙̂ b)(a' ⊙̂ b') = (-1)^{∂b ∂a'} a a' ⊙̂ b b',      (a ⊙̂ b)⋆ = (-1)^{∂a ∂b} a⋆ ⊙̂ b⋆,
```
and the grading `ε_A ⊙̂ ε_B`. No norm is involved. Non-unital algebras enter through their
unitizations (`CStarAlgebra/MaxGradedTensor.lean`).

* The ring structure is Mathlib's `GradedTensorProduct` for the `ZMod 2`-grading
  `Grading.homog A` by even and odd elements; associativity is inherited from there.
* Signs are expressed without homogeneity assumptions, using even and odd parts
  (`tmul_mul_tmul`, `star_tmul`). `induction_parity` reduces additive statements to elementary
  tensors with homogeneous second entry.
* The involution (`StarRing`, `StarModule ℂ`) is proved here.
* `inl`, `inr` are the unital factor maps; they graded-commute (`koszulCommute_inl_inr`).
* `lift φ ψ h : A ⊙̂ B →⋆ₐ[ℂ] C` is the universal product map `a ⊙̂ b ↦ φ(a) ψ(b)` for unital
  ⋆-homomorphisms with graded-commuting images (`KoszulCommute`), into any unital ⋆-algebra.
* `gradingHom` is the grading `ε_A ⊙̂ ε_B` as a unital ⋆-homomorphism.
-/

noncomputable section

namespace IndexTheory.HilbertModules

open scoped TensorProduct

section Unital

variable {A : Type*} [CStarAlgebra A] [Grading A]

/-- The grading of a unital graded C⋆-algebra fixes the unit. -/
@[simp] lemma grading_one : grading (1 : A) = 1 := by
  have h : ∀ y : A, grading (1 : A) * y = y := fun y => by
    obtain ⟨x, rfl⟩ := Grading.grading_bijective.2 y
    rw [← map_mul, one_mul]
  simpa using h 1

lemma isEven_one : IsEven (1 : A) := grading_one

variable (A) in
/-- The grading of a unital graded C⋆-algebra as a unital ⋆-homomorphism. -/
def Grading.gradingStarAlgHom : A →⋆ₐ[ℂ] A where
  toFun := grading
  map_one' := grading_one
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, map_smul, grading_one]
  map_star' := map_star _

@[simp] lemma Grading.gradingStarAlgHom_apply (a : A) :
    Grading.gradingStarAlgHom A a = grading a := rfl

variable (A) in
/-- The even elements, as a submodule. -/
def Grading.evenSubmodule : Submodule ℂ A where
  carrier := {a | IsEven a}
  add_mem' := IsEven.add
  zero_mem' := IsEven.zero
  smul_mem' c _ h := h.smul c

variable (A) in
/-- The odd elements, as a submodule. -/
def Grading.oddSubmodule : Submodule ℂ A where
  carrier := {a | IsOdd a}
  add_mem' := IsOdd.add
  zero_mem' := IsOdd.zero
  smul_mem' c _ h := h.smul c

variable (A) in
/-- The homogeneous components of a graded C⋆-algebra, indexed by `ZMod 2`. -/
def Grading.homog : ZMod 2 → Submodule ℂ A := ![Grading.evenSubmodule A, Grading.oddSubmodule A]

lemma Grading.mem_homog_zero {a : A} : a ∈ Grading.homog A 0 ↔ IsEven a := Iff.rfl

lemma Grading.mem_homog_one {a : A} : a ∈ Grading.homog A 1 ↔ IsOdd a := Iff.rfl

instance : SetLike.GradedMonoid (Grading.homog A) where
  one_mem := isEven_one
  mul_mem i j a b ha hb := by
    fin_cases i <;> fin_cases j
    · exact IsEven.mul ha hb
    · exact IsEven.mul_isOdd ha hb
    · exact IsOdd.mul_isEven ha hb
    · exact IsOdd.mul ha hb

/-- The even part, as an additive map to the even component. -/
def Grading.evenPartHom : A →+ Grading.homog A 0 where
  toFun a := ⟨Grading.evenPart a, Grading.isEven_evenPart a⟩
  map_zero' := Subtype.ext Grading.evenPart_zero
  map_add' a b := Subtype.ext (Grading.evenPart_add a b)

/-- The odd part, as an additive map to the odd component. -/
def Grading.oddPartHom : A →+ Grading.homog A 1 where
  toFun a := ⟨Grading.oddPart a, Grading.isOdd_oddPart a⟩
  map_zero' := Subtype.ext Grading.oddPart_zero
  map_add' a b := Subtype.ext (Grading.oddPart_add a b)

/-- The decomposition `a ↦ (a₀, a₁)`. -/
def Grading.decomposeHom : A →+ DirectSum (ZMod 2) fun i => Grading.homog A i :=
  (DirectSum.of (fun i => Grading.homog A i) 0).comp Grading.evenPartHom +
    (DirectSum.of (fun i => Grading.homog A i) 1).comp Grading.oddPartHom

instance : DirectSum.Decomposition (Grading.homog A) :=
  DirectSum.Decomposition.ofAddHom (ℳ := Grading.homog A) Grading.decomposeHom
    (by
      ext a
      simp only [Grading.decomposeHom, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add,
        DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      exact Grading.evenPart_add_oddPart a)
    (by
      refine DirectSum.addHom_ext' fun i => ?_
      ext x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply,
        Grading.decomposeHom, AddMonoidHom.add_apply]
      fin_cases i
      · have h1 : Grading.evenPartHom (x : A) = x := Subtype.ext (Grading.evenPart_of_isEven x.2)
        have h2 : Grading.oddPartHom (x : A) = 0 := Subtype.ext (Grading.oddPart_of_isEven x.2)
        rw [h1, h2, map_zero, add_zero]; rfl
      · have h1 : Grading.evenPartHom (x : A) = 0 := Subtype.ext (Grading.evenPart_of_isOdd x.2)
        have h2 : Grading.oddPartHom (x : A) = x := Subtype.ext (Grading.oddPart_of_isOdd x.2)
        rw [h1, h2, map_zero, zero_add]; rfl)

instance : GradedAlgebra (Grading.homog A) where

end Unital

/-! ### The algebraic graded tensor product -/

universe uA uB

/-- The **algebraic graded tensor product** `A ⊙̂ B` of unital graded C⋆-algebras: the algebraic
tensor product `A ⊗[ℂ] B` with the Koszul-sign multiplication (Mathlib's
`GradedTensorProduct`). -/
abbrev AlgGradedTensor (A : Type uA) (B : Type uB) [CStarAlgebra A] [Grading A] [CStarAlgebra B]
    [Grading B] : Type (max uA uB) :=
  GradedTensorProduct ℂ (Grading.homog A) (Grading.homog B)

@[inherit_doc] scoped infixr:35 " ⊙̂ " => AlgGradedTensor

namespace AlgGradedTensor

variable {A : Type uA} {B : Type uB} [CStarAlgebra A] [Grading A] [CStarAlgebra B] [Grading B]

/-- The elementary tensor `a ⊙̂ b`. -/
def tmul (a : A) (b : B) : A ⊙̂ B := GradedTensorProduct.tmul ℂ a b

lemma tmul_add (a : A) (b b' : B) : tmul a (b + b') = tmul a b + tmul a b' :=
  TensorProduct.tmul_add a b b'

lemma add_tmul (a a' : A) (b : B) : tmul (a + a') b = tmul a b + tmul a' b :=
  TensorProduct.add_tmul a a' b

@[simp] lemma tmul_zero (a : A) : tmul a (0 : B) = 0 := TensorProduct.tmul_zero B a

@[simp] lemma zero_tmul (b : B) : tmul (0 : A) b = 0 := TensorProduct.zero_tmul A b

lemma smul_tmul' (c : ℂ) (a : A) (b : B) : c • tmul a b = tmul (c • a) b :=
  TensorProduct.smul_tmul' c a b

lemma tmul_smul (c : ℂ) (a : A) (b : B) : tmul a (c • b) = c • tmul a b :=
  TensorProduct.tmul_smul c a b

lemma tmul_neg (a : A) (b : B) : tmul a (-b) = -tmul a b := TensorProduct.tmul_neg a b

lemma neg_tmul (a : A) (b : B) : tmul (-a) b = -tmul a b := TensorProduct.neg_tmul a b

lemma one_def : (1 : A ⊙̂ B) = tmul 1 1 := rfl

/-- Induction on elementary tensors. -/
theorem induction_on {P : A ⊙̂ B → Prop} (htmul : ∀ a b, P (tmul a b))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : A ⊙̂ B) : P x :=
  TensorProduct.inductionOn (motive := P) x htmul hadd

/-- Induction on elementary tensors with homogeneous second entry. -/
theorem induction_parity {P : A ⊙̂ B → Prop} (heven : ∀ a b, IsEven b → P (tmul a b))
    (hodd : ∀ a b, IsOdd b → P (tmul a b)) (hadd : ∀ x y, P x → P y → P (x + y))
    (x : A ⊙̂ B) : P x :=
  induction_on (fun a b => by
    rw [← Grading.evenPart_add_oddPart b, tmul_add]
    exact hadd _ _ (heven _ _ (Grading.isEven_evenPart b)) (hodd _ _ (Grading.isOdd_oddPart b)))
    hadd x

/-! ### The Koszul multiplication -/

lemma tmul_mul_tmul_of_isEven (a₁ a₂ : A) {b₁ : B} (b₂ : B) (h : IsEven b₁) :
    tmul a₁ b₁ * tmul a₂ b₂ = tmul (a₁ * a₂) (b₁ * b₂) := by
  have key : ∀ (i : ZMod 2) (a : Grading.homog A i),
      tmul a₁ b₁ * tmul (a : A) b₂ = tmul (a₁ * a) (b₁ * b₂) := fun i a =>
    GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (Grading.homog A) (Grading.homog B) a₁
      ⟨b₁, h⟩ a b₂
  rw [← Grading.evenPart_add_oddPart a₂, add_tmul, mul_add, mul_add, add_tmul]
  exact congrArg₂ (· + ·) (key 0 ⟨_, Grading.isEven_evenPart a₂⟩)
    (key 1 ⟨_, Grading.isOdd_oddPart a₂⟩)

lemma tmul_mul_tmul_of_isOdd (a₁ a₂ : A) {b₁ : B} (b₂ : B) (h : IsOdd b₁) :
    tmul a₁ b₁ * tmul a₂ b₂ = tmul (a₁ * grading a₂) (b₁ * b₂) := by
  have key0 : ∀ a : A, IsEven a → tmul a₁ b₁ * tmul a b₂ = tmul (a₁ * grading a) (b₁ * b₂) :=
    fun a ha => by
      rw [ha.grading_eq]
      exact GradedTensorProduct.tmul_coe_mul_zero_coe_tmul (Grading.homog A) (Grading.homog B)
        a₁ (j₁ := 1) ⟨b₁, h⟩ ⟨a, ha⟩ b₂
  have key1 : ∀ a : A, IsOdd a → tmul a₁ b₁ * tmul a b₂ = tmul (a₁ * grading a) (b₁ * b₂) :=
    fun a ha => by
      have := GradedTensorProduct.tmul_coe_mul_coe_tmul (Grading.homog A) (Grading.homog B)
        a₁ (j₁ := 1) (i₂ := 1) ⟨b₁, h⟩ ⟨a, ha⟩ b₂
      rw [ha.grading_eq, mul_neg, neg_tmul]
      simpa [tmul] using this
  rw [← Grading.evenPart_add_oddPart a₂, add_tmul, mul_add, map_add, mul_add, add_tmul]
  exact congrArg₂ (· + ·) (key0 _ (Grading.isEven_evenPart a₂)) (key1 _ (Grading.isOdd_oddPart a₂))

/-- The Koszul multiplication on elementary tensors, without homogeneity assumptions:
`(a₁ ⊙̂ b₁)(a₂ ⊙̂ b₂) = a₁ a₂ ⊙̂ (b₁)₀ b₂ + a₁ ε(a₂) ⊙̂ (b₁)₁ b₂`. -/
lemma tmul_mul_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul a₁ b₁ * tmul a₂ b₂ =
      tmul (a₁ * a₂) (Grading.evenPart b₁ * b₂) +
        tmul (a₁ * grading a₂) (Grading.oddPart b₁ * b₂) := by
  nth_rewrite 1 [← Grading.evenPart_add_oddPart b₁]
  rw [tmul_add, add_mul, tmul_mul_tmul_of_isEven _ _ _ (Grading.isEven_evenPart b₁),
    tmul_mul_tmul_of_isOdd _ _ _ (Grading.isOdd_oddPart b₁)]

/-! ### The involution -/

/-- The linear map `a ⊗ b ↦ a ⊗ b₀ + ε(a) ⊗ b₁` carrying the Koszul sign of the involution. -/
def koszulTwist : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B :=
  TensorProduct.map LinearMap.id Grading.evenPartₗ +
    TensorProduct.map Grading.gradingₗ Grading.oddPartₗ

/-- The involution of `A ⊙̂ B`: `(a ⊙̂ b)⋆ = (-1)^{∂a ∂b} a⋆ ⊙̂ b⋆` on homogeneous elements. -/
instance : Star (A ⊙̂ B) where
  star x := koszulTwist (star (show A ⊗[ℂ] B from x))

/-- The involution on elementary tensors, without homogeneity assumptions. -/
lemma star_tmul (a : A) (b : B) :
    star (tmul a b) =
      tmul (star a) (Grading.evenPart (star b)) +
        tmul (grading (star a)) (Grading.oddPart (star b)) := rfl

lemma star_tmul_of_isEven (a : A) {b : B} (h : IsEven b) :
    star (tmul a b) = tmul (star a) (star b) := by
  rw [star_tmul, Grading.evenPart_of_isEven h.star, Grading.oddPart_of_isEven h.star, tmul_zero,
    add_zero]

lemma star_tmul_of_isOdd (a : A) {b : B} (h : IsOdd b) :
    star (tmul a b) = tmul (grading (star a)) (star b) := by
  rw [star_tmul, Grading.evenPart_of_isOdd h.star, Grading.oddPart_of_isOdd h.star, tmul_zero,
    zero_add]

lemma star_add' (x y : A ⊙̂ B) : star (x + y) = star x + star y := by
  change koszulTwist (star (show A ⊗[ℂ] B from x + y)) = _
  rw [show (show A ⊗[ℂ] B from x + y) = (show A ⊗[ℂ] B from x) + (show A ⊗[ℂ] B from y) from rfl,
    star_add, map_add]
  rfl

lemma star_smul' (c : ℂ) (x : A ⊙̂ B) : star (c • x) = star c • star x := by
  change koszulTwist (star (show A ⊗[ℂ] B from c • x)) = _
  rw [show (show A ⊗[ℂ] B from c • x) = c • (show A ⊗[ℂ] B from x) from rfl, star_smul, map_smul]
  rfl

instance : StarRing (A ⊙̂ B) where
  star_involutive x := by
    induction x using induction_parity with
    | heven a b h =>
      rw [star_tmul_of_isEven a h, star_tmul_of_isEven _ h.star, star_star, star_star]
    | hodd a b h =>
      rw [star_tmul_of_isOdd a h, star_tmul_of_isOdd _ h.star]
      simp only [map_star, star_star, Grading.grading_grading]
    | hadd x y hx hy => rw [star_add', star_add', hx, hy]
  star_mul x y := by
    induction x using induction_parity with
    | hadd x x' hx hx' => rw [add_mul, star_add', star_add', hx, hx', mul_add]
    | heven a₁ b₁ h₁ =>
      induction y using induction_parity with
      | hadd y y' hy hy' => rw [mul_add, star_add', star_add', hy, hy', add_mul]
      | heven a₂ b₂ h₂ =>
        rw [tmul_mul_tmul_of_isEven _ _ _ h₁, star_tmul_of_isEven _ (h₁.mul h₂),
          star_tmul_of_isEven _ h₁, star_tmul_of_isEven _ h₂,
          tmul_mul_tmul_of_isEven _ _ _ h₂.star, star_mul, star_mul]
      | hodd a₂ b₂ h₂ =>
        rw [tmul_mul_tmul_of_isEven _ _ _ h₁, star_tmul_of_isOdd _ (h₁.mul_isOdd h₂),
          star_tmul_of_isEven _ h₁, star_tmul_of_isOdd _ h₂,
          tmul_mul_tmul_of_isOdd _ _ _ h₂.star]
        simp only [star_mul, map_mul, map_star]
    | hodd a₁ b₁ h₁ =>
      induction y using induction_parity with
      | hadd y y' hy hy' => rw [mul_add, star_add', star_add', hy, hy', add_mul]
      | heven a₂ b₂ h₂ =>
        rw [tmul_mul_tmul_of_isOdd _ _ _ h₁, star_tmul_of_isOdd _ (h₁.mul_isEven h₂),
          star_tmul_of_isOdd _ h₁, star_tmul_of_isEven _ h₂,
          tmul_mul_tmul_of_isEven _ _ _ h₂.star]
        simp only [star_mul, map_mul, map_star, Grading.grading_grading]
      | hodd a₂ b₂ h₂ =>
        rw [tmul_mul_tmul_of_isOdd _ _ _ h₁, star_tmul_of_isEven _ (h₁.mul h₂),
          star_tmul_of_isOdd _ h₁, star_tmul_of_isOdd _ h₂,
          tmul_mul_tmul_of_isOdd _ _ _ h₂.star]
        simp only [star_mul, map_star, Grading.grading_grading]
  star_add := star_add'

instance : StarModule ℂ (A ⊙̂ B) where
  star_smul := star_smul'

/-! ### The factor maps -/

variable (A B) in
/-- The left factor map `a ↦ a ⊙̂ 1`. -/
def inl : A →⋆ₐ[ℂ] A ⊙̂ B where
  toFun a := tmul a 1
  map_one' := rfl
  map_mul' a a' := by rw [tmul_mul_tmul_of_isEven _ _ _ isEven_one, one_mul]
  map_zero' := zero_tmul 1
  map_add' a a' := add_tmul a a' 1
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, one_def, smul_tmul']
  map_star' a := by rw [star_tmul_of_isEven a isEven_one, star_one]

variable (A B) in
/-- The right factor map `b ↦ 1 ⊙̂ b`. -/
def inr : B →⋆ₐ[ℂ] A ⊙̂ B where
  toFun b := tmul 1 b
  map_one' := rfl
  map_mul' b b' := by
    rw [tmul_mul_tmul, grading_one, mul_one, ← tmul_add, ← add_mul, Grading.evenPart_add_oddPart]
  map_zero' := tmul_zero 1
  map_add' b b' := tmul_add 1 b b'
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, one_def, tmul_smul]
  map_star' b := by
    rw [star_tmul, star_one, grading_one, ← tmul_add, Grading.evenPart_add_oddPart]

@[simp] lemma inl_apply (a : A) : inl A B a = tmul a 1 := rfl

@[simp] lemma inr_apply (b : B) : inr A B b = tmul 1 b := rfl

lemma inl_mul_inr (a : A) (b : B) : inl A B a * inr A B b = tmul a b := by
  rw [inl_apply, inr_apply, tmul_mul_tmul_of_isEven _ _ _ isEven_one, mul_one, one_mul]

lemma inr_mul_inl (a : A) (b : B) :
    inr A B b * inl A B a =
      tmul a (Grading.evenPart b) + tmul (grading a) (Grading.oddPart b) := by
  rw [inl_apply, inr_apply, tmul_mul_tmul, one_mul, one_mul, mul_one, mul_one]

/-! ### The universal property -/

section Lift

variable {C : Type*} [Ring C] [Algebra ℂ C] [StarRing C]

/-- Unital ⋆-homomorphisms `φ : A → C`, `ψ : B → C` have **graded-commuting images**. -/
structure KoszulCommute (φ : A →⋆ₐ[ℂ] C) (ψ : B →⋆ₐ[ℂ] C) : Prop where
  even_left : ∀ a b, IsEven a → ψ b * φ a = φ a * ψ b
  even_right : ∀ a b, IsEven b → ψ b * φ a = φ a * ψ b
  odd_odd : ∀ a b, IsOdd a → IsOdd b → ψ b * φ a = -(φ a * ψ b)

variable {φ : A →⋆ₐ[ℂ] C} {ψ : B →⋆ₐ[ℂ] C}

lemma KoszulCommute.odd_right (h : KoszulCommute φ ψ) (a : A) {b : B} (hb : IsOdd b) :
    ψ b * φ a = φ (grading a) * ψ b := by
  induction a using Grading.induction_parity with
  | heven a ha => rw [ha.grading_eq, h.even_left a b ha]
  | hodd a ha => rw [ha.grading_eq, h.odd_odd a b ha hb, map_neg, neg_mul]
  | hadd a a' ha ha' => rw [map_add, map_add, mul_add, ha, ha', map_add, add_mul]

variable (φ ψ) in
/-- The product map `a ⊙̂ b ↦ φ(a) ψ(b)` as an algebra homomorphism. -/
def liftAlg (h : KoszulCommute φ ψ) : A ⊙̂ B →ₐ[ℂ] C :=
  GradedTensorProduct.lift (Grading.homog A) (Grading.homog B) φ.toAlgHom ψ.toAlgHom (by
    intro i j a b
    fin_cases i <;> fin_cases j
    · change φ a * ψ b = (-1 : ℤˣ) ^ ((0 : ZMod 2) * 0) • (ψ b * φ a)
      rw [mul_zero, uzpow_zero, one_smul, h.even_left a b a.2]
    · change φ a * ψ b = (-1 : ℤˣ) ^ ((1 : ZMod 2) * 0) • (ψ b * φ a)
      rw [mul_zero, uzpow_zero, one_smul, h.even_left a b a.2]
    · change φ a * ψ b = (-1 : ℤˣ) ^ ((0 : ZMod 2) * 1) • (ψ b * φ a)
      rw [zero_mul, uzpow_zero, one_smul, h.even_right a b b.2]
    · change φ a * ψ b = (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) • (ψ b * φ a)
      rw [mul_one, uzpow_one, Units.neg_smul, one_smul, h.odd_odd a b a.2 b.2, neg_neg])

variable (φ ψ) in
/-- The **universal product map** `a ⊙̂ b ↦ φ(a) ψ(b)` of the algebraic graded tensor product,
for unital ⋆-homomorphisms with graded-commuting images. -/
def lift (h : KoszulCommute φ ψ) : A ⊙̂ B →⋆ₐ[ℂ] C where
  toAlgHom := liftAlg φ ψ h
  map_star' x := by
    induction x using induction_parity with
    | heven a b hb =>
      rw [star_tmul_of_isEven a hb]
      change φ (star a) * ψ (star b) = star (φ a * ψ b)
      rw [star_mul, ← map_star, ← map_star, h.even_right _ _ hb.star]
    | hodd a b hb =>
      rw [star_tmul_of_isOdd a hb]
      change φ (grading (star a)) * ψ (star b) = star (φ a * ψ b)
      rw [star_mul, ← map_star, ← map_star, h.odd_right _ hb.star]
    | hadd x y hx hy =>
      simp only [AlgHom.toFun_eq_coe] at hx hy ⊢
      rw [star_add, map_add, map_add, hx, hy, star_add]

@[simp] lemma lift_tmul (h : KoszulCommute φ ψ) (a : A) (b : B) :
    lift φ ψ h (tmul a b) = φ a * ψ b := rfl

/-- Two additive maps on `A ⊙̂ B` agreeing on elementary tensors are equal. -/
lemma hom_ext {F : Type*} {M : Type*} [AddZeroClass M] [FunLike F (A ⊙̂ B) M]
    [AddMonoidHomClass F (A ⊙̂ B) M] {f g : F} (h : ∀ a b, f (tmul a b) = g (tmul a b)) : f = g :=
  DFunLike.ext _ _ fun x => by
    induction x using induction_on with
    | htmul a b => exact h a b
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]

end Lift

lemma koszulCommute_inl_inr : KoszulCommute (inl A B) (inr A B) where
  even_left a b ha := by
    rw [inr_mul_inl, inl_mul_inr, ha.grading_eq, ← tmul_add, Grading.evenPart_add_oddPart]
  even_right a b hb := by
    rw [inr_mul_inl, inl_mul_inr, Grading.evenPart_of_isEven hb, Grading.oddPart_of_isEven hb,
      tmul_zero, add_zero]
  odd_odd a b ha hb := by
    rw [inr_mul_inl, inl_mul_inr, Grading.evenPart_of_isOdd hb, Grading.oddPart_of_isOdd hb,
      tmul_zero, zero_add, ha.grading_eq, neg_tmul]

/-! ### The grading -/

variable (A B) in
/-- The grading `ε_A ⊙̂ ε_B` of `A ⊙̂ B`. -/
def gradingHom : A ⊙̂ B →⋆ₐ[ℂ] A ⊙̂ B :=
  lift ((inl A B).comp (Grading.gradingStarAlgHom A)) ((inr A B).comp (Grading.gradingStarAlgHom B))
    { even_left := fun _ _ ha => koszulCommute_inl_inr.even_left _ _ ha.isEven_grading
      even_right := fun _ _ hb => koszulCommute_inl_inr.even_right _ _ hb.isEven_grading
      odd_odd := fun _ _ ha hb =>
        koszulCommute_inl_inr.odd_odd _ _ ha.isOdd_grading hb.isOdd_grading }

@[simp] lemma gradingHom_tmul (a : A) (b : B) :
    gradingHom A B (tmul a b) = tmul (grading a) (grading b) := by
  rw [gradingHom, lift_tmul]
  exact inl_mul_inr _ _

@[simp] lemma gradingHom_gradingHom (x : A ⊙̂ B) : gradingHom A B (gradingHom A B x) = x := by
  induction x using induction_on with
  | htmul a b => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]

lemma gradingHom_inl (a : A) : gradingHom A B (inl A B a) = inl A B (grading a) := by
  rw [inl_apply, gradingHom_tmul, grading_one, inl_apply]

lemma gradingHom_inr (b : B) : gradingHom A B (inr A B b) = inr A B (grading b) := by
  rw [inr_apply, gradingHom_tmul, grading_one, inr_apply]

end AlgGradedTensor

end IndexTheory.HilbertModules

end
