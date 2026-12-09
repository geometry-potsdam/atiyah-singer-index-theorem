/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

/-!
# Graded C⋆-algebras and graded ⋆-homomorphisms

Vault: `definitions/graded_c_star_algebra.md`, `definitions/c_star_algebra_conventions.md`.

* C⋆-algebras are complex and need not be unital: we use Mathlib's `NonUnitalCStarAlgebra`.
* A ⋆-homomorphism is complex-linear, multiplicative and ⋆-preserving, not necessarily unital:
  Mathlib's `A →⋆ₙₐ[ℂ] B`.
* A *grading* is a ⋆-automorphism `ε` with `ε ∘ ε = id`. We record it as a ⋆-endomorphism with
  `ε (ε a) = a`; bijectivity follows (`Grading.grading_bijective`).

This file is the **plain version**; Real structures are layered on top in `IndexTheory/Real/`.
-/

namespace IndexTheory.HilbertModules

/-- A grading on a C⋆-algebra `A`: a ⋆-automorphism `ε` of order two. -/
class Grading (A : Type*) [NonUnitalCStarAlgebra A] where
  /-- The grading automorphism `ε_A`. -/
  grading : A →⋆ₙₐ[ℂ] A
  grading_grading : ∀ a, grading (grading a) = a

export Grading (grading)

attribute [simp] Grading.grading_grading

section

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A]

lemma Grading.grading_involutive : Function.Involutive (grading : A → A) :=
  Grading.grading_grading

lemma Grading.grading_bijective : Function.Bijective (grading : A → A) :=
  Grading.grading_involutive.bijective

/-- `a` is even: `ε a = a`. -/
def IsEven (a : A) : Prop := grading a = a

/-- `a` is odd: `ε a = -a`. -/
def IsOdd (a : A) : Prop := grading a = -a

/-- The grading is isometric. -/
lemma norm_grading (a : A) : ‖grading a‖ = ‖a‖ :=
  le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ a)
    (by simpa using NonUnitalStarAlgHom.norm_apply_le (grading : A →⋆ₙₐ[ℂ] A) (grading a))

lemma continuous_grading : Continuous (grading : A → A) :=
  AddMonoidHomClass.continuous_of_bound (grading : A →⋆ₙₐ[ℂ] A) 1 fun a => by
    rw [one_mul, norm_grading]

/-- The trivial grading `ε = id`. -/
@[instance_reducible]
def Grading.trivial (A : Type*) [NonUnitalCStarAlgebra A] : Grading A where
  grading := NonUnitalStarAlgHom.id ℂ A
  grading_grading _ := rfl

end

/-- A graded ⋆-homomorphism: a ⋆-homomorphism commuting with the gradings. -/
structure GradedHom (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [Grading A] [Grading B] extends A →⋆ₙₐ[ℂ] B where
  map_grading' : ∀ a, toFun (grading a) = grading (toFun a)

@[inherit_doc] infixr:25 " →⋆ᵍ " => GradedHom

namespace GradedHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [Grading A] [Grading B] [Grading C]

instance : FunLike (A →⋆ᵍ B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨⟨⟨f, _⟩, _⟩, _⟩, _⟩, _⟩
    rcases g with ⟨⟨⟨⟨⟨g, _⟩, _⟩, _⟩, _⟩, _⟩
    congr

instance : NonUnitalAlgHomClass (A →⋆ᵍ B) ℂ A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  map_mul f := f.map_mul'
  map_smulₛₗ f := f.map_smul'

instance : StarHomClass (A →⋆ᵍ B) A B where
  map_star f := f.map_star'

@[ext]
lemma ext {f g : A →⋆ᵍ B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

@[simp]
lemma map_grading (f : A →⋆ᵍ B) (a : A) : f (grading a) = grading (f a) := f.map_grading' a

@[simp]
lemma coe_toNonUnitalStarAlgHom (f : A →⋆ᵍ B) : ⇑f.toNonUnitalStarAlgHom = f := rfl

/-- The identity graded ⋆-homomorphism. -/
def id (A : Type*) [NonUnitalCStarAlgebra A] [Grading A] : A →⋆ᵍ A where
  toNonUnitalStarAlgHom := NonUnitalStarAlgHom.id ℂ A
  map_grading' _ := rfl

/-- Composition of graded ⋆-homomorphisms. -/
def comp (g : B →⋆ᵍ C) (f : A →⋆ᵍ B) : A →⋆ᵍ C where
  toNonUnitalStarAlgHom := g.toNonUnitalStarAlgHom.comp f.toNonUnitalStarAlgHom
  map_grading' a := by simp

@[simp] lemma comp_apply (g : B →⋆ᵍ C) (f : A →⋆ᵍ B) (a : A) : g.comp f a = g (f a) := rfl

/-- Graded ⋆-homomorphisms `φ : A → C`, `ψ : B → C` have **graded-commuting images**
(vault `graded_c_star_algebra`): homogeneous elements commute up to the Koszul sign,
`ψ(b) φ(a) = (-1)^{∂a ∂b} φ(a) ψ(b)`. -/
structure GradedCommute (φ : A →⋆ᵍ C) (ψ : B →⋆ᵍ C) : Prop where
  even_left : ∀ a b, IsEven a → ψ b * φ a = φ a * ψ b
  even_right : ∀ a b, IsEven b → ψ b * φ a = φ a * ψ b
  odd_odd : ∀ a b, IsOdd a → IsOdd b → ψ b * φ a = -(φ a * ψ b)

/-- The zero graded ⋆-homomorphism. -/
instance : Zero (A →⋆ᵍ B) where
  zero := { toNonUnitalStarAlgHom := 0, map_grading' := fun _ => by simp }

@[simp] lemma zero_apply (a : A) : (0 : A →⋆ᵍ B) a = 0 := rfl

end GradedHom

end IndexTheory.HilbertModules
