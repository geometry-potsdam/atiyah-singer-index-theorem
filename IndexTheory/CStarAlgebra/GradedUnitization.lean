/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.AlgGradedTensor
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

/-!
# The graded unitization

The unitization `Ã = Unitization ℂ A` of a graded C⋆-algebra is graded by
`ε(λ + a) = λ + ε(a)`: the adjoined unit is even (vault
`maximal_graded_tensor_product_construction`, part 4).

* `unitizationInr : A →⋆ᵍ Ã` is the inclusion.
* `GradedHom.unitization φ : Ã →⋆ₐ[ℂ] D̃` is the unital extension of a graded ⋆-homomorphism
  `φ : A → D`; it preserves the grading (`GradedHom.unitization_grading`).
* `GradedHom.GradedCommute.unitization`: the unital extensions of a graded-commuting pair
  graded-commute.
-/

noncomputable section

namespace IndexTheory.HilbertModules

variable {A B D : Type*} [NonUnitalCStarAlgebra A] [Grading A] [NonUnitalCStarAlgebra B]
  [Grading B] [NonUnitalCStarAlgebra D] [Grading D]

/-- The grading of the unitization: `ε(λ + a) = λ + ε(a)`. -/
instance instGradingUnitization : Grading (Unitization ℂ A) where
  grading := (Unitization.starMap (grading : A →⋆ₙₐ[ℂ] A)).toNonUnitalStarAlgHom
  grading_grading x := by
    induction x with
    | inl_add_inr r a =>
      change Unitization.starMap _
        (Unitization.starMap _ (Unitization.inl r + (a : Unitization ℂ A))) = _
      simp [Unitization.algebraMap_eq_inl]

lemma grading_unitization_apply (x : Unitization ℂ A) :
    grading x = Unitization.starMap (grading : A →⋆ₙₐ[ℂ] A) x := rfl

@[simp] lemma grading_inr (a : A) :
    grading (a : Unitization ℂ A) = ((grading a : A) : Unitization ℂ A) := by
  rw [grading_unitization_apply, Unitization.starMap_inr]

@[simp] lemma grading_inl (c : ℂ) :
    grading (Unitization.inl c : Unitization ℂ A) = Unitization.inl c := by
  rw [grading_unitization_apply, Unitization.starMap_inl, Unitization.algebraMap_eq_inl]

@[simp] lemma fst_grading (x : Unitization ℂ A) : (grading x).fst = x.fst := by
  induction x with
  | inl_add_inr r a => simp

@[simp] lemma snd_grading (x : Unitization ℂ A) : (grading x).snd = grading x.snd := by
  induction x with
  | inl_add_inr r a => simp

lemma isEven_unitization_iff {x : Unitization ℂ A} : IsEven x ↔ IsEven x.snd :=
  ⟨fun h => by
    have h2 : grading x.snd = x.snd := by
      simpa using congrArg (fun z : Unitization ℂ A => z.snd) h
    exact h2, fun h =>
    Unitization.ext (fst_grading x) ((snd_grading x).trans h)⟩

lemma isOdd_unitization_iff {x : Unitization ℂ A} : IsOdd x ↔ x.fst = 0 ∧ IsOdd x.snd := by
  constructor
  · intro h
    have h1 : x.fst = -x.fst := by simpa using congrArg (fun z : Unitization ℂ A => z.fst) h
    have h2 : grading x.snd = -x.snd := by simpa using congrArg (fun z : Unitization ℂ A => z.snd) h
    refine ⟨?_, h2⟩
    have : (2 : ℂ) * x.fst = 0 := by linear_combination h1
    simpa using this
  · rintro ⟨h1, h2⟩
    exact Unitization.ext (by simp [h1]) (by rw [snd_grading, Unitization.snd_neg]; exact h2)

lemma isEven_inr {a : A} : IsEven (a : Unitization ℂ A) ↔ IsEven a := by
  rw [isEven_unitization_iff, Unitization.snd_inr]

lemma isOdd_inr {a : A} : IsOdd (a : Unitization ℂ A) ↔ IsOdd a := by
  rw [isOdd_unitization_iff, Unitization.snd_inr, Unitization.fst_inr]; simp

/-- An odd element of the unitization lies in `A`. -/
lemma IsOdd.eq_inr_snd {x : Unitization ℂ A} (h : IsOdd x) : x = (x.snd : Unitization ℂ A) := by
  have h1 := (isOdd_unitization_iff.mp h).1
  refine Unitization.ext ?_ ?_ <;> simp [h1]

variable (A) in
/-- The inclusion `A → Ã` as a graded ⋆-homomorphism. -/
def unitizationInr : A →⋆ᵍ Unitization ℂ A where
  toNonUnitalStarAlgHom := Unitization.inrNonUnitalStarAlgHom ℂ A
  map_grading' a := (grading_inr a).symm

@[simp] lemma unitizationInr_apply (a : A) : unitizationInr A a = (a : Unitization ℂ A) := rfl

/-- The unital extension `φ̃ : Ã → D̃`, `λ + a ↦ λ + φ(a)`, of a graded ⋆-homomorphism. -/
def GradedHom.unitization (φ : A →⋆ᵍ D) : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ D :=
  Unitization.starMap φ.toNonUnitalStarAlgHom

@[simp] lemma GradedHom.unitization_inr (φ : A →⋆ᵍ D) (a : A) :
    φ.unitization (a : Unitization ℂ A) = ((φ a : D) : Unitization ℂ D) :=
  Unitization.starMap_inr _ a

lemma GradedHom.unitization_apply (φ : A →⋆ᵍ D) (x : Unitization ℂ A) :
    φ.unitization x = algebraMap ℂ (Unitization ℂ D) x.fst + ((φ x.snd : D) : Unitization ℂ D) := by
  induction x with
  | inl_add_inr r a => simp [GradedHom.unitization]

@[simp] lemma GradedHom.fst_unitization (φ : A →⋆ᵍ D) (x : Unitization ℂ A) :
    (φ.unitization x).fst = x.fst := by
  rw [φ.unitization_apply]; simp [Unitization.algebraMap_eq_inl]

@[simp] lemma GradedHom.snd_unitization (φ : A →⋆ᵍ D) (x : Unitization ℂ A) :
    (φ.unitization x).snd = φ x.snd := by
  rw [φ.unitization_apply]; simp [Unitization.algebraMap_eq_inl]

/-- The unital extension preserves the grading. -/
lemma GradedHom.unitization_grading (φ : A →⋆ᵍ D) (x : Unitization ℂ A) :
    φ.unitization (grading x) = grading (φ.unitization x) :=
  Unitization.ext (by simp) (by simp)

open AlgGradedTensor in
/-- The unital extensions of a graded-commuting pair graded-commute. -/
lemma GradedHom.GradedCommute.unitization {φ : A →⋆ᵍ D} {ψ : B →⋆ᵍ D}
    (h : GradedHom.GradedCommute φ ψ) : KoszulCommute φ.unitization ψ.unitization where
  even_left x y hx := by
    have key : ((ψ y.snd : D) : Unitization ℂ D) * ((φ x.snd : D) : Unitization ℂ D) =
        (φ x.snd : D) * (ψ y.snd : D) := by
      rw [← Unitization.inr_mul, ← Unitization.inr_mul,
        h.even_left _ _ (isEven_unitization_iff.mp hx)]
    rw [φ.unitization_apply, ψ.unitization_apply]
    exact (((Algebra.commute_algebraMap_left _ _).add_left
      ((Algebra.commute_algebraMap_right _ _).add_right key))).eq
  even_right x y hy := by
    have key : ((ψ y.snd : D) : Unitization ℂ D) * ((φ x.snd : D) : Unitization ℂ D) =
        (φ x.snd : D) * (ψ y.snd : D) := by
      rw [← Unitization.inr_mul, ← Unitization.inr_mul,
        h.even_right _ _ (isEven_unitization_iff.mp hy)]
    rw [φ.unitization_apply, ψ.unitization_apply]
    exact (((Algebra.commute_algebraMap_left _ _).add_left
      ((Algebra.commute_algebraMap_right _ _).add_right key))).eq
  odd_odd x y hx hy := by
    rw [hx.eq_inr_snd, hy.eq_inr_snd, φ.unitization_inr, ψ.unitization_inr,
      ← Unitization.inr_mul, ← Unitization.inr_mul,
      h.odd_odd _ _ (isOdd_unitization_iff.mp hx).2 (isOdd_unitization_iff.mp hy).2,
      Unitization.inr_neg]

end IndexTheory.HilbertModules

end
