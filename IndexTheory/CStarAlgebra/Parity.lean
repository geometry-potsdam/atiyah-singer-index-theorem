/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.GradedAlgebra

@[expose] public section

/-!
# Even and odd parts in a graded C⋆-algebra

Every element of a graded C⋆-algebra is the sum of its even part `a₀ = (a + ε(a)) / 2` and its
odd part `a₁ = (a - ε(a)) / 2`. Koszul signs `(-1)^{∂a ∂b}` are written with these parts, so that
formulas hold for all elements and not only for homogeneous ones.
-/

noncomputable section

namespace IndexTheory.HilbertModules

variable {A : Type*} [NonUnitalCStarAlgebra A] [Grading A]

/-! ### Even and odd elements -/

lemma IsEven.grading_eq {a : A} (ha : IsEven a) : grading a = a := ha

lemma IsOdd.grading_eq {a : A} (ha : IsOdd a) : grading a = -a := ha

lemma IsEven.zero : IsEven (0 : A) := map_zero _

lemma IsOdd.zero : IsOdd (0 : A) := by simp [IsOdd]

lemma IsEven.add {a b : A} (ha : IsEven a) (hb : IsEven b) : IsEven (a + b) := by
  simp only [IsEven, map_add, ha.grading_eq, hb.grading_eq]

lemma IsOdd.add {a b : A} (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a + b) := by
  simp only [IsOdd, map_add, ha.grading_eq, hb.grading_eq, neg_add]

lemma IsEven.smul {a : A} (ha : IsEven a) (c : ℂ) : IsEven (c • a) := by
  simp only [IsEven, map_smul, ha.grading_eq]

lemma IsOdd.smul {a : A} (ha : IsOdd a) (c : ℂ) : IsOdd (c • a) := by
  simp only [IsOdd, map_smul, ha.grading_eq, smul_neg]

lemma IsEven.neg {a : A} (ha : IsEven a) : IsEven (-a) := by
  simp only [IsEven, map_neg, ha.grading_eq]

lemma IsOdd.neg {a : A} (ha : IsOdd a) : IsOdd (-a) := by
  simp only [IsOdd, map_neg, ha.grading_eq]

lemma IsEven.star {a : A} (ha : IsEven a) : IsEven (star a) := by
  simp only [IsEven, map_star, ha.grading_eq]

lemma IsOdd.star {a : A} (ha : IsOdd a) : IsOdd (star a) := by
  simp only [IsOdd, map_star, ha.grading_eq, star_neg]

lemma IsEven.mul {a b : A} (ha : IsEven a) (hb : IsEven b) : IsEven (a * b) := by
  simp only [IsEven, map_mul, ha.grading_eq, hb.grading_eq]

lemma IsOdd.mul {a b : A} (ha : IsOdd a) (hb : IsOdd b) : IsEven (a * b) := by
  simp only [IsEven, map_mul, ha.grading_eq, hb.grading_eq, neg_mul_neg]

lemma IsEven.mul_isOdd {a b : A} (ha : IsEven a) (hb : IsOdd b) : IsOdd (a * b) := by
  simp only [IsOdd, map_mul, ha.grading_eq, hb.grading_eq, mul_neg]

lemma IsOdd.mul_isEven {a b : A} (ha : IsOdd a) (hb : IsEven b) : IsOdd (a * b) := by
  simp only [IsOdd, map_mul, ha.grading_eq, hb.grading_eq, neg_mul]

lemma IsEven.isEven_grading {a : A} (ha : IsEven a) : IsEven (grading a) := by
  rwa [ha.grading_eq]

lemma IsOdd.isOdd_grading {a : A} (ha : IsOdd a) : IsOdd (grading a) := by
  rw [ha.grading_eq]; exact ha.neg

/-- An element that is both even and odd vanishes. -/
lemma eq_zero_of_isEven_of_isOdd {a : A} (he : IsEven a) (ho : IsOdd a) : a = 0 := by
  have h : a = -a := he.symm.trans ho
  have h2 : (2 : ℂ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel a
  simpa using h2

/-! ### Even and odd parts -/

/-- The even part `a₀ = (a + ε(a)) / 2`. -/
def Grading.evenPart (a : A) : A := (2⁻¹ : ℂ) • (a + grading a)

/-- The odd part `a₁ = (a - ε(a)) / 2`. -/
def Grading.oddPart (a : A) : A := (2⁻¹ : ℂ) • (a - grading a)

namespace Grading

lemma evenPart_add_oddPart (a : A) : evenPart a + oddPart a = a := by
  rw [evenPart, oddPart, ← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul]
  norm_num

lemma isEven_evenPart (a : A) : IsEven (evenPart a) := by
  simp only [IsEven, evenPart, map_smul, map_add, grading_grading, add_comm]

lemma isOdd_oddPart (a : A) : IsOdd (oddPart a) := by
  simp only [IsOdd, oddPart, map_smul, map_sub, grading_grading, ← smul_neg, neg_sub]

lemma evenPart_of_isEven {a : A} (h : IsEven a) : evenPart a = a := by
  rw [evenPart, h.grading_eq, ← two_smul ℂ a, smul_smul]; norm_num

lemma oddPart_of_isEven {a : A} (h : IsEven a) : oddPart a = 0 := by
  rw [oddPart, h.grading_eq, sub_self, smul_zero]

lemma evenPart_of_isOdd {a : A} (h : IsOdd a) : evenPart a = 0 := by
  rw [evenPart, h.grading_eq, add_neg_cancel, smul_zero]

lemma oddPart_of_isOdd {a : A} (h : IsOdd a) : oddPart a = a := by
  rw [oddPart, h.grading_eq, sub_neg_eq_add, ← two_smul ℂ a, smul_smul]; norm_num

@[simp] lemma grading_evenPart (a : A) : grading (evenPart a) = evenPart a := isEven_evenPart a

@[simp] lemma grading_oddPart (a : A) : grading (oddPart a) = -oddPart a := isOdd_oddPart a

lemma evenPart_sub_oddPart (a : A) : evenPart a - oddPart a = grading a := by
  nth_rewrite 3 [← evenPart_add_oddPart a]
  rw [map_add, grading_evenPart, grading_oddPart, sub_eq_add_neg]

@[simp] lemma evenPart_zero : evenPart (0 : A) = 0 := by simp [evenPart]

@[simp] lemma oddPart_zero : oddPart (0 : A) = 0 := by simp [oddPart]

lemma evenPart_add (a b : A) : evenPart (a + b) = evenPart a + evenPart b := by
  simp only [evenPart, map_add, ← smul_add]; congr 1; abel

lemma oddPart_add (a b : A) : oddPart (a + b) = oddPart a + oddPart b := by
  simp only [oddPart, map_add, ← smul_add]; congr 1; abel

lemma evenPart_smul (c : ℂ) (a : A) : evenPart (c • a) = c • evenPart a := by
  simp only [evenPart, map_smul, ← smul_add, smul_comm c]

lemma oddPart_smul (c : ℂ) (a : A) : oddPart (c • a) = c • oddPart a := by
  simp only [oddPart, map_smul, ← smul_sub, smul_comm c]

lemma evenPart_star (a : A) : evenPart (star a) = star (evenPart a) := by
  simp [evenPart, map_star, star_smul]

lemma oddPart_star (a : A) : oddPart (star a) = star (oddPart a) := by
  simp [oddPart, map_star, star_smul]

lemma evenPart_grading (a : A) : evenPart (grading a) = evenPart a := by
  simp only [evenPart, grading_grading, add_comm]

lemma oddPart_grading (a : A) : oddPart (grading a) = -oddPart a := by
  simp only [oddPart, grading_grading, ← smul_neg, neg_sub]

/-- The even part as a linear map. -/
def evenPartₗ : A →ₗ[ℂ] A where
  toFun := evenPart
  map_add' := evenPart_add
  map_smul' := evenPart_smul

/-- The odd part as a linear map. -/
def oddPartₗ : A →ₗ[ℂ] A where
  toFun := oddPart
  map_add' := oddPart_add
  map_smul' := oddPart_smul

/-- The grading as a linear map. -/
def gradingₗ : A →ₗ[ℂ] A where
  toFun := grading
  map_add' := map_add _
  map_smul' := map_smul _

@[simp] lemma gradingₗ_apply (a : A) : gradingₗ a = grading a := rfl

@[simp] lemma evenPartₗ_apply (a : A) : evenPartₗ a = evenPart a := rfl

@[simp] lemma oddPartₗ_apply (a : A) : oddPartₗ a = oddPart a := rfl

end Grading

/-- To prove an additive property for all elements it suffices to prove it for even and for odd
elements. -/
lemma Grading.induction_parity {P : A → Prop} (heven : ∀ a, IsEven a → P a)
    (hodd : ∀ a, IsOdd a → P a) (hadd : ∀ a b, P a → P b → P (a + b)) (a : A) : P a := by
  rw [← Grading.evenPart_add_oddPart a]
  exact hadd _ _ (heven _ (Grading.isEven_evenPart a)) (hodd _ (Grading.isOdd_oddPart a))

/-! ### Graded ⋆-homomorphisms and parity -/

section GradedHom

variable {B C A' B' C' : Type*} [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra C]
  [Grading C] [NonUnitalCStarAlgebra A'] [Grading A'] [NonUnitalCStarAlgebra B'] [Grading B']
  [NonUnitalCStarAlgebra C'] [Grading C']

lemma IsEven.map (f : A →⋆ᵍ B) {a : A} (ha : IsEven a) : IsEven (f a) := by
  rw [IsEven, ← f.map_grading, ha.grading_eq]

lemma IsOdd.map (f : A →⋆ᵍ B) {a : A} (ha : IsOdd a) : IsOdd (f a) := by
  rw [IsOdd, ← f.map_grading, ha.grading_eq, map_neg]

namespace GradedHom.GradedCommute

variable {φ : A →⋆ᵍ C} {ψ : B →⋆ᵍ C}

/-- Graded commutation is preserved by precomposition. -/
lemma comp {φ : A' →⋆ᵍ C} {ψ : B' →⋆ᵍ C} (h : GradedHom.GradedCommute φ ψ) (α : A →⋆ᵍ A')
    (β : B →⋆ᵍ B') : GradedHom.GradedCommute (φ.comp α) (ψ.comp β) where
  even_left _ _ ha := h.even_left _ _ (ha.map α)
  even_right _ _ hb := h.even_right _ _ (hb.map β)
  odd_odd _ _ ha hb := h.odd_odd _ _ (ha.map α) (hb.map β)

/-- Graded commutation is preserved by postcomposition. -/
lemma map (h : GradedHom.GradedCommute φ ψ) (ρ : C →⋆ᵍ C') :
    GradedHom.GradedCommute (ρ.comp φ) (ρ.comp ψ) where
  even_left a b ha := by simp only [GradedHom.comp_apply, ← map_mul, h.even_left a b ha]
  even_right a b hb := by simp only [GradedHom.comp_apply, ← map_mul, h.even_right a b hb]
  odd_odd a b ha hb := by simp only [GradedHom.comp_apply, ← map_mul, h.odd_odd a b ha hb, map_neg]

/-- Graded commutation is symmetric. -/
lemma symm (h : GradedHom.GradedCommute φ ψ) : GradedHom.GradedCommute ψ φ where
  even_left b a hb := (h.even_right a b hb).symm
  even_right b a ha := (h.even_left a b ha).symm
  odd_odd b a hb ha := by rw [h.odd_odd a b ha hb, neg_neg]

/-- Commuting an odd element to the right applies the grading. -/
lemma odd_right (h : GradedHom.GradedCommute φ ψ) (a : A) {b : B} (hb : IsOdd b) :
    ψ b * φ a = φ (grading a) * ψ b := by
  induction a using Grading.induction_parity with
  | heven a ha => rw [ha.grading_eq, h.even_left a b ha]
  | hodd a ha => rw [ha.grading_eq, h.odd_odd a b ha hb, map_neg, neg_mul]
  | hadd a a' ha ha' => rw [map_add, map_add, mul_add, ha, ha', map_add, add_mul]

/-- The Koszul commutation rule without homogeneity assumptions:
`ψ(b) φ(a) = φ(a) ψ(b₀) + φ(ε(a)) ψ(b₁)`. -/
lemma mul_comm' (h : GradedHom.GradedCommute φ ψ) (a : A) (b : B) :
    ψ b * φ a = φ a * ψ (Grading.evenPart b) + φ (grading a) * ψ (Grading.oddPart b) := by
  nth_rewrite 1 [← Grading.evenPart_add_oddPart b]
  rw [map_add, add_mul, h.even_right a _ (Grading.isEven_evenPart b),
    h.odd_right a (Grading.isOdd_oddPart b)]

/-- Commuting an odd element to the left applies the grading. -/
lemma odd_left (h : GradedHom.GradedCommute φ ψ) {a : A} (ha : IsOdd a) (b : B) :
    ψ b * φ a = φ a * ψ (grading b) := by
  induction b using Grading.induction_parity with
  | heven b hb => rw [hb.grading_eq, h.even_right a b hb]
  | hodd b hb => rw [hb.grading_eq, h.odd_odd a b ha hb, map_neg, mul_neg]
  | hadd b b' hb hb' => rw [map_add, map_add, add_mul, hb, hb', map_add, mul_add]

/-- The Koszul commutation rule, decomposing the left factor:
`ψ(b) φ(a) = φ(a₀) ψ(b) + φ(a₁) ψ(ε(b))`. -/
lemma mul_comm'' (h : GradedHom.GradedCommute φ ψ) (a : A) (b : B) :
    ψ b * φ a = φ (Grading.evenPart a) * ψ b + φ (Grading.oddPart a) * ψ (grading b) := by
  nth_rewrite 1 [← Grading.evenPart_add_oddPart a]
  rw [map_add, mul_add, h.even_left _ b (Grading.isEven_evenPart a),
    h.odd_left (Grading.isOdd_oddPart a) b]

end GradedHom.GradedCommute

end GradedHom

end IndexTheory.HilbertModules

end
