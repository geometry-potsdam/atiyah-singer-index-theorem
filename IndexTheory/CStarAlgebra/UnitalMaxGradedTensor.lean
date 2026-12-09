/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.AlgGradedTensor
public import IndexTheory.CStarAlgebra.CStarSeminorm

@[expose] public section

/-!
# The maximal graded tensor product of unital graded C⋆-algebras

Vault: `statements/maximal_graded_tensor_product_construction.md`.

For unital graded C⋆-algebras `A, B`:

* `AlgGradedTensor.maxSeminorm A B` is the **maximal C⋆-seminorm** on `A ⊙̂ B`: the supremum of all
  C⋆-seminorms `q` with `q(a ⊙̂ 1) ≤ ‖a‖` and `q(1 ⊙̂ b) ≤ ‖b‖`. Every unital ⋆-homomorphism
  `F : A ⊙̂ B → D` into a C⋆-algebra gives such a seminorm `‖F(·)‖`
  (`AlgGradedTensor.comap_mem_admissible`), so this is the supremum over all graded-commuting
  pairs of the vault. It is a supremum over a *set* in the universe of `A ⊙̂ B`.
* `UnitalMaxGradedTensor A B` is the completion, a graded unital C⋆-algebra in
  `Type (max uA uB)`, with graded-commuting unital factor maps `inl`, `inr`.
* `UnitalMaxGradedTensor.lift φ ψ h` is the universal product map into a unital C⋆-algebra in
  **any universe**, for unital ⋆-homomorphisms with graded-commuting images.
-/

noncomputable section

namespace IndexTheory.HilbertModules

universe uA uB

variable (A : Type uA) (B : Type uB) [CStarAlgebra A] [Grading A] [CStarAlgebra B] [Grading B]

namespace AlgGradedTensor

/-- The C⋆-seminorms on `A ⊙̂ B` that are bounded by the norms of `A` and `B` on the factors. -/
def admissible : Set (CStarSeminorm (A ⊙̂ B)) :=
  {q | (∀ a, q (inl A B a) ≤ ‖a‖) ∧ ∀ b, q (inr A B b) ≤ ‖b‖}

lemma zero_mem_admissible : (0 : CStarSeminorm (A ⊙̂ B)) ∈ admissible A B :=
  ⟨fun a => norm_nonneg a, fun b => norm_nonneg b⟩

variable {A B} in
lemma admissible_tmul_le {q : CStarSeminorm (A ⊙̂ B)} (hq : q ∈ admissible A B) (a : A) (b : B) :
    q (tmul a b) ≤ ‖a‖ * ‖b‖ := by
  rw [← inl_mul_inr]
  exact (q.mul_le _ _).trans (mul_le_mul (hq.1 a) (hq.2 b) (q.nonneg _) (norm_nonneg a))

lemma admissible_bddAbove (x : A ⊙̂ B) :
    BddAbove (Set.range fun q : admissible A B => (q : CStarSeminorm (A ⊙̂ B)) x) := by
  have h : ∃ M, ∀ q ∈ admissible A B, q x ≤ M := by
    induction x using induction_on with
    | htmul a b => exact ⟨‖a‖ * ‖b‖, fun q hq => admissible_tmul_le hq a b⟩
    | hadd x y hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      exact ⟨M + N, fun q hq => (q.add_le x y).trans (add_le_add (hM q hq) (hN q hq))⟩
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM q q.2⟩

/-- The **maximal C⋆-seminorm** on `A ⊙̂ B`. -/
def maxSeminorm : CStarSeminorm (A ⊙̂ B) :=
  CStarSeminorm.sSup (admissible A B) ⟨0, zero_mem_admissible A B⟩ (admissible_bddAbove A B)

variable {A B}

lemma le_maxSeminorm {q : CStarSeminorm (A ⊙̂ B)} (hq : q ∈ admissible A B) (x : A ⊙̂ B) :
    q x ≤ maxSeminorm A B x :=
  CStarSeminorm.le_sSup _ _ hq x

lemma maxSeminorm_le {x : A ⊙̂ B} {M : ℝ} (h : ∀ q ∈ admissible A B, q x ≤ M) :
    maxSeminorm A B x ≤ M :=
  CStarSeminorm.sSup_le _ _ h

lemma maxSeminorm_mem_admissible : maxSeminorm A B ∈ admissible A B :=
  ⟨fun a => maxSeminorm_le fun _ hq => hq.1 a, fun b => maxSeminorm_le fun _ hq => hq.2 b⟩

lemma maxSeminorm_tmul_le (a : A) (b : B) : maxSeminorm A B (tmul a b) ≤ ‖a‖ * ‖b‖ :=
  admissible_tmul_le maxSeminorm_mem_admissible a b

/-- The seminorm of a unital ⋆-homomorphism into a C⋆-algebra is admissible. -/
lemma comap_mem_admissible {D : Type*} [CStarAlgebra D] (F : A ⊙̂ B →⋆ₐ[ℂ] D) :
    CStarSeminorm.comap F ∈ admissible A B :=
  ⟨fun a => NonUnitalStarAlgHom.norm_apply_le (F.comp (inl A B)) a,
    fun b => NonUnitalStarAlgHom.norm_apply_le (F.comp (inr A B)) b⟩

lemma comp_gradingHom_mem_admissible {q : CStarSeminorm (A ⊙̂ B)} (hq : q ∈ admissible A B) :
    q.comp (gradingHom A B) ∈ admissible A B :=
  ⟨fun a => by
    rw [CStarSeminorm.comp_apply, gradingHom_inl]
    exact (hq.1 _).trans_eq (norm_grading a),
   fun b => by
    rw [CStarSeminorm.comp_apply, gradingHom_inr]
    exact (hq.2 _).trans_eq (norm_grading b)⟩

lemma maxSeminorm_gradingHom_le (x : A ⊙̂ B) :
    maxSeminorm A B (gradingHom A B x) ≤ maxSeminorm A B x :=
  maxSeminorm_le fun _ hq => le_maxSeminorm (comp_gradingHom_mem_admissible hq) x

end AlgGradedTensor

open AlgGradedTensor

/-- The **maximal graded tensor product** of unital graded C⋆-algebras: the completion of the
algebraic graded tensor product `A ⊙̂ B` in its maximal C⋆-seminorm. -/
abbrev UnitalMaxGradedTensor : Type (max uA uB) := (maxSeminorm A B).Completion

namespace UnitalMaxGradedTensor

/-- The canonical map `A ⊙̂ B → A ⊗̂ B`. -/
def ofAlg : A ⊙̂ B →⋆ₐ[ℂ] UnitalMaxGradedTensor A B := (maxSeminorm A B).toCompl

/-- The left factor map `a ↦ a ⊗̂ 1`. -/
def inl : A →⋆ₐ[ℂ] UnitalMaxGradedTensor A B := (ofAlg A B).comp (AlgGradedTensor.inl A B)

/-- The right factor map `b ↦ 1 ⊗̂ b`. -/
def inr : B →⋆ₐ[ℂ] UnitalMaxGradedTensor A B := (ofAlg A B).comp (AlgGradedTensor.inr A B)

variable {A B}

lemma inl_eq (a : A) : inl A B a = ofAlg A B (AlgGradedTensor.inl A B a) := rfl

lemma inr_eq (b : B) : inr A B b = ofAlg A B (AlgGradedTensor.inr A B b) := rfl

lemma ofAlg_tmul (a : A) (b : B) : ofAlg A B (tmul a b) = inl A B a * inr A B b := by
  rw [← AlgGradedTensor.inl_mul_inr, map_mul, inl_eq, inr_eq]

@[simp] lemma norm_ofAlg (x : A ⊙̂ B) : ‖ofAlg A B x‖ = maxSeminorm A B x :=
  (maxSeminorm A B).norm_toCompl x

/-- A closed property that holds on the image of `A ⊙̂ B` holds on `A ⊗̂ B`. -/
theorem induction_on {P : UnitalMaxGradedTensor A B → Prop} (hP : IsClosed {z | P z})
    (h : ∀ x, P (ofAlg A B x)) (z : UnitalMaxGradedTensor A B) : P z :=
  (maxSeminorm A B).induction_on hP h z

/-- The factor maps graded-commute. -/
lemma koszulCommute_inl_inr : KoszulCommute (inl A B) (inr A B) where
  even_left a b ha := by
    rw [inl_eq, inr_eq, ← map_mul, ← map_mul,
      AlgGradedTensor.koszulCommute_inl_inr.even_left a b ha]
  even_right a b hb := by
    rw [inl_eq, inr_eq, ← map_mul, ← map_mul,
      AlgGradedTensor.koszulCommute_inl_inr.even_right a b hb]
  odd_odd a b ha hb := by
    rw [inl_eq, inr_eq, ← map_mul, ← map_mul,
      AlgGradedTensor.koszulCommute_inl_inr.odd_odd a b ha hb, map_neg]

/-! ### The universal property -/

section Lift

variable {D : Type*} [CStarAlgebra D] (φ : A →⋆ₐ[ℂ] D) (ψ : B →⋆ₐ[ℂ] D) (h : KoszulCommute φ ψ)

/-- The **universal product map** `a ⊗̂ b ↦ φ(a) ψ(b)` into a unital C⋆-algebra `D` (in any
universe), for unital ⋆-homomorphisms with graded-commuting images. -/
def lift : UnitalMaxGradedTensor A B →⋆ₐ[ℂ] D :=
  (maxSeminorm A B).lift (AlgGradedTensor.lift φ ψ h) fun x =>
    le_maxSeminorm (comap_mem_admissible (AlgGradedTensor.lift φ ψ h)) x

@[simp] lemma lift_ofAlg (x : A ⊙̂ B) : lift φ ψ h (ofAlg A B x) = AlgGradedTensor.lift φ ψ h x :=
  (maxSeminorm A B).lift_toCompl _ _ x

@[simp] lemma lift_inl (a : A) : lift φ ψ h (inl A B a) = φ a := by
  rw [inl_eq, lift_ofAlg, AlgGradedTensor.inl_apply, AlgGradedTensor.lift_tmul, map_one, mul_one]

@[simp] lemma lift_inr (b : B) : lift φ ψ h (inr A B b) = ψ b := by
  rw [inr_eq, lift_ofAlg, AlgGradedTensor.inr_apply, AlgGradedTensor.lift_tmul, map_one, one_mul]

end Lift

/-- Two unital ⋆-homomorphisms on `A ⊗̂ B` that agree on the factors are equal. -/
theorem hom_ext {D : Type*} [CStarAlgebra D] {F G : UnitalMaxGradedTensor A B →⋆ₐ[ℂ] D}
    (hl : ∀ a, F (inl A B a) = G (inl A B a)) (hr : ∀ b, F (inr A B b) = G (inr A B b)) :
    F = G :=
  CStarSeminorm.hom_ext _ fun x => by
    change F (ofAlg A B x) = G (ofAlg A B x)
    induction x using AlgGradedTensor.induction_on with
    | htmul a b => rw [ofAlg_tmul, map_mul, map_mul, hl, hr]
    | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-! ### The grading -/

variable (A B) in
/-- The grading `ε_A ⊗̂ ε_B` as a unital ⋆-homomorphism. -/
def gradingHom : UnitalMaxGradedTensor A B →⋆ₐ[ℂ] UnitalMaxGradedTensor A B :=
  (maxSeminorm A B).lift ((ofAlg A B).comp (AlgGradedTensor.gradingHom A B)) fun x => by
    rw [StarAlgHom.comp_apply, norm_ofAlg]
    exact maxSeminorm_gradingHom_le x

lemma gradingHom_ofAlg (x : A ⊙̂ B) :
    gradingHom A B (ofAlg A B x) = ofAlg A B (AlgGradedTensor.gradingHom A B x) :=
  (maxSeminorm A B).lift_toCompl _ _ x

instance : Grading (UnitalMaxGradedTensor A B) where
  grading := (gradingHom A B).toNonUnitalStarAlgHom
  grading_grading z := by
    have h : (gradingHom A B).comp (gradingHom A B) = StarAlgHom.id ℂ _ :=
      CStarSeminorm.hom_ext _ fun x => by
        change gradingHom A B (gradingHom A B (ofAlg A B x)) = ofAlg A B x
        rw [gradingHom_ofAlg, gradingHom_ofAlg, AlgGradedTensor.gradingHom_gradingHom]
    exact DFunLike.congr_fun h z

lemma grading_apply (z : UnitalMaxGradedTensor A B) : grading z = gradingHom A B z := rfl

@[simp] lemma grading_ofAlg (x : A ⊙̂ B) :
    grading (ofAlg A B x) = ofAlg A B (AlgGradedTensor.gradingHom A B x) :=
  gradingHom_ofAlg x

@[simp] lemma grading_inl (a : A) : grading (inl A B a) = inl A B (grading a) := by
  rw [inl_eq, grading_ofAlg, AlgGradedTensor.gradingHom_inl, inl_eq]

@[simp] lemma grading_inr (b : B) : grading (inr A B b) = inr A B (grading b) := by
  rw [inr_eq, grading_ofAlg, AlgGradedTensor.gradingHom_inr, inr_eq]

end UnitalMaxGradedTensor

end IndexTheory.HilbertModules

end
