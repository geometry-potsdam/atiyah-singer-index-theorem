/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Operators

@[expose] public section

/-!
# Direct sums: block-diagonal operators

Vault: `propositions/direct_sums_of_cycles.md`.

For graded Hilbert `A`-modules `E`, `F`: the block-diagonal operator `S ⊕ T ∈ 𝓛(E ⊕ F)`, the fact
that it is compact when `S`, `T` are (`S ⊕ T = ι₁ S ι₁⋆ + ι₂ T ι₂⋆` for the inclusions `ι₁`, `ι₂`),
and the direct sum `φ ⊕ φ'` of graded ⋆-homomorphisms into compact operators.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

/-! ### Block-diagonal operators -/

section DirectSum

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F]

/-- The block-diagonal operator `S ⊕ T : (e, f) ↦ (S e, T f)`, with adjoint `S⋆ ⊕ T⋆`. -/
def Adjointable.blockDiag (S : 𝓛[A](E)) (T : 𝓛[A](F)) : 𝓛[A](E ⊕[A] F) :=
  ⟨fun x => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S x.1, T x.2),
    fun x => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S.adjoint x.1, T.adjoint x.2),
    fun x y => by
      show unop (inner Aᵐᵒᵖ (S x.1) y.1 + inner Aᵐᵒᵖ (T x.2) y.2) =
        unop (inner Aᵐᵒᵖ x.1 (S.adjoint y.1) + inner Aᵐᵒᵖ x.2 (T.adjoint y.2))
      simp only [unop_add, unop_inner, Adjointable.hinner_adjoint]⟩

@[simp] lemma Adjointable.blockDiag_apply (S : 𝓛[A](E)) (T : 𝓛[A](F)) (x : E ⊕[A] F) :
    S.blockDiag T x = (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (S x.1, T x.2) := rfl

variable (A E F) in
/-- The inclusion `ι₁ : E → E ⊕ F`, `e ↦ (e, 0)`, with adjoint the projection `(e, f) ↦ e`. -/
def Adjointable.inl : 𝓛[A](E, E ⊕[A] F) :=
  ⟨fun e => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (e, 0), fun x => x.1, fun e x => by
    change unop (inner Aᵐᵒᵖ e x.1 + inner Aᵐᵒᵖ (0 : F) x.2) = unop (inner Aᵐᵒᵖ e x.1)
    simp⟩

variable (A E F) in
/-- The inclusion `ι₂ : F → E ⊕ F`, `f ↦ (0, f)`, with adjoint the projection `(e, f) ↦ f`. -/
def Adjointable.inr : 𝓛[A](F, E ⊕[A] F) :=
  ⟨fun f => (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).symm (0, f), fun x => x.2, fun f x => by
    change unop (inner Aᵐᵒᵖ (0 : E) x.1 + inner Aᵐᵒᵖ f x.2) = unop (inner Aᵐᵒᵖ f x.2)
    simp⟩

/-- `S ⊕ T = ι₁ S ι₁⋆ + ι₂ T ι₂⋆`. -/
lemma Adjointable.blockDiag_eq (S : 𝓛[A](E)) (T : 𝓛[A](F)) :
    S.blockDiag T = (inl A E F).comp (S.comp (inl A E F).adj) +
      (inr A E F).comp (T.comp (inr A E F).adj) := by
  ext x
  refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
  · change S x.1 = S x.1 + 0; rw [add_zero]
  · change T x.2 = 0 + T x.2; rw [zero_add]

/-- Vault `direct_sums_of_cycles`: `S ⊕ T` is compact if `S` and `T` are, since
`S ⊕ T = ι₁ S ι₁⋆ + ι₂ T ι₂⋆` and compact operators absorb adjointable maps on both sides. -/
lemma Adjointable.blockDiag_mem_compacts {S : 𝓛[A](E)} {T : 𝓛[A](F)}
    (hS : S ∈ 𝒦[A](E)) (hT : T ∈ 𝒦[A](F)) : S.blockDiag T ∈ 𝒦[A](E ⊕[A] F) := by
  rw [mem_compacts_iff, blockDiag_eq]
  exact add_mem
    (comp_mem_compactOperators_left _ (comp_mem_compactOperators_right hS _))
    (comp_mem_compactOperators_left _ (comp_mem_compactOperators_right hT _))

/-- The direct sum `φ ⊕ φ' : C → 𝒦(E ⊕ F)`, `f ↦ φ(f) ⊕ φ'(f)`, of graded ⋆-homomorphisms
(vault `direct_sums_of_cycles`, used with `C = 𝒮`). -/
def GradedHom.directSum (φ : C →⋆ᵍ 𝒦[A](E)) (φ' : C →⋆ᵍ 𝒦[A](F)) : C →⋆ᵍ 𝒦[A](E ⊕[A] F) where
  toFun f := ⟨(φ f : 𝓛[A](E)).blockDiag (φ' f : 𝓛[A](F)),
    Adjointable.blockDiag_mem_compacts (φ f).2 (φ' f).2⟩
  map_smul' c f := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ (c • f) : 𝓛[A](E)) x.1 = c • (φ f : 𝓛[A](E)) x.1; simp
    · change (φ' (c • f) : 𝓛[A](F)) x.2 = c • (φ' f : 𝓛[A](F)) x.2; simp
  map_zero' := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ 0 : 𝓛[A](E)) x.1 = 0; simp
    · change (φ' 0 : 𝓛[A](F)) x.2 = 0; simp
  map_add' f g := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ (f + g) : 𝓛[A](E)) x.1 = (φ f : 𝓛[A](E)) x.1 + (φ g : 𝓛[A](E)) x.1; simp
    · change (φ' (f + g) : 𝓛[A](F)) x.2 = (φ' f : 𝓛[A](F)) x.2 + (φ' g : 𝓛[A](F)) x.2; simp
  map_mul' f g := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ (f * g) : 𝓛[A](E)) x.1 = (φ f : 𝓛[A](E)) ((φ g : 𝓛[A](E)) x.1); simp
    · change (φ' (f * g) : 𝓛[A](F)) x.2 = (φ' f : 𝓛[A](F)) ((φ' g : 𝓛[A](F)) x.2); simp
  map_star' f := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ (star f) : 𝓛[A](E)) x.1 = (φ f : 𝓛[A](E)).adjoint x.1
      rw [map_star]; rfl
    · change (φ' (star f) : 𝓛[A](F)) x.2 = (φ' f : 𝓛[A](F)).adjoint x.2
      rw [map_star]; rfl
  map_grading' f := by
    apply Subtype.ext; ext x
    refine (WithCStarModule.equiv Aᵐᵒᵖ (E × F)).injective (Prod.ext ?_ ?_)
    · change (φ (grading f) : 𝓛[A](E)) x.1 =
        gradingOp A ((φ f : 𝓛[A](E)) (gradingOp A x.1))
      rw [GradedHom.map_grading]; rfl
    · change (φ' (grading f) : 𝓛[A](F)) x.2 =
        gradingOp A ((φ' f : 𝓛[A](F)) (gradingOp A x.2))
      rw [GradedHom.map_grading]; rfl

end DirectSum

end IndexTheory.HilbertModules

end
