/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.IdealModules

@[expose] public section

/-!
# Pushforwards of essential embeddings

* `EvenIsometry.tensor ι j : E₀ ⊗_ι F → E ⊗_ι F`, `x ⊗ y ↦ j(x) ⊗ y`, for an even isometry
  `j : E₀ → E` (vault `interior_tensor_product_isomorphisms`, part 5).
* `Cycle.EssEmb.pushforward`: if `r ≼ z` then `ψ_* r ≼ ψ_* z`.
* `Cycle.Nondegenerate.pushforward`: the pushforward of a nondegenerate cycle is nondegenerate.
-/

open scoped RightActions CStarAlgebra TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.HilbertModules

open InteriorTensor MulOpposite

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E₀ E F : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [SMul Aᵐᵒᵖ E₀] [CStarModule Aᵐᵒᵖ E₀]
  [CompleteSpace E₀] [GradedHilbertModule A E₀]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]

namespace EvenIsometry

variable (ι : A →⋆ᵍ 𝓛[B](F)) (j : EvenIsometry A E₀ E)

/-- `x ⊗ y ↦ j(x) ⊗ y` on the algebraic tensor product. -/
def tensorLinear : E₀ ⊗[ℂ] F →ₗ[ℂ] E ⊗_[ι] F :=
  TensorProduct.lift ((tmulₗ ι).comp j.toLinearMap)

@[simp] lemma tensorLinear_tmul (x : E₀) (y : F) :
    tensorLinear ι j (x ⊗ₜ y) = tmul ι (j x) y := rfl

lemma tensorLinear_hinner (z w : E₀ ⊗[ℂ] F) :
    ⟪tensorLinear ι j z, tensorLinear ι j w⟫_[B] = tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp [hz, hz']
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [_root_.map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul x' y' => rw [tensorLinear_tmul, tensorLinear_tmul, hinner_tmul, tinner_tmul,
        j.hinner_map]

lemma tensorLinear_rightAct (b : B) (z : E₀ ⊗[ℂ] F) :
    tensorLinear ι j (rightAct b z) = tensorLinear ι j z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [_root_.map_add, _root_.map_add, hz, hz', _root_.map_add, smul_op_add]
  | tmul x y => rw [rightAct_tmul, tensorLinear_tmul, tensorLinear_tmul, tmul_smul_op]

lemma tensorLinear_gradingTensor (z : E₀ ⊗[ℂ] F) :
    tensorLinear ι j (gradingTensor A B z) = gradingOp B (tensorLinear ι j z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [_root_.map_add, _root_.map_add, hz, hz', _root_.map_add (tensorLinear ι j)]
    exact ((gradingOp B (E := E ⊗_[ι] F)).map_add _ _).symm
  | tmul x y =>
    change tmul ι (j (gradingOp A x)) (gradingOp B y) = gradingOp B (tmul ι (j x) y)
    rw [gradingOp_tmul, j.map_gradingOp]

/-- The even isometry `j ⊗ 1 : E₀ ⊗_ι F → E ⊗_ι F`, `x ⊗ y ↦ j(x) ⊗ y`. -/
def tensor : EvenIsometry B (E₀ ⊗_[ι] F) (E ⊗_[ι] F) where
  toLinearMap := (lift ι (tensorLinear ι j) (tensorLinear_hinner ι j)).toLinearMap
  map_smul_op' u b := lift_smul_op ι _ _ (tensorLinear_rightAct ι j) u b
  hinner_map' := hinner_lift ι _ _
  map_gradingOp' := lift_gradingOp ι _ _ (tensorLinear_gradingTensor ι j)

@[simp] lemma tensor_tmul (x : E₀) (y : F) : tensor ι j (tmul ι x y) = tmul ι (j x) y :=
  lift_tmul ι _ _ x y

end EvenIsometry

end IndexTheory.HilbertModules

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules InteriorTensor

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- If the span of `T ⊆ E` is dense, the simple tensors `x ⊗ b`, `x ∈ T`, span a dense subspace
of `E ⊗_ψ B`. -/
lemma dense_span_tmul_of_dense (ψ : A →⋆ᵍ B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    [GradedHilbertModule A E] {T : Set E} (hT : Dense (Submodule.span ℂ T : Set E)) :
    Dense (Submodule.span ℂ (Set.range fun p : T × B =>
      tmul (leftMulHom.comp ψ) (p.1 : E) p.2) : Set (E ⊗_[leftMulHom.comp ψ] B)) := by
  set S : Set (E ⊗_[leftMulHom.comp ψ] B) :=
    Set.range fun p : T × B => tmul (leftMulHom.comp ψ) (p.1 : E) p.2
  have h1 : ∀ (x : E) (b : B), tmul (leftMulHom.comp ψ) x b ∈
      (Submodule.span ℂ S).topologicalClosure := fun x b =>
    mem_of_dense_span hT (Submodule.isClosed_topologicalClosure _)
      ((tmulₗ (leftMulHom.comp ψ)).flip b) (continuous_tmul_left ψ b)
      (fun t ht => Submodule.le_topologicalClosure (Submodule.span ℂ S)
        (Submodule.subset_span (show tmul (leftMulHom.comp ψ) t b ∈ S from
          ⟨(⟨t, ht⟩, b), rfl⟩))) x
  intro v
  have h2 := mem_of_dense_span (dense_span_tmul (leftMulHom.comp ψ))
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)) LinearMap.id continuous_id
    (by rintro _ ⟨⟨x, b⟩, rfl⟩; exact h1 x b) v
  rw [← Submodule.topologicalClosure_coe]
  exact h2

namespace Cycle

variable {r z : Cycle A}

/-- If `z.φ = j_* ∘ r.φ`, then `(ψ_* z).φ = (j ⊗ 1)_* ∘ (ψ_* r).φ`. -/
theorem eq_embCompacts_tensor (ψ : A →⋆ᵍ B) {j : EvenIsometry A r.E z.E}
    (hj : ∀ f, z.φ f = j.embCompacts (r.φ f)) (f : 𝒮) :
    (z.pushforward ψ).φ f =
      (EvenIsometry.tensor (leftMulHom.comp ψ) j).embCompacts ((r.pushforward ψ).φ f) := by
  have hop : ∀ f, z.op f = (j.embCompacts (r.φ f) : 𝓛[A](z.E)) := fun f =>
    congrArg Subtype.val (hj f)
  refine eq_embCompacts_of_comm_range (r := r.pushforward ψ) (z := z.pushforward ψ)
    (EvenIsometry.tensor (leftMulHom.comp ψ) j)
    (fun f u => ?_) (fun f v => ?_) f
  · -- both sides are continuous and linear in `u`; compare on simple tensors
    have hlin := ext_of_tmul (leftMulHom.comp ψ)
      (((z.pushforward ψ).op f).toLinearMap ∘ₗ
        (EvenIsometry.tensor (leftMulHom.comp ψ) j).toLinearMap)
      ((EvenIsometry.tensor (leftMulHom.comp ψ) j).toLinearMap ∘ₗ
        ((r.pushforward ψ).op f).toLinearMap)
      (((z.pushforward ψ).op f).continuous.comp
        (EvenIsometry.tensor (leftMulHom.comp ψ) j).continuous)
      ((EvenIsometry.tensor (leftMulHom.comp ψ) j).continuous.comp
        ((r.pushforward ψ).op f).continuous)
      (fun x b => by
        change tensorOne (leftMulHom.comp ψ) (z.op f)
            (EvenIsometry.tensor (leftMulHom.comp ψ) j (tmul (leftMulHom.comp ψ) x b)) =
          EvenIsometry.tensor (leftMulHom.comp ψ) j
            (tensorOne (leftMulHom.comp ψ) (r.op f) (tmul (leftMulHom.comp ψ) x b))
        rw [EvenIsometry.tensor_tmul, tensorOne_tmul, tensorOne_tmul, EvenIsometry.tensor_tmul,
          hop, EvenIsometry.embCompacts_apply])
    exact congrArg (fun L => L u) hlin
  · refine mem_of_dense_span (dense_span_tmul (leftMulHom.comp ψ))
      (p := LinearMap.range (EvenIsometry.tensor (leftMulHom.comp ψ) j).toLinearMap)
      (by rw [LinearMap.coe_range]; exact EvenIsometry.isClosed_range _)
      ((z.pushforward ψ).op f).toLinearMap ((z.pushforward ψ).op f).continuous ?_ v
    rintro _ ⟨⟨e, b⟩, rfl⟩
    obtain ⟨e₀, he₀⟩ := j.embCompacts_mem_range (r.φ f) e
    refine ⟨tmul (leftMulHom.comp ψ) e₀ b, ?_⟩
    change EvenIsometry.tensor (leftMulHom.comp ψ) j (tmul (leftMulHom.comp ψ) e₀ b) =
      tensorOne (leftMulHom.comp ψ) (z.op f) (tmul (leftMulHom.comp ψ) e b)
    rw [EvenIsometry.tensor_tmul, tensorOne_tmul, hop, he₀]

/-- If `r ≼ z` then `ψ_* r ≼ ψ_* z`, by `j ⊗ 1`. -/
theorem EssEmb.pushforward (ψ : A →⋆ᵍ B) (h : r.EssEmb z) :
    (r.pushforward ψ).EssEmb (z.pushforward ψ) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨_, eq_embCompacts_tensor ψ hj⟩

/-- The pushforward of a nondegenerate cycle is nondegenerate. -/
theorem Nondegenerate.pushforward (ψ : A →⋆ᵍ B) (hr : r.Nondegenerate) :
    (r.pushforward ψ).Nondegenerate := by
  refine (dense_span_tmul_of_dense ψ hr).mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨⟨_, ⟨f, e⟩, rfl⟩, b⟩, rfl⟩
  exact ⟨(f, tmul (leftMulHom.comp ψ) e b), tensorOne_tmul _ _ _ _⟩

end Cycle

end IndexTheory.KTheory

end
