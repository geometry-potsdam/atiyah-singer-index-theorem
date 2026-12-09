/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.ClosedRange
public import IndexTheory.KTheory.PushforwardEmbedding

@[expose] public section

/-!
# The pushforward along a surjection is surjective on compact operators

Vault: `statements/pushforward_along_surjections.md`, item 1.

For a surjective graded ⋆-homomorphism `π : A → B` and a graded Hilbert `A`-module `N`:

* `tensorOne_θ`: `θ_{xa, ya'} ⊗ 1 = θ_{x ⊗ π(a), y ⊗ π(a')}`.
* `surjective_pushforwardCompacts`: `T ↦ T ⊗ 1` maps `𝒦_A(N)` onto `𝒦_B(N ⊗_π B)`. Its range
  contains the `θ_{u,v}` for simple tensors `u`, `v`, hence is dense, and a ⋆-homomorphism with
  dense range is surjective (`NonUnitalStarAlgHom.surjective_of_denseRange`).
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules InteriorTensor MulOpposite

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule B G]

/-- `u ↦ θ_{u,v}` as a linear map. -/
def θₗ (v : G) : G →ₗ[ℂ] 𝓛[B](G) where
  toFun u := θ B u v
  map_add' u u' := Adjointable.ext fun _ => smul_op_add u u' _
  map_smul' c u := Adjointable.ext fun _ => smul_op_smul_complex c u _

lemma continuous_θₗ (v : G) : Continuous (θₗ (B := B) v) :=
  AddMonoidHomClass.continuous_of_bound (θₗ (B := B) v) ‖v‖ fun u => by
    rw [mul_comm]; exact EvenIsometry.norm_θ_le u v

variable (π : A →⋆ᵍ B) {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N] [CompleteSpace N]
  [GradedHilbertModule A N]

/-- Vault `pushforward_along_surjections`, item 1:
`θ_{xa, ya'} ⊗ 1 = θ_{x ⊗ π(a), y ⊗ π(a')}`. -/
lemma tensorOne_θ (x y : N) (a a' : A) :
    tensorOne (leftMulHom.comp π) (θ A (x <• a) (y <• a')) =
      θ B (tmul (leftMulHom.comp π) x (π a)) (tmul (leftMulHom.comp π) y (π a')) := by
  have h := ext_of_tmul (leftMulHom.comp π)
    (tensorOne (leftMulHom.comp π) (θ A (x <• a) (y <• a'))).toLinearMap
    (θ B (tmul (leftMulHom.comp π) x (π a)) (tmul (leftMulHom.comp π) y (π a'))).toLinearMap
    (Adjointable.continuous _) (Adjointable.continuous _) (fun z c => by
      change tensorOne (leftMulHom.comp π) (θ A (x <• a) (y <• a'))
          (tmul (leftMulHom.comp π) z c) =
        θ B (tmul (leftMulHom.comp π) x (π a)) (tmul (leftMulHom.comp π) y (π a'))
          (tmul (leftMulHom.comp π) z c)
      rw [tensorOne_tmul, θ_apply, θ_apply, smul_op_smul_op, tmul_smul_op_left,
        hinner_smul_op_left, hinner_tmul_push, tmul_smul_op]
      congr 1
      change π (a * (star a' * ⟪y, z⟫_[A])) * c = π a * (star (π a') * (π ⟪y, z⟫_[A] * c))
      rw [map_mul, map_mul, map_star, mul_assoc, mul_assoc])
  exact Adjointable.ext fun u => congrArg (fun L => L u) h

variable (N) in
/-- `T ↦ T ⊗ 1` as a graded ⋆-homomorphism `𝒦_A(N) → 𝒦_B(N ⊗_π B)`. -/
def pushforwardCompacts : 𝒦[A](N) →⋆ᵍ 𝒦[B](N ⊗_[leftMulHom.comp π] B) :=
  pushforwardHom π (GradedHom.id 𝒦[A](N))

@[simp] lemma coe_pushforwardCompacts (K : 𝒦[A](N)) :
    (pushforwardCompacts π N K : 𝓛[B](N ⊗_[leftMulHom.comp π] B)) =
      tensorOne (leftMulHom.comp π) (K : 𝓛[A](N)) := rfl

set_option maxHeartbeats 1600000 in
-- the unification of the operator types on `N ⊗_π B` is slow
/-- Vault `pushforward_along_surjections`, item 1: for surjective `π`, `T ↦ T ⊗ 1` maps
`𝒦_A(N)` onto `𝒦_B(N ⊗_π B)`. -/
theorem surjective_pushforwardCompacts (hπ : Function.Surjective π) :
    Function.Surjective (pushforwardCompacts π N) := by
  set Q := pushforwardCompacts π N with hQ
  -- the closure `R'` of the range, as a subspace of `𝓛_B(N ⊗ B)`
  let Lq : 𝒦[A](N) →ₗ[ℂ] 𝓛[B](N ⊗_[leftMulHom.comp π] B) :=
    { toFun := fun K => (Q K : 𝓛[B](N ⊗_[leftMulHom.comp π] B))
      map_add' := fun K K' => congrArg Subtype.val (map_add Q K K')
      map_smul' := fun c K => congrArg Subtype.val (map_smul Q c K) }
  have hcl : IsClosed ((LinearMap.range Lq).topologicalClosure :
      Set 𝓛[B](N ⊗_[leftMulHom.comp π] B)) := Submodule.isClosed_topologicalClosure _
  have hstar : ∀ T ∈ (LinearMap.range Lq).topologicalClosure,
      star T ∈ (LinearMap.range Lq).topologicalClosure := fun T hT => by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hT ⊢
    refine map_mem_closure continuous_star hT ?_
    rintro _ ⟨K, rfl⟩
    exact ⟨star K, congrArg Subtype.val (map_star Q K)⟩
  have h1 : ∀ (x y : N) (b b' : B), θ B (tmul (leftMulHom.comp π) x b)
      (tmul (leftMulHom.comp π) y b') ∈ (LinearMap.range Lq).topologicalClosure :=
    fun x y b b' => by
      obtain ⟨a, rfl⟩ := hπ b
      obtain ⟨a', rfl⟩ := hπ b'
      exact Submodule.le_topologicalClosure _
        ⟨⟨θ A (x <• a) (y <• a'), θ_mem_compacts _ _⟩, tensorOne_θ π x y a a'⟩
  have h2 : ∀ (u : N ⊗_[leftMulHom.comp π] B) (y : N) (b' : B),
      θ B u (tmul (leftMulHom.comp π) y b') ∈ (LinearMap.range Lq).topologicalClosure :=
    fun u y b' => mem_of_dense_span (dense_span_tmul (leftMulHom.comp π)) hcl
      (θₗ (tmul (leftMulHom.comp π) y b')) (continuous_θₗ _)
      (by rintro _ ⟨⟨x, b⟩, rfl⟩; exact h1 x y b b') u
  have h3 : ∀ v u : N ⊗_[leftMulHom.comp π] B,
      θ B v u ∈ (LinearMap.range Lq).topologicalClosure :=
    fun v u => mem_of_dense_span (dense_span_tmul (leftMulHom.comp π)) hcl (θₗ u)
      (continuous_θₗ _) (by rintro _ ⟨⟨y, b'⟩, rfl⟩; exact hstar _ (h2 u y b')) v
  have h4 : ∀ T ∈ 𝒦[B](N ⊗_[leftMulHom.comp π] B),
      T ∈ (LinearMap.range Lq).topologicalClosure := fun T hT =>
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨⟨v, u⟩, rfl⟩; exact h3 v u)) hcl hT
  -- hence the range is dense, and a ⋆-homomorphism with dense range is surjective
  refine NonUnitalStarAlgHom.surjective_of_denseRange Q.toNonUnitalStarAlgHom fun T => ?_
  have hmem : (T : 𝓛[B](N ⊗_[leftMulHom.comp π] B)) ∈ closure (Set.range Lq) := by
    have := h4 T.1 T.2
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at this
  refine Metric.mem_closure_range_iff.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := Metric.mem_closure_range_iff.1 hmem ε hε
  exact ⟨K, hK⟩

end IndexTheory.KTheory

end
