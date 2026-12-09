/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Continuity
public import IndexTheory.HilbertModules.DirectSum
public import IndexTheory.HilbertModules.Unitaries
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# Polar decomposition of adjointable operators with dense ranges

Vault: `proofs/graded_kasparov_stabilization_proof.md`, Step 0.

Let `H`, `G` be graded Hilbert `A`-modules and `s ∈ 𝓛(H, G)` such that `s(H)` is dense in `G` and
`s⋆(G)` is dense in `H`. Then `|s| x ↦ s x` extends to a unitary `H → G`; it is even if `s` is.

* `Adjointable.absOp s = |s| = (s⋆ s)^{1/2} ∈ 𝓛(H)`, by continuous functional calculus in the
  C⋆-algebra `𝓛(H)`. That `s⋆ s` is positive (`s` is not an element of `𝓛(H)`) is seen in the
  corner `𝓛(H) ⊆ 𝓛(H ⊕ G)`, where `s⋆ s = S⋆ S` for `S = ι₂ s ι₁⋆`.
* `Adjointable.polarIsometry s`: the isometry `W` with `W (|s| x) = s x`.
* `Adjointable.polarUnitary s`: `W` as an even unitary.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule A H]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
  [GradedHilbertModule A G]

/-- `⟨u, γ v⟩ = ε ⟨γ u, v⟩`. -/
lemma hinner_gradingOp_right (u v : H) :
    ⟪u, gradingOp A v⟫_[A] = grading ⟪gradingOp A u, v⟫_[A] := by
  rw [hinner_gradingOp_left, Grading.grading_grading]

namespace Adjointable

/-- An adjointable map `s : H → G` is **even** if `s γ_H = γ_G s`. -/
def IsEvenMap (s : 𝓛[A](H, G)) : Prop := ∀ x, s (gradingOp A x) = gradingOp A (s x)

/-- The adjoint of an even map is even. -/
lemma IsEvenMap.adj {s : 𝓛[A](H, G)} (hs : s.IsEvenMap) : s.adj.IsEvenMap := fun y =>
  hinner_ext fun z => by
    change ⟪z, s.adjoint (gradingOp A y)⟫_[A] = ⟪z, gradingOp A (s.adjoint y)⟫_[A]
    rw [← hinner_adjoint, hinner_gradingOp_right, ← hs, hinner_adjoint, ← hinner_gradingOp_right]

lemma IsEvenMap.adjoint_gradingOp {s : 𝓛[A](H, G)} (hs : s.IsEvenMap) (y : G) :
    s.adjoint (gradingOp A y) = gradingOp A (s.adjoint y) := hs.adj y

/-! ### Positivity of `s⋆ s` -/

variable (A H G) in
/-- The corner embedding `𝓛(H) → 𝓛(H ⊕ G)`, `T ↦ ι₁ T ι₁⋆`, a ⋆-homomorphism. -/
def cornerHom : 𝓛[A](H) →⋆ₙₐ[ℂ] 𝓛[A](H ⊕[A] G) where
  toFun T := (inl A H G).comp (T.comp (inl A H G).adj)
  map_smul' c _ := Adjointable.ext fun _ =>
    (WithCStarModule.equiv Aᵐᵒᵖ (H × G)).injective (Prod.ext rfl (smul_zero c).symm)
  map_zero' := Adjointable.ext fun _ =>
    (WithCStarModule.equiv Aᵐᵒᵖ (H × G)).injective (Prod.ext rfl rfl)
  map_add' _ _ := Adjointable.ext fun _ =>
    (WithCStarModule.equiv Aᵐᵒᵖ (H × G)).injective (Prod.ext rfl (add_zero 0).symm)
  map_mul' _ _ := Adjointable.ext fun _ => rfl
  map_star' _ := Adjointable.ext fun _ => rfl

lemma cornerHom_injective : Function.Injective (cornerHom A H G) := fun _ _ h =>
  Adjointable.ext fun x => congrArg (fun R : 𝓛[A](H ⊕[A] G) => (R (inl A H G x)).1) h

/-- `|s| = (s⋆ s)^{1/2} ∈ 𝓛(H)` for `s ∈ 𝓛(H, G)`. -/
def absOp (s : 𝓛[A](H, G)) : 𝓛[A](H) :=
  letI := CStarAlgebra.spectralOrder 𝓛[A](H)
  letI := CStarAlgebra.spectralOrderedRing 𝓛[A](H)
  CFC.sqrt (s.adj.comp s)

section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- `s⋆ s ≥ 0` in `𝓛(H)`: in the corner `𝓛(H) ⊆ 𝓛(H ⊕ G)` it is `S⋆ S` for `S = ι₂ s ι₁⋆`. -/
private lemma adj_comp_self_nonneg (s : 𝓛[A](H, G)) : 0 ≤ s.adj.comp s := by
  let S : 𝓛[A](H ⊕[A] G) := (inr A H G).comp (s.comp (inl A H G).adj)
  have h : cornerHom A H G (s.adj.comp s) = star S * S := Adjointable.ext fun x => rfl
  have h0 : cornerHom A H G 0 ≤ cornerHom A H G (s.adj.comp s) := by
    rw [map_zero, h]; exact star_mul_self_nonneg S
  exact (NonUnitalStarAlgHom.map_le_map_iff (cornerHom A H G) cornerHom_injective).1 h0

/-- `|s|² = s⋆ s`. -/
lemma absOp_mul_self (s : 𝓛[A](H, G)) : absOp s * absOp s = s.adj.comp s :=
  CFC.sqrt_mul_sqrt_self _ (adj_comp_self_nonneg s)

/-- `|s|` is self-adjoint. -/
lemma star_absOp (s : 𝓛[A](H, G)) : star (absOp s) = absOp s :=
  (CFC.sqrt_nonneg (s.adj.comp s)).isSelfAdjoint

/-- If `s` is even, then `|s|` is even: `γ |s| γ` is a positive square root of `s⋆ s`. -/
lemma grading_absOp {s : 𝓛[A](H, G)} (hs : s.IsEvenMap) : grading (absOp s) = absOp s := by
  have hgrad : grading (s.adj.comp s) = s.adj.comp s := Adjointable.ext fun x => by
    change gradingOp A (s.adjoint (s (gradingOp A x))) = s.adjoint (s x)
    rw [hs, hs.adjoint_gradingOp, GradedHilbertModule.gradingOp_gradingOp]
  have hnonneg : 0 ≤ grading (absOp s) := by
    have := OrderHomClass.mono (grading : 𝓛[A](H) →⋆ₙₐ[ℂ] 𝓛[A](H))
      (CFC.sqrt_nonneg (s.adj.comp s))
    rwa [map_zero] at this
  exact (CFC.sqrt_unique (by rw [← map_mul, absOp_mul_self, hgrad]) hnonneg).symm

end

/-- `⟨|s| x, |s| y⟩ = ⟨s x, s y⟩`. -/
lemma hinner_absOp (s : 𝓛[A](H, G)) (x y : H) :
    ⟪absOp s x, absOp s y⟫_[A] = ⟪s x, s y⟫_[A] := by
  have h1 : (absOp s).adjoint (absOp s y) = s.adjoint (s y) :=
    (congrArg (fun T : 𝓛[A](H) => T (absOp s y)) (star_absOp s)).trans
      (congrArg (fun T : 𝓛[A](H) => T y) (absOp_mul_self s))
  rw [hinner_adjoint, h1, ← hinner_adjoint]

lemma norm_absOp_apply (s : 𝓛[A](H, G)) (x : H) : ‖absOp s x‖ = ‖s x‖ := by
  rw [norm_eq_sqrt_norm_hinner (A := A), hinner_absOp, ← norm_eq_sqrt_norm_hinner]

lemma absOp_gradingOp {s : 𝓛[A](H, G)} (hs : s.IsEvenMap) (x : H) :
    absOp s (gradingOp A x) = gradingOp A (absOp s x) := by
  have := congrArg (fun T : 𝓛[A](H) => T (gradingOp A x)) (grading_absOp hs)
  simp only [grading_adjointable_apply, GradedHilbertModule.gradingOp_gradingOp] at this
  exact this.symm

/-- If `s` and `s⋆` have dense range, so does `|s|`: its range contains that of `|s|² = s⋆ s`. -/
lemma denseRange_absOp {s : 𝓛[A](H, G)} (hs : DenseRange s) (hs' : DenseRange s.adj) :
    DenseRange (absOp s) := by
  refine Dense.mono ?_ (hs'.comp hs s.adj.continuous)
  rintro _ ⟨x, rfl⟩
  exact ⟨absOp s x, congrArg (fun T : 𝓛[A](H) => T x) (absOp_mul_self s)⟩

/-! ### The unitary -/

/-- The isometry `W : H → G` with `W (|s| x) = s x`, for `s` with `s(H)` and `s⋆(G)` dense. -/
def polarIsometry (s : 𝓛[A](H, G)) (hs : DenseRange s) (hs' : DenseRange s.adj) : H →ₗᵢ[ℂ] G :=
  s.toLinearMap.extendOfIsometry (e := (absOp s).toLinearMap) (denseRange_absOp hs hs')
    fun x => (norm_absOp_apply s x).symm

@[simp] lemma polarIsometry_absOp (s : 𝓛[A](H, G)) (hs : DenseRange s) (hs' : DenseRange s.adj)
    (x : H) : polarIsometry s hs hs' (absOp s x) = s x :=
  LinearMap.extendOfIsometry_eq _ (denseRange_absOp hs hs')
    (fun x => (norm_absOp_apply s x).symm) x

/-- Vault `graded_kasparov_stabilization_proof`, Step 0: an even adjointable map `s : H → G` such
that `s(H)` is dense in `G` and `s⋆(G)` is dense in `H` gives an even unitary `H → G`, the
extension of `|s| x ↦ s x`. -/
def polarUnitary (s : 𝓛[A](H, G)) (hs : DenseRange s) (hs' : DenseRange s.adj)
    (heven : s.IsEvenMap) : EvenUnitary A H G where
  toLinearMap := (polarIsometry s hs hs').toLinearMap
  map_smul_op' u a := by
    refine (denseRange_absOp hs hs').induction_on u
      (isClosed_eq ((polarIsometry s hs hs').continuous.comp (continuous_smul_op a))
        ((continuous_smul_op a).comp (polarIsometry s hs hs').continuous)) fun x => ?_
    change polarIsometry s hs hs' (absOp s x <• a) = polarIsometry s hs hs' (absOp s x) <• a
    rw [← map_smul_op, polarIsometry_absOp, polarIsometry_absOp, map_smul_op]
  hinner_map' u v := by
    change ⟪polarIsometry s hs hs' u, polarIsometry s hs hs' v⟫_[A] = ⟪u, v⟫_[A]
    refine (denseRange_absOp hs hs').induction_on u
      (isClosed_eq (((polarIsometry s hs hs').continuous).hinner continuous_const)
        (continuous_id.hinner continuous_const)) fun x => ?_
    refine (denseRange_absOp hs hs').induction_on v
      (isClosed_eq (continuous_const.hinner (polarIsometry s hs hs').continuous)
        (continuous_const.hinner continuous_id)) fun y => ?_
    rw [polarIsometry_absOp, polarIsometry_absOp, hinner_absOp]
  surjective' := by
    have hcl : IsClosed (Set.range (polarIsometry s hs hs')) :=
      (polarIsometry s hs hs').isometry.isClosedEmbedding.isClosed_range
    have hsub : Set.range s ⊆ Set.range (polarIsometry s hs hs') := by
      rintro _ ⟨x, rfl⟩
      exact ⟨absOp s x, polarIsometry_absOp s hs hs' x⟩
    exact fun g => hcl.closure_subset_iff.2 hsub (hs g)
  map_gradingOp' u := by
    refine (denseRange_absOp hs hs').induction_on u
      (isClosed_eq ((polarIsometry s hs hs').continuous.comp continuous_gradingOp)
        (continuous_gradingOp.comp (polarIsometry s hs hs').continuous)) fun x => ?_
    change polarIsometry s hs hs' (gradingOp A (absOp s x)) =
      gradingOp A (polarIsometry s hs hs' (absOp s x))
    rw [← absOp_gradingOp heven, polarIsometry_absOp, polarIsometry_absOp, heven]

end Adjointable

end IndexTheory.HilbertModules

end
