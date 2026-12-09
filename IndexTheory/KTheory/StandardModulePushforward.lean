/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.StandardModule
public import IndexTheory.KTheory.IdealModules

@[expose] public section

/-!
# The pushforward of the standard module

Vault: `statements/pushforward_along_surjections.md`, item 3 (for `H = ℓ̂²`).

For a graded ⋆-homomorphism `π : A → B`:

* `PreStandardModule.map π`, `StandardModule.map π : Ĥ_A → Ĥ_B`: apply `π` in every coordinate.
  It satisfies `⟨π u, π v⟩ = π ⟨u, v⟩` and commutes with the gradings.
* `StandardModule.pushforwardIso`: if `π` is surjective, `Ĥ_A ⊗_π B ≅ Ĥ_B`; as a statement
  about cycles, `π_*(Ĥ_A, 0) ≅ (Ĥ_B, 0)`.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  (π : A →⋆ᵍ B)

namespace PreStandardModule

/-- Apply `π` in every coordinate. -/
def map : PreStandardModule A →ₗ[ℂ] PreStandardModule B :=
  Finsupp.mapRange.linearMap
    ({ toFun := π, map_add' := map_add π, map_smul' := map_smul π } : A →ₗ[ℂ] B)

@[simp] lemma map_apply (x : PreStandardModule A) (i : Bool × ℕ) : map π x i = π (x i) := rfl

lemma support_map_subset (x : PreStandardModule A) : support (map π x) ⊆ support x :=
  fun i hi => by
    by_contra hn
    exact (Finsupp.mem_support_iff.1 hi)
      (show π (x i) = 0 by rw [notMem_support.1 hn, map_zero])

lemma map_single (p : Bool × ℕ) (a : A) : map π (single p a) = single p (π a) := ext fun i => by
  rw [map_apply]
  by_cases h : i = p
  · subst h; rw [single_apply_self, single_apply_self]
  · rw [single_apply_of_ne h, single_apply_of_ne h, map_zero]

lemma hinner_map (x y : PreStandardModule A) : ⟪map π x, map π y⟫_[B] = π ⟪x, y⟫_[A] := by
  rw [hinner_def, hinner_def, innerA_eq_sum (support_map_subset π x), innerA, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_apply, map_apply, map_mul, map_star]

lemma norm_map_le (x : PreStandardModule A) : ‖map π x‖ ≤ ‖x‖ := by
  have h : ‖map π x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_norm_hinner (A := B), hinner_map, norm_sq_eq_norm_hinner (A := A)]
    exact π.norm_apply_le _
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

lemma gradingOp_map (x : PreStandardModule A) :
    map π (gradingOp A x) = gradingOp B (map π x) := ext fun i => by
  rw [map_apply, gradingOp_apply, gradingOp_apply, map_apply, map_smul, π.map_grading]

/-- `map π` as a bounded linear map. -/
def mapCLM : PreStandardModule A →L[ℂ] PreStandardModule B :=
  LinearMap.mkContinuous (map π) 1 fun x => by rw [one_mul]; exact norm_map_le π x

end PreStandardModule

namespace StandardModule

open HilbertCompletion PreStandardModule

/-- `Ĥ_A → Ĥ_B`: apply `π` in every coordinate. -/
def map : StandardModule A →L[ℂ] StandardModule B :=
  extend A ((toCompl B).comp (PreStandardModule.mapCLM π))

@[simp] lemma map_toCompl (x : PreStandardModule A) :
    map π (toCompl A x) = toCompl B (PreStandardModule.map π x) := extend_toCompl _ x

lemma hinner_map (u v : StandardModule A) : ⟪map π u, map π v⟫_[B] = π ⟪u, v⟫_[A] := by
  induction u, v using HilbertCompletion.induction_on₂ with
  | hP =>
    exact isClosed_eq
      (((map π).continuous.comp continuous_fst).hinner ((map π).continuous.comp continuous_snd))
      (π.continuous.comp (continuous_fst.hinner continuous_snd))
  | h x y => rw [map_toCompl, map_toCompl, hinner_toCompl, hinner_toCompl,
      PreStandardModule.hinner_map]

lemma gradingOp_map (u : StandardModule A) : map π (gradingOp A u) = gradingOp B (map π u) := by
  induction u using HilbertCompletion.induction_on with
  | hP =>
    exact isClosed_eq ((map π).continuous.comp continuous_gradingOp)
      (continuous_gradingOp.comp (map π).continuous)
  | h x => rw [gradingOp_toCompl, map_toCompl, map_toCompl, gradingOp_toCompl,
      PreStandardModule.gradingOp_map]

/-- For surjective `π`, the elements `π(ξ) b` span a dense subspace of `Ĥ_B`. -/
lemma dense_span_map_smul_op (hπ : Function.Surjective π) :
    Dense (Submodule.span ℂ (Set.range fun p : StandardModule A × B => map π p.1 <• p.2) :
      Set (StandardModule B)) := by
  set S : Set (StandardModule B) := Set.range fun p : StandardModule A × B => map π p.1 <• p.2
  have h1 : ∀ (q : Bool × ℕ) (b : B), (coordinates B).coord q b ∈
      (Submodule.span ℂ S).topologicalClosure := fun q b => by
    obtain ⟨a, rfl⟩ := hπ b
    have hm : (coordinates B).coord q (π a) = map π (toCompl A (single q a)) := by
      rw [map_toCompl, PreStandardModule.map_single]; rfl
    rw [hm, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (mem_closure_range_smul_op (A := B) _)
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨(toCompl A (single q a), b), rfl⟩
  intro v
  rw [← Submodule.topologicalClosure_coe]
  exact mem_of_dense_span (coordinates B).dense (Submodule.isClosed_topologicalClosure _)
    LinearMap.id continuous_id (by rintro _ ⟨⟨q, b⟩, rfl⟩; exact h1 q b) v

end StandardModule

end IndexTheory.HilbertModules

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- Vault `pushforward_along_surjections`, item 3: for surjective `π`, `Ĥ_A ⊗_π B ≅ Ĥ_B`,
i.e. `π_*(Ĥ_A, 0) ≅ (Ĥ_B, 0)`. -/
def StandardModule.pushforwardIso (π : A →⋆ᵍ B) (hπ : Function.Surjective π) :
    ((Cycle.zeroOn (GHilb.of (StandardModule A))).pushforward π).Iso
      (Cycle.zeroOn (GHilb.of (StandardModule B))) :=
  Cycle.pushforwardIso π _ _ (StandardModule.map π).toLinearMap (StandardModule.hinner_map π)
    (StandardModule.gradingOp_map π) (StandardModule.dense_span_map_smul_op π hπ)
    (fun _ _ => map_zero _)

end IndexTheory.KTheory

end
