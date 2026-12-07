/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Isometries
public import IndexTheory.KTheory.IntervalModules

@[expose] public section

/-!
# Compact operators on `C(I, H)` are continuous families of compact operators

Vault: `statements/continuous_families_of_compacts.md` (part 2, the converse direction).

* `norm_pointwise`: `‖M_τ‖ = ‖τ‖` for a continuous family `τ : C(I, 𝓛_A(H))`.
* `exists_family_of_mem_compacts`: every compact operator on the Hilbert `C(I, A)`-module
  `C(I, H)` is `M_τ` for a unique continuous family `τ` of compact operators on `H`.
* `HomFamily.ofHom Θ`: the family of graded ⋆-homomorphisms of a graded ⋆-homomorphism
  `Θ : C → 𝒦_{C(I,A)}(C(I, H))`, with `(HomFamily.ofHom Θ).toHom = Θ`.
-/

open scoped RightActions CStarAlgebra unitInterval

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule A H]

lemma norm_le_norm_pointwise (τ : C(I, 𝓛[A](H))) : ‖τ‖ ≤ ‖pointwise τ‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  change ‖τ s h‖ ≤ ‖pointwise τ‖ * ‖h‖
  have h1 : ‖τ s h‖ ≤ ‖pointwise τ (ContinuousMap.const I h)‖ :=
    ContinuousMap.norm_coe_le_norm (pointwise τ (ContinuousMap.const I h)) s
  have h2 : ‖ContinuousMap.const I h‖ ≤ ‖h‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  exact h1.trans ((Adjointable.norm_apply_le _ _).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))

/-- `τ ↦ M_τ` is isometric. -/
lemma norm_pointwise (τ : C(I, 𝓛[A](H))) : ‖pointwise τ‖ = ‖τ‖ :=
  le_antisymm (norm_pointwise_le τ) (norm_le_norm_pointwise τ)

lemma pointwise_injective :
    Function.Injective (pointwise : C(I, 𝓛[A](H)) → 𝓛[C(I, A)](C(I, H))) := fun τ τ' h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_pointwise, pointwise_sub, h, sub_self, norm_zero]

/-- Every compact operator on `C(I, H)` is the pointwise operator of a continuous family of
compact operators on `H`. -/
lemma exists_family_of_mem_compacts {T : 𝓛[C(I, A)](C(I, H))} (hT : T ∈ 𝒦[C(I, A)](C(I, H))) :
    ∃ τ : C(I, 𝓛[A](H)), (∀ s, τ s ∈ 𝒦[A](H)) ∧ pointwise τ = T := by
  have hspan : ∀ T ∈ Submodule.span ℂ (Set.range fun p : C(I, H) × C(I, H) =>
      θ (C(I, A)) p.1 p.2), ∃ τ : C(I, 𝓛[A](H)), (∀ s, τ s ∈ 𝒦[A](H)) ∧ pointwise τ = T :=
    fun T hT => by
      induction hT using Submodule.span_induction with
      | mem T h =>
        obtain ⟨⟨ξ, η⟩, rfl⟩ := h
        exact ⟨⟨fun s => θ A (ξ s) (η s), EvenIsometry.continuous_θ ξ.continuous η.continuous⟩,
          fun s => θ_mem_compacts _ _, Adjointable.ext fun ζ => ContinuousMap.ext fun s => rfl⟩
      | zero => exact ⟨0, fun s => zero_mem _, pointwise_zero⟩
      | add T T' _ _ h h' =>
        obtain ⟨τ, hτ, rfl⟩ := h
        obtain ⟨τ', hτ', rfl⟩ := h'
        exact ⟨τ + τ', fun s => add_mem (hτ s) (hτ' s), pointwise_add τ τ'⟩
      | smul c T _ h =>
        obtain ⟨τ, hτ, rfl⟩ := h
        exact ⟨c • τ, fun s => SMulMemClass.smul_mem c (hτ s), pointwise_smul c τ⟩
  have hT' : T ∈ closure (Submodule.span ℂ (Set.range fun p : C(I, H) × C(I, H) =>
      θ (C(I, A)) p.1 p.2) : Set 𝓛[C(I, A)](C(I, H))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hT
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hT'
  choose τ hτ hτu using fun n => hspan (u n) (hu n)
  have hc : CauchySeq τ := Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε).imp fun N hN m hm n hn => by
      rw [dist_eq_norm, ← norm_pointwise, pointwise_sub, hτu, hτu, ← dist_eq_norm]
      exact hN m hm n hn
  obtain ⟨τ₀, hτ₀⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨τ₀, fun s => ?_, ?_⟩
  · exact (𝒦[A](H)).isClosed.mem_of_tendsto
      (((continuous_eval_const s).tendsto τ₀).comp hτ₀)
      (Filter.Eventually.of_forall fun n => hτ n s)
  · refine tendsto_nhds_unique ((continuous_pointwise.tendsto τ₀).comp hτ₀) (hlim.congr fun n => ?_)
    exact (hτu n).symm

/-- The continuous family of compact operators of a compact operator on `C(I, H)`. -/
def familyOf (T : 𝒦[C(I, A)](C(I, H))) : C(I, 𝓛[A](H)) :=
  Classical.choose (exists_family_of_mem_compacts T.2)

lemma familyOf_mem (T : 𝒦[C(I, A)](C(I, H))) (s : I) : familyOf T s ∈ 𝒦[A](H) :=
  (Classical.choose_spec (exists_family_of_mem_compacts T.2)).1 s

lemma pointwise_familyOf (T : 𝒦[C(I, A)](C(I, H))) :
    pointwise (familyOf T) = (T : 𝓛[C(I, A)](C(I, H))) :=
  (Classical.choose_spec (exists_family_of_mem_compacts T.2)).2

/-- Evaluation at `s`: the graded ⋆-homomorphism `𝒦(C(I, H)) → 𝒦(H)`, `M_τ ↦ τ(s)`. -/
def evalCompacts (s : I) : 𝒦[C(I, A)](C(I, H)) →⋆ᵍ 𝒦[A](H) where
  toFun T := ⟨familyOf T s, familyOf_mem T s⟩
  map_smul' c T := Subtype.ext <| by
    have : familyOf (c • T) = c • familyOf T := pointwise_injective <| by
      rw [pointwise_familyOf, pointwise_smul, pointwise_familyOf]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this
  map_zero' := Subtype.ext <| by
    have : familyOf (0 : 𝒦[C(I, A)](C(I, H))) = 0 := pointwise_injective <| by
      rw [pointwise_familyOf, pointwise_zero]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this
  map_add' T T' := Subtype.ext <| by
    have : familyOf (T + T') = familyOf T + familyOf T' := pointwise_injective <| by
      rw [pointwise_familyOf, pointwise_add, pointwise_familyOf, pointwise_familyOf]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this
  map_mul' T T' := Subtype.ext <| by
    have : familyOf (T * T') = familyOf T * familyOf T' := pointwise_injective <| by
      rw [pointwise_familyOf, pointwise_mul, pointwise_familyOf, pointwise_familyOf]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this
  map_star' T := Subtype.ext <| by
    have : familyOf (star T) = star (familyOf T) := pointwise_injective <| by
      rw [pointwise_familyOf, pointwise_star, pointwise_familyOf]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this
  map_grading' T := Subtype.ext <| by
    have : familyOf (grading T) = ⟨fun s => grading (familyOf T s),
        (map_continuous (grading : 𝓛[A](H) →⋆ₙₐ[ℂ] 𝓛[A](H))).comp (familyOf T).continuous⟩ :=
      pointwise_injective <| by
        rw [pointwise_familyOf, ← grading_pointwise, pointwise_familyOf]; rfl
    exact congrArg (fun τ : C(I, 𝓛[A](H)) => τ s) this

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- The family `(φ_s)` of a graded ⋆-homomorphism `Θ : C → 𝒦_{C(I,A)}(C(I, H))` (vault
`continuous_families_of_compacts`, part 2). -/
def HomFamily.ofHom (Θ : C →⋆ᵍ 𝒦[C(I, A)](C(I, H))) : HomFamily C A H where
  toFun s := (evalCompacts s).comp Θ
  continuous_apply f := (familyOf (Θ f)).continuous

lemma HomFamily.toHom_ofHom (Θ : C →⋆ᵍ 𝒦[C(I, A)](C(I, H))) : (HomFamily.ofHom Θ).toHom = Θ :=
  GradedHom.ext fun f => Subtype.ext <| by
    have : (HomFamily.ofHom Θ).opFamily f = familyOf (Θ f) := ContinuousMap.ext fun s => rfl
    change pointwise ((HomFamily.ofHom Θ).opFamily f) = _
    rw [this, pointwise_familyOf]

end IndexTheory.KTheory

end
