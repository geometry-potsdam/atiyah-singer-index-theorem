/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.TwistedIsometry
public import IndexTheory.KTheory.AsymptoticMorphism
public import IndexTheory.KTheory.AsymptoticParameters
public import IndexTheory.KTheory.TwistedCycles

@[expose] public section

/-!
# Naturality and homotopy invariance of the maps induced by asymptotic morphisms

Vault: supplements `statements/asymptotic_morphism_induces_k_homomorphism.md`; the statements of
this file are not vault statements.

**Status.** All statements are proved.

Let `d : 𝒮 ⊗̂ A → 𝔄 𝒦_B(F)` be a suspended asymptotic morphism and `d_* = suspKMap d : K A →+ K B`
the induced map; let `ρ : A → 𝔄 𝒦_B(F)` be an asymptotic morphism and `ρ_* = asympKMap ρ`.
Everything is proved for `d` and deduced for `ρ` by means of the counit extension.

* **Naturality in the source** (`suspKMap_comp_map`, `asympKMap_comp_map`): for `ψ : A' → A`,
  `(d ∘ (id ⊗̂ ψ))_* = d_* ∘ ψ_*` and `(ρ ∘ ψ)_* = ρ_* ∘ ψ_*`.
* **Relation to the functoriality of `K`** (`asympKMap_const_leftMul`): the constant morphism
  `a ↦ [t ↦ L_{ψ(a)}]` of `ψ : A → B` induces `ψ_*`.
* **Naturality in the coefficients** (`suspKMap_twisted`, `asympKMap_twisted`): for `ϑ : B → B'`
  and a `ϑ`-twisted map `τ : F → F'` (`TwistedIsometry`), `(𝔄(τ_*) ∘ d)_* = ϑ_* ∘ d_*`.
* **Invariance in the module** (`suspKMap_embCompacts`, `asympKMap_embCompacts`): for an even
  isometry (for example an even unitary) `j : F → F'`, `(𝔄(j_*) ∘ d)_* = d_*`.
* **Homotopy invariance**, in two versions.
  * `suspKMap_eq_of_asymptoticHomotopy`, `asympKMap_eq_of_asymptoticHomotopy`: *asymptotic
    homotopies* `D : 𝒮 ⊗̂ A → 𝔄 C([0,1], 𝒦_B(F))` (here `C([0,1], ·)` is inside `𝔄`).
  * `suspKMap_eq_of_homotopy`, `asympKMap_eq_of_homotopy`: *pointwise norm-continuous paths*
    `s ↦ d_s` of homomorphisms into the C⋆-algebra `𝔄 𝒦_B(F)`. Such a path is a homomorphism into
    `C([0,1], 𝔄 𝒦_B(F))`, and it comes from an asymptotic homotopy (`exists_assemble`), so this
    version is a special case of the first one.

## Design

* All amplification statements come from the uniqueness `ampSusp_unique` and from
  `hom_ext_θK_tmul`: homomorphisms out of `𝒦(H) ⊗̂ D` are determined on the `θ_{η,ξ} ⊗̂ a` with `ξ`
  homogeneous. There `Q(θ_{η,ξ} ⊗̂ θ_{x,y})` is the rank-one operator `θ_{η ⊗ x, ξ ⊗ y}` for even
  `ξ`, and `θ_{η ⊗ γx, ξ ⊗ γy}` for odd `ξ`.
* Invariance in the module and naturality in the coefficients are both instances of
  `suspCycleHom_comp_map`, for `β = j_*` and `β = τ_*`.
* An asymptotic homotopy is a suspended asymptotic morphism with coefficients `C([0,1], B)`
  (`pathCompacts`), so its invariance follows from naturality in the coefficients for the
  evaluations `C([0,1], B) → B` and the homotopy invariance of `K`.
* The proofs are explicit terms for the reason given in `KTheory/AsymptoticMorphism.lean`
  (performance).
-/

open scoped ComplexOrder RightActions

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

universe u

/-! ### Homomorphisms out of `𝒦(H) ⊗̂ D` -/

section Generators

variable {H : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule ℂ H]

/-- Graded ⋆-homomorphisms out of `𝒦(H) ⊗̂ D` are determined by their values on the
`θ_{η,ξ} ⊗̂ a` with `ξ` homogeneous and `a` in a set spanning a dense subspace of `D`. -/
theorem hom_ext_θK_tmul {D E : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra E] [Grading E] {S : Set D}
    (hS : Dense (Submodule.span ℂ S : Set D)) {f g : MaxGradedTensor 𝒦[ℂ](H) D →⋆ᵍ E}
    (h0 : ∀ η ξ : H, gradingOp (A := ℂ) ξ = ξ → ∀ a ∈ S,
      f (MaxGradedTensor.tmul (θK η ξ) a) = g (MaxGradedTensor.tmul (θK η ξ) a))
    (h1 : ∀ η ξ : H, gradingOp (A := ℂ) ξ = -ξ → ∀ a ∈ S,
      f (MaxGradedTensor.tmul (θK η ξ) a) = g (MaxGradedTensor.tmul (θK η ξ) a)) : f = g := by
  have hθ : ∀ (η ξ : H), ∀ a ∈ S,
      f (MaxGradedTensor.tmul (θK η ξ) a) = g (MaxGradedTensor.tmul (θK η ξ) a) := by
    intro η ξ a ha
    induction ξ using hilb_parity_induction with
    | h0 ξ hξ => exact h0 η ξ hξ a ha
    | h1 ξ hξ => exact h1 η ξ hξ a ha
    | hadd ξ ξ' h h' =>
      rw [θK_add_right, MaxGradedTensor.add_tmul, map_add, map_add, h, h']
  have hk : ∀ (k : 𝒦[ℂ](H)), ∀ a ∈ S,
      f (MaxGradedTensor.tmul k a) = g (MaxGradedTensor.tmul k a) := by
    intro k a ha
    have e : (gradedHomCLM f).comp (ampTmulLeft (A₁ := 𝒦[ℂ](H)) a) =
        (gradedHomCLM g).comp (ampTmulLeft a) :=
      ContinuousLinearMap.ext_on EvenIsometry.dense_span_θ_compacts (by
        rintro _ ⟨p, rfl⟩; exact hθ p.1 p.2 a ha)
    exact DFunLike.congr_fun e k
  refine MaxGradedTensor.hom_ext fun k a => ?_
  have e : (gradedHomCLM f).comp (ampTmulRight (A₂ := D) k) =
      (gradedHomCLM g).comp (ampTmulRight k) :=
    ContinuousLinearMap.ext_on hS fun a ha => hk k a ha
  exact DFunLike.congr_fun e a

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {F : Type u}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]

/-- `(θ_{η,ξ} ⊗ 1)(1 ⊗̂ θ_{x,y}) = θ_{η ⊗ x, ξ ⊗ y}` for even `ξ`. -/
lemma tensorOne_θ_mul_oneTensor_θ_of_even (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ)
    (x y : F) :
    HilbTensor.tensorOne B H F (θ ℂ η ξ) * HilbTensor.oneTensor B H F (θ B x y) =
      θ B (HilbTensor.tmul B η x) (HilbTensor.tmul B ξ y) := by
  have h : HilbTensor.oneTensor B H F (θ B y x) * HilbTensor.tensorOne B H F (θ ℂ ξ η) =
      θ B (HilbTensor.tmul B ξ y) (HilbTensor.tmul B η x) :=
    HilbTensor.adjointable_ext_tmul B fun ζ z => by
      rw [Adjointable.mul_apply, HilbTensor.tensorOne_tmul, θ_apply, θ_apply,
        HilbTensor.hinner_tmul_tmul, smul_op_complex, HilbTensor.tmul_smul_left,
        Adjointable.map_smul, HilbTensor.oneTensor_tmul_of_even B _ hξ, θ_apply,
        InteriorTensor.tmul_smul_op, smul_op_smul_complex_right]
      exact (HilbTensor.tmul_smul_right B _ ξ _).symm
  have h' := congrArg star h
  rwa [star_mul, ← map_star, ← map_star, star_θ, star_θ, star_θ] at h'

/-- `(θ_{η,ξ} ⊗ 1)(1 ⊗̂ θ_{x,y}) = θ_{η ⊗ γx, ξ ⊗ γy}` for odd `ξ`. -/
lemma tensorOne_θ_mul_oneTensor_θ_of_odd (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ)
    (x y : F) :
    HilbTensor.tensorOne B H F (θ ℂ η ξ) * HilbTensor.oneTensor B H F (θ B x y) =
      θ B (HilbTensor.tmul B η (gradingOp (A := B) x))
        (HilbTensor.tmul B ξ (gradingOp (A := B) y)) := by
  have h : HilbTensor.oneTensor B H F (θ B y x) * HilbTensor.tensorOne B H F (θ ℂ ξ η) =
      θ B (HilbTensor.tmul B ξ (gradingOp (A := B) y))
        (HilbTensor.tmul B η (gradingOp (A := B) x)) :=
    HilbTensor.adjointable_ext_tmul B fun ζ z => by
      rw [Adjointable.mul_apply, HilbTensor.tensorOne_tmul, θ_apply, θ_apply,
        HilbTensor.hinner_tmul_tmul, smul_op_complex, HilbTensor.tmul_smul_left,
        Adjointable.map_smul, HilbTensor.oneTensor_tmul_of_odd B _ hξ, grading_θ, θ_apply,
        InteriorTensor.tmul_smul_op, smul_op_smul_complex_right]
      exact (HilbTensor.tmul_smul_right B _ ξ _).symm
  have h' := congrArg star h
  rwa [star_mul, ← map_star, ← map_star, star_θ, star_θ, star_θ] at h'

/-- `Q(θ_{η,ξ} ⊗̂ θ_{x,y}) = θ_{η ⊗ x, ξ ⊗ y}` for even `ξ`. -/
lemma ampQ_θK_tmul_θK_of_even (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ) (x y : F) :
    ampQ H B F (MaxGradedTensor.tmul (θK η ξ) (θK x y)) =
      θK (HilbTensor.tmul B η x) (HilbTensor.tmul B ξ y) :=
  Subtype.ext ((coe_ampQ_tmul H B F (θK η ξ) (θK x y)).trans
    (tensorOne_θ_mul_oneTensor_θ_of_even η hξ x y))

/-- `Q(θ_{η,ξ} ⊗̂ θ_{x,y}) = θ_{η ⊗ γx, ξ ⊗ γy}` for odd `ξ`. -/
lemma ampQ_θK_tmul_θK_of_odd (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ) (x y : F) :
    ampQ H B F (MaxGradedTensor.tmul (θK η ξ) (θK x y)) =
      θK (HilbTensor.tmul B η (gradingOp (A := B) x))
        (HilbTensor.tmul B ξ (gradingOp (A := B) y)) :=
  Subtype.ext ((coe_ampQ_tmul H B F (θK η ξ) (θK x y)).trans
    (tensorOne_θ_mul_oneTensor_θ_of_odd η hξ x y))

variable {B' : Type u}
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
variable {F' : Type u}
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B' F']

/-- If `β : 𝒦_B(F) → 𝒦_{B'}(F')` is `θ_{x,y} ↦ θ_{jx,jy}` and `β_H : 𝒦_B(H ⊗ F) → 𝒦_{B'}(H ⊗ F')`
is `θ_{η ⊗ x, ξ ⊗ y} ↦ θ_{η ⊗ jx, ξ ⊗ jy}` for a grading-preserving map `j`, then
`β_H(k ⊗̂ T) = k ⊗̂ β(T)`. -/
theorem map_ampQ_tmul (β : 𝒦[B](F) →⋆ᵍ 𝒦[B'](F')) (βH : 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ 𝒦[B'](H ⊗ᴴ[B'] F'))
    (j : F → F') (hj : ∀ x, j (gradingOp (A := B) x) = gradingOp (A := B') (j x))
    (hβ : ∀ x y, β (θK x y) = θK (j x) (j y))
    (hβH : ∀ (η ξ : H) (x y : F), βH (θK (HilbTensor.tmul B η x) (HilbTensor.tmul B ξ y)) =
      θK (HilbTensor.tmul B' η (j x)) (HilbTensor.tmul B' ξ (j y)))
    (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)) :
    βH (ampQ H B F (MaxGradedTensor.tmul k T)) = ampQ H B' F' (MaxGradedTensor.tmul k (β T)) := by
  have hm : ∀ (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)),
      ((ampQ H B' F').comp (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) β))
        (MaxGradedTensor.tmul k T) = ampQ H B' F' (MaxGradedTensor.tmul k (β T)) := fun k T =>
    (GradedHom.comp_apply _ _ _).trans
      (congrArg (ampQ H B' F') (MaxGradedTensor.map_tmul (GradedHom.id 𝒦[ℂ](H)) β k T))
  have key : βH.comp (ampQ H B F) =
      (ampQ H B' F').comp (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) β) := by
    refine hom_ext_θK_tmul (EvenIsometry.dense_span_θ_compacts (A := B) (E := F)) ?_ ?_
    · rintro η ξ hξ _ ⟨⟨x, y⟩, rfl⟩
      refine Eq.trans ?_ (hm _ _).symm
      rw [GradedHom.comp_apply]
      change βH (ampQ H B F (MaxGradedTensor.tmul (θK η ξ) (θK x y))) =
        ampQ H B' F' (MaxGradedTensor.tmul (θK η ξ) (β (θK x y)))
      rw [ampQ_θK_tmul_θK_of_even η hξ, hβ, hβH, ampQ_θK_tmul_θK_of_even η hξ]
    · rintro η ξ hξ _ ⟨⟨x, y⟩, rfl⟩
      refine Eq.trans ?_ (hm _ _).symm
      rw [GradedHom.comp_apply]
      change βH (ampQ H B F (MaxGradedTensor.tmul (θK η ξ) (θK x y))) =
        ampQ H B' F' (MaxGradedTensor.tmul (θK η ξ) (β (θK x y)))
      rw [ampQ_θK_tmul_θK_of_odd η hξ, hβ, hβH, ampQ_θK_tmul_θK_of_odd η hξ, hj, hj]
  exact (GradedHom.comp_apply _ _ _).symm.trans
    ((DFunLike.congr_fun key (MaxGradedTensor.tmul k T)).trans (hm k T))

/-! ### Amplification and maps of the coefficients -/

section AmpMap

variable (β : 𝒦[B](F) →⋆ᵍ 𝒦[B'](F')) (βH : 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ 𝒦[B'](H ⊗ᴴ[B'] F'))
  (hQ : ∀ (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)), βH (ampQ H B F (MaxGradedTensor.tmul k T)) =
    ampQ H B' F' (MaxGradedTensor.tmul k (β T)))

include hQ

/-- If `y = [t ↦ k ⊗̂ R(t)]` then `𝔄(β_H)(y) = [t ↦ k ⊗̂ β(R(t))]`. -/
theorem ampIncl_map_of_ampQ (k : 𝒦[ℂ](H)) (x : 𝔄 𝒦[B](F)) (y : 𝔄 𝒦[B](H ⊗ᴴ[B] F))
    (hy : ampIncl H B F y = ampLeft H B F k * ampRight H B F x) :
    ampIncl H B' F' (AsymptoticAlgebra.map βH y) =
      ampLeft H B' F' k * ampRight H B' F' (AsymptoticAlgebra.map β x) := by
  obtain ⟨R, rfl⟩ := AsymptoticAlgebra.mk_surjective x
  have hy' : y = AsymptoticAlgebra.mk _ (ampPath H B F k R) :=
    ampIncl_injective H B F (hy.trans (ampIncl_mk_ampPath H B F k R).symm)
  have h1 : AsymptoticAlgebra.map βH (AsymptoticAlgebra.mk _ (ampPath H B F k R)) =
      AsymptoticAlgebra.mk _ (ampPath H B' F' k (BoundedPath.map β R)) :=
    (AsymptoticAlgebra.map_mk βH _).trans
      (congrArg _ (BoundedContinuousFunction.ext fun t => hQ k (R t)))
  rw [hy', h1, ampIncl_mk_ampPath, AsymptoticAlgebra.map_mk]

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Naturality of the suspended amplification in the coefficients:
`(𝔄(β) ∘ d)_H = 𝔄(β_H) ∘ d_H` if `β_H(k ⊗̂ T) = k ⊗̂ β(T)`. -/
theorem ampSusp_comp_map (d : SuspAsymptoticHom A 𝒦[B](F)) :
    ampSusp H ((AsymptoticAlgebra.map β).comp d) =
      (AsymptoticAlgebra.map βH).comp (ampSusp H d) := by
  refine (ampSusp_unique H ((AsymptoticAlgebra.map β).comp d) _ fun f k a => ?_).symm
  obtain ⟨y₁, hy₁⟩ := ampLeft_mul_ampRight_mem H B F (Grading.evenPart k)
    (d (MaxGradedTensor.tmul f a))
  obtain ⟨y₂, hy₂⟩ := ampLeft_mul_ampRight_mem H B F (Grading.oddPart k)
    (d (MaxGradedTensor.tmul (grading f) a))
  have hy : ampSusp H d (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))) = y₁ + y₂ :=
    ampIncl_injective H B F ((ampSusp_tmul_J H d f k a).trans
      ((congrArg₂ (· + ·) hy₁ hy₂).symm.trans (map_add (ampIncl H B F) y₁ y₂).symm))
  have h1 : ampIncl H B' F' (AsymptoticAlgebra.map βH (y₁ + y₂)) =
      ampIncl H B' F' (AsymptoticAlgebra.map βH y₁) +
        ampIncl H B' F' (AsymptoticAlgebra.map βH y₂) :=
    (congrArg (ampIncl H B' F') (map_add (AsymptoticAlgebra.map βH) y₁ y₂)).trans
      (map_add (ampIncl H B' F') _ _)
  exact (congrArg (fun y => ampIncl H B' F' (AsymptoticAlgebra.map βH y)) hy).trans
    (h1.trans (congrArg₂ (· + ·) (ampIncl_map_of_ampQ β βH hQ _ _ y₁ hy₁)
      (ampIncl_map_of_ampQ β βH hQ _ _ y₂ hy₂)))

end AmpMap

end Generators

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- `χ` for `𝔄(β) ∘ d`: `χ_{𝔄(β) ∘ d, Φ} = 𝔄(β_H) ∘ χ_{d, Φ}` if `β_H(k ⊗̂ T) = k ⊗̂ β(T)`. -/
theorem suspCycleHom_comp_map {B' : Type u} [NonUnitalCStarAlgebra B'] [PartialOrder B']
    [StarOrderedRing B'] [Grading B'] {F : GHilb B} {F' : GHilb B'} (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (β : 𝒦[B](F) →⋆ᵍ 𝒦[B'](F'))
    (βH : 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ 𝒦[B'](H ⊗ᴴ[B'] F'))
    (hQ : ∀ (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)), βH (ampQ H B F (MaxGradedTensor.tmul k T)) =
      ampQ H B' F' (MaxGradedTensor.tmul k (β T)))
    (d : SuspAsymptoticHom A 𝒦[B](F)) (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    suspCycleHom ((AsymptoticAlgebra.map β).comp d) H Φ =
      (AsymptoticAlgebra.map βH).comp (suspCycleHom d H Φ) :=
  GradedHom.ext fun f =>
    (suspCycleHom_apply ((AsymptoticAlgebra.map β).comp d) H Φ f).trans
      ((DFunLike.congr_fun (ampSusp_comp_map (H := H) β βH hQ d)
        (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))).trans
      ((GradedHom.comp_apply _ _ _).trans
        ((congrArg (AsymptoticAlgebra.map βH) (suspCycleHom_apply d H Φ f).symm).trans
          (GradedHom.comp_apply _ _ _).symm)))

/-! ### Invariance under even isometries of the module -/

section Module

variable {F F' : GHilb B}

/-- `(1 ⊗ j)_*(k ⊗̂ T) = k ⊗̂ j_*(T)`. -/
theorem moduleIsometry_embCompacts_ampQ_tmul (H : GHilb ℂ) (j : EvenIsometry B F F')
    (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)) :
    (HilbTensor.moduleIsometry B H j).embCompacts (ampQ H B F (MaxGradedTensor.tmul k T)) =
      ampQ H B F' (MaxGradedTensor.tmul k (j.embCompacts T)) := by
  refine map_ampQ_tmul j.embCompacts (HilbTensor.moduleIsometry B H j).embCompacts j
    (fun x => j.map_gradingOp x) (fun x y => Subtype.ext (EvenIsometry.embCompacts_θ j x y))
    (fun η ξ x y => Subtype.ext ?_) k T
  refine (EvenIsometry.embCompacts_θ (HilbTensor.moduleIsometry B H j) _ _).trans ?_
  rw [HilbTensor.moduleIsometry_tmul, HilbTensor.moduleIsometry_tmul]
  rfl

/-- **Invariance of `d_*` in the module.** For an even isometry `j : F → F'` of graded Hilbert
`B`-modules (for example `U.toIsometry` for an even unitary `U`; `j` need not be adjointable) and
the induced `j_* : 𝒦_B(F) → 𝒦_B(F')`, `(𝔄(j_*) ∘ d)_* = d_*`. -/
theorem suspKMap_embCompacts (j : EvenIsometry B F F') (d : SuspAsymptoticHom A 𝒦[B](F)) :
    suspKMap ((AsymptoticAlgebra.map j.embCompacts).comp d) = suspKMap d := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K.exists_mk_stdHilbTensor x
  have h := suspCycleHom_comp_map (GHilb.of StdHilb) j.embCompacts
    (HilbTensor.moduleIsometry B StdHilb j).embCompacts
    (moduleIsometry_embCompacts_ampQ_tmul (GHilb.of StdHilb) j) d Φ
  exact (suspKMap_mk ((AsymptoticAlgebra.map j.embCompacts).comp d) (GHilb.of StdHilb) Φ).trans
    ((congrArg (cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] F'))) h).trans
      ((cayleyClass_embCompacts (G := GHilb.of (StdHilb ⊗ᴴ[B] F))
        (G' := GHilb.of (StdHilb ⊗ᴴ[B] F')) (HilbTensor.moduleIsometry B StdHilb j)
        (suspCycleHom d (GHilb.of StdHilb) Φ)).trans
          (suspKMap_mk d (GHilb.of StdHilb) Φ).symm))

/-- **Invariance of `ρ_*` in the module**: `(𝔄(j_*) ∘ ρ)_* = ρ_*` for an even isometry
`j : F → F'` (see `suspKMap_embCompacts`). -/
theorem asympKMap_embCompacts (j : EvenIsometry B F F') (ρ : AsymptoticHom A 𝒦[B](F)) :
    asympKMap ((AsymptoticAlgebra.map j.embCompacts).comp ρ) = asympKMap ρ :=
  (congrArg suspKMap (comp_counitExt (AsymptoticAlgebra.map j.embCompacts) ρ)).symm.trans
    (suspKMap_embCompacts j (counitExt ρ))

end Module

/-! ### Naturality in the source algebra -/

section Source

variable {A' : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A']

/-- `J(θ_{η,ξ} ⊗̂ b c⋆) = θ_{η ⊗ b, ξ ⊗ c}` for even `ξ`. -/
lemma ampJ_θK_tmul_of_even {H : GHilb ℂ} (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ)
    (b c : A) :
    ampJ H A (MaxGradedTensor.tmul (θK η ξ) (b * star c)) =
      θK (HilbTensor.tmul A η b) (HilbTensor.tmul A ξ c) := by
  have e : leftMul (b * star c) = θ A b c := Adjointable.ext fun z => by simp [mul_assoc]
  refine Subtype.ext ((coe_ampJ_tmul H A (θK η ξ) (b * star c)).trans ?_)
  rw [e]
  exact tensorOne_θ_mul_oneTensor_θ_of_even η hξ b c

/-- `J(θ_{η,ξ} ⊗̂ b c⋆) = θ_{η ⊗ ε(b), ξ ⊗ ε(c)}` for odd `ξ`. -/
lemma ampJ_θK_tmul_of_odd {H : GHilb ℂ} (η : H) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ)
    (b c : A) :
    ampJ H A (MaxGradedTensor.tmul (θK η ξ) (b * star c)) =
      θK (HilbTensor.tmul A η (grading b)) (HilbTensor.tmul A ξ (grading c)) := by
  have e : leftMul (b * star c) = θ A b c := Adjointable.ext fun z => by simp [mul_assoc]
  refine Subtype.ext ((coe_ampJ_tmul H A (θK η ξ) (b * star c)).trans ?_)
  rw [e]
  exact tensorOne_θ_mul_oneTensor_θ_of_odd η hξ b c

omit [Grading A] in
/-- The products `b c⋆` span a dense subspace of a C⋆-algebra. -/
lemma dense_span_mul_star : Dense (Submodule.span ℂ (Set.range fun p : A × A =>
    p.1 * star p.2) : Set A) := fun a =>
  closure_mono (by
    rintro _ ⟨c, rfl⟩
    exact Submodule.subset_span ⟨(a, star c), congrArg (a * ·) (star_star c)⟩)
    (mem_closure_range_smul_op (A := A) a)

/-- The coefficient map on elementary compact operators:
`(id ⊗ ψ)(J(k ⊗̂ a)) = J(k ⊗̂ ψ(a))`. -/
theorem coeffCompacts_ampJ_tmul (ψ : A' →⋆ᵍ A) (H : GHilb ℂ) (k : 𝒦[ℂ](H)) (a : A') :
    coeffCompacts ψ H (ampJ H A' (MaxGradedTensor.tmul k a)) =
      ampJ H A (MaxGradedTensor.tmul k (ψ a)) := by
  have hm : ∀ (k : 𝒦[ℂ](H)) (a : A'),
      ((ampJ H A).comp (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) ψ))
        (MaxGradedTensor.tmul k a) = ampJ H A (MaxGradedTensor.tmul k (ψ a)) := fun k a =>
    (GradedHom.comp_apply _ _ _).trans
      (congrArg (ampJ H A) (MaxGradedTensor.map_tmul (GradedHom.id 𝒦[ℂ](H)) ψ k a))
  have hθ : ∀ (η ξ : H) (b c : A'),
      coeffCompacts ψ H (θK (HilbTensor.tmul A' η b) (HilbTensor.tmul A' ξ c)) =
        θK (HilbTensor.tmul A η (ψ b)) (HilbTensor.tmul A ξ (ψ c)) := fun η ξ b c =>
    Subtype.ext ((coeffCompacts_θ ψ _ _).trans
      (congrArg₂ (θ A) (coeffMap_tmul ψ η b) (coeffMap_tmul ψ ξ c)))
  have key : (coeffCompacts ψ H).comp (ampJ H A') =
      (ampJ H A).comp (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) ψ) := by
    refine hom_ext_θK_tmul dense_span_mul_star ?_ ?_
    · rintro η ξ hξ _ ⟨⟨b, c⟩, rfl⟩
      refine Eq.trans ?_ (hm _ _).symm
      rw [GradedHom.comp_apply, map_mul, map_star, ampJ_θK_tmul_of_even η hξ, hθ,
        ampJ_θK_tmul_of_even η hξ]
    · rintro η ξ hξ _ ⟨⟨b, c⟩, rfl⟩
      refine Eq.trans ?_ (hm _ _).symm
      rw [GradedHom.comp_apply, map_mul, map_star, ampJ_θK_tmul_of_odd η hξ, hθ,
        ampJ_θK_tmul_of_odd η hξ, ψ.map_grading, ψ.map_grading]
  exact (GradedHom.comp_apply _ _ _).symm.trans
    ((DFunLike.congr_fun key (MaxGradedTensor.tmul k a)).trans (hm k a))

variable {F : GHilb B}

/-- Naturality of the suspended amplification in the source:
`(d ∘ (id ⊗̂ ψ))_H = d_H ∘ (id ⊗̂ (id ⊗ ψ))`. -/
theorem ampSusp_comp_source (ψ : A' →⋆ᵍ A) (H : GHilb ℂ) (d : SuspAsymptoticHom A 𝒦[B](F)) :
    ampSusp H (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) =
      (ampSusp H d).comp (MaxGradedTensor.map (GradedHom.id 𝒮) (coeffCompacts ψ H)) := by
  refine (ampSusp_unique H (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) _
    fun f k a => ?_).symm
  have h1 : MaxGradedTensor.map (GradedHom.id 𝒮) (coeffCompacts ψ H)
      (MaxGradedTensor.tmul f (ampJ H A' (MaxGradedTensor.tmul k a))) =
      MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k (ψ a))) :=
    (MaxGradedTensor.map_tmul (GradedHom.id 𝒮) (coeffCompacts ψ H) f _).trans
      (congrArg (fun T => MaxGradedTensor.tmul f T) (coeffCompacts_ampJ_tmul ψ H k a))
  have h2 : ∀ g : 𝒮, d (MaxGradedTensor.tmul g (ψ a)) =
      d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ) (MaxGradedTensor.tmul g a) := fun g =>
    ((GradedHom.comp_apply _ _ _).trans
      (congrArg d (MaxGradedTensor.map_tmul (GradedHom.id 𝒮) ψ g a))).symm
  exact (congrArg (fun z => ampIncl H B F (ampSusp H d z)) h1).trans
    ((ampSusp_tmul_J H d f k (ψ a)).trans
      (congrArg₂ (fun x y => ampLeft H B F (Grading.evenPart k) * ampRight H B F x +
        ampLeft H B F (Grading.oddPart k) * ampRight H B F y) (h2 f) (h2 (grading f))))

/-- `χ_{d ∘ (id ⊗̂ ψ), Φ} = χ_{d, (id ⊗ ψ) ∘ Φ}`. -/
theorem suspCycleHom_comp_source (ψ : A' →⋆ᵍ A) (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A'](H ⊗ᴴ[A'] A')) :
    suspCycleHom (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) H Φ =
      suspCycleHom d H ((coeffCompacts ψ H).comp Φ) := by
  refine GradedHom.ext fun f => ?_
  have h1 : MaxGradedTensor.map (GradedHom.id 𝒮) (coeffCompacts ψ H)
      (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f)) =
      MaxGradedTensor.map (GradedHom.id 𝒮) ((coeffCompacts ψ H).comp Φ) (Δ f) :=
    (GradedHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun
      (MaxGradedTensor.map_comp (GradedHom.id 𝒮) (coeffCompacts ψ H) (GradedHom.id 𝒮) Φ) (Δ f))
  exact (suspCycleHom_apply (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) H Φ f).trans
    ((DFunLike.congr_fun (ampSusp_comp_source ψ H d)
      (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))).trans
    ((GradedHom.comp_apply _ _ _).trans ((congrArg (ampSusp H d) h1).trans
      (suspCycleHom_apply d H ((coeffCompacts ψ H).comp Φ) f).symm)))

/-- **Naturality of `d_*` in the source algebra.** For a graded ⋆-homomorphism `ψ : A' → A`,
`(d ∘ (id_𝒮 ⊗̂ ψ))_* = d_* ∘ ψ_*`. -/
theorem suspKMap_comp_map (d : SuspAsymptoticHom A 𝒦[B](F)) (ψ : A' →⋆ᵍ A) :
    suspKMap (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) = (suspKMap d).comp (K.map ψ) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K.exists_mk_stdHilbTensor x
  exact (suspKMap_mk (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ)) (GHilb.of StdHilb)
      Φ).trans
    ((congrArg (cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] F)))
      (suspCycleHom_comp_source ψ d (GHilb.of StdHilb) Φ)).trans
    ((suspKMap_mk d (GHilb.of StdHilb) ((coeffCompacts ψ StdHilb).comp Φ)).symm.trans
      (congrArg (suspKMap d) (K_map_mk_twisted (coeffTwisted ψ StdHilb) Φ).symm)))

/-- `(ρ ∘ ψ)^ε = ρ^ε ∘ (id_𝒮 ⊗̂ ψ)`. -/
theorem counitExt_comp {A A' D : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra A'] [Grading A'] [NonUnitalCStarAlgebra D] [Grading D]
    (ρ : A →⋆ᵍ D) (ψ : A' →⋆ᵍ A) :
    counitExt (ρ.comp ψ) = (counitExt ρ).comp (MaxGradedTensor.map (GradedHom.id 𝒮) ψ) :=
  MaxGradedTensor.hom_ext fun f a => by
    rw [counitExt_tmul, GradedHom.comp_apply, GradedHom.comp_apply, MaxGradedTensor.map_tmul,
      counitExt_tmul]
    rfl

/-- **Naturality of `ρ_*` in the source algebra.** For a graded ⋆-homomorphism `ψ : A' → A`,
`(ρ ∘ ψ)_* = ρ_* ∘ ψ_*`. -/
theorem asympKMap_comp_map (ρ : AsymptoticHom A 𝒦[B](F)) (ψ : A' →⋆ᵍ A) :
    asympKMap (ρ.comp ψ) = (asympKMap ρ).comp (K.map ψ) :=
  (congrArg suspKMap (counitExt_comp ρ ψ)).trans (suspKMap_comp_map (counitExt ρ) ψ)

/-- **Relation to the functoriality of `K`.** For a graded ⋆-homomorphism `ψ : A → B`, the
constant asymptotic morphism `a ↦ [t ↦ L_{ψ(a)}]`, `A ⇢ 𝒦_B(B)`, induces `ψ_* : K(A) → K(B)`. -/
theorem asympKMap_const_leftMul (ψ : A →⋆ᵍ B) :
    asympKMap (F := GHilb.of B)
      ((AsymptoticAlgebra.const 𝒦[B](B)).comp ((leftMulCompacts B).comp ψ)) = K.map ψ :=
  (asympKMap_comp_map (F := GHilb.of B)
    ((AsymptoticAlgebra.const 𝒦[B](B)).comp (leftMulCompacts B)) ψ).trans
    ((congrArg (fun κ : K B →+ K B => κ.comp (K.map ψ)) asympKMap_leftMul).trans
      (AddMonoidHom.id_comp _))

end Source

/-! ### Naturality in the coefficient algebra -/

section Target

variable {B' : Type u} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [Grading B'] {ϑ : B →⋆ᵍ B'} {F : GHilb B} {F' : GHilb B'}

/-- Pushforward of Cayley classes along a `ϑ`-twisted map `τ : G → G'`:
`ϑ_*[G, χ]_𝔄 = [G', 𝔄(τ_*) ∘ χ]_𝔄`. -/
theorem K_map_cayleyClass_twisted {G : GHilb B} {G' : GHilb B'} (τ : TwistedIsometry G G' ϑ)
    (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)) :
    K.map ϑ (cayleyClass G χ) = cayleyClass G' ((AsymptoticAlgebra.map τ.compacts).comp χ) := by
  obtain ⟨χt, hχt⟩ := exists_isLift χ
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  rw [cayleyClass_eq (hχt.map τ.compacts) t, cayleyClass_eq hχt t]
  exact K_map_mk_twisted τ ((BoundedPath.eval t).comp χt)

/-- `(1 ⊗ τ)_*(k ⊗̂ T) = k ⊗̂ τ_*(T)` for a twisted map `τ`. -/
theorem tensorLeft_compacts_ampQ_tmul (H : GHilb ℂ) (τ : TwistedIsometry F F' ϑ)
    (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)) :
    (τ.tensorLeft H).compacts (ampQ H B F (MaxGradedTensor.tmul k T)) =
      ampQ H B' F' (MaxGradedTensor.tmul k (τ.compacts T)) := by
  refine map_ampQ_tmul τ.compacts (τ.tensorLeft H).compacts τ τ.map_gradingOp'
    (fun x y => τ.compacts_θ' x y) (fun η ξ x y => Subtype.ext ?_) k T
  exact ((τ.tensorLeft H).compacts_θ _ _).trans
    (congrArg₂ (θ B') (τ.tensorLeft_tmul η x) (τ.tensorLeft_tmul ξ y))

/-- **Naturality of `d_*` in the coefficients.** Let `ϑ : B → B'` be a graded ⋆-homomorphism and
`τ : F → F'` a `ϑ`-twisted map from a graded Hilbert `B`-module to a graded Hilbert `B'`-module,
with induced map `τ_* : 𝒦_B(F) → 𝒦_{B'}(F')`, `θ_{x,y} ↦ θ_{τx,τy}`. Then
`(𝔄(τ_*) ∘ d)_* = ϑ_* ∘ d_*`. -/
theorem suspKMap_twisted (τ : TwistedIsometry F F' ϑ) (d : SuspAsymptoticHom A 𝒦[B](F)) :
    suspKMap ((AsymptoticAlgebra.map τ.compacts).comp d) = (K.map ϑ).comp (suspKMap d) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K.exists_mk_stdHilbTensor x
  have h := suspCycleHom_comp_map (GHilb.of StdHilb) τ.compacts (τ.tensorLeft StdHilb).compacts
    (tensorLeft_compacts_ampQ_tmul (GHilb.of StdHilb) τ) d Φ
  exact (suspKMap_mk ((AsymptoticAlgebra.map τ.compacts).comp d) (GHilb.of StdHilb) Φ).trans
    ((congrArg (cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B'] F'))) h).trans
      ((K_map_cayleyClass_twisted (G := GHilb.of (StdHilb ⊗ᴴ[B] F))
        (G' := GHilb.of (StdHilb ⊗ᴴ[B'] F')) (τ.tensorLeft StdHilb)
        (suspCycleHom d (GHilb.of StdHilb) Φ)).symm.trans
          (congrArg (K.map ϑ) (suspKMap_mk d (GHilb.of StdHilb) Φ).symm)))

/-- **Naturality of `ρ_*` in the coefficients**: `(𝔄(τ_*) ∘ ρ)_* = ϑ_* ∘ ρ_*` for a `ϑ`-twisted
map `τ : F → F'` (see `suspKMap_twisted`). -/
theorem asympKMap_twisted (τ : TwistedIsometry F F' ϑ) (ρ : AsymptoticHom A 𝒦[B](F)) :
    asympKMap ((AsymptoticAlgebra.map τ.compacts).comp ρ) = (K.map ϑ).comp (asympKMap ρ) :=
  (congrArg suspKMap (comp_counitExt (AsymptoticAlgebra.map τ.compacts) ρ)).symm.trans
    (suspKMap_twisted τ (counitExt ρ))

end Target

/-! ### Homotopy invariance -/

section Homotopy

/-- Evaluation `C([0,1], F) → F` at `s`, a map twisted by the evaluation `C([0,1], B) → B`. -/
def evTwisted (F : GHilb B) (s : unitInterval) :
    TwistedIsometry C(unitInterval, F) F (ev s : C(unitInterval, B) →⋆ᵍ B) where
  toCLM := ContinuousMap.evalCLM ℂ s
  hinner_map' _ _ := rfl
  map_gradingOp' _ := rfl
  map_smul_op' _ _ := rfl

/-- The homomorphism `C([0,1], 𝒦_B(F)) → 𝒦_{C([0,1], B)}(C([0,1], F))`, `τ ↦ M_τ` (vault
`continuous_families_of_compacts`). -/
def pathCompacts (F : GHilb B) :
    C(unitInterval, 𝒦[B](F)) →⋆ᵍ 𝒦[C(unitInterval, B)](C(unitInterval, F)) :=
  HomFamily.toHom ⟨fun s => ev s, fun f => continuous_subtypeVal.comp f.continuous⟩

/-- `(ev_s)_*(M_τ) = τ(s)`. -/
theorem evTwisted_compacts_comp_pathCompacts (F : GHilb B) (s : unitInterval) :
    (evTwisted F s).compacts.comp (pathCompacts F) = ev s :=
  GradedHom.ext fun f => Subtype.ext (Adjointable.ext fun x =>
    (evTwisted F s).compacts_apply (pathCompacts F f) (ContinuousMap.const unitInterval x))

/-- `(ev_0)_* = (ev_1)_* : K(C([0,1], B)) → K(B)`. -/
lemma K_map_ev_zero_eq_one :
    K.map (ev 0 : C(unitInterval, B) →⋆ᵍ B) = K.map (ev 1 : C(unitInterval, B) →⋆ᵍ B) :=
  K.map_eq_of_homotopic ⟨⟨fun s => ev s, fun f => f.continuous, rfl, rfl⟩⟩

/-- **Invariance of `d_*` under asymptotic homotopies.** Let
`D : 𝒮 ⊗̂ A → 𝔄 C([0,1], 𝒦_B(F))` be a graded ⋆-homomorphism, i.e. an asymptotic homotopy from
`d_0 = 𝔄(ev_0) ∘ D` to `d_1 = 𝔄(ev_1) ∘ D`. Then `(d_0)_* = (d_1)_*`.

No continuity of `s ↦ 𝔄(ev_s)(D z)` is assumed, and it does not hold in general: for an operator
`k ≠ 0`, the path `s ↦ 𝔄(ev_s)(x)` of the class `x = [t ↦ (s ↦ e^{ist} k)]` is not
norm-continuous. The version for norm-continuous paths is `suspKMap_eq_of_homotopy`. -/
theorem suspKMap_eq_of_asymptoticHomotopy {F : GHilb B}
    (D : SuspAsymptoticHom A C(unitInterval, 𝒦[B](F))) :
    suspKMap ((AsymptoticAlgebra.map (ev 0)).comp D) =
      suspKMap ((AsymptoticAlgebra.map (ev 1)).comp D) := by
  have h : ∀ s : unitInterval, suspKMap ((AsymptoticAlgebra.map (ev s)).comp D) =
      (K.map (ev s)).comp (suspKMap (F := GHilb.of C(unitInterval, F))
        ((AsymptoticAlgebra.map (pathCompacts F)).comp D)) := fun s => by
    have e : (AsymptoticAlgebra.map (ev s)).comp D =
        (AsymptoticAlgebra.map (evTwisted F s).compacts).comp
          ((AsymptoticAlgebra.map (pathCompacts F)).comp D) := by
      refine GradedHom.ext fun z => ?_
      exact (congrArg (fun ρ : C(unitInterval, 𝒦[B](F)) →⋆ᵍ 𝒦[B](F) =>
        AsymptoticAlgebra.map ρ (D z)) (evTwisted_compacts_comp_pathCompacts F s).symm).trans
          (AsymptoticAlgebra.map_map _ _ (D z)).symm
    exact (congrArg suspKMap e).trans (suspKMap_twisted (F := GHilb.of C(unitInterval, F))
      (evTwisted F s) ((AsymptoticAlgebra.map (pathCompacts F)).comp D))
  rw [h 0, h 1, K_map_ev_zero_eq_one]

/-- **Invariance of `ρ_*` under asymptotic homotopies**: for a graded ⋆-homomorphism
`R : A → 𝔄 C([0,1], 𝒦_B(F))`, the asymptotic morphisms `𝔄(ev_0) ∘ R` and `𝔄(ev_1) ∘ R` induce the
same map (see `suspKMap_eq_of_asymptoticHomotopy`). -/
theorem asympKMap_eq_of_asymptoticHomotopy {F : GHilb B}
    (R : AsymptoticHom A C(unitInterval, 𝒦[B](F))) :
    asympKMap ((AsymptoticAlgebra.map (ev 0)).comp R) =
      asympKMap ((AsymptoticAlgebra.map (ev 1)).comp R) :=
  (congrArg suspKMap (comp_counitExt (AsymptoticAlgebra.map (ev 0)) R)).symm.trans
    ((suspKMap_eq_of_asymptoticHomotopy (counitExt R)).trans
      (congrArg suspKMap (comp_counitExt (AsymptoticAlgebra.map (ev 1)) R)))

/-- **Homotopy invariance of `d_*`** for pointwise norm-continuous paths of homomorphisms into
`𝔄`. Let `(d_s)_{s ∈ [0,1]}` be graded ⋆-homomorphisms `𝒮 ⊗̂ A → 𝔄 𝒦_B(F)` such that
`s ↦ d_s(z)` is continuous for the norm of the C⋆-algebra `𝔄 𝒦_B(F)`, for every `z`. Then
`(d_0)_* = (d_1)_*`.

This is homotopy of homomorphisms into the fixed C⋆-algebra `𝔄 𝒦_B(F)`, i.e. a homomorphism
`𝒮 ⊗̂ A → C([0,1], 𝔄 𝒦_B(F))`. By `exists_assemble` every such path is of the form
`d_s = 𝔄(ev_s) ∘ D` for an asymptotic homotopy `D : 𝒮 ⊗̂ A → 𝔄 C([0,1], 𝒦_B(F))`, so the statement
is a special case of `suspKMap_eq_of_asymptoticHomotopy`. -/
theorem suspKMap_eq_of_homotopy {F : GHilb B} (d : unitInterval → SuspAsymptoticHom A 𝒦[B](F))
    (hd : ∀ z, Continuous fun s => d s z) : suspKMap (d 0) = suspKMap (d 1) := by
  obtain ⟨D, hD⟩ := exists_assemble d hd
  exact (congrArg suspKMap (hD 0)).symm.trans
    ((suspKMap_eq_of_asymptoticHomotopy D).trans (congrArg suspKMap (hD 1)))

/-- **Homotopy invariance of `ρ_*`** for pointwise norm-continuous paths of homomorphisms into
`𝔄`: if `(ρ_s)_{s ∈ [0,1]}` are graded ⋆-homomorphisms `A → 𝔄 𝒦_B(F)` such that `s ↦ ρ_s(a)` is
continuous for the norm of `𝔄 𝒦_B(F)`, for every `a`, then `(ρ_0)_* = (ρ_1)_*`. For the relation to
asymptotic homotopies see `suspKMap_eq_of_homotopy` and `asympKMap_eq_of_asymptoticHomotopy`. -/
theorem asympKMap_eq_of_homotopy {F : GHilb B} (ρ : unitInterval → AsymptoticHom A 𝒦[B](F))
    (hρ : ∀ a, Continuous fun s => ρ s a) : asympKMap (ρ 0) = asympKMap (ρ 1) := by
  obtain ⟨R, hR⟩ := exists_assemble ρ hρ
  exact (congrArg asympKMap (hR 0)).symm.trans
    ((asympKMap_eq_of_asymptoticHomotopy R).trans (congrArg asympKMap (hR 1)))

end Homotopy

end IndexTheory.KTheory

end
