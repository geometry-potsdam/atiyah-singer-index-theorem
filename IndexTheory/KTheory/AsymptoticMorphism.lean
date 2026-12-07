/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Amplification
public import IndexTheory.KTheory.CayleyClass
public import IndexTheory.KTheory.ComultiplicationLaws
public import IndexTheory.KTheory.StandardForm

@[expose] public section

/-!
# The K-homomorphism induced by an asymptotic morphism

Vault: `definitions/asymptotic_morphism.md`,
`statements/asymptotic_morphism_induces_k_homomorphism.md` (and its proof),
`statements/dirac_asymptotic_morphism.md` (first paragraph of the proof).

**Status.** All definitions and proofs in this file are complete (no `sorry`).

Let `A, B` be graded C⋆-algebras and `F` a graded Hilbert `B`-module.

* An (unsuspended) **asymptotic morphism** `ρ : A ⇢ 𝒦_B(F)` is `ρ : A →⋆ᵍ 𝔄 𝒦[B](F)`
  (`AsymptoticHom`, in `KTheory/AsymptoticAlgebra.lean`).
* A **suspended asymptotic morphism** `d : 𝒮 ⊗̂ A ⇢ 𝒦_B(F)` is `d : 𝒮 ⊗̂ A →⋆ᵍ 𝔄 𝒦[B](F)`
  (`SuspAsymptoticHom`). The counit extension `counitExt ρ` of an unsuspended morphism is one.
* `suspKMap d : K A →+ K B` is the homomorphism of the vault's *unified construction*: for every
  separable graded Hilbert space `H` and every cycle `(H ⊗ A, Φ)`,
  `d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄` (`suspKMap_mk`), and it is the unique such
  homomorphism (`suspKMap_unique`).
* `asympKMap ρ = suspKMap (counitExt ρ) : K A →+ K B` for an unsuspended `ρ`, with
  `ρ_*[H ⊗ A, Φ] = [H ⊗ F, ρ_H ∘ Φ]_𝔄` (`asympKMap_mk`).
* Identity normalization: `asympKMap_leftMul`.

## Design

* `suspKMap` is `Classical.choose` of the existence statement `exists_suspKMap`, which is the
  vault theorem. Its proof (vault: descent through standard homotopy, Hilbert-space carriers and
  addition) is split here into the statements it uses:
  `cayleyClass_eq_of_homotopy`, `cayleyClass_embCompacts`, `cayleyClass_add`, the standard form
  theorem (`KTheory/StandardForm.lean`) and `ℓ̂² ⊗ A ≅ Ĥ_A`. The map is
  `K.liftStandardHom (stdClass d U) …` for the class `stdClass d U φ = [ℓ̂² ⊗ F, χ_{Ad(U⁻¹) ∘ φ}]_𝔄`
  of a standard homomorphism; its invariance is `stdClass_eq_of_standardEquiv`, its additivity
  `stdClass_add` (for the unitary `stdSumUnitary U w`), and the formula on arbitrary separable
  carriers is `stdClass_isometryTensor`.
* **Performance.** Computing the `FunInfo` of `ampSusp` takes about 20 seconds, and it is needed
  whenever two applications of `ampSusp` that are not syntactically equal are unified (for
  instance after unfolding `suspCycleHom`, whose body carries abstracted instance proofs). So
  `suspCycleHom` is unfolded once, in `suspCycleHom_apply`, and all later proofs are explicit
  terms with fully specified arguments.
* The main statements use no nested tensor product: `d_H` has source `𝒮 ⊗̂ 𝒦_A(H ⊗ A)`, and
  `(id ⊗̂ Φ) ∘ Δ : 𝒮 → 𝒮 ⊗̂ 𝒮 → 𝒮 ⊗̂ 𝒦_A(H ⊗ A)`.
* `H` ranges over bundled graded Hilbert spaces `GHilb ℂ` (carrier in `Type`).
* A suspended morphism is usually given by a graded-commuting pair into `𝔄 𝓛_B(F)` with products
  in `𝔄 𝒦_B(F)` (this is how the Dirac morphism arises): `exists_suspAsymptoticHom_of_pair`.
-/

open scoped ComplexOrder RightActions

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

universe u

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-! ### Suspended asymptotic morphisms -/

/-- A **suspended asymptotic morphism** `𝒮 ⊗̂ A ⇢ D`: a graded ⋆-homomorphism
`𝒮 ⊗̂ A → 𝔄 D` (vault `asymptotic_morphism`). -/
abbrev SuspAsymptoticHom (A : Type u) [NonUnitalCStarAlgebra A] [Grading A] (D : Type*)
    [NonUnitalCStarAlgebra D] [Grading D] : Type _ := MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 D

/-- A graded-commuting pair `δ : 𝒮 → 𝔄 𝓛_B(F)`, `μ : A → 𝔄 𝓛_B(F)` whose products
`δ(f) μ(a)` lie in `𝔄 𝒦_B(F)` defines a suspended asymptotic morphism
`d(f ⊗̂ a) = δ(f) μ(a)` (vault `dirac_asymptotic_morphism_proof`, "the morphism"). -/
theorem exists_suspAsymptoticHom_of_pair {F : GHilb B} (δ : 𝒮 →⋆ᵍ 𝔄 𝓛[B](F))
    (μ : A →⋆ᵍ 𝔄 𝓛[B](F)) (h : GradedHom.GradedCommute δ μ)
    (hK : ∀ f a, δ f * μ a ∈ Set.range (AsymptoticAlgebra.map (𝒦[B](F)).incl)) :
    ∃ d : SuspAsymptoticHom A 𝒦[B](F),
      (AsymptoticAlgebra.map (𝒦[B](F)).incl).comp d = MaxGradedTensor.lift δ μ h := by
  have hinj : Function.Injective (AsymptoticAlgebra.map (𝒦[B](F)).incl) :=
    AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _)
  have hclosed : IsClosed (Set.range (AsymptoticAlgebra.map (𝒦[B](F)).incl)) :=
    ((AsymptoticAlgebra.map (𝒦[B](F)).incl).isometry hinj).isClosedEmbedding.isClosed_range
  exact AsymptoticAlgebra.exists_map_comp_eq (𝒦[B](F)).incl
    (ClosedStarIdeal.incl_injective _) (MaxGradedTensor.lift δ μ h) fun z =>
      MaxGradedTensor.lift_mem δ μ h
        (NonUnitalStarAlgHom.range (AsymptoticAlgebra.map (𝒦[B](F)).incl).toNonUnitalStarAlgHom)
        hclosed hK z

/-- `l₀ r' + l₁ r' = c (l r)` if `l = l₀ + l₁` and `r' = c r` (bookkeeping for the Koszul formula
of the suspended amplification). -/
lemma smul_mul_split {R : Type*} [NonUnitalNonAssocRing R] [Module ℂ R] [SMulCommClass ℂ R R]
    (c : ℂ) {l₀ l₁ l r r' : R} (hl : l = l₀ + l₁) (hr : r' = c • r) :
    l₀ * r' + l₁ * r' = c • (l * r) := by
  subst hl hr
  rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← add_mul]

/-! ### Invariance of classes under even isometries of the carrier -/

/-- Vault `adjointable_isometry_invariance`: `[G', j_* ∘ φ] = [G, φ]` for an even isometry
`j : G → G'`. -/
theorem K.mk_embCompacts {G G' : GHilb A} (j : EvenIsometry A G G') (φ : 𝒮 →⋆ᵍ 𝒦[A](G)) :
    K.mk ⟨G', j.embCompacts.comp φ⟩ = K.mk ⟨G, φ⟩ :=
  K.mk_eq_mk.2 (Cycle.EssEmb.equiv (r := ⟨G, φ⟩) ⟨j, fun _ => rfl⟩ (Cycle.EssEmb.refl _))

/-! ### Functoriality of the asymptotic algebra -/

/-- `𝔄(ρ) ∘ 𝔄(ρ') = 𝔄(ρ ∘ ρ')`. -/
theorem AsymptoticAlgebra.map_comp_map {D D' D'' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra D'] [Grading D'] [NonUnitalCStarAlgebra D''] [Grading D'']
    (ρ : D' →⋆ᵍ D'') (ρ' : D →⋆ᵍ D') :
    (AsymptoticAlgebra.map ρ).comp (AsymptoticAlgebra.map ρ') =
      AsymptoticAlgebra.map (ρ.comp ρ') := by
  refine GradedHom.ext fun x => ?_
  obtain ⟨f, rfl⟩ := AsymptoticAlgebra.mk_surjective x
  rw [GradedHom.comp_apply, AsymptoticAlgebra.map_mk, AsymptoticAlgebra.map_mk,
    AsymptoticAlgebra.map_mk]
  rfl

/-- `𝔄(ρ)(𝔄(ρ')(x)) = 𝔄(ρ ∘ ρ')(x)`. -/
theorem AsymptoticAlgebra.map_map {D D' D'' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra D'] [Grading D'] [NonUnitalCStarAlgebra D''] [Grading D'']
    (ρ : D' →⋆ᵍ D'') (ρ' : D →⋆ᵍ D') (x : 𝔄 D) :
    AsymptoticAlgebra.map ρ (AsymptoticAlgebra.map ρ' x) = AsymptoticAlgebra.map (ρ.comp ρ') x :=
  DFunLike.congr_fun (AsymptoticAlgebra.map_comp_map ρ ρ') x

/-! ### Additivity of `id ⊗̂ Φ` in `Φ` -/

/-- If graded ⋆-homomorphisms satisfy `m = m₁ + m₂` on a set spanning a dense subspace, then
`m = m₁ + m₂` pointwise (by linearity and continuity; `m₁ + m₂` need not be multiplicative). -/
theorem gradedHom_eq_add_of_dense_span {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    [NonUnitalCStarAlgebra Y] [Grading Y] (m m₁ m₂ : X →⋆ᵍ Y) {S : Set X}
    (hS : Dense (Submodule.span ℂ S : Set X)) (h : ∀ x ∈ S, m x = m₁ x + m₂ x) (z : X) :
    m z = m₁ z + m₂ z := by
  have hspan : ∀ x ∈ Submodule.span ℂ S, m x = m₁ x + m₂ x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [map_zero, map_zero, map_zero, add_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, add_add_add_comm]
    | smul c x _ hx => rw [map_smul, map_smul, map_smul, hx, smul_add]
  exact congrFun (Continuous.ext_on hS m.continuous (m₁.continuous.add m₂.continuous) hspan) z

/-- If `Ψ = Φ₁ + Φ₂` pointwise (for instance for homomorphisms with orthogonal ranges), then
`id ⊗̂ Ψ = id ⊗̂ Φ₁ + id ⊗̂ Φ₂` pointwise. -/
theorem maxGradedTensor_map_id_add {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C]
    [NonUnitalCStarAlgebra D] [Grading D] (Ψ Φ₁ Φ₂ : 𝒮 →⋆ᵍ D) (h : ∀ f, Ψ f = Φ₁ f + Φ₂ f)
    (z : MaxGradedTensor C 𝒮) :
    MaxGradedTensor.map (GradedHom.id C) Ψ z =
      MaxGradedTensor.map (GradedHom.id C) Φ₁ z + MaxGradedTensor.map (GradedHom.id C) Φ₂ z := by
  refine gradedHom_eq_add_of_dense_span (MaxGradedTensor.map (GradedHom.id C) Ψ)
    (MaxGradedTensor.map (GradedHom.id C) Φ₁) (MaxGradedTensor.map (GradedHom.id C) Φ₂)
    MaxGradedTensor.dense_span_tmul ?_ z
  rintro _ ⟨⟨c, f⟩, rfl⟩
  exact (MaxGradedTensor.map_tmul (GradedHom.id C) Ψ c f).trans
    ((congrArg (MaxGradedTensor.tmul c) (h f)).trans
      ((MaxGradedTensor.tmul_add c (Φ₁ f) (Φ₂ f)).trans
        (congrArg₂ (· + ·) (MaxGradedTensor.map_tmul (GradedHom.id C) Φ₁ c f).symm
          (MaxGradedTensor.map_tmul (GradedHom.id C) Φ₂ c f).symm)))

/-! ### The direct sum of homomorphisms as a sum of transports -/

/-- `φ ⊕ φ' = (ι₁)_* ∘ φ + (ι₂)_* ∘ φ'` pointwise, for the summand inclusions `ι₁, ι₂`. -/
theorem directSum_apply_eq_add {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    [GradedHilbertModule A E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
    [CompleteSpace E'] [GradedHilbertModule A E']
    (φ : C →⋆ᵍ 𝒦[A](E)) (φ' : C →⋆ᵍ 𝒦[A](E')) (f : C) :
    φ.directSum φ' f = (EvenIsometry.inl A E E').embCompacts (φ f) +
      (EvenIsometry.inr A E E').embCompacts (φ' f) := by
  refine Subtype.ext ?_
  change (φ f : 𝓛[A](E)).blockDiag (φ' f : 𝓛[A](E')) =
    ((EvenIsometry.inl A E E').embCompacts (φ f) : 𝓛[A](E ⊕[A] E')) +
      ((EvenIsometry.inr A E E').embCompacts (φ' f) : 𝓛[A](E ⊕[A] E'))
  rw [EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inl (F := E') (φ f : 𝓛[A](E))),
    EvenIsometry.embCompacts_eq_of_isEmb (EvenIsometry.isEmb_inr (E := E) (φ' f : 𝓛[A](E')))]
  ext x
  · change (φ f : 𝓛[A](E)) x.1 = (φ f : 𝓛[A](E)) x.1 + 0
    rw [add_zero]
  · change (φ' f : 𝓛[A](E')) x.2 = 0 + (φ' f : 𝓛[A](E')) x.2
    rw [zero_add]

/-! ### Sums in the Hilbert space variable -/

section TensorSum

variable (B) (F : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule ℂ H]

/-- The even unitary `(H ⊗ F) ⊕ (H ⊗ F) ≅ (H ⊕ H) ⊗ F ≅ H ⊗ F` induced by an even unitary
`w : H ⊕ H ≅ H` of graded Hilbert spaces. -/
def tensorSumUnitary (w : EvenUnitary ℂ (H ⊕[ℂ] H) H) :
    EvenUnitary B ((H ⊗ᴴ[B] F) ⊕[B] (H ⊗ᴴ[B] F)) (H ⊗ᴴ[B] F) :=
  (HilbTensor.sumUnitary B H H F).symm.trans (InteriorTensor.unitaryTensor (scalarHom B F) w)

lemma sumUnitary_tmul (p : H ⊕[ℂ] H) (x : F) :
    HilbTensor.sumUnitary B H H F (HilbTensor.tmul B p x) =
      HilbertModules.DirectSum.mk (A := B) (HilbTensor.tmul B p.1 x) (HilbTensor.tmul B p.2 x) :=
  InteriorTensor.lift_tmul (scalarHom B F) _ _ p x

lemma tensorSumUnitary_inl_tmul (w : EvenUnitary ℂ (H ⊕[ℂ] H) H) (ξ : H) (x : F) :
    tensorSumUnitary B F w (EvenIsometry.inl B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) (HilbTensor.tmul B ξ x)) =
      HilbTensor.tmul B (w (EvenIsometry.inl ℂ H H ξ)) x := by
  have h : EvenIsometry.inl B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) (HilbTensor.tmul B ξ x) =
      HilbTensor.sumUnitary B H H F (HilbTensor.tmul B (EvenIsometry.inl ℂ H H ξ) x) := by
    rw [sumUnitary_tmul]
    change HilbertModules.DirectSum.mk (A := B) (HilbTensor.tmul B ξ x) 0 =
      HilbertModules.DirectSum.mk (A := B) (HilbTensor.tmul B ξ x) (HilbTensor.tmul B (0 : H) x)
    exact congrArg (HilbertModules.DirectSum.mk (A := B) (HilbTensor.tmul B ξ x))
      (InteriorTensor.tmul_zero_left (scalarHom B F) x).symm
  rw [h]
  change InteriorTensor.unitaryTensor (scalarHom B F) w
    ((HilbTensor.sumUnitary B H H F).symm (HilbTensor.sumUnitary B H H F _)) = _
  rw [EvenUnitary.symm_apply_apply, InteriorTensor.unitaryTensor_tmul]

lemma tensorSumUnitary_inr_tmul (w : EvenUnitary ℂ (H ⊕[ℂ] H) H) (ξ : H) (x : F) :
    tensorSumUnitary B F w (EvenIsometry.inr B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) (HilbTensor.tmul B ξ x)) =
      HilbTensor.tmul B (w (EvenIsometry.inr ℂ H H ξ)) x := by
  have h : EvenIsometry.inr B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) (HilbTensor.tmul B ξ x) =
      HilbTensor.sumUnitary B H H F (HilbTensor.tmul B (EvenIsometry.inr ℂ H H ξ) x) := by
    rw [sumUnitary_tmul]
    change HilbertModules.DirectSum.mk (A := B) 0 (HilbTensor.tmul B ξ x) =
      HilbertModules.DirectSum.mk (A := B) (HilbTensor.tmul B (0 : H) x) (HilbTensor.tmul B ξ x)
    exact congrArg (fun y => HilbertModules.DirectSum.mk (A := B) y (HilbTensor.tmul B ξ x))
      (InteriorTensor.tmul_zero_left (scalarHom B F) x).symm
  rw [h]
  change InteriorTensor.unitaryTensor (scalarHom B F) w
    ((HilbTensor.sumUnitary B H H F).symm (HilbTensor.sumUnitary B H H F _)) = _
  rw [EvenUnitary.symm_apply_apply, InteriorTensor.unitaryTensor_tmul]

/-- On the first summand, `tensorSumUnitary w` is `(w ∘ ι₁) ⊗ 1`. -/
theorem tensorSumUnitary_inl (w : EvenUnitary ℂ (H ⊕[ℂ] H) H) (u : H ⊗ᴴ[B] F) :
    tensorSumUnitary B F w (EvenIsometry.inl B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) u) =
      HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inl ℂ H H)) u := by
  have key := InteriorTensor.ext_of_tmul (scalarHom B F)
    ((tensorSumUnitary B F w).toLinearMap ∘ₗ
      (EvenIsometry.inl B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F)).toLinearMap)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inl ℂ H H))).toLinearMap
    ((tensorSumUnitary B F w).toIsometry.continuous.comp
      (EvenIsometry.inl B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F)).continuous)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inl ℂ H H))).continuous
    fun ξ x => (tensorSumUnitary_inl_tmul B F w ξ x).trans
      (HilbTensor.isometryTensor_tmul B (w.toIsometry.comp (EvenIsometry.inl ℂ H H)) ξ x).symm
  exact LinearMap.congr_fun key u

/-- On the second summand, `tensorSumUnitary w` is `(w ∘ ι₂) ⊗ 1`. -/
theorem tensorSumUnitary_inr (w : EvenUnitary ℂ (H ⊕[ℂ] H) H) (u : H ⊗ᴴ[B] F) :
    tensorSumUnitary B F w (EvenIsometry.inr B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F) u) =
      HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inr ℂ H H)) u := by
  have key := InteriorTensor.ext_of_tmul (scalarHom B F)
    ((tensorSumUnitary B F w).toLinearMap ∘ₗ
      (EvenIsometry.inr B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F)).toLinearMap)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inr ℂ H H))).toLinearMap
    ((tensorSumUnitary B F w).toIsometry.continuous.comp
      (EvenIsometry.inr B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F)).continuous)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inr ℂ H H))).continuous
    fun ξ x => (tensorSumUnitary_inr_tmul B F w ξ x).trans
      (HilbTensor.isometryTensor_tmul B (w.toIsometry.comp (EvenIsometry.inr ℂ H H)) ξ x).symm
  exact LinearMap.congr_fun key u

end TensorSum

/-! ### Additivity of Cayley classes along an internal sum decomposition -/

/-- If `T : G ⊕ G ≅ G` restricts to the even isometries `k₁, k₂` on the summands and
`σ = (k₁)_* ∘ χ + (k₂)_* ∘ χ'` pointwise, then `[G, σ]_𝔄 = [G, χ]_𝔄 + [G, χ']_𝔄`. -/
theorem cayleyClass_add_of_unitary {G : GHilb B} (T : EvenUnitary B (G ⊕[B] G) G)
    (k₁ k₂ : EvenIsometry B G G)
    (h₁ : ∀ u, T (EvenIsometry.inl B G G u) = k₁ u)
    (h₂ : ∀ u, T (EvenIsometry.inr B G G u) = k₂ u)
    (χ χ' σ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G))
    (h : ∀ f, σ f = AsymptoticAlgebra.map k₁.embCompacts (χ f) +
      AsymptoticAlgebra.map k₂.embCompacts (χ' f)) :
    cayleyClass G σ = cayleyClass G χ + cayleyClass G χ' := by
  have e₁ : T.symm.toIsometry.comp k₁ = EvenIsometry.inl B G G := EvenIsometry.ext fun u => by
    change T.symm (k₁ u) = _
    rw [← h₁, EvenUnitary.symm_apply_apply]
  have e₂ : T.symm.toIsometry.comp k₂ = EvenIsometry.inr B G G := EvenIsometry.ext fun u => by
    change T.symm (k₂ u) = _
    rw [← h₂, EvenUnitary.symm_apply_apply]
  have hs : ∀ (k : EvenIsometry B G G) (j : EvenIsometry B G (G ⊕[B] G))
      (_ : T.symm.toIsometry.comp k = j) (x : 𝔄 𝒦[B](G)),
      AsymptoticAlgebra.map T.symm.toIsometry.embCompacts
        (AsymptoticAlgebra.map k.embCompacts x) = AsymptoticAlgebra.map j.embCompacts x :=
    fun k j e x => (AsymptoticAlgebra.map_map _ _ x).trans
      (congrArg (fun ρ : 𝒦[B](G) →⋆ᵍ 𝒦[B](G ⊕[B] G) => AsymptoticAlgebra.map ρ x)
        ((EvenIsometry.embCompacts_comp T.symm.toIsometry k).symm.trans
          (congrArg EvenIsometry.embCompacts e)))
  have hσ : ∀ f, (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts).comp σ f =
      AsymptoticAlgebra.map (EvenIsometry.inl B G G).embCompacts (χ f) +
        AsymptoticAlgebra.map (EvenIsometry.inr B G G).embCompacts (χ' f) := fun f =>
    (GradedHom.comp_apply _ _ f).trans
      ((congrArg (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts) (h f)).trans
        ((map_add (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts) _ _).trans
          (congrArg₂ (· + ·) (hs k₁ _ e₁ (χ f)) (hs k₂ _ e₂ (χ' f)))))
  exact (cayleyClass_embCompacts (G' := G.sum G) T.symm.toIsometry σ).symm.trans
    (cayleyClass_add χ χ' _ hσ)

/-! ### Separable graded Hilbert spaces embed in `ℓ̂²` -/

/-- Every separable graded Hilbert space embeds evenly and isometrically in `ℓ̂²` (Kasparov
stabilization over `ℂ`). -/
theorem nonempty_evenIsometry_stdHilb (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
    [GradedHilbertModule ℂ H] [TopologicalSpace.SeparableSpace H] :
    Nonempty (EvenIsometry ℂ H StdHilb) := by
  have hone : ∀ x : H, x <• (1 : ℂ) = x := fun x =>
    hinner_ext (A := ℂ) fun z => by rw [hinner_smul_op_right, mul_one]
  have hcg : CountablyGenerated ℂ H := by
    refine ⟨TopologicalSpace.denseSeq H, (TopologicalSpace.denseRange_denseSeq H).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨(n, 1), hone _⟩
  obtain ⟨W⟩ := StandardModule.stabilization_of_countablyGenerated hcg
  exact ⟨W.toIsometry.comp (EvenIsometry.inl ℂ H (StandardModule ℂ))⟩

/-! ### The unified construction -/

section Unified

variable {F : GHilb B}

/-- The graded ⋆-homomorphism `χ_Φ = d_H ∘ (id_𝒮 ⊗̂ Φ) ∘ Δ : 𝒮 → 𝔄 𝒦_B(H ⊗ F)` of a
suspended asymptotic morphism `d` and a cycle `(H ⊗ A, Φ)`. -/
def suspCycleHom (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    𝒮 →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F) :=
  (ampSusp H d).comp ((MaxGradedTensor.map (GradedHom.id 𝒮) Φ).comp Δ)

/-- The unified formula on elements: `χ_Φ(f) = d_H((id ⊗̂ Φ)(Δ f))`. (This is the only place
where `suspCycleHom` is unfolded; see the performance note in the module docstring.) -/
theorem suspCycleHom_apply (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) (f : 𝒮) :
    suspCycleHom d H Φ f = ampSusp H d (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f)) := by
  unfold suspCycleHom
  -- name the abstracted instance proofs first: this avoids comparing them inside `ampSusp`
  generalize_proofs
  exact (GradedHom.comp_apply _ _ f).trans (congrArg _ (GradedHom.comp_apply _ _ f))

/-- `s ↦ χ_{Φ_s}(f)` is norm-continuous for a fixed-carrier homotopy `(Φ_s)`. -/
theorem continuous_suspCycleHom (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : unitInterval → 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A))
    (hΦ : ∀ f, Continuous fun s => Φ s f) (f : 𝒮) :
    Continuous fun s => suspCycleHom d H (Φ s) f := by
  have h : (fun s => suspCycleHom d H (Φ s) f) =
      fun s => ampSusp H d (MaxGradedTensor.map (GradedHom.id 𝒮) (Φ s) (Δ f)) :=
    funext fun s => suspCycleHom_apply d H (Φ s) f
  rw [h]
  exact (ampSusp H d).continuous.comp
    (MaxGradedTensor.continuous_map_family (fun _ => GradedHom.id 𝒮) Φ
      (fun _ => continuous_const) hΦ (Δ f))

/-! ### Naturality and additivity of the unified formula -/

/-- Naturality of `χ_Φ` for even isometries of the Hilbert space:
`χ_{Ad(V ⊗ 1_A) ∘ Φ} = 𝔄(Ad(V ⊗ 1_F)) ∘ χ_Φ`. -/
theorem suspCycleHom_isometryTensor (d : SuspAsymptoticHom A 𝒦[B](F)) {H H' : GHilb ℂ}
    [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace H']
    (V : EvenIsometry ℂ H H') (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    suspCycleHom d H' ((HilbTensor.isometryTensor A A V).embCompacts.comp Φ) =
      (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts).comp
        (suspCycleHom d H Φ) := by
  have h1 : MaxGradedTensor.map (GradedHom.id 𝒮)
        ((HilbTensor.isometryTensor A A V).embCompacts.comp Φ) =
      (MaxGradedTensor.map (GradedHom.id 𝒮) (HilbTensor.isometryTensor A A V).embCompacts).comp
        (MaxGradedTensor.map (GradedHom.id 𝒮) Φ) :=
    (MaxGradedTensor.map_comp (GradedHom.id 𝒮) (HilbTensor.isometryTensor A A V).embCompacts
      (GradedHom.id 𝒮) Φ).symm
  have h2 := ampSusp_naturality (F := F) d V
  refine GradedHom.ext fun f => ?_
  have h3 : MaxGradedTensor.map (GradedHom.id 𝒮)
        ((HilbTensor.isometryTensor A A V).embCompacts.comp Φ) (Δ f) =
      MaxGradedTensor.map (GradedHom.id 𝒮) (HilbTensor.isometryTensor A A V).embCompacts
        (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f)) :=
    (DFunLike.congr_fun h1 (Δ f)).trans (GradedHom.comp_apply _ _ _)
  have h4 : ampSusp H' d (MaxGradedTensor.map (GradedHom.id 𝒮)
        (HilbTensor.isometryTensor A A V).embCompacts
        (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))) =
      AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts
        (ampSusp H d (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))) :=
    (GradedHom.comp_apply _ _ _).symm.trans
      ((DFunLike.congr_fun h2 (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))).trans
        (GradedHom.comp_apply _ _ _))
  exact (suspCycleHom_apply d H' _ f).trans (((congrArg (ampSusp H' d) h3).trans h4).trans
    ((congrArg (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts)
      (suspCycleHom_apply d H Φ f).symm).trans (GradedHom.comp_apply _ _ _).symm))

/-- Additivity of `χ_Φ` in `Φ`: if `Ψ = Φ₁ + Φ₂` pointwise then `χ_Ψ = χ_{Φ₁} + χ_{Φ₂}`
pointwise. -/
theorem suspCycleHom_add (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Ψ Φ₁ Φ₂ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A))
    (h : ∀ f, Ψ f = Φ₁ f + Φ₂ f) (f : 𝒮) :
    suspCycleHom d H Ψ f = suspCycleHom d H Φ₁ f + suspCycleHom d H Φ₂ f :=
  (suspCycleHom_apply d H Ψ f).trans
    (((congrArg (ampSusp H d) (maxGradedTensor_map_id_add Ψ Φ₁ Φ₂ h (Δ f))).trans
      (map_add (ampSusp H d) _ _)).trans
      (congrArg₂ (· + ·) (suspCycleHom_apply d H Φ₁ f).symm (suspCycleHom_apply d H Φ₂ f).symm))

/-! ### The class of a standard homomorphism -/

/-- A standard homomorphism transported to `ℓ̂² ⊗ A` along an even unitary `U : ℓ̂² ⊗ A ≅ Ĥ_A`:
`Ad(U⁻¹) ∘ φ`. -/
def stdTransport (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)) (φ : StandardHom A) :
    𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A) :=
  U.symm.toIsometry.embCompacts.comp φ

/-- The class `R(φ) = [ℓ̂² ⊗ F, χ_Φ]_𝔄` of a standard homomorphism `φ`, with `Φ = Ad(U⁻¹) ∘ φ`
(vault `asymptotic_morphism_induces_k_homomorphism_proof`). -/
def stdClass (d : SuspAsymptoticHom A 𝒦[B](F))
    (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)) (φ : StandardHom A) : K B :=
  cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] F)) (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ))

/-- Descent through standard homotopy: `R` is constant on `≈`-classes. -/
theorem stdClass_eq_of_standardEquiv (d : SuspAsymptoticHom A 𝒦[B](F))
    (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)) {φ φ' : StandardHom A}
    (h : StandardEquiv φ φ') : stdClass d U φ = stdClass d U φ' := by
  obtain ⟨χ, rfl, rfl⟩ := h
  have hc : ∀ f, Continuous fun s => stdTransport U (χ.toFun s) f := fun f =>
    U.symm.toIsometry.embCompacts.continuous.comp
      (continuous_induced_rng.2 (χ.continuous_apply f))
  exact cayleyClass_eq_of_homotopy (GHilb.of (StdHilb ⊗ᴴ[B] F))
    (fun s => suspCycleHom d (GHilb.of StdHilb) (stdTransport U (χ.toFun s)))
    (fun f => continuous_suspCycleHom d (GHilb.of StdHilb)
      (fun s => stdTransport U (χ.toFun s)) hc f)

/-- The even unitary `Ĥ_A ⊕ Ĥ_A ≅ Ĥ_A` induced by `U : ℓ̂² ⊗ A ≅ Ĥ_A` and an even unitary
`w : ℓ̂² ⊕ ℓ̂² ≅ ℓ̂²`. -/
def stdSumUnitary (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A))
    (w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb) :
    EvenUnitary A (StandardModule A ⊕[A] StandardModule A) (StandardModule A) :=
  (U.symm.sumMap U.symm).trans ((tensorSumUnitary A A w).trans U)

lemma stdSumUnitary_inl (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A))
    (w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb) :
    U.symm.toIsometry.comp ((stdSumUnitary U w).toIsometry.comp
      (EvenIsometry.inl A (StandardModule A) (StandardModule A))) =
    (HilbTensor.isometryTensor A A (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).comp
      U.symm.toIsometry := EvenIsometry.ext fun x => by
  change U.symm (U (tensorSumUnitary A A w (HilbertModules.DirectSum.mk (A := A)
    (U.symm x) (U.symm (0 : StandardModule A))))) = _
  rw [EvenUnitary.symm_apply_apply, EvenUnitary.map_zero]
  exact tensorSumUnitary_inl A A w (U.symm x)

lemma stdSumUnitary_inr (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A))
    (w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb) :
    U.symm.toIsometry.comp ((stdSumUnitary U w).toIsometry.comp
      (EvenIsometry.inr A (StandardModule A) (StandardModule A))) =
    (HilbTensor.isometryTensor A A (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).comp
      U.symm.toIsometry := EvenIsometry.ext fun x => by
  change U.symm (U (tensorSumUnitary A A w (HilbertModules.DirectSum.mk (A := A)
    (U.symm (0 : StandardModule A)) (U.symm x)))) = _
  rw [EvenUnitary.symm_apply_apply, EvenUnitary.map_zero]
  exact tensorSumUnitary_inr A A w (U.symm x)

/-- The transport of `V (φ ⊕ φ') V⁻¹` is the sum of the transports of `φ` and `φ'`, moved to
the two summands of `ℓ̂² ≅ ℓ̂² ⊕ ℓ̂²`. -/
theorem stdTransport_sum (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A))
    (w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb) (φ φ' : StandardHom A) (f : 𝒮) :
    stdTransport U ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')) f =
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ)) f +
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ')) f := by
  have hs : ∀ (ι : EvenIsometry A (StandardModule A) (StandardModule A ⊕[A] StandardModule A))
      (j : EvenIsometry A (StdHilb ⊗ᴴ[A] A) (StdHilb ⊗ᴴ[A] A))
      (_ : U.symm.toIsometry.comp ((stdSumUnitary U w).toIsometry.comp ι) =
        j.comp U.symm.toIsometry) (K : 𝒦[A](StandardModule A)),
      U.symm.toIsometry.embCompacts ((stdSumUnitary U w).toIsometry.embCompacts
        (ι.embCompacts K)) = j.embCompacts (U.symm.toIsometry.embCompacts K) := fun ι j e K =>
    ((DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry
        ((stdSumUnitary U w).toIsometry.comp ι)) K).trans
      (congrArg U.symm.toIsometry.embCompacts
        (DFunLike.congr_fun (EvenIsometry.embCompacts_comp (stdSumUnitary U w).toIsometry ι)
          K))).symm.trans
      ((congrArg (fun k : EvenIsometry A (StandardModule A) (StdHilb ⊗ᴴ[A] A) =>
          k.embCompacts K) e).trans
        (DFunLike.congr_fun (EvenIsometry.embCompacts_comp j U.symm.toIsometry) K))
  change U.symm.toIsometry.embCompacts ((stdSumUnitary U w).toIsometry.embCompacts
    (φ.directSum φ' f)) =
    (HilbTensor.isometryTensor A A
      (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts
        (U.symm.toIsometry.embCompacts (φ f)) +
    (HilbTensor.isometryTensor A A
      (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts
        (U.symm.toIsometry.embCompacts (φ' f))
  exact (congrArg (fun K : 𝒦[A](StandardModule A ⊕[A] StandardModule A) =>
      U.symm.toIsometry.embCompacts ((stdSumUnitary U w).toIsometry.embCompacts K))
      (directSum_apply_eq_add φ φ' f)).trans
    ((congrArg U.symm.toIsometry.embCompacts
      (map_add (stdSumUnitary U w).toIsometry.embCompacts _ _)).trans
      ((map_add U.symm.toIsometry.embCompacts _ _).trans
        (congrArg₂ (· + ·)
          (hs (EvenIsometry.inl A (StandardModule A) (StandardModule A))
            (HilbTensor.isometryTensor A A
              (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb)))
            (stdSumUnitary_inl U w) (φ f))
          (hs (EvenIsometry.inr A (StandardModule A) (StandardModule A))
            (HilbTensor.isometryTensor A A
              (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb)))
            (stdSumUnitary_inr U w) (φ' f)))))

/-- Additivity of `R` for the unitary `stdSumUnitary U w`. -/
theorem stdClass_add (d : SuspAsymptoticHom A 𝒦[B](F))
    (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A))
    (w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb) (φ φ' : StandardHom A) :
    stdClass d U ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')) =
      stdClass d U φ + stdClass d U φ' := by
  have hn : ∀ (v : EvenIsometry ℂ StdHilb StdHilb) (Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A)) (f : 𝒮),
      suspCycleHom d (GHilb.of StdHilb) ((HilbTensor.isometryTensor A A v).embCompacts.comp Φ) f =
        AsymptoticAlgebra.map (HilbTensor.isometryTensor B F v).embCompacts
          (suspCycleHom d (GHilb.of StdHilb) Φ f) := fun v Φ f =>
    (DFunLike.congr_fun (suspCycleHom_isometryTensor d (H := GHilb.of StdHilb)
      (H' := GHilb.of StdHilb) v Φ) f).trans (GradedHom.comp_apply _ _ f)
  have hσ : ∀ f, suspCycleHom d (GHilb.of StdHilb) (stdTransport U
        ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ'))) f =
      AsymptoticAlgebra.map (HilbTensor.isometryTensor B F
          (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts
        (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ) f) +
      AsymptoticAlgebra.map (HilbTensor.isometryTensor B F
          (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts
        (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ') f) := fun f =>
    (suspCycleHom_add d (GHilb.of StdHilb)
      (stdTransport U ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')))
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ))
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ'))
      (stdTransport_sum U w φ φ') f).trans
      (congrArg₂ (· + ·)
        (hn (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb)) (stdTransport U φ) f)
        (hn (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb)) (stdTransport U φ') f))
  exact cayleyClass_add_of_unitary (G := GHilb.of (StdHilb ⊗ᴴ[B] F)) (tensorSumUnitary B F w)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb)))
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb)))
    (tensorSumUnitary_inl B F w) (tensorSumUnitary_inr B F w)
    (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ))
    (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ'))
    (suspCycleHom d (GHilb.of StdHilb) (stdTransport U
      ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')))) hσ

/-- The formula for `R` on a cycle with carrier `H ⊗ A`, moved to a standard cycle along an even
isometry `v : H → ℓ̂²` and `U`. -/
theorem stdClass_isometryTensor (d : SuspAsymptoticHom A 𝒦[B](F))
    (U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (v : EvenIsometry ℂ H StdHilb)
    (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    stdClass d U ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ) =
      cayleyClass (GHilb.of (H ⊗ᴴ[B] F)) (suspCycleHom d H Φ) := by
  have e : U.symm.toIsometry.comp (U.toIsometry.comp (HilbTensor.isometryTensor A A v)) =
      HilbTensor.isometryTensor A A v := EvenIsometry.ext fun x => U.symm_apply_apply _
  have ht : stdTransport U
      ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ) =
      (HilbTensor.isometryTensor A A v).embCompacts.comp Φ := GradedHom.ext fun f =>
    (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry
      (U.toIsometry.comp (HilbTensor.isometryTensor A A v))) (Φ f)).symm.trans
      (congrArg (fun k : EvenIsometry A (H ⊗ᴴ[A] A) (StdHilb ⊗ᴴ[A] A) => k.embCompacts (Φ f)) e)
  have h1 : suspCycleHom d (GHilb.of StdHilb) (stdTransport U
      ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ)) =
      (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F v).embCompacts).comp
        (suspCycleHom d H Φ) :=
    (congrArg (suspCycleHom d (GHilb.of StdHilb)) ht).trans
      (suspCycleHom_isometryTensor d (H := H) (H' := GHilb.of StdHilb) v Φ)
  exact (congrArg (cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] F))) h1).trans
    (cayleyClass_embCompacts (G := GHilb.of (H ⊗ᴴ[B] F)) (G' := GHilb.of (StdHilb ⊗ᴴ[B] F))
      (HilbTensor.isometryTensor B F v) (suspCycleHom d H Φ))

/-- **Vault `asymptotic_morphism_induces_k_homomorphism` (unified construction).** A suspended
asymptotic morphism `d : 𝒮 ⊗̂ A ⇢ 𝒦_B(F)` induces a group homomorphism `d_* : K(A) → K(B)` with
`d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄` for every separable graded Hilbert space `H`. -/
theorem exists_suspKMap (d : SuspAsymptoticHom A 𝒦[B](F)) :
    ∃ κ : K A →+ K B, ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)),
      κ (K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩) =
        cayleyClass (GHilb.of (H ⊗ᴴ[B] F)) (suspCycleHom d H Φ) := by
  obtain ⟨U⟩ := nonempty_stdHilbTensorUnitary A
  obtain ⟨w⟩ := StandardModule.stabilization_standard ℂ
  refine ⟨K.liftStandardHom (stdClass d U) (fun _ _ h => stdClass_eq_of_standardEquiv d U h)
    (stdSumUnitary U w) (stdClass_add d U w), fun H _ Φ => ?_⟩
  obtain ⟨v⟩ := nonempty_evenIsometry_stdHilb H
  have hm : K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩ = K.mk (Cycle.standard
      ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ)) :=
    (K.mk_embCompacts (G := GHilb.of (H ⊗ᴴ[A] A)) (G' := GHilb.of (StandardModule A))
      (U.toIsometry.comp (HilbTensor.isometryTensor A A v)) Φ).symm
  rw [hm, K.liftStandardHom_mk_standard]
  exact stdClass_isometryTensor d U H v Φ

/-- The homomorphism `d_* : K(A) → K(B)` induced by a suspended asymptotic morphism
`d : 𝒮 ⊗̂ A ⇢ 𝒦_B(F)`. -/
def suspKMap (d : SuspAsymptoticHom A 𝒦[B](F)) : K A →+ K B := (exists_suspKMap d).choose

/-- The defining formula `d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄`. -/
theorem suspKMap_mk (d : SuspAsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    suspKMap d (K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩) =
      cayleyClass (GHilb.of (H ⊗ᴴ[B] F)) (suspCycleHom d H Φ) :=
  (exists_suspKMap d).choose_spec H Φ

/-- Every class in `K(A)` is represented on `ℓ̂² ⊗ A` (standard form theorem, item 1, and
`ℓ̂² ⊗ A ≅ Ĥ_A`). -/
theorem K.exists_mk_stdHilbTensor (x : K A) :
    ∃ Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A), x = K.mk ⟨GHilb.of (StdHilb ⊗ᴴ[A] A), Φ⟩ := by
  obtain ⟨φ, rfl⟩ := K.exists_mk_standard x
  obtain ⟨U⟩ := nonempty_stdHilbTensorUnitary A
  exact ⟨U.symm.toIsometry.embCompacts.comp φ,
    (K.mk_embCompacts (G := GHilb.of (StandardModule A)) (G' := GHilb.of (StdHilb ⊗ᴴ[A] A))
      U.symm.toIsometry φ).symm⟩

/-- Uniqueness: `d_*` is determined by the formula on cycles with carrier `ℓ̂² ⊗ A`. -/
theorem suspKMap_unique (d : SuspAsymptoticHom A 𝒦[B](F)) (κ : K A →+ K B)
    (h : ∀ Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A),
      κ (K.mk ⟨GHilb.of (StdHilb ⊗ᴴ[A] A), Φ⟩) =
        cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] F)) (suspCycleHom d (GHilb.of StdHilb) Φ)) :
    κ = suspKMap d := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K.exists_mk_stdHilbTensor x
  exact (h Φ).trans (suspKMap_mk d (GHilb.of StdHilb) Φ).symm

end Unified

/-! ### Unsuspended asymptotic morphisms -/

section Unsuspended

variable {F : GHilb B}

/-- The counit extension commutes with amplification: `(ρ^ε)_H = (ρ_H)^ε`, i.e.
`(ρ^ε)_H = ρ_H ∘ (ε ⊗̂ id)` under the scalar-unit identification. -/
theorem ampSusp_counitExt (ρ : AsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] :
    ampSusp H (counitExt ρ) = counitExt (amp H ρ) := by
  refine (ampSusp_unique H (counitExt ρ) (counitExt (amp H ρ)) fun f k a => ?_).symm
  have h1 : counitExt (amp H ρ) (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))) =
      f 0 • amp H ρ (ampJ H A (MaxGradedTensor.tmul k a)) := counitExt_tmul _ _ _
  have h2 : counitExt ρ (MaxGradedTensor.tmul f a) = f 0 • ρ a := counitExt_tmul _ _ _
  have h3 : counitExt ρ (MaxGradedTensor.tmul (grading f) a) = f 0 • ρ a :=
    (counitExt_tmul ρ (grading f) a).trans
      (congrArg (· • ρ a) ((SpectralAlgebra.grading_apply f 0).trans (congrArg f neg_zero)))
  have hk : ampLeft H B F k =
      ampLeft H B F (Grading.evenPart k) + ampLeft H B F (Grading.oddPart k) :=
    (congrArg (ampLeft H B F) (Grading.evenPart_add_oddPart k).symm).trans (map_add _ _ _)
  have hl : ampIncl H B F (counitExt (amp H ρ)
      (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
      f 0 • (ampLeft H B F k * ampRight H B F (ρ a)) :=
    (congrArg (ampIncl H B F) h1).trans ((map_smul (ampIncl H B F) (f 0) _).trans
      (congrArg (f 0 • ·) (amp_ampJ_tmul H ρ k a)))
  have hr : ampLeft H B F (Grading.evenPart k) *
        ampRight H B F (counitExt ρ (MaxGradedTensor.tmul f a)) +
        ampLeft H B F (Grading.oddPart k) *
          ampRight H B F (counitExt ρ (MaxGradedTensor.tmul (grading f) a)) =
      ampLeft H B F (Grading.evenPart k) * ampRight H B F (f 0 • ρ a) +
        ampLeft H B F (Grading.oddPart k) * ampRight H B F (f 0 • ρ a) :=
    congrArg₂ (fun x y => ampLeft H B F (Grading.evenPart k) * ampRight H B F x +
      ampLeft H B F (Grading.oddPart k) * ampRight H B F y) h2 h3
  have hs := smul_mul_split (f 0) hk (map_smul (ampRight H B F) (f 0) (ρ a))
  exact hl.trans (hs.symm.trans hr.symm)

/-- For a counit extension the unified formula reduces to `ρ_H ∘ Φ`. -/
theorem suspCycleHom_counitExt (ρ : AsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    suspCycleHom (counitExt ρ) H Φ = (amp H ρ).comp Φ :=
  GradedHom.ext fun f =>
    (suspCycleHom_apply (counitExt ρ) H Φ f).trans
      ((DFunLike.congr_fun (ampSusp_counitExt ρ H)
        (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))).trans
        (((GradedHom.comp_apply (counitExt (amp H ρ))
            ((MaxGradedTensor.map (GradedHom.id 𝒮) Φ).comp Δ) f).trans
          (congrArg (counitExt (amp H ρ))
            (GradedHom.comp_apply (MaxGradedTensor.map (GradedHom.id 𝒮) Φ) Δ f))).symm.trans
          (DFunLike.congr_fun (counitExt_comp_map_comp_comul (amp H ρ) Φ) f)))

/-- The homomorphism `ρ_* : K(A) → K(B)` induced by an asymptotic morphism `ρ : A ⇢ 𝒦_B(F)`:
the unified construction applied to the counit extension `ρ^ε`. -/
def asympKMap (ρ : AsymptoticHom A 𝒦[B](F)) : K A →+ K B := suspKMap (counitExt ρ)

/-- **Vault `asymptotic_morphism_induces_k_homomorphism` (unsuspended morphisms).**
`ρ_*[H ⊗ A, Φ] = [H ⊗ F, ρ_H ∘ Φ]_𝔄`. -/
theorem asympKMap_mk (ρ : AsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    asympKMap ρ (K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩) =
      cayleyClass (GHilb.of (H ⊗ᴴ[B] F)) ((amp H ρ).comp Φ) := by
  rw [asympKMap, suspKMap_mk, suspCycleHom_counitExt]

/-- The same formula in terms of `AsymptoticAlgebra.index`: on a standard cycle, `ρ_*` is the
index of the amplified morphism `ρ_H`. -/
theorem asympKMap_mk_eq_index (ρ : AsymptoticHom A 𝒦[B](F)) (H : GHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    asympKMap ρ (K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩) =
      AsymptoticAlgebra.index (F := GHilb.of (H ⊗ᴴ[B] F)) (amp H ρ) Φ :=
  asympKMap_mk ρ H Φ

end Unsuspended

/-! ### Identity normalization -/

/-- **Vault `asymptotic_morphism_induces_k_homomorphism` (identity normalization).** For `F = B`
and `ρ(b) = [t ↦ L_b]`, the induced map is the identity of `K(B)`. -/
theorem asympKMap_leftMul :
    asympKMap (F := GHilb.of B) ((AsymptoticAlgebra.const 𝒦[B](B)).comp (leftMulCompacts B)) =
      AddMonoidHom.id (K B) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K.exists_mk_stdHilbTensor x
  have hJ : (GradedHom.id 𝒦[B](StdHilb ⊗ᴴ[B] B)).comp (ampJ StdHilb B) =
      (ampQ StdHilb B B).comp (MaxGradedTensor.map (GradedHom.id _) (leftMulCompacts B)) :=
    MaxGradedTensor.hom_ext fun k b => Subtype.ext
      ((coe_ampJ_tmul StdHilb B k b).trans (Eq.symm
        ((congrArg (fun z => (ampQ StdHilb B B z : 𝓛[B](StdHilb ⊗ᴴ[B] B)))
          (MaxGradedTensor.map_tmul (GradedHom.id _) (leftMulCompacts B) k b)).trans
          (coe_ampQ_tmul StdHilb B B k (leftMulCompacts B b)))))
  have h := amp_const StdHilb (leftMulCompacts B) (GradedHom.id _) hJ
  have h2 := asympKMap_mk (F := GHilb.of B)
    ((AsymptoticAlgebra.const 𝒦[B](B)).comp (leftMulCompacts B)) (GHilb.of StdHilb) Φ
  have h' : amp StdHilb ((AsymptoticAlgebra.const 𝒦[B](B)).comp (leftMulCompacts B)) =
      AsymptoticAlgebra.const 𝒦[B](StdHilb ⊗ᴴ[B] B) := h.trans (GradedHom.comp_id _)
  have h4 : cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] B))
      ((amp StdHilb ((AsymptoticAlgebra.const 𝒦[B](B)).comp (leftMulCompacts B))).comp Φ) =
      cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] B))
        ((AsymptoticAlgebra.const 𝒦[B](StdHilb ⊗ᴴ[B] B)).comp Φ) :=
    congrArg (fun α : 𝒦[B](StdHilb ⊗ᴴ[B] B) →⋆ᵍ 𝔄 𝒦[B](StdHilb ⊗ᴴ[B] B) =>
      cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] B)) (α.comp Φ)) h'
  have h5 : cayleyClass (GHilb.of (StdHilb ⊗ᴴ[B] B))
        ((AsymptoticAlgebra.const 𝒦[B](StdHilb ⊗ᴴ[B] B)).comp Φ) =
      K.mk ⟨GHilb.of (StdHilb ⊗ᴴ[B] B), Φ⟩ :=
    cayleyClass_const (GHilb.of (StdHilb ⊗ᴴ[B] B)) Φ
  exact h2.trans (h4.trans h5)

end IndexTheory.KTheory

end
