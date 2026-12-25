/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.HilbertSpaceTensor

@[expose] public section

/-!
# Associativity, flip and carrier maps for tensor products with graded Hilbert spaces

Vault: `statements/hilbert_space_tensor_maps.md` (items 1, 2),
`statements/hilbert_space_tensor_identities.md` (items 1, 2),
`statements/hilbert_space_tensor_carrier_maps.md` (items 1–3), and their proofs.

Notation: `H ⊗ᴴ[B] F` is the tensor product of a graded Hilbert space `H` with a graded Hilbert
`B`-module `F` (`HilbTensor`), `X ⊗ 1` is `HilbTensor.tensorOne`, `1 ⊗̂ T` is
`HilbTensor.oneTensor`; for graded Hilbert spaces `H₁ ⊗ H₂` is `H₁ ⊗ᴴ[ℂ] H₂`.

**Status.** Complete (no `sorry`).

## Main definitions

* `EvenUnitary.conj U : 𝓛_A(E) →⋆ᵍ 𝓛_A(E')`, `T ↦ U T U⁻¹`, conjugation by an even unitary.
* `HilbTensor.assoc`: the associativity unitary `𝖺 : (H₁ ⊗ H₂) ⊗ F ≅ H₁ ⊗ (H₂ ⊗ F)`,
  `(ξ ⊗ η) ⊗ x ↦ ξ ⊗ (η ⊗ x)` (vault `hilbert_space_tensor_maps`, item 1).
* `HilbTensor.hilbFlip`: the graded flip `σ : H₁ ⊗ H₂ ≅ H₂ ⊗ H₁` of graded Hilbert spaces,
  `ξ ⊗ η ↦ (-1)^{∂ξ∂η} η ⊗ ξ`, with `σ (X ⊗ 1) σ⁻¹ = 1 ⊗̂ X` and `σ (1 ⊗̂ Y) σ⁻¹ = Y ⊗ 1`
  (`hilbFlip_conj_tensorOne`, `hilbFlip_conj_oneTensor`).
* `InteriorTensor.sliceUnitary`, `InteriorTensor.boundedLift`: the extension principle (below).
* `HilbTensor.flipUnitary`: the flip unitary `𝗌 : H₁ ⊗ (H₂ ⊗ F) ≅ H₂ ⊗ (H₁ ⊗ F)`,
  `ξ ⊗ (η ⊗ x) ↦ (-1)^{∂ξ∂η} η ⊗ (ξ ⊗ x)` (vault `hilbert_space_tensor_maps`, item 2).
* `HilbTensor.moduleIsometry`, `HilbTensor.moduleUnitary`, `HilbTensor.sumUnitaryRight`,
  `HilbTensor.coeffUnitary`: the
  unitaries `H ⊗ F ≅ H ⊗ F'` (`ξ ⊗ x ↦ ξ ⊗ W x`), `H ⊗ (F ⊕ F') ≅ (H ⊗ F) ⊕ (H ⊗ F')` and
  `(H ⊗ F) ⊗_ρ C' ≅ H ⊗ (F ⊗_ρ C')` (vault `hilbert_space_tensor_carrier_maps`).

## Main statements

* `HilbTensor.assoc_conj_tensorOne_tensorOne`, `assoc_conj_tensorOne_oneTensor`,
  `assoc_conj_oneTensor`: vault `hilbert_space_tensor_identities`, item 1.
* `HilbTensor.flip_conj_tensorOne`, `flip_conj_oneTensor_tensorOne`,
  `flip_conj_oneTensor_oneTensor`: vault `hilbert_space_tensor_identities`, item 2.
* Uniqueness clauses: `assoc_unique`, `flip_unique`, `moduleUnitary_unique`,
  `sumUnitaryRight_unique`, `coeffUnitary_unique`; `flip_symm` (the inverse of the flip is the
  flip in the other order).

## Method

The main tool (`InteriorTensor.sliceUnitary`) is the extension principle of the vault proofs, for
interior tensor products `H ⊗ (E ⊗_ι F)` whose second factor is itself completed: a trilinear
`L : H × E × F → G` with `⟨L(ξ, x, y), L(ξ', x', y')⟩ = ⟨ξ, ξ'⟩ ⟨y, ι⟨x, x'⟩ y'⟩` first extends,
for fixed `ξ`, to a bounded map `E ⊗_ι F → G` (`InteriorTensor.boundedLift`), and then to an even
unitary `H ⊗ (E ⊗_ι F) ≅ G`. It yields `𝖺⁻¹` and the inverse of the coefficient change. The flip
is `𝗌 = 𝖺 ∘ (σ ⊗ 1) ∘ 𝖺⁻¹`; its conjugation identities follow from those of `𝖺` and `σ`.

The formulas with signs `(-1)^{∂ξ∂η}` are stated for homogeneous vectors (`flip_tmul_sign`); the
defining formula `flip_tmul` uses the even and odd parts `ξ = ξ₀ + ξ₁` instead:
`𝗌 (ξ ⊗ (η ⊗ x)) = η ⊗ (ξ₀ ⊗ x) + γη ⊗ (ξ₁ ⊗ x)`.

## Deviations

* Only the plain (non-Real) versions are formalized.
* The conjugation identities are stated as `U.conj S = T` with `EvenUnitary.conj`, i.e.
  `U S U⁻¹ = T`.
* The flip is defined as `𝖺 ∘ (σ ⊗ 1) ∘ 𝖺⁻¹` rather than directly; its values on simple tensors
  (`flip_tmul`, `flip_tmul_sign`) and uniqueness (`flip_unique`) are those of the vault.
* Homogeneity of degree `p` is encoded as `γ ξ = (-1)^p • ξ` with `p : ℕ` (in `flip_tmul_sign`,
  `hilbFlip_tmul_sign`, `flip_unique`), and the sign `(-1)^{∂ξ∂η}` as `(-1 : ℂ)^(p * q)`.
* The vault's `F ⊗_ρ C'` is `F ⊗_[leftMulHom.comp ρ] C` (the project's notation for the interior
  tensor product with the algebra along `ρ`); the target algebra is called `C` in Lean.
-/

open scoped ComplexOrder RightActions TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

/-! ### Conjugation by even unitaries -/

namespace EvenUnitary

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E E' E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Aᵐᵒᵖ E''] [CStarModule Aᵐᵒᵖ E'']
  [CompleteSpace E''] [GradedHilbertModule A E'']

/-- An even unitary is continuous. -/
lemma continuous_coe (U : EvenUnitary A E E') : Continuous U := U.toIsometry.continuous

/-- `U T U⁻¹` as an adjointable operator, with adjoint `U T⋆ U⁻¹`. -/
def conjAdj (U : EvenUnitary A E E') (T : 𝓛[A](E)) : 𝓛[A](E') :=
  ⟨fun y => U (T (U.symm y)), fun y => U (T.adjoint (U.symm y)), fun x y => by
    calc ⟪U (T (U.symm x)), y⟫_[A] = ⟪U (T (U.symm x)), U (U.symm y)⟫_[A] := by
          rw [U.apply_symm_apply]
      _ = ⟪U.symm x, T.adjoint (U.symm y)⟫_[A] := by
          rw [U.hinner_map, Adjointable.hinner_adjoint]
      _ = ⟪U (U.symm x), U (T.adjoint (U.symm y))⟫_[A] := (U.hinner_map _ _).symm
      _ = ⟪x, U (T.adjoint (U.symm y))⟫_[A] := by rw [U.apply_symm_apply]⟩

/-- **Conjugation** `T ↦ U T U⁻¹` by an even unitary `U : E → E'`, a graded ⋆-homomorphism
`𝓛_A(E) → 𝓛_A(E')`. -/
def conj (U : EvenUnitary A E E') : 𝓛[A](E) →⋆ᵍ 𝓛[A](E') where
  toFun := U.conjAdj
  map_smul' c T := Adjointable.ext fun y => U.map_smul c _
  map_zero' := Adjointable.ext fun _ => U.map_zero
  map_add' S T := Adjointable.ext fun y => U.map_add _ _
  map_mul' S T := Adjointable.ext fun y => by
    change U (S (T (U.symm y))) = U (S (U.symm (U (T (U.symm y)))))
    rw [U.symm_apply_apply]
  map_star' T := Adjointable.ext fun _ => rfl
  map_grading' T := Adjointable.ext fun y => by
    change U (gradingOp (A := A) (T (gradingOp (A := A) (U.symm y)))) =
      gradingOp (A := A) (U (T (U.symm (gradingOp (A := A) y))))
    rw [U.symm.map_gradingOp, U.map_gradingOp]

lemma conj_apply (U : EvenUnitary A E E') (T : 𝓛[A](E)) (y : E') :
    U.conj T y = U (T (U.symm y)) := rfl

@[simp] lemma conj_apply_apply (U : EvenUnitary A E E') (T : 𝓛[A](E)) (x : E) :
    U.conj T (U x) = U (T x) := by
  rw [conj_apply, U.symm_apply_apply]

/-- `U T U⁻¹ = S` iff `U T = S U`. -/
lemma conj_eq_iff (U : EvenUnitary A E E') {T : 𝓛[A](E)} {S : 𝓛[A](E')} :
    U.conj T = S ↔ ∀ x, U (T x) = S (U x) :=
  ⟨fun h x => by rw [← h, conj_apply_apply],
    fun h => Adjointable.ext fun y => by rw [conj_apply, h, U.apply_symm_apply]⟩

lemma conj_trans (U : EvenUnitary A E E') (V : EvenUnitary A E' E'') (T : 𝓛[A](E)) :
    (U.trans V).conj T = V.conj (U.conj T) :=
  (conj_eq_iff _).mpr fun x => by
    rw [trans_apply, trans_apply, conj_apply_apply, conj_apply_apply]

lemma conj_symm_conj (U : EvenUnitary A E E') (T : 𝓛[A](E)) : U.symm.conj (U.conj T) = T :=
  Adjointable.ext fun y => by rw [conj_apply, conj_apply, U.symm.apply_symm_apply,
    U.symm_apply_apply]

/-- On compact operators, `EvenIsometry.embCompacts` of an even unitary is conjugation. -/
lemma embCompacts_toIsometry (U : EvenUnitary A E E') (K : 𝒦[A](E)) :
    (U.toIsometry.embCompacts K : 𝓛[A](E')) = U.conj (K : 𝓛[A](E)) :=
  Adjointable.ext fun y => EvenIsometry.embCompacts_unitary_apply U K y

/-- `U⁻¹ S U = T` if `U T U⁻¹ = S`. -/
lemma symm_conj_eq_of_conj_eq (U : EvenUnitary A E E') {T : 𝓛[A](E)} {S : 𝓛[A](E')}
    (h : U.conj T = S) : U.symm.conj S = T := by
  rw [← h, conj_symm_conj]

@[simp] lemma symm_symm_apply (U : EvenUnitary A E E') (x : E) : U.symm.symm x = U x :=
  U.symm.injective ((U.symm.apply_symm_apply x).trans (U.symm_apply_apply x).symm)

/-- `U (U⁻¹ T U) U⁻¹ = T`. -/
lemma conj_conj_symm (U : EvenUnitary A E E') (T : 𝓛[A](E')) : U.conj (U.symm.conj T) = T :=
  Adjointable.ext fun y => by
    rw [conj_apply, conj_apply, apply_symm_apply, symm_symm_apply, apply_symm_apply]

/-- `U_* (U⁻¹)_* K = K` on compact operators. -/
lemma embCompacts_symm_embCompacts (U : EvenUnitary A E E') (K : 𝒦[A](E')) :
    U.toIsometry.embCompacts (U.symm.toIsometry.embCompacts K) = K :=
  Subtype.ext ((embCompacts_toIsometry _ _).trans
    ((congrArg U.conj (embCompacts_toIsometry _ _)).trans (conj_conj_symm U _)))

/-- Conjugation by an even unitary is bijective on compact operators. -/
lemma embCompacts_bijective (U : EvenUnitary A E E') :
    Function.Bijective U.toIsometry.embCompacts :=
  ⟨EvenIsometry.embCompacts_injective _, fun K =>
    ⟨U.symm.toIsometry.embCompacts K, embCompacts_symm_embCompacts U K⟩⟩

/-- `K U = U (U⁻¹ K U)`, pointwise. -/
lemma apply_symm_embCompacts (U : EvenUnitary A E E') (K : 𝒦[A](E')) (e : E) :
    (K : 𝓛[A](E')) (U e) = U ((U.symm.toIsometry.embCompacts K : 𝓛[A](E)) e) := by
  rw [EvenIsometry.embCompacts_unitary_apply, apply_symm_apply, symm_symm_apply]

/-- `U⁻¹_* ∘ (U ∘ k)_* ∘ Φ = k_* ∘ Φ`. -/
lemma symm_embCompacts_comp_comp {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    (U : EvenUnitary A E E') (k : EvenIsometry A E'' E) (Φ : X →⋆ᵍ 𝒦[A](E'')) :
    U.symm.toIsometry.embCompacts.comp ((U.toIsometry.comp k).embCompacts.comp Φ) =
      k.embCompacts.comp Φ := by
  have e : U.symm.toIsometry.comp (U.toIsometry.comp k) = k :=
    EvenIsometry.ext fun x => U.symm_apply_apply _
  exact GradedHom.ext fun f =>
    (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry (U.toIsometry.comp k))
      (Φ f)).symm.trans (congrArg (fun j : EvenIsometry A E'' E => j.embCompacts (Φ f)) e)

/-- Conjugations along a commuting square of even unitaries agree. -/
lemma conj_conj_of_comm {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Aᵐᵒᵖ E₁] [CStarModule Aᵐᵒᵖ E₁]
    [CompleteSpace E₁] [GradedHilbertModule A E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Aᵐᵒᵖ E₂] [CStarModule Aᵐᵒᵖ E₂]
    [CompleteSpace E₂] [GradedHilbertModule A E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul Aᵐᵒᵖ E₃] [CStarModule Aᵐᵒᵖ E₃]
    [CompleteSpace E₃] [GradedHilbertModule A E₃]
    [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] [SMul Aᵐᵒᵖ E₄] [CStarModule Aᵐᵒᵖ E₄]
    [CompleteSpace E₄] [GradedHilbertModule A E₄]
    (M : EvenUnitary A E₁ E₂) (P' : EvenUnitary A E₂ E₄) (P : EvenUnitary A E₁ E₃)
    (U : EvenUnitary A E₃ E₄) (h : ∀ u, P' (M u) = U (P u)) (T : 𝓛[A](E₁)) :
    P'.conj (M.conj T) = U.conj (P.conj T) := by
  rw [← conj_trans, ← conj_trans]
  exact congrArg (fun W : EvenUnitary A E₁ E₄ => W.conj T)
    (DFunLike.ext _ _ fun u => (trans_apply _ _ u).trans ((h u).trans (trans_apply _ _ u).symm))

end EvenUnitary

/-! ### Extension principles for interior tensor products -/

namespace InteriorTensor

section Generic

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

/-- Continuous additive maps out of `E ⊗_ι F` that agree on simple tensors agree. -/
lemma eq_of_tmul {X : Type*} [TopologicalSpace X] [T2Space X] [Add X]
    {f g : E ⊗_[ι] F → X} (hf : Continuous f) (hg : Continuous g)
    (hfa : ∀ u v, f (u + v) = f u + f v) (hga : ∀ u v, g (u + v) = g u + g v)
    (h : ∀ x y, f (tmul ι x y) = g (tmul ι x y)) (u : E ⊗_[ι] F) : f u = g u := by
  induction u using induction_on ι with
  | hP => exact isClosed_eq hf hg
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h x y
    | add z w hz hw => rw [map_add, map_add, hfa, hga, hz, hw]

/-- A submodule of `E ⊗_ι F` whose closure contains all simple tensors is dense. -/
lemma dense_of_tmul_mem_closure (S : Submodule ℂ (E ⊗_[ι] F))
    (h : ∀ x y, tmul ι x y ∈ S.topologicalClosure) : Dense (S : Set (E ⊗_[ι] F)) := by
  have hle : (Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2) : Set (E ⊗_[ι] F)) ⊆
      S.topologicalClosure :=
    SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2))
  intro u
  rw [← Submodule.topologicalClosure_coe]
  exact S.isClosed_topologicalClosure.closure_subset_iff.mpr hle (dense_span_tmul ι u)

/-! #### Bounded extensions -/

section BoundedLift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
variable (L : E ⊗[ℂ] F →ₗ[ℂ] G) (C : ℝ) (hC : ∀ z, ‖L z‖ ≤ C * √‖tinner ι z z‖)

include hC in
lemma nullSpace_le_ker_of_bound : nullSpace E ι ≤ LinearMap.ker L := by
  intro z hz
  rw [LinearMap.mem_ker, ← norm_le_zero_iff]
  simpa [(mem_nullSpace ι).mp hz] using hC z

/-- `L` descended to `E ⊗_A F`. -/
def Alg.boundedLift : Alg E ι →ₗ[ℂ] G :=
  (nullSpace E ι).liftQ L (nullSpace_le_ker_of_bound ι L C hC)

lemma Alg.boundedLift_mk (z : E ⊗[ℂ] F) : Alg.boundedLift ι L C hC (Alg.mk E ι z) = L z := rfl

/-- The bounded extension `E ⊗_ι F → G` of a linear map `L` on the algebraic tensor product with
`‖L z‖ ≤ C ‖z‖`. -/
def boundedLift : E ⊗_[ι] F →L[ℂ] G :=
  ((Alg.boundedLift ι L C hC).mkContinuous C fun q => by
    induction q using Alg.induction_on with | _ z => ?_
    rw [Alg.boundedLift_mk, Alg.norm_mk]
    exact hC z).extend (toCompl ι)

lemma boundedLift_toCompl_mk (z : E ⊗[ℂ] F) :
    boundedLift ι L C hC (toCompl ι (Alg.mk E ι z)) = L z :=
  ContinuousLinearMap.extend_eq _ (denseRange_toCompl ι) (isUniformInducing_toCompl ι) _

lemma boundedLift_tmul (x : E) (y : F) : boundedLift ι L C hC (tmul ι x y) = L (x ⊗ₜ y) :=
  boundedLift_toCompl_mk ι L C hC _

end BoundedLift

/-! #### Nested simple tensors -/

section Nested

variable {A' B' : Type*} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B' F']

/-- Continuous additive maps on `(E ⊗_ι F) ⊗_κ F'` agree if they agree on `(x ⊗ y) ⊗ z`. -/
lemma eq_of_tmul_tmul_left (κ : B →⋆ᵍ 𝓛[B'](F')) {X : Type*} [TopologicalSpace X] [T2Space X]
    [Add X] {f g : (E ⊗_[ι] F) ⊗_[κ] F' → X} (hf : Continuous f) (hg : Continuous g)
    (hfa : ∀ u v, f (u + v) = f u + f v) (hga : ∀ u v, g (u + v) = g u + g v)
    (h : ∀ x y z, f (tmul κ (tmul ι x y) z) = g (tmul κ (tmul ι x y) z))
    (u : (E ⊗_[ι] F) ⊗_[κ] F') : f u = g u :=
  eq_of_tmul κ hf hg hfa hga (fun v z => eq_of_tmul ι (f := fun v => f (tmul κ v z))
    (g := fun v => g (tmul κ v z)) (hf.comp (continuous_tmul_fst κ z))
    (hg.comp (continuous_tmul_fst κ z)) (fun v w => by rw [tmul_add_left, hfa])
    (fun v w => by rw [tmul_add_left, hga]) (fun x y => h x y z) v) u

/-- Continuous additive maps on `E' ⊗_κ (E ⊗_ι F)` agree if they agree on `x' ⊗ (x ⊗ y)`. -/
lemma eq_of_tmul_tmul_right (κ : A' →⋆ᵍ 𝓛[B](E ⊗_[ι] F)) {X : Type*} [TopologicalSpace X]
    [T2Space X] [Add X] {f g : E' ⊗_[κ] (E ⊗_[ι] F) → X} (hf : Continuous f)
    (hg : Continuous g) (hfa : ∀ u v, f (u + v) = f u + f v)
    (hga : ∀ u v, g (u + v) = g u + g v)
    (h : ∀ x' x y, f (tmul κ x' (tmul ι x y)) = g (tmul κ x' (tmul ι x y)))
    (u : E' ⊗_[κ] (E ⊗_[ι] F)) : f u = g u :=
  eq_of_tmul κ hf hg hfa hga (fun x' v => eq_of_tmul ι (f := fun v => f (tmul κ x' v))
    (g := fun v => g (tmul κ x' v)) (hf.comp (creation κ x').continuous)
    (hg.comp (creation κ x').continuous) (fun v w => by rw [tmul_add_right, hfa])
    (fun v w => by rw [tmul_add_right, hga]) (fun x y => h x' x y) v) u

/-- The span of the nested simple tensors `(x ⊗ y) ⊗ z` is dense in `(E ⊗_ι F) ⊗_κ F'`. -/
lemma dense_span_tmul_tmul_left (κ : B →⋆ᵍ 𝓛[B'](F')) :
    Dense (Submodule.span ℂ (Set.range fun p : E × F × F' => tmul κ (tmul ι p.1 p.2.1) p.2.2) :
      Set ((E ⊗_[ι] F) ⊗_[κ] F')) := by
  set S := Submodule.span ℂ (Set.range fun p : E × F × F' => tmul κ (tmul ι p.1 p.2.1) p.2.2)
  refine dense_of_tmul_mem_closure κ S fun v z => ?_
  refine mem_of_dense_span (dense_span_tmul ι) S.isClosed_topologicalClosure
    ((tmulₗ κ).flip z) (continuous_tmul_fst κ z) ?_ v
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact S.le_topologicalClosure (Submodule.subset_span ⟨(x, y, z), rfl⟩)

end Nested

/-! #### The slice principle -/

section Slice

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule B G]
variable (L : H →ₗ[ℂ] E →ₗ[ℂ] F →ₗ[ℂ] G)
  (hL : ∀ ξ ξ' x x' y y', ⟪L ξ x y, L ξ' x' y'⟫_[B] = ⟪ξ, ξ'⟫_[ℂ] • ⟪y, ι ⟪x, x'⟫_[A] y'⟫_[B])

include hL in
lemma slice_hinner (ξ ξ' : H) (z w : E ⊗[ℂ] F) :
    ⟪TensorProduct.lift (L ξ) z, TensorProduct.lift (L ξ') w⟫_[B] =
      ⟪ξ, ξ'⟫_[ℂ] • tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left, smul_add]
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right, smul_add]
    | tmul x' y' => rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, hL, tinner_tmul]

include hL in
lemma slice_bound (ξ : H) (z : E ⊗[ℂ] F) :
    ‖TensorProduct.lift (L ξ) z‖ ≤ ‖ξ‖ * √‖tinner ι z z‖ :=
  le_of_eq (by rw [norm_eq_sqrt_norm_hinner (A := B) (TensorProduct.lift (L ξ) z),
    slice_hinner ι L hL, norm_smul, Real.sqrt_mul (norm_nonneg _),
    ← norm_eq_sqrt_norm_hinner (A := ℂ) ξ])

/-- The slice `x ⊗ y ↦ L(ξ, x, y)` for fixed `ξ`, a bounded map `E ⊗_ι F → G`. -/
def sliceCLM (ξ : H) : E ⊗_[ι] F →L[ℂ] G :=
  boundedLift ι (TensorProduct.lift (L ξ)) ‖ξ‖ (slice_bound ι L hL ξ)

lemma sliceCLM_toCompl_mk (ξ : H) (z : E ⊗[ℂ] F) :
    sliceCLM ι L hL ξ (toCompl ι (Alg.mk E ι z)) = TensorProduct.lift (L ξ) z :=
  boundedLift_toCompl_mk _ _ _ _ z

@[simp] lemma sliceCLM_tmul (ξ : H) (x : E) (y : F) : sliceCLM ι L hL ξ (tmul ι x y) = L ξ x y :=
  (boundedLift_tmul _ _ _ _ x y).trans (TensorProduct.lift.tmul _ _)

lemma hinner_sliceCLM (ξ ξ' : H) (u v : E ⊗_[ι] F) :
    ⟪sliceCLM ι L hL ξ u, sliceCLM ι L hL ξ' v⟫_[B] = ⟪ξ, ξ'⟫_[ℂ] • ⟪u, v⟫_[B] := by
  induction u, v using induction_on₂ ι with
  | hP =>
    exact isClosed_eq (((sliceCLM ι L hL ξ).continuous.comp continuous_fst).hinner
      ((sliceCLM ι L hL ξ').continuous.comp continuous_snd))
      (continuous_const.smul (continuous_hinner' ι continuous_fst continuous_snd))
  | h p q =>
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [sliceCLM_toCompl_mk, sliceCLM_toCompl_mk, slice_hinner ι L hL, hinner_toCompl_mk]

lemma sliceCLM_add (ξ ξ' : H) (u : E ⊗_[ι] F) :
    sliceCLM ι L hL (ξ + ξ') u = sliceCLM ι L hL ξ u + sliceCLM ι L hL ξ' u :=
  eq_of_tmul ι (g := fun u => sliceCLM ι L hL ξ u + sliceCLM ι L hL ξ' u)
    (sliceCLM ι L hL (ξ + ξ')).continuous
    ((sliceCLM ι L hL ξ).continuous.add (sliceCLM ι L hL ξ').continuous) (map_add _)
    (fun u v => by simp only [map_add]; abel)
    (fun x y => by rw [sliceCLM_tmul, sliceCLM_tmul, sliceCLM_tmul, map_add,
      LinearMap.add_apply, LinearMap.add_apply]) u

lemma sliceCLM_smul (c : ℂ) (ξ : H) (u : E ⊗_[ι] F) :
    sliceCLM ι L hL (c • ξ) u = c • sliceCLM ι L hL ξ u :=
  eq_of_tmul ι (g := fun u => c • sliceCLM ι L hL ξ u) (sliceCLM ι L hL (c • ξ)).continuous
    ((sliceCLM ι L hL ξ).continuous.const_smul c) (map_add _)
    (fun u v => by simp only [map_add, smul_add])
    (fun x y => by rw [sliceCLM_tmul, sliceCLM_tmul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply]) u

/-- `ξ ⊗ u ↦ L_ξ(u)` on the algebraic tensor product `H ⊗ (E ⊗_ι F)`. -/
def sliceLinear : H ⊗[ℂ] (E ⊗_[ι] F) →ₗ[ℂ] G :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun ξ u => sliceCLM ι L hL ξ u)
    (fun ξ ξ' u => sliceCLM_add ι L hL ξ ξ' u) (fun c ξ u => sliceCLM_smul ι L hL c ξ u)
    (fun _ u u' => map_add _ u u') (fun c _ u => map_smul _ c u)

lemma sliceLinear_tmul (ξ : H) (u : E ⊗_[ι] F) :
    sliceLinear ι L hL (ξ ⊗ₜ u) = sliceCLM ι L hL ξ u := rfl

lemma sliceLinear_hinner (z w : H ⊗[ℂ] (E ⊗_[ι] F)) :
    ⟪sliceLinear ι L hL z, sliceLinear ι L hL w⟫_[B] =
      tinner (scalarHom B (E ⊗_[ι] F)) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left]
  | tmul ξ u =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul ξ' v =>
      rw [sliceLinear_tmul, sliceLinear_tmul, hinner_sliceCLM, tinner_tmul,
        scalarHom_apply_apply, hinner_smul_right]

variable (hLb : ∀ ξ x y (b : B), L ξ x (y <• b) = L ξ x y <• b)

include hLb in
lemma sliceCLM_smul_op (ξ : H) (u : E ⊗_[ι] F) (b : B) :
    sliceCLM ι L hL ξ (u <• b) = sliceCLM ι L hL ξ u <• b :=
  eq_of_tmul ι (f := fun u => sliceCLM ι L hL ξ (u <• b))
    (g := fun u => sliceCLM ι L hL ξ u <• b)
    ((sliceCLM ι L hL ξ).continuous.comp (continuous_smul_op ι b))
    ((HilbertModules.continuous_smul_op (A := B) b).comp (sliceCLM ι L hL ξ).continuous)
    (fun u v => by simp only [smul_op_add, map_add])
    (fun u v => by simp only [smul_op_add, map_add])
    (fun x y => by simp only [tmul_smul_op, sliceCLM_tmul, hLb]) u

include hLb in
lemma sliceLinear_rightAct (b : B) (z : H ⊗[ℂ] (E ⊗_[ι] F)) :
    sliceLinear ι L hL (rightAct b z) = sliceLinear ι L hL z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ u =>
    rw [rightAct_tmul, sliceLinear_tmul, sliceLinear_tmul, sliceCLM_smul_op ι L hL hLb]

variable (hγ : ∀ ξ x y, L (gradingOp (A := ℂ) ξ) (gradingOp (A := A) x) (gradingOp (A := B) y) =
  gradingOp (A := B) (L ξ x y))

include hγ in
lemma sliceCLM_gradingOp (ξ : H) (u : E ⊗_[ι] F) :
    sliceCLM ι L hL (gradingOp (A := ℂ) ξ) (gradingOp (A := B) u) =
      gradingOp (A := B) (sliceCLM ι L hL ξ u) :=
  eq_of_tmul ι (f := fun u => sliceCLM ι L hL (gradingOp (A := ℂ) ξ) (gradingOp (A := B) u))
    (g := fun u => gradingOp (A := B) (sliceCLM ι L hL ξ u))
    ((sliceCLM ι L hL _).continuous.comp (continuous_gradingOp (A := B)))
    ((continuous_gradingOp (A := B)).comp (sliceCLM ι L hL ξ).continuous)
    (fun u v => by simp only [map_add])
    (fun u v => by simp only [map_add])
    (fun x y => by rw [gradingOp_tmul, sliceCLM_tmul, sliceCLM_tmul, hγ]) u

include hγ in
lemma sliceLinear_gradingTensor (z : H ⊗[ℂ] (E ⊗_[ι] F)) :
    sliceLinear ι L hL (gradingTensor ℂ B z) = gradingOp (A := B) (sliceLinear ι L hL z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul ξ u =>
    rw [gradingTensor_tmul, sliceLinear_tmul, sliceLinear_tmul, sliceCLM_gradingOp ι L hL hγ]

variable (hdense : Dense (Submodule.span ℂ (Set.range fun p : H × E × F => L p.1 p.2.1 p.2.2) :
  Set G))

include hdense in
lemma dense_range_sliceLinear : Dense (Set.range (sliceLinear ι L hL)) := by
  refine hdense.mono ?_
  change _ ≤ LinearMap.range (sliceLinear ι L hL)
  rw [Submodule.span_le]
  rintro _ ⟨⟨ξ, x, y⟩, rfl⟩
  exact ⟨ξ ⊗ₜ tmul ι x y, sliceCLM_tmul ι L hL ξ x y⟩

/-- The **slice principle**: an even unitary `H ⊗ (E ⊗_ι F) ≅ G` with
`ξ ⊗ (x ⊗ y) ↦ L(ξ, x, y)`, for a trilinear `L` with
`⟨L(ξ, x, y), L(ξ', x', y')⟩ = ⟨ξ, ξ'⟩ ⟨y, ι⟨x, x'⟩ y'⟩` that is `B`-linear and even in `y` and
has dense range. -/
def sliceUnitary : EvenUnitary B (H ⊗_[scalarHom B (E ⊗_[ι] F)] (E ⊗_[ι] F)) G :=
  unitary (scalarHom B (E ⊗_[ι] F)) (sliceLinear ι L hL) (sliceLinear_hinner ι L hL)
    (sliceLinear_rightAct ι L hL hLb) (sliceLinear_gradingTensor ι L hL hγ)
    (dense_range_sliceLinear ι L hL hdense)

lemma sliceUnitary_tmul_tmul (ξ : H) (x : E) (y : F) :
    sliceUnitary ι L hL hLb hγ hdense (tmul (scalarHom B (E ⊗_[ι] F)) ξ (tmul ι x y)) =
      L ξ x y :=
  (lift_tmul _ _ _ ξ _).trans (sliceCLM_tmul ι L hL ξ x y)

end Slice

end Generic

end InteriorTensor


namespace InteriorTensor

section ConjHelpers

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))
variable {A' B' : Type*} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
variable {E' F' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E']
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B' F']

/-- `U S U⁻¹ = T` can be checked on simple tensors. -/
lemma conj_eq_of_tmul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G]
    [CStarModule Bᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule B G]
    (U : EvenUnitary B (E ⊗_[ι] F) G) {S : 𝓛[B](E ⊗_[ι] F)} {T : 𝓛[B](G)}
    (h : ∀ x y, U (S (tmul ι x y)) = T (U (tmul ι x y))) : U.conj S = T :=
  (EvenUnitary.conj_eq_iff U).mpr (eq_of_tmul ι (f := fun u => U (S u)) (g := fun u => T (U u))
    (U.continuous_coe.comp S.continuous) (T.continuous.comp U.continuous_coe)
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add]) h)

/-- `U S U⁻¹ = T` can be checked on nested simple tensors `(x ⊗ y) ⊗ z`. -/
lemma conj_eq_of_tmul_tmul_left (κ : B →⋆ᵍ 𝓛[B'](F')) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [SMul B'ᵐᵒᵖ G] [CStarModule B'ᵐᵒᵖ G] [CompleteSpace G]
    [GradedHilbertModule B' G] (U : EvenUnitary B' ((E ⊗_[ι] F) ⊗_[κ] F') G)
    {S : 𝓛[B']((E ⊗_[ι] F) ⊗_[κ] F')} {T : 𝓛[B'](G)}
    (h : ∀ x y z, U (S (tmul κ (tmul ι x y) z)) = T (U (tmul κ (tmul ι x y) z))) :
    U.conj S = T :=
  (EvenUnitary.conj_eq_iff U).mpr (eq_of_tmul_tmul_left ι κ (f := fun u => U (S u))
    (g := fun u => T (U u)) (U.continuous_coe.comp S.continuous)
    (T.continuous.comp U.continuous_coe)
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add]) h)

/-- `U S U⁻¹ = T` can be checked on nested simple tensors `x' ⊗ (x ⊗ y)`. -/
lemma conj_eq_of_tmul_tmul_right (κ : A' →⋆ᵍ 𝓛[B](E ⊗_[ι] F)) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G] [CompleteSpace G]
    [GradedHilbertModule B G] (U : EvenUnitary B (E' ⊗_[κ] (E ⊗_[ι] F)) G)
    {S : 𝓛[B](E' ⊗_[κ] (E ⊗_[ι] F))} {T : 𝓛[B](G)}
    (h : ∀ x' x y, U (S (tmul κ x' (tmul ι x y))) = T (U (tmul κ x' (tmul ι x y)))) :
    U.conj S = T :=
  (EvenUnitary.conj_eq_iff U).mpr (eq_of_tmul_tmul_right ι κ (f := fun u => U (S u))
    (g := fun u => T (U u)) (U.continuous_coe.comp S.continuous)
    (T.continuous.comp U.continuous_coe)
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add]) h)

end ConjHelpers

end InteriorTensor

/-! ### Graded Hilbert spaces -/

namespace HilbTensor

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {H H₁ H₂ K K' : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul ℂᵐᵒᵖ H₁] [CStarModule ℂᵐᵒᵖ H₁]
  [CompleteSpace H₁] [GradedHilbertModule ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul ℂᵐᵒᵖ H₂] [CStarModule ℂᵐᵒᵖ H₂]
  [CompleteSpace H₂] [GradedHilbertModule ℂ H₂]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]
  [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
  [CompleteSpace K'] [GradedHilbertModule ℂ K']
variable {F F' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Bᵐᵒᵖ F'] [CStarModule Bᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B F']

/-! #### Inner products of simple tensors and the even and odd parts -/

/-- `⟨ξ ⊗ x, η ⊗ y⟩ = ⟨ξ, η⟩ ⟨x, y⟩`. -/
lemma hinner_tmul_tmul (ξ η : H) (x y : F) :
    ⟪tmul B ξ x, tmul B η y⟫_[B] = ⟪ξ, η⟫_[ℂ] • ⟪x, y⟫_[B] := by
  rw [InteriorTensor.hinner_tmul, scalarHom_apply_apply, hinner_smul_right]

lemma tinner_tmul_tmul (ξ η : H) (x y : F) :
    InteriorTensor.tinner (scalarHom B F) (ξ ⊗ₜ x) (η ⊗ₜ y) = ⟪ξ, η⟫_[ℂ] • ⟪x, y⟫_[B] := by
  rw [InteriorTensor.tinner_tmul, scalarHom_apply_apply, hinner_smul_right]

/-- On a Hilbert space the right action of `ℂ` is scalar multiplication. -/
lemma smul_op_complex (ξ : H) (c : ℂ) : ξ <• c = c • ξ :=
  hinner_ext (A := ℂ) fun z => by
    rw [hinner_smul_op_right, hinner_smul_right, smul_eq_mul, mul_comm]

lemma hinner_gradingOp_gradingOp (ξ η : H) :
    ⟪gradingOp (A := ℂ) ξ, gradingOp (A := ℂ) η⟫_[ℂ] = ⟪ξ, η⟫_[ℂ] :=
  (GradedHilbertModule.hinner_gradingOp ξ η).trans (grading_complex _)

lemma hinner_evenProj_oddProj (η η' : H) : ⟪evenProj H η, oddProj H η'⟫_[ℂ] = 0 := by
  rw [hinner_evenProj, evenProj_oddProj, hinner_zero_right]

lemma hinner_oddProj_evenProj (η η' : H) : ⟪oddProj H η, evenProj H η'⟫_[ℂ] = 0 := by
  rw [hinner_oddProj, oddProj_evenProj, hinner_zero_right]

lemma hinner_evenProj_add_oddProj (η η' : H) :
    ⟪evenProj H η, evenProj H η'⟫_[ℂ] + ⟪oddProj H η, oddProj H η'⟫_[ℂ] = ⟪η, η'⟫_[ℂ] := by
  rw [hinner_evenProj, evenProj_evenProj, hinner_oddProj, oddProj_oddProj, ← hinner_add_right,
    evenProj_add_oddProj]

lemma evenProj_gradingOp' (ξ : H) : evenProj H (gradingOp (A := ℂ) ξ) = evenProj H ξ := by
  rw [evenProj_gradingOp, gradingOp_evenProj]

lemma oddProj_gradingOp' (ξ : H) : oddProj H (gradingOp (A := ℂ) ξ) = -oddProj H ξ := by
  rw [oddProj_gradingOp, gradingOp_oddProj]

lemma evenProj_of_even {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ) : evenProj H ξ = ξ := by
  rw [evenProj_apply, hξ]; module

lemma oddProj_of_even {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ) : oddProj H ξ = 0 := by
  rw [oddProj_apply, hξ, sub_self, smul_zero]

lemma evenProj_of_odd {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ) : evenProj H ξ = 0 := by
  rw [evenProj_apply, hξ, add_neg_cancel, smul_zero]

lemma oddProj_of_odd {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ) : oddProj H ξ = ξ := by
  rw [oddProj_apply, hξ, sub_neg_eq_add]; module

lemma gradingOp_evenProj_eq_pow (ξ : H) :
    gradingOp (A := ℂ) (evenProj H ξ) = (-1 : ℂ) ^ 0 • evenProj H ξ := by
  rw [pow_zero, one_smul, gradingOp_evenProj]

lemma gradingOp_oddProj_eq_pow (ξ : H) :
    gradingOp (A := ℂ) (oddProj H ξ) = (-1 : ℂ) ^ 1 • oddProj H ξ := by
  rw [pow_one, neg_one_smul, gradingOp_oddProj]

lemma evenProj_apply_of_isEven {X : 𝓛[ℂ](H)} (hX : IsEven X) (ξ : H) :
    evenProj H (X ξ) = X (evenProj H ξ) := by
  rw [evenProj_apply, evenProj_apply, gradingOp_apply_of_isEven hX, X.map_smul, X.map_add]

lemma oddProj_apply_of_isEven {X : 𝓛[ℂ](H)} (hX : IsEven X) (ξ : H) :
    oddProj H (X ξ) = X (oddProj H ξ) := by
  rw [oddProj_apply, oddProj_apply, gradingOp_apply_of_isEven hX, X.map_smul, sub_eq_add_neg,
    sub_eq_add_neg, X.map_add, X.map_neg]

lemma evenProj_apply_of_isOdd {X : 𝓛[ℂ](H)} (hX : IsOdd X) (ξ : H) :
    evenProj H (X ξ) = X (oddProj H ξ) := by
  rw [evenProj_apply, oddProj_apply, gradingOp_apply_of_isOdd hX, X.map_smul, sub_eq_add_neg,
    X.map_add, X.map_neg]

lemma oddProj_apply_of_isOdd {X : 𝓛[ℂ](H)} (hX : IsOdd X) (ξ : H) :
    oddProj H (X ξ) = X (evenProj H ξ) := by
  rw [oddProj_apply, evenProj_apply, gradingOp_apply_of_isOdd hX, sub_neg_eq_add, X.map_smul,
    X.map_add]

/-! #### The flip `σ : H₁ ⊗ H₂ ≅ H₂ ⊗ H₁` of graded Hilbert spaces -/

section HilbFlip

variable (H₁ H₂) in
/-- `ξ ⊗ η ↦ η ⊗ ξ₀ + γη ⊗ ξ₁` on the algebraic tensor product. -/
def hilbFlipLinear : H₁ ⊗[ℂ] H₂ →ₗ[ℂ] H₂ ⊗ᴴ[ℂ] H₁ :=
  TensorProduct.lift
    ((InteriorTensor.tmulₗ (scalarHom ℂ H₁)).flip.comp (evenProj H₁).toLinearMap +
      ((InteriorTensor.tmulₗ (scalarHom ℂ H₁)).flip.comp (oddProj H₁).toLinearMap).compl₂
        (gradingOp (A := ℂ) : H₂ →ₗ[ℂ] H₂))

lemma hilbFlipLinear_tmul (ξ : H₁) (η : H₂) :
    hilbFlipLinear H₁ H₂ (ξ ⊗ₜ η) =
      tmul ℂ η (evenProj H₁ ξ) + tmul ℂ (gradingOp (A := ℂ) η) (oddProj H₁ ξ) := rfl

lemma hilbFlipLinear_hinner (z w : H₁ ⊗[ℂ] H₂) :
    ⟪hilbFlipLinear H₁ H₂ z, hilbFlipLinear H₁ H₂ w⟫_[ℂ] =
      InteriorTensor.tinner (scalarHom ℂ H₂) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ η =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul ξ' η' =>
      rw [hilbFlipLinear_tmul, hilbFlipLinear_tmul, tinner_tmul_tmul,
        ← hinner_evenProj_add_oddProj ξ ξ']
      simp only [hinner_add_left, hinner_add_right, hinner_tmul_tmul, hinner_evenProj_oddProj,
        hinner_oddProj_evenProj, hinner_gradingOp_gradingOp, smul_eq_mul]
      ring

lemma hilbFlipLinear_rightAct (c : ℂ) (z : H₁ ⊗[ℂ] H₂) :
    hilbFlipLinear H₁ H₂ (InteriorTensor.rightAct c z) = hilbFlipLinear H₁ H₂ z <• c := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul ξ η =>
    rw [InteriorTensor.rightAct_tmul, hilbFlipLinear_tmul, hilbFlipLinear_tmul, smul_op_complex,
      smul_op_complex, map_smul, tmul_smul_left, tmul_smul_left, smul_add]

lemma hilbFlipLinear_gradingTensor (z : H₁ ⊗[ℂ] H₂) :
    hilbFlipLinear H₁ H₂ (InteriorTensor.gradingTensor ℂ ℂ z) =
      gradingOp (A := ℂ) (hilbFlipLinear H₁ H₂ z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ η =>
    rw [InteriorTensor.gradingTensor_tmul, hilbFlipLinear_tmul, hilbFlipLinear_tmul, map_add,
      gradingOp_tmul, gradingOp_tmul, evenProj_gradingOp, oddProj_gradingOp]

lemma dense_range_hilbFlipLinear : Dense (Set.range (hilbFlipLinear H₁ H₂)) := by
  refine (InteriorTensor.dense_span_tmul (scalarHom ℂ H₁)).mono ?_
  change _ ≤ LinearMap.range (hilbFlipLinear H₁ H₂)
  rw [Submodule.span_le]
  rintro _ ⟨⟨η, ξ⟩, rfl⟩
  refine ⟨evenProj H₁ ξ ⊗ₜ η + oddProj H₁ ξ ⊗ₜ gradingOp (A := ℂ) η, ?_⟩
  change _ = tmul ℂ η ξ
  simp only [map_add, hilbFlipLinear_tmul, evenProj_evenProj, oddProj_evenProj,
    evenProj_oddProj, oddProj_oddProj, GradedHilbertModule.gradingOp_gradingOp,
    tmul_zero_right, add_zero, zero_add]
  rw [← tmul_add_right, evenProj_add_oddProj]

variable (H₁ H₂) in
/-- The **flip** `σ : H₁ ⊗ H₂ → H₂ ⊗ H₁` of graded Hilbert spaces,
`ξ ⊗ η ↦ (-1)^{∂ξ ∂η} η ⊗ ξ` (`hilbFlip_tmul_sign`), an even unitary. -/
def hilbFlip : EvenUnitary ℂ (H₁ ⊗ᴴ[ℂ] H₂) (H₂ ⊗ᴴ[ℂ] H₁) :=
  InteriorTensor.unitary (scalarHom ℂ H₂) (hilbFlipLinear H₁ H₂) hilbFlipLinear_hinner
    hilbFlipLinear_rightAct hilbFlipLinear_gradingTensor dense_range_hilbFlipLinear

/-- `σ (ξ ⊗ η) = η ⊗ ξ₀ + γη ⊗ ξ₁`. -/
lemma hilbFlip_tmul (ξ : H₁) (η : H₂) :
    hilbFlip H₁ H₂ (tmul ℂ ξ η) =
      tmul ℂ η (evenProj H₁ ξ) + tmul ℂ (gradingOp (A := ℂ) η) (oddProj H₁ ξ) :=
  InteriorTensor.lift_tmul _ _ _ ξ η

lemma hilbFlip_tmul_of_even {ξ : H₁} (hξ : gradingOp (A := ℂ) ξ = ξ) (η : H₂) :
    hilbFlip H₁ H₂ (tmul ℂ ξ η) = tmul ℂ η ξ := by
  rw [hilbFlip_tmul, evenProj_of_even hξ, oddProj_of_even hξ, tmul_zero_right, add_zero]

lemma hilbFlip_tmul_of_odd {ξ : H₁} (hξ : gradingOp (A := ℂ) ξ = -ξ) (η : H₂) :
    hilbFlip H₁ H₂ (tmul ℂ ξ η) = tmul ℂ (gradingOp (A := ℂ) η) ξ := by
  rw [hilbFlip_tmul, evenProj_of_odd hξ, oddProj_of_odd hξ, tmul_zero_right, zero_add]

/-- `σ (ξ ⊗ η) = (-1)^{∂ξ ∂η} η ⊗ ξ` for homogeneous `ξ`, `η` of degrees `p`, `q`. -/
theorem hilbFlip_tmul_sign (p q : ℕ) {ξ : H₁} {η : H₂}
    (hξ : gradingOp (A := ℂ) ξ = (-1 : ℂ) ^ p • ξ) (hη : gradingOp (A := ℂ) η = (-1 : ℂ) ^ q • η) :
    hilbFlip H₁ H₂ (tmul ℂ ξ η) = (-1 : ℂ) ^ (p * q) • tmul ℂ η ξ := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow, one_smul] at hξ
    rw [hilbFlip_tmul_of_even hξ, (hp.mul_right q).neg_one_pow, one_smul]
  · rw [hp.neg_one_pow, neg_one_smul] at hξ
    rw [hilbFlip_tmul_of_odd hξ, hη, tmul_smul_left, pow_mul, hp.neg_one_pow]

/-- `σ_{H₂,H₁} σ_{H₁,H₂} = 1`. -/
theorem hilbFlip_hilbFlip (u : H₁ ⊗ᴴ[ℂ] H₂) : hilbFlip H₂ H₁ (hilbFlip H₁ H₂ u) = u :=
  InteriorTensor.eq_of_tmul (scalarHom ℂ H₂) (f := fun u => hilbFlip H₂ H₁ (hilbFlip H₁ H₂ u))
    (g := fun u => u) ((hilbFlip H₂ H₁).continuous_coe.comp (hilbFlip H₁ H₂).continuous_coe)
    continuous_id (fun u v => by simp only [EvenUnitary.map_add]) (fun _ _ => rfl)
    (fun ξ η => by
      change _ = tmul ℂ ξ η
      simp only [hilbFlip_tmul, EvenUnitary.map_add, evenProj_gradingOp', oddProj_gradingOp',
        gradingOp_evenProj, gradingOp_oddProj, tmul_neg_left, tmul_neg_right, neg_neg]
      conv_rhs => rw [← evenProj_add_oddProj ξ, ← evenProj_add_oddProj η]
      simp only [tmul_add_left, tmul_add_right]
      abel) u

/-- `σ (X ⊗ 1) σ⁻¹ = 1 ⊗̂ X`. -/
theorem hilbFlip_conj_tensorOne (X : 𝓛[ℂ](H₁)) :
    (hilbFlip H₁ H₂).conj (tensorOne ℂ H₁ H₂ X) = oneTensor ℂ H₂ H₁ X := by
  refine Grading.induction_parity (P := fun X : 𝓛[ℂ](H₁) =>
    (hilbFlip H₁ H₂).conj (tensorOne ℂ H₁ H₂ X) = oneTensor ℂ H₂ H₁ X) ?_ ?_ ?_ X
  · intro X hX
    exact InteriorTensor.conj_eq_of_tmul _ _ fun ξ η => by
      rw [tensorOne_tmul, hilbFlip_tmul, hilbFlip_tmul, Adjointable.map_add,
        oneTensor_tmul_of_isEven ℂ hX, oneTensor_tmul_of_isEven ℂ hX,
        evenProj_apply_of_isEven hX, oddProj_apply_of_isEven hX]
  · intro X hX
    exact InteriorTensor.conj_eq_of_tmul _ _ fun ξ η => by
      rw [tensorOne_tmul, hilbFlip_tmul, hilbFlip_tmul, Adjointable.map_add,
        oneTensor_tmul_of_isOdd ℂ hX, oneTensor_tmul_of_isOdd ℂ hX,
        evenProj_apply_of_isOdd hX, oddProj_apply_of_isOdd hX,
        GradedHilbertModule.gradingOp_gradingOp, add_comm]
  · intro X Y hX hY
    simp only [map_add, hX, hY]

/-- `σ (1 ⊗̂ Y) σ⁻¹ = Y ⊗ 1`. -/
theorem hilbFlip_conj_oneTensor (Y : 𝓛[ℂ](H₂)) :
    (hilbFlip H₁ H₂).conj (oneTensor ℂ H₁ H₂ Y) = tensorOne ℂ H₂ H₁ Y := by
  refine Grading.induction_parity (P := fun Y : 𝓛[ℂ](H₂) =>
    (hilbFlip H₁ H₂).conj (oneTensor ℂ H₁ H₂ Y) = tensorOne ℂ H₂ H₁ Y) ?_ ?_ ?_ Y
  · intro Y hY
    exact InteriorTensor.conj_eq_of_tmul _ _ fun ξ η => by
      rw [oneTensor_tmul_of_isEven ℂ hY, hilbFlip_tmul, hilbFlip_tmul, Adjointable.map_add,
        tensorOne_tmul, tensorOne_tmul, gradingOp_apply_of_isEven hY]
  · intro Y hY
    exact InteriorTensor.conj_eq_of_tmul _ _ fun ξ η => by
      rw [oneTensor_tmul_of_isOdd ℂ hY, hilbFlip_tmul, hilbFlip_tmul, Adjointable.map_add,
        tensorOne_tmul, tensorOne_tmul, gradingOp_apply_of_isOdd hY, evenProj_gradingOp',
        oddProj_gradingOp', tmul_neg_left, tmul_neg_right, neg_neg]
  · intro X Y hX hY
    simp only [map_add, hX, hY]

end HilbFlip

/-! #### Associativity `𝖺 : (H₁ ⊗ H₂) ⊗ F ≅ H₁ ⊗ (H₂ ⊗ F)` -/

section Assoc

variable (H₁ H₂ F) in
/-- `(ξ, η, x) ↦ (ξ ⊗ η) ⊗ x`. -/
def assocTrilinear : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] F →ₗ[ℂ] (H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F :=
  (InteriorTensor.tmulₗ (scalarHom ℂ H₂)).compr₂ (InteriorTensor.tmulₗ (scalarHom B F))

lemma assocTrilinear_apply (ξ : H₁) (η : H₂) (x : F) :
    assocTrilinear B H₁ H₂ F ξ η x = tmul B (tmul ℂ ξ η) x := rfl

lemma assocTrilinear_hinner (ξ ξ' : H₁) (η η' : H₂) (x x' : F) :
    ⟪assocTrilinear B H₁ H₂ F ξ η x, assocTrilinear B H₁ H₂ F ξ' η' x'⟫_[B] =
      ⟪ξ, ξ'⟫_[ℂ] • ⟪x, scalarHom B F ⟪η, η'⟫_[ℂ] x'⟫_[B] := by
  rw [assocTrilinear_apply, assocTrilinear_apply, hinner_tmul_tmul, hinner_tmul_tmul,
    scalarHom_apply_apply, hinner_smul_right, smul_eq_mul, mul_smul]

variable (H₁ H₂ F) in
/-- The inverse `H₁ ⊗ (H₂ ⊗ F) → (H₁ ⊗ H₂) ⊗ F`, `ξ ⊗ (η ⊗ x) ↦ (ξ ⊗ η) ⊗ x`, of the
associativity unitary. -/
def assocInv : EvenUnitary B (H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) ((H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F) :=
  InteriorTensor.sliceUnitary (scalarHom B F) (assocTrilinear B H₁ H₂ F) (assocTrilinear_hinner B)
    (fun ξ η x b => (InteriorTensor.tmul_smul_op (scalarHom B F) (tmul ℂ ξ η) x b).symm)
    (fun ξ η x => by rw [assocTrilinear_apply, assocTrilinear_apply, gradingOp_tmul,
      gradingOp_tmul])
    (InteriorTensor.dense_span_tmul_tmul_left (scalarHom ℂ H₂) (scalarHom B F))

lemma assocInv_tmul_tmul (ξ : H₁) (η : H₂) (x : F) :
    assocInv B H₁ H₂ F (tmul B ξ (tmul B η x)) = tmul B (tmul ℂ ξ η) x :=
  InteriorTensor.sliceUnitary_tmul_tmul _ _ _ _ _ _ ξ η x

variable (H₁ H₂ F) in
/-- Vault `hilbert_space_tensor_maps`, item 1: the **associativity unitary**
`𝖺 : (H₁ ⊗ H₂) ⊗ F → H₁ ⊗ (H₂ ⊗ F)`, `(ξ ⊗ η) ⊗ x ↦ ξ ⊗ (η ⊗ x)` (`assoc_tmul_tmul`), an even
unitary; it is the unique bounded linear map with these values (`assoc_unique`). -/
def assoc : EvenUnitary B ((H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F) (H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) :=
  (assocInv B H₁ H₂ F).symm

@[simp] lemma assoc_tmul_tmul (ξ : H₁) (η : H₂) (x : F) :
    assoc B H₁ H₂ F (tmul B (tmul ℂ ξ η) x) = tmul B ξ (tmul B η x) := by
  rw [assoc, ← assocInv_tmul_tmul, EvenUnitary.symm_apply_apply]

lemma assoc_symm_tmul_tmul (ξ : H₁) (η : H₂) (x : F) :
    (assoc B H₁ H₂ F).symm (tmul B ξ (tmul B η x)) = tmul B (tmul ℂ ξ η) x := by
  rw [← assoc_tmul_tmul, EvenUnitary.symm_apply_apply]

/-- Vault `hilbert_space_tensor_maps`, item 1 (uniqueness). -/
theorem assoc_unique (f : (H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F →L[ℂ] H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F))
    (hf : ∀ ξ η x, f (tmul B (tmul ℂ ξ η) x) = tmul B ξ (tmul B η x))
    (u : (H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F) : f u = assoc B H₁ H₂ F u :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom ℂ H₂) (scalarHom B F) f.continuous
    (assoc B H₁ H₂ F).continuous_coe (map_add f) (EvenUnitary.map_add _)
    (fun ξ η x => by rw [hf, assoc_tmul_tmul]) u

/-- Vault `hilbert_space_tensor_identities`, item 1: `𝖺 ((X ⊗ 1) ⊗ 1) 𝖺⁻¹ = X ⊗ 1`. -/
theorem assoc_conj_tensorOne_tensorOne (X : 𝓛[ℂ](H₁)) :
    (assoc B H₁ H₂ F).conj (tensorOne B (H₁ ⊗ᴴ[ℂ] H₂) F (tensorOne ℂ H₁ H₂ X)) =
      tensorOne B H₁ (H₂ ⊗ᴴ[B] F) X :=
  InteriorTensor.conj_eq_of_tmul_tmul_left _ _ _ fun ξ η x => by
    simp only [tensorOne_tmul, assoc_tmul_tmul]

/-- Vault `hilbert_space_tensor_identities`, item 1: `𝖺 ((1 ⊗̂ Y) ⊗ 1) 𝖺⁻¹ = 1 ⊗̂ (Y ⊗ 1)`. -/
theorem assoc_conj_tensorOne_oneTensor (Y : 𝓛[ℂ](H₂)) :
    (assoc B H₁ H₂ F).conj (tensorOne B (H₁ ⊗ᴴ[ℂ] H₂) F (oneTensor ℂ H₁ H₂ Y)) =
      oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (tensorOne B H₂ F Y) := by
  refine Grading.induction_parity (P := fun Y : 𝓛[ℂ](H₂) =>
    (assoc B H₁ H₂ F).conj (tensorOne B (H₁ ⊗ᴴ[ℂ] H₂) F (oneTensor ℂ H₁ H₂ Y)) =
      oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (tensorOne B H₂ F Y)) ?_ ?_ ?_ Y
  · intro Y hY
    exact InteriorTensor.conj_eq_of_tmul_tmul_left _ _ _ fun ξ η x => by
      rw [tensorOne_tmul, oneTensor_tmul_of_isEven ℂ hY, assoc_tmul_tmul, assoc_tmul_tmul,
        oneTensor_tmul_of_isEven B (hY.map (tensorOne B H₂ F)), tensorOne_tmul]
  · intro Y hY
    exact InteriorTensor.conj_eq_of_tmul_tmul_left _ _ _ fun ξ η x => by
      rw [tensorOne_tmul, oneTensor_tmul_of_isOdd ℂ hY, assoc_tmul_tmul, assoc_tmul_tmul,
        oneTensor_tmul_of_isOdd B (hY.map (tensorOne B H₂ F)), tensorOne_tmul]
  · intro X Y hX hY
    simp only [map_add, hX, hY]

/-- Vault `hilbert_space_tensor_identities`, item 1: `𝖺 (1 ⊗̂ T) 𝖺⁻¹ = 1 ⊗̂ (1 ⊗̂ T)`. -/
theorem assoc_conj_oneTensor (T : 𝓛[B](F)) :
    (assoc B H₁ H₂ F).conj (oneTensor B (H₁ ⊗ᴴ[ℂ] H₂) F T) =
      oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (oneTensor B H₂ F T) := by
  refine Grading.induction_parity (P := fun T : 𝓛[B](F) =>
    (assoc B H₁ H₂ F).conj (oneTensor B (H₁ ⊗ᴴ[ℂ] H₂) F T) =
      oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (oneTensor B H₂ F T)) ?_ ?_ ?_ T
  · intro T hT
    exact InteriorTensor.conj_eq_of_tmul_tmul_left _ _ _ fun ξ η x => by
      rw [oneTensor_tmul_of_isEven B hT, assoc_tmul_tmul, assoc_tmul_tmul,
        oneTensor_tmul_of_isEven B (hT.map (oneTensor B H₂ F)), oneTensor_tmul_of_isEven B hT]
  · intro T hT
    exact InteriorTensor.conj_eq_of_tmul_tmul_left _ _ _ fun ξ η x => by
      rw [oneTensor_tmul_of_isOdd B hT, gradingOp_tmul, assoc_tmul_tmul, assoc_tmul_tmul,
        oneTensor_tmul_of_isOdd B (hT.map (oneTensor B H₂ F)), oneTensor_tmul_of_isOdd B hT]
  · intro S T hS hT
    simp only [map_add, hS, hT]

end Assoc

/-! #### `U ⊗ 1` for even unitaries of graded Hilbert spaces -/

section UnitaryTensor

lemma unitaryTensor_eq_isometryTensor (U : EvenUnitary ℂ K K') (u : K ⊗ᴴ[B] F) :
    InteriorTensor.unitaryTensor (scalarHom B F) U u = isometryTensor B F U.toIsometry u :=
  InteriorTensor.eq_of_tmul _ (EvenUnitary.continuous_coe _) (EvenIsometry.continuous _)
    (EvenUnitary.map_add _) (EvenIsometry.map_add _) (fun ξ x => by
      rw [InteriorTensor.unitaryTensor_tmul, isometryTensor_tmul, EvenUnitary.toIsometry_apply]) u

/-- `(U ⊗ 1)(X ⊗ 1)(U ⊗ 1)⁻¹ = U X U⁻¹ ⊗ 1`. -/
lemma unitaryTensor_conj_tensorOne (U : EvenUnitary ℂ K K') (X : 𝓛[ℂ](K)) :
    (InteriorTensor.unitaryTensor (scalarHom B F) U).conj (tensorOne B K F X) =
      tensorOne B K' F (U.conj X) :=
  (EvenUnitary.conj_eq_iff _).mpr fun u => InteriorTensor.unitaryTensor_tensorOne _ U X
    (U.conj X) (fun e => (EvenUnitary.conj_apply_apply U X e).symm) u

/-- `(U ⊗ 1)(1 ⊗̂ T)(U ⊗ 1)⁻¹ = 1 ⊗̂ T`. -/
lemma unitaryTensor_conj_oneTensor (U : EvenUnitary ℂ K K') (T : 𝓛[B](F)) :
    (InteriorTensor.unitaryTensor (scalarHom B F) U).conj (oneTensor B K F T) =
      oneTensor B K' F T :=
  (EvenUnitary.conj_eq_iff _).mpr fun u => by
    rw [unitaryTensor_eq_isometryTensor, unitaryTensor_eq_isometryTensor,
      oneTensor_isometryTensor]

end UnitaryTensor

/-! #### The flip `𝗌 : H₁ ⊗ (H₂ ⊗ F) ≅ H₂ ⊗ (H₁ ⊗ F)` -/

section Flip

variable (H₁ H₂ F) in
/-- Vault `hilbert_space_tensor_maps`, item 2: the **flip unitary**
`𝗌 : H₁ ⊗ (H₂ ⊗ F) → H₂ ⊗ (H₁ ⊗ F)`, `ξ ⊗ (η ⊗ x) ↦ (-1)^{∂ξ ∂η} η ⊗ (ξ ⊗ x)` for homogeneous
`ξ`, `η` (`flip_tmul_sign`). It is an even unitary, the unique bounded linear map with these values
(`flip_unique`), and its inverse is the flip in the other order (`flip_symm`). It is constructed as
`𝖺 ∘ (σ ⊗ 1) ∘ 𝖺⁻¹`. -/
def flipUnitary : EvenUnitary B (H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) (H₂ ⊗ᴴ[B] (H₁ ⊗ᴴ[B] F)) :=
  (assoc B H₁ H₂ F).symm.trans
    ((InteriorTensor.unitaryTensor (scalarHom B F) (hilbFlip H₁ H₂)).trans (assoc B H₂ H₁ F))

lemma flipUnitary_apply (u : H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) :
    flipUnitary B H₁ H₂ F u = assoc B H₂ H₁ F (InteriorTensor.unitaryTensor (scalarHom B F)
      (hilbFlip H₁ H₂) ((assoc B H₁ H₂ F).symm u)) := rfl

/-- `𝗌 (ξ ⊗ (η ⊗ x)) = η ⊗ (ξ₀ ⊗ x) + γη ⊗ (ξ₁ ⊗ x)`. -/
theorem flip_tmul (ξ : H₁) (η : H₂) (x : F) :
    flipUnitary B H₁ H₂ F (tmul B ξ (tmul B η x)) =
      tmul B η (tmul B (evenProj H₁ ξ) x) +
        tmul B (gradingOp (A := ℂ) η) (tmul B (oddProj H₁ ξ) x) := by
  rw [flipUnitary_apply, assoc_symm_tmul_tmul, InteriorTensor.unitaryTensor_tmul, hilbFlip_tmul,
    InteriorTensor.tmul_add_left, EvenUnitary.map_add, assoc_tmul_tmul, assoc_tmul_tmul]

lemma flip_tmul_of_even {ξ : H₁} (hξ : gradingOp (A := ℂ) ξ = ξ) (η : H₂) (x : F) :
    flipUnitary B H₁ H₂ F (tmul B ξ (tmul B η x)) = tmul B η (tmul B ξ x) := by
  rw [flip_tmul, evenProj_of_even hξ, oddProj_of_even hξ, tmul_zero_left, tmul_zero_right,
    add_zero]

lemma flip_tmul_of_odd {ξ : H₁} (hξ : gradingOp (A := ℂ) ξ = -ξ) (η : H₂) (x : F) :
    flipUnitary B H₁ H₂ F (tmul B ξ (tmul B η x)) =
      tmul B (gradingOp (A := ℂ) η) (tmul B ξ x) := by
  rw [flip_tmul, evenProj_of_odd hξ, oddProj_of_odd hξ, tmul_zero_left, tmul_zero_right,
    zero_add]

/-- Vault `hilbert_space_tensor_maps`, item 2: `𝗌 (ξ ⊗ (η ⊗ x)) = (-1)^{∂ξ ∂η} η ⊗ (ξ ⊗ x)` for
homogeneous `ξ`, `η` of degrees `p`, `q`. -/
theorem flip_tmul_sign (p q : ℕ) {ξ : H₁} {η : H₂}
    (hξ : gradingOp (A := ℂ) ξ = (-1 : ℂ) ^ p • ξ) (hη : gradingOp (A := ℂ) η = (-1 : ℂ) ^ q • η)
    (x : F) :
    flipUnitary B H₁ H₂ F (tmul B ξ (tmul B η x)) = (-1 : ℂ) ^ (p * q) • tmul B η (tmul B ξ x) := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow, one_smul] at hξ
    rw [flip_tmul_of_even B hξ, (hp.mul_right q).neg_one_pow, one_smul]
  · rw [hp.neg_one_pow, neg_one_smul] at hξ
    rw [flip_tmul_of_odd B hξ, hη, tmul_smul_left, pow_mul, hp.neg_one_pow]

/-- Vault `hilbert_space_tensor_maps`, item 2 (uniqueness): a bounded linear map with the values
of the flip on simple tensors of homogeneous vectors is the flip. -/
theorem flip_unique (f : H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F) →L[ℂ] H₂ ⊗ᴴ[B] (H₁ ⊗ᴴ[B] F))
    (hf : ∀ (p q : ℕ) (ξ : H₁) (η : H₂) (x : F), gradingOp (A := ℂ) ξ = (-1 : ℂ) ^ p • ξ →
      gradingOp (A := ℂ) η = (-1 : ℂ) ^ q • η →
      f (tmul B ξ (tmul B η x)) = (-1 : ℂ) ^ (p * q) • tmul B η (tmul B ξ x))
    (u : H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) : f u = flipUnitary B H₁ H₂ F u := by
  have key : ∀ (p q : ℕ) (ξ : H₁) (η : H₂) (x : F), gradingOp (A := ℂ) ξ = (-1 : ℂ) ^ p • ξ →
      gradingOp (A := ℂ) η = (-1 : ℂ) ^ q • η →
      f (tmul B ξ (tmul B η x)) = flipUnitary B H₁ H₂ F (tmul B ξ (tmul B η x)) :=
    fun p q ξ η x hξ hη => by rw [hf p q ξ η x hξ hη, flip_tmul_sign B p q hξ hη]
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom B F) (scalarHom B (H₂ ⊗ᴴ[B] F))
    f.continuous (flipUnitary B H₁ H₂ F).continuous_coe (map_add f) (EvenUnitary.map_add _)
    (fun ξ η x => ?_) u
  rw [← evenProj_add_oddProj ξ, ← evenProj_add_oddProj η]
  simp only [tmul_add_left, tmul_add_right, map_add, EvenUnitary.map_add]
  rw [key 0 0 _ _ x (gradingOp_evenProj_eq_pow ξ) (gradingOp_evenProj_eq_pow η),
    key 0 1 _ _ x (gradingOp_evenProj_eq_pow ξ) (gradingOp_oddProj_eq_pow η),
    key 1 0 _ _ x (gradingOp_oddProj_eq_pow ξ) (gradingOp_evenProj_eq_pow η),
    key 1 1 _ _ x (gradingOp_oddProj_eq_pow ξ) (gradingOp_oddProj_eq_pow η)]

/-- `𝗌_{H₂,H₁} 𝗌_{H₁,H₂} = 1`. -/
theorem flip_flip (u : H₁ ⊗ᴴ[B] (H₂ ⊗ᴴ[B] F)) :
    flipUnitary B H₂ H₁ F (flipUnitary B H₁ H₂ F u) = u := by
  have h : ∀ v : (H₁ ⊗ᴴ[ℂ] H₂) ⊗ᴴ[B] F,
      InteriorTensor.unitaryTensor (scalarHom B F) (hilbFlip H₂ H₁)
        (InteriorTensor.unitaryTensor (scalarHom B F) (hilbFlip H₁ H₂) v) = v :=
    fun v => InteriorTensor.eq_of_tmul (scalarHom B F)
      (f := fun v => InteriorTensor.unitaryTensor (scalarHom B F) (hilbFlip H₂ H₁)
        (InteriorTensor.unitaryTensor (scalarHom B F) (hilbFlip H₁ H₂) v)) (g := fun v => v)
      ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _)) continuous_id
      (fun v w => by simp only [EvenUnitary.map_add]) (fun _ _ => rfl)
      (fun w x => by
        change _ = tmul B w x
        rw [InteriorTensor.unitaryTensor_tmul, InteriorTensor.unitaryTensor_tmul,
          hilbFlip_hilbFlip]) v
  rw [flipUnitary_apply, flipUnitary_apply, EvenUnitary.symm_apply_apply, h,
    EvenUnitary.apply_symm_apply]

/-- Vault `hilbert_space_tensor_maps`, item 2: the inverse of `𝗌_{H₁,H₂}` is `𝗌_{H₂,H₁}`. -/
theorem flip_symm : (flipUnitary B H₁ H₂ F).symm = flipUnitary B H₂ H₁ F :=
  DFunLike.ext _ _ fun y => (flipUnitary B H₁ H₂ F).injective (by
    rw [EvenUnitary.apply_symm_apply, flip_flip])

/-- Vault `hilbert_space_tensor_identities`, item 2: `𝗌 (X ⊗ 1) 𝗌⁻¹ = 1 ⊗̂ (X ⊗ 1)`. -/
theorem flip_conj_tensorOne (X : 𝓛[ℂ](H₁)) :
    (flipUnitary B H₁ H₂ F).conj (tensorOne B H₁ (H₂ ⊗ᴴ[B] F) X) =
      oneTensor B H₂ (H₁ ⊗ᴴ[B] F) (tensorOne B H₁ F X) := by
  rw [flipUnitary, EvenUnitary.conj_trans, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_tensorOne B X),
    unitaryTensor_conj_tensorOne, hilbFlip_conj_tensorOne, assoc_conj_tensorOne_oneTensor]

/-- Vault `hilbert_space_tensor_identities`, item 2: `𝗌 (1 ⊗̂ (Y ⊗ 1)) 𝗌⁻¹ = Y ⊗ 1`. -/
theorem flip_conj_oneTensor_tensorOne (Y : 𝓛[ℂ](H₂)) :
    (flipUnitary B H₁ H₂ F).conj (oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (tensorOne B H₂ F Y)) =
      tensorOne B H₂ (H₁ ⊗ᴴ[B] F) Y := by
  rw [flipUnitary, EvenUnitary.conj_trans, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_tensorOne_oneTensor B Y),
    unitaryTensor_conj_tensorOne, hilbFlip_conj_oneTensor, assoc_conj_tensorOne_tensorOne]

/-- Vault `hilbert_space_tensor_identities`, item 2:
`𝗌 (1 ⊗̂ (1 ⊗̂ T)) 𝗌⁻¹ = 1 ⊗̂ (1 ⊗̂ T)`. -/
theorem flip_conj_oneTensor_oneTensor (T : 𝓛[B](F)) :
    (flipUnitary B H₁ H₂ F).conj (oneTensor B H₁ (H₂ ⊗ᴴ[B] F) (oneTensor B H₂ F T)) =
      oneTensor B H₂ (H₁ ⊗ᴴ[B] F) (oneTensor B H₁ F T) := by
  rw [flipUnitary, EvenUnitary.conj_trans, EvenUnitary.conj_trans,
    EvenUnitary.symm_conj_eq_of_conj_eq _ (assoc_conj_oneTensor B T),
    unitaryTensor_conj_oneTensor, assoc_conj_oneTensor]

end Flip

/-! #### Module isometries `H ⊗ F → H ⊗ F'` and unitaries `H ⊗ F ≅ H ⊗ F'` -/

section ModuleIsometry

variable (W : EvenIsometry B F F')

/-- `ξ ⊗ x ↦ ξ ⊗ W x` on the algebraic tensor product. -/
def moduleTensorLinear : H ⊗[ℂ] F →ₗ[ℂ] H ⊗ᴴ[B] F' :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom B F')).compl₂ W.toLinearMap)

lemma moduleTensorLinear_tmul (ξ : H) (x : F) :
    moduleTensorLinear B W (ξ ⊗ₜ x) = tmul B ξ (W x) := rfl

lemma moduleTensorLinear_hinner (z w : H ⊗[ℂ] F) :
    ⟪moduleTensorLinear B W z, moduleTensorLinear B W w⟫_[B] =
      InteriorTensor.tinner (scalarHom B F) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η y =>
      rw [moduleTensorLinear_tmul, moduleTensorLinear_tmul, hinner_tmul_tmul, tinner_tmul_tmul,
        W.hinner_map]

lemma moduleTensorLinear_rightAct (b : B) (z : H ⊗[ℂ] F) :
    moduleTensorLinear B W (InteriorTensor.rightAct b z) = moduleTensorLinear B W z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul ξ x =>
    rw [InteriorTensor.rightAct_tmul, moduleTensorLinear_tmul, moduleTensorLinear_tmul,
      W.map_smul_op, InteriorTensor.tmul_smul_op]

lemma moduleTensorLinear_gradingTensor (z : H ⊗[ℂ] F) :
    moduleTensorLinear B W (InteriorTensor.gradingTensor ℂ B z) =
      gradingOp (A := B) (moduleTensorLinear B W z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, moduleTensorLinear_tmul, moduleTensorLinear_tmul,
      gradingOp_tmul, W.map_gradingOp]

variable (H) in
/-- For an even isometry `W : F → F'`, the even isometry `H ⊗ F → H ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ W x`
(`moduleUnitary` is the case of a unitary). -/
def moduleIsometry : EvenIsometry B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F') where
  toLinearMap := (InteriorTensor.lift (scalarHom B F) (moduleTensorLinear B W)
    (moduleTensorLinear_hinner B W)).toLinearMap
  map_smul_op' u b := InteriorTensor.lift_smul_op _ _ _ (moduleTensorLinear_rightAct B W) u b
  hinner_map' := InteriorTensor.hinner_lift _ _ _
  map_gradingOp' := InteriorTensor.lift_gradingOp _ _ _ (moduleTensorLinear_gradingTensor B W)

@[simp] lemma moduleIsometry_tmul (ξ : H) (x : F) :
    moduleIsometry B H W (tmul B ξ x) = tmul B ξ (W x) :=
  InteriorTensor.lift_tmul _ _ _ ξ x

end ModuleIsometry

section ModuleUnitary

variable (W : EvenUnitary B F F')

lemma dense_range_moduleTensorLinear :
    Dense (Set.range (moduleTensorLinear (H := H) B W.toIsometry)) := by
  refine (InteriorTensor.dense_span_tmul (scalarHom B F')).mono ?_
  change _ ≤ LinearMap.range (moduleTensorLinear (H := H) B W.toIsometry)
  rw [Submodule.span_le]
  rintro _ ⟨⟨ξ, x'⟩, rfl⟩
  obtain ⟨x, rfl⟩ := W.surjective x'
  exact ⟨ξ ⊗ₜ x, rfl⟩

variable (H) in
/-- Vault `hilbert_space_tensor_carrier_maps`, item 1: for an even unitary `W : F → F'`, the even
unitary `H ⊗ F → H ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ W x` (`moduleUnitary_tmul`); it is the unique bounded
linear map with these values (`moduleUnitary_unique`). -/
def moduleUnitary : EvenUnitary B (H ⊗ᴴ[B] F) (H ⊗ᴴ[B] F') :=
  InteriorTensor.unitary (scalarHom B F) (moduleTensorLinear B W.toIsometry)
    (moduleTensorLinear_hinner B W.toIsometry) (moduleTensorLinear_rightAct B W.toIsometry)
    (moduleTensorLinear_gradingTensor B W.toIsometry)
    (dense_range_moduleTensorLinear B W)

@[simp] lemma moduleUnitary_tmul (ξ : H) (x : F) :
    moduleUnitary B H W (tmul B ξ x) = tmul B ξ (W x) :=
  InteriorTensor.lift_tmul _ _ _ ξ x

/-- Vault `hilbert_space_tensor_carrier_maps`, item 1 (uniqueness). -/
theorem moduleUnitary_unique (f : H ⊗ᴴ[B] F →L[ℂ] H ⊗ᴴ[B] F')
    (hf : ∀ ξ x, f (tmul B ξ x) = tmul B ξ (W x)) (u : H ⊗ᴴ[B] F) :
    f u = moduleUnitary B H W u :=
  InteriorTensor.eq_of_tmul _ f.continuous (moduleUnitary B H W).continuous_coe (map_add f)
    (EvenUnitary.map_add _) (fun ξ x => by rw [hf, moduleUnitary_tmul]) u

end ModuleUnitary

/-! #### Sums `H ⊗ (F ⊕ F') ≅ (H ⊗ F) ⊕ (H ⊗ F')` -/

section SumRight

/-- `ξ ⊗ (x, x') ↦ (ξ ⊗ x, ξ ⊗ x')` on the algebraic tensor product. -/
def sumRightLinear : H ⊗[ℂ] (F ⊕[B] F') →ₗ[ℂ] (H ⊗ᴴ[B] F) ⊕[B] (H ⊗ᴴ[B] F') :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun ξ x => DirectSum.mk (A := B) (tmul B ξ x.1) (tmul B ξ x.2))
    (fun ξ ξ' x => by ext <;> simp)
    (fun c ξ x => by ext <;> simp)
    (fun ξ x x' => by ext <;> simp)
    (fun c ξ x => by ext <;> simp)

@[simp] lemma sumRightLinear_tmul (ξ : H) (x : F ⊕[B] F') :
    sumRightLinear B (ξ ⊗ₜ x) = DirectSum.mk (A := B) (tmul B ξ x.1) (tmul B ξ x.2) := rfl

lemma sumRightLinear_hinner (z w : H ⊗[ℂ] (F ⊕[B] F')) :
    ⟪sumRightLinear B z, sumRightLinear B w⟫_[B] =
      InteriorTensor.tinner (scalarHom B (F ⊕[B] F')) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η y =>
      rw [sumRightLinear_tmul, sumRightLinear_tmul, DirectSum.hinner_def, DirectSum.mk_fst,
        DirectSum.mk_fst, DirectSum.mk_snd, DirectSum.mk_snd, hinner_tmul_tmul,
        hinner_tmul_tmul, tinner_tmul_tmul, DirectSum.hinner_def x y, smul_add]

lemma sumRightLinear_rightAct (b : B) (z : H ⊗[ℂ] (F ⊕[B] F')) :
    sumRightLinear B (InteriorTensor.rightAct b z) = sumRightLinear B z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul ξ x => ext <;> simp

lemma sumRightLinear_gradingTensor (z : H ⊗[ℂ] (F ⊕[B] F')) :
    sumRightLinear B (InteriorTensor.gradingTensor ℂ B z) =
      gradingOp (A := B) (sumRightLinear B z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ x =>
    change sumRightLinear B (gradingOp (A := ℂ) ξ ⊗ₜ gradingOp (A := B) x) = _
    ext <;> simp

lemma dense_range_sumRightLinear :
    Dense (Set.range (sumRightLinear B (H := H) (F := F) (F' := F'))) := by
  set S₁ := Submodule.span ℂ (Set.range fun p : H × F => tmul B p.1 p.2)
  set S₂ := Submodule.span ℂ (Set.range fun p : H × F' => tmul B p.1 p.2)
  have h₁ : ∀ u ∈ S₁, DirectSum.mk (A := B) u (0 : H ⊗ᴴ[B] F') ∈
      LinearMap.range (sumRightLinear B (H := H) (F := F) (F' := F')) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨ξ, x⟩, rfl⟩ := hu
      exact ⟨ξ ⊗ₜ DirectSum.mk (A := B) x (0 : F'), by ext <;> simp⟩
    | zero => exact ⟨0, by ext <;> simp⟩
    | add u v _ _ hu hv =>
      convert Submodule.add_mem _ hu hv using 1; ext <;> simp
    | smul c u _ hu =>
      convert Submodule.smul_mem _ c hu using 1; ext <;> simp
  have h₂ : ∀ v ∈ S₂, DirectSum.mk (A := B) (0 : H ⊗ᴴ[B] F) v ∈
      LinearMap.range (sumRightLinear B (H := H) (F := F) (F' := F')) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨ξ, x⟩, rfl⟩ := hv
      exact ⟨ξ ⊗ₜ DirectSum.mk (A := B) (0 : F) x, by ext <;> simp⟩
    | zero => exact ⟨0, by ext <;> simp⟩
    | add u v _ _ hu hv =>
      convert Submodule.add_mem _ hu hv using 1; ext <;> simp
    | smul c u _ hu =>
      convert Submodule.smul_mem _ c hu using 1; ext <;> simp
  have hprod : Dense ((S₁ : Set (H ⊗ᴴ[B] F)) ×ˢ (S₂ : Set (H ⊗ᴴ[B] F'))) :=
    (InteriorTensor.dense_span_tmul (scalarHom B F)).prod
      (InteriorTensor.dense_span_tmul (scalarHom B F'))
  have himage := (WithCStarModule.uniformEquiv (A := Bᵐᵒᵖ)
    (E := (H ⊗ᴴ[B] F) × (H ⊗ᴴ[B] F'))).symm.surjective.denseRange.dense_image
    (WithCStarModule.uniformEquiv (A := Bᵐᵒᵖ)
      (E := (H ⊗ᴴ[B] F) × (H ⊗ᴴ[B] F'))).symm.continuous hprod
  refine himage.mono ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  obtain ⟨w, hw⟩ := Submodule.add_mem _ (h₁ u hu) (h₂ v hv)
  exact ⟨w, by rw [hw]; ext <;> simp <;> rfl⟩

variable (H F F') in
/-- Vault `hilbert_space_tensor_carrier_maps`, item 2: the even unitary
`H ⊗ (F ⊕ F') → (H ⊗ F) ⊕ (H ⊗ F')`, `ξ ⊗ (x, x') ↦ (ξ ⊗ x, ξ ⊗ x')` (`sumUnitaryRight_tmul`);
it is the unique bounded linear map with these values (`sumUnitaryRight_unique`). -/
def sumUnitaryRight : EvenUnitary B (H ⊗ᴴ[B] (F ⊕[B] F')) ((H ⊗ᴴ[B] F) ⊕[B] (H ⊗ᴴ[B] F')) :=
  InteriorTensor.unitary (scalarHom B (F ⊕[B] F')) (sumRightLinear B) (sumRightLinear_hinner B)
    (sumRightLinear_rightAct B) (sumRightLinear_gradingTensor B) (dense_range_sumRightLinear B)

@[simp] lemma sumUnitaryRight_tmul (ξ : H) (x : F ⊕[B] F') :
    sumUnitaryRight B H F F' (tmul B ξ x) = DirectSum.mk (A := B) (tmul B ξ x.1) (tmul B ξ x.2) :=
  InteriorTensor.lift_tmul _ _ _ ξ x

/-- Vault `hilbert_space_tensor_carrier_maps`, item 2 (uniqueness). -/
theorem sumUnitaryRight_unique (f : H ⊗ᴴ[B] (F ⊕[B] F') →L[ℂ] (H ⊗ᴴ[B] F) ⊕[B] (H ⊗ᴴ[B] F'))
    (hf : ∀ ξ x, f (tmul B ξ x) = DirectSum.mk (A := B) (tmul B ξ x.1) (tmul B ξ x.2))
    (u : H ⊗ᴴ[B] (F ⊕[B] F')) : f u = sumUnitaryRight B H F F' u :=
  InteriorTensor.eq_of_tmul _ f.continuous (sumUnitaryRight B H F F').continuous_coe (map_add f)
    (EvenUnitary.map_add _) (fun ξ x => by rw [hf, sumUnitaryRight_tmul]) u

end SumRight

/-! #### Coefficient change `(H ⊗ F) ⊗_ρ C ≅ H ⊗ (F ⊗_ρ C)` -/

section Coeff

variable {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable (ρ : B →⋆ᵍ C)

variable (H F) in
/-- `(ξ, x, c) ↦ (ξ ⊗ x) ⊗ c`. -/
def coeffTrilinear : H →ₗ[ℂ] F →ₗ[ℂ] C →ₗ[ℂ] (H ⊗ᴴ[B] F) ⊗_[leftMulHom.comp ρ] C :=
  (InteriorTensor.tmulₗ (scalarHom B F)).compr₂ (InteriorTensor.tmulₗ (leftMulHom.comp ρ))

lemma coeffTrilinear_apply (ξ : H) (x : F) (c : C) :
    coeffTrilinear B H F ρ ξ x c = InteriorTensor.tmul (leftMulHom.comp ρ) (tmul B ξ x) c := rfl

lemma coeffTrilinear_hinner (ξ ξ' : H) (x x' : F) (c c' : C) :
    ⟪coeffTrilinear B H F ρ ξ x c, coeffTrilinear B H F ρ ξ' x' c'⟫_[C] =
      ⟪ξ, ξ'⟫_[ℂ] • ⟪c, leftMulHom.comp ρ ⟪x, x'⟫_[B] c'⟫_[C] := by
  rw [coeffTrilinear_apply, coeffTrilinear_apply, InteriorTensor.hinner_tmul, hinner_tmul_tmul,
    map_smul, Adjointable.smul_apply, hinner_smul_right]

variable (H F) in
/-- The inverse `H ⊗ (F ⊗_ρ C) → (H ⊗ F) ⊗_ρ C`, `ξ ⊗ (x ⊗ c) ↦ (ξ ⊗ x) ⊗ c`, of the
coefficient change unitary. -/
def coeffInv :
    EvenUnitary C (H ⊗ᴴ[C] (F ⊗_[leftMulHom.comp ρ] C)) ((H ⊗ᴴ[B] F) ⊗_[leftMulHom.comp ρ] C) :=
  InteriorTensor.sliceUnitary (leftMulHom.comp ρ) (coeffTrilinear B H F ρ)
    (coeffTrilinear_hinner B ρ)
    (fun ξ x c d => (InteriorTensor.tmul_smul_op (leftMulHom.comp ρ) (tmul B ξ x) c d).symm)
    (fun ξ x c => by rw [coeffTrilinear_apply, coeffTrilinear_apply,
      InteriorTensor.gradingOp_tmul, gradingOp_tmul])
    (InteriorTensor.dense_span_tmul_tmul_left (scalarHom B F) (leftMulHom.comp ρ))

lemma coeffInv_tmul_tmul (ξ : H) (x : F) (c : C) :
    coeffInv B H F ρ (tmul C ξ (InteriorTensor.tmul (leftMulHom.comp ρ) x c)) =
      InteriorTensor.tmul (leftMulHom.comp ρ) (tmul B ξ x) c :=
  InteriorTensor.sliceUnitary_tmul_tmul _ _ _ _ _ _ ξ x c

variable (H F) in
/-- Vault `hilbert_space_tensor_carrier_maps`, item 3: for a graded ⋆-homomorphism `ρ : B → C`,
the even unitary of Hilbert `C`-modules `(H ⊗ F) ⊗_ρ C → H ⊗ (F ⊗_ρ C)`,
`(ξ ⊗ x) ⊗ c ↦ ξ ⊗ (x ⊗ c)` (`coeffUnitary_tmul_tmul`); it is the unique bounded linear map with
these values (`coeffUnitary_unique`). -/
def coeffUnitary :
    EvenUnitary C ((H ⊗ᴴ[B] F) ⊗_[leftMulHom.comp ρ] C) (H ⊗ᴴ[C] (F ⊗_[leftMulHom.comp ρ] C)) :=
  (coeffInv B H F ρ).symm

@[simp] lemma coeffUnitary_tmul_tmul (ξ : H) (x : F) (c : C) :
    coeffUnitary B H F ρ (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul B ξ x) c) =
      tmul C ξ (InteriorTensor.tmul (leftMulHom.comp ρ) x c) := by
  rw [coeffUnitary, ← coeffInv_tmul_tmul, EvenUnitary.symm_apply_apply]

/-- Vault `hilbert_space_tensor_carrier_maps`, item 3 (uniqueness). -/
theorem coeffUnitary_unique
    (f : (H ⊗ᴴ[B] F) ⊗_[leftMulHom.comp ρ] C →L[ℂ] H ⊗ᴴ[C] (F ⊗_[leftMulHom.comp ρ] C))
    (hf : ∀ ξ x c, f (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul B ξ x) c) =
      tmul C ξ (InteriorTensor.tmul (leftMulHom.comp ρ) x c))
    (u : (H ⊗ᴴ[B] F) ⊗_[leftMulHom.comp ρ] C) : f u = coeffUnitary B H F ρ u :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom B F) (leftMulHom.comp ρ) f.continuous
    (coeffUnitary B H F ρ).continuous_coe (map_add f) (EvenUnitary.map_add _)
    (fun ξ x c => by rw [hf, coeffUnitary_tmul_tmul]) u

end Coeff

end HilbTensor

end IndexTheory.HilbertModules
