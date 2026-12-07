/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordCoefficients
public import IndexTheory.HilbertModules.FunctionModules
public import IndexTheory.KTheory.AsymptoticMorphism

@[expose] public section

/-!
# The Clifford bridge and classes of Clifford families

Vault: `statements/clifford_bridge.md` (items 1–5 and the final sentence),
`definitions/clifford_family_class.md`, `statements/clifford_family_class_properties.md`
(items 1–5), `statements/clifford_orthogonal_action_properties.md` (items 2–3),
`statements/clifford_coefficient_homomorphisms_properties.md` (item 2 and the class identities of
item 3), with the proofs in `proofs/`. Plain (complex) versions only. Item 1 of the bridge
(the multiplication unitary `U`) is `cliffMulUnitary` of `Bott/CliffordCoefficients.lean`.

Notation: `D = D_{m,A} = (cliffCoeff A m).Carrier`, `G = Λ_m ⊗ A`, `B = 𝒞_m ⊗̂ A =
cliffCoeffAlg A m = C₀(ℝᵐ, D)`, `𝒦^H_{m,A} = cliffCompacts H A m` (on `Λ_m ⊗ (H ⊗ A)`).

## Main definitions

* Abstract layer: `compactsTensorOne ι` (`S ↦ S ⊗ 1` on compacts), `nondegKappa ι hι hιK K`
  (`S ↦ U (S ⊗ 1) U⁻¹`, `𝒦_D(K ⊗ D) → 𝒦_A(K ⊗ G)` for a nondegenerate action
  `ι : D → 𝓛_A(G)` by compacts), `nondegKappaW` (followed by conjugation with a unitary).
* `cliffKappaK H A m`, `cliffKappa H A m : 𝒦_D(H ⊗ D) → 𝒦^H_{m,A}`,
  `κ_H(S) = 𝗌 U (S ⊗ 1) U⁻¹ 𝗌⁻¹` (bridge, item 2; `coe_cliffKappaK`).
* `cliffStdFamily H A m : 𝒦_B(H ⊗ B) → C₀(ℝᵐ, 𝒦_D(H ⊗ D))`, `T ↦ (T_x)` with
  `Y_H T Y_H⁻¹ = M_{x ↦ T_x}` (`stdUnitary_conj_cliffStdFamily`).
* `cliffBridge H A m = Θ_H : 𝒦_B(H ⊗ B) → C₀(ℝᵐ, 𝒦^H_{m,A})`, `Θ_H(T)(x) = κ_H(T_x)`
  (bridge, item 3), and its inverse `cliffBridgeInv H A m`.
* Moves on families: `cliffFamilyConj w Θ = Ad(1 ⊗ (w ⊗ 1)) ∘ Θ` (via `cliffConjHom`, conjugation
  by `1 ⊗ W`), `cliffFamilySum Θ Θ' = Θ ⊕ Θ'` on `H ⊕ H'` (via `cliffSumUnitary`).
* `cliffFamilyCycleHom H A l Θ = Θ_H⁻¹ ∘ Θ` and the class
  `cliffFamilyClass Θ = [Θ]_l = [H ⊗ (𝒞_l ⊗̂ A), Θ_H⁻¹ ∘ Θ] ∈ K(𝒞_l ⊗̂ A)`;
  for `l = 0`: `cliffFamilyHom0 H A Θ = θ : 𝒮 → 𝒦_A(H ⊗ A)` and
  `cliffFamilyClass0 Θ = [Θ]_0 = [H ⊗ A, θ] ∈ K(A)`.
* `cliffKRho A g = R_g = (ρ_g)_* : K(𝒞_m ⊗̂ A) → K(𝒞_m ⊗̂ A)`.
* Proof machinery: the conditional expectation `cliffExpect u l = P_{u_{l₁}} ⋯ P_{u_{l_k}}`,
  `P_c = ½(1 + α_c)`, `α_c(X) = c ε(X) c⋆` for Clifford generators `c` (`IsCliffGen`); the
  rank-one operators `cliffR ξ η X = θ_ξ X θ_η⋆`; `hilbCycle_descent` (vault
  `invariants_of_hilbert_space_cycles`, descent of invariants of Hilbert-space cycles to `K(B)`).

## Main statements

* Bridge: `cliffKappaK_mem_cliffCommutant`, `cliffKappa_injective`, `cliffKappa_surjective`
  (item 2; via `exists_nondegKappa_eq`, the conditional expectation argument),
  `cliffBridge_bijective` (item 3), `cliffBridge_unitaryTensor` (item 4),
  `cliffBridge_tensorOne_mul`, `cliffBridge_mul_tensorOne` (item 5),
  `cliffBridge_comp_bijective` (final sentence); compatibility with direct sums
  `cliffBridge_blockDiag` (proof of the class properties, item 3).
* Classes: `cliffFamilyClass_cliffBridge_comp` (`[Θ_H ∘ Φ]_l = [H ⊗ B, Φ]`),
  `cliffFamilyClass_conj` (item 1), `cliffFamilyClass_eq_of_homotopy` (item 2),
  `cliffFamilyClass_sum`, `cliffFamilyClass_zero` (item 3), `cliffFamilyClass_surjective`
  (item 4), `cliffFamilyClass_descent` (item 5), and the `l = 0` versions `cliffFamilyClass0_*`.
* Orthogonal action: `cliffKRho_cliffFamilyClass` (coefficient properties, item 2:
  `(ρ_g)_*[Θ] = [ρ_g Θ]`), `cliffKRho_unique`, `cliffKRho_mul`, `cliffKRho_one`
  (orthogonal action properties, item 2), `cliffKRho_eq_of_path` (item 3).
* Coefficients: `cliffFamilyClass_cliffFamilyHom` (`(id ⊗ ψ)_*[Θ]_n = [ψ_♯Θ]_n`),
  `cliffFamilyClass0_cliffFamilyHom` (`ψ_*[Θ]_0 = [ψ_♯Θ]_0`).

## Deviations

* `K_l(A)`: the class `cliffFamilyClass` is defined for every `l ≥ 0` in `K(𝒞_l ⊗̂ A)` (the bridge
  makes sense for `m = 0`, `ℝ⁰` a point); the vault's `l = 0` class in `K(A)` is the separate
  `cliffFamilyClass0`. All properties are stated for both.
* `Λ_0` is modelled as in `CliffordAlgebra` (not literally `ℂ`); the `l = 0` identification
  `ℂ ⊗ (H ⊗ A) ≅ H ⊗ A` is `pointUnitary`.
* Isomorphisms are bijective graded ⋆-homomorphisms; inverses are `gradedHomInv`.
* `R_g` is defined as `(ρ_g)_* = K.map (cliffCoeffAlgRho A g)` instead of by descent (vault
  properties, item 2); the defining property `R_g[Θ]_m = [ρ_g Θ]_m` is
  `cliffKRho_cliffFamilyClass` (which is the vault's coefficient item 2) and uniqueness is
  `cliffKRho_unique`. Composition and the path statement then follow from functoriality and
  homotopy invariance of `K.map` (with the analytic input `continuous_cliffRhoFun`).
* Item 3 (sums): the identification `Λ_l ⊗ ((H ⊕ H') ⊗ A) ≅ (Λ_l ⊗ (H ⊗ A)) ⊕ (Λ_l ⊗ (H' ⊗ A))`
  is `1 ⊗ U_3` followed by the distributivity `Λ_l ⊗ (F ⊕ F') ≅ (Λ_l ⊗ F) ⊕ (Λ_l ⊗ F')`; it has the
  same values on simple tensors as the vault's composite with the associativity unitaries.
* Item 5 (multipliers) is stated for all `X ∈ 𝓑(H)` (both sides are linear in `X`).
* Separability of `H` is assumed only where it is needed (surjectivity, descent, uniqueness of
  `R_g`); items 1–3 and the coefficient identities are stated for all `H`. Item 4 uses `ℓ̂²` in the
  form `GHilb.of StdHilb`. In the descent statement, additivity is required only for sums
  `H ⊕ H'` carrying a `SeparableSpace` instance.
* A path in `O(m)` is a family `θ ↦ g_θ` continuous as bounded operators on `ℝᵐ`.
* For `m = 0`, `cliffKRho` and `cliffKRho_cliffFamilyClass` live on `K(𝒞_0 ⊗̂ A)`, not on the
  vault's `K_0(A) = K(A)` (there `O(0)` is trivial and `R_1 = id` anyway). Both `l = 0` classes
  are kept: `cliffFamilyClass Θ ∈ K(𝒞_0 ⊗̂ A)` and `cliffFamilyClass0 Θ ∈ K(A)`; the periodicity
  argument only uses the latter for `l = 0`.
* Performance: `famInv_stdUnitary_unitaryTensor`, `famInv_stdUnitary_tensorOne_mul`,
  `famInv_stdUnitary_mul_tensorOne`, `famInv_stdUnitary_blockDiag`, `hilbCycle_descent` and the
  two descent theorems need `maxHeartbeats 4000000` (defeq checks between the `C₀(Y, D)`-module
  structures, resp. between `H.sum H'` and the direct-sum module structures).
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u


namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec)

/-! ### Generalities -/

section Generalities

/-- Graded ⋆-homomorphisms between C⋆-algebras are continuous (they are contractive). -/
lemma gradedHom_continuous {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    [NonUnitalCStarAlgebra Y] [Grading Y] (φ : X →⋆ᵍ Y) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ.toNonUnitalStarAlgHom 1 fun c => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ c

/-- Postcomposition with a bijective graded ⋆-homomorphism is bijective on `C₀`. -/
lemma C0_map_bijective {Y : Type*} [TopologicalSpace Y] {X X' : Type*} [NonUnitalCStarAlgebra X]
    [Grading X] [NonUnitalCStarAlgebra X'] [Grading X'] (κ : X →⋆ᵍ X')
    (hκ : Function.Bijective κ) : Function.Bijective (C0.map (Y := Y) κ) :=
  ⟨fun _ _ h => ZeroAtInftyContinuousMap.ext fun y => hκ.1 (DFunLike.congr_fun h y),
    fun h => ⟨C0.map (gradedHomInv κ hκ) h,
      ZeroAtInftyContinuousMap.ext fun y => apply_gradedHomInv κ hκ (h y)⟩⟩

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']

lemma evenUnitary_symm_symm_apply (U : EvenUnitary A E E') (x : E) : U.symm.symm x = U x :=
  U.symm.injective ((U.symm.apply_symm_apply x).trans (U.symm_apply_apply x).symm)

/-- `U (U⁻¹ T U) U⁻¹ = T`. -/
lemma evenUnitary_conj_symm_conj (U : EvenUnitary A E E') (T : 𝓛[A](E')) :
    U.conj (U.symm.conj T) = T :=
  Adjointable.ext fun y => by
    rw [EvenUnitary.conj_apply, EvenUnitary.conj_apply, EvenUnitary.apply_symm_apply,
      evenUnitary_symm_symm_apply, EvenUnitary.apply_symm_apply]

/-- `U_* (U⁻¹)_* K = K` on compact operators. -/
lemma evenUnitary_embCompacts_symm (U : EvenUnitary A E E') (K : 𝒦[A](E')) :
    U.toIsometry.embCompacts (U.symm.toIsometry.embCompacts K) = K :=
  Subtype.ext ((EvenUnitary.embCompacts_toIsometry _ _).trans
    ((congrArg U.conj (EvenUnitary.embCompacts_toIsometry _ _)).trans
      (evenUnitary_conj_symm_conj U _)))

/-- Conjugation by an even unitary is bijective on compact operators. -/
lemma evenUnitary_embCompacts_bijective (U : EvenUnitary A E E') :
    Function.Bijective U.toIsometry.embCompacts :=
  ⟨EvenIsometry.embCompacts_injective _, fun K =>
    ⟨U.symm.toIsometry.embCompacts K, evenUnitary_embCompacts_symm U K⟩⟩

/-- Conjugations along a commuting square of even unitaries agree. -/
lemma evenUnitary_conj_conj_of_comm {E₁ E₂ E₃ E₄ : Type*}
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
  rw [← EvenUnitary.conj_trans, ← EvenUnitary.conj_trans]
  exact congrArg (fun W : EvenUnitary A E₁ E₄ => W.conj T)
    (DFunLike.ext _ _ fun u => (EvenUnitary.trans_apply _ _ u).trans
      ((h u).trans (EvenUnitary.trans_apply _ _ u).symm))

/-- Every class in `K(B)` is represented on `ℓ̂² ⊗ B` (`K.exists_mk_stdHilbTensor`, with the
carrier written as the bundled `GHilb.of StdHilb`). -/
theorem K_exists_mk_stdGHilb {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] (x : K B) :
    ∃ Φ : 𝒮 →⋆ᵍ 𝒦[B]((GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B),
      x = K.mk ⟨GHilb.of ((GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B), Φ⟩ :=
  K.exists_mk_stdHilbTensor x

end Generalities

/-! ### Abstract layer: `S ↦ U (S ⊗ 1) U⁻¹` for a nondegenerate action -/

section Abstract

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable (ι : D →⋆ᵍ 𝓛[A](G))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule D E]

/-- `S ↦ S ⊗ 1`, `𝒦_D(E) → 𝒦_A(E ⊗_ι G)`, for an action `ι : D → 𝓛_A(G)` by compact operators
(vault `graded_interior_tensor_product_structure`, items 2–3). -/
def compactsTensorOne (hιK : ∀ d, ι d ∈ 𝒦[A](G)) : 𝒦[D](E) →⋆ᵍ 𝒦[A](E ⊗_[ι] G) :=
  𝒦[A](E ⊗_[ι] G).codRestrict
    ((InteriorTensor.tensorOneHom ι).comp (ClosedStarIdeal.incl 𝒦[D](E)))
    fun S => InteriorTensor.tensorOne_mem_compacts ι hιK S.2

lemma coe_compactsTensorOne (hιK : ∀ d, ι d ∈ 𝒦[A](G)) (S : 𝒦[D](E)) :
    (compactsTensorOne ι hιK S : 𝓛[A](E ⊗_[ι] G)) = InteriorTensor.tensorOne ι (S : 𝓛[D](E)) :=
  rfl

variable (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
variable (hιK : ∀ d, ι d ∈ 𝒦[A](G))
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- For a nondegenerate action `ι : D → 𝓛_A(G)` by compact operators, the graded
⋆-homomorphism `𝒦_D(K ⊗ D) → 𝒦_A(K ⊗ G)`, `S ↦ U (S ⊗ 1) U⁻¹`, with
`U : (K ⊗ D) ⊗_ι G ≅ K ⊗ G` the multiplication unitary (`nondegMulUnitary`). -/
def nondegKappa : 𝒦[D](K ⊗ᴴ[D] D) →⋆ᵍ 𝒦[A](K ⊗ᴴ[A] G) :=
  (nondegMulUnitary ι hι K).toIsometry.embCompacts.comp (compactsTensorOne ι hιK)

variable {K}

/-- `κ(S) = U (S ⊗ 1) U⁻¹`. -/
lemma coe_nondegKappa (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappa ι hι hιK K S : 𝓛[A](K ⊗ᴴ[A] G)) =
      (nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOne ι (S : 𝓛[D](K ⊗ᴴ[D] D))) :=
  EvenUnitary.embCompacts_toIsometry _ _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E']
  [CStarModule Aᵐᵒᵖ E'] [CompleteSpace E'] [GradedHilbertModule A E']

variable (K) in
/-- `κ` followed by conjugation with an even unitary `W : K ⊗ G ≅ E'`. -/
def nondegKappaW (W : EvenUnitary A (K ⊗ᴴ[A] G) E') : 𝒦[D](K ⊗ᴴ[D] D) →⋆ᵍ 𝒦[A](E') :=
  W.toIsometry.embCompacts.comp (nondegKappa ι hι hιK K)

/-- `κ_W(S) = W U (S ⊗ 1) U⁻¹ W⁻¹`. -/
lemma coe_nondegKappaW (W : EvenUnitary A (K ⊗ᴴ[A] G) E') (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) =
      W.conj ((nondegMulUnitary ι hι K).conj
        (InteriorTensor.tensorOne ι (S : 𝓛[D](K ⊗ᴴ[D] D)))) :=
  (EvenUnitary.embCompacts_toIsometry W (nondegKappa ι hι hιK K S)).trans
    (congrArg W.conj (coe_nondegKappa ι hι hιK S))

/-! #### Injectivity -/

/-- For a faithful action `ι`, `S ↦ S ⊗ 1` is injective: if `S ⊗ 1 = 0` then
`⟨g, ι⟨Sz, x'⟩ g'⟩ = ⟨(S ⊗ 1)(z ⊗ g), x' ⊗ g'⟩ = 0` for all `g, g'`, so `⟨Sz, x'⟩ = 0`. -/
lemma tensorOne_eq_zero_of_injective (hιinj : Function.Injective ι) {S : 𝓛[D](E)}
    (h : InteriorTensor.tensorOne ι S = 0) : S = 0 := by
  refine Adjointable.ext fun z => ?_
  rw [Adjointable.zero_apply]
  refine hinner_ext (A := D) fun x' => ?_
  rw [hinner_zero_right, ← star_hinner]
  have hd : ι ⟪S z, x'⟫_[D] = 0 := by
    refine Adjointable.ext fun g' => hinner_ext (A := A) fun g => ?_
    have h1 := InteriorTensor.hinner_tmul ι (S z) x' g g'
    rw [← InteriorTensor.tensorOne_tmul ι S z g, h, Adjointable.zero_apply,
      hinner_zero_left] at h1
    rw [← h1, Adjointable.zero_apply, hinner_zero_right]
  rw [hιinj (hd.trans (map_zero ι).symm), star_zero]

include hι in
/-- `κ_W` is injective for a faithful action `ι`. -/
theorem nondegKappaW_injective (hιinj : Function.Injective ι) (W : EvenUnitary A (K ⊗ᴴ[A] G) E') :
    Function.Injective (nondegKappaW ι hι hιK K W) := by
  refine (EvenIsometry.embCompacts_injective _).comp
    ((EvenIsometry.embCompacts_injective _).comp ?_)
  refine (injective_iff_map_eq_zero (compactsTensorOne ι hιK (E := K ⊗ᴴ[D] D))).2
    fun S hS => Subtype.ext (tensorOne_eq_zero_of_injective ι hιinj (congrArg Subtype.val hS))

/-! #### Multipliers `X ⊗ 1` -/

/-- `U ((X ⊗ 1) ⊗ 1) = (X ⊗ 1) U`. -/
lemma nondegMulUnitary_tensorOne_tensorOne (X : 𝓛[ℂ](K)) (z : (K ⊗ᴴ[D] D) ⊗_[ι] G) :
    nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι (HilbTensor.tensorOne D K D X) z) =
      HilbTensor.tensorOne A K G X (nondegMulUnitary ι hι K z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun z => nondegMulUnitary ι hι K
      (InteriorTensor.tensorOne ι (HilbTensor.tensorOne D K D X) z))
    (g := fun z => HilbTensor.tensorOne A K G X (nondegMulUnitary ι hι K z))
    ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun ξ d g => by
      change nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι (HilbTensor.tensorOne D K D X)
          (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g)) =
        HilbTensor.tensorOne A K G X
          (nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g))
      rw [InteriorTensor.tensorOne_tmul, HilbTensor.tensorOne_tmul, nondegMulUnitary_tmul_tmul,
        nondegMulUnitary_tmul_tmul, HilbTensor.tensorOne_tmul]) z

/-- `κ_W((X ⊗ 1) S) = c' κ_W(S)` if `W (X ⊗ 1) W⁻¹ = c'`. -/
theorem nondegKappaW_tensorOne_mul (X : 𝓛[ℂ](K)) (W : EvenUnitary A (K ⊗ᴴ[A] G) E')
    {c' : 𝓛[A](E')} (hW : W.conj (HilbTensor.tensorOne A K G X) = c') (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK K W ⟨HilbTensor.tensorOne D K D X * (S : 𝓛[D](K ⊗ᴴ[D] D)),
        ClosedStarIdeal.mul_mem_left _ S.2⟩ : 𝓛[A](E')) =
      c' * (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) := by
  have hU : (nondegMulUnitary ι hι K).conj
      (InteriorTensor.tensorOne ι (HilbTensor.tensorOne D K D X)) =
        HilbTensor.tensorOne A K G X :=
    (EvenUnitary.conj_eq_iff _).2 (nondegMulUnitary_tensorOne_tensorOne ι hι X)
  rw [coe_nondegKappaW, coe_nondegKappaW]
  change W.conj ((nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOneHom ι
    (HilbTensor.tensorOne D K D X * (S : 𝓛[D](K ⊗ᴴ[D] D))))) = _
  rw [map_mul, map_mul, map_mul]
  exact congrArg₂ (· * ·) ((congrArg W.conj hU).trans hW) rfl

/-- `κ_W(S (X ⊗ 1)) = κ_W(S) c'` if `W (X ⊗ 1) W⁻¹ = c'`. -/
theorem nondegKappaW_mul_tensorOne (X : 𝓛[ℂ](K)) (W : EvenUnitary A (K ⊗ᴴ[A] G) E')
    {c' : 𝓛[A](E')} (hW : W.conj (HilbTensor.tensorOne A K G X) = c') (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK K W ⟨(S : 𝓛[D](K ⊗ᴴ[D] D)) * HilbTensor.tensorOne D K D X,
        ClosedStarIdeal.mul_mem_right S.2 _⟩ : 𝓛[A](E')) =
      (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) * c' := by
  have hU : (nondegMulUnitary ι hι K).conj
      (InteriorTensor.tensorOne ι (HilbTensor.tensorOne D K D X)) =
        HilbTensor.tensorOne A K G X :=
    (EvenUnitary.conj_eq_iff _).2 (nondegMulUnitary_tensorOne_tensorOne ι hι X)
  rw [coe_nondegKappaW, coe_nondegKappaW]
  change W.conj ((nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOneHom ι
    ((S : 𝓛[D](K ⊗ᴴ[D] D)) * HilbTensor.tensorOne D K D X))) = _
  rw [map_mul, map_mul, map_mul]
  exact congrArg₂ (· * ·) rfl ((congrArg W.conj hU).trans hW)

/-! #### Graded commutation with `1 ⊗̂ c` -/

variable {c : 𝓛[A](G)} (hc : IsOdd c) (hcι : ∀ d, ι d * c = c * ι (grading d))

include hc hcι in
/-- `(1 ⊗̂ c) U(x ⊗ g) = U(γx ⊗ c g)` for an odd `c` graded-commuting with `ι(D)`. -/
lemma oneTensor_nondegMulUnitary_tmul (x : K ⊗ᴴ[D] D) (g : G) :
    HilbTensor.oneTensor A K G c (nondegMulUnitary ι hι K (InteriorTensor.tmul ι x g)) =
      nondegMulUnitary ι hι K (InteriorTensor.tmul ι (gradingOp (A := D) x) (c g)) := by
  refine InteriorTensor.eq_of_tmul (scalarHom D D)
    (f := fun x => HilbTensor.oneTensor A K G c
      (nondegMulUnitary ι hι K (InteriorTensor.tmul ι x g)))
    (g := fun x => nondegMulUnitary ι hι K (InteriorTensor.tmul ι (gradingOp (A := D) x) (c g)))
    ((HilbTensor.oneTensor A K G c).continuous.comp ((EvenUnitary.continuous_coe _).comp
      (InteriorTensor.continuous_tmul_fst ι g)))
    ((EvenUnitary.continuous_coe _).comp ((InteriorTensor.continuous_tmul_fst ι (c g)).comp
      continuous_gradingOp))
    (fun u v => by simp only [InteriorTensor.tmul_add_left, EvenUnitary.map_add,
      Adjointable.map_add])
    (fun u v => by simp only [map_add, InteriorTensor.tmul_add_left, EvenUnitary.map_add])
    (fun ξ d => ?_) x
  change HilbTensor.oneTensor A K G c (nondegMulUnitary ι hι K
      (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g)) =
    nondegMulUnitary ι hι K (InteriorTensor.tmul ι
      (gradingOp (A := D) (HilbTensor.tmul D ξ d)) (c g))
  rw [nondegMulUnitary_tmul_tmul, HilbTensor.oneTensor_tmul_of_isOdd A hc,
    HilbTensor.gradingOp_tmul D, nondegMulUnitary_tmul_tmul]
  have h := hcι (grading d)
  rw [Grading.grading_grading] at h
  exact congrArg (HilbTensor.tmul A (gradingOp (A := ℂ) ξ))
    (congrArg (fun T : 𝓛[A](G) => T g) h).symm

include hc hcι in
/-- For an odd `c` graded-commuting with `ι(D)`, `U (S ⊗ 1) U⁻¹` graded-commutes with `1 ⊗̂ c`:
`T (1 ⊗̂ c) = (1 ⊗̂ c) ε(T)`. -/
theorem nondegMulUnitary_conj_tensorOne_mul_oneTensor (S : 𝓛[D](K ⊗ᴴ[D] D)) :
    (nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOne ι S) *
        HilbTensor.oneTensor A K G c =
      HilbTensor.oneTensor A K G c *
        grading ((nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOne ι S)) := by
  set U := nondegMulUnitary ι hι K
  have hgr : grading (U.conj (InteriorTensor.tensorOne ι S)) =
      U.conj (InteriorTensor.tensorOne ι (grading S)) := by
    rw [← U.conj.map_grading]
    exact congrArg U.conj ((InteriorTensor.tensorOneHom ι).map_grading S).symm
  rw [hgr]
  refine Adjointable.ext fun y => ?_
  obtain ⟨u, rfl⟩ := U.surjective y
  refine InteriorTensor.eq_of_tmul ι
    (f := fun u => (U.conj (InteriorTensor.tensorOne ι S) * HilbTensor.oneTensor A K G c) (U u))
    (g := fun u => (HilbTensor.oneTensor A K G c *
      U.conj (InteriorTensor.tensorOne ι (grading S))) (U u))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add, Adjointable.map_add])
    (fun u v => by simp only [EvenUnitary.map_add, Adjointable.map_add])
    (fun x g => ?_) u
  change U.conj (InteriorTensor.tensorOne ι S)
      (HilbTensor.oneTensor A K G c (U (InteriorTensor.tmul ι x g))) =
    HilbTensor.oneTensor A K G c
      (U.conj (InteriorTensor.tensorOne ι (grading S)) (U (InteriorTensor.tmul ι x g)))
  rw [oneTensor_nondegMulUnitary_tmul ι hι hc hcι, EvenUnitary.conj_apply_apply,
    EvenUnitary.conj_apply_apply, InteriorTensor.tensorOne_tmul, InteriorTensor.tensorOne_tmul,
    oneTensor_nondegMulUnitary_tmul ι hι hc hcι, grading_adjointable_apply,
    GradedHilbertModule.gradingOp_gradingOp]

/-! #### Naturality in the Hilbert space -/

omit [PartialOrder A] [StarOrderedRing A] in
lemma evenProj_evenUnitary {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℂ K₁]
    [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁] [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
    [CompleteSpace K₂] [GradedHilbertModule ℂ K₂] (w : EvenUnitary ℂ K₁ K₂) (ξ : K₁) :
    HilbTensor.evenProj K₂ (w ξ) = w (HilbTensor.evenProj K₁ ξ) ∧
      HilbTensor.oddProj K₂ (w ξ) = w (HilbTensor.oddProj K₁ ξ) := by
  have hs : ∀ a b : K₁, w (a - b) = w a - w b := fun a b => w.toLinearMap.map_sub a b
  refine ⟨?_, ?_⟩ <;> simp only [HilbTensor.evenProj_apply, HilbTensor.oddProj_apply,
    EvenUnitary.map_smul, EvenUnitary.map_add, hs, EvenUnitary.map_gradingOp]

variable {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K']
  [CStarModule ℂᵐᵒᵖ K'] [CompleteSpace K'] [GradedHilbertModule ℂ K']

/-- `U' ((w ⊗ 1) ⊗ 1) = (w ⊗ 1) U` for the multiplication unitaries of `K` and `K'`. -/
lemma nondegMulUnitary_unitaryTensor (w : EvenUnitary ℂ K K')
    (z : (K ⊗ᴴ[D] D) ⊗_[ι] G) :
    nondegMulUnitary ι hι K' (InteriorTensor.unitaryTensor ι
        (InteriorTensor.unitaryTensor (scalarHom D D) w) z) =
      InteriorTensor.unitaryTensor (scalarHom A G) w (nondegMulUnitary ι hι K z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun z => nondegMulUnitary ι hι K' (InteriorTensor.unitaryTensor ι
        (InteriorTensor.unitaryTensor (scalarHom D D) w) z))
    (g := fun z => InteriorTensor.unitaryTensor (scalarHom A G) w (nondegMulUnitary ι hι K z))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ d g => by
      change nondegMulUnitary ι hι K' (InteriorTensor.unitaryTensor ι
          (InteriorTensor.unitaryTensor (scalarHom D D) w)
            (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g)) =
        InteriorTensor.unitaryTensor (scalarHom A G) w
          (nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g))
      rw [InteriorTensor.unitaryTensor_tmul, InteriorTensor.unitaryTensor_tmul,
        nondegMulUnitary_tmul_tmul, nondegMulUnitary_tmul_tmul, InteriorTensor.unitaryTensor_tmul])
    z

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Aᵐᵒᵖ E'']
  [CStarModule Aᵐᵒᵖ E''] [CompleteSpace E''] [GradedHilbertModule A E'']

/-- Naturality of `κ_W`: if `W' (w ⊗ 1) = M W`, then
`κ_{W'}((w ⊗ 1) S (w ⊗ 1)⁻¹) = M κ_W(S) M⁻¹`. -/
theorem nondegKappaW_unitaryTensor (w : EvenUnitary ℂ K K') (W : EvenUnitary A (K ⊗ᴴ[A] G) E')
    (W' : EvenUnitary A (K' ⊗ᴴ[A] G) E'') (M : EvenUnitary A E' E'')
    (h : ∀ u, W' (InteriorTensor.unitaryTensor (scalarHom A G) w u) = M (W u))
    (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK K' W'
        ((InteriorTensor.unitaryTensor (scalarHom D D) w).toIsometry.embCompacts S) :
        𝓛[A](E'')) = M.conj (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) := by
  set wD := InteriorTensor.unitaryTensor (scalarHom D D) w
  have h1 : InteriorTensor.tensorOne ι
      ((wD.toIsometry.embCompacts S : 𝒦[D](K' ⊗ᴴ[D] D)) : 𝓛[D](K' ⊗ᴴ[D] D)) =
      (InteriorTensor.unitaryTensor ι wD).conj (InteriorTensor.tensorOne ι (S : 𝓛[D](K ⊗ᴴ[D] D))) :=
    ((EvenUnitary.conj_eq_iff _).2 fun u => InteriorTensor.unitaryTensor_tensorOne ι _ _ _
      (fun e => (EvenIsometry.embCompacts_apply wD.toIsometry S e).symm) u).symm
  rw [coe_nondegKappaW, coe_nondegKappaW, h1,
    evenUnitary_conj_conj_of_comm _ _ _ _ (nondegMulUnitary_unitaryTensor ι hι w),
    evenUnitary_conj_conj_of_comm _ _ _ _ h]

include hc hcι in
/-- If `W (1 ⊗̂ c) W⁻¹ = c'`, then `κ_W(S)` graded-commutes with `c'`:
`κ_W(S) c' = c' ε(κ_W(S))`. -/
theorem nondegKappaW_mul_eq (W : EvenUnitary A (K ⊗ᴴ[A] G) E') {c' : 𝓛[A](E')}
    (hW : W.conj (HilbTensor.oneTensor A K G c) = c') (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) * c' =
      c' * grading (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) := by
  rw [coe_nondegKappaW, ← hW, ← map_mul,
    nondegMulUnitary_conj_tensorOne_mul_oneTensor ι hι hc hcι, map_mul, ← W.conj.map_grading]

end Abstract

/-! ### The conditional expectation onto a Clifford commutant -/

section Expectation

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
  [CompleteSpace M] [GradedHilbertModule A M]

/-- `α_c(X) = c ε(X) c⋆`, as a continuous linear map. -/
def cliffAlpha (c : 𝓛[A](M)) : 𝓛[A](M) →L[ℂ] 𝓛[A](M) :=
  (ContinuousLinearMap.mul ℂ 𝓛[A](M) c).comp
    (((ContinuousLinearMap.mul ℂ 𝓛[A](M)).flip (star c)).comp (ampGradingCLM 𝓛[A](M)))

lemma cliffAlpha_apply (c X : 𝓛[A](M)) : cliffAlpha c X = c * (grading X * star c) := rfl

/-- A Clifford generator: odd, skew-adjoint, with `c² = -1`. -/
structure IsCliffGen (c : 𝓛[A](M)) : Prop where
  odd : IsOdd c
  star_eq : star c = -c
  sq : c * c = -1

namespace IsCliffGen

variable {c : 𝓛[A](M)} (hc : IsCliffGen c)
include hc

lemma star_mul_self : star c * c = 1 := by rw [hc.star_eq, neg_mul, hc.sq, neg_neg]

lemma mul_star_self : c * star c = 1 := by rw [hc.star_eq, mul_neg, hc.sq, neg_neg]

lemma grading_star : grading (star c) = c := by
  rw [hc.star_eq, map_neg, hc.odd, neg_neg]

lemma alpha_alpha (X : 𝓛[A](M)) : cliffAlpha c (cliffAlpha c X) = X := by
  rw [cliffAlpha_apply, cliffAlpha_apply, map_mul, map_mul, hc.odd, hc.grading_star,
    Grading.grading_grading]
  calc c * ((-c * (X * c)) * star c) = -((c * c) * X * (c * star c)) := by noncomm_ring
    _ = X := by rw [hc.sq, hc.mul_star_self]; noncomm_ring

lemma alpha_eq_self_iff (X : 𝓛[A](M)) : cliffAlpha c X = X ↔ X * c = c * grading X := by
  rw [cliffAlpha_apply]
  constructor
  · intro h
    calc X * c = c * (grading X * star c) * c := by rw [h]
      _ = c * grading X * (star c * c) := by noncomm_ring
      _ = c * grading X := by rw [hc.star_mul_self, mul_one]
  · intro h
    calc c * (grading X * star c) = (c * grading X) * star c := by noncomm_ring
      _ = X * (c * star c) := by rw [← h, mul_assoc]
      _ = X := by rw [hc.mul_star_self, mul_one]

lemma alpha_star (X : 𝓛[A](M)) : cliffAlpha c (star X) = star (cliffAlpha c X) := by
  rw [cliffAlpha_apply, cliffAlpha_apply, star_mul, star_mul, star_star, map_star, mul_assoc]

end IsCliffGen

lemma cliffAlpha_comm {c d : 𝓛[A](M)} (hc : IsCliffGen c) (hd : IsCliffGen d)
    (hcd : c * d = -(d * c)) (X : 𝓛[A](M)) :
    cliffAlpha c (cliffAlpha d X) = cliffAlpha d (cliffAlpha c X) := by
  simp only [cliffAlpha_apply, map_mul, hc.grading_star, hd.grading_star,
    Grading.grading_grading]
  rw [hc.odd, hd.odd, hc.star_eq, hd.star_eq]
  have hdc : d * c = -(c * d) := by rw [hcd, neg_neg]
  calc c * (-d * (X * d) * -c) = (c * d) * X * (d * c) := by noncomm_ring
    _ = (-(d * c)) * X * (-(c * d)) := by rw [← hcd, ← hdc]
    _ = d * (-c * (X * c) * -d) := by noncomm_ring

variable {ι' : Type*}

/-- `P_c = ½ (1 + α_c)`. -/
def cliffProj (c : 𝓛[A](M)) : 𝓛[A](M) →L[ℂ] 𝓛[A](M) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ _ + cliffAlpha c)

lemma cliffProj_apply (c X : 𝓛[A](M)) : cliffProj c X = (2⁻¹ : ℂ) • (X + cliffAlpha c X) := rfl

/-- The expectation `𝔼_l = P_{l₁} ⋯ P_{l_k}` for a list `l` of indices. -/
def cliffExpect (u : ι' → 𝓛[A](M)) : List ι' → 𝓛[A](M) →L[ℂ] 𝓛[A](M)
  | [] => ContinuousLinearMap.id ℂ _
  | j :: l => (cliffProj (u j)).comp (cliffExpect u l)

variable (u : ι' → 𝓛[A](M))

lemma cliffExpect_cons (j : ι') (l : List ι') (X : 𝓛[A](M)) :
    cliffExpect u (j :: l) X = cliffProj (u j) (cliffExpect u l X) := rfl

/-- `𝔼` fixes the joint fixed points of the `α_j`. -/
lemma cliffExpect_of_fixed (l : List ι') {X : 𝓛[A](M)} (hX : ∀ j, cliffAlpha (u j) X = X) :
    cliffExpect u l X = X := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [cliffExpect_cons, ih, cliffProj_apply, hX, ← two_smul ℂ X, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

variable {u}

/-- The values of `𝔼_l` are fixed by `α_j` for `j ∈ l`. -/
lemma cliffAlpha_cliffExpect (hu : ∀ j, IsCliffGen (u j))
    (hcomm : ∀ j k, j ≠ k → u j * u k = -(u k * u j)) (l : List ι') {j : ι'}
    (hj : j ∈ l) (X : 𝓛[A](M)) : cliffAlpha (u j) (cliffExpect u l X) = cliffExpect u l X := by
  induction l with
  | nil => simp at hj
  | cons k l ih =>
    rw [cliffExpect_cons, cliffProj_apply, map_smul, map_add]
    by_cases hjk : j = k
    · subst hjk
      rw [(hu j).alpha_alpha, add_comm]
    · have hjl : j ∈ l := by simpa [hjk] using hj
      rw [cliffAlpha_comm (hu j) (hu k) (hcomm j k hjk), ih hjl]

/-- `𝔼_l` maps compact operators to compact operators. -/
lemma cliffExpect_mem_compacts (l : List ι') {X : 𝓛[A](M)} (hX : X ∈ 𝒦[A](M)) :
    cliffExpect u l X ∈ 𝒦[A](M) := by
  induction l with
  | nil => exact hX
  | cons k l ih =>
    rw [cliffExpect_cons, cliffProj_apply, cliffAlpha_apply]
    refine SMulMemClass.smul_mem _ (add_mem ih (ClosedStarIdeal.mul_mem_left _
      (ClosedStarIdeal.mul_mem_right ?_ _)))
    exact ClosedStarIdeal.GradingInvariant.grading_mem ih

/-- `𝔼_l` commutes with the adjoint. -/
lemma cliffExpect_star (hu : ∀ j, IsCliffGen (u j)) (l : List ι') (X : 𝓛[A](M)) :
    cliffExpect u l (star X) = star (cliffExpect u l X) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [cliffExpect_cons, cliffExpect_cons, cliffProj_apply, cliffProj_apply, ih,
      (hu k).alpha_star, star_smul, star_add, star_inv₀, star_ofNat]

variable {M' : Type*} [NormedAddCommGroup M'] [NormedSpace ℂ M'] [SMul Aᵐᵒᵖ M']
  [CStarModule Aᵐᵒᵖ M'] [CompleteSpace M'] [GradedHilbertModule A M']

/-- Transport of `𝔼` along a linear map intertwining the `α_j`. -/
lemma cliffExpect_map (u' : ι' → 𝓛[A](M')) (f : 𝓛[A](M) →ₗ[ℂ] 𝓛[A](M'))
    (hf : ∀ j X, f (cliffAlpha (u j) X) = cliffAlpha (u' j) (f X)) (l : List ι')
    (X : 𝓛[A](M)) : f (cliffExpect u l X) = cliffExpect u' l (f X) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [cliffExpect_cons, cliffExpect_cons, cliffProj_apply, cliffProj_apply, map_smul, map_add,
      hf, ih]

end Expectation

/-! ### Rank-one operators `R_{ξ,η}(X) = θ_ξ X θ_η⋆` -/

section RankOne

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `R_{ξ,η}(X) = θ_ξ X θ_η⋆` on `K ⊗ G` (vault `clifford_bridge_proof`, rank-one operators):
`ζ ⊗ g ↦ ξ ⊗ X(⟨η, ζ⟩ g)`. -/
def cliffR (ξ η : K) : 𝓛[A](G) →ₗ[ℂ] 𝓛[A](K ⊗ᴴ[A] G) :=
  (InteriorTensor.creation (scalarHom A G) ξ).compLeftₗ ∘ₗ
    (InteriorTensor.creation (scalarHom A G) η).adj.compRightₗ

lemma cliffR_apply (ξ η : K) (X : 𝓛[A](G)) :
    cliffR ξ η X = (InteriorTensor.creation (scalarHom A G) ξ).comp
      (X.comp (InteriorTensor.creation (scalarHom A G) η).adj) := rfl

lemma continuous_cliffR (ξ η : K) : Continuous (cliffR (A := A) (G := G) ξ η) :=
  (Adjointable.continuous_compLeftₗ _).comp (Adjointable.continuous_compRightₗ _)

lemma cliffR_tmul (ξ η : K) (X : 𝓛[A](G)) (ζ : K) (g : G) :
    cliffR ξ η X (HilbTensor.tmul A ζ g) = HilbTensor.tmul A ξ (X (⟪η, ζ⟫_[ℂ] • g)) := by
  rw [cliffR_apply, Adjointable.comp_apply, Adjointable.comp_apply, Adjointable.adj_apply]
  change HilbTensor.tmul A ξ (X ((InteriorTensor.creation (scalarHom A G) η).adjoint
    (InteriorTensor.tmul (scalarHom A G) ζ g))) = _
  rw [InteriorTensor.creation_adjoint_tmul, scalarHom_apply_apply]

/-- `θ_{ξ ⊗ g, η ⊗ g'} = R_{ξ,η}(θ_{g,g'})`. -/
lemma θ_tmul_eq_cliffR (ξ η : K) (g g' : G) :
    θ A (HilbTensor.tmul A ξ g) (HilbTensor.tmul A η g') = cliffR ξ η (θ A g g') := by
  rw [cliffR_apply, θ_comp, comp_θ]
  rfl

lemma oneTensor_one : HilbTensor.oneTensor A K G 1 = 1 :=
  HilbTensor.adjointable_ext_tmul A fun ξ x => by
    have h1 : grading (1 : 𝓛[A](G)) = 1 := Adjointable.ext fun y => by
      simp only [grading_adjointable_apply, Adjointable.one_apply,
        GradedHilbertModule.gradingOp_gradingOp]
    rw [HilbTensor.oneTensor_tmul', h1, Adjointable.one_apply, Adjointable.one_apply,
      ← HilbTensor.tmul_add_left, HilbTensor.evenProj_add_oddProj]

/-- `1 ⊗̂ c` is a Clifford generator if `c` is. -/
lemma IsCliffGen.oneTensor {c : 𝓛[A](G)} (hc : IsCliffGen c) :
    IsCliffGen (HilbTensor.oneTensor A K G c) where
  odd := hc.odd.map _
  star_eq := by rw [← map_star, hc.star_eq, map_neg]
  sq := by rw [← map_mul, hc.sq, map_neg, oneTensor_one]

/-- `α_{1 ⊗̂ c}(R_{ξ,η}(X)) = R_{ξ,η}(α_c(X))`. -/
lemma cliffAlpha_oneTensor_cliffR {c : 𝓛[A](G)} (hc : IsCliffGen c) (ξ η : K) (X : 𝓛[A](G)) :
    cliffAlpha (HilbTensor.oneTensor A K G c) (cliffR ξ η X) = cliffR ξ η (cliffAlpha c X) := by
  refine HilbTensor.adjointable_ext_tmul A fun ζ g => ?_
  have hs : star (HilbTensor.oneTensor A K G c) = -HilbTensor.oneTensor A K G c :=
    (hc.oneTensor (K := K)).star_eq
  simp only [cliffAlpha_apply, hs, hc.star_eq, Adjointable.mul_apply, Adjointable.neg_apply,
    HilbTensor.oneTensor_tmul_of_isOdd A hc.odd, grading_adjointable_apply,
    HilbTensor.gradingOp_tmul, GradedHilbertModule.gradingOp_gradingOp, cliffR_tmul,
    Adjointable.map_neg, Adjointable.map_smul, map_smul, HilbTensor.tmul_neg_right, smul_neg]

end RankOne

/-! ### Surjectivity of `κ` onto the commutant -/

section NondegSurj

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable (ι : D →⋆ᵍ 𝓛[A](G))
variable (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
variable (hιK : ∀ d, ι d ∈ 𝒦[A](G))
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `U (θ_{ξ ⊗ d₁, η ⊗ d₂} ⊗ 1) U⁻¹ = R_{ξ,η}(ι(d₁ d₂⋆))` (vault `clifford_bridge_proof`). -/
lemma nondegMulUnitary_conj_tensorOne_θ (ξ η : K) (d₁ d₂ : D) :
    (nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOne ι
      (θ D (HilbTensor.tmul D ξ d₁) (HilbTensor.tmul D η d₂))) =
      cliffR ξ η (ι (d₁ * star d₂)) := by
  refine (EvenUnitary.conj_eq_iff _).2 fun z => ?_
  refine InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun z => nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι
      (θ D (HilbTensor.tmul D ξ d₁) (HilbTensor.tmul D η d₂)) z))
    (g := fun z => cliffR ξ η (ι (d₁ * star d₂)) (nondegMulUnitary ι hι K z))
    ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun ζ e g => ?_) z
  change nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι
      (θ D (HilbTensor.tmul D ξ d₁) (HilbTensor.tmul D η d₂))
        (InteriorTensor.tmul ι (HilbTensor.tmul D ζ e) g)) =
    cliffR ξ η (ι (d₁ * star d₂))
      (nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D ζ e) g))
  rw [InteriorTensor.tensorOne_tmul, θ_apply, HilbTensor.hinner_tmul_tmul,
    InteriorTensor.tmul_smul_op, nondegMulUnitary_tmul_tmul, nondegMulUnitary_tmul_tmul,
    cliffR_tmul]
  congr 1
  change ι (d₁ * (⟪η, ζ⟫_[ℂ] • (star d₂ * e))) g = ι (d₁ * star d₂) (⟪η, ζ⟫_[ℂ] • ι e g)
  rw [map_mul, map_smul, map_mul, map_mul, Adjointable.map_smul]
  simp only [mul_smul_comm, Adjointable.smul_apply, Adjointable.mul_apply]

variable (K) in
/-- `κ` as a linear map into `𝓛_A(K ⊗ G)`. -/
def nondegKappaₗ : 𝒦[D](K ⊗ᴴ[D] D) →ₗ[ℂ] 𝓛[A](K ⊗ᴴ[A] G) where
  toFun S := (nondegKappa ι hι hιK K S : 𝓛[A](K ⊗ᴴ[A] G))
  map_add' S T := by rw [map_add]; rfl
  map_smul' c S := by rw [map_smul]; rfl

include hι in
lemma nondegKappa_injective (hιinj : Function.Injective ι) :
    Function.Injective (nondegKappa ι hι hιK K) :=
  (EvenIsometry.embCompacts_injective _).comp
    ((injective_iff_map_eq_zero (compactsTensorOne ι hιK (E := K ⊗ᴴ[D] D))).2
      fun _ hS => Subtype.ext (tensorOne_eq_zero_of_injective ι hιinj (congrArg Subtype.val hS)))

lemma isClosed_range_nondegKappaₗ (hιinj : Function.Injective ι) :
    IsClosed (LinearMap.range (nondegKappaₗ ι hι hιK K) : Set 𝓛[A](K ⊗ᴴ[A] G)) := by
  have hinj : Function.Injective ((ClosedStarIdeal.incl _).comp (nondegKappa ι hι hιK K)) :=
    (ClosedStarIdeal.incl_injective _).comp (nondegKappa_injective ι hι hιK hιinj)
  have hiso := NonUnitalStarAlgHom.isometry
    ((ClosedStarIdeal.incl _).comp (nondegKappa ι hι hιK K)).toNonUnitalStarAlgHom hinj
  rw [LinearMap.coe_range]
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- `R_{ξ,η}(ι d)` lies in the closure of the image of `κ` (approximate units of `D`). -/
lemma cliffR_mem_closure_range (ξ η : K) (d : D) :
    cliffR ξ η (ι d) ∈ closure (LinearMap.range (nondegKappaₗ ι hι hιK K) :
      Set 𝓛[A](K ⊗ᴴ[A] G)) := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := D)
  have : (CStarAlgebra.approximateUnit D).NeBot := hl.neBot
  have ht : Filter.Tendsto (fun e : D => cliffR ξ η (ι (d * e)))
      (CStarAlgebra.approximateUnit D) (nhds (cliffR ξ η (ι d))) :=
    (((continuous_cliffR ξ η).comp (gradedHom_continuous ι)).tendsto d).comp
      (hl.tendsto_mul_left d)
  refine mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun e => ?_)
  refine ⟨⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η (star e)), θ_mem_compacts _ _⟩, ?_⟩
  change (nondegKappa ι hι hιK K _ : 𝓛[A](K ⊗ᴴ[A] G)) = _
  rw [coe_nondegKappa]
  change (nondegMulUnitary ι hι K).conj (InteriorTensor.tensorOne ι
    (θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η (star e)))) = _
  rw [nondegMulUnitary_conj_tensorOne_θ, star_star]

/-- **Surjectivity of `κ` onto the Clifford commutant** (vault `clifford_bridge_proof`, item 2,
conditional expectation): if `ι(D)` is exactly the set of compact operators of `G` fixed by the
`α_{u_j}` for Clifford generators `u_j`, then every compact operator of `K ⊗ G` fixed by all
`α_{1 ⊗̂ u_j}` is `U (S ⊗ 1) U⁻¹` for a compact `S` of `K ⊗ D`. -/
theorem exists_nondegKappa_eq {ι' : Type*} [Finite ι']
    (hιinj : Function.Injective ι) (u : ι' → 𝓛[A](G)) (hu : ∀ j, IsCliffGen (u j))
    (hcomm : ∀ j k, j ≠ k → u j * u k = -(u k * u j))
    (hD : ∀ X ∈ 𝒦[A](G), (∀ j, cliffAlpha (u j) X = X) → ∃ d, ι d = X)
    {T : 𝓛[A](K ⊗ᴴ[A] G)} (hT : T ∈ 𝒦[A](K ⊗ᴴ[A] G))
    (hTfix : ∀ j, cliffAlpha (HilbTensor.oneTensor A K G (u j)) T = T) :
    ∃ S, (nondegKappa ι hι hιK K S : 𝓛[A](K ⊗ᴴ[A] G)) = T := by
  classical
  have := Fintype.ofFinite ι'
  set u' : ι' → 𝓛[A](K ⊗ᴴ[A] G) := fun j => HilbTensor.oneTensor A K G (u j) with hu'def
  have hu' : ∀ j, IsCliffGen (u' j) := fun j => (hu j).oneTensor
  set L := (Finset.univ : Finset ι').toList
  have hL : ∀ j, j ∈ L := fun j => Finset.mem_toList.2 (Finset.mem_univ j)
  set p := LinearMap.range (nondegKappaₗ ι hι hιK K)
  have hp : IsClosed (p : Set 𝓛[A](K ⊗ᴴ[A] G)) := isClosed_range_nondegKappaₗ ι hι hιK hιinj
  have hpstar : ∀ Z ∈ p, star Z ∈ p := by
    rintro _ ⟨S, rfl⟩
    exact ⟨star S, by change (nondegKappa ι hι hιK K (star S) : 𝓛[A](K ⊗ᴴ[A] G)) = _
                      rw [map_star]; rfl⟩
  -- the expectation of simple rank-one operators lies in `p`
  have h0 : ∀ (ξ η : K) (g g' : G),
      cliffExpect u' L (θ A (HilbTensor.tmul A ξ g) (HilbTensor.tmul A η g')) ∈ p := by
    intro ξ η g g'
    rw [θ_tmul_eq_cliffR, ← cliffExpect_map u' (cliffR ξ η)
      (fun j X => (cliffAlpha_oneTensor_cliffR (hu j) ξ η X).symm)]
    obtain ⟨d, hd⟩ := hD _ (cliffExpect_mem_compacts L (θ_mem_compacts g g'))
      (fun j => cliffAlpha_cliffExpect hu hcomm L (hL j) _)
    rw [← hd]
    exact hp.closure_subset (cliffR_mem_closure_range ι hι hιK ξ η d)
  have h1 : ∀ (x : K ⊗ᴴ[A] G) (η : K) (g' : G),
      cliffExpect u' L (θ A x (HilbTensor.tmul A η g')) ∈ p := fun x η g' =>
    map_mem_of_mem_closure_span (s := Set.range fun q : K × G => HilbTensor.tmul A q.1 q.2)
      (p := p) hp ((cliffExpect u' L).toLinearMap ∘ₗ θLeftₗ (HilbTensor.tmul A η g'))
      ((cliffExpect u' L).continuous.comp (continuous_θLeftₗ _))
      (by rintro _ ⟨⟨ξ, g⟩, rfl⟩; exact h0 ξ η g g')
      (by rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
          exact (InteriorTensor.dense_span_tmul (scalarHom A G)) x)
  have h2 : ∀ x y : K ⊗ᴴ[A] G, cliffExpect u' L (θ A y x) ∈ p := fun x y =>
    map_mem_of_mem_closure_span (s := Set.range fun q : K × G => HilbTensor.tmul A q.1 q.2)
      (p := p) hp ((cliffExpect u' L).toLinearMap ∘ₗ θLeftₗ x)
      ((cliffExpect u' L).continuous.comp (continuous_θLeftₗ _))
      (by
        rintro _ ⟨⟨η, g'⟩, rfl⟩
        change cliffExpect u' L (θ A (HilbTensor.tmul A η g') x) ∈ p
        rw [← star_θ, cliffExpect_star hu']
        exact hpstar _ (h1 x η g'))
      (by rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
          exact (InteriorTensor.dense_span_tmul (scalarHom A G)) y)
  have hET : cliffExpect u' L T ∈ p :=
    map_mem_of_mem_closure_span
      (s := Set.range fun q : (K ⊗ᴴ[A] G) × (K ⊗ᴴ[A] G) => θ A q.1 q.2)
      (p := p) hp (cliffExpect u' L).toLinearMap
      (cliffExpect u' L).continuous (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h2 y x) hT
  rw [cliffExpect_of_fixed u' L hTfix] at hET
  obtain ⟨S, hS⟩ := hET
  exact ⟨S, hS⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E']
  [CStarModule Aᵐᵒᵖ E'] [CompleteSpace E'] [GradedHilbertModule A E']

/-- The surjectivity statement transported along an even unitary `W : K ⊗ G ≅ E'`. -/
theorem exists_nondegKappaW_eq {ι' : Type*} [Finite ι']
    (hιinj : Function.Injective ι) (u : ι' → 𝓛[A](G)) (hu : ∀ j, IsCliffGen (u j))
    (hcomm : ∀ j k, j ≠ k → u j * u k = -(u k * u j))
    (hD : ∀ X ∈ 𝒦[A](G), (∀ j, cliffAlpha (u j) X = X) → ∃ d, ι d = X)
    (W : EvenUnitary A (K ⊗ᴴ[A] G) E') (c' : ι' → 𝓛[A](E'))
    (hW : ∀ j, W.conj (HilbTensor.oneTensor A K G (u j)) = c' j)
    {T₀ : 𝓛[A](E')} (hT₀ : T₀ ∈ 𝒦[A](E')) (hT₀c : ∀ j, T₀ * c' j = c' j * grading T₀) :
    ∃ S, (nondegKappaW ι hι hιK K W S : 𝓛[A](E')) = T₀ := by
  have hTK : W.symm.conj T₀ ∈ 𝒦[A](K ⊗ᴴ[A] G) := by
    have h := (W.symm.toIsometry.embCompacts ⟨T₀, hT₀⟩).2
    rwa [EvenUnitary.embCompacts_toIsometry] at h
  have hfix : ∀ j, cliffAlpha (HilbTensor.oneTensor A K G (u j)) (W.symm.conj T₀) =
      W.symm.conj T₀ := fun j => by
    refine ((hu j).oneTensor.alpha_eq_self_iff _).2 ?_
    have h2 := congrArg W.symm.conj (hT₀c j)
    rw [map_mul, map_mul, ← hW j, EvenUnitary.conj_symm_conj, W.symm.conj.map_grading] at h2
    exact h2
  obtain ⟨S, hS⟩ := exists_nondegKappa_eq ι hι hιK hιinj u hu hcomm hD hTK hfix
  refine ⟨S, ?_⟩
  rw [coe_nondegKappaW, ← coe_nondegKappa ι hι hιK S, hS]
  exact evenUnitary_conj_symm_conj W T₀

end NondegSurj

/-! ### The Clifford generators `ĉ(e_j) ⊗ 1` -/

section Generators

open Analysis.Exterior (V stdVec)

lemma IsCliffGen.map {A A' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A']
    [StarOrderedRing A'] [Grading A'] {M M' : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] [CompleteSpace M] [GradedHilbertModule A M]
    [NormedAddCommGroup M'] [NormedSpace ℂ M'] [SMul A'ᵐᵒᵖ M'] [CStarModule A'ᵐᵒᵖ M']
    [CompleteSpace M'] [GradedHilbertModule A' M'] {c : 𝓛[A](M)} (hc : IsCliffGen c)
    (φ : 𝓛[A](M) →⋆ᵍ 𝓛[A'](M')) (h1 : φ 1 = 1) : IsCliffGen (φ c) where
  odd := hc.odd.map φ
  star_eq := by rw [← map_star, hc.star_eq, map_neg]
  sq := by rw [← map_mul, hc.sq, map_neg, h1]

variable {m : ℕ}

lemma cliffOp_anticomm (v w : V m) :
    cliffOp m v * cliffOp m w + cliffOp m w * cliffOp m v =
      ((-2 * inner ℝ v w : ℝ) : ℂ) • (1 : 𝓛[ℂ](ExtH m)) := by
  have h := congrArg (ScalarHilb.toAdjointable (HilbGrading.exterior m))
    (Analysis.Exterior.cMinus_anticomm v w)
  rw [map_add, map_mul, map_mul, map_smul, map_one] at h
  exact h

lemma isCliffGen_cliffOp (j : Fin m) : IsCliffGen (cliffOp m (stdVec j)) where
  odd := isOdd_cliffOp _
  star_eq := star_cliffOp _
  sq := by
    have h := cliffOp_anticomm (stdVec j) (stdVec j)
    simp only [Analysis.Exterior.real_inner_stdVec, ite_true, ← two_smul ℂ] at h
    have h2 : (2 : ℂ) • (cliffOp m (stdVec j) * cliffOp m (stdVec j)) = (2 : ℂ) • (-1) := by
      rw [h]; push_cast; module
    exact smul_right_injective _ two_ne_zero h2

lemma cliffOp_anticomm_stdVec {j k : Fin m} (hjk : j ≠ k) :
    cliffOp m (stdVec j) * cliffOp m (stdVec k) =
      -(cliffOp m (stdVec k) * cliffOp m (stdVec j)) := by
  have h := cliffOp_anticomm (stdVec j) (stdVec k)
  simp only [Analysis.Exterior.real_inner_stdVec, hjk, ite_false, mul_zero, Complex.ofReal_zero,
    zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

lemma isCliffGen_cliffTensor (j : Fin m) : IsCliffGen (cliffTensor A F m (stdVec j)) :=
  (isCliffGen_cliffOp j).map _ (tensorOne_one_ext A F m)

lemma cliffTensor_anticomm_stdVec {j k : Fin m} (hjk : j ≠ k) :
    cliffTensor A F m (stdVec j) * cliffTensor A F m (stdVec k) =
      -(cliffTensor A F m (stdVec k) * cliffTensor A F m (stdVec j)) := by
  rw [cliffTensor, cliffTensor, ← map_mul, ← map_mul, cliffOp_anticomm_stdVec hjk, map_neg]

end Generators

/-! ### The map `κ_H : 𝒦_D(H ⊗ D) → 𝒦^H_{m,A}` -/

section Kappa

variable (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] (m : ℕ)

/-- `D_{m,A}` acts on `G = Λ_m ⊗ A` by compact operators. -/
lemma cliffCoeff_incl_mem_compacts (d : (cliffCoeff A m).Carrier) :
    (cliffCoeff A m).incl d ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) := d.2.2

/-- `κ_H(S) = 𝗌 U (S ⊗ 1) U⁻¹ 𝗌⁻¹` as a compact operator on `Λ_m ⊗ (H ⊗ A)` (vault
`clifford_bridge`, item 2), where `U = cliffMulUnitary A m H : (H ⊗ D) ⊗_ι G ≅ H ⊗ G`
(`D = D_{m,A}`, `G = Λ_m ⊗ A`) and `𝗌 : H ⊗ (Λ_m ⊗ A) ≅ Λ_m ⊗ (H ⊗ A)` is the flip. -/
def cliffKappaK :
    𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier) →⋆ᵍ
      𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  nondegKappaW (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) H (HilbTensor.flipUnitary A H (ExtH m) A)

variable {H A m}

/-- The defining formula `κ_H(S) = 𝗌 U (S ⊗ 1) U⁻¹ 𝗌⁻¹`. -/
theorem coe_cliffKappaK
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffKappaK H A m S : 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) =
      (HilbTensor.flipUnitary A H (ExtH m) A).conj ((cliffMulUnitary A m H).conj
        (InteriorTensor.tensorOne (cliffCoeff A m).incl (S : 𝓛[(cliffCoeff A m).Carrier](
          H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)))) :=
  coe_nondegKappaW _ _ _ _ S

/-- `ĉ(v) ⊗ 1` on `Λ_m ⊗ (H ⊗ A)` is the flip of `1 ⊗̂ (ĉ(v) ⊗ 1)` on `H ⊗ (Λ_m ⊗ A)`. -/
lemma flip_conj_oneTensor_cliffTensor (v : V m) :
    (HilbTensor.flipUnitary A H (ExtH m) A).conj
        (HilbTensor.oneTensor A H (ExtH m ⊗ᴴ[A] A) (cliffTensor A A m v)) =
      cliffTensor A (H ⊗ᴴ[A] A) m v :=
  HilbTensor.flip_conj_oneTensor_tensorOne A (cliffOp m v)

/-- Vault `clifford_bridge`, item 2: the values of `κ_H` graded-commute with all `ĉ(v) ⊗ 1`. -/
theorem cliffKappaK_mem_cliffCommutant
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffKappaK H A m S : 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) ∈
      cliffCommutant A (H ⊗ᴴ[A] A) m :=
  mem_cliffCommutant_iff.mpr fun v =>
    nondegKappaW_mul_eq (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
      (cliffCoeff_incl_mem_compacts A m) (isOdd_cliffTensor A A v)
      (fun d => mem_cliffCommutant_iff.mp d.2.1 v) (HilbTensor.flipUnitary A H (ExtH m) A)
      (flip_conj_oneTensor_cliffTensor v) S

variable (H A m)

/-- Vault `clifford_bridge`, item 2: `κ_H : 𝒦_D(H ⊗ D) → 𝒦^H_{m,A}`,
`κ_H(S) = 𝗌 U (S ⊗ 1) U⁻¹ 𝗌⁻¹`, a graded ⋆-homomorphism. -/
def cliffKappa :
    𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier) →⋆ᵍ
      (cliffCompacts H A m).Carrier :=
  (cliffCompacts H A m).lift ((ClosedStarIdeal.incl _).comp (cliffKappaK H A m))
    fun S => ⟨cliffKappaK_mem_cliffCommutant S, (cliffKappaK H A m S).2⟩

variable {H A m}

lemma incl_cliffKappa
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffCompacts H A m).incl (cliffKappa H A m S) =
      (cliffKappaK H A m S : 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) := rfl

/-- `𝗌' (w ⊗ 1) = (1 ⊗ (w ⊗ 1)) 𝗌` on `H ⊗ (Λ_m ⊗ A)`. -/
lemma flip_unitaryTensor {H' : GHilb ℂ} (w : EvenUnitary ℂ H H') (u : H ⊗ᴴ[A] (ExtH m ⊗ᴴ[A] A)) :
    HilbTensor.flipUnitary A H' (ExtH m) A
        (InteriorTensor.unitaryTensor (scalarHom A (ExtH m ⊗ᴴ[A] A)) w u) =
      HilbTensor.moduleUnitary A (ExtH m) (InteriorTensor.unitaryTensor (scalarHom A A) w)
        (HilbTensor.flipUnitary A H (ExtH m) A u) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom A A) (scalarHom A (ExtH m ⊗ᴴ[A] A))
    (f := fun u => HilbTensor.flipUnitary A H' (ExtH m) A
        (InteriorTensor.unitaryTensor (scalarHom A (ExtH m ⊗ᴴ[A] A)) w u))
    (g := fun u => HilbTensor.moduleUnitary A (ExtH m)
      (InteriorTensor.unitaryTensor (scalarHom A A) w) (HilbTensor.flipUnitary A H (ExtH m) A u))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ η a => by
      change HilbTensor.flipUnitary A H' (ExtH m) A (InteriorTensor.unitaryTensor
          (scalarHom A (ExtH m ⊗ᴴ[A] A)) w (HilbTensor.tmul A ξ (HilbTensor.tmul A η a))) =
        HilbTensor.moduleUnitary A (ExtH m) (InteriorTensor.unitaryTensor (scalarHom A A) w)
          (HilbTensor.flipUnitary A H (ExtH m) A (HilbTensor.tmul A ξ (HilbTensor.tmul A η a)))
      rw [InteriorTensor.unitaryTensor_tmul, HilbTensor.flip_tmul, HilbTensor.flip_tmul,
        EvenUnitary.map_add, HilbTensor.moduleUnitary_tmul, HilbTensor.moduleUnitary_tmul,
        InteriorTensor.unitaryTensor_tmul, InteriorTensor.unitaryTensor_tmul,
        (evenProj_evenUnitary w ξ).1, (evenProj_evenUnitary w ξ).2]) u

/-- Naturality of `κ_H` (vault `clifford_bridge_proof`, item 4):
`κ_{H'}((w ⊗ 1) S (w ⊗ 1)⁻¹) = (1 ⊗ (w ⊗ 1)) κ_H(S) (1 ⊗ (w ⊗ 1))⁻¹`. -/
theorem cliffKappaW_unitaryTensor {H' : GHilb ℂ} (w : EvenUnitary ℂ H H')
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffCompacts H' A m).incl (cliffKappa H' A m ((InteriorTensor.unitaryTensor (scalarHom
        (cliffCoeff A m).Carrier (cliffCoeff A m).Carrier) w).toIsometry.embCompacts S)) =
      (HilbTensor.moduleUnitary A (ExtH m) (InteriorTensor.unitaryTensor (scalarHom A A) w)).conj
        ((cliffCompacts H A m).incl (cliffKappa H A m S)) :=
  nondegKappaW_unitaryTensor (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) w _ _ _ (flip_unitaryTensor w) S

/-- `κ_H((X ⊗ 1) S) = (1 ⊗̂ (X ⊗ 1)) κ_H(S)` (vault `clifford_bridge_proof`, item 5). -/
theorem cliffKappa_tensorOne_mul (X : 𝓛[ℂ](H))
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffCompacts H A m).incl (cliffKappa H A m ⟨HilbTensor.tensorOne (cliffCoeff A m).Carrier H
        (cliffCoeff A m).Carrier X * (S : 𝓛[(cliffCoeff A m).Carrier](
          H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)),
        ClosedStarIdeal.mul_mem_left _ S.2⟩) =
      HilbTensor.oneTensor A (ExtH m) (H ⊗ᴴ[A] A) (HilbTensor.tensorOne A H A X) *
        (cliffCompacts H A m).incl (cliffKappa H A m S) :=
  nondegKappaW_tensorOne_mul (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) X _ (HilbTensor.flip_conj_tensorOne A X) S

/-- `κ_H(S (X ⊗ 1)) = κ_H(S) (1 ⊗̂ (X ⊗ 1))`. -/
theorem cliffKappa_mul_tensorOne (X : 𝓛[ℂ](H))
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffCompacts H A m).incl (cliffKappa H A m ⟨(S : 𝓛[(cliffCoeff A m).Carrier](
          H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) *
        HilbTensor.tensorOne (cliffCoeff A m).Carrier H (cliffCoeff A m).Carrier X,
        ClosedStarIdeal.mul_mem_right S.2 _⟩) =
      (cliffCompacts H A m).incl (cliffKappa H A m S) *
        HilbTensor.oneTensor A (ExtH m) (H ⊗ᴴ[A] A) (HilbTensor.tensorOne A H A X) :=
  nondegKappaW_mul_tensorOne (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) X _ (HilbTensor.flip_conj_tensorOne A X) S

variable (H A m)

/-- A compact operator of `G` fixed by all `α_{ĉ(e_j) ⊗ 1}` lies in `D_{m,A}`. -/
lemma cliffCoeff_exists_of_fixed (X : 𝓛[A](ExtH m ⊗ᴴ[A] A)) (hX : X ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A))
    (hXfix : ∀ j : Fin m, cliffAlpha (cliffTensor A A m (stdVec j)) X = X) :
    ∃ d : (cliffCoeff A m).Carrier, (cliffCoeff A m).incl d = X :=
  ⟨⟨X, mem_cliffCompactsGen_iff_basis.mpr ⟨hX, fun j =>
    ((isCliffGen_cliffTensor A A j).alpha_eq_self_iff X).1 (hXfix j)⟩⟩, rfl⟩

/-- Vault `clifford_bridge`, item 2: `κ_H` is injective. -/
theorem cliffKappa_injective : Function.Injective (cliffKappa H A m) := fun _ _ h =>
  nondegKappaW_injective (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)
    (cliffCoeff_incl_mem_compacts A m) GradedSubalgebra.incl_injective
    (HilbTensor.flipUnitary A H (ExtH m) A)
    (Subtype.ext (congrArg (cliffCompacts H A m).incl h))

/-- Vault `clifford_bridge`, item 2: the image of `κ_H` is exactly `𝒦^H_{m,A}`. -/
theorem cliffKappa_surjective : Function.Surjective (cliffKappa H A m) := fun T₀ => by
  have h := exists_nondegKappaW_eq (cliffCoeff A m).incl
    (dense_span_cliffCoeff_apply A m) (cliffCoeff_incl_mem_compacts A m) (K := H)
    (E' := ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))
    GradedSubalgebra.incl_injective (fun j : Fin m => cliffTensor A A m (stdVec j))
    (fun j => isCliffGen_cliffTensor A A j) (fun j k hjk => cliffTensor_anticomm_stdVec A A hjk)
    (cliffCoeff_exists_of_fixed A m)
    (HilbTensor.flipUnitary A H (ExtH m) A)
    (fun j => cliffTensor A (H ⊗ᴴ[A] A) m (stdVec j))
    (fun j => flip_conj_oneTensor_cliffTensor (stdVec j)) T₀.2.2
    (fun j => mem_cliffCommutant_iff.mp T₀.2.1 (stdVec j))
  obtain ⟨S, hS⟩ := h
  exact ⟨S, GradedSubalgebra.ext hS⟩

theorem cliffKappa_bijective : Function.Bijective (cliffKappa H A m) :=
  ⟨cliffKappa_injective H A m, cliffKappa_surjective H A m⟩

end Kappa

section StdMul

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [Grading D] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `Y_H (X ⊗ 1) Y_H⁻¹ = M_{X ⊗ 1}` (vault `clifford_bridge_proof`, item 5). -/
lemma stdUnitary_conj_tensorOne (X : 𝓛[ℂ](K)) :
    (C0.stdUnitary (Y := Y) (A := D) K).conj (HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X) =
      C0.mulOp (BoundedContinuousFunction.const Y (HilbTensor.tensorOne D K D X)) := by
  refine (EvenUnitary.conj_eq_iff _).2 fun u => ?_
  refine InteriorTensor.eq_of_tmul (scalarHom C₀(Y, D) C₀(Y, D))
    (f := fun u => C0.stdUnitary (Y := Y) (A := D) K (HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X u))
    (g := fun u => C0.mulOp (BoundedContinuousFunction.const Y (HilbTensor.tensorOne D K D X))
      (C0.stdUnitary (Y := Y) (A := D) K u))
    ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun ξ f => ZeroAtInftyContinuousMap.ext fun y => ?_) u
  change C0.stdUnitary (Y := Y) (A := D) K (HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X
      (HilbTensor.tmul C₀(Y, D) ξ f)) y =
    HilbTensor.tensorOne D K D X
      (C0.stdUnitary (Y := Y) (A := D) K (HilbTensor.tmul C₀(Y, D) ξ f) y)
  rw [HilbTensor.tensorOne_tmul, C0.stdUnitary_tmul_apply, C0.stdUnitary_tmul_apply,
    HilbTensor.tensorOne_tmul]

set_option maxHeartbeats 4000000 in
-- the defeq checks between the `C₀(Y, D)`-module structures are slow
/-- `((X ⊗ 1) T)_y = (X ⊗ 1) T_y` (vault `clifford_bridge_proof`, item 5, first step). -/
theorem famInv_stdUnitary_tensorOne_mul (X : 𝓛[ℂ](K))
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    (C0.famInv ((C0.stdUnitary K).toIsometry.embCompacts
        ⟨HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X * (T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))),
          ClosedStarIdeal.mul_mem_left _ T.2⟩) y : 𝓛[D](K ⊗ᴴ[D] D)) =
      HilbTensor.tensorOne D K D X *
        (C0.famInv ((C0.stdUnitary K).toIsometry.embCompacts T) y : 𝓛[D](K ⊗ᴴ[D] D)) := by
  have h1 := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) T
  have h2 := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
      ⟨HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X * (T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))),
          ClosedStarIdeal.mul_mem_left _ T.2⟩
  rw [C0.coe_famHom] at h1 h2
  have h3 : C0.mulOp (C0.opsOf (C0.familyOfHom K (GradedHom.id _)
      ⟨HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X * (T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))),
          ClosedStarIdeal.mul_mem_left _ T.2⟩)) =
      C0.mulOp (BoundedContinuousFunction.const Y (HilbTensor.tensorOne D K D X) *
        C0.opsOf (C0.familyOfHom K (GradedHom.id _) T)) := by
    rw [← h2, C0.mulOp_mul, ← h1, ← stdUnitary_conj_tensorOne, ← map_mul]
    rfl
  exact congrArg (fun b : Y →ᵇ 𝓛[D](K ⊗ᴴ[D] D) => b y) (C0.mulOp_injective h3)

set_option maxHeartbeats 4000000 in
-- the defeq checks between the `C₀(Y, D)`-module structures are slow
/-- `(T (X ⊗ 1))_y = T_y (X ⊗ 1)`. -/
theorem famInv_stdUnitary_mul_tensorOne (X : 𝓛[ℂ](K))
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    (C0.famInv ((C0.stdUnitary K).toIsometry.embCompacts
        ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) * HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X,
          ClosedStarIdeal.mul_mem_right T.2 _⟩) y : 𝓛[D](K ⊗ᴴ[D] D)) =
      (C0.famInv ((C0.stdUnitary K).toIsometry.embCompacts T) y : 𝓛[D](K ⊗ᴴ[D] D)) *
        HilbTensor.tensorOne D K D X := by
  have h1 := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) T
  have h2 := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
      ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) * HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X,
          ClosedStarIdeal.mul_mem_right T.2 _⟩
  rw [C0.coe_famHom] at h1 h2
  have h3 : C0.mulOp (C0.opsOf (C0.familyOfHom K (GradedHom.id _)
      ⟨(T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) * HilbTensor.tensorOne C₀(Y, D) K C₀(Y, D) X,
          ClosedStarIdeal.mul_mem_right T.2 _⟩)) =
      C0.mulOp (C0.opsOf (C0.familyOfHom K (GradedHom.id _) T) *
        BoundedContinuousFunction.const Y (HilbTensor.tensorOne D K D X)) := by
    rw [← h2, C0.mulOp_mul, ← h1, ← stdUnitary_conj_tensorOne, ← map_mul]
    rfl
  exact congrArg (fun b : Y →ᵇ 𝓛[D](K ⊗ᴴ[D] D) => b y) (C0.mulOp_injective h3)

end StdMul

/-! ### The Clifford bridge `Θ_H` -/

section Bridge

variable (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] (m : ℕ)

/-- `T ↦ (x ↦ T_x)` with `Y_H T Y_H⁻¹ = M_{x ↦ T_x}` (vault `clifford_bridge`, item 3; vault
`standard_module_over_function_algebra`, item 1, and `continuous_families_of_compacts`, item 2,
with `A` replaced by `D_{m,A}` and `Y = ℝᵐ`). -/
def cliffStdFamily :
    𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m) →⋆ᵍ
      C₀(V m, 𝒦[(cliffCoeff A m).Carrier](
        H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :=
  C0.famInv.comp (C0.stdUnitary (Y := V m) (A := (cliffCoeff A m).Carrier) H).toIsometry.embCompacts

/-- Vault `clifford_bridge`, item 3: the **Clifford bridge**
`Θ_H : 𝒦_B(H ⊗ B) → C₀(ℝᵐ, 𝒦^H_{m,A})`, `B = 𝒞_m ⊗̂ A = C₀(ℝᵐ, D_{m,A})`,
`Θ_H(T)(x) = κ_H(T_x)` where `Y_H T Y_H⁻¹ = M_{x ↦ T_x}`. A graded ⋆-isomorphism
(`cliffBridge_bijective`). -/
def cliffBridge :
    𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m) →⋆ᵍ
      C₀(V m, (cliffCompacts H A m).Carrier) :=
  (C0.map (cliffKappa H A m)).comp (cliffStdFamily H A m)

variable {H A m}

/-- The defining formula `Θ_H(T)(x) = κ_H(T_x)`. -/
lemma cliffBridge_apply (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m))
    (x : V m) : cliffBridge H A m T x = cliffKappa H A m (cliffStdFamily H A m T x) := rfl

/-- `Y_H T Y_H⁻¹ = M_{x ↦ T_x}` for `(T_x) = cliffStdFamily H A m T`. -/
theorem stdUnitary_conj_cliffStdFamily
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) :
    (C0.stdUnitary (Y := V m) (A := (cliffCoeff A m).Carrier) H).conj
        (T : 𝓛[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) =
      (C0.famHom (cliffStdFamily H A m T) : 𝓛[cliffCoeffAlg A m](C₀(V m,
        H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier))) :=
  (EvenUnitary.embCompacts_toIsometry _ T).symm.trans
    (congrArg Subtype.val (C0.famHom_famInv _).symm)

set_option maxHeartbeats 4000000 in
-- the defeq checks between the `C₀(Y, D)`-module structures are slow
/-- Naturality of `T ↦ (T_x)`: `((w ⊗ 1) T (w ⊗ 1)⁻¹)_x = (w ⊗ 1) T_x (w ⊗ 1)⁻¹` (vault
`clifford_bridge_proof`, item 4, first step). Stated for an arbitrary coefficient algebra. -/
theorem famInv_stdUnitary_unitaryTensor {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [Grading D] {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
    [NormedAddCommGroup K'] [NormedSpace ℂ K'] [SMul ℂᵐᵒᵖ K'] [CStarModule ℂᵐᵒᵖ K']
    [CompleteSpace K'] [GradedHilbertModule ℂ K'] (w : EvenUnitary ℂ K K')
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
    C0.famInv ((C0.stdUnitary K').toIsometry.embCompacts
        ((InteriorTensor.unitaryTensor (scalarHom C₀(Y, D) C₀(Y, D)) w).toIsometry.embCompacts
          T)) =
      C0.map (InteriorTensor.unitaryTensor (scalarHom D D) w).toIsometry.embCompacts
        (C0.famInv ((C0.stdUnitary K).toIsometry.embCompacts T)) := by
  have hF := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) T
  change C0.familyOfHom K' (GradedHom.id 𝒦[C₀(Y, D)](K' ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
    ((InteriorTensor.unitaryTensor (scalarHom C₀(Y, D) C₀(Y, D)) w).toIsometry.embCompacts T) =
      C0.map (InteriorTensor.unitaryTensor (scalarHom D D) w).toIsometry.embCompacts
        (C0.familyOfHom K (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) T)
  refine C0.familyOfHom_apply_eq K' ?_
  refine (EvenUnitary.conj_eq_iff _).2 fun x => ?_
  obtain ⟨u, rfl⟩ := (InteriorTensor.unitaryTensor (scalarHom C₀(Y, D) C₀(Y, D)) w).surjective x
  have hT : C0.stdUnitary K ((T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) u) = _ :=
    (EvenUnitary.conj_eq_iff _).1 hF u
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  change C0.stdUnitary K' ((((InteriorTensor.unitaryTensor (scalarHom C₀(Y, D) C₀(Y, D))
    w).toIsometry.embCompacts T : 𝒦[C₀(Y, D)](K' ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) :
      𝓛[C₀(Y, D)](K' ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
      (InteriorTensor.unitaryTensor (scalarHom C₀(Y, D) C₀(Y, D)) w u)) y = _
  rw [EvenIsometry.embCompacts_unitary_apply, EvenUnitary.symm_apply_apply,
    C0.stdUnitary_unitaryTensor, hT, C0.famHom_apply_apply, C0.famHom_apply_apply,
    C0.map_apply, C0.stdUnitary_unitaryTensor, EvenIsometry.embCompacts_unitary_apply,
    EvenUnitary.symm_apply_apply]

variable (H A m)

/-- `T ↦ (T_x)_x` is a graded ⋆-isomorphism `𝒦_B(H ⊗ B) ≅ C₀(ℝᵐ, 𝒦_D(H ⊗ D))`. -/
theorem cliffStdFamily_bijective : Function.Bijective (cliffStdFamily H A m) :=
  ⟨fun _ _ h => (evenUnitary_embCompacts_bijective _).1
      ((C0.famHom_famInv _).symm.trans ((congrArg C0.famHom h).trans (C0.famHom_famInv _))),
    fun F => ⟨(C0.stdUnitary (Y := V m) (A := (cliffCoeff A m).Carrier)
      H).symm.toIsometry.embCompacts
      (C0.famHom F), (congrArg C0.famInv (evenUnitary_embCompacts_symm _ _)).trans
        (C0.famInv_famHom F)⟩⟩

/-- Vault `clifford_bridge`, item 3: `Θ_H` is a graded ⋆-isomorphism. -/
theorem cliffBridge_bijective : Function.Bijective (cliffBridge H A m) :=
  (C0_map_bijective _ (cliffKappa_bijective H A m)).comp (cliffStdFamily_bijective H A m)

/-- The inverse `Θ_H⁻¹ : C₀(ℝᵐ, 𝒦^H_{m,A}) → 𝒦_B(H ⊗ B)` of the Clifford bridge, a graded
⋆-homomorphism. -/
def cliffBridgeInv :
    C₀(V m, (cliffCompacts H A m).Carrier) →⋆ᵍ
      𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m) :=
  gradedHomInv (cliffBridge H A m) (cliffBridge_bijective H A m)

variable {H A m}

lemma cliffBridge_cliffBridgeInv (f : C₀(V m, (cliffCompacts H A m).Carrier)) :
    cliffBridge H A m (cliffBridgeInv H A m f) = f :=
  apply_gradedHomInv _ _ f

lemma cliffBridgeInv_cliffBridge
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) :
    cliffBridgeInv H A m (cliffBridge H A m T) = T :=
  gradedHomInv_apply _ _ T

end Bridge

/-! ### Moves on families: unitary transport and direct sums -/

section Transport

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A F']

/-- An even unitary `W : F ≅ F'`, as a map twisted by `id_A`. -/
def unitaryTwisted (W : EvenUnitary A F F') : TwistedIsometry F F' (GradedHom.id A) where
  toCLM := ⟨W.toLinearMap, W.continuous_coe⟩
  hinner_map' x y := W.hinner_map x y
  map_gradingOp' x := W.map_gradingOp x
  map_smul_op' x a := W.map_smul_op x a

/-- `1 ⊗ W` (as a twisted map) is the unitary `moduleUnitary : K ⊗ F ≅ K ⊗ F'`. -/
lemma unitaryTwisted_tensorLeft (W : EvenUnitary A F F') {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K]
    [GradedHilbertModule ℂ K] (u : K ⊗ᴴ[A] F) :
    (unitaryTwisted W).tensorLeft K u = HilbTensor.moduleUnitary A K W u :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => (unitaryTwisted W).tensorLeft K u)
    (g := fun u => HilbTensor.moduleUnitary A K W u) ((unitaryTwisted W).tensorLeft K).continuous
    (EvenUnitary.continuous_coe _) (map_add _) (EvenUnitary.map_add _)
    (fun ξ x => (TwistedIsometry.tensorLeft_tmul _ ξ x).trans
      (HilbTensor.moduleUnitary_tmul A W ξ x).symm) u

variable (A) in
/-- Conjugation by `1 ⊗ W : Λ_m ⊗ F ≅ Λ_m ⊗ F'` for an even unitary `W : F ≅ F'`, as a graded
⋆-homomorphism of Clifford commutants `𝒦_m(F) → 𝒦_m(F')`. -/
def cliffConjHom (W : EvenUnitary A F F') (m : ℕ) :
    (cliffCompactsGen A F m).Carrier →⋆ᵍ (cliffCompactsGen A F' m).Carrier :=
  cliffTwistedHom (unitaryTwisted W) m

/-- The value formula: `cliffConjHom W T = (1 ⊗ W) T (1 ⊗ W)⁻¹`. -/
theorem incl_cliffConjHom (W : EvenUnitary A F F') {m : ℕ} (T : (cliffCompactsGen A F m).Carrier) :
    (cliffCompactsGen A F' m).incl (cliffConjHom A W m T) =
      (HilbTensor.moduleUnitary A (ExtH m) W).conj ((cliffCompactsGen A F m).incl T) :=
  ((EvenUnitary.conj_eq_iff _).2 fun x =>
    (unitaryTwisted_tensorLeft W _).symm.trans ((cliffTwistedHom_apply _ T x).symm.trans
      (congrArg _ (unitaryTwisted_tensorLeft W x)))).symm

variable {H H' : GHilb ℂ} {l : ℕ}

/-- Vault `clifford_family_class_properties`, item 1: for an even unitary `w : H → H'` and an
`l`-family `Θ` on `H`, the `l`-family `Ad(1 ⊗ (w ⊗ 1)) ∘ Θ` on `H'` (`Ad` applied pointwise,
`1 ⊗ (w ⊗ 1) : Λ_l ⊗ (H ⊗ A) ≅ Λ_l ⊗ (H' ⊗ A)`; `incl_cliffFamilyConj_apply`). -/
def cliffFamilyConj (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A l) : CliffFamily H' A l :=
  (C0.map (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) l)).comp Θ

/-- The value formula of `Ad(1 ⊗ (w ⊗ 1)) ∘ Θ`. -/
theorem incl_cliffFamilyConj_apply (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A l) (f : 𝒮)
    (x : V l) :
    (cliffCompacts H' A l).incl (cliffFamilyConj w Θ f x) =
      (HilbTensor.moduleUnitary A (ExtH l) (InteriorTensor.unitaryTensor (scalarHom A A) w)).conj
        ((cliffCompacts H A l).incl (Θ f x)) :=
  incl_cliffConjHom _ _

end Transport

section SumGeneric

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E F₁ F₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Aᵐᵒᵖ F₁] [CStarModule Aᵐᵒᵖ F₁]
  [CompleteSpace F₁] [GradedHilbertModule A F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Aᵐᵒᵖ F₂] [CStarModule Aᵐᵒᵖ F₂]
  [CompleteSpace F₂] [GradedHilbertModule A F₂]

/-- `(S ⊕ T)(S' ⊕ T') = SS' ⊕ TT'`. -/
lemma blockDiag_mul_blockDiag (S S' : 𝓛[A](F₁)) (T T' : 𝓛[A](F₂)) :
    S.blockDiag T * S'.blockDiag T' = (S * S').blockDiag (T * T') := rfl

/-- `ε(S ⊕ T) = ε S ⊕ ε T`. -/
lemma grading_blockDiag (S : 𝓛[A](F₁)) (T : 𝓛[A](F₂)) :
    grading (S.blockDiag T) = (grading S).blockDiag (grading T) := rfl

/-- If `J c J⁻¹ = c₁ ⊕ c₂` and `S`, `T` graded-commute with `c₁`, `c₂` (in the form
`S c₁ = c₁ ε S`), then `J⁻¹ (S ⊕ T) J` graded-commutes with `c`. -/
lemma symm_conj_blockDiag_mul (J : EvenUnitary A E (F₁ ⊕[A] F₂)) {c : 𝓛[A](E)}
    {c₁ : 𝓛[A](F₁)} {c₂ : 𝓛[A](F₂)} (hJ : J.conj c = c₁.blockDiag c₂) {S : 𝓛[A](F₁)}
    {T : 𝓛[A](F₂)} (hS : S * c₁ = c₁ * grading S) (hT : T * c₂ = c₂ * grading T) :
    J.symm.conj (S.blockDiag T) * c = c * grading (J.symm.conj (S.blockDiag T)) := by
  have hc : c = J.symm.conj (c₁.blockDiag c₂) := by rw [← hJ, EvenUnitary.conj_symm_conj]
  rw [hc, ← map_mul, ← J.symm.conj.map_grading, ← map_mul, blockDiag_mul_blockDiag,
    grading_blockDiag, blockDiag_mul_blockDiag, hS, hT]

variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `K ⊗ F ≅ (K ⊗ F₁) ⊕ (K ⊗ F₂)` for `W : F ≅ F₁ ⊕ F₂`. -/
def tensorSumUnitary' (W : EvenUnitary A E (F₁ ⊕[A] F₂)) :
    EvenUnitary A (K ⊗ᴴ[A] E) ((K ⊗ᴴ[A] F₁) ⊕[A] (K ⊗ᴴ[A] F₂)) :=
  (HilbTensor.moduleUnitary A K W).trans (HilbTensor.sumUnitaryRight A K F₁ F₂)

variable {K}

/-- `J (X ⊗ 1) J⁻¹ = (X ⊗ 1) ⊕ (X ⊗ 1)`. -/
lemma tensorSumUnitary'_conj_tensorOne (W : EvenUnitary A E (F₁ ⊕[A] F₂)) (X : 𝓛[ℂ](K)) :
    (tensorSumUnitary' K W).conj (HilbTensor.tensorOne A K E X) =
      (HilbTensor.tensorOne A K F₁ X).blockDiag (HilbTensor.tensorOne A K F₂ X) :=
  (EvenUnitary.conj_eq_iff _).2 fun u =>
    InteriorTensor.eq_of_tmul (scalarHom A E)
      (f := fun u => tensorSumUnitary' K W (HilbTensor.tensorOne A K E X u))
      (g := fun u => (HilbTensor.tensorOne A K F₁ X).blockDiag (HilbTensor.tensorOne A K F₂ X)
        (tensorSumUnitary' K W u))
      ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
      ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
      (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
      (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
      (fun ξ x => by
        change tensorSumUnitary' K W (HilbTensor.tensorOne A K E X (HilbTensor.tmul A ξ x)) =
          (HilbTensor.tensorOne A K F₁ X).blockDiag (HilbTensor.tensorOne A K F₂ X)
            (tensorSumUnitary' K W (HilbTensor.tmul A ξ x))
        simp only [tensorSumUnitary', HilbTensor.tensorOne_tmul, EvenUnitary.trans_apply,
          HilbTensor.moduleUnitary_tmul, HilbTensor.sumUnitaryRight_tmul,
          Adjointable.blockDiag_apply]
        exact HilbertModules.DirectSum.ext (HilbTensor.tensorOne_tmul (B := A) X ξ _).symm
          (HilbTensor.tensorOne_tmul (B := A) X ξ _).symm) u

/-- `J⁻¹_*(K)` graded-commutes with `c` if `K = S ⊕ T` and `J c J⁻¹ = c₁ ⊕ c₂`. -/
lemma symm_embCompacts_blockDiag_mul (J : EvenUnitary A E (F₁ ⊕[A] F₂)) {c : 𝓛[A](E)}
    {c₁ : 𝓛[A](F₁)} {c₂ : 𝓛[A](F₂)} (hJ : J.conj c = c₁.blockDiag c₂) {S : 𝓛[A](F₁)}
    {T : 𝓛[A](F₂)} (hS : S * c₁ = c₁ * grading S) (hT : T * c₂ = c₂ * grading T)
    (K : 𝒦[A](F₁ ⊕[A] F₂)) (hK : (K : 𝓛[A](F₁ ⊕[A] F₂)) = S.blockDiag T) :
    (J.symm.toIsometry.embCompacts K : 𝓛[A](E)) * c =
      c * grading (J.symm.toIsometry.embCompacts K : 𝓛[A](E)) := by
  rw [EvenUnitary.embCompacts_toIsometry, hK]
  exact symm_conj_blockDiag_mul J hJ hS hT

end SumGeneric

section Sum

variable (H H' : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] (l : ℕ)

/-- The even unitary `Λ_l ⊗ ((H ⊕ H') ⊗ A) ≅ (Λ_l ⊗ (H ⊗ A)) ⊕ (Λ_l ⊗ (H' ⊗ A))`,
`λ ⊗ ((ξ, ξ') ⊗ a) ↦ (λ ⊗ (ξ ⊗ a), λ ⊗ (ξ' ⊗ a))` (vault `clifford_family_class_properties`,
item 3): `1 ⊗ U_3` followed by `Λ_l ⊗ (F ⊕ F') ≅ (Λ_l ⊗ F) ⊕ (Λ_l ⊗ F')`. -/
def cliffSumUnitary :
    EvenUnitary A (ExtH l ⊗ᴴ[A] ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A))
      ((ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ⊕[A] (ExtH l ⊗ᴴ[A] (H' ⊗ᴴ[A] A))) :=
  tensorSumUnitary' (ExtH l) (InteriorTensor.sumUnitary (scalarHom A A))

/-- The block-diagonal map on values, `(T, T') ↦ J⁻¹ (T ⊕ T') J` with `J = cliffSumUnitary`, into
the compact operators. -/
def cliffSumCompacts :
    (cliffCompacts H A l).Carrier × (cliffCompacts H' A l).Carrier →⋆ᵍ
      𝒦[A](ExtH l ⊗ᴴ[A] ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A)) :=
  (cliffSumUnitary H H' A l).symm.toIsometry.embCompacts.comp (GradedHom.directSum
    ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp
        (GradedHom.fst (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier))
    ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H' ⊗ᴴ[A] A) l)
      𝒦[A](ExtH l ⊗ᴴ[A] (H' ⊗ᴴ[A] A))).comp
        (GradedHom.snd (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier)))

variable {H H' A l}

theorem cliffSumCompacts_mem (p : (cliffCompacts H A l).Carrier × (cliffCompacts H' A l).Carrier) :
    (cliffSumCompacts H H' A l p : 𝓛[A](ExtH l ⊗ᴴ[A] ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A))) ∈
      cliffCompacts (H.sum H') A l :=
  ⟨mem_cliffCommutant_iff.mpr fun v =>
    symm_embCompacts_blockDiag_mul (cliffSumUnitary H H' A l)
      (tensorSumUnitary'_conj_tensorOne _ (cliffOp l v))
      (mem_cliffCommutant_iff.mp p.1.2.1 v) (mem_cliffCommutant_iff.mp p.2.2.1 v) _ rfl,
    (cliffSumCompacts H H' A l p).2⟩

variable (H H' A l) in
/-- The value map of the direct sum of families: `(T, T') ↦ J⁻¹ (T ⊕ T') J`, a graded
⋆-homomorphism `𝒦^H_{l,A} × 𝒦^{H'}_{l,A} → 𝒦^{H ⊕ H'}_{l,A}`. -/
def cliffSumHom :
    (cliffCompacts H A l).Carrier × (cliffCompacts H' A l).Carrier →⋆ᵍ
      (cliffCompacts (H.sum H') A l).Carrier :=
  (cliffCompacts (H.sum H') A l).lift ((ClosedStarIdeal.incl _).comp (cliffSumCompacts H H' A l))
    cliffSumCompacts_mem

theorem continuous_cliffSumValue (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) (f : 𝒮) :
    Continuous fun x => cliffSumHom H H' A l (Θ f x, Θ' f x) :=
  (gradedHom_continuous _).comp ((Θ f).continuous.prodMk (Θ' f).continuous)

theorem tendsto_cliffSumValue (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) (f : 𝒮) :
    Filter.Tendsto (fun x => cliffSumHom H H' A l (Θ f x, Θ' f x)) (Filter.cocompact (V l))
      (nhds 0) := by
  refine squeeze_zero_norm (a := fun x => ‖Θ f x‖ + ‖Θ' f x‖) (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le (cliffSumHom H H' A l).toNonUnitalStarAlgHom _).trans
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (Θ f).zero_at_infty')
  have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 (Θ' f).zero_at_infty')
  simpa using h1.add h2

/-- Vault `clifford_family_class_properties`, item 3: the direct sum `Θ ⊕ Θ'` of `l`-families on
`H` and `H'`, an `l`-family on `H ⊕ H'`: `(Θ ⊕ Θ')(f)(x) = J⁻¹ (Θ(f)(x) ⊕ Θ'(f)(x)) J`, where
`J : Λ_l ⊗ ((H ⊕ H') ⊗ A) ≅ (Λ_l ⊗ (H ⊗ A)) ⊕ (Λ_l ⊗ (H' ⊗ A))` is `cliffSumUnitary`. -/
def cliffFamilySum (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) :
    CliffFamily (H.sum H') A l :=
  C0.ofHomFamily (fun x => (cliffSumHom H H' A l).comp
      (GradedHom.prod ((C0.ev _ x).comp Θ) ((C0.ev _ x).comp Θ')))
    (continuous_cliffSumValue Θ Θ') (tendsto_cliffSumValue Θ Θ')

/-- The value formula of `Θ ⊕ Θ'`. -/
theorem incl_cliffFamilySum_apply (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) (f : 𝒮)
    (x : V l) :
    (cliffCompacts (H.sum H') A l).incl (cliffFamilySum Θ Θ' f x) =
      (cliffSumUnitary H H' A l).symm.conj
        (((cliffCompacts H A l).incl (Θ f x)).blockDiag ((cliffCompacts H' A l).incl (Θ' f x))) :=
  EvenUnitary.embCompacts_toIsometry (cliffSumUnitary H H' A l).symm
    (GradedHom.directSum
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp
          (GradedHom.fst (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier))
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H' ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (H' ⊗ᴴ[A] A))).comp
          (GradedHom.snd (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier))
      (Θ f x, Θ' f x))

end Sum

/-! ### Direct sums and the maps `κ` -/

section SumGen

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E₁ E₂ E₁' E₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Aᵐᵒᵖ E₁] [CStarModule Aᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Aᵐᵒᵖ E₂] [CStarModule Aᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule A E₂]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [SMul Aᵐᵒᵖ E₁'] [CStarModule Aᵐᵒᵖ E₁']
  [CompleteSpace E₁'] [GradedHilbertModule A E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [SMul Aᵐᵒᵖ E₂'] [CStarModule Aᵐᵒᵖ E₂']
  [CompleteSpace E₂'] [GradedHilbertModule A E₂']

/-- `(P ⊕ Q)(X ⊕ Y)(P ⊕ Q)⁻¹ = P X P⁻¹ ⊕ Q Y Q⁻¹`. -/
lemma sumMap_conj_blockDiag (P : EvenUnitary A E₁ E₁') (Q : EvenUnitary A E₂ E₂')
    (X : 𝓛[A](E₁)) (Y : 𝓛[A](E₂)) :
    (P.sumMap Q).conj (X.blockDiag Y) = (P.conj X).blockDiag (Q.conj Y) :=
  (EvenUnitary.conj_eq_iff _).2 fun z => HilbertModules.DirectSum.ext
    (EvenUnitary.conj_apply_apply P X z.1).symm (EvenUnitary.conj_apply_apply Q Y z.2).symm

lemma sumMap_trans_apply {E₁'' E₂'' : Type*}
    [NormedAddCommGroup E₁''] [NormedSpace ℂ E₁''] [SMul Aᵐᵒᵖ E₁''] [CStarModule Aᵐᵒᵖ E₁'']
    [CompleteSpace E₁''] [GradedHilbertModule A E₁'']
    [NormedAddCommGroup E₂''] [NormedSpace ℂ E₂''] [SMul Aᵐᵒᵖ E₂''] [CStarModule Aᵐᵒᵖ E₂'']
    [CompleteSpace E₂''] [GradedHilbertModule A E₂'']
    (P : EvenUnitary A E₁ E₁') (Q : EvenUnitary A E₂ E₂') (P' : EvenUnitary A E₁' E₁'')
    (Q' : EvenUnitary A E₂' E₂'') (z : E₁ ⊕[A] E₂) :
    P'.sumMap Q' (P.sumMap Q z) = (P.trans P').sumMap (Q.trans Q') z := rfl

end SumGen

section SumTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

lemma sumUnitary_tmul' (x : E ⊕[A] E') (y : F) :
    InteriorTensor.sumUnitary ι (InteriorTensor.tmul ι x y) =
      HilbertModules.DirectSum.mk (A := B) (InteriorTensor.tmul ι x.1 y)
        (InteriorTensor.tmul ι x.2 y) :=
  InteriorTensor.lift_tmul _ _ _ x y

/-- `σ ((S ⊕ T) ⊗ 1) σ⁻¹ = (S ⊗ 1) ⊕ (T ⊗ 1)`. -/
lemma sumUnitary_conj_tensorOne (S : 𝓛[A](E)) (T : 𝓛[A](E')) :
    (InteriorTensor.sumUnitary ι).conj (InteriorTensor.tensorOne ι (S.blockDiag T)) =
      (InteriorTensor.tensorOne ι S).blockDiag (InteriorTensor.tensorOne ι T) :=
  (EvenUnitary.conj_eq_iff _).2 (InteriorTensor.sumUnitary_tensorOne ι S T)

/-- `(V X V⁻¹) ⊗ 1 = (V ⊗ 1)(X ⊗ 1)(V ⊗ 1)⁻¹`. -/
lemma tensorOne_conj (V : EvenUnitary A E E') (X : 𝓛[A](E)) :
    InteriorTensor.tensorOne ι (V.conj X) =
      (InteriorTensor.unitaryTensor ι V).conj (InteriorTensor.tensorOne ι X) :=
  ((EvenUnitary.conj_eq_iff _).2 fun u => InteriorTensor.unitaryTensor_tensorOne ι V _ _
    (fun e => (EvenUnitary.conj_apply_apply V X e).symm) u).symm

end SumTensor

section KappaSum

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable (ι : D →⋆ᵍ 𝓛[A](G))
variable (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
variable (hιK : ∀ d, ι d ∈ 𝒦[A](G))
variable {K₁ K₂ : Type*}
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]

/-- The multiplication unitaries are compatible with direct sums of Hilbert spaces. -/
lemma sumUnitary_nondegMulUnitary (y : ((K₁ ⊕[ℂ] K₂) ⊗ᴴ[D] D) ⊗_[ι] G) :
    InteriorTensor.sumUnitary (scalarHom A G) (nondegMulUnitary ι hι (K₁ ⊕[ℂ] K₂) y) =
      (nondegMulUnitary ι hι K₁).sumMap (nondegMulUnitary ι hι K₂)
        (InteriorTensor.sumUnitary ι (InteriorTensor.unitaryTensor ι
          (InteriorTensor.sumUnitary (scalarHom D D)) y)) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun y => InteriorTensor.sumUnitary (scalarHom A G)
      (nondegMulUnitary ι hι (K₁ ⊕[ℂ] K₂) y))
    (g := fun y => (nondegMulUnitary ι hι K₁).sumMap (nondegMulUnitary ι hι K₂)
        (InteriorTensor.sumUnitary ι (InteriorTensor.unitaryTensor ι
          (InteriorTensor.sumUnitary (scalarHom D D)) y)))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp ((EvenUnitary.continuous_coe _).comp
      (EvenUnitary.continuous_coe _)))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ d g => by
      change InteriorTensor.sumUnitary (scalarHom A G) (nondegMulUnitary ι hι (K₁ ⊕[ℂ] K₂)
          (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g)) =
        (nondegMulUnitary ι hι K₁).sumMap (nondegMulUnitary ι hι K₂)
          (InteriorTensor.sumUnitary ι (InteriorTensor.unitaryTensor ι
            (InteriorTensor.sumUnitary (scalarHom D D))
              (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g)))
      rw [nondegMulUnitary_tmul_tmul, InteriorTensor.unitaryTensor_tmul]
      change InteriorTensor.sumUnitary (scalarHom A G) (InteriorTensor.tmul (scalarHom A G) ξ
          (ι d g)) = (nondegMulUnitary ι hι K₁).sumMap (nondegMulUnitary ι hι K₂)
          (InteriorTensor.sumUnitary ι (InteriorTensor.tmul ι (InteriorTensor.sumUnitary
            (scalarHom D D) (InteriorTensor.tmul (scalarHom D D) ξ d)) g))
      rw [sumUnitary_tmul', sumUnitary_tmul', sumUnitary_tmul', EvenUnitary.sumMap_apply]
      exact HilbertModules.DirectSum.ext (nondegMulUnitary_tmul_tmul ι hι ξ.1 d g).symm
        (nondegMulUnitary_tmul_tmul ι hι ξ.2 d g).symm) y

variable {E' E₁' E₂' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [SMul Aᵐᵒᵖ E₁'] [CStarModule Aᵐᵒᵖ E₁']
  [CompleteSpace E₁'] [GradedHilbertModule A E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [SMul Aᵐᵒᵖ E₂'] [CStarModule Aᵐᵒᵖ E₂']
  [CompleteSpace E₂'] [GradedHilbertModule A E₂']

/-- `κ` is compatible with direct sums: if `J W = (W₁ ⊕ W₂) U₃` then
`κ_W(U₃⁻¹ (S ⊕ S') U₃) = J⁻¹ (κ_{W₁}(S) ⊕ κ_{W₂}(S')) J`. -/
theorem nondegKappaW_blockDiag (W : EvenUnitary A ((K₁ ⊕[ℂ] K₂) ⊗ᴴ[A] G) E')
    (W₁ : EvenUnitary A (K₁ ⊗ᴴ[A] G) E₁') (W₂ : EvenUnitary A (K₂ ⊗ᴴ[A] G) E₂')
    (J : EvenUnitary A E' (E₁' ⊕[A] E₂'))
    (hJ : ∀ y, J (W y) = W₁.sumMap W₂ (InteriorTensor.sumUnitary (scalarHom A G) y))
    (S : 𝒦[D](K₁ ⊗ᴴ[D] D)) (S' : 𝒦[D](K₂ ⊗ᴴ[D] D)) :
    (nondegKappaW ι hι hιK (K₁ ⊕[ℂ] K₂) W
        ((InteriorTensor.sumUnitary (scalarHom D D)).symm.toIsometry.embCompacts
          ⟨(S : 𝓛[D](K₁ ⊗ᴴ[D] D)).blockDiag (S' : 𝓛[D](K₂ ⊗ᴴ[D] D)),
            Adjointable.blockDiag_mem_compacts S.2 S'.2⟩) : 𝓛[A](E')) =
      J.symm.conj ((nondegKappaW ι hι hιK K₁ W₁ S : 𝓛[A](E₁')).blockDiag
        (nondegKappaW ι hι hιK K₂ W₂ S' : 𝓛[A](E₂'))) := by
  have hU : ∀ y : ((K₁ ⊗ᴴ[D] D) ⊕[D] (K₂ ⊗ᴴ[D] D)) ⊗_[ι] G,
      InteriorTensor.unitaryTensor ι (InteriorTensor.sumUnitary (E := K₁) (E' := K₂)
        (scalarHom D D)) (InteriorTensor.unitaryTensor ι
          (InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom D D)).symm y) = y :=
    fun y => InteriorTensor.eq_of_tmul ι
      (f := fun y => InteriorTensor.unitaryTensor ι (InteriorTensor.sumUnitary (E := K₁)
        (E' := K₂) (scalarHom D D)) (InteriorTensor.unitaryTensor ι
          (InteriorTensor.sumUnitary (E := K₁) (E' := K₂) (scalarHom D D)).symm y))
      (g := id) ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      continuous_id (fun u v => by simp only [EvenUnitary.map_add]) (fun _ _ => rfl)
      (fun x g => by
        change InteriorTensor.unitaryTensor ι _ (InteriorTensor.unitaryTensor ι _
          (InteriorTensor.tmul ι x g)) = InteriorTensor.tmul ι x g
        rw [InteriorTensor.unitaryTensor_tmul, InteriorTensor.unitaryTensor_tmul,
          EvenUnitary.apply_symm_apply]) y
  have key : ∀ B : 𝓛[A](((K₁ ⊗ᴴ[D] D) ⊗_[ι] G) ⊕[A] ((K₂ ⊗ᴴ[D] D) ⊗_[ι] G)),
      W.conj ((nondegMulUnitary ι hι (K₁ ⊕[ℂ] K₂)).conj ((InteriorTensor.unitaryTensor ι
        (InteriorTensor.sumUnitary (scalarHom D D)).symm).conj
          ((InteriorTensor.sumUnitary ι).symm.conj B))) =
      J.symm.conj ((W₁.sumMap W₂).conj
        (((nondegMulUnitary ι hι K₁).sumMap (nondegMulUnitary ι hι K₂)).conj B)) := fun B => by
    simp only [← EvenUnitary.conj_trans]
    refine congrArg (fun V => EvenUnitary.conj V B) (DFunLike.ext _ _ fun y => J.injective ?_)
    simp only [EvenUnitary.trans_apply]
    rw [hJ, sumUnitary_nondegMulUnitary, hU, EvenUnitary.apply_symm_apply]
    exact (EvenUnitary.apply_symm_apply _ _).symm
  have hσ := sumUnitary_conj_tensorOne ι (S : 𝓛[D](K₁ ⊗ᴴ[D] D)) (S' : 𝓛[D](K₂ ⊗ᴴ[D] D))
  have hB := EvenUnitary.symm_conj_eq_of_conj_eq _ hσ
  refine (coe_nondegKappaW ι hι hιK W _).trans ?_
  refine Eq.trans (congrArg (fun X => W.conj ((nondegMulUnitary ι hι (K₁ ⊕[ℂ] K₂)).conj X))
    ((congrArg (InteriorTensor.tensorOne ι) (EvenUnitary.embCompacts_toIsometry _ _)).trans
      ((tensorOne_conj ι _ _).trans (congrArg _ hB.symm)))) ?_
  refine (key _).trans (congrArg J.symm.conj ?_)
  refine (congrArg _ (sumMap_conj_blockDiag _ _ _ _)).trans ?_
  refine (sumMap_conj_blockDiag _ _ _ _).trans ?_
  exact congrArg₂ Adjointable.blockDiag (coe_nondegKappaW ι hι hιK W₁ S).symm
    (coe_nondegKappaW ι hι hιK W₂ S').symm

end KappaSum

section FlipSum

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F]
variable {K₁ K₂ L : Type*}
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [SMul ℂᵐᵒᵖ L] [CStarModule ℂᵐᵒᵖ L]
  [CompleteSpace L] [GradedHilbertModule ℂ L]

lemma evenProj_sum_fst (ξ : K₁ ⊕[ℂ] K₂) :
    (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ).1 = HilbTensor.evenProj K₁ ξ.1 ∧
      (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ).2 = HilbTensor.evenProj K₂ ξ.2 ∧
      (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ).1 = HilbTensor.oddProj K₁ ξ.1 ∧
      (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ).2 = HilbTensor.oddProj K₂ ξ.2 := by
  simp only [HilbTensor.evenProj_apply, HilbTensor.oddProj_apply]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The flip is compatible with direct sums: `J 𝗌 = (𝗌 ⊕ 𝗌) U₃`. -/
lemma tensorSumUnitary'_flip (y : (K₁ ⊕[ℂ] K₂) ⊗ᴴ[B] (L ⊗ᴴ[B] F)) :
    tensorSumUnitary' L (InteriorTensor.sumUnitary (scalarHom B F))
        (HilbTensor.flipUnitary B (K₁ ⊕[ℂ] K₂) L F y) =
      (HilbTensor.flipUnitary B K₁ L F).sumMap (HilbTensor.flipUnitary B K₂ L F)
        (InteriorTensor.sumUnitary (scalarHom B (L ⊗ᴴ[B] F)) y) :=
  InteriorTensor.eq_of_tmul_tmul_right (scalarHom B F) (scalarHom B (L ⊗ᴴ[B] F))
    (f := fun y => tensorSumUnitary' L (InteriorTensor.sumUnitary (scalarHom B F))
        (HilbTensor.flipUnitary B (K₁ ⊕[ℂ] K₂) L F y))
    (g := fun y => (HilbTensor.flipUnitary B K₁ L F).sumMap (HilbTensor.flipUnitary B K₂ L F)
        (InteriorTensor.sumUnitary (scalarHom B (L ⊗ᴴ[B] F)) y))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ξ lam a => by
      change tensorSumUnitary' L (InteriorTensor.sumUnitary (scalarHom B F))
          (HilbTensor.flipUnitary B (K₁ ⊕[ℂ] K₂) L F
            (HilbTensor.tmul B ξ (HilbTensor.tmul B lam a))) =
        (HilbTensor.flipUnitary B K₁ L F).sumMap (HilbTensor.flipUnitary B K₂ L F)
          (InteriorTensor.sumUnitary (scalarHom B (L ⊗ᴴ[B] F))
            (InteriorTensor.tmul (scalarHom B (L ⊗ᴴ[B] F)) ξ (HilbTensor.tmul B lam a)))
      obtain ⟨h1, h2, h3, h4⟩ := evenProj_sum_fst ξ
      rw [HilbTensor.flip_tmul, EvenUnitary.map_add, sumUnitary_tmul', EvenUnitary.sumMap_apply]
      simp only [tensorSumUnitary', EvenUnitary.trans_apply, HilbTensor.moduleUnitary_tmul,
        HilbTensor.sumUnitaryRight_tmul]
      change _ = HilbertModules.DirectSum.mk
        (HilbTensor.flipUnitary B K₁ L F (HilbTensor.tmul B ξ.1 (HilbTensor.tmul B lam a)))
        (HilbTensor.flipUnitary B K₂ L F (HilbTensor.tmul B ξ.2 (HilbTensor.tmul B lam a)))
      rw [HilbTensor.flip_tmul, HilbTensor.flip_tmul]
      refine HilbertModules.DirectSum.ext ?_ ?_
      · change HilbTensor.tmul B lam ((InteriorTensor.sumUnitary (scalarHom B F)
            (HilbTensor.tmul B (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ) a)).1) +
          HilbTensor.tmul B (gradingOp (A := ℂ) lam) ((InteriorTensor.sumUnitary (scalarHom B F)
            (HilbTensor.tmul B (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ) a)).1) = _
        rw [sumUnitary_tmul', sumUnitary_tmul']
        change HilbTensor.tmul B lam (HilbTensor.tmul B (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ).1 a) +
          HilbTensor.tmul B (gradingOp (A := ℂ) lam)
            (HilbTensor.tmul B (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ).1 a) = _
        rw [h1, h3]
        rfl
      · change HilbTensor.tmul B lam ((InteriorTensor.sumUnitary (scalarHom B F)
            (HilbTensor.tmul B (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ) a)).2) +
          HilbTensor.tmul B (gradingOp (A := ℂ) lam) ((InteriorTensor.sumUnitary (scalarHom B F)
            (HilbTensor.tmul B (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ) a)).2) = _
        rw [sumUnitary_tmul', sumUnitary_tmul']
        change HilbTensor.tmul B lam (HilbTensor.tmul B (HilbTensor.evenProj (K₁ ⊕[ℂ] K₂) ξ).2 a) +
          HilbTensor.tmul B (gradingOp (A := ℂ) lam)
            (HilbTensor.tmul B (HilbTensor.oddProj (K₁ ⊕[ℂ] K₂) ξ).2 a) = _
        rw [h2, h4]
        rfl) y

end FlipSum

section StdSum

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule D E]

lemma continuous_C0_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y : Y) :
    Continuous fun g : C₀(Y, X) => g y :=
  AddMonoidHomClass.continuous_of_bound (C0.evalₗ X y) 1 fun g => by
    rw [one_mul]; exact C0.norm_apply_le g y

/-- `T_y` is determined by `(T s)(y) = T_y (s y)` for all sections `s`. -/
lemma famInv_apply_eq_of (X : 𝒦[C₀(Y, D)](C₀(Y, E))) (y : Y) (Z : 𝒦[D](E))
    (h : ∀ s : C₀(Y, E), (X : 𝓛[C₀(Y, D)](C₀(Y, E))) s y = (Z : 𝓛[D](E)) (s y)) :
    C0.famInv X y = Z := by
  refine Subtype.ext (Adjointable.ext fun e => ?_)
  obtain ⟨s, hs, -⟩ := C0.exists_section y e
  rw [← hs, ← h s]
  conv_rhs => rw [← C0.famHom_famInv X]
  rfl

variable {K₁ K₂ : Type*}
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [SMul ℂᵐᵒᵖ K₁] [CStarModule ℂᵐᵒᵖ K₁]
  [CompleteSpace K₁] [GradedHilbertModule ℂ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℂ K₂] [SMul ℂᵐᵒᵖ K₂] [CStarModule ℂᵐᵒᵖ K₂]
  [CompleteSpace K₂] [GradedHilbertModule ℂ K₂]

/-- `U₃ (Y_{K₁ ⊕ K₂} x)(y) = ((Y_{K₁} (U₃ x)₁)(y), (Y_{K₂} (U₃ x)₂)(y))`. -/
lemma sumUnitary_stdUnitary_apply (x : (K₁ ⊕[ℂ] K₂) ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) (y : Y) :
    InteriorTensor.sumUnitary (scalarHom D D) (C0.stdUnitary (Y := Y) (A := D) (K₁ ⊕[ℂ] K₂) x y) =
      HilbertModules.DirectSum.mk
        (C0.stdUnitary (Y := Y) (A := D) K₁ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) x).1 y)
        (C0.stdUnitary (Y := Y) (A := D) K₂ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) x).2 y) :=
  InteriorTensor.eq_of_tmul (scalarHom C₀(Y, D) C₀(Y, D))
    (f := fun x => InteriorTensor.sumUnitary (scalarHom D D)
      (C0.stdUnitary (Y := Y) (A := D) (K₁ ⊕[ℂ] K₂) x y))
    (g := fun x => HilbertModules.DirectSum.mk
        (C0.stdUnitary (Y := Y) (A := D) K₁ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) x).1 y)
        (C0.stdUnitary (Y := Y) (A := D) K₂ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) x).2 y))
    ((EvenUnitary.continuous_coe _).comp ((continuous_C0_apply y).comp
      (EvenUnitary.continuous_coe _)))
    (by
      refine (WithCStarModule.uniformEquiv (A := Dᵐᵒᵖ)
        (E := (K₁ ⊗ᴴ[D] D) × (K₂ ⊗ᴴ[D] D))).symm.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_C0_apply y).comp ((EvenUnitary.continuous_coe _).comp
          ((continuous_fst.comp (WithCStarModule.uniformEquiv (A := (C₀(Y, D))ᵐᵒᵖ)
            (E := (K₁ ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) × (K₂ ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))).continuous).comp
            (EvenUnitary.continuous_coe _)))
      · exact (continuous_C0_apply y).comp ((EvenUnitary.continuous_coe _).comp
          ((continuous_snd.comp (WithCStarModule.uniformEquiv (A := (C₀(Y, D))ᵐᵒᵖ)
            (E := (K₁ ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) × (K₂ ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))).continuous).comp
            (EvenUnitary.continuous_coe _))))
    (fun u v => by simp only [EvenUnitary.map_add, _root_.add_apply])
    (fun u v => by
      refine HilbertModules.DirectSum.ext ?_ ?_ <;>
        simp only [EvenUnitary.map_add, _root_.add_apply,
          HilbertModules.DirectSum.add_fst', HilbertModules.DirectSum.add_snd',
          HilbertModules.DirectSum.mk_fst, HilbertModules.DirectSum.mk_snd])
    (fun ξ f => by
      change InteriorTensor.sumUnitary (scalarHom D D) (C0.stdUnitary (Y := Y) (A := D)
          (K₁ ⊕[ℂ] K₂) (HilbTensor.tmul C₀(Y, D) ξ f) y) = HilbertModules.DirectSum.mk
        (C0.stdUnitary (Y := Y) (A := D) K₁ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) (InteriorTensor.tmul _ ξ f)).1 y)
        (C0.stdUnitary (Y := Y) (A := D) K₂ (InteriorTensor.sumUnitary
          (scalarHom C₀(Y, D) C₀(Y, D)) (InteriorTensor.tmul _ ξ f)).2 y)
      rw [C0.stdUnitary_tmul_apply, sumUnitary_tmul', sumUnitary_tmul']
      exact HilbertModules.DirectSum.ext (C0.stdUnitary_tmul_apply _ ξ.1 f y).symm
        (C0.stdUnitary_tmul_apply _ ξ.2 f y).symm) x

/-- `Y_H T Y_H⁻¹ = M_{(T_y)}`, pointwise: `Y_H (T a)(y) = T_y (Y_H a (y))`. -/
lemma stdUnitary_apply_famInv {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
    (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (a : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) (y : Y) :
    C0.stdUnitary (Y := Y) (A := D) K ((T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) a) y =
      (C0.famInv ((C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts T) y :
        𝓛[D](K ⊗ᴴ[D] D)) (C0.stdUnitary (Y := Y) (A := D) K a y) := by
  have hF := C0.stdUnitary_conj_familyOfHom K
    (GradedHom.id 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) T
  have h := (EvenUnitary.conj_eq_iff _).1 hF a
  exact congrArg (fun g : C₀(Y, K ⊗ᴴ[D] D) => g y) h

set_option maxHeartbeats 4000000 in
-- the defeq checks between the `C₀(Y, D)`-module structures are slow
/-- `T ↦ (T_y)` is compatible with direct sums of Hilbert spaces. -/
theorem famInv_stdUnitary_blockDiag (T : 𝒦[C₀(Y, D)](K₁ ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))
    (T' : 𝒦[C₀(Y, D)](K₂ ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    C0.famInv ((C0.stdUnitary (Y := Y) (A := D) (K₁ ⊕[ℂ] K₂)).toIsometry.embCompacts
      ((InteriorTensor.sumUnitary (scalarHom C₀(Y, D) C₀(Y, D))).symm.toIsometry.embCompacts
        ⟨(T : 𝓛[C₀(Y, D)](K₁ ⊗ᴴ[C₀(Y, D)] C₀(Y, D))).blockDiag
          (T' : 𝓛[C₀(Y, D)](K₂ ⊗ᴴ[C₀(Y, D)] C₀(Y, D))),
          Adjointable.blockDiag_mem_compacts T.2 T'.2⟩)) y =
      (InteriorTensor.sumUnitary (scalarHom D D)).symm.toIsometry.embCompacts
        ⟨(C0.famInv ((C0.stdUnitary (Y := Y) (A := D) K₁).toIsometry.embCompacts T) y :
          𝓛[D](K₁ ⊗ᴴ[D] D)).blockDiag
          (C0.famInv ((C0.stdUnitary (Y := Y) (A := D) K₂).toIsometry.embCompacts T') y :
            𝓛[D](K₂ ⊗ᴴ[D] D)),
          Adjointable.blockDiag_mem_compacts (C0.famInv _ y).2 (C0.famInv _ y).2⟩ := by
  refine famInv_apply_eq_of _ y _ fun s => ?_
  rw [EvenIsometry.embCompacts_unitary_apply, EvenIsometry.embCompacts_unitary_apply,
    EvenIsometry.embCompacts_unitary_apply]
  rw [evenUnitary_symm_symm_apply, evenUnitary_symm_symm_apply]
  apply (InteriorTensor.sumUnitary (scalarHom D D)).injective
  obtain ⟨x, rfl⟩ := (C0.stdUnitary (Y := Y) (A := D) (K₁ ⊕[ℂ] K₂)).surjective s
  rw [EvenUnitary.symm_apply_apply, EvenUnitary.apply_symm_apply, sumUnitary_stdUnitary_apply,
    EvenUnitary.apply_symm_apply, sumUnitary_stdUnitary_apply]
  refine HilbertModules.DirectSum.ext ?_ ?_
  · exact stdUnitary_apply_famInv T _ y
  · exact stdUnitary_apply_famInv T' _ y

end StdSum

section BridgeSum

variable {H H' : GHilb ℂ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] {l : ℕ}

lemma incl_cliffSumHom (p : (cliffCompacts H A l).Carrier × (cliffCompacts H' A l).Carrier) :
    (cliffCompacts (H.sum H') A l).incl (cliffSumHom H H' A l p) =
      (cliffSumUnitary H H' A l).symm.conj
        (((cliffCompacts H A l).incl p.1).blockDiag ((cliffCompacts H' A l).incl p.2)) :=
  EvenUnitary.embCompacts_toIsometry (cliffSumUnitary H H' A l).symm
    (GradedHom.directSum
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp
          (GradedHom.fst (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier))
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H' ⊗ᴴ[A] A) l)
        𝒦[A](ExtH l ⊗ᴴ[A] (H' ⊗ᴴ[A] A))).comp
          (GradedHom.snd (cliffCompacts H A l).Carrier (cliffCompacts H' A l).Carrier)) p)

/-- `κ` is compatible with direct sums of Hilbert spaces. -/
theorem cliffKappa_blockDiag
    (S : 𝒦[(cliffCoeff A l).Carrier](H ⊗ᴴ[(cliffCoeff A l).Carrier] (cliffCoeff A l).Carrier))
    (S' : 𝒦[(cliffCoeff A l).Carrier](H' ⊗ᴴ[(cliffCoeff A l).Carrier] (cliffCoeff A l).Carrier)) :
    cliffKappa (H.sum H') A l ((InteriorTensor.sumUnitary (scalarHom (cliffCoeff A l).Carrier
        (cliffCoeff A l).Carrier)).symm.toIsometry.embCompacts
        ⟨(S : 𝓛[(cliffCoeff A l).Carrier](
            H ⊗ᴴ[(cliffCoeff A l).Carrier] (cliffCoeff A l).Carrier)).blockDiag
          (S' : 𝓛[(cliffCoeff A l).Carrier](
            H' ⊗ᴴ[(cliffCoeff A l).Carrier] (cliffCoeff A l).Carrier)),
          Adjointable.blockDiag_mem_compacts S.2 S'.2⟩) =
      cliffSumHom H H' A l (cliffKappa H A l S, cliffKappa H' A l S') :=
  GradedSubalgebra.ext ((nondegKappaW_blockDiag (cliffCoeff A l).incl
    (dense_span_cliffCoeff_apply A l) (cliffCoeff_incl_mem_compacts A l)
    (HilbTensor.flipUnitary A (H ⊕[ℂ] H') (ExtH l) A) (HilbTensor.flipUnitary A H (ExtH l) A)
    (HilbTensor.flipUnitary A H' (ExtH l) A) (cliffSumUnitary H H' A l)
    (tensorSumUnitary'_flip (B := A) (F := A)) S S').trans
      (incl_cliffSumHom (cliffKappa H A l S, cliffKappa H' A l S')).symm)

/-- The Clifford bridge is compatible with direct sums of Hilbert spaces (vault
`clifford_family_class_properties_proof`, item 3). -/
theorem cliffBridge_blockDiag (T : 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l))
    (T' : 𝒦[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)) (x : V l) :
    cliffBridge (H.sum H') A l ((InteriorTensor.sumUnitary
        (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))).symm.toIsometry.embCompacts
        ⟨(T : 𝓛[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)).blockDiag
          (T' : 𝓛[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)),
          Adjointable.blockDiag_mem_compacts T.2 T'.2⟩) x =
      cliffSumHom H H' A l (cliffBridge H A l T x, cliffBridge H' A l T' x) :=
  (congrArg (cliffKappa (H.sum H') A l) (famInv_stdUnitary_blockDiag T T' x)).trans
    (cliffKappa_blockDiag _ _)

/-- The class of `U₃⁻¹ (Φ ⊕ Φ') U₃` on `(H ⊕ H') ⊗ B` is `[H ⊗ B, Φ] + [H' ⊗ B, Φ']`. -/
lemma K_mk_sumUnitary {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {H H' : GHilb ℂ} (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B))
    (Φ' : 𝒮 →⋆ᵍ 𝒦[B](H' ⊗ᴴ[B] B)) (Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum H' : GHilb ℂ) ⊗ᴴ[B] B))
    (h : ∀ f, Ψ f = (InteriorTensor.sumUnitary (E := H) (E' := H')
      (scalarHom B B)).symm.toIsometry.embCompacts
        ⟨((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
          ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B)),
          Adjointable.blockDiag_mem_compacts (Φ f).2 (Φ' f).2⟩) :
    K.mk ⟨GHilb.of ((H.sum H' : GHilb ℂ) ⊗ᴴ[B] B), Ψ⟩ =
      K.mk ⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩ + K.mk ⟨GHilb.of (H' ⊗ᴴ[B] B), Φ'⟩ := by
  refine (K.mk_eq_mk.2 (.of_iso ⟨⟨InteriorTensor.sumUnitary (scalarHom B B), fun f e => ?_⟩⟩)).trans
    (K.mk_add_mk _ _).symm
  change ((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
      ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B))
      (InteriorTensor.sumUnitary (scalarHom B B) e) =
    InteriorTensor.sumUnitary (scalarHom B B)
      (((Ψ f : 𝒦[B]((H.sum H' : GHilb ℂ) ⊗ᴴ[B] B)) : 𝓛[B]((H.sum H' : GHilb ℂ) ⊗ᴴ[B] B)) e)
  rw [h, EvenIsometry.embCompacts_unitary_apply, EvenUnitary.apply_symm_apply,
    evenUnitary_symm_symm_apply]

/-- `W P = (P₁ ⊕ P₂) J` for the point unitaries `P : Λ_0 ⊗ F ≅ F`. -/
lemma pointUnitary_tensorSumUnitary' {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {F F₁ F₂ : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    [CompleteSpace F] [GradedHilbertModule B F]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
    [CompleteSpace F₁] [GradedHilbertModule B F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
    [CompleteSpace F₂] [GradedHilbertModule B F₂]
    (W : EvenUnitary B F (F₁ ⊕[B] F₂)) (w : ExtH 0 ⊗ᴴ[B] F) :
    W (pointUnitary B F w) =
      (pointUnitary B F₁).sumMap (pointUnitary B F₂) (tensorSumUnitary' (ExtH 0) W w) :=
  InteriorTensor.eq_of_tmul (scalarHom B F)
    (f := fun w => W (pointUnitary B F w))
    (g := fun w => (pointUnitary B F₁).sumMap (pointUnitary B F₂) (tensorSumUnitary' (ExtH 0) W w))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun lam x => by
      change W (pointUnitary B F (HilbTensor.tmul B lam x)) =
        (pointUnitary B F₁).sumMap (pointUnitary B F₂)
          (tensorSumUnitary' (ExtH 0) W (HilbTensor.tmul B lam x))
      simp only [tensorSumUnitary', EvenUnitary.trans_apply, HilbTensor.moduleUnitary_tmul,
        HilbTensor.sumUnitaryRight_tmul, EvenUnitary.sumMap_apply, pointUnitary_tmul,
        EvenUnitary.map_smul]
      exact HilbertModules.DirectSum.ext (pointUnitary_tmul (A := B) lam (W x).1).symm
        (pointUnitary_tmul (A := B) lam (W x).2).symm) w

end BridgeSum

/-! ### Descent for Hilbert-space cycles (vault `invariants_of_hilbert_space_cycles`) -/

section Descent

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- A separable graded Hilbert space `H` admits an even unitary `H ⊕ ℓ̂² ≅ ℓ̂²`. -/
lemma nonempty_sum_stdHilb_unitary (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
    [TopologicalSpace.SeparableSpace H] :
    Nonempty (EvenUnitary ℂ (H ⊕[ℂ] StdHilb) StdHilb) := by
  have hone : ∀ x : H, x <• (1 : ℂ) = x := fun x =>
    hinner_ext (A := ℂ) fun z => by rw [hinner_smul_op_right, mul_one]
  have hcg : CountablyGenerated ℂ H := by
    refine ⟨TopologicalSpace.denseSeq H, (TopologicalSpace.denseRange_denseSeq H).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨(n, 1), hone _⟩
  exact StandardModule.stabilization_of_countablyGenerated hcg

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- **Descent for Hilbert-space cycles** (vault `invariants_of_hilbert_space_cycles`): an assignment
`J` on graded ⋆-homomorphisms `Φ : 𝒮 → 𝒦_B(H ⊗ B)`, `H` separable, invariant under even unitaries
of `H` and fixed-carrier homotopies, additive for direct sums and with `J(0) = 0`, descends to a
unique group homomorphism `K(B) → Z` with `[H ⊗ B, Φ] ↦ J(Φ)`. -/
theorem hilbCycle_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], (𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) → Z)
    (h1 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H')
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)),
      J H' ((InteriorTensor.unitaryTensor (scalarHom B B) w).toIsometry.embCompacts.comp Φ) =
        J H Φ)
    (h2 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : unitInterval → 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)), (∀ f, Continuous fun s => Φ s f) →
        J H (Φ 0) = J H (Φ 1))
    (h3 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) (Φ' : 𝒮 →⋆ᵍ 𝒦[B](H' ⊗ᴴ[B] B))
      (Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum H' : GHilb ℂ) ⊗ᴴ[B] B)),
      (∀ f, Ψ f = (InteriorTensor.sumUnitary (E := H) (E' := H')
        (scalarHom B B)).symm.toIsometry.embCompacts
          ⟨((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
            ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B)),
            Adjointable.blockDiag_mem_compacts (Φ f).2 (Φ' f).2⟩) →
        J (H.sum H') Ψ = J H Φ + J H' Φ')
    (h0 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 = 0) :
    ∃! Jbar : K B →+ Z, ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)), Jbar (K.mk ⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩) = J H Φ := by
  obtain ⟨U⟩ := nonempty_stdHilbTensorUnitary B
  let S : GHilb ℂ := GHilb.of StdHilb
  obtain ⟨w⟩ : Nonempty (EvenUnitary ℂ (S.sum S) S) := StandardModule.stabilization_standard ℂ
  let R : StandardHom B → Z := fun φ => J S (U.symm.toIsometry.embCompacts.comp φ)
  have hR : ∀ φ φ', StandardEquiv φ φ' → R φ = R φ' := by
    rintro _ _ ⟨χ, rfl, rfl⟩
    exact h2 S (fun s => U.symm.toIsometry.embCompacts.comp (χ.toFun s)) fun f =>
      (gradedHom_continuous U.symm.toIsometry.embCompacts).comp
        (continuous_induced_rng.2 (χ.continuous_apply f))
  have hSS : TopologicalSpace.SeparableSpace (S.sum S) :=
    w.symm.surjective.denseRange.separableSpace w.symm.continuous_coe
  have hS : TopologicalSpace.SeparableSpace S := StdHilb.instSeparableSpace
  have hadd : ∀ φ φ' : StandardHom B,
      R ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')) = R φ + R φ' := by
    intro φ φ'
    let Ψ : 𝒮 →⋆ᵍ 𝒦[B]((S.sum S : GHilb ℂ) ⊗ᴴ[B] B) :=
      (InteriorTensor.sumUnitary (E := S) (E' := S)
        (scalarHom B B)).symm.toIsometry.embCompacts.comp
        ((U.symm.toIsometry.embCompacts.comp φ).directSum (U.symm.toIsometry.embCompacts.comp φ'))
    have hc : ∀ X Y : 𝓛[B](StandardModule B),
        U.symm.conj ((stdSumUnitary U w).conj (X.blockDiag Y)) =
          (InteriorTensor.unitaryTensor (scalarHom B B) w).conj
            ((InteriorTensor.sumUnitary (E := StdHilb) (E' := StdHilb) (scalarHom B B)).symm.conj
              ((U.symm.conj X).blockDiag (U.symm.conj Y))) := fun X Y => by
      rw [stdSumUnitary, EvenUnitary.conj_trans, EvenUnitary.conj_trans,
        EvenUnitary.conj_symm_conj, tensorSumUnitary, EvenUnitary.conj_trans,
        sumMap_conj_blockDiag]
    have e : U.symm.toIsometry.embCompacts.comp
        ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')) =
        (InteriorTensor.unitaryTensor (scalarHom B B) w).toIsometry.embCompacts.comp Ψ :=
      GradedHom.ext fun f => Subtype.ext <|
        ((EvenUnitary.embCompacts_toIsometry _ _).trans
          ((congrArg U.symm.conj (EvenUnitary.embCompacts_toIsometry _ _)).trans
            (hc _ _))).trans
        ((EvenUnitary.embCompacts_toIsometry _ _).trans
          (congrArg (InteriorTensor.unitaryTensor (scalarHom B B) w).conj
            ((EvenUnitary.embCompacts_toIsometry _ _).trans
              (congrArg (InteriorTensor.sumUnitary (E := StdHilb) (E' := StdHilb)
                (scalarHom B B)).symm.conj
                (congrArg₂ Adjointable.blockDiag
                  (EvenUnitary.embCompacts_toIsometry _ _)
                  (EvenUnitary.embCompacts_toIsometry _ _)))))).symm
    have q1 := congrArg (J S) e
    have q2 := @h1 (S.sum S) S hSS hS w Ψ
    have q3 := @h3 S S hS hS hSS (U.symm.toIsometry.embCompacts.comp φ)
      (U.symm.toIsometry.embCompacts.comp φ') Ψ fun _ => rfl
    exact q1.trans (q2.trans q3)
  have hform : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)), K.liftStandardHom R hR (stdSumUnitary U w) hadd
        (K.mk ⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩) = J H Φ := by
    intro H _ Φ
    obtain ⟨u⟩ : Nonempty (EvenUnitary ℂ (H.sum S) S) := nonempty_sum_stdHilb_unitary H
    have hHS : TopologicalSpace.SeparableSpace (H.sum S) :=
      u.symm.surjective.denseRange.separableSpace u.symm.continuous_coe
    let Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum S : GHilb ℂ) ⊗ᴴ[B] B) :=
      (InteriorTensor.sumUnitary (E := H) (E' := S)
        (scalarHom B B)).symm.toIsometry.embCompacts.comp
        (Φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[B](StdHilb ⊗ᴴ[B] B)))
    have hΨ : J (H.sum S) Ψ = J H Φ := by
      rw [@h3 H S _ hS hHS Φ 0 Ψ fun _ => rfl, @h0 S hS, add_zero]
    have hK : K.mk ⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩ =
        K.mk ⟨GHilb.of ((H.sum S : GHilb ℂ) ⊗ᴴ[B] B), Ψ⟩ := by
      rw [K_mk_sumUnitary Φ 0 Ψ fun _ => rfl]
      exact (add_eq_left.2 (K.mk_zeroOn (GHilb.of (StdHilb ⊗ᴴ[B] B)))).symm
    set j := U.toIsometry.comp
      (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry
    have hm : K.mk ⟨GHilb.of ((H.sum S : GHilb ℂ) ⊗ᴴ[B] B), Ψ⟩ =
        K.mk (Cycle.standard (j.embCompacts.comp Ψ)) :=
      (K.mk_embCompacts (G := GHilb.of ((H.sum S : GHilb ℂ) ⊗ᴴ[B] B))
        (G' := GHilb.of (StandardModule B)) j Ψ).symm
    have e : U.symm.toIsometry.comp j =
        (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry :=
      EvenIsometry.ext fun x => U.symm_apply_apply _
    have ht : U.symm.toIsometry.embCompacts.comp (j.embCompacts.comp Ψ) =
        (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry.embCompacts.comp Ψ :=
      GradedHom.ext fun f =>
        (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry j) (Ψ f)).symm.trans
          (congrArg (fun k : EvenIsometry B _ (StdHilb ⊗ᴴ[B] B) => k.embCompacts (Ψ f)) e)
    rw [hK, hm, K.liftStandardHom_mk_standard]
    change J S _ = _
    rw [ht, @h1 (H.sum S) S hHS hS u Ψ, hΨ]
  refine ⟨K.liftStandardHom R hR (stdSumUnitary U w) hadd, hform, fun κ hκ => ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, rfl⟩ := K_exists_mk_stdGHilb x
  exact (hκ S Φ).trans (hform S Φ).symm

end Descent

/-! ### Classes of Clifford families -/

section Class

variable {H : GHilb ℂ} {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] {l : ℕ}

variable (H A l) in
/-- The cycle homomorphism `Θ_H⁻¹ ∘ Θ : 𝒮 → 𝒦_B(H ⊗ B)` of an `l`-family. -/
def cliffFamilyCycleHom (Θ : CliffFamily H A l) :
    𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l) :=
  (cliffBridgeInv H A l).comp Θ

/-- Vault `clifford_family_class` (`l ≥ 1`): the class
`[Θ]_l = [H ⊗ (𝒞_l ⊗̂ A), Θ_H⁻¹ ∘ Θ] ∈ K(𝒞_l ⊗̂ A)` of an `l`-family `Θ` on `H`. -/
def cliffFamilyClass (Θ : CliffFamily H A l) : K (cliffCoeffAlg A l) :=
  K.mk ⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l), cliffFamilyCycleHom H A l Θ⟩

variable (H A) in
/-- The `0`-family homomorphism `θ : 𝒮 → 𝒦_A(H ⊗ A)` of a `0`-family: the value at the point,
transported along the even unitary `Λ_0 ⊗ (H ⊗ A) ≅ H ⊗ A` (`pointUnitary`). -/
def cliffFamilyHom0 (Θ : CliffFamily H A 0) : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A) :=
  (pointUnitary A (H ⊗ᴴ[A] A)).toIsometry.embCompacts.comp
    ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp ((C0.ev _ (0 : V 0)).comp Θ))

/-- Vault `clifford_family_class` (`l = 0`): the class `[Θ]_0 = [H ⊗ A, θ] ∈ K(A)`. -/
def cliffFamilyClass0 (Θ : CliffFamily H A 0) : K A :=
  K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), cliffFamilyHom0 H A Θ⟩

/-- `θ(f) = P (Θ(f)(pt)) P⁻¹` with `P = pointUnitary`. -/
lemma coe_cliffFamilyHom0 (Θ : CliffFamily H A 0) (f : 𝒮) :
    (cliffFamilyHom0 H A Θ f : 𝓛[A](H ⊗ᴴ[A] A)) =
      (pointUnitary A (H ⊗ᴴ[A] A)).conj ((cliffCompacts H A 0).incl (Θ f 0)) :=
  EvenUnitary.embCompacts_toIsometry _ _

variable (H A) in
/-- The `0`-family of a graded ⋆-homomorphism `Φ : 𝒮 → 𝒦_A(H ⊗ A)`: the constant family
`P⁻¹ Φ(f) P` (inverse to `cliffFamilyHom0`, `cliffFamilyHom0_ofHom0`). -/
def cliffFamilyOfHom0 (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) : CliffFamily H A 0 :=
  (C0const (V 0) _).comp ((cliffCompacts H A 0).lift ((ClosedStarIdeal.incl _).comp
    ((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts.comp Φ))
    fun f => mem_cliffCompactsGen_dim_zero.mpr
      ((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts (Φ f)).2)

lemma cliffFamilyHom0_ofHom0 (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    cliffFamilyHom0 H A (cliffFamilyOfHom0 H A Φ) = Φ :=
  GradedHom.ext fun f => evenUnitary_embCompacts_symm _ (Φ f)

end Class

/-! ### Properties of the Clifford bridge (vault `clifford_bridge`, items 4–5 and the final
sentence) -/

section BridgeProperties

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H H' : GHilb ℂ} {m : ℕ}

/-- Vault `clifford_bridge`, item 4 (naturality): for an even unitary `w : H → H'`,
`Θ_{H'}(Ad(w ⊗ 1) T) = Ad(1 ⊗ (w ⊗ 1)) ∘ Θ_H(T)` pointwise. -/
theorem cliffBridge_unitaryTensor (w : EvenUnitary ℂ H H')
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) (x : V m) :
    cliffBridge H' A m ((InteriorTensor.unitaryTensor
        (scalarHom (cliffCoeffAlg A m) (cliffCoeffAlg A m)) w).toIsometry.embCompacts T) x =
      cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) m
        (cliffBridge H A m T x) := by
  have hstd : cliffStdFamily H' A m ((InteriorTensor.unitaryTensor
      (scalarHom (cliffCoeffAlg A m) (cliffCoeffAlg A m)) w).toIsometry.embCompacts T) x =
      (InteriorTensor.unitaryTensor (scalarHom (cliffCoeff A m).Carrier
        (cliffCoeff A m).Carrier) w).toIsometry.embCompacts (cliffStdFamily H A m T x) :=
    DFunLike.congr_fun (famInv_stdUnitary_unitaryTensor w T) x
  refine GradedSubalgebra.ext ((congrArg (fun S => (cliffCompacts H' A m).incl
    (cliffKappa H' A m S)) hstd).trans ((cliffKappaW_unitaryTensor w _).trans
      (incl_cliffConjHom _ _).symm))

/-- Vault `clifford_bridge`, item 5 (multipliers, left): for `X ∈ 𝓑(H)`,
`Θ_H((X ⊗ 1) T)(x) = (1 ⊗̂ (X ⊗ 1)) Θ_H(T)(x)`. (The vault takes `X` homogeneous; both sides are
linear in `X`.) -/
theorem cliffBridge_tensorOne_mul (X : 𝓛[ℂ](H))
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) (x : V m) :
    (cliffCompacts H A m).incl (cliffBridge H A m
        ⟨HilbTensor.tensorOne (cliffCoeffAlg A m) H (cliffCoeffAlg A m) X *
          (T : 𝓛[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)),
          ClosedStarIdeal.mul_mem_left _ T.2⟩ x) =
      HilbTensor.oneTensor A (ExtH m) (H ⊗ᴴ[A] A) (HilbTensor.tensorOne A H A X) *
        (cliffCompacts H A m).incl (cliffBridge H A m T x) := by
  have hstd : cliffStdFamily H A m ⟨HilbTensor.tensorOne (cliffCoeffAlg A m) H (cliffCoeffAlg A m)
      X * (T : 𝓛[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)),
        ClosedStarIdeal.mul_mem_left _ T.2⟩ x =
      ⟨HilbTensor.tensorOne (cliffCoeff A m).Carrier H (cliffCoeff A m).Carrier X *
        (cliffStdFamily H A m T x : 𝓛[(cliffCoeff A m).Carrier](
          H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)),
        ClosedStarIdeal.mul_mem_left _ (cliffStdFamily H A m T x).2⟩ :=
    Subtype.ext (famInv_stdUnitary_tensorOne_mul X T x)
  exact (congrArg (fun S => (cliffCompacts H A m).incl (cliffKappa H A m S)) hstd).trans
    (cliffKappa_tensorOne_mul X _)

/-- Vault `clifford_bridge`, item 5 (multipliers, right):
`Θ_H(T (X ⊗ 1))(x) = Θ_H(T)(x) (1 ⊗̂ (X ⊗ 1))`. -/
theorem cliffBridge_mul_tensorOne (X : 𝓛[ℂ](H))
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) (x : V m) :
    (cliffCompacts H A m).incl (cliffBridge H A m
        ⟨(T : 𝓛[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) *
          HilbTensor.tensorOne (cliffCoeffAlg A m) H (cliffCoeffAlg A m) X,
          ClosedStarIdeal.mul_mem_right T.2 _⟩ x) =
      (cliffCompacts H A m).incl (cliffBridge H A m T x) *
        HilbTensor.oneTensor A (ExtH m) (H ⊗ᴴ[A] A) (HilbTensor.tensorOne A H A X) := by
  have hstd : cliffStdFamily H A m ⟨(T : 𝓛[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m]
      cliffCoeffAlg A m)) * HilbTensor.tensorOne (cliffCoeffAlg A m) H (cliffCoeffAlg A m) X,
        ClosedStarIdeal.mul_mem_right T.2 _⟩ x =
      ⟨(cliffStdFamily H A m T x : 𝓛[(cliffCoeff A m).Carrier](
          H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) *
        HilbTensor.tensorOne (cliffCoeff A m).Carrier H (cliffCoeff A m).Carrier X,
        ClosedStarIdeal.mul_mem_right (cliffStdFamily H A m T x).2 _⟩ :=
    Subtype.ext (famInv_stdUnitary_mul_tensorOne X T x)
  exact (congrArg (fun S => (cliffCompacts H A m).incl (cliffKappa H A m S)) hstd).trans
    (cliffKappa_mul_tensorOne X _)

variable (H A m) in
/-- Vault `clifford_bridge`, final sentence: `Φ ↦ Θ_H ∘ Φ` is a bijection from graded
⋆-homomorphisms `𝒮 → 𝒦_B(H ⊗ B)` onto `m`-families on `H`. -/
theorem cliffBridge_comp_bijective :
    Function.Bijective fun Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m]
      cliffCoeffAlg A m) => ((cliffBridge H A m).comp Φ : CliffFamily H A m) := by
  refine ⟨fun Φ Ψ h => GradedHom.ext fun f => (cliffBridge_bijective H A m).1
    (DFunLike.congr_fun h f), fun Θ => ⟨(cliffBridgeInv H A m).comp Θ,
      GradedHom.ext fun f => cliffBridge_cliffBridgeInv (Θ f)⟩⟩

end BridgeProperties

/-! ### Properties of classes of Clifford families (vault `clifford_family_class_properties`) -/

section ClassProperties

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {H H' : GHilb ℂ} {l : ℕ}

/-- Vault `clifford_family_class`: `[Θ_H ∘ Φ]_l = [H ⊗ B, Φ]`. -/
theorem cliffFamilyClass_cliffBridge_comp
    (Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)) :
    cliffFamilyClass ((cliffBridge H A l).comp Φ) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l), Φ⟩ :=
  congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l), φ⟩ :
    KTheory.Cycle (cliffCoeffAlg A l)))
    (GradedHom.ext fun f => cliffBridgeInv_cliffBridge (Φ f))

/-- Vault `clifford_family_class_properties`, item 1 (unitaries):
`[Ad(1 ⊗ (w ⊗ 1)) ∘ Θ]_l = [Θ]_l`. -/
theorem cliffFamilyClass_conj (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A l) :
    cliffFamilyClass (cliffFamilyConj w Θ) = cliffFamilyClass Θ := by
  set U := InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l)) w
  have key : ∀ f, cliffFamilyCycleHom H' A l (cliffFamilyConj w Θ) f =
      U.toIsometry.embCompacts (cliffFamilyCycleHom H A l Θ f) := fun f =>
    (cliffBridge_bijective H' A l).1 (ZeroAtInftyContinuousMap.ext fun x =>
      (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (cliffFamilyConj w Θ f)) x).trans
        ((congrArg (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) l)
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ f)) x)).symm.trans
          (cliffBridge_unitaryTensor w _ x).symm))
  refine (K.mk_eq_mk.2 (.of_iso ⟨⟨U, fun f e => ?_⟩⟩)).symm
  exact (congrArg (fun K : 𝒦[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l) =>
    (K : 𝓛[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)) (U e)) (key f)).trans
    (EvenIsometry.embCompacts_apply U.toIsometry _ e)

/-- Vault `clifford_family_class_properties`, item 2 (homotopy): if `s ↦ Θ_s(f)` is continuous for
the supremum norm for every `f`, then `[Θ_0]_l = [Θ_1]_l`. -/
theorem cliffFamilyClass_eq_of_homotopy (Θ : unitInterval → CliffFamily H A l)
    (hΘ : ∀ f, Continuous fun s => Θ s f) : cliffFamilyClass (Θ 0) = cliffFamilyClass (Θ 1) :=
  K.mk_eq_mk.2 (Cycle.Equiv.of_homFamily
    (H := GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l))
    ⟨fun s => cliffFamilyCycleHom H A l (Θ s), fun f =>
      continuous_subtype_val.comp ((gradedHom_continuous (cliffBridgeInv H A l)).comp (hΘ f))⟩)

/-- Vault `clifford_family_class_properties`, item 3 (sums): `[Θ ⊕ Θ']_l = [Θ]_l + [Θ']_l`. -/
theorem cliffFamilyClass_sum (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l) :
    cliffFamilyClass (cliffFamilySum Θ Θ') = cliffFamilyClass Θ + cliffFamilyClass Θ' :=
  K_mk_sumUnitary _ _ _ fun f =>
    (cliffBridge_bijective (H.sum H') A l).1 (ZeroAtInftyContinuousMap.ext fun x =>
      (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (cliffFamilySum Θ Θ' f)) x).trans
        ((congrArg₂ (fun a b => cliffSumHom H H' A l (a, b))
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ f)) x).symm
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ' f)) x).symm).trans
          (cliffBridge_blockDiag _ _ x).symm))


/-- Vault `clifford_family_class_properties`, item 3: `[0]_l = 0`. -/
theorem cliffFamilyClass_zero : cliffFamilyClass (0 : CliffFamily H A l) = 0 :=
  (congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l), φ⟩ :
    KTheory.Cycle (cliffCoeffAlg A l)))
    (GradedHom.ext fun _ => map_zero (cliffBridgeInv H A l) :
      cliffFamilyCycleHom H A l 0 = 0)).trans (K.mk_zeroOn _)

variable (A l) in
/-- Vault `clifford_family_class_properties`, item 4 (surjectivity): every element of
`K(𝒞_l ⊗̂ A)` is `[Θ]_l` for an `l`-family `Θ` on `ℓ̂²`. -/
theorem cliffFamilyClass_surjective (x : K (cliffCoeffAlg A l)) :
    ∃ Θ : CliffFamily (GHilb.of StdHilb) A l, cliffFamilyClass Θ = x := by
  obtain ⟨Φ, rfl⟩ := K_exists_mk_stdGHilb x
  exact ⟨(cliffBridge (GHilb.of StdHilb) A l).comp Φ, cliffFamilyClass_cliffBridge_comp Φ⟩

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- Vault `clifford_family_class_properties`, item 5 (descent): an assignment `J` of elements of
an abelian group to `l`-families on separable graded Hilbert spaces, invariant under the moves of
items 1 and 2, additive for direct sums and with `J(0) = 0`, descends to a unique group
homomorphism `K(𝒞_l ⊗̂ A) → Z` with `J̄[Θ]_l = J(Θ)`. -/
theorem cliffFamilyClass_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], CliffFamily H A l → Z)
    (h1 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A l),
      J H' (cliffFamilyConj w Θ) = J H Θ)
    (h2 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : unitInterval → CliffFamily H A l), (∀ f, Continuous fun s => Θ s f) →
        J H (Θ 0) = J H (Θ 1))
    (h3 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Θ : CliffFamily H A l) (Θ' : CliffFamily H' A l),
      J (H.sum H') (cliffFamilySum Θ Θ') = J H Θ + J H' Θ')
    (h0 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 = 0) :
    ∃! Jbar : K (cliffCoeffAlg A l) →+ Z, ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H A l), Jbar (cliffFamilyClass Θ) = J H Θ := by
  have h1' : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H')
      (Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)),
      J H' ((cliffBridge H' A l).comp
        ((InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))
          w).toIsometry.embCompacts.comp Φ)) = J H ((cliffBridge H A l).comp Φ) :=
    fun H H' _ _ w Φ => (congrArg (J H') (GradedHom.ext fun f =>
        ZeroAtInftyContinuousMap.ext fun x => cliffBridge_unitaryTensor w (Φ f) x :
          (cliffBridge H' A l).comp
            ((InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))
              w).toIsometry.embCompacts.comp Φ) =
            cliffFamilyConj w ((cliffBridge H A l).comp Φ))).trans
      (h1 H H' w ((cliffBridge H A l).comp Φ))
  have h2' : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : unitInterval → 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)),
      (∀ f, Continuous fun s => Φ s f) →
        J H ((cliffBridge H A l).comp (Φ 0)) = J H ((cliffBridge H A l).comp (Φ 1)) :=
    fun H _ Φ hΦ => h2 H (fun s => (cliffBridge H A l).comp (Φ s))
      fun f => (gradedHom_continuous (cliffBridge H A l)).comp (hΦ f)
  have h0' : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H],
      J H ((cliffBridge H A l).comp 0) = J H 0 := fun H _ =>
    congrArg (J H) (GradedHom.ext fun _ => map_zero (cliffBridge H A l))
  obtain ⟨Jbar, hJ, huniq⟩ := hilbCycle_descent (B := cliffCoeffAlg A l)
    (fun H _ Φ => J H ((cliffBridge H A l).comp Φ)) h1' h2'
    (fun H H' _ _ _ Φ Φ' Ψ hΨ => (congrArg (J (H.sum H')) (GradedHom.ext fun f =>
        ZeroAtInftyContinuousMap.ext fun x =>
          (congrArg (fun T => cliffBridge (H.sum H') A l T x) (hΨ f)).trans
            (cliffBridge_blockDiag (Φ f) (Φ' f) x) :
          (cliffBridge (H.sum H') A l).comp Ψ =
            cliffFamilySum ((cliffBridge H A l).comp Φ) ((cliffBridge H' A l).comp Φ'))).trans
      (h3 H H' _ _))
    (fun H _ => (h0' H).trans (h0 H))
  refine ⟨Jbar, fun H _ Θ => (hJ H (cliffFamilyCycleHom H A l Θ)).trans
    (congrArg (J H) (GradedHom.ext fun f => cliffBridge_cliffBridgeInv (Θ f))),
    fun κ hκ => huniq κ fun H _ Φ => ?_⟩
  exact (congrArg κ (cliffFamilyClass_cliffBridge_comp Φ)).symm.trans
    (hκ H ((cliffBridge H A l).comp Φ))

/-! #### The case `l = 0` (classes in `K(A)`) -/

/-- Vault `clifford_family_class_properties`, item 1, for `l = 0`. -/
theorem cliffFamilyClass0_conj (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A 0) :
    cliffFamilyClass0 (cliffFamilyConj w Θ) = cliffFamilyClass0 Θ := by
  set U := InteriorTensor.unitaryTensor (scalarHom A A) w
  have hPM : ∀ u, pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U u) =
      U (pointUnitary A (H ⊗ᴴ[A] A) u) := fun u =>
    InteriorTensor.eq_of_tmul (scalarHom A (H ⊗ᴴ[A] A))
      (f := fun u => pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U u))
      (g := fun u => U (pointUnitary A (H ⊗ᴴ[A] A) u))
      ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      (fun u v => by simp only [EvenUnitary.map_add])
      (fun u v => by simp only [EvenUnitary.map_add])
      (fun ξ x => by
        change pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U
            (HilbTensor.tmul A ξ x)) = U (pointUnitary A (H ⊗ᴴ[A] A) (HilbTensor.tmul A ξ x))
        rw [HilbTensor.moduleUnitary_tmul, pointUnitary_tmul, pointUnitary_tmul,
          EvenUnitary.map_smul]) u
  have key : ∀ f, (cliffFamilyHom0 H' A (cliffFamilyConj w Θ) f : 𝓛[A](H' ⊗ᴴ[A] A)) =
      U.conj (cliffFamilyHom0 H A Θ f : 𝓛[A](H ⊗ᴴ[A] A)) := fun f =>
    (coe_cliffFamilyHom0 _ f).trans ((congrArg (pointUnitary A (H' ⊗ᴴ[A] A)).conj
      (incl_cliffFamilyConj_apply w Θ f 0)).trans
      ((evenUnitary_conj_conj_of_comm _ _ _ _ hPM _).trans
        (congrArg U.conj (coe_cliffFamilyHom0 Θ f).symm)))
  exact (K.mk_eq_mk.2 (.of_iso ⟨⟨U, fun f e =>
    (congrArg (fun T : 𝓛[A](H' ⊗ᴴ[A] A) => T (U e)) (key f)).trans
      (EvenUnitary.conj_apply_apply U _ e)⟩⟩)).symm

/-- Vault `clifford_family_class_properties`, item 2, for `l = 0`. -/
theorem cliffFamilyClass0_eq_of_homotopy (Θ : unitInterval → CliffFamily H A 0)
    (hΘ : ∀ f, Continuous fun s => Θ s f) :
    cliffFamilyClass0 (Θ 0) = cliffFamilyClass0 (Θ 1) :=
  K.mk_eq_mk.2 (Cycle.Equiv.of_homFamily (H := GHilb.of (H ⊗ᴴ[A] A))
    ⟨fun s => cliffFamilyHom0 H A (Θ s), fun f =>
      continuous_subtype_val.comp ((gradedHom_continuous
        ((pointUnitary A (H ⊗ᴴ[A] A)).toIsometry.embCompacts.comp
          ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
            𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp (C0.ev _ (0 : V 0))))).comp (hΘ f))⟩)

/-- Vault `clifford_family_class_properties`, item 3, for `l = 0`. -/
theorem cliffFamilyClass0_sum (Θ : CliffFamily H A 0) (Θ' : CliffFamily H' A 0) :
    cliffFamilyClass0 (cliffFamilySum Θ Θ') = cliffFamilyClass0 Θ + cliffFamilyClass0 Θ' := by
  have hU : ∀ B : 𝓛[A]((ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ⊕[A] (ExtH 0 ⊗ᴴ[A] (H' ⊗ᴴ[A] A))),
      (pointUnitary A ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A)).conj
          ((cliffSumUnitary H H' A 0).symm.conj B) =
        (InteriorTensor.sumUnitary (E := H) (E' := H') (scalarHom A A)).symm.conj
          (((pointUnitary A (H ⊗ᴴ[A] A)).sumMap (pointUnitary A (H' ⊗ᴴ[A] A))).conj B) :=
        fun B => by
    rw [← EvenUnitary.conj_trans, ← EvenUnitary.conj_trans]
    refine congrArg (fun V => EvenUnitary.conj V B) (DFunLike.ext _ _ fun z =>
      (InteriorTensor.sumUnitary (scalarHom A A)).injective ?_)
    simp only [EvenUnitary.trans_apply]
    rw [EvenUnitary.apply_symm_apply, pointUnitary_tensorSumUnitary']
    exact congrArg _ (EvenUnitary.apply_symm_apply (cliffSumUnitary H H' A 0) z)
  have key : ∀ f, cliffFamilyHom0 (H.sum H') A (cliffFamilySum Θ Θ') f =
      (InteriorTensor.sumUnitary (E := H) (E' := H') (scalarHom A A)).symm.toIsometry.embCompacts
        ⟨((cliffFamilyHom0 H A Θ f : 𝒦[A](H ⊗ᴴ[A] A)) : 𝓛[A](H ⊗ᴴ[A] A)).blockDiag
          ((cliffFamilyHom0 H' A Θ' f : 𝒦[A](H' ⊗ᴴ[A] A)) : 𝓛[A](H' ⊗ᴴ[A] A)),
          Adjointable.blockDiag_mem_compacts (cliffFamilyHom0 H A Θ f).2
            (cliffFamilyHom0 H' A Θ' f).2⟩ := fun f => Subtype.ext (by
    refine (coe_cliffFamilyHom0 _ f).trans ?_
    refine ((congrArg _ (incl_cliffFamilySum_apply Θ Θ' f 0)).trans (hU _)).trans ?_
    refine Eq.trans ?_ (EvenUnitary.embCompacts_toIsometry _ _).symm
    refine (congrArg _ (sumMap_conj_blockDiag _ _ _ _)).trans ?_
    exact congrArg _ (congrArg₂ Adjointable.blockDiag (coe_cliffFamilyHom0 Θ f).symm
      (coe_cliffFamilyHom0 Θ' f).symm))
  exact K_mk_sumUnitary _ _ _ key


/-- Vault `clifford_family_class_properties`, item 3, for `l = 0`: `[0]_0 = 0`. -/
theorem cliffFamilyClass0_zero : cliffFamilyClass0 (0 : CliffFamily H A 0) = 0 :=
  (congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[A] A), φ⟩ : KTheory.Cycle A))
    (GradedHom.ext fun _ => map_zero ((pointUnitary A (H ⊗ᴴ[A] A)).toIsometry.embCompacts.comp
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
        𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp (C0.ev _ (0 : V 0)))) :
      cliffFamilyHom0 H A 0 = 0)).trans (K.mk_zeroOn _)

variable (A) in
/-- Vault `clifford_family_class_properties`, item 4, for `l = 0`. -/
theorem cliffFamilyClass0_surjective (x : K A) :
    ∃ Θ : CliffFamily (GHilb.of StdHilb) A 0, cliffFamilyClass0 Θ = x := by
  obtain ⟨Φ, rfl⟩ := K_exists_mk_stdGHilb x
  exact ⟨cliffFamilyOfHom0 _ A Φ, congrArg (fun φ => K.mk (⟨GHilb.of
    ((GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[A] A), φ⟩ : KTheory.Cycle A)) (cliffFamilyHom0_ofHom0 Φ)⟩

/-- `θ` of `Ad(1 ⊗ (w ⊗ 1)) ∘ Θ` is `Ad(w ⊗ 1) ∘ θ`. -/
lemma cliffFamilyHom0_conj (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A 0) (f : 𝒮) :
    cliffFamilyHom0 H' A (cliffFamilyConj w Θ) f =
      (InteriorTensor.unitaryTensor (scalarHom A A) w).toIsometry.embCompacts
        (cliffFamilyHom0 H A Θ f) := by
  set U := InteriorTensor.unitaryTensor (scalarHom A A) w
  have hPM : ∀ u, pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U u) =
      U (pointUnitary A (H ⊗ᴴ[A] A) u) := fun u =>
    InteriorTensor.eq_of_tmul (scalarHom A (H ⊗ᴴ[A] A))
      (f := fun u => pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U u))
      (g := fun u => U (pointUnitary A (H ⊗ᴴ[A] A) u))
      ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
      (fun u v => by simp only [EvenUnitary.map_add])
      (fun u v => by simp only [EvenUnitary.map_add])
      (fun ξ x => by
        change pointUnitary A (H' ⊗ᴴ[A] A) (HilbTensor.moduleUnitary A (ExtH 0) U
            (HilbTensor.tmul A ξ x)) = U (pointUnitary A (H ⊗ᴴ[A] A) (HilbTensor.tmul A ξ x))
        rw [HilbTensor.moduleUnitary_tmul, pointUnitary_tmul, pointUnitary_tmul,
          EvenUnitary.map_smul]) u
  exact Subtype.ext ((coe_cliffFamilyHom0 _ f).trans ((congrArg (pointUnitary A (H' ⊗ᴴ[A] A)).conj
      (incl_cliffFamilyConj_apply w Θ f 0)).trans
      ((evenUnitary_conj_conj_of_comm _ _ _ _ hPM _).trans
        ((congrArg U.conj (coe_cliffFamilyHom0 Θ f).symm).trans
          (EvenUnitary.embCompacts_toIsometry U _).symm))))

/-- `θ` of `Θ ⊕ Θ'` is `U₃⁻¹ (θ ⊕ θ') U₃`. -/
lemma cliffFamilyHom0_sum (Θ : CliffFamily H A 0) (Θ' : CliffFamily H' A 0) (f : 𝒮) :
    cliffFamilyHom0 (H.sum H') A (cliffFamilySum Θ Θ') f =
      (InteriorTensor.sumUnitary (E := H) (E' := H') (scalarHom A A)).symm.toIsometry.embCompacts
        ⟨((cliffFamilyHom0 H A Θ f : 𝒦[A](H ⊗ᴴ[A] A)) : 𝓛[A](H ⊗ᴴ[A] A)).blockDiag
          ((cliffFamilyHom0 H' A Θ' f : 𝒦[A](H' ⊗ᴴ[A] A)) : 𝓛[A](H' ⊗ᴴ[A] A)),
          Adjointable.blockDiag_mem_compacts (cliffFamilyHom0 H A Θ f).2
            (cliffFamilyHom0 H' A Θ' f).2⟩ := by
  have hU : ∀ B : 𝓛[A]((ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ⊕[A] (ExtH 0 ⊗ᴴ[A] (H' ⊗ᴴ[A] A))),
      (pointUnitary A ((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A)).conj
          ((cliffSumUnitary H H' A 0).symm.conj B) =
        (InteriorTensor.sumUnitary (E := H) (E' := H') (scalarHom A A)).symm.conj
          (((pointUnitary A (H ⊗ᴴ[A] A)).sumMap (pointUnitary A (H' ⊗ᴴ[A] A))).conj B) :=
        fun B => by
    rw [← EvenUnitary.conj_trans, ← EvenUnitary.conj_trans]
    refine congrArg (fun V => EvenUnitary.conj V B) (DFunLike.ext _ _ fun z =>
      (InteriorTensor.sumUnitary (scalarHom A A)).injective ?_)
    simp only [EvenUnitary.trans_apply]
    rw [EvenUnitary.apply_symm_apply, pointUnitary_tensorSumUnitary']
    exact congrArg _ (EvenUnitary.apply_symm_apply (cliffSumUnitary H H' A 0) z)
  refine Subtype.ext ?_
  refine (coe_cliffFamilyHom0 _ f).trans ?_
  refine ((congrArg _ (incl_cliffFamilySum_apply Θ Θ' f 0)).trans (hU _)).trans ?_
  refine Eq.trans ?_ (EvenUnitary.embCompacts_toIsometry _ _).symm
  refine (congrArg _ (sumMap_conj_blockDiag _ _ _ _)).trans ?_
  exact congrArg _ (congrArg₂ Adjointable.blockDiag (coe_cliffFamilyHom0 Θ f).symm
    (coe_cliffFamilyHom0 Θ' f).symm)

/-- A `0`-family is determined by `θ`: `cliffFamilyOfHom0 (cliffFamilyHom0 Θ) = Θ`. -/
lemma cliffFamilyOfHom0_hom0 (Θ : CliffFamily H A 0) :
    cliffFamilyOfHom0 H A (cliffFamilyHom0 H A Θ) = Θ :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => GradedSubalgebra.ext <| by
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    change (pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts (cliffFamilyHom0 H A Θ f) =
      ((cliffCompacts H A 0).incl (Θ f 0) : 𝓛[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
    rw [EvenUnitary.embCompacts_toIsometry, coe_cliffFamilyHom0, EvenUnitary.conj_symm_conj]

lemma cliffFamilyOfHom0_unitaryTensor (w : EvenUnitary ℂ H H') (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) :
    cliffFamilyOfHom0 H' A
        ((InteriorTensor.unitaryTensor (scalarHom A A) w).toIsometry.embCompacts.comp Φ) =
      cliffFamilyConj w (cliffFamilyOfHom0 H A Φ) := by
  refine Eq.trans ?_ (cliffFamilyOfHom0_hom0 (cliffFamilyConj w (cliffFamilyOfHom0 H A Φ)))
  refine congrArg (cliffFamilyOfHom0 H' A) (GradedHom.ext fun f => ?_)
  rw [cliffFamilyHom0_conj, cliffFamilyHom0_ofHom0]
  rfl

lemma cliffFamilyOfHom0_blockDiag (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A))
    (Φ' : 𝒮 →⋆ᵍ 𝒦[A](H' ⊗ᴴ[A] A)) (Ψ : 𝒮 →⋆ᵍ 𝒦[A]((H.sum H' : GHilb ℂ) ⊗ᴴ[A] A))
    (hΨ : ∀ f, Ψ f = (InteriorTensor.sumUnitary (E := H) (E' := H')
      (scalarHom A A)).symm.toIsometry.embCompacts
        ⟨((Φ f : 𝒦[A](H ⊗ᴴ[A] A)) : 𝓛[A](H ⊗ᴴ[A] A)).blockDiag
          ((Φ' f : 𝒦[A](H' ⊗ᴴ[A] A)) : 𝓛[A](H' ⊗ᴴ[A] A)),
          Adjointable.blockDiag_mem_compacts (Φ f).2 (Φ' f).2⟩) :
    cliffFamilyOfHom0 (H.sum H') A Ψ =
      cliffFamilySum (cliffFamilyOfHom0 H A Φ) (cliffFamilyOfHom0 H' A Φ') := by
  refine Eq.trans ?_ (cliffFamilyOfHom0_hom0 _)
  refine congrArg (cliffFamilyOfHom0 (H.sum H') A) (GradedHom.ext fun f => ?_)
  refine (hΨ f).trans (Eq.trans ?_ (cliffFamilyHom0_sum _ _ f).symm)
  exact congrArg (fun p : (𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) × (𝒮 →⋆ᵍ 𝒦[A](H' ⊗ᴴ[A] A)) =>
    (InteriorTensor.sumUnitary (E := H) (E' := H') (scalarHom A A)).symm.toIsometry.embCompacts
        ⟨((p.1 f : 𝒦[A](H ⊗ᴴ[A] A)) : 𝓛[A](H ⊗ᴴ[A] A)).blockDiag
          ((p.2 f : 𝒦[A](H' ⊗ᴴ[A] A)) : 𝓛[A](H' ⊗ᴴ[A] A)),
          Adjointable.blockDiag_mem_compacts (p.1 f).2 (p.2 f).2⟩)
    (congrArg₂ Prod.mk (cliffFamilyHom0_ofHom0 Φ).symm (cliffFamilyHom0_ofHom0 Φ').symm)

lemma cliffFamilyOfHom0_zero : cliffFamilyOfHom0 H A 0 = 0 :=
  GradedHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => GradedSubalgebra.ext
    ((congrArg Subtype.val
      (map_zero (pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts)).trans
      (map_zero (cliffCompacts H A 0).incl).symm)

lemma continuous_cliffFamilyOfHom0 {Φ : unitInterval → 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)}
    (hΦ : ∀ f, Continuous fun s => Φ s f) (f : 𝒮) :
    Continuous fun s => cliffFamilyOfHom0 H A (Φ s) f := by
  have hG : Continuous fun K : 𝒦[A](H ⊗ᴴ[A] A) =>
      C0const (V 0) (cliffCompacts H A 0).Carrier ((cliffCompacts H A 0).of
        ((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K :
          𝓛[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
        (mem_cliffCompactsGen_dim_zero.mpr
          ((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K).2)) :=
    (gradedHom_continuous (C0const (V 0) (cliffCompacts H A 0).Carrier)).comp
      (GradedSubalgebra.continuous_iff.2 (show Continuous fun K : 𝒦[A](H ⊗ᴴ[A] A) =>
        (((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts K :
          𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))) : 𝓛[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))) from
        continuous_subtype_val.comp
          (gradedHom_continuous (pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts)))
  exact hG.comp (hΦ f)

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- Vault `clifford_family_class_properties`, item 5, for `l = 0`. -/
theorem cliffFamilyClass0_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], CliffFamily H A 0 → Z)
    (h1 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H') (Θ : CliffFamily H A 0),
      J H' (cliffFamilyConj w Θ) = J H Θ)
    (h2 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : unitInterval → CliffFamily H A 0), (∀ f, Continuous fun s => Θ s f) →
        J H (Θ 0) = J H (Θ 1))
    (h3 : ∀ (H H' : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Θ : CliffFamily H A 0) (Θ' : CliffFamily H' A 0),
      J (H.sum H') (cliffFamilySum Θ Θ') = J H Θ + J H' Θ')
    (h0 : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 = 0) :
    ∃! Jbar : K A →+ Z, ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H A 0), Jbar (cliffFamilyClass0 Θ) = J H Θ := by
  have hof : ∀ (H : GHilb ℂ) (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)),
      cliffFamilyClass0 (cliffFamilyOfHom0 H A Φ) = K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), Φ⟩ :=
    fun H Φ => congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[A] A), φ⟩ : KTheory.Cycle A))
      (cliffFamilyHom0_ofHom0 Φ)
  obtain ⟨Jbar, hJ, huniq⟩ := hilbCycle_descent (B := A)
    (fun H _ Φ => J H (cliffFamilyOfHom0 H A Φ))
    (fun H H' _ _ w Φ => (congrArg (J H') (cliffFamilyOfHom0_unitaryTensor w Φ)).trans
      (h1 H H' w (cliffFamilyOfHom0 H A Φ)))
    (fun H _ Φ hΦ => h2 H (fun s => cliffFamilyOfHom0 H A (Φ s))
      fun f => continuous_cliffFamilyOfHom0 hΦ f)
    (fun H H' _ _ _ Φ Φ' Ψ hΨ => (congrArg (J (H.sum H'))
        (cliffFamilyOfHom0_blockDiag Φ Φ' Ψ hΨ)).trans (h3 H H' _ _))
    (fun H _ => (congrArg (J H) cliffFamilyOfHom0_zero).trans (h0 H))
  refine ⟨Jbar, fun H _ Θ => (hJ H (cliffFamilyHom0 H A Θ)).trans
    (congrArg (J H) (cliffFamilyOfHom0_hom0 Θ)), fun κ hκ => huniq κ fun H _ Φ => ?_⟩
  exact (congrArg κ (hof H Φ)).symm.trans (hκ H (cliffFamilyOfHom0 H A Φ))

end ClassProperties

/-! ### The orthogonal action on `K_m(A)` (vault `clifford_orthogonal_action_properties`,
items 2–3) and the coefficient maps on classes (vault
`clifford_coefficient_homomorphisms_properties`, items 2–3) -/

section Orthogonal

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {m : ℕ}

/-- Vault `clifford_orthogonal_action_properties`, item 2: `R_g : K(𝒞_m ⊗̂ A) → K(𝒞_m ⊗̂ A)` for
`g ∈ O(m)`, realised as `(ρ_g)_*` (it satisfies `R_g[Θ]_m = [ρ_g Θ]_m`,
`cliffKRho_cliffFamilyClass`, and is unique with this property, `cliffKRho_unique`). -/
def cliffKRho (g : V m ≃ₗᵢ[ℝ] V m) : K (cliffCoeffAlg A m) →+ K (cliffCoeffAlg A m) :=
  K.map (cliffCoeffAlgRho A g)

variable {A}

/-- Vault `clifford_orthogonal_action_properties`, item 2: `R_g R_{g'} = R_{g g'}`. -/
theorem cliffKRho_mul (g g' : V m ≃ₗᵢ[ℝ] V m) :
    (cliffKRho A g).comp (cliffKRho A g') = cliffKRho A (g * g') := by
  rw [cliffKRho, cliffKRho, cliffKRho, cliffCoeffAlgRho_mul, K.map_comp]

/-- Vault `clifford_orthogonal_action_properties`, item 2: `R_1 = id`. -/
theorem cliffKRho_one : cliffKRho A (1 : V m ≃ₗᵢ[ℝ] V m) = AddMonoidHom.id _ := by
  rw [cliffKRho, cliffCoeffAlgRho_one, K.map_id]

/-- Vault `clifford_orthogonal_action_properties`, item 3: for a continuous path `θ ↦ g_θ` in
`O(m)`, `R_{g_0} = R_{g_1}`. -/
theorem cliffKRho_eq_of_path {g : unitInterval → V m ≃ₗᵢ[ℝ] V m}
    (hg : Continuous fun s => (g s : V m →L[ℝ] V m)) : cliffKRho A (g 0) = cliffKRho A (g 1) :=
  K.map_eq_of_homotopic ⟨⟨fun s => cliffCoeffAlgRho A (g s),
    fun f => continuous_cliffRhoFun hg f, rfl, rfl⟩⟩

end Orthogonal

end IndexTheory.Bott
