/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordFamilies

@[expose] public section

/-!
# Naturality of classes of Clifford families in the coefficients

Vault: `statements/clifford_coefficient_homomorphisms_properties.md`, items 2 and 3 (class
identities), with the proof `proofs/clifford_coefficient_homomorphisms_properties_proof.md`, and
`statements/pushforward_of_hilbert_space_cycles.md` (plain versions). The statements were moved
here from `Bott/CliffordFamilies.lean`.

## Main statements

* `K_map_mk_twisted`: vault `pushforward_of_hilbert_space_cycles`,
  `ϑ_*[E, Φ] = [E', j_* ∘ Ad(U) ∘ (Φ ⊗ 1)]`, where `j_* ∘ Ad(U) ∘ (· ⊗ 1) = τ.compacts` for a map
  `τ : E → E'` twisted by `ϑ` (e.g. `ξ ⊗ b ↦ ξ ⊗ ϑ(b)` on `H ⊗ B`, `coeffTwisted`).
* `cliffKRho_cliffFamilyClass` (item 2): `(ρ_g)_*[Θ]_m = [ρ_g Θ]_m`, and `cliffKRho_unique`
  (vault `clifford_orthogonal_action_properties`, item 2, uniqueness of `R_g`).
* `cliffFamilyClass_cliffFamilyHom` (item 3): `(id ⊗ ψ)_*[Θ]_n = [ψ_♯ Θ]_n`, and
  `cliffFamilyClass0_cliffFamilyHom`: `ψ_*[Θ]_0 = [ψ_♯ Θ]_0`.

## Proof structure

Following the vault proof, both items reduce (via `K_map_mk_twisted` and bijectivity of the
Clifford bridge `Θ_H`) to the intertwining relation `Θ'_H ∘ (1 ⊗ ϑ)_* = Fam ∘ Θ_H`
(`K_map_cliffFamilyClass`, `cliffBridge_coeffCompacts`), proved for any coefficient map of the
form `ϑ(b)(y) = φ(b(e y))` in two steps:
* `famInv_coeffCompacts`: `((1 ⊗ ϑ)_* T)_y = (1 ⊗ φ)_*(T_{e y})` for the families
  `T ↦ (T_y)` of `C0.famInv` (checked on rank-one operators with `famInv_θ`);
* `nondegKappa_coeffCompacts`, `nondegKappaW_coeffCompacts`, `cliffKappa_coeffCompacts`:
  naturality of `κ_H(S) = 𝗌 U (S ⊗ 1) U⁻¹ 𝗌⁻¹` (claim (c) of the vault proof), using the rank-one
  formulas (a) `R_{ξ,η}(θ_{x,y}) = θ_{ξ⊗x, η⊗y}` (`creationConj_θ`) and (b)
  `κ(θ_{ξ⊗d, η⊗d'}) = R_{ξ,η}(d d'⋆)` (`nondegKappa_θ_tmul'`).
Item 2 is the instance `φ = ρ_g` (values), `e = g⁻¹`, `τ = Λ(g) ⊗ 1`; item 3 is `φ = id ⊗ ψ`,
`e = id`, `τ = coeffTwisted ψ Λ_n`. The case `l = 0` only needs `K_map_mk_twisted` and the point
identification `pointUnitary` (`coeffCompacts_comp_cliffFamilyHom0`).

## Deviations

* `pushforward_of_hilbert_space_cycles` is stated (`K_map_mk_twisted`) for an arbitrary map
  `τ : E → E'` twisted by `ϑ` (`TwistedIsometry`), not only for `ξ ⊗ b ↦ ξ ⊗ ϑ(b)` on `H ⊗ B`;
  the vault's statement is the instance `τ = coeffTwisted ϑ H`. The rank-one formula is
  `TwistedIsometry.compacts_θ`.
* The untwisted operator `R_{ξ,η}(X) = θ_{ξ,η} ⊗ X` of the vault proof is modelled as
  `θ_ξ X θ_η⋆` with the creation operators `θ_ξ : G → K ⊗ G` (`creationConj`), and only for
  compact `X` (all that is used); the vault's bound `‖R_{ξ,η}(X)‖ ≤ ‖ξ‖‖η‖‖X‖` is then automatic.
* As in `Bott/CliffordFamilies.lean`, item 2 is stated on `K(𝒞_m ⊗̂ A)` for all `m` (including
  `m = 0`), with `R_g := (ρ_g)_*` (`cliffKRho`); the separability hypothesis of the vault is not
  needed for items 2–3 (only for `cliffKRho_unique`, through surjectivity of classes).
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V)

/-! ### Pushforwards of cycles along twisted maps -/

section TwistedGeneric

variable {A A' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable {E₁ E₁' E₂ E₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Aᵐᵒᵖ E₁] [CStarModule Aᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Aᵐᵒᵖ E₂] [CStarModule Aᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule A E₂]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [SMul A'ᵐᵒᵖ E₁'] [CStarModule A'ᵐᵒᵖ E₁']
  [CompleteSpace E₁'] [GradedHilbertModule A' E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [SMul A'ᵐᵒᵖ E₂'] [CStarModule A'ᵐᵒᵖ E₂']
  [CompleteSpace E₂'] [GradedHilbertModule A' E₂']

/-- Naturality of `τ ↦ τ_*` along even isometries: if `τ₂ W = W' τ₁` then
`τ₂_* ∘ W_* = W'_* ∘ τ₁_*`. -/
theorem twistedCompacts_comp_embCompacts {ψ : A →⋆ᵍ A'} (τ₁ : TwistedIsometry E₁ E₁' ψ)
    (τ₂ : TwistedIsometry E₂ E₂' ψ) (W : EvenIsometry A E₁ E₂) (W' : EvenIsometry A' E₁' E₂')
    (h : ∀ x, τ₂ (W x) = W' (τ₁ x)) :
    τ₂.compacts.comp W.embCompacts = W'.embCompacts.comp τ₁.compacts :=
  compacts_hom_ext fun x y => by
    have h1 : W.embCompacts ⟨θ A x y, θ_mem_compacts x y⟩ =
        ⟨θ A (W x) (W y), θ_mem_compacts _ _⟩ := Subtype.ext (EvenIsometry.embCompacts_θ W x y)
    have h2 : W'.embCompacts ⟨θ A' (τ₁ x) (τ₁ y), θ_mem_compacts _ _⟩ =
        ⟨θ A' (W' (τ₁ x)) (W' (τ₁ y)), θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ W' _ _)
    rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, TwistedIsometry.compacts_θ',
      TwistedIsometry.compacts_θ', h2, h, h]

/-- For an even unitary `W`, the twisted map `W` (over `id`) induces conjugation by `W`. -/
theorem unitaryTwisted_compacts (W : EvenUnitary A E₁ E₂) :
    (unitaryTwisted W).compacts = W.toIsometry.embCompacts :=
  compacts_hom_ext fun x y => by
    rw [TwistedIsometry.compacts_θ']
    exact (Subtype.ext (EvenIsometry.embCompacts_θ W.toIsometry x y)).symm

end TwistedGeneric

section PushforwardCycles

variable {B B' : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
variable {E E' : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B' E']

/-- Vault `pushforward_of_hilbert_space_cycles` (generalised to any map `τ : E → E'` twisted by
`ϑ`, e.g. `ξ ⊗ b ↦ ξ ⊗ ϑ(b)`, `coeffTwisted`): `ϑ_*[E, Φ] = [E', j_* ∘ Ad(U) ∘ (Φ ⊗ 1)]`, where
`j_* ∘ Ad(U) ∘ (· ⊗ 1) = τ.compacts` for the pushforward isometry `U = τ.push`. -/
theorem K_map_mk_twisted {ϑ : B →⋆ᵍ B'} (τ : TwistedIsometry E E' ϑ) (Φ : 𝒮 →⋆ᵍ 𝒦[B](E)) :
    K.map ϑ (K.mk ⟨GHilb.of E, Φ⟩) = K.mk ⟨GHilb.of E', τ.compacts.comp Φ⟩ :=
  (K.mk_embCompacts (G := GHilb.of (E ⊗_[leftMulHom.comp ϑ] B')) (G' := GHilb.of E') τ.push
    (pushforwardHom ϑ Φ)).symm

end PushforwardCycles

/-! ### Coefficient changes on `C₀(Y, D)` and the families `T ↦ (T_y)` -/

section FunctionFamilies

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {D D' : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [Grading D] [NonUnitalCStarAlgebra D'] [PartialOrder D'] [StarOrderedRing D'] [Grading D']
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Dᵐᵒᵖ F] [CStarModule Dᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule D F]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- The family `y ↦ θ_{f(y), g(y)}` of rank-one operators, an element of `C₀(Y, 𝒦_D(F))`. -/
def C0θFam (f g : C₀(Y, F)) : C₀(Y, 𝒦[D](F)) :=
  ⟨⟨fun y => ⟨θ D (f y) (g y), θ_mem_compacts _ _⟩,
    (EvenIsometry.continuous_θ f.continuous g.continuous).subtype_mk _⟩,
    C0.tendsto_zero_of_norm_le f ‖g‖ fun y => (EvenIsometry.norm_θ_le (f y) (g y)).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (C0.norm_apply_le g y) (norm_nonneg _))⟩

/-- `θ_{f,g} = M_{y ↦ θ_{f(y), g(y)}}`: the family of a rank-one operator on `C₀(Y, F)`. -/
theorem famInv_θ (f g : C₀(Y, F)) (y : Y) :
    C0.famInv (⟨θ C₀(Y, D) f g, θ_mem_compacts f g⟩ : 𝒦[C₀(Y, D)](C₀(Y, F))) y =
      ⟨θ D (f y) (g y), θ_mem_compacts _ _⟩ := by
  have h : C0.famHom (C0θFam f g) = ⟨θ C₀(Y, D) f g, θ_mem_compacts f g⟩ :=
    Subtype.ext (by ext h y; rfl)
  rw [← h, C0.famInv_famHom]
  rfl

omit [T2Space Y] [LocallyCompactSpace Y] in
lemma continuous_C0_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (y : Y) :
    Continuous fun g : C₀(Y, X) => g y :=
  AddMonoidHomClass.continuous_of_bound (C0.evalₗ X y) 1 fun g => by
    rw [one_mul]; exact C0.norm_apply_le g y

/-- `Y_{H}' (1 ⊗ ϑ) = (1 ⊗ φ) Y_H` pointwise, for a coefficient map `ϑ(b)(y) = φ(b(e y))`. -/
theorem stdUnitary_coeffMap_apply (φ : D →⋆ᵍ D') (ϑ : C₀(Y, D) →⋆ᵍ C₀(Y, D')) (e : Y → Y)
    (hϑ : ∀ b y, ϑ b y = φ (b (e y))) (u : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) (y : Y) :
    C0.stdUnitary (A := D') K (coeffMap ϑ K u) y =
      coeffMap φ K (C0.stdUnitary (A := D) K u (e y)) := by
  refine InteriorTensor.eq_of_tmul (scalarHom C₀(Y, D) C₀(Y, D))
    (f := fun u => C0.stdUnitary (A := D') K (coeffMap ϑ K u) y)
    (g := fun u => coeffMap φ K (C0.stdUnitary (A := D) K u (e y)))
    ((continuous_C0_eval y).comp ((C0.stdUnitary K).continuous_coe.comp
      (coeffMap ϑ K).continuous))
    ((coeffMap φ K).continuous.comp ((continuous_C0_eval (e y)).comp
      (C0.stdUnitary K).continuous_coe))
    (fun u v => by simp only [map_add, EvenUnitary.map_add, _root_.add_apply])
    (fun u v => by simp only [map_add, EvenUnitary.map_add, _root_.add_apply])
    (fun ξ b => ?_) u
  change C0.stdUnitary (A := D') K (coeffMap ϑ K (HilbTensor.tmul C₀(Y, D) ξ b)) y =
    coeffMap φ K (C0.stdUnitary (A := D) K (HilbTensor.tmul C₀(Y, D) ξ b) (e y))
  rw [coeffMap_tmul, C0.stdUnitary_tmul_apply, C0.stdUnitary_tmul_apply, coeffMap_tmul, hϑ]

set_option maxHeartbeats 1000000 in
-- unification through the `C₀(Y, D)`-module structures is slow
/-- Naturality of `T ↦ (T_y)_y` (vault `clifford_coefficient_homomorphisms_properties_proof`,
items 2–3, first step): for a coefficient map `ϑ(b)(y) = φ(b(e y))`,
`((1 ⊗ ϑ)_* T)_y = (1 ⊗ φ)_*(T_{e y})`. -/
theorem famInv_coeffCompacts (φ : D →⋆ᵍ D') (ϑ : C₀(Y, D) →⋆ᵍ C₀(Y, D')) (e : Y → Y)
    (hϑ : ∀ b y, ϑ b y = φ (b (e y))) (T : 𝒦[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) (y : Y) :
    C0.famInv ((C0.stdUnitary (A := D') K).toIsometry.embCompacts (coeffCompacts ϑ K T)) y =
      coeffCompacts φ K
        (C0.famInv ((C0.stdUnitary (A := D) K).toIsometry.embCompacts T) (e y)) := by
  have key := compacts_hom_ext
    (f := (C0.ev _ y).comp (C0.famInv.comp
      ((C0.stdUnitary (A := D') K).toIsometry.embCompacts.comp (coeffCompacts ϑ K))))
    (g := (coeffCompacts φ K).comp ((C0.ev _ (e y)).comp
      (C0.famInv.comp (C0.stdUnitary (A := D) K).toIsometry.embCompacts))) fun u w => by
    have h1 : coeffCompacts ϑ K ⟨θ C₀(Y, D) u w, θ_mem_compacts u w⟩ =
        ⟨θ C₀(Y, D') (coeffMap ϑ K u) (coeffMap ϑ K w), θ_mem_compacts _ _⟩ :=
      Subtype.ext (coeffCompacts_θ ϑ u w)
    have h2 : (C0.stdUnitary (A := D') K).toIsometry.embCompacts
        ⟨θ C₀(Y, D') (coeffMap ϑ K u) (coeffMap ϑ K w), θ_mem_compacts _ _⟩ =
        ⟨θ C₀(Y, D') (C0.stdUnitary (A := D') K (coeffMap ϑ K u))
          (C0.stdUnitary (A := D') K (coeffMap ϑ K w)), θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ _ _ _)
    have h3 : (C0.stdUnitary (A := D) K).toIsometry.embCompacts
        ⟨θ C₀(Y, D) u w, θ_mem_compacts _ _⟩ =
        ⟨θ C₀(Y, D) (C0.stdUnitary (A := D) K u) (C0.stdUnitary (A := D) K w),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ _ _ _)
    have h4 : coeffCompacts φ K ⟨θ D (C0.stdUnitary (A := D) K u (e y))
        (C0.stdUnitary (A := D) K w (e y)), θ_mem_compacts _ _⟩ =
        ⟨θ D' (coeffMap φ K (C0.stdUnitary (A := D) K u (e y)))
          (coeffMap φ K (C0.stdUnitary (A := D) K w (e y))), θ_mem_compacts _ _⟩ :=
      Subtype.ext (coeffCompacts_θ φ _ _)
    simp only [GradedHom.comp_apply, C0.ev_apply]
    rw [h1, h2, h3, famInv_θ, famInv_θ, h4, stdUnitary_coeffMap_apply φ ϑ e hϑ,
      stdUnitary_coeffMap_apply φ ϑ e hϑ]
  exact DFunLike.congr_fun key T

end FunctionFamilies

/-! ### Naturality of `κ : S ↦ U (S ⊗ 1) U⁻¹` in the coefficients -/

section KappaNaturality

variable {A A' D D' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
  [NonUnitalCStarAlgebra D'] [PartialOrder D'] [StarOrderedRing D'] [Grading D']
variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G]
  [CStarModule Aᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule A G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [SMul A'ᵐᵒᵖ G'] [CStarModule A'ᵐᵒᵖ G']
  [CompleteSpace G'] [GradedHilbertModule A' G']
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- Two continuous additive `ℂ`-homogeneous maps out of `𝒦_A(G)` agreeing on rank-one operators
agree. -/
lemma compacts_ext_of_θ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {f g : 𝒦[A](G) → N} (hf : Continuous f) (hg : Continuous g)
    (hfa : ∀ X Y, f (X + Y) = f X + f Y) (hga : ∀ X Y, g (X + Y) = g X + g Y)
    (hfs : ∀ (c : ℂ) X, f (c • X) = c • f X) (hgs : ∀ (c : ℂ) X, g (c • X) = c • g X)
    (h : ∀ x y : G, f ⟨θ A x y, θ_mem_compacts x y⟩ = g ⟨θ A x y, θ_mem_compacts x y⟩)
    (X : 𝒦[A](G)) : f X = g X := by
  let F : 𝒦[A](G) →L[ℂ] N := ⟨⟨⟨f, hfa⟩, hfs⟩, hf⟩
  let F' : 𝒦[A](G) →L[ℂ] N := ⟨⟨⟨g, hga⟩, hgs⟩, hg⟩
  have hFF : F = F' := ContinuousLinearMap.ext_on EvenIsometry.dense_span_θ_compacts (by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact h x y)
  exact DFunLike.congr_fun hFF X

/-- The conjugate `U (θ_{ξ⊗d, η⊗d'} ⊗ 1) U⁻¹` is `θ_ξ ι(d d'⋆) θ_η⋆` for the creation
operators `θ_ξ : G → K ⊗ G` (vault `clifford_coefficient_homomorphisms_properties_proof`, formula
(b) before the flip, with `R_{ξ,η}(X) = θ_ξ X θ_η⋆`). -/
theorem nondegKappa_θ_tmul (ι : D →⋆ᵍ 𝓛[A](G))
    (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
    (hιK : ∀ d, ι d ∈ 𝒦[A](G)) (ξ η : K) (d d' : D) :
    (nondegKappa ι hι hιK K ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'),
        θ_mem_compacts _ _⟩ : 𝓛[A](K ⊗ᴴ[A] G)) =
      (InteriorTensor.creation (scalarHom A G) ξ).comp
        ((ι (d * star d')).comp (InteriorTensor.creation (scalarHom A G) η).adj) := by
  rw [coe_nondegKappa]
  refine (EvenUnitary.conj_eq_iff _).2 fun z => ?_
  refine InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun z => nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι
      (θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d')) z))
    (g := fun z => (InteriorTensor.creation (scalarHom A G) ξ).comp
        ((ι (d * star d')).comp (InteriorTensor.creation (scalarHom A G) η).adj)
          (nondegMulUnitary ι hι K z))
    ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun ζ e g => ?_) z
  change nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι
      (θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'))
        (InteriorTensor.tmul ι (HilbTensor.tmul D ζ e) g)) =
    InteriorTensor.creation (scalarHom A G) ξ (ι (d * star d')
      ((InteriorTensor.creation (scalarHom A G) η).adjoint
        (nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D ζ e) g))))
  rw [InteriorTensor.tensorOne_tmul, θ_apply, HilbTensor.hinner_tmul_tmul,
    InteriorTensor.tmul_smul_op, nondegMulUnitary_tmul_tmul, nondegMulUnitary_tmul_tmul,
    InteriorTensor.creation_adjoint_tmul, InteriorTensor.creation_apply, scalarHom_apply_apply]
  congr 1
  rw [hinner_self_def]
  change ι (d * (_ • (star d' * e))) g = _
  rw [mul_smul_comm, ← mul_assoc, map_smul, map_mul, Adjointable.map_smul]
  rfl

variable (K) in
/-- `R_{ξ,η}(X) = θ_ξ X θ_η⋆` (the untwisted tensor product `θ_{ξ,η} ⊗ X` of vault
`clifford_coefficient_homomorphisms_properties_proof`) as a compact operator on `K ⊗ G`, for
`X ∈ 𝒦_A(G)` and the creation operators `θ_ξ : G → K ⊗ G`. -/
def creationConj (ξ η : K) (X : 𝒦[A](G)) : 𝒦[A](K ⊗ᴴ[A] G) :=
  ⟨(InteriorTensor.creation (scalarHom A G) ξ).comp ((X : 𝓛[A](G)).comp
      (InteriorTensor.creation (scalarHom A G) η).adj),
    (mem_compacts_iff _).2 (comp_mem_compactOperators_left _
      (comp_mem_compactOperators_right X.2 _))⟩

lemma coe_creationConj (ξ η : K) (X : 𝒦[A](G)) :
    (creationConj K ξ η X : 𝓛[A](K ⊗ᴴ[A] G)) =
      (InteriorTensor.creation (scalarHom A G) ξ).comp ((X : 𝓛[A](G)).comp
        (InteriorTensor.creation (scalarHom A G) η).adj) := rfl

/-- `R_{ξ,η}(θ_{x,y}) = θ_{ξ⊗x, η⊗y}` (vault formula (a)). -/
theorem creationConj_θ (ξ η : K) (x y : G) :
    creationConj K ξ η ⟨θ A x y, θ_mem_compacts x y⟩ =
      ⟨θ A (HilbTensor.tmul A ξ x) (HilbTensor.tmul A η y), θ_mem_compacts _ _⟩ :=
  Subtype.ext (by rw [coe_creationConj, θ_comp, comp_θ]; rfl)

lemma creationConj_add (ξ η : K) (X X' : 𝒦[A](G)) :
    creationConj K ξ η (X + X') = creationConj K ξ η X + creationConj K ξ η X' :=
  Subtype.ext (Adjointable.ext fun z => by
    change InteriorTensor.creation (scalarHom A G) ξ (((X : 𝓛[A](G)) + (X' : 𝓛[A](G)))
        ((InteriorTensor.creation (scalarHom A G) η).adj z)) = _
    rw [Adjointable.add_apply, Adjointable.map_add]
    rfl)

lemma creationConj_smul (ξ η : K) (c : ℂ) (X : 𝒦[A](G)) :
    creationConj K ξ η (c • X) = c • creationConj K ξ η X :=
  Subtype.ext (Adjointable.ext fun z => by
    change InteriorTensor.creation (scalarHom A G) ξ ((c • (X : 𝓛[A](G)))
        ((InteriorTensor.creation (scalarHom A G) η).adj z)) = _
    rw [Adjointable.smul_apply, Adjointable.map_smul]
    rfl)

lemma continuous_creationConj (ξ η : K) : Continuous (creationConj (A := A) (G := G) K ξ η) :=
  (((InteriorTensor.creation (scalarHom A G) ξ).continuous_compLeftₗ).comp
    (((InteriorTensor.creation (scalarHom A G) η).adj.continuous_compRightₗ).comp
      continuous_subtype_val)).subtype_mk _

/-- Vault `clifford_coefficient_homomorphisms_properties_proof`, item 3, claim (c) (without the
flip): `(1 ⊗ τ)_*(R_{ξ,η}(X)) = R'_{ξ,η}(τ_*(X))`. -/
theorem tensorLeft_compacts_creationConj {ψ : A →⋆ᵍ A'} (τ : TwistedIsometry G G' ψ) (ξ η : K)
    (X : 𝒦[A](G)) :
    (τ.tensorLeft K).compacts (creationConj K ξ η X) = creationConj K ξ η (τ.compacts X) :=
  compacts_ext_of_θ (f := fun X => (τ.tensorLeft K).compacts (creationConj K ξ η X))
    (g := fun X => creationConj K ξ η (τ.compacts X))
    ((gradedHom_continuous _).comp (continuous_creationConj ξ η))
    ((continuous_creationConj ξ η).comp (gradedHom_continuous _))
    (fun X X' => by simp only [creationConj_add, map_add])
    (fun X X' => by simp only [creationConj_add, map_add])
    (fun c X => by simp only [creationConj_smul, map_smul])
    (fun c X => by simp only [creationConj_smul, map_smul])
    (fun x y => by
      simp only [creationConj_θ, TwistedIsometry.compacts_θ', TwistedIsometry.tensorLeft_tmul])
    X

/-- `κ(θ_{ξ⊗d, η⊗d'}) = R_{ξ,η}(ι(d d'⋆))` (vault formula (b), without the flip). -/
theorem nondegKappa_θ_tmul' (ι : D →⋆ᵍ 𝓛[A](G))
    (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
    (hιK : ∀ d, ι d ∈ 𝒦[A](G)) (ξ η : K) (d d' : D) :
    nondegKappa ι hι hιK K ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'),
        θ_mem_compacts _ _⟩ = creationConj K ξ η ⟨ι (d * star d'), hιK _⟩ :=
  Subtype.ext (nondegKappa_θ_tmul ι hι hιK ξ η d d')

/-- `u ↦ θ_{u,w}` is additive, as compact operators (the anonymous-constructor form of
`KTheory.θK_add_left`, convenient for rewriting). -/
lemma θK_add_left' (u u' w : G) :
    (⟨θ A (u + u') w, θ_mem_compacts _ _⟩ : 𝒦[A](G)) =
      ⟨θ A u w, θ_mem_compacts _ _⟩ + ⟨θ A u' w, θ_mem_compacts _ _⟩ :=
  Subtype.ext (Adjointable.ext fun z => by
    change (u + u') <• ⟪w, z⟫_[A] = u <• ⟪w, z⟫_[A] + u' <• ⟪w, z⟫_[A]
    exact smul_op_add _ _ _)

/-- `w ↦ θ_{u,w}` is additive, as compact operators (cf. `KTheory.θK_add_right`). -/
lemma θK_add_right' (u w w' : G) :
    (⟨θ A u (w + w'), θ_mem_compacts _ _⟩ : 𝒦[A](G)) =
      ⟨θ A u w, θ_mem_compacts _ _⟩ + ⟨θ A u w', θ_mem_compacts _ _⟩ :=
  Subtype.ext (Adjointable.ext fun z => by
    change u <• ⟪w + w', z⟫_[A] = u <• ⟪w, z⟫_[A] + u <• ⟪w', z⟫_[A]
    rw [hinner_add_left]
    exact smul_op_add_right _ _ _)

/-- Graded ⋆-homomorphisms out of `𝒦_D(K ⊗ D)` are determined by their values on the rank-one
operators `θ_{ξ⊗d, η⊗d'}` of simple tensors. -/
lemma compacts_hom_ext_tmul {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    {f g : 𝒦[D](K ⊗ᴴ[D] D) →⋆ᵍ X}
    (h : ∀ (ξ η : K) (d d' : D),
      f ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'), θ_mem_compacts _ _⟩ =
        g ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'), θ_mem_compacts _ _⟩) :
    f = g := by
  refine compacts_hom_ext fun u w => ?_
  have hcont : ∀ φ : 𝒦[D](K ⊗ᴴ[D] D) →⋆ᵍ X, ∀ w : K ⊗ᴴ[D] D,
      Continuous fun u => φ ⟨θ D u w, θ_mem_compacts u w⟩ := fun φ w =>
    (gradedHom_continuous φ).comp
      ((EvenIsometry.continuous_θ continuous_id continuous_const).subtype_mk _)
  have hcont' : ∀ φ : 𝒦[D](K ⊗ᴴ[D] D) →⋆ᵍ X, ∀ u : K ⊗ᴴ[D] D,
      Continuous fun w => φ ⟨θ D u w, θ_mem_compacts u w⟩ := fun φ u =>
    (gradedHom_continuous φ).comp
      ((EvenIsometry.continuous_θ continuous_const continuous_id).subtype_mk _)
  refine InteriorTensor.eq_of_tmul (scalarHom D D)
    (f := fun u => f ⟨θ D u w, θ_mem_compacts u w⟩)
    (g := fun u => g ⟨θ D u w, θ_mem_compacts u w⟩) (hcont f w) (hcont g w)
    (fun u u' => by rw [θK_add_left', map_add]) (fun u u' => by rw [θK_add_left', map_add])
    (fun ξ d => ?_) u
  refine InteriorTensor.eq_of_tmul (scalarHom D D)
    (f := fun w => f ⟨θ D (HilbTensor.tmul D ξ d) w, θ_mem_compacts _ w⟩)
    (g := fun w => g ⟨θ D (HilbTensor.tmul D ξ d) w, θ_mem_compacts _ w⟩)
    (hcont' f _) (hcont' g _)
    (fun w w' => by rw [θK_add_right', map_add]) (fun w w' => by rw [θK_add_right', map_add])
    (fun η d' => h ξ η d d') w

variable (ι : D →⋆ᵍ 𝓛[A](G))
  (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
  (hιK : ∀ d, ι d ∈ 𝒦[A](G))
  (ι' : D' →⋆ᵍ 𝓛[A'](G'))
  (hι' : Dense (Submodule.span ℂ (Set.range fun p : D' × G' => ι' p.1 p.2) : Set G'))
  (hιK' : ∀ d, ι' d ∈ 𝒦[A'](G'))

/-- Naturality of `κ` in the coefficients (vault
`clifford_coefficient_homomorphisms_properties_proof`, item 3, before the flip): if the twisted
map `τ : G → G'` carries the action `ι` of `D` to the action `ι'` of `D'` along `φ : D → D'`
(`ι'(φ d) = τ_*(ι d)`), then `κ'((1 ⊗ φ)_* S) = (1 ⊗ τ)_*(κ(S))`. -/
theorem nondegKappa_coeffCompacts {ψ : A →⋆ᵍ A'} (τ : TwistedIsometry G G' ψ) (φ : D →⋆ᵍ D')
    (hφ : ∀ d, ι' (φ d) = (τ.compacts ⟨ι d, hιK d⟩ : 𝓛[A'](G'))) :
    (nondegKappa ι' hι' hιK' K).comp (coeffCompacts φ K) =
      (τ.tensorLeft K).compacts.comp (nondegKappa ι hι hιK K) :=
  compacts_hom_ext_tmul fun ξ η d d' => by
    have h1 : coeffCompacts φ K ⟨θ D (HilbTensor.tmul D ξ d) (HilbTensor.tmul D η d'),
        θ_mem_compacts _ _⟩ = ⟨θ D' (HilbTensor.tmul D' ξ (φ d)) (HilbTensor.tmul D' η (φ d')),
          θ_mem_compacts _ _⟩ :=
      Subtype.ext ((coeffCompacts_θ φ _ _).trans (by rw [coeffMap_tmul, coeffMap_tmul]))
    have h2 : τ.compacts ⟨ι (d * star d'), hιK _⟩ = ⟨ι' (φ d * star (φ d')), hιK' _⟩ :=
      Subtype.ext ((hφ (d * star d')).symm.trans (by rw [map_mul, map_star]))
    rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, nondegKappa_θ_tmul', nondegKappa_θ_tmul',
      tensorLeft_compacts_creationConj, h2]

/-- Naturality of `κ_W` in the coefficients: as `nondegKappa_coeffCompacts`, followed by
conjugation with even unitaries `W`, `W'` intertwined by twisted maps `1 ⊗ τ` and `τ₂`. -/
theorem nondegKappaW_coeffCompacts {ψ : A →⋆ᵍ A'} (τ : TwistedIsometry G G' ψ) (φ : D →⋆ᵍ D')
    (hφ : ∀ d, ι' (φ d) = (τ.compacts ⟨ι d, hιK d⟩ : 𝓛[A'](G')))
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
    [CStarModule Aᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule A E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
    [CompleteSpace E'] [GradedHilbertModule A' E']
    (W : EvenUnitary A (K ⊗ᴴ[A] G) E) (W' : EvenUnitary A' (K ⊗ᴴ[A'] G') E')
    (τ₂ : TwistedIsometry E E' ψ) (hW : ∀ u, τ₂ (W u) = W' (τ.tensorLeft K u))
    (S : 𝒦[D](K ⊗ᴴ[D] D)) :
    nondegKappaW ι' hι' hιK' K W' (coeffCompacts φ K S) =
      τ₂.compacts (nondegKappaW ι hι hιK K W S) := by
  have h := DFunLike.congr_fun (twistedCompacts_comp_embCompacts (τ.tensorLeft K) τ₂
    W.toIsometry W'.toIsometry hW) (nondegKappa ι hι hιK K S)
  have h' := DFunLike.congr_fun (nondegKappa_coeffCompacts ι hι hιK ι' hι' hιK' τ φ hφ) S
  rw [GradedHom.comp_apply, GradedHom.comp_apply] at h h'
  change W'.toIsometry.embCompacts (nondegKappa ι' hι' hιK' K (coeffCompacts φ K S)) =
    τ₂.compacts (W.toIsometry.embCompacts (nondegKappa ι hι hιK K S))
  rw [h, h']

end KappaNaturality

/-! ### The point case `l = 0` -/

section Point

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable (ψ : A →⋆ᵍ A') {H : GHilb ℂ}

/-- `P' (1 ⊗ U_ψ) = U_ψ P` for the identifications `P : Λ_0 ⊗ (H ⊗ A) ≅ H ⊗ A`. -/
lemma pointUnitary_coeffTwisted (x : ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :
    coeffTwisted ψ H ((pointUnitary A (H ⊗ᴴ[A] A)).toIsometry x) =
      (pointUnitary A' (H ⊗ᴴ[A'] A')).toIsometry
        ((coeffTwisted ψ H).tensorLeft (ExtH 0) x) := by
  rw [EvenUnitary.toIsometry_apply, EvenUnitary.toIsometry_apply]
  refine InteriorTensor.eq_of_tmul (scalarHom A (H ⊗ᴴ[A] A))
    (f := fun x => coeffTwisted ψ H (pointUnitary A (H ⊗ᴴ[A] A) x))
    (g := fun x => pointUnitary A' (H ⊗ᴴ[A'] A') ((coeffTwisted ψ H).tensorLeft (ExtH 0) x))
    ((coeffTwisted ψ H).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp ((coeffTwisted ψ H).tensorLeft (ExtH 0)).continuous)
    (fun u v => by rw [EvenUnitary.map_add]; exact map_add (coeffMap ψ H) _ _)
    (fun u v => by
      rw [← EvenUnitary.map_add]
      exact congrArg _ (map_add ((coeffTwisted ψ H).tensorLeft (ExtH 0)).toCLM u v))
    (fun lam y => ?_) x
  change coeffMap ψ H (pointUnitary A (H ⊗ᴴ[A] A) (HilbTensor.tmul A lam y)) =
    pointUnitary A' (H ⊗ᴴ[A'] A') ((coeffTwisted ψ H).tensorLeft (ExtH 0)
      (HilbTensor.tmul A lam y))
  rw [pointUnitary_tmul, TwistedIsometry.tensorLeft_tmul, pointUnitary_tmul, map_smul]
  rfl

/-- `U_ψ (θ ⊗ 1) U_ψ⁻¹` for the `0`-family homomorphism: `(coeffTwisted ψ H)_* ∘ θ = θ'` where
`θ'` is the `0`-family homomorphism of `ψ_♯ Θ`. -/
theorem coeffCompacts_comp_cliffFamilyHom0 (Θ : CliffFamily H A 0) :
    (coeffTwisted ψ H).compacts.comp (cliffFamilyHom0 H A Θ) =
      cliffFamilyHom0 H A' (cliffFamilyHom ψ Θ) :=
  GradedHom.ext fun f => DFunLike.congr_fun (twistedCompacts_comp_embCompacts
    ((coeffTwisted ψ H).tensorLeft (ExtH 0)) (coeffTwisted ψ H)
    (pointUnitary A (H ⊗ᴴ[A] A)).toIsometry (pointUnitary A' (H ⊗ᴴ[A'] A')).toIsometry
    (pointUnitary_coeffTwisted ψ))
    (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (Θ f 0))

end Point

/-! ### The Clifford bridge and coefficient changes -/

section CliffBridge

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable {H : GHilb ℂ} {m : ℕ}

/-- Naturality of `κ_H` (vault `clifford_coefficient_homomorphisms_properties_proof`, item 3,
claim (c), and item 2): if a `ψ`-twisted map `τ : Λ_m ⊗ A → Λ_m ⊗ A'` induces
`φ : D_{m,A} → D_{m,A'}` and the twisted map `τ₂` on `Λ_m ⊗ (H ⊗ A)` is the flip of `1_H ⊗ τ`,
then `κ'_H((1 ⊗ φ)_* S) = τ₂_*(κ_H(S))`. -/
theorem cliffKappa_coeffCompacts {ψ : A →⋆ᵍ A'}
    (φ : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier)
    (τ : TwistedIsometry (ExtH m ⊗ᴴ[A] A) (ExtH m ⊗ᴴ[A'] A') ψ)
    (τ₂ : TwistedIsometry (ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')) ψ)
    (hφ : ∀ d, (cliffCoeff A' m).incl (φ d) = (τ.compacts ⟨(cliffCoeff A m).incl d,
      cliffCoeff_incl_mem_compacts A m d⟩ : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')))
    (hW : ∀ u, τ₂ (HilbTensor.flipUnitary A H (ExtH m) A u) =
      HilbTensor.flipUnitary A' H (ExtH m) A' (τ.tensorLeft H u))
    (S : 𝒦[(cliffCoeff A m).Carrier](H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier)) :
    (cliffCompacts H A' m).incl (cliffKappa H A' m (coeffCompacts φ H S)) =
      (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffKappa H A m S)) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) :=
  congrArg Subtype.val (nondegKappaW_coeffCompacts (cliffCoeff A m).incl
    (dense_span_cliffCoeff_apply A m) (cliffCoeff_incl_mem_compacts A m) (cliffCoeff A' m).incl
    (dense_span_cliffCoeff_apply A' m) (cliffCoeff_incl_mem_compacts A' m) τ φ hφ
    (HilbTensor.flipUnitary A H (ExtH m) A) (HilbTensor.flipUnitary A' H (ExtH m) A') τ₂ hW S)

/-- Naturality of the Clifford bridge `Θ_H` in the coefficients (vault
`clifford_coefficient_homomorphisms_properties_proof`, items 2–3): for `ϑ(b)(y) = φ(b(e y))` with
`φ` and `τ`, `τ₂` as in `cliffKappa_coeffCompacts`,
`Θ'_H((1 ⊗ ϑ)_* T)(y) = τ₂_*(Θ_H(T)(e y))`. -/
theorem cliffBridge_coeffCompacts {ψ : A →⋆ᵍ A'}
    (φ : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier)
    (τ : TwistedIsometry (ExtH m ⊗ᴴ[A] A) (ExtH m ⊗ᴴ[A'] A') ψ)
    (τ₂ : TwistedIsometry (ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')) ψ)
    (hφ : ∀ d, (cliffCoeff A' m).incl (φ d) = (τ.compacts ⟨(cliffCoeff A m).incl d,
      cliffCoeff_incl_mem_compacts A m d⟩ : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')))
    (hW : ∀ u, τ₂ (HilbTensor.flipUnitary A H (ExtH m) A u) =
      HilbTensor.flipUnitary A' H (ExtH m) A' (τ.tensorLeft H u))
    (ϑ : cliffCoeffAlg A m →⋆ᵍ cliffCoeffAlg A' m) (e : V m → V m)
    (hϑ : ∀ b y, ϑ b y = φ (b (e y)))
    (T : 𝒦[cliffCoeffAlg A m](H ⊗ᴴ[cliffCoeffAlg A m] cliffCoeffAlg A m)) (y : V m) :
    (cliffCompacts H A' m).incl (cliffBridge H A' m (coeffCompacts ϑ H T) y) =
      (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (cliffBridge H A m T (e y))) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) :=
  (congrArg (fun S => (cliffCompacts H A' m).incl (cliffKappa H A' m S))
    (famInv_coeffCompacts φ ϑ e hϑ T y)).trans (cliffKappa_coeffCompacts φ τ τ₂ hφ hW _)

/-- Classes of Clifford families under a coefficient change (vault
`clifford_coefficient_homomorphisms_properties_proof`, items 2–3, last step): with the data of
`cliffBridge_coeffCompacts` and a map `Fam` of families with `Fam(f)(y) = τ₂_*(f(e y))`,
`ϑ_*[Θ]_m = [Fam ∘ Θ]_m`. -/
theorem K_map_cliffFamilyClass {ψ : A →⋆ᵍ A'}
    (φ : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier)
    (τ : TwistedIsometry (ExtH m ⊗ᴴ[A] A) (ExtH m ⊗ᴴ[A'] A') ψ)
    (τ₂ : TwistedIsometry (ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')) ψ)
    (hφ : ∀ d, (cliffCoeff A' m).incl (φ d) = (τ.compacts ⟨(cliffCoeff A m).incl d,
      cliffCoeff_incl_mem_compacts A m d⟩ : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')))
    (hW : ∀ u, τ₂ (HilbTensor.flipUnitary A H (ExtH m) A u) =
      HilbTensor.flipUnitary A' H (ExtH m) A' (τ.tensorLeft H u))
    (ϑ : cliffCoeffAlg A m →⋆ᵍ cliffCoeffAlg A' m) (e : V m → V m)
    (hϑ : ∀ b y, ϑ b y = φ (b (e y)))
    (Fam : C₀(V m, (cliffCompacts H A m).Carrier) →⋆ᵍ C₀(V m, (cliffCompacts H A' m).Carrier))
    (hFam : ∀ f y, (cliffCompacts H A' m).incl (Fam f y) =
      (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (f (e y))) : 𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))))
    (Θ : CliffFamily H A m) :
    K.map ϑ (cliffFamilyClass Θ) = cliffFamilyClass (Fam.comp Θ) := by
  have key : ∀ f, coeffCompacts ϑ H (cliffBridgeInv H A m (Θ f)) =
      cliffBridgeInv H A' m (Fam (Θ f)) := fun f =>
    (cliffBridge_bijective H A' m).1 (ZeroAtInftyContinuousMap.ext fun y => GradedSubalgebra.ext
      ((cliffBridge_coeffCompacts φ τ τ₂ hφ hW ϑ e hϑ _ y).trans
        ((congrArg (fun F : C₀(V m, (cliffCompacts H A m).Carrier) =>
          (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
            𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (F (e y))) :
            𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')))) (cliffBridge_cliffBridgeInv (Θ f))).trans
          ((hFam (Θ f) y).symm.trans
            (congrArg (fun F : C₀(V m, (cliffCompacts H A' m).Carrier) =>
              (cliffCompacts H A' m).incl (F y))
              (cliffBridge_cliffBridgeInv (Fam (Θ f))).symm)))))
  exact (K_map_mk_twisted (coeffTwisted ϑ H) (cliffFamilyCycleHom H A m Θ)).trans
    (congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A' m] cliffCoeffAlg A' m), φ⟩ :
      KTheory.Cycle (cliffCoeffAlg A' m))) (GradedHom.ext key))

end CliffBridge

/-! ### Item 2: the orthogonal action -/

section Orthogonal

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {m : ℕ}

/-- `(Λ(g) ⊗ 1_{H ⊗ A}) 𝗌 = 𝗌 (1_H ⊗ (Λ(g) ⊗ 1_A))` (vault
`clifford_coefficient_homomorphisms_properties_proof`, rank-one formulas, last sentence). -/
lemma flip_extTensor {H : GHilb ℂ} (g : V m ≃ₗᵢ[ℝ] V m) (u : H ⊗ᴴ[A] (ExtH m ⊗ᴴ[A] A)) :
    unitaryTwisted (extTensor A (H ⊗ᴴ[A] A) g) (HilbTensor.flipUnitary A H (ExtH m) A u) =
      HilbTensor.flipUnitary A H (ExtH m) A
        ((unitaryTwisted (extTensor A A g)).tensorLeft H u) := by
  rw [unitaryTwisted_tensorLeft]
  change extTensor A (H ⊗ᴴ[A] A) g (HilbTensor.flipUnitary A H (ExtH m) A u) =
    HilbTensor.flipUnitary A H (ExtH m) A (HilbTensor.moduleUnitary A H (extTensor A A g) u)
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom A A) (scalarHom A (ExtH m ⊗ᴴ[A] A))
    (f := fun u => extTensor A (H ⊗ᴴ[A] A) g (HilbTensor.flipUnitary A H (ExtH m) A u))
    (g := fun u => HilbTensor.flipUnitary A H (ExtH m) A
      (HilbTensor.moduleUnitary A H (extTensor A A g) u))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [EvenUnitary.map_add]) (fun u v => by simp only [EvenUnitary.map_add])
    (fun ζ lam a => ?_) u
  change extTensor A (H ⊗ᴴ[A] A) g (HilbTensor.flipUnitary A H (ExtH m) A
      (HilbTensor.tmul A ζ (HilbTensor.tmul A lam a))) =
    HilbTensor.flipUnitary A H (ExtH m) A (HilbTensor.moduleUnitary A H (extTensor A A g)
      (HilbTensor.tmul A ζ (HilbTensor.tmul A lam a)))
  rw [HilbTensor.flip_tmul, EvenUnitary.map_add, extTensor_tmul, extTensor_tmul,
    HilbTensor.moduleUnitary_tmul, extTensor_tmul, HilbTensor.flip_tmul,
    EvenUnitary.map_gradingOp]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 2:
`(ρ_g)_*[Θ]_m = [ρ_g Θ]_m` (`= R_g[Θ]_m`). -/
theorem cliffKRho_cliffFamilyClass {H : GHilb ℂ} (g : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) :
    cliffKRho A g (cliffFamilyClass Θ) = cliffFamilyClass (cliffFamilyRho g Θ) :=
  K_map_cliffFamilyClass (ψ := GradedHom.id A) (cliffCoeffRho g)
    (unitaryTwisted (extTensor A A g)) (unitaryTwisted (extTensor A (H ⊗ᴴ[A] A) g))
    (fun d => by rw [unitaryTwisted_compacts, EvenUnitary.embCompacts_toIsometry]; rfl)
    (flip_extTensor g) (cliffCoeffAlgRho A g) g.symm (fun _ _ => rfl)
    (cliffRhoFun A (H ⊗ᴴ[A] A) g)
    (fun f y => (congrArg (cliffCompacts H A m).incl (cliffRhoFun_apply g f y)).trans
      ((incl_cliffRho g (f (g.symm y))).trans
        ((EvenUnitary.embCompacts_toIsometry (extTensor A (H ⊗ᴴ[A] A) g)
          (GradedSubalgebra.infIdealToIdeal _ _ (f (g.symm y)))).symm.trans
          (congrArg Subtype.val (DFunLike.congr_fun
            (unitaryTwisted_compacts (extTensor A (H ⊗ᴴ[A] A) g)) _).symm)))) Θ

/-- Vault `clifford_orthogonal_action_properties`, item 2 (uniqueness): a group homomorphism with
`R[Θ]_m = [ρ_g Θ]_m` for all `m`-families on separable graded Hilbert spaces is `R_g`. -/
theorem cliffKRho_unique (g : V m ≃ₗᵢ[ℝ] V m) (R : K (cliffCoeffAlg A m) →+ K (cliffCoeffAlg A m))
    (hR : ∀ (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H A m),
      R (cliffFamilyClass Θ) = cliffFamilyClass (cliffFamilyRho g Θ)) :
    R = cliffKRho A g := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, rfl⟩ := cliffFamilyClass_surjective A m x
  rw [hR, cliffKRho_cliffFamilyClass]

end Orthogonal

/-! ### Item 3: coefficient homomorphisms -/

section Coefficients

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable (ψ : A →⋆ᵍ A') {H : GHilb ℂ} {n : ℕ}

/-- `U_{ψ,H} 𝗌 = 𝗌 (1_H ⊗ U_ψ)`: the flip intertwines the twisted maps
`λ ⊗ (ξ ⊗ a) ↦ λ ⊗ (ξ ⊗ ψ(a))` and `ξ ⊗ (λ ⊗ a) ↦ ξ ⊗ (λ ⊗ ψ(a))`. -/
lemma flip_coeffTwisted (u : H ⊗ᴴ[A] (ExtH n ⊗ᴴ[A] A)) :
    (coeffTwisted ψ H).tensorLeft (ExtH n) (HilbTensor.flipUnitary A H (ExtH n) A u) =
      HilbTensor.flipUnitary A' H (ExtH n) A' ((coeffTwisted ψ (ExtH n)).tensorLeft H u) := by
  refine InteriorTensor.eq_of_tmul_tmul_right (scalarHom A A) (scalarHom A (ExtH n ⊗ᴴ[A] A))
    (f := fun u => (coeffTwisted ψ H).tensorLeft (ExtH n) (HilbTensor.flipUnitary A H (ExtH n) A u))
    (g := fun u => HilbTensor.flipUnitary A' H (ExtH n) A'
      ((coeffTwisted ψ (ExtH n)).tensorLeft H u))
    (((coeffTwisted ψ H).tensorLeft (ExtH n)).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp ((coeffTwisted ψ (ExtH n)).tensorLeft H).continuous)
    (fun u v => by
      rw [EvenUnitary.map_add]
      exact map_add ((coeffTwisted ψ H).tensorLeft (ExtH n)).toCLM _ _)
    (fun u v => by
      rw [← EvenUnitary.map_add]
      exact congrArg _ (map_add ((coeffTwisted ψ (ExtH n)).tensorLeft H).toCLM u v))
    (fun ζ lam a => ?_) u
  change (coeffTwisted ψ H).tensorLeft (ExtH n) (HilbTensor.flipUnitary A H (ExtH n) A
      (HilbTensor.tmul A ζ (HilbTensor.tmul A lam a))) =
    HilbTensor.flipUnitary A' H (ExtH n) A' ((coeffTwisted ψ (ExtH n)).tensorLeft H
      (HilbTensor.tmul A ζ (HilbTensor.tmul A lam a)))
  rw [HilbTensor.flip_tmul, TwistedIsometry.tensorLeft_tmul, coeffTwisted_apply, coeffMap_tmul,
    HilbTensor.flip_tmul]
  refine (map_add ((coeffTwisted ψ H).tensorLeft (ExtH n)).toCLM _ _).trans ?_
  rw [TwistedIsometry.tensorLeft_tmul, TwistedIsometry.tensorLeft_tmul, coeffTwisted_apply,
    coeffTwisted_apply, coeffMap_tmul, coeffMap_tmul]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 3:
`(id ⊗ ψ)_*[Θ]_n = [ψ_♯ Θ]_n`. -/
theorem cliffFamilyClass_cliffFamilyHom (Θ : CliffFamily H A n) :
    K.map (cliffCoeffAlgHom ψ n) (cliffFamilyClass Θ) = cliffFamilyClass (cliffFamilyHom ψ Θ) :=
  K_map_cliffFamilyClass (cliffCoeffHom ψ n) (coeffTwisted ψ (ExtH n))
    ((coeffTwisted ψ H).tensorLeft (ExtH n)) (fun _ => rfl) (flip_coeffTwisted ψ)
    (cliffCoeffAlgHom ψ n) id (fun _ _ => rfl) (C0.map (cliffCompactsHom ψ H n))
    (fun _ _ => rfl) Θ

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 3, for `n = 0`:
`ψ_*[Θ]_0 = [ψ_♯ Θ]_0`. -/
theorem cliffFamilyClass0_cliffFamilyHom (Θ : CliffFamily H A 0) :
    K.map ψ (cliffFamilyClass0 Θ) = cliffFamilyClass0 (cliffFamilyHom ψ Θ) :=
  (K_map_mk_twisted (coeffTwisted ψ H) (cliffFamilyHom0 H A Θ)).trans
    (congrArg (fun φ => K.mk (⟨GHilb.of (H ⊗ᴴ[A'] A'), φ⟩ : KTheory.Cycle A'))
      (coeffCompacts_comp_cliffFamilyHom0 ψ Θ))

end Coefficients

end IndexTheory.Bott
