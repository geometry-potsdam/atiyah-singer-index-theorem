/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordAlgebra
public import IndexTheory.KTheory.FunctionAlgebrasC0
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

/-!
# Clifford coefficient algebras `C₀(V, D_{V,A})`, Clifford families and their homomorphisms

Vault: `definitions/clifford_coefficient_algebra.md` (items 2–3),
`definitions/clifford_coefficient_homomorphisms.md` (items 1–3, on function algebras),
`statements/clifford_coefficient_homomorphisms_properties.md` (item 1; the family map `ψ_♯` of
item 3 and its functoriality; the operator identity (i) of the proof of item 4),
`definitions/clifford_orthogonal_action.md`, `statements/clifford_orthogonal_action_properties.md`
(item 1; the continuity used in the proof of item 3),
`statements/clifford_commutant_multiplication_unitary.md` (items 1–2). Plain (complex) versions
only. The value-level maps (`cliffRho`, `pointHom`, `cliffCoeffHom`, …) are in
`IndexTheory/Bott/CliffordAlgebra.lean`.

## Main definitions

* `cliffCoeffAlg A m = 𝒞_m ⊗̂ A = C₀(ℝᵐ, D_{m,A})`, `cliffCoeffAlgV A W = C₀(W, D_{W,A})`
  (pointwise grading `C0.instGrading`); `CliffFamily H A m = (𝒮 →⋆ᵍ C₀(ℝᵐ, 𝒦^H_{m,A}))`,
  `CliffFamilyV H A W`.
* Isometries (`ρ_ι`): the generic `cliffFunMap e h g` (`h ↦ ρ_g ∘ h ∘ e`), `cliffRhoFun A F g`
  (`g ∈ O(m)`), and the coordinate form `cliffFunIso A F c c' ι` for `ι : W ≃ W'` with
  coordinates `c : W ≃ ℝⁿ`, `c' : W' ≃ ℝⁿ'`; named instances `cliffCoeffAlgRho A g` (on `𝒞_m ⊗̂ A`),
  `cliffCoeffAlgRhoV A ι` (`W → W'`), `cliffCoeffAlgRhoOfCoord A ι` (`ℝⁿ → W`, as in `bott_map`),
  `cliffCoeffAlgRhoToCoord A ι` (`W → ℝⁿ`, as in `dirac_inverse_map`). Dimension casts:
  `extUnitaryGen`, `extTensorGen`, `cliffRhoGen` (`Λ(g)`, `Λ(g) ⊗ 1`, `ρ_g` for `g : ℝⁿ ≃ ℝⁿ'`).
* `cliffPointHom A = ε_A : A → 𝒞_0 ⊗̂ A` (via `C0const`).
* `cliffCoeffFunHom ψ X n`, `cliffCoeffAlgHom ψ m`, `cliffCoeffAlgHomV ψ W`: `id ⊗ ψ`.
* `TwistedIsometry.tensorLeft K τ`: the `ψ`-twisted map `ξ ⊗ x ↦ ξ ⊗ τ(x)` on `K ⊗ F`;
  `cliffTwistedHom τ m : 𝒦_m(F) → 𝒦_m(F')`, `T ↦ j_*(U (T ⊗ 1) U⁻¹)` for `j = 1 ⊗ τ`;
  `cliffCompactsHom ψ H m = ψ_♯` on `𝒦^H_{m,A}` (with `τ = coeffTwisted ψ H`), the restriction of
  `cliffCompactsPsi ψ H m = Ψ_H` on all compacts of `Λ_m ⊗ (H ⊗ A)`.
* Families: `cliffFamilyRho g Θ = ρ_g Θ`, `cliffFamilyHom ψ Θ = ψ_♯ Θ`.
* `cliffOneTensor A F m : 𝒦_A(F) → 𝒦_m(F)`, `T ↦ 1 ⊗̂ T`.
* `nondegMulUnitary ι hι K : (K ⊗ B) ⊗_ι G ≅ K ⊗ G` for a nondegenerate `ι : B → 𝓛_A(G)`;
  `cliffMulUnitary A m H : (H ⊗ D_{m,A}) ⊗_ι (Λ_m ⊗ A) ≅ H ⊗ (Λ_m ⊗ A)`.

## Main statements

* `incl_cliffFunIso_apply` (value formula of `ρ_ι`), `cliffFunIso_comp`, `cliffFunIso_refl`,
  `cliffFunIso_bijective`; `cliffCoeffAlgRho_one`, `_mul`, `_bijective`; `cliffCoeffAlgRhoV_comp`,
  `_refl`; `cliffCoeffAlgRhoOfCoord_eq_comp`.
* `cliffPointHom_apply_tmul`, `cliffPointHom_bijective` (`ε_A` is a graded ⋆-isomorphism).
* `cliffCoeffFunHom_id`, `_comp`, `cliffCoeffFunHom_comp_cliffFunIso`,
  `cliffCoeffAlgHom_comp_cliffCoeffAlgRho`, `cliffCoeffAlgHomV_comp_cliffCoeffAlgRhoV`.
* `cliffFamilyRho_one`, `cliffFamilyRho_mul`, `incl_cliffFamilyRho_apply`.
* `cliffCompactsHom_apply_tmul`, `incl_cliffCompactsHom`, `cliffCompactsPsi_θ`,
  `cliffCompactsPsi_θ_tmul`, `cliffCompactsHom_id`, `_comp`,
  `cliffCompactsHom_comp_cliffCompactsRho`; `cliffFamilyHom_id`, `_comp`,
  `cliffFamilyHom_cliffFamilyRho`; `tensorLeft_compacts_tensorOne_mul`.
* `oneTensor_mem_cliffCommutant`, `oneTensor_mem_compacts`.
* `dense_span_cliffCoeff_apply` (vault `clifford_commutant_multiplication_unitary`, item 1),
  `cliffMulUnitary_tmul_tmul`, `cliffMulUnitary_unique` (item 2).
* `continuous_cliffRhoFun`, `continuous_cliffFamilyRho`: `p ↦ ρ_{g_p} h` is sup-norm continuous
  for a norm-continuous family `p ↦ g_p` in `O(m)`.

## Deviations

* General spaces `W` (DESIGN decision 4): `Λ_W := Λ_{dim W}`, `D_{W,A} := D_{dim W, A}`
  (`cliffCoeffV`); for an isometry `ι : W ≃ W'`, `Λ(ι) := Λ(c' ∘ ι ∘ c⁻¹)` with the coordinate
  isometries `c`, `c'` (`cliffBasis` for `W`, the identity for `ℝⁿ`). Since `dim W = dim W'` is
  only a propositional equality, `Λ(g)` for `g : ℝⁿ ≃ ℝⁿ'` is defined by matching on a proof of
  `n = n'` (`extUnitaryGen`, `cliffRhoGen`); for `n = n` this is definitionally `extUnitary`,
  `cliffRho`. `ℝᵐ` itself is used with the standard coordinates (not `cliffBasis (ℝᵐ)`), so
  `cliffCoeffAlg A m` and `cliffCoeffAlgV A (ℝᵐ)` are different types, related by
  `cliffCoeffAlgRhoOfCoord` / `cliffCoeffAlgRhoToCoord`.
* `ε_A` lands in `C₀(ℝ⁰, D_{0,A})` (`ℝ⁰ = EuclideanSpace ℝ (Fin 0)`, a point), with `Λ_0` modelled
  as in `CliffordAlgebra` (`pointHom`).
* `ψ_♯` (vault properties, item 3): the vault's `U_{ψ,H}` for `Λ_n ⊗ (H ⊗ A)` "regarded as
  `(Λ_n ⊗ H) ⊗ A`" is realised as the pushforward isometry of the `ψ`-twisted map
  `1 ⊗ (id_H ⊗ ψ) : λ ⊗ (ξ ⊗ a) ↦ λ ⊗ (ξ ⊗ ψ(a))` (`TwistedIsometry.tensorLeft`), which has the
  same values `(λ ⊗ (ξ ⊗ a)) ⊗ c ↦ λ ⊗ (ξ ⊗ ψ(a) c)` and avoids the associativity unitary; as for
  `cliffCoeffHom`, `j_* ∘ Ad(U)` is `EvenIsometry.embCompacts` (no image submodule is formed). It
  is defined for any twisted map `τ : F → F'` (`cliffTwistedHom`). That `ψ_♯Θ` is an `n`-family
  holds by construction (it is `C0.map ψ_♯ ∘ Θ`).
* The multiplication unitary is constructed for an arbitrary nondegenerate graded ⋆-homomorphism
  `ι : B → 𝓛_A(G)` (`nondegMulUnitary`) and then specialised to `ι = D_{m,A} ↪ 𝓛_A(Λ_m ⊗ A)`; for
  a space `W` it is the case `m = dim W` (`cliffCoeffV A W = cliffCoeff A (dim W)`).
* Continuity of `g ↦ ρ_g` is stated for families `p ↦ g_p` continuous as bounded operators on `ℝᵐ`
  (the hypothesis of `Analysis.Exterior.continuous_extMapOp`), over any topological space `P`.

## Deferred (need family classes `[Θ]_l`, the bridge `Θ_H`, or Bott families)

* `clifford_coefficient_homomorphisms_properties`: item 2 (`(ρ_g)_*[Θ] = [ρ_g Θ] = R_g[Θ]`) and
  the class identities of item 3 (`(id ⊗ ψ)_*[Θ]_n = [ψ_♯Θ]_n`, `ψ_*[Θ]_0 = [ψ_♯Θ]_0`) go to
  `CliffordFamilies.lean`; item 4 (Bott families, needs `β^k`) goes to `BottFamily.lean` (its
  operator identity (i) is `tensorLeft_compacts_tensorOne_mul` here; `1 ⊗̂ Θ` is
  `cliffOneTensor`).
* `clifford_orthogonal_action_properties`: item 2 (`R_g` on `K_m(A)`), item 3 (`R_{g_0} = R_{g_1}`;
  its analytic input is `continuous_cliffFamilyRho` here); both to `CliffordFamilies.lean`.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec)

/-! ### Dimension casts -/

section Cast

variable {n n' n'' : ℕ}

/-- An isometry `ℝⁿ ≃ ℝⁿ'` forces `n = n'`. -/
lemma dim_eq_of_iso (g : V n ≃ₗᵢ[ℝ] V n') : n = n' := by
  simpa using g.toLinearEquiv.finrank_eq

/-- `Λ(g)` for an isometry `g : ℝⁿ ≃ ℝⁿ'` (with `h : n = n'`): `extUnitary g` after identifying
`n = n'`. -/
def extUnitaryGen : ∀ {n n' : ℕ}, n = n' → (V n ≃ₗᵢ[ℝ] V n') →
    EvenUnitary ℂ (ExtH n) (ExtH n')
  | _, _, rfl, g => extUnitary g

lemma extUnitaryGen_self (h : n = n) (g : V n ≃ₗᵢ[ℝ] V n) : extUnitaryGen h g = extUnitary g :=
  rfl

/-- `Λ(g) ĉ(v) Λ(g)⁻¹ = ĉ(g v)`. -/
theorem extUnitaryGen_conj_cliffOp (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') (v : V n) :
    (extUnitaryGen h g).conj (cliffOp n v) = cliffOp n' (g v) := by
  subst h
  exact extUnitary_conj_cliffOp g v

lemma extUnitaryGen_trans (h : n = n') (h' : n' = n'') (g : V n ≃ₗᵢ[ℝ] V n')
    (g' : V n' ≃ₗᵢ[ℝ] V n'') (x : ExtH n) :
    extUnitaryGen (h.trans h') (g.trans g') x = extUnitaryGen h' g' (extUnitaryGen h g x) := by
  subst h h'
  exact extUnitary_mul g' g x

lemma extUnitaryGen_refl (h : n = n) (x : ExtH n) :
    extUnitaryGen h (LinearIsometryEquiv.refl ℝ (V n)) x = x :=
  extUnitary_one x

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- The even unitary `Λ(g) ⊗ 1 : Λ_n ⊗ F ≅ Λ_{n'} ⊗ F`. -/
def extTensorGen (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    EvenUnitary A (ExtH n ⊗ᴴ[A] F) (ExtH n' ⊗ᴴ[A] F) :=
  InteriorTensor.unitaryTensor (scalarHom A F) (extUnitaryGen h g)

variable {A F} in
lemma extTensorGen_self (h : n = n) (g : V n ≃ₗᵢ[ℝ] V n) : extTensorGen A F h g = extTensor A F g :=
  rfl

variable {A F} in
@[simp] lemma extTensorGen_tmul (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') (ξ : ExtH n) (x : F) :
    extTensorGen A F h g (HilbTensor.tmul A ξ x) = HilbTensor.tmul A (extUnitaryGen h g ξ) x :=
  InteriorTensor.unitaryTensor_tmul _ _ ξ x

/-- Conjugation by `Λ(g) ⊗ 1` for an isometry `g : ℝⁿ ≃ ℝⁿ'`, as a graded ⋆-homomorphism
`𝒦_n(F) → 𝒦_{n'}(F)` of Clifford commutants (`cliffRho` after identifying `n = n'`). -/
def cliffRhoGen : ∀ {n n' : ℕ}, n = n' → (V n ≃ₗᵢ[ℝ] V n') →
    ((cliffCompactsGen A F n).Carrier →⋆ᵍ (cliffCompactsGen A F n').Carrier)
  | _, _, rfl, g => cliffRho A F g

variable {A F}

lemma cliffRhoGen_self (h : n = n) (g : V n ≃ₗᵢ[ℝ] V n) : cliffRhoGen A F h g = cliffRho A F g :=
  rfl

/-- The value formula: `ρ_g(T) = (Λ(g) ⊗ 1) T (Λ(g) ⊗ 1)⁻¹`. -/
theorem incl_cliffRhoGen (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') (T : (cliffCompactsGen A F n).Carrier) :
    (cliffCompactsGen A F n').incl (cliffRhoGen A F h g T) =
      (extTensorGen A F h g).conj ((cliffCompactsGen A F n).incl T) := by
  subst h
  rfl

theorem cliffRhoGen_trans (h : n = n') (h' : n' = n'') (g : V n ≃ₗᵢ[ℝ] V n')
    (g' : V n' ≃ₗᵢ[ℝ] V n'') :
    cliffRhoGen A F (h.trans h') (g.trans g') =
      (cliffRhoGen A F h' g').comp (cliffRhoGen A F h g) := by
  subst h h'
  exact cliffRho_mul g' g

theorem cliffRhoGen_refl (h : n = n) :
    cliffRhoGen A F h (LinearIsometryEquiv.refl ℝ (V n)) = GradedHom.id _ :=
  cliffRho_one

lemma cliffRhoGen_congr (h : n = n') {g g' : V n ≃ₗᵢ[ℝ] V n'} (hg : g = g') :
    cliffRhoGen A F h g = cliffRhoGen A F h g' := by
  rw [hg]

end Cast

/-! ### Clifford coefficient algebras and Clifford families -/

section Algebras

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Vault `clifford_coefficient_algebra`, item 2: the Clifford coefficient algebra
`𝒞_m ⊗̂ A = C₀(ℝᵐ, D_{m,A})`, with pointwise operations, supremum norm and pointwise grading
(`C0.instGrading`). -/
abbrev cliffCoeffAlg (m : ℕ) := C₀(V m, (cliffCoeff A m).Carrier)

/-- Vault `clifford_coefficient_algebra`, item 2, for a finite-dimensional real inner product space
`W`: `𝒞(W) ⊗̂ A = C₀(W, D_{W,A})` (with `D_{W,A} = cliffCoeffV A W`, DESIGN decision 4). -/
abbrev cliffCoeffAlgV (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :=
  C₀(W, (cliffCoeffV A W).Carrier)

/-- Vault `clifford_coefficient_algebra`, item 3: an `m`-family on `H` (over `A`) is a graded
⋆-homomorphism `Θ : 𝒮 → C₀(ℝᵐ, 𝒦^H_{m,A})`. -/
abbrev CliffFamily (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (m : ℕ) :=
  𝒮 →⋆ᵍ C₀(V m, (cliffCompacts H A m).Carrier)

/-- Vault `clifford_coefficient_algebra`, item 3, for `W`: a `W`-family on `H` is a graded
⋆-homomorphism `Θ : 𝒮 → C₀(W, 𝒦^H_{W,A})`. -/
abbrev CliffFamilyV (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :=
  𝒮 →⋆ᵍ C₀(W, (cliffCompactsV H A W).Carrier)

end Algebras

/-! ### Isometries: `ρ_ι` on function algebras -/

section Isometries

variable {n n' n'' : ℕ}
variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable {X X' X'' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']

/-- The generic map `h ↦ (x' ↦ (Λ(g) ⊗ 1) h(e x') (Λ(g) ⊗ 1)⁻¹)`,
`C₀(X, 𝒦_n(F)) → C₀(X', 𝒦_{n'}(F))`, for a homeomorphism `e : X' ≃ X` and an isometry
`g : ℝⁿ ≃ ℝⁿ'`: postcomposition with `cliffRhoGen` after the pullback along `e`. -/
def cliffFunMap (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    C₀(X, (cliffCompactsGen A F n).Carrier) →⋆ᵍ C₀(X', (cliffCompactsGen A F n').Carrier) :=
  (C0.map (cliffRhoGen A F h g)).comp (C0.pullbackHomeomorph _ e)

variable {A F}

@[simp] lemma cliffFunMap_apply (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n')
    (f : C₀(X, (cliffCompactsGen A F n).Carrier)) (x : X') :
    cliffFunMap A F e h g f x = cliffRhoGen A F h g (f (e x)) := rfl

lemma incl_cliffFunMap_apply (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n')
    (f : C₀(X, (cliffCompactsGen A F n).Carrier)) (x : X') :
    (cliffCompactsGen A F n').incl (cliffFunMap A F e h g f x) =
      (extTensorGen A F h g).conj ((cliffCompactsGen A F n).incl (f (e x))) :=
  incl_cliffRhoGen h g _

theorem cliffFunMap_comp (e : X' ≃ₜ X) (e' : X'' ≃ₜ X') (h : n = n') (h' : n' = n'')
    (g : V n ≃ₗᵢ[ℝ] V n') (g' : V n' ≃ₗᵢ[ℝ] V n'') :
    (cliffFunMap A F e' h' g').comp (cliffFunMap A F e h g) =
      cliffFunMap A F (e'.trans e) (h.trans h') (g.trans g') :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
    rw [GradedHom.comp_apply, cliffFunMap_apply, cliffFunMap_apply, cliffFunMap_apply,
      cliffRhoGen_trans, GradedHom.comp_apply]
    rfl

theorem cliffFunMap_refl (h : n = n) :
    cliffFunMap A F (Homeomorph.refl X) h (LinearIsometryEquiv.refl ℝ (V n)) = GradedHom.id _ :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
    rw [cliffFunMap_apply, cliffRhoGen_refl]
    rfl

lemma cliffFunMap_congr {e e' : X' ≃ₜ X} (he : e = e') (h : n = n') {g g' : V n ≃ₗᵢ[ℝ] V n'}
    (hg : g = g') : cliffFunMap A F e h g = cliffFunMap A F e' h g' := by
  rw [he, hg]

/-- `cliffFunMap` along mutually inverse data is invertible. -/
theorem cliffFunMap_bijective (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    Function.Bijective (cliffFunMap A F e h g) := by
  have h1 : (cliffFunMap A F e.symm h.symm g.symm).comp (cliffFunMap A F e h g) =
      GradedHom.id _ := by
    rw [cliffFunMap_comp, cliffFunMap_congr (Homeomorph.symm_trans_self e) _
      (LinearIsometryEquiv.self_trans_symm g), cliffFunMap_refl]
  have h2 : (cliffFunMap A F e h g).comp (cliffFunMap A F e.symm h.symm g.symm) =
      GradedHom.id _ := by
    rw [cliffFunMap_comp, cliffFunMap_congr (Homeomorph.self_trans_symm e) _
      (LinearIsometryEquiv.symm_trans_self g), cliffFunMap_refl]
  exact ⟨Function.LeftInverse.injective (g := cliffFunMap A F e.symm h.symm g.symm)
      fun f => congrArg (fun φ => φ f) h1,
    Function.RightInverse.surjective (g := cliffFunMap A F e.symm h.symm g.symm)
      fun f => congrArg (fun φ => φ f) h2⟩

variable (A F) in
/-- `ρ_g` on `C₀(ℝᵐ, 𝒦_m(F))` for `g ∈ O(m)`: `h ↦ (x ↦ (Λ(g) ⊗ 1) h(g⁻¹ x) (Λ(g) ⊗ 1)⁻¹)`. -/
abbrev cliffRhoFun {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) :
    C₀(V m, (cliffCompactsGen A F m).Carrier) →⋆ᵍ C₀(V m, (cliffCompactsGen A F m).Carrier) :=
  cliffFunMap A F g.symm.toHomeomorph rfl g

lemma cliffRhoFun_apply {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) (f : C₀(V m, (cliffCompactsGen A F m).Carrier))
    (x : V m) : cliffRhoFun A F g f x = cliffRho A F g (f (g.symm x)) := rfl

theorem cliffRhoFun_one {m : ℕ} : cliffRhoFun A F (1 : V m ≃ₗᵢ[ℝ] V m) = GradedHom.id _ :=
  (cliffFunMap_congr (Homeomorph.ext fun _ => rfl) _ rfl).trans (cliffFunMap_refl _)

theorem cliffRhoFun_mul {m : ℕ} (g g' : V m ≃ₗᵢ[ℝ] V m) :
    cliffRhoFun A F (g * g') = (cliffRhoFun A F g).comp (cliffRhoFun A F g') :=
  ((cliffFunMap_comp g'.symm.toHomeomorph g.symm.toHomeomorph rfl rfl g' g).trans
    (cliffFunMap_congr (Homeomorph.ext fun _ => rfl) _
      (LinearIsometryEquiv.mul_def g g').symm)).symm

/-! #### Coordinate models -/

variable {W W' W'' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W'']
  [InnerProductSpace ℝ W'']

/-- An isometry `ι : W ≃ W'` in the coordinates `c : W ≃ ℝⁿ`, `c' : W' ≃ ℝⁿ'`: `c' ∘ ι ∘ c⁻¹`. -/
def coordIso (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W') : V n ≃ₗᵢ[ℝ] V n' :=
  (c.symm.trans ι).trans c'

@[simp] lemma coordIso_apply (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W')
    (v : V n) : coordIso c c' ι v = c' (ι (c.symm v)) := rfl

lemma coordIso_trans (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (c'' : W'' ≃ₗᵢ[ℝ] V n'')
    (ι : W ≃ₗᵢ[ℝ] W') (ι' : W' ≃ₗᵢ[ℝ] W'') :
    (coordIso c c' ι).trans (coordIso c' c'' ι') = coordIso c c'' (ι.trans ι') :=
  LinearIsometryEquiv.ext fun v => by simp

lemma coordIso_refl (c : W ≃ₗᵢ[ℝ] V n) :
    coordIso c c (LinearIsometryEquiv.refl ℝ W) = LinearIsometryEquiv.refl ℝ (V n) :=
  LinearIsometryEquiv.ext fun v => by simp

variable (A F)

/-- Vault `clifford_coefficient_homomorphisms`, item 1 (generic form, DESIGN decision 4): for a
bijective linear isometry `ι : W → W'` and coordinates `c : W ≃ ℝⁿ`, `c' : W' ≃ ℝⁿ'` (modelling
`Λ_W = Λ_n`, `Λ_{W'} = Λ_{n'}`), `ρ_ι(h)(w') = (Λ(ι) ⊗ 1) h(ι⁻¹ w') (Λ(ι) ⊗ 1)⁻¹` with
`Λ(ι) := Λ(c' ∘ ι ∘ c⁻¹)`, as a graded ⋆-homomorphism `C₀(W, 𝒦_n(F)) → C₀(W', 𝒦_{n'}(F))`. -/
def cliffFunIso (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W') :
    C₀(W, (cliffCompactsGen A F n).Carrier) →⋆ᵍ C₀(W', (cliffCompactsGen A F n').Carrier) :=
  cliffFunMap A F ι.symm.toHomeomorph (dim_eq_of_iso (coordIso c c' ι)) (coordIso c c' ι)

variable {A F}

/-- The value formula of `ρ_ι`. -/
theorem incl_cliffFunIso_apply (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W')
    (f : C₀(W, (cliffCompactsGen A F n).Carrier)) (w : W') :
    (cliffCompactsGen A F n').incl (cliffFunIso A F c c' ι f w) =
      (extTensorGen A F (dim_eq_of_iso (coordIso c c' ι)) (coordIso c c' ι)).conj
        ((cliffCompactsGen A F n).incl (f (ι.symm w))) :=
  incl_cliffRhoGen _ _ _

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_{ι'} ρ_ι = ρ_{ι' ι}`. -/
theorem cliffFunIso_comp (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (c'' : W'' ≃ₗᵢ[ℝ] V n'')
    (ι : W ≃ₗᵢ[ℝ] W') (ι' : W' ≃ₗᵢ[ℝ] W'') :
    (cliffFunIso A F c' c'' ι').comp (cliffFunIso A F c c' ι) =
      cliffFunIso A F c c'' (ι.trans ι') :=
  (cliffFunMap_comp _ _ _ _ _ _).trans
    (cliffFunMap_congr (Homeomorph.ext fun _ => rfl) _ (coordIso_trans c c' c'' ι ι'))

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_{id} = id`. -/
theorem cliffFunIso_refl (c : W ≃ₗᵢ[ℝ] V n) :
    cliffFunIso A F c c (LinearIsometryEquiv.refl ℝ W) = GradedHom.id _ :=
  (cliffFunMap_congr (Homeomorph.ext fun _ => rfl) _ (coordIso_refl c)).trans (cliffFunMap_refl _)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_ι` is a graded
⋆-isomorphism. -/
theorem cliffFunIso_bijective (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W') :
    Function.Bijective (cliffFunIso A F c c' ι) :=
  cliffFunMap_bijective _ _ _

/-! #### The named instances of `ρ_ι` -/

variable (A)

/-- Vault `clifford_coefficient_homomorphisms`, item 1, for `g ∈ O(m)` on `𝒞_m ⊗̂ A`:
`ρ_g(h)(x) = (Λ(g) ⊗ 1) h(g⁻¹ x) (Λ(g) ⊗ 1)⁻¹` (`cliffCoeffAlgRho_apply`). -/
abbrev cliffCoeffAlgRho {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) : cliffCoeffAlg A m →⋆ᵍ cliffCoeffAlg A m :=
  cliffRhoFun A A g

/-- Vault `clifford_coefficient_homomorphisms`, item 1, for a bijective linear isometry
`ι : W → W'`: `ρ_ι : 𝒞(W) ⊗̂ A → 𝒞(W') ⊗̂ A` (coordinates `cliffBasis`). -/
abbrev cliffCoeffAlgRhoV [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] (ι : W ≃ₗᵢ[ℝ] W') :
    cliffCoeffAlgV A W →⋆ᵍ cliffCoeffAlgV A W' :=
  cliffFunIso A A (cliffBasis W).repr (cliffBasis W').repr ι

/-- Vault `clifford_coefficient_homomorphisms`, item 1, for `ι : ℝⁿ → W` (as in vault
`bott_map`): `ρ_ι : 𝒞_n ⊗̂ A → 𝒞(W) ⊗̂ A`. -/
abbrev cliffCoeffAlgRhoOfCoord [FiniteDimensional ℝ W] (ι : V n ≃ₗᵢ[ℝ] W) :
    cliffCoeffAlg A n →⋆ᵍ cliffCoeffAlgV A W :=
  cliffFunIso A A (LinearIsometryEquiv.refl ℝ (V n)) (cliffBasis W).repr ι

/-- Vault `clifford_coefficient_homomorphisms`, item 1, for `ι : W → ℝⁿ` (as in vault
`dirac_inverse_map`): `ρ_ι : 𝒞(W) ⊗̂ A → 𝒞_n ⊗̂ A`. -/
abbrev cliffCoeffAlgRhoToCoord [FiniteDimensional ℝ W] (ι : W ≃ₗᵢ[ℝ] V n) :
    cliffCoeffAlgV A W →⋆ᵍ cliffCoeffAlg A n :=
  cliffFunIso A A (cliffBasis W).repr (LinearIsometryEquiv.refl ℝ (V n)) ι

variable {A}

/-- `ρ_g(h)(x) = ρ_g(h(g⁻¹ x))` with `ρ_g = cliffCoeffRho` on values. -/
lemma cliffCoeffAlgRho_apply {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) (f : cliffCoeffAlg A m) (x : V m) :
    cliffCoeffAlgRho A g f x = cliffCoeffRho (A := A) g (f (g.symm x)) := rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_1 = id`. -/
theorem cliffCoeffAlgRho_one {m : ℕ} :
    cliffCoeffAlgRho A (1 : V m ≃ₗᵢ[ℝ] V m) = GradedHom.id _ :=
  cliffRhoFun_one

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g ρ_{g'} = ρ_{g g'}`. -/
theorem cliffCoeffAlgRho_mul {m : ℕ} (g g' : V m ≃ₗᵢ[ℝ] V m) :
    cliffCoeffAlgRho A (g * g') = (cliffCoeffAlgRho A g).comp (cliffCoeffAlgRho A g') :=
  cliffRhoFun_mul g g'

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g` is a graded
⋆-isomorphism. -/
theorem cliffCoeffAlgRho_bijective {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) :
    Function.Bijective (cliffCoeffAlgRho A g) :=
  cliffFunMap_bijective _ _ _

/-- `ρ_g` on `ℝᵐ` is `ρ_g` of the coordinate model with `c = c' = id`. -/
lemma cliffCoeffAlgRho_eq_cliffFunIso {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) :
    cliffCoeffAlgRho A g = cliffFunIso A A (LinearIsometryEquiv.refl ℝ (V m))
      (LinearIsometryEquiv.refl ℝ (V m)) g :=
  cliffFunMap_congr rfl _ (LinearIsometryEquiv.ext fun _ => rfl)

/-- For `ι ∈ O(W)`, `ρ_ι` acts on values by `cliffRhoV` (vault `clifford_coefficient_homomorphisms`,
item 1, with `V = V'`). -/
lemma cliffCoeffAlgRhoV_apply [FiniteDimensional ℝ W] (ι : W ≃ₗᵢ[ℝ] W) (f : cliffCoeffAlgV A W)
    (w : W) : cliffCoeffAlgRhoV A ι f w = cliffRhoV A A ι (f (ι.symm w)) := rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `W → W' → W''`:
`ρ_{ι'} ρ_ι = ρ_{ι' ι}`. -/
theorem cliffCoeffAlgRhoV_comp [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    [FiniteDimensional ℝ W''] (ι : W ≃ₗᵢ[ℝ] W') (ι' : W' ≃ₗᵢ[ℝ] W'') :
    (cliffCoeffAlgRhoV A ι').comp (cliffCoeffAlgRhoV A ι) = cliffCoeffAlgRhoV A (ι.trans ι') :=
  cliffFunIso_comp _ _ _ _ _

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `W`: `ρ_{id} = id`. -/
theorem cliffCoeffAlgRhoV_refl [FiniteDimensional ℝ W] :
    cliffCoeffAlgRhoV A (LinearIsometryEquiv.refl ℝ W) = GradedHom.id _ :=
  cliffFunIso_refl _

/-- `ρ_{ι⁻¹} ρ_ι = id` for `ι : ℝⁿ → W`. -/
theorem cliffCoeffAlgRhoToCoord_comp_ofCoord [FiniteDimensional ℝ W] (ι : V n ≃ₗᵢ[ℝ] W) :
    (cliffCoeffAlgRhoToCoord A ι.symm).comp (cliffCoeffAlgRhoOfCoord A ι) = GradedHom.id _ := by
  rw [cliffFunIso_comp, LinearIsometryEquiv.self_trans_symm, cliffFunIso_refl]

/-- `ρ_ι ρ_{ι⁻¹} = id` for `ι : ℝⁿ → W`. -/
theorem cliffCoeffAlgRhoOfCoord_comp_toCoord [FiniteDimensional ℝ W] (ι : V n ≃ₗᵢ[ℝ] W) :
    (cliffCoeffAlgRhoOfCoord A ι).comp (cliffCoeffAlgRhoToCoord A ι.symm) = GradedHom.id _ := by
  rw [cliffFunIso_comp, LinearIsometryEquiv.symm_trans_self, cliffFunIso_refl]

/-- Change of the isometry `ℝⁿ → W`: `ρ_{ι'} = ρ_ι ∘ ρ_{ι⁻¹ ι'}` (`ι⁻¹ ι' ∈ O(n)`). -/
theorem cliffCoeffAlgRhoOfCoord_eq_comp [FiniteDimensional ℝ W] (ι ι' : V n ≃ₗᵢ[ℝ] W) :
    cliffCoeffAlgRhoOfCoord A ι' =
      (cliffCoeffAlgRhoOfCoord A ι).comp (cliffCoeffAlgRho A (ι'.trans ι.symm)) := by
  rw [cliffCoeffAlgRho_eq_cliffFunIso, cliffFunIso_comp]
  congr 1
  ext v
  simp

end Isometries

/-! ### The point: `ε_A : A ≅ 𝒞_0 ⊗̂ A` -/

section Point

/-- Constant functions on a compact space, `d ↦ (y ↦ d)`, as a graded ⋆-homomorphism
`D → C₀(Y, D)`. -/
def C0const (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] (D : Type*)
    [NonUnitalCStarAlgebra D] [Grading D] : D →⋆ᵍ C₀(Y, D) where
  toFun d :=
    { toFun := fun _ => d, continuous_toFun := continuous_const, zero_at_infty' := by simp }
  map_smul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_add' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_star' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_grading' _ := ZeroAtInftyContinuousMap.ext fun _ => rfl

@[simp] lemma C0const_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {D : Type*}
    [NonUnitalCStarAlgebra D] [Grading D] (d : D) (y : Y) : C0const Y D d y = d := rfl

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- Vault `clifford_coefficient_homomorphisms`, item 2: `ε_A : A → 𝒞_0 ⊗̂ A = C₀(pt, D_{0,A})`,
`a` ↦ the function whose value is `pointHom A a = ε_A(a)` (the left multiplication `L_a`
transported along `Λ_0 ⊗ A ≅ A`). -/
def cliffPointHom : A →⋆ᵍ cliffCoeffAlg A 0 := (C0const (V 0) _).comp (pointHom A)

variable {A}

@[simp] lemma cliffPointHom_apply (a : A) (x : V 0) : cliffPointHom A a x = pointHom A a := rfl

/-- `ε_A(a)(x)(ξ ⊗ b) = ξ ⊗ a b`. -/
theorem cliffPointHom_apply_tmul (a : A) (x : V 0) (ξ : ExtH 0) (b : A) :
    (cliffCoeff A 0).incl (cliffPointHom A a x) (HilbTensor.tmul A ξ b) =
      HilbTensor.tmul A ξ (a * b) :=
  pointHom_apply_tmul a ξ b

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ε_A` is a graded
⋆-isomorphism `A ≅ 𝒞_0 ⊗̂ A`. -/
theorem cliffPointHom_bijective : Function.Bijective (cliffPointHom A) := by
  refine ⟨fun a b hab => pointHom_bijective.1 (by
    simpa using DFunLike.congr_fun hab (0 : V 0)), fun f => ?_⟩
  obtain ⟨a, ha⟩ := pointHom_bijective.2 (f 0)
  refine ⟨a, ZeroAtInftyContinuousMap.ext fun x => ?_⟩
  rw [cliffPointHom_apply, ha, Subsingleton.elim x 0]

end Point

/-! ### Coefficient homomorphisms `id ⊗ ψ` on function algebras -/

section Coeff

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable (ψ : A →⋆ᵍ A') (χ : A' →⋆ᵍ A'')
variable {n n' : ℕ}

/-- `(id ⊗ ψ) ∘ ρ_g = ρ_g ∘ (id ⊗ ψ)` on values, for an isometry `g : ℝⁿ ≃ ℝⁿ'`. -/
theorem cliffCoeffHom_comp_cliffRhoGen (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    (cliffCoeffHom ψ n').comp (cliffRhoGen A A h g) =
      (cliffRhoGen A' A' h g).comp (cliffCoeffHom ψ n) := by
  subst h
  exact cliffCoeffHom_comp_cliffRho ψ _ g

/-- Vault `clifford_coefficient_homomorphisms`, item 3, and
`clifford_coefficient_homomorphisms_properties`, item 1 (generic form): the coefficient
homomorphism `id ⊗ ψ : C₀(X, D_{n,A}) → C₀(X, D_{n,A'})`, `h ↦ (x ↦ (id ⊗ ψ)(h(x)))`, a graded
⋆-homomorphism. -/
abbrev cliffCoeffFunHom (X : Type*) [TopologicalSpace X] (n : ℕ) :
    C₀(X, (cliffCoeff A n).Carrier) →⋆ᵍ C₀(X, (cliffCoeff A' n).Carrier) :=
  C0.map (cliffCoeffHom ψ n)

/-- Vault `clifford_coefficient_homomorphisms`, item 3: `id ⊗ ψ : 𝒞_m ⊗̂ A → 𝒞_m ⊗̂ A'`. -/
abbrev cliffCoeffAlgHom (m : ℕ) : cliffCoeffAlg A m →⋆ᵍ cliffCoeffAlg A' m :=
  cliffCoeffFunHom ψ (V m) m

/-- Vault `clifford_coefficient_homomorphisms`, item 3: `id ⊗ ψ : 𝒞(W) ⊗̂ A → 𝒞(W) ⊗̂ A'`. -/
abbrev cliffCoeffAlgHomV (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : cliffCoeffAlgV A W →⋆ᵍ cliffCoeffAlgV A' W :=
  cliffCoeffFunHom ψ W (Module.finrank ℝ W)

variable {ψ}

/-- The value formula: `(id ⊗ ψ)(h)(x) = (id ⊗ ψ)(h(x))`. -/
lemma cliffCoeffFunHom_apply {X : Type*} [TopologicalSpace X]
    (f : C₀(X, (cliffCoeff A n).Carrier)) (x : X) :
    cliffCoeffFunHom ψ X n f x = cliffCoeffHom ψ n (f x) := rfl

variable (ψ)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1 (functoriality): `id ⊗ id = id`.
-/
theorem cliffCoeffFunHom_id (X : Type*) [TopologicalSpace X] (n : ℕ) :
    cliffCoeffFunHom (GradedHom.id A) X n = GradedHom.id _ := by
  rw [cliffCoeffFunHom, cliffCoeffHom_id, C0.map_id]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1 (functoriality):
`id ⊗ χψ = (id ⊗ χ)(id ⊗ ψ)`. -/
theorem cliffCoeffFunHom_comp (X : Type*) [TopologicalSpace X] (n : ℕ) :
    cliffCoeffFunHom (χ.comp ψ) X n = (cliffCoeffFunHom χ X n).comp (cliffCoeffFunHom ψ X n) := by
  rw [cliffCoeffFunHom, cliffCoeffHom_comp, C0.map_comp]

/-- `(id ⊗ ψ) ∘ cliffFunMap = cliffFunMap ∘ (id ⊗ ψ)`. -/
theorem cliffCoeffFunHom_comp_cliffFunMap {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    (cliffCoeffFunHom ψ X' n').comp (cliffFunMap A A e h g) =
      (cliffFunMap A' A' e h g).comp (cliffCoeffFunHom ψ X n) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
    DFunLike.congr_fun (cliffCoeffHom_comp_cliffRhoGen ψ h g) (f (e x))

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1:
`(id ⊗ ψ) ∘ ρ_ι = ρ_ι ∘ (id ⊗ ψ)` (generic coordinate form). -/
theorem cliffCoeffFunHom_comp_cliffFunIso {W W' : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (c : W ≃ₗᵢ[ℝ] V n) (c' : W' ≃ₗᵢ[ℝ] V n') (ι : W ≃ₗᵢ[ℝ] W') :
    (cliffCoeffFunHom ψ W' n').comp (cliffFunIso A A c c' ι) =
      (cliffFunIso A' A' c c' ι).comp (cliffCoeffFunHom ψ W n) :=
  cliffCoeffFunHom_comp_cliffFunMap ψ _ _ _

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1:
`(id ⊗ ψ) ∘ ρ_g = ρ_g ∘ (id ⊗ ψ)` on `𝒞_m ⊗̂ A`, `g ∈ O(m)`. -/
theorem cliffCoeffAlgHom_comp_cliffCoeffAlgRho {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCoeffAlgHom ψ m).comp (cliffCoeffAlgRho A g) =
      (cliffCoeffAlgRho A' g).comp (cliffCoeffAlgHom ψ m) :=
  cliffCoeffFunHom_comp_cliffFunMap ψ _ _ _

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1:
`(id ⊗ ψ) ∘ ρ_ι = ρ_ι ∘ (id ⊗ ψ)` on `𝒞(W) ⊗̂ A`. -/
theorem cliffCoeffAlgHomV_comp_cliffCoeffAlgRhoV {W W' : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] (ι : W ≃ₗᵢ[ℝ] W') :
    (cliffCoeffAlgHomV ψ W').comp (cliffCoeffAlgRhoV A ι) =
      (cliffCoeffAlgRhoV A' ι).comp (cliffCoeffAlgHomV ψ W) :=
  cliffCoeffFunHom_comp_cliffFunMap ψ _ _ _

end Coeff

/-! ### Twisted maps on `K ⊗ F` and the family coefficient homomorphism `ψ_♯` -/

section TensorLeft

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable {F F' F'' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A'ᵐᵒᵖ F'] [CStarModule A'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A' F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A''ᵐᵒᵖ F''] [CStarModule A''ᵐᵒᵖ F'']
  [CompleteSpace F''] [GradedHilbertModule A'' F'']
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

namespace TwistedIsometry

variable {ψ : A →⋆ᵍ A'} {χ : A' →⋆ᵍ A''} (τ : TwistedIsometry F F' ψ)

/-- `ξ ⊗ x ↦ ξ ⊗ τ(x)` on the algebraic tensor product `K ⊗ F`. -/
def tensorLeftLinear : K ⊗[ℂ] F →ₗ[ℂ] K ⊗ᴴ[A'] F' :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom A' F')).compl₂ τ.toCLM.toLinearMap)

variable {K}

lemma tensorLeftLinear_tmul (ξ : K) (x : F) :
    τ.tensorLeftLinear K (ξ ⊗ₜ x) = HilbTensor.tmul A' ξ (τ x) := rfl

lemma tensorLeftLinear_hinner (z w : K ⊗[ℂ] F) :
    ⟪τ.tensorLeftLinear K z, τ.tensorLeftLinear K w⟫_[A'] =
      ψ (InteriorTensor.tinner (scalarHom A F) z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left, map_add]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right, map_add]
    | tmul η y =>
      rw [tensorLeftLinear_tmul, tensorLeftLinear_tmul, HilbTensor.hinner_tmul_tmul,
        HilbTensor.tinner_tmul_tmul, map_smul, τ.hinner_map]

lemma tensorLeftLinear_gradingTensor (z : K ⊗[ℂ] F) :
    τ.tensorLeftLinear K (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A') (τ.tensorLeftLinear K z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A') (E := K ⊗ᴴ[A'] F')).map_add _ _).symm
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, tensorLeftLinear_tmul, tensorLeftLinear_tmul,
      HilbTensor.gradingOp_tmul]
    exact congrArg (HilbTensor.tmul A' _) (τ.map_gradingOp' x)

variable (K)

/-- The bounded map `K ⊗ F → K ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ τ(x)`. -/
def tensorLeftMap : K ⊗ᴴ[A] F →L[ℂ] K ⊗ᴴ[A'] F' :=
  InteriorTensor.twistedLift (scalarHom A F) ψ (τ.tensorLeftLinear K) τ.tensorLeftLinear_hinner

variable {K}

@[simp] lemma tensorLeftMap_tmul (ξ : K) (x : F) :
    τ.tensorLeftMap K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A' ξ (τ x) :=
  InteriorTensor.twistedLift_tmul _ _ _ _ ξ x

lemma tensorLeftMap_smul_op (u : K ⊗ᴴ[A] F) (a : A) :
    τ.tensorLeftMap K (u <• a) = τ.tensorLeftMap K u <• ψ a :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ.tensorLeftMap K (u <• a))
    (g := fun u => τ.tensorLeftMap K u <• ψ a)
    ((τ.tensorLeftMap K).continuous.comp (InteriorTensor.continuous_smul_op _ a))
    ((continuous_smul_op (ψ a)).comp (τ.tensorLeftMap K).continuous)
    (fun u v => by simp only [smul_op_add, map_add])
    (fun u v => by simp only [smul_op_add, map_add])
    (fun ξ x => by
      change τ.tensorLeftMap K (HilbTensor.tmul A ξ x <• a) =
        τ.tensorLeftMap K (HilbTensor.tmul A ξ x) <• ψ a
      rw [InteriorTensor.tmul_smul_op, tensorLeftMap_tmul, tensorLeftMap_tmul,
        InteriorTensor.tmul_smul_op, τ.map_smul_op]) u

variable (K)

/-- For a `ψ`-twisted map `τ : F → F'` and a graded Hilbert space `K`, the `ψ`-twisted map
`1 ⊗ τ : K ⊗ F → K ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ τ(x)`. -/
def tensorLeft : TwistedIsometry (K ⊗ᴴ[A] F) (K ⊗ᴴ[A'] F') ψ where
  toCLM := τ.tensorLeftMap K
  hinner_map' := InteriorTensor.hinner_twistedLift _ _ _ _
  map_gradingOp' := InteriorTensor.twistedLift_gradingOp _ _ _ _ τ.tensorLeftLinear_gradingTensor
  map_smul_op' := τ.tensorLeftMap_smul_op

variable {K}

@[simp] lemma tensorLeft_tmul (ξ : K) (x : F) :
    τ.tensorLeft K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A' ξ (τ x) :=
  τ.tensorLeftMap_tmul ξ x

/-- `(1 ⊗ τ)(X ⊗ 1) = (X ⊗ 1)(1 ⊗ τ)` for operators `X` on `K`. -/
lemma tensorLeft_tensorOne (X : 𝓛[ℂ](K)) (u : K ⊗ᴴ[A] F) :
    τ.tensorLeft K (HilbTensor.tensorOne A K F X u) =
      HilbTensor.tensorOne A' K F' X (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F)
    (f := fun u => τ.tensorLeft K (HilbTensor.tensorOne A K F X u))
    (g := fun u => HilbTensor.tensorOne A' K F' X (τ.tensorLeft K u))
    ((τ.tensorLeft K).continuous.comp (HilbTensor.tensorOne A K F X).continuous)
    ((HilbTensor.tensorOne A' K F' X).continuous.comp (τ.tensorLeft K).continuous)
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun ξ x => by
      change τ.tensorLeft K (HilbTensor.tensorOne A K F X (HilbTensor.tmul A ξ x)) =
        HilbTensor.tensorOne A' K F' X (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [HilbTensor.tensorOne_tmul, tensorLeft_tmul, tensorLeft_tmul,
        HilbTensor.tensorOne_tmul]) u

/-- `(1 ⊗ τ)(U ⊗ 1) = (U ⊗ 1)(1 ⊗ τ)` for even unitaries `U` of `K`. -/
lemma tensorLeft_unitaryTensor (U : EvenUnitary ℂ K K) (u : K ⊗ᴴ[A] F) :
    τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U u) =
      InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F)
    (f := fun u => τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U u))
    (g := fun u => InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K u))
    ((τ.tensorLeft K).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (τ.tensorLeft K).continuous)
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun ξ x => by
      change τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U
          (HilbTensor.tmul A ξ x)) =
        InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [InteriorTensor.unitaryTensor_tmul, tensorLeft_tmul, tensorLeft_tmul,
        InteriorTensor.unitaryTensor_tmul]) u

/-- Functoriality: `1 ⊗ (τ' ∘ τ) = (1 ⊗ τ') ∘ (1 ⊗ τ)`. -/
lemma tensorLeft_comp (τ' : TwistedIsometry F' F'' χ) (τ'' : TwistedIsometry F F'' (χ.comp ψ))
    (h : ∀ x, τ'' x = τ' (τ x)) (u : K ⊗ᴴ[A] F) :
    τ''.tensorLeft K u = τ'.tensorLeft K (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ''.tensorLeft K u)
    (g := fun u => τ'.tensorLeft K (τ.tensorLeft K u)) (τ''.tensorLeft K).continuous
    ((τ'.tensorLeft K).continuous.comp (τ.tensorLeft K).continuous) (map_add _)
    (fun u v => by simp only [map_add])
    (fun ξ x => by
      change τ''.tensorLeft K (HilbTensor.tmul A ξ x) =
        τ'.tensorLeft K (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [tensorLeft_tmul, tensorLeft_tmul, tensorLeft_tmul, h]) u

/-- Functoriality: `1 ⊗ id = id`. -/
lemma tensorLeft_id (τ : TwistedIsometry F F (GradedHom.id A)) (h : ∀ x, τ x = x)
    (u : K ⊗ᴴ[A] F) : τ.tensorLeft K u = u :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ.tensorLeft K u) (g := id)
    (τ.tensorLeft K).continuous continuous_id (map_add _) (fun _ _ => rfl)
    (fun ξ x => by
      change τ.tensorLeft K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A ξ x
      rw [tensorLeft_tmul, h]) u

end TwistedIsometry

/-! #### The induced homomorphism of Clifford commutants -/

variable {ψ : A →⋆ᵍ A'} {χ : A' →⋆ᵍ A''}
variable (τ : TwistedIsometry F F' ψ) (m : ℕ)

lemma tensorLeft_compacts_mem (T : (cliffCompactsGen A F m).Carrier) :
    ((τ.tensorLeft (ExtH m)).compacts
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A F m) 𝒦[A](ExtH m ⊗ᴴ[A] F) T) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] F')) ∈ cliffCompactsGen A' F' m := by
  set K := GradedSubalgebra.infIdealToIdeal (cliffCommutant A F m) 𝒦[A](ExtH m ⊗ᴴ[A] F) T
  set τ' := τ.tensorLeft (ExtH m)
  have hT : (K : 𝓛[A](ExtH m ⊗ᴴ[A] F)) ∈ cliffCommutant A F m := T.2.1
  refine ⟨mem_cliffCommutant_iff.mpr fun v => ?_, (τ'.compacts K).2⟩
  have hK : (K : 𝓛[A](ExtH m ⊗ᴴ[A] F)) * cliffTensor A F m v =
      cliffTensor A F m v * ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] F)) : 𝓛[A](ExtH m ⊗ᴴ[A] F)) :=
    mem_cliffCommutant_iff.mp hT v
  have hC : ∀ x, τ' (HilbTensor.tensorOne A (ExtH m) F (cliffOp m v) x) =
      HilbTensor.tensorOne A' (ExtH m) F' (cliffOp m v) (τ' x) :=
    τ.tensorLeft_tensorOne (cliffOp m v)
  have hCa : ∀ x, τ' (star (HilbTensor.tensorOne A (ExtH m) F (cliffOp m v)) x) =
      star (HilbTensor.tensorOne A' (ExtH m) F' (cliffOp m v)) (τ' x) := fun x => by
    rw [← map_star, ← map_star]
    exact τ.tensorLeft_tensorOne (star (cliffOp m v)) x
  have h1 := τ'.compacts_mul_right K hC hCa
  have h2 := τ'.compacts_mul_left (grading K) hC hCa
  have h3 : (⟨(K : 𝓛[A](ExtH m ⊗ᴴ[A] F)) * HilbTensor.tensorOne A (ExtH m) F (cliffOp m v),
      ClosedStarIdeal.mul_mem_right K.2 _⟩ : 𝒦[A](ExtH m ⊗ᴴ[A] F)) =
      ⟨HilbTensor.tensorOne A (ExtH m) F (cliffOp m v) *
        ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] F)) : 𝓛[A](ExtH m ⊗ᴴ[A] F)),
        ClosedStarIdeal.mul_mem_left _ (grading K).2⟩ := Subtype.ext hK
  rw [h3, h2, GradedHom.map_grading] at h1
  exact h1.symm

/-- The graded ⋆-homomorphism `𝒦_m(F) → 𝒦_m(F')`, `T ↦ j_*(U ((T ⊗ 1)) U⁻¹)` for the
`ψ`-twisted map `j = 1 ⊗ τ : Λ_m ⊗ F → Λ_m ⊗ F'` (vault
`clifford_coefficient_homomorphisms_properties`, item 3, with `F = H ⊗ A`, `τ = coeffTwisted`). -/
def cliffTwistedHom : (cliffCompactsGen A F m).Carrier →⋆ᵍ (cliffCompactsGen A' F' m).Carrier :=
  (cliffCompactsGen A' F' m).lift ((ClosedStarIdeal.incl 𝒦[A'](ExtH m ⊗ᴴ[A'] F')).comp
    ((τ.tensorLeft (ExtH m)).compacts.comp
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A F m) 𝒦[A](ExtH m ⊗ᴴ[A] F))))
    (tensorLeft_compacts_mem τ m)

variable {m}

lemma incl_cliffTwistedHom (T : (cliffCompactsGen A F m).Carrier) :
    (cliffCompactsGen A' F' m).incl (cliffTwistedHom τ m T) =
      ((τ.tensorLeft (ExtH m)).compacts
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A F m) 𝒦[A](ExtH m ⊗ᴴ[A] F) T) :
          𝓛[A'](ExtH m ⊗ᴴ[A'] F')) := rfl

/-- The value formula: `Ψ(T) ∘ (1 ⊗ τ) = (1 ⊗ τ) ∘ T`. -/
theorem cliffTwistedHom_apply (T : (cliffCompactsGen A F m).Carrier) (u : ExtH m ⊗ᴴ[A] F) :
    (cliffCompactsGen A' F' m).incl (cliffTwistedHom τ m T) (τ.tensorLeft (ExtH m) u) =
      τ.tensorLeft (ExtH m) ((cliffCompactsGen A F m).incl T u) :=
  (τ.tensorLeft (ExtH m)).compacts_apply _ u

/-- On simple tensors: `Ψ(T)(λ ⊗ τ x) = (1 ⊗ τ)(T(λ ⊗ x))`. -/
theorem cliffTwistedHom_apply_tmul (T : (cliffCompactsGen A F m).Carrier) (ξ : ExtH m) (x : F) :
    (cliffCompactsGen A' F' m).incl (cliffTwistedHom τ m T) (HilbTensor.tmul A' ξ (τ x)) =
      τ.tensorLeft (ExtH m) ((cliffCompactsGen A F m).incl T (HilbTensor.tmul A ξ x)) := by
  rw [← TwistedIsometry.tensorLeft_tmul, cliffTwistedHom_apply]

variable (m)

/-- Functoriality: `id_♯ = id`. -/
theorem cliffTwistedHom_id (τ : TwistedIsometry F F (GradedHom.id A)) (h : ∀ x, τ x = x) :
    cliffTwistedHom τ m = GradedHom.id _ :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffTwistedHom, TwistedIsometry.compacts_id _ (τ.tensorLeft_id h)]
    rfl

/-- Functoriality: `(χψ)_♯ = χ_♯ ψ_♯`. -/
theorem cliffTwistedHom_comp (τ' : TwistedIsometry F' F'' χ)
    (τ'' : TwistedIsometry F F'' (χ.comp ψ)) (h : ∀ x, τ'' x = τ' (τ x)) :
    cliffTwistedHom τ'' m = (cliffTwistedHom τ' m).comp (cliffTwistedHom τ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffTwistedHom, (τ.tensorLeft (ExtH m)).compacts_comp (τ'.tensorLeft (ExtH m))
      (τ''.tensorLeft (ExtH m)) (τ.tensorLeft_comp τ' τ'' h)]
    rfl

/-- Compatibility with the orthogonal action: `Ψ ∘ ρ_g = ρ_g ∘ Ψ` for `g ∈ O(m)`. -/
theorem cliffTwistedHom_comp_cliffRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffTwistedHom τ m).comp (cliffRho A F g) = (cliffRho A' F' g).comp (cliffTwistedHom τ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    have hT : (cliffCompactsGen A F m).incl T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) := T.2.2
    have h1 : GradedSubalgebra.infIdealToIdeal (cliffCommutant A F m) 𝒦[A](ExtH m ⊗ᴴ[A] F)
        (cliffRho A F g T) = (extTensor A F g).toIsometry.embCompacts ⟨_, hT⟩ :=
      Subtype.ext (EvenUnitary.embCompacts_toIsometry (extTensor A F g) ⟨_, hT⟩).symm
    have h2 := congrArg (fun f => (f ⟨_, hT⟩ : 𝒦[A'](ExtH m ⊗ᴴ[A'] F')))
      ((τ.tensorLeft (ExtH m)).compacts_embCompacts (extTensor A F g).toIsometry
        (extTensor A' F' g).toIsometry (τ.tensorLeft_unitaryTensor (extUnitary g)))
    simp only [GradedHom.comp_apply] at h2
    rw [GradedHom.comp_apply, GradedHom.comp_apply, incl_cliffTwistedHom, h1, h2,
      EvenUnitary.embCompacts_toIsometry]
    rfl

/-- Compatibility with `ρ_g` for an isometry `g : ℝⁿ ≃ ℝⁿ'`. -/
theorem cliffTwistedHom_comp_cliffRhoGen {n n' : ℕ} (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    (cliffTwistedHom τ n').comp (cliffRhoGen A F h g) =
      (cliffRhoGen A' F' h g).comp (cliffTwistedHom τ n) := by
  subst h
  exact cliffTwistedHom_comp_cliffRho τ _ g

/-- Vault `clifford_coefficient_homomorphisms_properties`, proof of item 4 (i):
`Ψ((X ⊗ 1) K) = (X ⊗ 1) Ψ(K)` for compact `K` on `K' ⊗ F` and operators `X` of `K'`, where
`Ψ = (1 ⊗ τ)_*`. -/
theorem tensorLeft_compacts_tensorOne_mul {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K]
    (T : 𝒦[A](K ⊗ᴴ[A] F)) (X : 𝓛[ℂ](K)) :
    ((τ.tensorLeft K).compacts ⟨HilbTensor.tensorOne A K F X * (T : 𝓛[A](K ⊗ᴴ[A] F)),
      ClosedStarIdeal.mul_mem_left _ T.2⟩ : 𝓛[A'](K ⊗ᴴ[A'] F')) =
      HilbTensor.tensorOne A' K F' X * ((τ.tensorLeft K).compacts T : 𝓛[A'](K ⊗ᴴ[A'] F')) :=
  (τ.tensorLeft K).compacts_mul_left T (τ.tensorLeft_tensorOne X) fun u => by
    rw [← map_star, ← map_star]
    exact τ.tensorLeft_tensorOne (star X) u

end TensorLeft

/-! ### Clifford families: the orthogonal action `ρ_g Θ` and the coefficient change `ψ_♯ Θ` -/

section Families

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable (ψ : A →⋆ᵍ A') (χ : A' →⋆ᵍ A'')
variable {H : GHilb ℂ} {m : ℕ}

/-- Vault `clifford_orthogonal_action`: for `g ∈ O(m)` and an `m`-family `Θ`,
`(ρ_g Θ)(f)(x) = (Λ(g) ⊗ 1) Θ(f)(g⁻¹ x) (Λ(g) ⊗ 1)⁻¹`; by construction an `m`-family
(vault `clifford_orthogonal_action_properties`, item 1). -/
def cliffFamilyRho (g : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) : CliffFamily H A m :=
  (cliffRhoFun A (H ⊗ᴴ[A] A) g).comp Θ

lemma cliffFamilyRho_apply (g : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) (f : 𝒮) (x : V m) :
    cliffFamilyRho g Θ f x = cliffCompactsRho H g (Θ f (g.symm x)) := rfl

/-- The defining formula of `ρ_g Θ`. -/
theorem incl_cliffFamilyRho_apply (g : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) (f : 𝒮)
    (x : V m) :
    (cliffCompacts H A m).incl (cliffFamilyRho g Θ f x) =
      (extTensor A (H ⊗ᴴ[A] A) g).conj ((cliffCompacts H A m).incl (Θ f (g.symm x))) := rfl

/-- Vault `clifford_orthogonal_action_properties`, item 1: `ρ_1 Θ = Θ`. -/
theorem cliffFamilyRho_one (Θ : CliffFamily H A m) : cliffFamilyRho 1 Θ = Θ := by
  rw [cliffFamilyRho, cliffRhoFun_one]
  rfl

/-- Vault `clifford_orthogonal_action_properties`, item 1: `ρ_g ρ_{g'} Θ = ρ_{g g'} Θ`. -/
theorem cliffFamilyRho_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) :
    cliffFamilyRho g (cliffFamilyRho g' Θ) = cliffFamilyRho (g * g') Θ := by
  rw [cliffFamilyRho, cliffFamilyRho, cliffFamilyRho, cliffRhoFun_mul]
  rfl

variable (H m)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 3 (values): `ψ_♯` on
`𝒦^H_{m,A}`, `T ↦ j_{ψ,H}(U_{ψ,H} (T ⊗ 1) U_{ψ,H}⁻¹)`, where `U_{ψ,H}` is the pushforward
isometry of the `ψ`-twisted map `λ ⊗ (ξ ⊗ a) ↦ λ ⊗ (ξ ⊗ ψ(a))` on `Λ_m ⊗ (H ⊗ A)`
(`U_{ψ,H}((λ ⊗ (ξ ⊗ a)) ⊗ c) = λ ⊗ (ξ ⊗ ψ(a) c)`). A graded ⋆-homomorphism
`𝒦^H_{m,A} → 𝒦^H_{m,A'}`. -/
abbrev cliffCompactsHom : (cliffCompacts H A m).Carrier →⋆ᵍ (cliffCompacts H A' m).Carrier :=
  cliffTwistedHom (coeffTwisted ψ H) m

variable {H m}

/-- `U_{ψ,H}`: `λ ⊗ (ξ ⊗ a) ↦ λ ⊗ (ξ ⊗ ψ(a))`. -/
lemma coeffTwisted_tensorLeft_tmul_tmul (ξ : ExtH m) (η : H) (a : A) :
    (coeffTwisted ψ H).tensorLeft (ExtH m) (HilbTensor.tmul A ξ (HilbTensor.tmul A η a)) =
      HilbTensor.tmul A' ξ (HilbTensor.tmul A' η (ψ a)) := by
  rw [TwistedIsometry.tensorLeft_tmul, coeffTwisted_apply, coeffMap_tmul]

/-- The value formula of `ψ_♯` on simple tensors:
`ψ_♯(T)(λ ⊗ (ξ ⊗ ψ(a))) = U_{ψ,H}(T(λ ⊗ (ξ ⊗ a)))`. -/
theorem cliffCompactsHom_apply_tmul (T : (cliffCompacts H A m).Carrier) (ξ : ExtH m) (η : H)
    (a : A) :
    (cliffCompacts H A' m).incl (cliffCompactsHom ψ H m T)
        (HilbTensor.tmul A' ξ (HilbTensor.tmul A' η (ψ a))) =
      (coeffTwisted ψ H).tensorLeft (ExtH m)
        ((cliffCompacts H A m).incl T (HilbTensor.tmul A ξ (HilbTensor.tmul A η a))) := by
  rw [← coeffTwisted_tensorLeft_tmul_tmul, cliffTwistedHom_apply]

variable (H m) in
/-- The map `Ψ_H = j_{ψ,H} ∘ Ad(U_{ψ,H}) ∘ (· ⊗ 1)` on all compact operators of `Λ_m ⊗ (H ⊗ A)`
(vault `clifford_coefficient_homomorphisms_properties`, proof of item 3); `ψ_♯` is its
restriction to `𝒦^H_{m,A}` (`incl_cliffCompactsHom`). -/
abbrev cliffCompactsPsi :
    𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) →⋆ᵍ 𝒦[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')) :=
  ((coeffTwisted ψ H).tensorLeft (ExtH m)).compacts

/-- `ψ_♯` is the restriction of `Ψ_H`. -/
theorem incl_cliffCompactsHom (T : (cliffCompacts H A m).Carrier) :
    (cliffCompacts H A' m).incl (cliffCompactsHom ψ H m T) =
      (cliffCompactsPsi ψ H m (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) T) : 𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) := rfl

/-- On rank-one operators: `Ψ_H(θ_{x,y}) = θ_{U x, U y}` with `U = U_{ψ,H}`. -/
theorem cliffCompactsPsi_θ (x y : ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :
    (cliffCompactsPsi ψ H m ⟨θ A x y, θ_mem_compacts x y⟩ :
        𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) =
      θ A' ((coeffTwisted ψ H).tensorLeft (ExtH m) x) ((coeffTwisted ψ H).tensorLeft (ExtH m) y) :=
  TwistedIsometry.compacts_θ _ x y

/-- Vault `clifford_coefficient_homomorphisms_properties`, proof of item 3:
`Ψ_H(θ_{λ⊗(ξ⊗a), μ⊗(η⊗a')}) = θ_{λ⊗(ξ⊗ψ(a)), μ⊗(η⊗ψ(a'))}`. -/
theorem cliffCompactsPsi_θ_tmul (lam μ : ExtH m) (ξ η : H) (a a' : A) :
    (cliffCompactsPsi ψ H m ⟨θ A (HilbTensor.tmul A lam (HilbTensor.tmul A ξ a))
        (HilbTensor.tmul A μ (HilbTensor.tmul A η a')), θ_mem_compacts _ _⟩ :
        𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))) =
      θ A' (HilbTensor.tmul A' lam (HilbTensor.tmul A' ξ (ψ a)))
        (HilbTensor.tmul A' μ (HilbTensor.tmul A' η (ψ a'))) := by
  rw [cliffCompactsPsi_θ, coeffTwisted_tensorLeft_tmul_tmul, coeffTwisted_tensorLeft_tmul_tmul]

variable (H m)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 3 (functoriality): `id_♯ = id`. -/
theorem cliffCompactsHom_id : cliffCompactsHom (GradedHom.id A) H m = GradedHom.id _ :=
  cliffTwistedHom_id m _ coeffMap_id

/-- Functoriality: `(χψ)_♯ = χ_♯ ψ_♯`. -/
theorem cliffCompactsHom_comp :
    cliffCompactsHom (χ.comp ψ) H m = (cliffCompactsHom χ H m).comp (cliffCompactsHom ψ H m) :=
  cliffTwistedHom_comp (coeffTwisted ψ H) m (coeffTwisted χ H) (coeffTwisted (χ.comp ψ) H)
    (coeffMap_comp ψ χ)

/-- `ψ_♯ ∘ ρ_g = ρ_g ∘ ψ_♯` on values. -/
theorem cliffCompactsHom_comp_cliffCompactsRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCompactsHom ψ H m).comp (cliffCompactsRho H g) =
      (cliffCompactsRho H g).comp (cliffCompactsHom ψ H m) :=
  cliffTwistedHom_comp_cliffRho (coeffTwisted ψ H) m g

variable {H m}

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 3: for an `m`-family `Θ` on `H`
over `A`, `(ψ_♯ Θ)(f)(x) = j_{ψ,H}(U_{ψ,H} (Θ(f)(x) ⊗ 1) U_{ψ,H}⁻¹)`; it is an `m`-family on `H`
over `A'` (by construction). -/
def cliffFamilyHom (Θ : CliffFamily H A m) : CliffFamily H A' m :=
  (C0.map (cliffCompactsHom ψ H m)).comp Θ

lemma cliffFamilyHom_apply (Θ : CliffFamily H A m) (f : 𝒮) (x : V m) :
    cliffFamilyHom ψ Θ f x = cliffCompactsHom ψ H m (Θ f x) := rfl

/-- Functoriality: `id_♯ Θ = Θ`. -/
theorem cliffFamilyHom_id (Θ : CliffFamily H A m) : cliffFamilyHom (GradedHom.id A) Θ = Θ := by
  rw [cliffFamilyHom, cliffCompactsHom_id, C0.map_id]
  rfl

/-- Functoriality: `(χψ)_♯ Θ = χ_♯ (ψ_♯ Θ)`. -/
theorem cliffFamilyHom_comp (Θ : CliffFamily H A m) :
    cliffFamilyHom (χ.comp ψ) Θ = cliffFamilyHom χ (cliffFamilyHom ψ Θ) := by
  rw [cliffFamilyHom, cliffFamilyHom, cliffFamilyHom, cliffCompactsHom_comp, C0.map_comp]
  rfl

/-- `ψ_♯ (ρ_g Θ) = ρ_g (ψ_♯ Θ)`. -/
theorem cliffFamilyHom_cliffFamilyRho (g : V m ≃ₗᵢ[ℝ] V m) (Θ : CliffFamily H A m) :
    cliffFamilyHom ψ (cliffFamilyRho g Θ) = cliffFamilyRho g (cliffFamilyHom ψ Θ) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
    DFunLike.congr_fun (cliffCompactsHom_comp_cliffCompactsRho ψ H m g) (Θ f (g.symm x))

end Families

/-! ### `1 ⊗̂ T` lies in the Clifford commutant -/

section OneTensor

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable (m : ℕ)

/-- `1_{Λ_m}` is compact (`Λ_m` is finite-dimensional). -/
lemma one_mem_compacts_ext : (1 : 𝓛[ℂ](ExtH m)) ∈ 𝒦[ℂ](ExtH m) := by
  rw [ScalarHilb.mem_compacts_iff_isCompactOperator]
  have : FiniteDimensional ℂ (ExtH m) :=
    inferInstanceAs (FiniteDimensional ℂ (Analysis.Exterior.Λ m))
  exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr this

lemma tensorOne_one_ext : HilbTensor.tensorOne A (ExtH m) F 1 = 1 :=
  HilbTensor.adjointable_ext_tmul A fun ξ x => by
    rw [HilbTensor.tensorOne_tmul, Adjointable.one_apply, Adjointable.one_apply]

variable {A F m}

/-- Vault `hilbert_space_tensor_identities`, item 3: `1 ⊗̂ T` graded-commutes with all
`ĉ(v) ⊗ 1`. -/
theorem oneTensor_mem_cliffCommutant (T : 𝓛[A](F)) :
    HilbTensor.oneTensor A (ExtH m) F T ∈ cliffCommutant A F m := by
  refine mem_cliffCommutant_iff.mpr fun v => ?_
  rw [← (HilbTensor.oneTensor A (ExtH m) F).map_grading]
  refine HilbTensor.adjointable_ext_tmul A fun ξ x => ?_
  rw [Adjointable.mul_apply, Adjointable.mul_apply, cliffTensor, HilbTensor.tensorOne_tmul,
    HilbTensor.oneTensor_tmul', HilbTensor.oneTensor_tmul', Adjointable.map_add,
    HilbTensor.tensorOne_tmul, HilbTensor.tensorOne_tmul,
    HilbTensor.evenProj_apply_of_isOdd (isOdd_cliffOp v),
    HilbTensor.oddProj_apply_of_isOdd (isOdd_cliffOp v), Grading.grading_grading, add_comm]

/-- `1 ⊗̂ T` is compact on `Λ_m ⊗ F` for compact `T` (vault `koszul_twisted_operators`, item 4,
with `1_{Λ_m}` compact). -/
theorem oneTensor_mem_compacts {T : 𝓛[A](F)} (hT : T ∈ 𝒦[A](F)) :
    HilbTensor.oneTensor A (ExtH m) F T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) := by
  have h := HilbTensor.tensorOne_mul_oneTensor_mem_compacts (B := A) (F := F)
    (one_mem_compacts_ext m) hT
  rwa [tensorOne_one_ext, one_mul] at h

theorem oneTensor_mem_cliffCompactsGen {T : 𝓛[A](F)} (hT : T ∈ 𝒦[A](F)) :
    HilbTensor.oneTensor A (ExtH m) F T ∈ cliffCompactsGen A F m :=
  ⟨oneTensor_mem_cliffCommutant T, oneTensor_mem_compacts hT⟩

variable (A F m)

/-- `T ↦ 1 ⊗̂ T` as a graded ⋆-homomorphism `𝒦_A(F) → 𝒦_m(F)` into the Clifford commutant
(e.g. `1 ⊗̂ Θ` for a `0`-family `Θ`, vault `clifford_bott_family`). -/
def cliffOneTensor : 𝒦[A](F) →⋆ᵍ (cliffCompactsGen A F m).Carrier :=
  (cliffCompactsGen A F m).lift
    ((HilbTensor.oneTensor A (ExtH m) F).comp (ClosedStarIdeal.incl 𝒦[A](F)))
    fun T => oneTensor_mem_cliffCompactsGen T.2

variable {A F m}

@[simp] lemma incl_cliffOneTensor (T : 𝒦[A](F)) :
    (cliffCompactsGen A F m).incl (cliffOneTensor A F m T) =
      HilbTensor.oneTensor A (ExtH m) F (T : 𝓛[A](F)) := rfl

end OneTensor

/-! ### Nondegenerate actions: `(K ⊗ B) ⊗_ι G ≅ K ⊗ G` -/

section NondegMul

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable (ι : B →⋆ᵍ 𝓛[A](G))

/-- `b ⊗ g ↦ ι(b) g` on the algebraic tensor product `B ⊗ G`. -/
def nondegMulLinear : B ⊗[ℂ] G →ₗ[ℂ] G :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun b g => ι b g)
    (fun b b' g => by rw [map_add, Adjointable.add_apply])
    (fun c b g => by rw [map_smul, Adjointable.smul_apply])
    (fun b g g' => Adjointable.map_add _ g g')
    (fun c b g => Adjointable.map_smul _ c g))

lemma nondegMulLinear_tmul (b : B) (g : G) : nondegMulLinear ι (b ⊗ₜ g) = ι b g := rfl

lemma nondegMulLinear_hinner (z w : B ⊗[ℂ] G) :
    ⟪nondegMulLinear ι z, nondegMulLinear ι w⟫_[A] = InteriorTensor.tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul b g =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul b' g' =>
      rw [nondegMulLinear_tmul, nondegMulLinear_tmul, InteriorTensor.tinner_tmul, hinner_self_def,
        map_mul, map_star, Adjointable.mul_apply, Adjointable.star_apply,
        Adjointable.hinner_adjoint]

lemma nondegMulLinear_rightAct (a : A) (z : B ⊗[ℂ] G) :
    nondegMulLinear ι (InteriorTensor.rightAct a z) = nondegMulLinear ι z <• a := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul b g =>
    rw [InteriorTensor.rightAct_tmul, nondegMulLinear_tmul, nondegMulLinear_tmul,
      Adjointable.map_smul_op]

lemma nondegMulLinear_gradingTensor (z : B ⊗[ℂ] G) :
    nondegMulLinear ι (InteriorTensor.gradingTensor B A z) =
      gradingOp (A := A) (nondegMulLinear ι z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A) (E := G)).map_add _ _).symm
  | tmul b g =>
    rw [InteriorTensor.gradingTensor_tmul, nondegMulLinear_tmul, nondegMulLinear_tmul]
    change ι (grading b) (gradingOp (A := A) g) = _
    rw [ι.map_grading, grading_adjointable_apply, GradedHilbertModule.gradingOp_gradingOp]

variable (hι : Dense (Submodule.span ℂ (Set.range fun p : B × G => ι p.1 p.2) : Set G))

include hι in
lemma dense_range_nondegMulLinear : Dense (Set.range (nondegMulLinear ι)) := by
  refine hι.mono ?_
  change _ ≤ LinearMap.range (nondegMulLinear ι)
  rw [Submodule.span_le]
  rintro _ ⟨⟨b, g⟩, rfl⟩
  exact ⟨b ⊗ₜ g, rfl⟩

/-- For a nondegenerate graded ⋆-homomorphism `ι : B → 𝓛_A(G)` (the span of `ι(B) G` is dense),
the even unitary `B ⊗_ι G ≅ G`, `b ⊗ g ↦ ι(b) g`. -/
def nondegMulUnitary0 : EvenUnitary A (B ⊗_[ι] G) G :=
  InteriorTensor.unitary ι (nondegMulLinear ι) (nondegMulLinear_hinner ι)
    (nondegMulLinear_rightAct ι) (nondegMulLinear_gradingTensor ι)
    (dense_range_nondegMulLinear ι hι)

@[simp] lemma nondegMulUnitary0_tmul (b : B) (g : G) :
    nondegMulUnitary0 ι hι (InteriorTensor.tmul ι b g) = ι b g :=
  InteriorTensor.lift_tmul _ _ _ b g

variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `(ξ, b, g) ↦ (ξ ⊗ b) ⊗ g`. -/
def nondegMulTrilinear : K →ₗ[ℂ] B →ₗ[ℂ] G →ₗ[ℂ] (K ⊗ᴴ[B] B) ⊗_[ι] G :=
  (InteriorTensor.tmulₗ (scalarHom B B)).compr₂ (InteriorTensor.tmulₗ ι)

variable {K}

lemma nondegMulTrilinear_apply (ξ : K) (b : B) (g : G) :
    nondegMulTrilinear ι K ξ b g = InteriorTensor.tmul ι (HilbTensor.tmul B ξ b) g := rfl

lemma nondegMulTrilinear_hinner (ξ ξ' : K) (b b' : B) (g g' : G) :
    ⟪nondegMulTrilinear ι K ξ b g, nondegMulTrilinear ι K ξ' b' g'⟫_[A] =
      ⟪ξ, ξ'⟫_[ℂ] • ⟪g, ι ⟪b, b'⟫_[B] g'⟫_[A] := by
  rw [nondegMulTrilinear_apply, nondegMulTrilinear_apply, InteriorTensor.hinner_tmul,
    HilbTensor.hinner_tmul_tmul, map_smul, Adjointable.smul_apply, hinner_smul_right]

variable (K)

/-- The even unitary `K ⊗ (B ⊗_ι G) ≅ (K ⊗ B) ⊗_ι G`, `ξ ⊗ (b ⊗ g) ↦ (ξ ⊗ b) ⊗ g`. -/
def nondegMulAssoc : EvenUnitary A (K ⊗ᴴ[A] (B ⊗_[ι] G)) ((K ⊗ᴴ[B] B) ⊗_[ι] G) :=
  InteriorTensor.sliceUnitary ι (nondegMulTrilinear ι K) (nondegMulTrilinear_hinner ι)
    (fun ξ b g a => (InteriorTensor.tmul_smul_op ι (HilbTensor.tmul B ξ b) g a).symm)
    (fun ξ b g => by rw [nondegMulTrilinear_apply, nondegMulTrilinear_apply,
      InteriorTensor.gradingOp_tmul, HilbTensor.gradingOp_tmul])
    (InteriorTensor.dense_span_tmul_tmul_left (scalarHom B B) ι)

variable {K}

lemma nondegMulAssoc_tmul_tmul (ξ : K) (b : B) (g : G) :
    nondegMulAssoc ι K (HilbTensor.tmul A ξ (InteriorTensor.tmul ι b g)) =
      InteriorTensor.tmul ι (HilbTensor.tmul B ξ b) g :=
  InteriorTensor.sliceUnitary_tmul_tmul _ _ _ _ _ _ ξ b g

variable (K)

/-- For a nondegenerate `ι : B → 𝓛_A(G)`, the even unitary `(K ⊗ B) ⊗_ι G ≅ K ⊗ G`,
`(ξ ⊗ b) ⊗ g ↦ ξ ⊗ ι(b) g`. -/
def nondegMulUnitary : EvenUnitary A ((K ⊗ᴴ[B] B) ⊗_[ι] G) (K ⊗ᴴ[A] G) :=
  (nondegMulAssoc ι K).symm.trans (HilbTensor.moduleUnitary A K (nondegMulUnitary0 ι hι))

variable {K}

@[simp] theorem nondegMulUnitary_tmul_tmul (ξ : K) (b : B) (g : G) :
    nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul B ξ b) g) =
      HilbTensor.tmul A ξ (ι b g) := by
  rw [nondegMulUnitary, EvenUnitary.trans_apply, ← nondegMulAssoc_tmul_tmul,
    EvenUnitary.symm_apply_apply, HilbTensor.moduleUnitary_tmul, nondegMulUnitary0_tmul]

theorem nondegMulUnitary_unique (f : (K ⊗ᴴ[B] B) ⊗_[ι] G →L[ℂ] K ⊗ᴴ[A] G)
    (hf : ∀ ξ b g, f (InteriorTensor.tmul ι (HilbTensor.tmul B ξ b) g) =
      HilbTensor.tmul A ξ (ι b g))
    (u : (K ⊗ᴴ[B] B) ⊗_[ι] G) : f u = nondegMulUnitary ι hι K u :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom B B) ι f.continuous
    (nondegMulUnitary ι hι K).continuous_coe (map_add f) (EvenUnitary.map_add _)
    (fun ξ b g => by rw [hf, nondegMulUnitary_tmul_tmul]) u

end NondegMul

/-! ### The Clifford commutant acts nondegenerately: `(H ⊗ D) ⊗_ι G ≅ H ⊗ G` -/

section MultUnitary

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (m : ℕ)

/-- `1 ⊗̂ L_a ∈ D_{m,A}`. -/
lemma oneTensor_leftMul_mem_cliffCoeff (a : A) :
    HilbTensor.oneTensor A (ExtH m) A (leftMul a) ∈ cliffCoeff A m :=
  oneTensor_mem_cliffCompactsGen (leftMulCompacts A a).2

variable {A}

/-- `(1 ⊗̂ L_b)(ξ₀ ⊗ a) + (1 ⊗̂ L_{ε b})(ξ₁ ⊗ a) = ξ ⊗ b a`. -/
lemma oneTensor_leftMul_tmul_add (ξ : ExtH m) (a b : A) :
    HilbTensor.oneTensor A (ExtH m) A (leftMul b)
        (HilbTensor.tmul A (HilbTensor.evenProj (ExtH m) ξ) a) +
      HilbTensor.oneTensor A (ExtH m) A (leftMul (grading b))
        (HilbTensor.tmul A (HilbTensor.oddProj (ExtH m) ξ) a) =
      HilbTensor.tmul A ξ (b * a) := by
  rw [HilbTensor.oneTensor_tmul_of_even A _ (HilbTensor.gradingOp_evenProj _),
    HilbTensor.oneTensor_tmul_of_odd A _ (HilbTensor.gradingOp_oddProj _),
    show grading (leftMul (grading b)) = leftMul (grading (grading b)) from
      ((leftMulHom (B := A)).map_grading (grading b)).symm, Grading.grading_grading,
    leftMul_apply, ← HilbTensor.tmul_add_left, HilbTensor.evenProj_add_oddProj]

variable (A)

/-- Vault `clifford_commutant_multiplication_unitary`, item 1: the linear span of
`{d g : d ∈ D_{m,A}, g ∈ G}` is dense in `G = Λ_m ⊗ A`. -/
theorem dense_span_cliffCoeff_apply :
    Dense (Submodule.span ℂ (Set.range fun p : (cliffCoeff A m).Carrier × (ExtH m ⊗ᴴ[A] A) =>
      (cliffCoeff A m).incl p.1 p.2) : Set (ExtH m ⊗ᴴ[A] A)) := by
  set S := Submodule.span ℂ (Set.range fun p : (cliffCoeff A m).Carrier × (ExtH m ⊗ᴴ[A] A) =>
      (cliffCoeff A m).incl p.1 p.2)
  refine InteriorTensor.dense_of_tmul_mem_closure (scalarHom A A) S fun ξ b => ?_
  have hS : ∀ a : A, HilbTensor.tmul A ξ (b * a) ∈ S := fun a => by
    rw [← oneTensor_leftMul_tmul_add]
    refine add_mem (Submodule.subset_span ⟨(⟨_, oneTensor_leftMul_mem_cliffCoeff A m b⟩, _), rfl⟩)
      (Submodule.subset_span ⟨(⟨_, oneTensor_leftMul_mem_cliffCoeff A m (grading b)⟩, _), rfl⟩)
  have hb : b ∈ closure (Set.range fun a : A => b * a) := mem_closure_range_smul_op (A := A) b
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact map_mem_closure (InteriorTensor.creation (scalarHom A A) ξ).continuous hb
    (by rintro _ ⟨a, rfl⟩; exact hS a)

variable {A m}

variable (A m) in
/-- The even unitary `D_{m,A} ⊗_ι G ≅ G`, `d ⊗ g ↦ d g` (vault
`clifford_commutant_multiplication_unitary`, item 2, without the Hilbert space `H`). -/
def cliffMulUnitary0 :
    EvenUnitary A ((cliffCoeff A m).Carrier ⊗_[(cliffCoeff A m).incl] (ExtH m ⊗ᴴ[A] A))
      (ExtH m ⊗ᴴ[A] A) :=
  nondegMulUnitary0 (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m)

@[simp] lemma cliffMulUnitary0_tmul (d : (cliffCoeff A m).Carrier) (g : ExtH m ⊗ᴴ[A] A) :
    cliffMulUnitary0 A m (InteriorTensor.tmul (cliffCoeff A m).incl d g) =
      (cliffCoeff A m).incl d g :=
  nondegMulUnitary0_tmul _ _ d g

variable (H : GHilb ℂ)

variable (A m) in
/-- Vault `clifford_commutant_multiplication_unitary`, item 2: the even unitary
`U : (H ⊗ D) ⊗_ι G → H ⊗ G`, `(ξ ⊗ d) ⊗ g ↦ ξ ⊗ d g` (`cliffMulUnitary_tmul_tmul`), where
`G = Λ_m ⊗ A`, `D = D_{m,A}` and `ι : D → 𝓛_A(G)` is the inclusion; it is the unique bounded linear
map with these values (`cliffMulUnitary_unique`). -/
def cliffMulUnitary :
    EvenUnitary A ((H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier) ⊗_[
        (cliffCoeff A m).incl] (ExtH m ⊗ᴴ[A] A)) (H ⊗ᴴ[A] (ExtH m ⊗ᴴ[A] A)) :=
  nondegMulUnitary (cliffCoeff A m).incl (dense_span_cliffCoeff_apply A m) H

/-- `U((ξ ⊗ d) ⊗ g) = ξ ⊗ d g`. -/
@[simp] theorem cliffMulUnitary_tmul_tmul (ξ : H) (d : (cliffCoeff A m).Carrier)
    (g : ExtH m ⊗ᴴ[A] A) :
    cliffMulUnitary A m H (InteriorTensor.tmul (cliffCoeff A m).incl
        (HilbTensor.tmul (cliffCoeff A m).Carrier ξ d) g) =
      HilbTensor.tmul A ξ ((cliffCoeff A m).incl d g) :=
  nondegMulUnitary_tmul_tmul _ _ ξ d g

/-- Vault `clifford_commutant_multiplication_unitary`, item 2 (uniqueness): a bounded linear map
with `(ξ ⊗ d) ⊗ g ↦ ξ ⊗ d g` is `U`. -/
theorem cliffMulUnitary_unique
    (f : (H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier) ⊗_[(cliffCoeff A m).incl]
        (ExtH m ⊗ᴴ[A] A) →L[ℂ] H ⊗ᴴ[A] (ExtH m ⊗ᴴ[A] A))
    (hf : ∀ ξ d g, f (InteriorTensor.tmul (cliffCoeff A m).incl
        (HilbTensor.tmul (cliffCoeff A m).Carrier ξ d) g) =
      HilbTensor.tmul A ξ ((cliffCoeff A m).incl d g))
    (u : (H ⊗ᴴ[(cliffCoeff A m).Carrier] (cliffCoeff A m).Carrier) ⊗_[(cliffCoeff A m).incl]
        (ExtH m ⊗ᴴ[A] A)) :
    f u = cliffMulUnitary A m H u :=
  nondegMulUnitary_unique _ _ f hf u

end MultUnitary

/-! ### Continuity of `g ↦ ρ_g` -/

section Continuity

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable {m : ℕ}

/-- An even unitary `U` of `E` as an adjointable operator (with adjoint `U⁻¹`). -/
def evenUnitaryAdj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
    [CStarModule Aᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule A E] (U : EvenUnitary A E E) :
    𝓛[A](E) :=
  ⟨fun y => U y, fun y => U.symm y, fun x y => by
    rw [← U.hinner_map x (U.symm y), U.apply_symm_apply]⟩

section Unitary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule A E] (U : EvenUnitary A E E)

lemma evenUnitaryAdj_apply (y : E) : evenUnitaryAdj U y = U y := rfl

lemma conj_eq_evenUnitaryAdj (T : 𝓛[A](E)) :
    U.conj T = evenUnitaryAdj U * T * star (evenUnitaryAdj U) :=
  Adjointable.ext fun _ => rfl

lemma norm_evenUnitaryAdj_le : ‖evenUnitaryAdj U‖ ≤ 1 := by
  rw [Adjointable.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact (U.toIsometry.norm_map y).le

end Unitary

/-- `‖W S W⋆ - W' S' W'⋆‖ ≤ ‖S - S'‖ + 2 ‖W - W'‖ ‖S'‖` for contractions `W`, `W'`. -/
lemma norm_conj_sub_conj_le {L : Type*} [NormedRing L] [StarRing L] [NormedStarGroup L]
    {W W' S S' : L} (hW : ‖W‖ ≤ 1) (hW' : ‖W'‖ ≤ 1) :
    ‖W * S * star W - W' * S' * star W'‖ ≤ ‖S - S'‖ + 2 * ‖W - W'‖ * ‖S'‖ := by
  have h : W * S * star W - W' * S' * star W' =
      W * (S - S') * star W + (W - W') * S' * star W + W' * S' * (star W - star W') := by
    noncomm_ring
  rw [h, ← star_sub]
  have hsW : ‖star W‖ ≤ 1 := by rwa [norm_star]
  calc _ ≤ ‖W * (S - S') * star W‖ + ‖(W - W') * S' * star W‖ +
        ‖W' * S' * star (W - W')‖ := norm_add₃_le
    _ ≤ ‖W‖ * ‖S - S'‖ * ‖star W‖ + ‖W - W'‖ * ‖S'‖ * ‖star W‖ +
        ‖W'‖ * ‖S'‖ * ‖star (W - W')‖ := by
      gcongr <;> exact norm_mul₃_le
    _ ≤ 1 * ‖S - S'‖ * 1 + ‖W - W'‖ * ‖S'‖ * 1 + 1 * ‖S'‖ * ‖W - W'‖ := by
      rw [norm_star (W - W')]
      gcongr
    _ = ‖S - S'‖ + 2 * ‖W - W'‖ * ‖S'‖ := by ring

variable (A F) in
/-- `Λ(g) ⊗ 1` as an adjointable operator is `(Λ(g) as an operator of Λ_m) ⊗ 1`. -/
lemma evenUnitaryAdj_extTensor (g : V m ≃ₗᵢ[ℝ] V m) :
    evenUnitaryAdj (extTensor A F g) = HilbTensor.tensorOne A (ExtH m) F
      (ScalarHilb.toAdjointable (HilbGrading.exterior m) (Analysis.Exterior.extMapOp g)) :=
  Adjointable.ext fun u => InteriorTensor.eq_of_tmul (scalarHom A F)
    (f := fun u => evenUnitaryAdj (extTensor A F g) u)
    (g := fun u => HilbTensor.tensorOne A (ExtH m) F
      (ScalarHilb.toAdjointable (HilbGrading.exterior m) (Analysis.Exterior.extMapOp g)) u)
    (EvenUnitary.continuous_coe _) (Adjointable.continuous _) (EvenUnitary.map_add _)
    (Adjointable.map_add _)
    (fun ξ x => by
      change extTensor A F g (HilbTensor.tmul A ξ x) = _
      rw [extTensor_tmul, HilbTensor.tensorOne_tmul]
      rfl) u

/-- **Continuity of `g ↦ ρ_g`** (vault `clifford_orthogonal_action_properties`, proof of item 3,
analytic part): for a family `p ↦ g_p` of orthogonal transformations which is continuous as bounded
operators, and `h ∈ C₀(ℝᵐ, 𝒦_m(F))`, the map `p ↦ ρ_{g_p} h` is continuous for the supremum
norm. -/
theorem continuous_cliffRhoFun {P : Type*} [TopologicalSpace P] {g : P → V m ≃ₗᵢ[ℝ] V m}
    (hg : Continuous fun p => (g p : V m →L[ℝ] V m))
    (f : C₀(V m, (cliffCompactsGen A F m).Carrier)) :
    Continuous fun p => cliffRhoFun A F (g p) f := by
  set W : P → 𝓛[A](ExtH m ⊗ᴴ[A] F) := fun p => evenUnitaryAdj (extTensor A F (g p)) with hWdef
  have hW : Continuous W := by
    simp only [hWdef, evenUnitaryAdj_extTensor]
    exact (InteriorTensor.continuous_tensorOneHom (scalarHom A F)).comp
      ((ScalarHilb.isometry_toAdjointable (γ := HilbGrading.exterior m)).continuous.comp
        (Analysis.Exterior.continuous_extMapOp hg))
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- decay of `f` outside a ball
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    ((ZeroAtInftyContinuousMapClass.zero_at_infty f) (Metric.ball_mem_nhds 0 (by positivity :
      (0 : ℝ) < ε / 8))) (0 : V m)
  -- uniform continuity of `f`
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 4) (by positivity)
  have hg' : ∀ᶠ p in nhds p₀, ‖(g p : V m →L[ℝ] V m) - g p₀‖ < δ / (|r| + 1) := by
    have := ((hg.tendsto p₀).sub_const (g p₀ : V m →L[ℝ] V m)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hW' : ∀ᶠ p in nhds p₀, 2 * ‖W p - W p₀‖ * ‖f‖ < ε / 2 := by
    have h1 := ((hW.tendsto p₀).sub_const (W p₀)).norm
    rw [sub_self, norm_zero] at h1
    have h2 := (h1.const_mul (2 : ℝ)).mul_const ‖f‖
    rw [mul_zero, zero_mul] at h2
    exact h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hg', hW'] with p hp hpW
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (by linarith : 3 * ε / 4 < ε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  change ‖cliffRhoFun A F (g p) f x - cliffRhoFun A F (g p₀) f x‖ ≤ _
  rw [cliffRhoFun_apply, cliffRhoFun_apply, ← GradedSubalgebra.norm_incl, map_sub,
    incl_cliffRho, incl_cliffRho, conj_eq_evenUnitaryAdj, conj_eq_evenUnitaryAdj]
  set S := (cliffCompactsGen A F m).incl (f ((g p).symm x))
  set S' := (cliffCompactsGen A F m).incl (f ((g p₀).symm x))
  have hS' : ‖S'‖ ≤ ‖f‖ := by
    rw [GradedSubalgebra.norm_incl, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF ((g p₀).symm x)
  have hSS' : ‖S - S'‖ ≤ ε / 4 := by
    rw [← map_sub, GradedSubalgebra.norm_incl, ← dist_eq_norm]
    by_cases hx : ‖x‖ ≤ |r|
    · refine (hfδ ?_).le
      rw [dist_eq_norm]
      have hiso : (g p).symm x - (g p₀).symm x =
          (g p).symm ((g p₀ : V m →L[ℝ] V m) ((g p₀).symm x) -
            (g p : V m →L[ℝ] V m) ((g p₀).symm x)) := by
        simp
      rw [hiso, LinearIsometryEquiv.norm_map, ← _root_.sub_apply]
      calc _ ≤ ‖(g p₀ : V m →L[ℝ] V m) - g p‖ * ‖(g p₀).symm x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(g p : V m →L[ℝ] V m) - g p₀‖ * (|r| + 1) := by
            rw [norm_sub_rev, LinearIsometryEquiv.norm_map]
            gcongr
            linarith
        _ < δ / (|r| + 1) * (|r| + 1) := by gcongr
        _ = δ := by field_simp
    · push Not at hx
      have hfar : ∀ y : V m, ‖y‖ = ‖x‖ → ‖f y‖ < ε / 8 := fun y hy => by
        have hy' : y ∈ (Metric.closedBall (0 : V m) r)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hy]
          linarith [le_abs_self r]
        simpa using hr hy'
      calc dist (f ((g p).symm x)) (f ((g p₀).symm x)) ≤
            ‖f ((g p).symm x)‖ + ‖f ((g p₀).symm x)‖ := dist_le_norm_add_norm _ _
        _ ≤ ε / 8 + ε / 8 := by
            gcongr
            · exact (hfar _ (LinearIsometryEquiv.norm_map _ _)).le
            · exact (hfar _ (LinearIsometryEquiv.norm_map _ _)).le
        _ = ε / 4 := by ring
  calc ‖W p * S * star (W p) - W p₀ * S' * star (W p₀)‖
      ≤ ‖S - S'‖ + 2 * ‖W p - W p₀‖ * ‖S'‖ :=
        norm_conj_sub_conj_le (norm_evenUnitaryAdj_le _) (norm_evenUnitaryAdj_le _)
    _ ≤ ε / 4 + 2 * ‖W p - W p₀‖ * ‖f‖ := by gcongr
    _ ≤ 3 * ε / 4 := by linarith

/-- Vault `clifford_orthogonal_action_properties`, proof of item 3 (analytic part): for a continuous
family `p ↦ g_p` in `O(m)` and an `m`-family `Θ`, `p ↦ (ρ_{g_p} Θ)(f)` is continuous for the
supremum norm, for every `f ∈ 𝒮`. -/
theorem continuous_cliffFamilyRho {H : GHilb ℂ} {P : Type*} [TopologicalSpace P]
    {g : P → V m ≃ₗᵢ[ℝ] V m} (hg : Continuous fun p => (g p : V m →L[ℝ] V m))
    (Θ : CliffFamily H A m) (f : 𝒮) : Continuous fun p => cliffFamilyRho (g p) Θ f :=
  continuous_cliffRhoFun hg (Θ f)

end Continuity

end IndexTheory.Bott
