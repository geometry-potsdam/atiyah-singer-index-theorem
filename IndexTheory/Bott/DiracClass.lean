/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.ModuleDirac
public import IndexTheory.Bott.CliffordAlgebra

@[expose] public section

/-!
# The Dirac class of a Clifford-compatible family

Vault: `statements/dirac_class_well_defined.md` (items 1–3), `definitions/dirac_class.md`,
`statements/dirac_class_properties.md`, with the proofs `proofs/dirac_class_well_defined_proof.md`,
`proofs/dirac_class_properties_proof.md`. Plain (complex) versions only.

## Model

* `C` is a graded C⋆-algebra, `F` a graded Hilbert `C`-module, `δ : CliffordSystem k C F` a
  Clifford system, `L = 𝓛_C(L²(ℝᵏ) ⊗ F)` and `K = 𝒦_C(L²(ℝᵏ) ⊗ F)` (`L2F C F k`, bundled as
  `L2FG C F k`).
* The vault's `Ψ : 𝒮 → C₀(ℝᵏ, 𝒦_C(F))` with values graded-commuting with `δ` is
  `Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))` together with `hc : ∀ f x, Ψ f x ∈ δ.commutant` and
  `hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)` (the convention of `Bott/ModuleDirac.lean`).
* `φ^D = δ.diracAsymp` (`f ↦ [t ↦ f(D_t)]`), `φ^Ψ = mulAsymp.comp Ψ` (`f ↦ [t ↦ M_{Ψ(f)_t}]`),
  and `σ^Ψ = φ^D ⋆ φ^Ψ = δ.diracSum Ψ hc : 𝒮 →⋆ᵍ 𝔄 L` (vault item 1).
* For a set `G ⊆ 𝓛_C(F)` of homogeneous operators closed under adjoints, `K^G` is
  `compactCommutant G _ _ : GradedSubalgebra L`, the intersection of `K` with the graded commutant
  of `{1 ⊗ S | S ∈ G}` (vault item 2).
* `σ^Ψ` factors through `𝔄 K` as `δ.diracSumK Ψ hc hK` (`map_incl_comp_diracSumK`), and the
  **Dirac class** is its Cayley class `∂_δ(Ψ) = δ.diracClass Ψ hc hK ∈ K(C)`. It is computed by
  every lift with values in `K` at every time (`diracClass_eq`, vault item 3).
* A lift `(χ_t)` of `σ^Ψ` with values in a C⋆-subalgebra `D ⊆ L` is a graded ⋆-homomorphism
  `χt : 𝒮 →⋆ᵍ (Ray →ᵇ D)` with `IsLift ((BoundedPath.map incl).comp χt) σ^Ψ`.

## Main statements

* Item 1 of `dirac_class_well_defined`: `gradedCommute_diracAsymp_fieldAsymp`, `diracSum`.
* Item 2: `compactCommutant` (`K^G`), `diracSum_mem_range_compactCommutant`,
  `exists_isLift_compactCommutant`; with `G = ∅`: `exists_isLift_compacts`.
* Item 3: `liftCycle_equiv_of_isLift`; the definition `diracClass` and `diracClass_eq`.
* `dirac_class_properties`, item 1 (unitary invariance): `CliffordSystem.map`, `ampU_conj_mulHom`,
  `ampU_conj_diracCalc`, `map_ampU_conj_comp_diracSum`, `isLift_ampU_conj`, `diracClass_conj`.
* Item 2 (coefficient change): `CliffordSystem.coeff`, `coeffHom` (`ρ'`), `coeffHom_mulHom`,
  `coeffHom_diracCalc`, `coeffHom_mem_compacts`, `map_coeffHom_comp_diracSum`, `isLift_coeff`,
  `diracClass_coeff` (`∂_{δ'}(Ψ') = K.map ρ ∂_δ(Ψ)`).
* Item 3 (homotopy): `diracClass_eq_of_homotopy`.
* Item 4 (additivity): `CliffordSystem.sum`, `sumC0` (`Ψ ⊕ Ψ'`), `sumU_conj_mulHom_sumC0`,
  `sumU_conj_diracCalc`, `map_sumU_conj_comp_diracSum`, `diracClass_sum`.
* Item 5 (constant factors): `starConst` (`Ψ ⋆ Θ`), `starConst_mem_commutant`,
  `starConst_mem_compacts`, `thetaCommutant` (`K^G`, `G = Θ(𝒮)_hom`),
  `exists_isLift_thetaCommutant`, `liftStarConst` (`χ_t ⋆ (1 ⊗ Θ)`), `isLift_liftStarConst`,
  `diracClass_starConst`.

## Relation to the Dirac morphism

`diracSumK_eq_comp` / `diracClass_eq_cayleyClass_comp`: if `ψ : A' → C₀(ℝᵏ, 𝓛_C(F))` takes
values in `𝓛_C(F)^δ ∩ 𝒦_C(F)` and `d : 𝒮 ⊗̂ A' ⇢ 𝒦_C(L²(ℝᵏ) ⊗ F)` is the suspended asymptotic
morphism with `d(f ⊗̂ a) = [f(D_t) M_{ψ(a)_t}]` (for instance the one of
`CliffordSystem.exists_suspAsymptoticHom`), then for every graded ⋆-homomorphism `Φ : 𝒮 → A'`
`σ^{ψ ∘ Φ} = d ∘ (id ⊗̂ Φ) ∘ Δ`, hence `∂_δ(ψ ∘ Φ) = [L²(ℝᵏ) ⊗ F, d ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄`. This is
the unamplified form (`H = ℂ`) of the unified formula `suspKMap_mk`; its hypothesis `hd` is
exactly `diracMorphism_spec` of `Bott/DiracMorphism.lean`. For the values
`suspKMap_mk d H Φ = [H ⊗ (L²(ℝᵏ) ⊗ F), d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄` on other carriers,
`cayleyClass_eq_diracClass_of_unitary` identifies a Cayley class on any carrier `G` with a Dirac
class, given an even unitary `U : G ≅ L²(ℝᵏ) ⊗ F'` carrying the homomorphism to `σ^Ψ` in
`𝔄 𝓛`. The identification of `(d_{n,A})_*[Ψ]_n` itself (vault `dirac_asymptotic_morphism`, value
formula) needs the amplification `ampSusp` and the Clifford family classes and is not done here.

## Deviations

* Lifts are parametrized by `T = [1, ∞)` (`t₀ = 1`, the project convention of
  `CStarAlgebra/AsymptoticAlgebra.lean`); a vault lift `(χ_t)_{t ≥ t₀}` is extended by `χ_{t₀}`.
* `k = 0` is allowed (the vault assumes `k ≥ 1`; nothing here uses it).
* The operator identities for `f(D_t)` (`ampU_conj_diracCalc`, `coeffHom_diracCalc`,
  `sumU_conj_diracCalc`) assume `0 < t` (the parameter of the asymptotic algebra is `t ≥ 1`;
  for `t ≤ 0` `f(D_t)` is a junk value in `Bott/ModuleDirac.lean`).
* `𝒦`-valued maps are `𝓛`-valued maps with a membership hypothesis (`hK`), as in
  `Bott/ModuleDirac.lean`; "`G` graded-commutes with `δ_j`" is `S ∈ δ.commutant` and
  "`G` graded-commutes with `Ψ(f)(x)`" is `GradedCommutesWith (Ψ f x) S` (the relation of
  `GradedSubalgebra.mem_gradedCommutant`).
* In `dirac_class_properties` the derived data (`hc'`, `hK'`: values of the new `Ψ'` in the
  commutant / in the compacts) are hypotheses of the class statements (they are propositions, so
  this is no restriction); they are proved separately (`conj_comp_mem_commutant`,
  `coeff_comp_mem_compacts`, `sumC0_mem_commutant`, `starConst_mem_compacts`, …).
* Item 2: `F' = F ⊗_ρ C'` is `F ⊗_[leftMulHom.comp ρ] C'`, `ρ_*` is `K.map ρ`.
* Item 4: the direct sum `δ ⊕ δ'`, `Ψ ⊕ Ψ'` are built with `blockDiagHom`. The vault's clause
  "`(χ_t ⊕ χ'_t)` corresponds to a lift of `σ^{Ψ⊕Ψ'}`" is not formalized as a statement; the
  class identity is proved from `map_sumU_conj_comp_diracSum` (`σ^{Ψ⊕Ψ'} ↔ σ^Ψ ⊕ σ^{Ψ'}`) and
  `cayleyClass_add`.
* Item 5: "values graded-commute with every `Ψ(f)(x)`" is
  `∀ x, GradedHom.GradedCommute (C0.evFamily Ψ x) Θ`, "with every `δ_j`" is
  `∀ f, Θ f ∈ δ.commutant`. The identity `σ^{Ψ⋆Θ} = σ^Ψ ⋆ ϑ` of the vault proof is checked on
  the generators `u, v` directly (no associativity of graded sums needed).
* Homotopy invariance (properties, item 3) is proved through `cayleyClass_eq_of_homotopy` (the
  asymptotic graded sums depend continuously on the parameter), instead of the vault's concordance
  over `C[0,1]`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction Topology ComplexOrder

open Filter

noncomputable section

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory HilbTensor

universe u

variable {k : ℕ}
variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]

/-- `L²(ℝᵏ) ⊗ F` as a bundled graded Hilbert `C`-module. -/
abbrev L2FG (C : Type u) [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [Grading C] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
    [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F] (k : ℕ) : GHilb C :=
  GHilb.of (A := C) (L2F C F k)

/-! ### Generalities -/

/-- A bounded path with values in a closed graded subalgebra `S` defines an element of `𝔄 S`. -/
lemma mk_mem_range_map_subalgebra {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    (S : GradedSubalgebra X) (p : Ray →ᵇ X) (hp : ∀ t, p t ∈ S) :
    AsymptoticAlgebra.mk _ p ∈ Set.range (AsymptoticAlgebra.map S.incl) := by
  let p' : Ray →ᵇ S.Carrier := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => S.of (p t) (hp t)) (GradedSubalgebra.continuous_iff.2 p.continuous) ‖p‖
    (fun t => p.norm_coe_le_norm t)
  refine ⟨AsymptoticAlgebra.mk _ p', ?_⟩
  rw [AsymptoticAlgebra.map_mk]
  rfl

/-- For an even `s`, `s T = T s` gives graded commutation of `T` with `s`. -/
lemma gradedCommutesWith_of_isEven {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] {T s : L}
    (hs : IsEven s) (h : s * T = T * s) : GradedCommutesWith T s :=
  (GradedCommutesWith.iff_of_isEven hs).2 h.symm

/-- For an odd `s`, `s ε(T) = T s` gives graded commutation of `T` with `s`. -/
lemma gradedCommutesWith_of_isOdd {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] {T s : L}
    (hs : IsOdd s) (h : s * grading T = T * s) : GradedCommutesWith T s :=
  (GradedCommutesWith.iff_of_isOdd hs).2 h.symm

/-- The range of `𝔄 ι` for an injective `ι`, as a closed ⋆-subalgebra. -/
lemma isClosed_range_map {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra D'] [Grading D'] (ι : D →⋆ᵍ D') (hι : Function.Injective ι) :
    IsClosed ((NonUnitalStarAlgHom.range (AsymptoticAlgebra.map ι).toNonUnitalStarAlgHom :
      NonUnitalStarSubalgebra ℂ (𝔄 D')) : Set (𝔄 D')) :=
  ((AsymptoticAlgebra.map ι).isometry
    (AsymptoticAlgebra.map_injective ι hι)).isClosedEmbedding.isClosed_range

/-- Graded ⋆-homomorphisms into `𝔄 D` are determined by their images in `𝔄 D'` under `𝔄 ι`, for
injective `ι`. -/
lemma map_comp_injective {A D D' : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D'] [Grading D']
    (ι : D →⋆ᵍ D') (hι : Function.Injective ι) {χ χ' : A →⋆ᵍ 𝔄 D}
    (h : (AsymptoticAlgebra.map ι).comp χ = (AsymptoticAlgebra.map ι).comp χ') : χ = χ' :=
  GradedHom.ext fun a => AsymptoticAlgebra.map_injective ι hι (DFunLike.congr_fun h a)

/-- `IsLift` can be checked after an injective map: `χt` lifts `χ` iff `ι ∘ χt` lifts `𝔄 ι ∘ χ`. -/
lemma isLift_map_iff {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra D'] [Grading D'] (ι : D →⋆ᵍ D') (hι : Function.Injective ι)
    (χt : 𝒮 →⋆ᵍ (Ray →ᵇ D)) (χ : 𝒮 →⋆ᵍ 𝔄 D) :
    IsLift ((BoundedPath.map ι).comp χt) ((AsymptoticAlgebra.map ι).comp χ) ↔ IsLift χt χ := by
  refine ⟨fun h => map_comp_injective ι hι ?_, fun h => h.map ι⟩
  refine GradedHom.ext fun f => ?_
  have h1 := DFunLike.congr_fun h f
  change AsymptoticAlgebra.mk _ (BoundedPath.map ι (χt f)) = AsymptoticAlgebra.map ι (χ f) at h1
  change AsymptoticAlgebra.map ι (AsymptoticAlgebra.mk _ (χt f)) = AsymptoticAlgebra.map ι (χ f)
  rw [AsymptoticAlgebra.map_mk]
  exact h1

/-- An isometric graded ⋆-homomorphism `𝔄 ι` reflects continuity. -/
lemma continuous_of_continuous_map {X D D' : Type*} [TopologicalSpace X]
    [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D'] [Grading D']
    (ι : D →⋆ᵍ D') (hι : Function.Injective ι) {g : X → 𝔄 D}
    (hg : Continuous fun s => AsymptoticAlgebra.map ι (g s)) : Continuous g :=
  ((AsymptoticAlgebra.map ι).isometry
    (AsymptoticAlgebra.map_injective ι hι)).isEmbedding.isInducing.continuous_iff.2 hg

/-! ### Item 2: the algebra `K^G` -/

variable (k) in
/-- Vault `dirac_class_well_defined`, item 2: for a set `G ⊆ 𝓛_C(F)` of homogeneous operators
closed under adjoints, `K^G = {X ∈ 𝒦_C(L²(ℝᵏ) ⊗ F) | X graded-commutes with 1 ⊗ S, S ∈ G}`, a
closed graded ⋆-subalgebra of `𝓛_C(L²(ℝᵏ) ⊗ F)`. -/
def compactCommutant (G : Set 𝓛[C](F)) (hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S)
    (hstar : ∀ S ∈ G, star S ∈ G) : GradedSubalgebra 𝓛[C](L2F C F k) :=
  (GradedSubalgebra.gradedCommutant (idT (k := k) '' G)
    (by
      rintro _ ⟨S, hS, rfl⟩
      rcases hhom S hS with h | h
      · exact Or.inl ((idT_grading S).symm.trans (congrArg idT h))
      · exact Or.inr ((idT_grading S).symm.trans ((congrArg idT h).trans (idT_neg S))))
    (fun _ ⟨S, hS, hS'⟩ => Or.inl ⟨star S, hstar S hS, hS' ▸ idT_star S⟩)).infIdeal
    𝒦[C](L2F C F k)

lemma mem_compactCommutant {G : Set 𝓛[C](F)} {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S}
    {hstar : ∀ S ∈ G, star S ∈ G} {X : 𝓛[C](L2F C F k)} :
    X ∈ compactCommutant k G hhom hstar ↔
      (∀ S ∈ G, GradedCommutesWith X (idT S)) ∧ X ∈ 𝒦[C](L2F C F k) := by
  refine ⟨fun h => ⟨fun S hS => h.1 _ ⟨S, hS, rfl⟩, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  rintro _ ⟨S, hS, rfl⟩
  exact h.1 S hS

namespace CliffordSystem

variable (δ : CliffordSystem k C F)

/-! ### Item 1: the asymptotic graded sum `σ^Ψ` -/

/-- Vault `dirac_class_well_defined`, item 1: `φ^D(f) = [t ↦ f(D_t)]` and
`φ^Ψ(f) = [t ↦ M_{Ψ(f)_t}]` graded-commute (for `Ψ` with values in `𝓛_C(F)^δ`). -/
theorem gradedCommute_diracAsymp_fieldAsymp (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)))
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) :
    GradedHom.GradedCommute δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp Ψ) :=
  δ.gradedCommute_diracAsymp_mulAsymp_comp Ψ hc

/-- Vault `dirac_class_well_defined`, item 1: the **asymptotic graded sum**
`σ^Ψ = φ^D ⋆ φ^Ψ : 𝒮 → 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)`. -/
def diracSum (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant) :
    𝒮 →⋆ᵍ 𝔄 𝓛[C](L2F C F k) :=
  gradedSum δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp Ψ)
    (δ.gradedCommute_diracAsymp_fieldAsymp Ψ hc)

/-- `σ^Ψ` depends only on `δ` and `Ψ` (not on the commutation proof). -/
lemma diracSum_congr {δ δ' : CliffordSystem k C F} (hδ : δ = δ')
    {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ = Ψ') (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) : δ.diracSum Ψ hc = δ'.diracSum Ψ' hc' := by
  subst hδ hΨ
  rfl

end CliffordSystem

/-- Graded commutation with a homogeneous `s` is multiplicative in the left factor. -/
lemma gradedCommutesWith_mul {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] {X Y s : L}
    (hs : IsEven s ∨ IsOdd s) (hX : GradedCommutesWith X s) (hY : GradedCommutesWith Y s) :
    GradedCommutesWith (X * Y) s := by
  rcases hs with he | ho
  · rw [GradedCommutesWith.iff_of_isEven he] at hX hY ⊢
    rw [mul_assoc, hY, ← mul_assoc, hX, mul_assoc]
  · rw [GradedCommutesWith.iff_of_isOdd ho] at hX hY ⊢
    rw [mul_assoc, hY, ← mul_assoc, hX, mul_assoc, map_mul]

lemma isEven_idT {S : 𝓛[C](F)} (h : IsEven S) : IsEven (idT (k := k) S) :=
  (idT_grading S).symm.trans (congrArg idT h)

lemma isOdd_idT {S : 𝓛[C](F)} (h : IsOdd S) : IsOdd (idT (k := k) S) :=
  (idT_grading S).symm.trans ((congrArg idT h).trans (idT_neg S))

/-- Vault `module_dirac_estimates`, item 6, in graded-commutator form: `M_h` graded-commutes
with `1 ⊗ S` for homogeneous `S` graded-commuting with all values of `h`. -/
theorem gradedCommutesWith_mulHom_idT {S : 𝓛[C](F)} (hS : IsEven S ∨ IsOdd S)
    (h : C₀(Rk k, 𝓛[C](F))) (hh : ∀ x, GradedCommutesWith (h x) S) :
    GradedCommutesWith (mulHom h) (idT (k := k) S) := by
  rcases hS with he | ho
  · exact gradedCommutesWith_of_isEven (isEven_idT he) (idT_mul_mulHom_of_commute S h fun x =>
      ((GradedCommutesWith.iff_of_isEven he).1 (hh x)).symm)
  · refine gradedCommutesWith_of_isOdd (isOdd_idT ho) ?_
    have := idT_mul_mulHom_of_gradedCommute (k := k) S (grading h) fun x => by
      change S * grading (h x) = grading (grading (h x)) * S
      rw [Grading.grading_grading]
      exact ((GradedCommutesWith.iff_of_isOdd ho).1 (hh x)).symm
    rwa [GradedHom.map_grading mulHom h, Grading.grading_grading] at this

namespace CliffordSystem

variable (δ : CliffordSystem k C F)

/-- Vault `module_dirac_estimates`, item 6, in graded-commutator form: `f(D_t)` graded-commutes
with `1 ⊗ S` for homogeneous `S ∈ 𝓛_C(F)^δ`. -/
theorem gradedCommutesWith_diracCalc_idT {S : 𝓛[C](F)} (hS : S ∈ δ.commutant)
    (hSh : IsEven S ∨ IsOdd S) (t : ℝ) (f : 𝒮) :
    GradedCommutesWith (δ.diracCalc t f) (idT (k := k) S) := by
  rcases hSh with he | ho
  · refine gradedCommutesWith_of_isEven (isEven_idT he) ?_
    refine δ.idT_mul_diracCalc_of_commute S (fun j => ?_) t f
    have := hS j
    rwa [he.grading_eq] at this
  · refine gradedCommutesWith_of_isOdd (isOdd_idT ho) ?_
    have hS' : ∀ j, S * δ.δ j = -(δ.δ j * S) := fun j => by
      rw [hS j, ho.grading_eq, mul_neg]
    have := δ.idT_mul_diracCalc_of_anticommute S hS' t (grading f)
    rwa [GradedHom.map_grading, Grading.grading_grading] at this

variable (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
  (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))

include hK in
/-- Vault `dirac_class_well_defined`, item 2: `σ^Ψ` takes values in the image of `𝔄(K^G)` in
`𝔄 L`, for every set `G` of homogeneous operators closed under adjoints which graded-commute with
the `δ_j` and with all values `Ψ(f)(x)`. -/
theorem diracSum_mem_range_compactCommutant {G : Set 𝓛[C](F)}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hGδ : ∀ S ∈ G, S ∈ δ.commutant) (hGΨ : ∀ S ∈ G, ∀ f x, GradedCommutesWith (Ψ f x) S)
    (f : 𝒮) :
    δ.diracSum Ψ hc f ∈
      Set.range (AsymptoticAlgebra.map (compactCommutant k G hhom hstar).incl) := by
  refine gradedSum_mem _ _ _ _ (isClosed_range_map _ GradedSubalgebra.incl_injective)
    (fun a b => ?_) f
  have hmem : ∀ t : Ray, δ.diracCalc t a * mulHom (dil t (Ψ b)) ∈
      compactCommutant k G hhom hstar := fun t => by
    have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos t.2
    refine mem_compactCommutant.2 ⟨fun S hS => gradedCommutesWith_mul
      ((hhom S hS).imp isEven_idT isOdd_idT)
      (δ.gradedCommutesWith_diracCalc_idT (hGδ S hS) (hhom S hS) t a)
      (gradedCommutesWith_mulHom_idT (hhom S hS) _ fun x => ?_), ?_⟩
    · obtain ⟨y, hy⟩ := exists_dil_apply_eq (t : ℝ) (Ψ b) x
      rw [hy]
      exact hGΨ S hS b y
    · exact δ.diracCalc_mul_mulHom_mem_compacts ht a (dil t (Ψ b)) fun x => by
        obtain ⟨y, hy⟩ := exists_dil_apply_eq (t : ℝ) (Ψ b) x
        rw [hy]
        exact hK b y
  have e : δ.diracAsymp a * (mulAsymp (C := C) (F := F) (k := k)).comp Ψ b =
      AsymptoticAlgebra.mk _
        (BoundedPath.ofHomFamily (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray a *
        BoundedPath.ofHomFamily (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp
          (dil t)) continuous_mulHom_dil_ray (Ψ b)) :=
    (map_mul (AsymptoticAlgebra.mk _) _ _).symm
  rw [e]
  exact mk_mem_range_map_subalgebra _ _ hmem

include hK in
/-- Vault `dirac_class_well_defined`, item 2: `σ^Ψ` has a lift consisting of graded
⋆-homomorphisms `χ_t : 𝒮 → K^G`. -/
theorem exists_isLift_compactCommutant {G : Set 𝓛[C](F)}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    (hGδ : ∀ S ∈ G, S ∈ δ.commutant) (hGΨ : ∀ S ∈ G, ∀ f x, GradedCommutesWith (Ψ f x) S) :
    ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ (compactCommutant k G hhom hstar).Carrier),
      IsLift ((BoundedPath.map (compactCommutant k G hhom hstar).incl).comp χt)
        (δ.diracSum Ψ hc) := by
  obtain ⟨σ', hσ'⟩ := AsymptoticAlgebra.exists_map_comp_eq _ GradedSubalgebra.incl_injective _
    (δ.diracSum_mem_range_compactCommutant Ψ hc hK hGδ hGΨ)
  obtain ⟨χt, hχt⟩ := exists_isLift σ'
  exact ⟨χt, hσ' ▸ hχt.map _⟩

/-! ### Item 3 and the Dirac class -/

include hK in
/-- `σ^Ψ` takes values in the image of `𝔄 K` (vault `dirac_class_well_defined`, item 2 with
`G = ∅`; directly from `module_dirac_estimates`, item 3). -/
theorem diracSum_mem_range_compacts (f : 𝒮) :
    δ.diracSum Ψ hc f ∈ Set.range (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl) :=
  gradedSum_mem _ _ _ _ (isClosed_range_map _ (ClosedStarIdeal.incl_injective _))
    (fun a b => δ.diracAsymp_mul_mulAsymp_mem a (Ψ b) (hK b)) f

include hK in
/-- Vault `asymptotic_algebra_of_subalgebras`, item 3: `σ^Ψ` factors through `𝔄 K`. -/
theorem exists_diracSumK : ∃ σK : 𝒮 →⋆ᵍ 𝔄 𝒦[C](L2FG C F k),
    (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp σK = δ.diracSum Ψ hc :=
  AsymptoticAlgebra.exists_map_comp_eq _ (ClosedStarIdeal.incl_injective _) _
    (δ.diracSum_mem_range_compacts Ψ hc hK)

/-- `σ^Ψ` as a graded ⋆-homomorphism `𝒮 → 𝔄 𝒦_C(L²(ℝᵏ) ⊗ F)`. -/
def diracSumK : 𝒮 →⋆ᵍ 𝔄 𝒦[C](L2FG C F k) := (δ.exists_diracSumK Ψ hc hK).choose

theorem map_incl_comp_diracSumK :
    (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp (δ.diracSumK Ψ hc hK) =
      δ.diracSum Ψ hc :=
  (δ.exists_diracSumK Ψ hc hK).choose_spec

/-- A lift of `σ^Ψ` with values in `K` is the same as a lift of `σ^Ψ : 𝒮 → 𝔄 K` (vault
`dirac_class_well_defined_proof`, item 3). -/
theorem isLift_diracSumK_iff (χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))) :
    IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc) ↔
      IsLift χt (δ.diracSumK Ψ hc hK) := by
  rw [← δ.map_incl_comp_diracSumK Ψ hc hK]
  exact isLift_map_iff _ (ClosedStarIdeal.incl_injective _) χt _

include hK in
/-- Lifts of `σ^Ψ` with values in `K` exist. -/
theorem exists_isLift_compacts : ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k)),
    IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc) := by
  obtain ⟨χt, h⟩ := exists_isLift (δ.diracSumK Ψ hc hK)
  exact ⟨χt, (δ.isLift_diracSumK_iff Ψ hc hK χt).2 h⟩

/-- A lift with values in `K^G` is a lift with values in `K`. -/
theorem isLift_compacts_of_compactCommutant {G : Set 𝓛[C](F)}
    {hhom : ∀ S ∈ G, IsEven S ∨ IsOdd S} {hstar : ∀ S ∈ G, star S ∈ G}
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (compactCommutant k G hhom hstar).Carrier)}
    (h : IsLift ((BoundedPath.map (compactCommutant k G hhom hstar).incl).comp χt)
      (δ.diracSum Ψ hc)) :
    IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp
      ((BoundedPath.map (GradedSubalgebra.infIdealToIdeal _ _)).comp χt)) (δ.diracSum Ψ hc) :=
  h

include hK in
/-- Vault `dirac_class_well_defined`, item 3: for any two lifts `(χ_t)`, `(χ'_t)` of `σ^Ψ` with
values in `K` and any `t, t'`, the cycles `(L²(ℝᵏ) ⊗ F, χ_t)` and `(L²(ℝᵏ) ⊗ F, χ'_{t'})` are
equivalent. -/
theorem liftCycle_equiv_of_isLift {χt χt' : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))}
    (h : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc))
    (h' : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt') (δ.diracSum Ψ hc))
    (t t' : Ray) : Cycle.Equiv (liftCycle (L2FG C F k) χt t) (liftCycle (L2FG C F k) χt' t') :=
  liftCycle_equiv ((δ.isLift_diracSumK_iff Ψ hc hK χt).1 h)
    ((δ.isLift_diracSumK_iff Ψ hc hK χt').1 h') t t'

/-- Vault `dirac_class`: the **Dirac class** `∂_δ(Ψ) = [L²(ℝᵏ) ⊗ F, χ_t] ∈ K(C)`, the Cayley class
of `σ^Ψ = φ^D ⋆ φ^Ψ : 𝒮 → 𝔄 𝒦_C(L²(ℝᵏ) ⊗ F)`. -/
def diracClass : K C := cayleyClass (L2FG C F k) (δ.diracSumK Ψ hc hK)

/-- Vault `dirac_class` / `dirac_class_well_defined`, item 3: the Dirac class is computed by every
lift of `σ^Ψ` with values in `K`, at every time `t`. -/
theorem diracClass_eq {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))}
    (h : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc))
    (t : Ray) : δ.diracClass Ψ hc hK = K.mk (liftCycle (L2FG C F k) χt t) :=
  cayleyClass_eq ((δ.isLift_diracSumK_iff Ψ hc hK χt).1 h) t

/-- The Dirac class only depends on `Ψ` (not on the membership proofs). -/
theorem diracClass_congr {Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ = Ψ')
    (hc' : ∀ f x, Ψ' f x ∈ δ.commutant) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F)) :
    δ.diracClass Ψ hc hK = δ.diracClass Ψ' hc' hK' := by
  subst hΨ; rfl

omit hK hc in
/-- The Dirac class only depends on `δ` and `Ψ` (not on the membership proofs). -/
theorem diracClass_congr₂ {δ δ' : CliffordSystem k C F} (hδ : δ = δ')
    {Ψ Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hΨ : Ψ = Ψ')
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F)) :
    δ.diracClass Ψ hc hK = δ'.diracClass Ψ' hc' hK' := by
  subst hδ hΨ
  rfl

/-! ### Relation to the suspended Dirac morphism -/

/-- `σ^{ψ ∘ Φ} = d ∘ (id ⊗̂ Φ) ∘ Δ` for a suspended asymptotic morphism `d : 𝒮 ⊗̂ A' ⇢ K` with
`d(f ⊗̂ a) = [f(D_t) M_{ψ(a)_t}]` (e.g. the one of `CliffordSystem.exists_suspAsymptoticHom`):
the unamplified form of the unified formula of `suspKMap_mk`. -/
theorem diracSumK_eq_comp {A' : Type*} [NonUnitalCStarAlgebra A'] [Grading A']
    (ψ : A' →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hψc : ∀ a x, ψ a x ∈ δ.commutant)
    (d : SuspAsymptoticHom A' 𝒦[C](L2FG C F k))
    (hd : (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp d =
      MaxGradedTensor.lift δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp ψ)
        (δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hψc))
    (Φ : 𝒮 →⋆ᵍ A') (hc : ∀ f x, ψ.comp Φ f x ∈ δ.commutant)
    (hK : ∀ f x, ψ.comp Φ f x ∈ 𝒦[C](F)) :
    δ.diracSumK (ψ.comp Φ) hc hK =
      (d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) Φ)).comp Δ := by
  refine map_comp_injective _ (ClosedStarIdeal.incl_injective _) ?_
  rw [δ.map_incl_comp_diracSumK]
  calc δ.diracSum (ψ.comp Φ) hc
      = (MaxGradedTensor.lift (δ.diracAsymp.comp (GradedHom.id 𝒮))
          (((mulAsymp (C := C) (F := F) (k := k)).comp ψ).comp Φ)
          ((δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hψc).comp _ _)).comp Δ := rfl
    _ = ((MaxGradedTensor.lift δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp ψ)
          (δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hψc)).comp
            (MaxGradedTensor.map (GradedHom.id 𝒮) Φ)).comp Δ := by
        rw [MaxGradedTensor.lift_comp_map]
    _ = (((AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp d).comp
            (MaxGradedTensor.map (GradedHom.id 𝒮) Φ)).comp Δ := by rw [hd]
    _ = _ := rfl

/-- The Dirac class of `ψ ∘ Φ` is the Cayley class of `d ∘ (id ⊗̂ Φ) ∘ Δ` (see
`diracSumK_eq_comp`). -/
theorem diracClass_eq_cayleyClass_comp {A' : Type*} [NonUnitalCStarAlgebra A'] [Grading A']
    (ψ : A' →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hψc : ∀ a x, ψ a x ∈ δ.commutant)
    (d : SuspAsymptoticHom A' 𝒦[C](L2FG C F k))
    (hd : (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp d =
      MaxGradedTensor.lift δ.diracAsymp ((mulAsymp (C := C) (F := F) (k := k)).comp ψ)
        (δ.gradedCommute_diracAsymp_mulAsymp_comp ψ hψc))
    (Φ : 𝒮 →⋆ᵍ A') (hc : ∀ f x, ψ.comp Φ f x ∈ δ.commutant)
    (hK : ∀ f x, ψ.comp Φ f x ∈ 𝒦[C](F)) :
    δ.diracClass (ψ.comp Φ) hc hK =
      cayleyClass (L2FG C F k) ((d.comp (MaxGradedTensor.map (GradedHom.id 𝒮) Φ)).comp Δ) :=
  congrArg (cayleyClass (L2FG C F k)) (δ.diracSumK_eq_comp ψ hψc d hd Φ hc hK)

/-- The hom-level identity behind `cayleyClass_eq_diracClass_of_unitary`: transporting `χ` along
`U` gives `σ^Ψ` in `𝔄 K`. -/
theorem map_embCompacts_comp_eq_diracSumK {G : GHilb C} (U : EvenUnitary C G (L2F C F k))
    (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[C](G))
    (h : (AsymptoticAlgebra.map (U.conj.comp (𝒦[C](G)).incl)).comp χ = δ.diracSum Ψ hc) :
    (AsymptoticAlgebra.map U.toIsometry.embCompacts).comp χ = δ.diracSumK Ψ hc hK := by
  have hincl : (𝒦[C](L2FG C F k)).incl.comp U.toIsometry.embCompacts =
      U.conj.comp (𝒦[C](G)).incl :=
    GradedHom.ext fun K => EvenUnitary.embCompacts_toIsometry _ K
  refine map_comp_injective _ (ClosedStarIdeal.incl_injective _) ?_
  calc (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp
        ((AsymptoticAlgebra.map U.toIsometry.embCompacts).comp χ)
      = ((AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl).comp
          (AsymptoticAlgebra.map U.toIsometry.embCompacts)).comp χ := rfl
    _ = (AsymptoticAlgebra.map ((𝒦[C](L2FG C F k)).incl.comp
          U.toIsometry.embCompacts)).comp χ :=
        congrArg (fun r => GradedHom.comp r χ) (AsymptoticAlgebra.map_comp_map _ _)
    _ = (AsymptoticAlgebra.map (U.conj.comp (𝒦[C](G)).incl)).comp χ :=
        congrArg (fun r => GradedHom.comp (AsymptoticAlgebra.map r) χ) hincl
    _ = δ.diracSum Ψ hc := h
    _ = _ := (δ.map_incl_comp_diracSumK Ψ hc hK).symm

/-- Carrier-independent form of the Dirac class: if `χ : 𝒮 → 𝔄 𝒦_C(G)` becomes `σ^Ψ` after
conjugation by an even unitary `U : G → L²(ℝᵏ) ⊗ F`, then `[G, χ]_𝔄 = ∂_δ(Ψ)`. (This is the form
in which unified-construction values `suspKMap_mk`, on carriers `H ⊗ (L²(ℝᵏ) ⊗ F)`, are identified
with Dirac classes.) -/
theorem cayleyClass_eq_diracClass_of_unitary {G : GHilb C} (U : EvenUnitary C G (L2F C F k))
    (χ : 𝒮 →⋆ᵍ 𝔄 𝒦[C](G))
    (h : (AsymptoticAlgebra.map (U.conj.comp (𝒦[C](G)).incl)).comp χ = δ.diracSum Ψ hc) :
    cayleyClass G χ = δ.diracClass Ψ hc hK := by
  have key := δ.map_embCompacts_comp_eq_diracSumK Ψ hc hK U χ h
  calc cayleyClass G χ
      = cayleyClass (L2FG C F k) ((AsymptoticAlgebra.map U.toIsometry.embCompacts).comp χ) :=
        (cayleyClass_embCompacts (B := C) (G := G) (G' := L2FG C F k) U.toIsometry χ).symm
    _ = δ.diracClass Ψ hc hK := congrArg (cayleyClass (L2FG C F k)) key

/-! ### Properties, item 3: homotopy invariance -/

/-- `s ↦ σ^{Ψ_s}(f)` is continuous if `s ↦ Ψ_s(f)` is. -/
theorem continuous_diracSum {Z : Type*} [TopologicalSpace Z]
    (Ψ : Z → 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hΨ : ∀ f, Continuous fun s => Ψ s f)
    (hc : ∀ s f x, Ψ s f x ∈ δ.commutant) (f : 𝒮) :
    Continuous fun s => δ.diracSum (Ψ s) (hc s) f :=
  continuous_gradedSum_family (fun _ => δ.diracAsymp)
    (fun s => (mulAsymp (C := C) (F := F) (k := k)).comp (Ψ s))
    (fun s => δ.gradedCommute_diracAsymp_fieldAsymp (Ψ s) (hc s))
    (fun _ b => continuous_const.mul
      ((mulAsymp (C := C) (F := F) (k := k)).continuous.comp (hΨ b))) f

/-- `s ↦ σ^{Ψ_s}(f) ∈ 𝔄(𝒦)` is continuous if `s ↦ Ψ_s(f)` is. -/
theorem continuous_diracSumK {Z : Type*} [TopologicalSpace Z]
    (Ψ : Z → 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hΨ : ∀ f, Continuous fun s => Ψ s f)
    (hc : ∀ s f x, Ψ s f x ∈ δ.commutant) (hK : ∀ s f x, Ψ s f x ∈ 𝒦[C](F)) (f : 𝒮) :
    Continuous fun s => δ.diracSumK (Ψ s) (hc s) (hK s) f :=
  continuous_of_continuous_map _ (ClosedStarIdeal.incl_injective _) <|
    (continuous_congr fun s => (DFunLike.congr_fun
      (δ.map_incl_comp_diracSumK (Ψ s) (hc s) (hK s)) f).symm).1
      (δ.continuous_diracSum Ψ hΨ hc f)

/-- Vault `dirac_class_properties`, item 3: if `(Ψ_s)_{s ∈ [0,1]}` are data on the same `F` and
`δ` with `s ↦ Ψ_s(f)` norm-continuous, then `∂_δ(Ψ_0) = ∂_δ(Ψ_1)`. -/
theorem diracClass_eq_of_homotopy (Ψ : unitInterval → 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)))
    (hΨ : ∀ f, Continuous fun s => Ψ s f) (hc : ∀ s f x, Ψ s f x ∈ δ.commutant)
    (hK : ∀ s f x, Ψ s f x ∈ 𝒦[C](F)) :
    δ.diracClass (Ψ 0) (hc 0) (hK 0) = δ.diracClass (Ψ 1) (hc 1) (hK 1) :=
  cayleyClass_eq_of_homotopy (L2FG C F k) (fun s => δ.diracSumK (Ψ s) (hc s) (hK s))
    (δ.continuous_diracSumK Ψ hΨ hc hK)

end CliffordSystem

/-- `C₀(ℝᵏ, ρ)` commutes with the dilations: `ρ ∘ h_t = (ρ ∘ h)_t`. -/
lemma C0_map_dil {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [NonUnitalCStarAlgebra D'] [Grading D'] (ρ : D →⋆ᵍ D') (t : ℝ) (h : C₀(Rk k, D)) :
    C0.map ρ (dil t h) = dil t (C0.map ρ h) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [dil, dite_true]
    rfl
  · exact ZeroAtInftyContinuousMap.ext fun x => by
      change ρ (dil t h x) = dil t (C0.map ρ h) x
      rw [dil_apply ht, dil_apply ht]
      rfl

/-! ### Transport of Clifford systems -/

section Transport

variable {C' : Type u} [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  [Grading C']
variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul C'ᵐᵒᵖ F']
  [CStarModule C'ᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C' F']

namespace CliffordSystem

/-- The image `(ρ(δ_1), …, ρ(δ_k))` of a Clifford system under a unital graded
⋆-homomorphism `ρ : 𝓛_C(F) → 𝓛_{C'}(F')`. -/
def map (δ : CliffordSystem k C F) (ρ : 𝓛[C](F) →⋆ᵍ 𝓛[C'](F')) (h1 : ρ 1 = 1) :
    CliffordSystem k C' F' where
  δ j := ρ (δ.δ j)
  isOdd j := IsOdd.map ρ (δ.isOdd j)
  isSelfAdjoint j := by
    rw [IsSelfAdjoint, ← map_star, (δ.isSelfAdjoint j).star_eq]
  anticomm i j := by
    rw [← map_mul, ← map_mul, ← map_add, δ.anticomm]
    split_ifs
    · rw [show (2 : 𝓛[C](F)) = 1 + 1 from one_add_one_eq_two.symm, map_add, h1,
        one_add_one_eq_two]
    · exact map_zero ρ

@[simp] lemma map_δ (δ : CliffordSystem k C F) (ρ : 𝓛[C](F) →⋆ᵍ 𝓛[C'](F')) (h1 : ρ 1 = 1)
    (j : Fin k) : (δ.map ρ h1).δ j = ρ (δ.δ j) := rfl

/-- Unital graded ⋆-homomorphisms map graded commutants of Clifford systems into each other. -/
theorem map_mem_commutant (δ : CliffordSystem k C F) (ρ : 𝓛[C](F) →⋆ᵍ 𝓛[C'](F'))
    (h1 : ρ 1 = 1) {T : 𝓛[C](F)} (hT : T ∈ δ.commutant) : ρ T ∈ (δ.map ρ h1).commutant :=
  fun j => by
    change ρ T * ρ (δ.δ j) = ρ (δ.δ j) * grading (ρ T)
    rw [← map_mul, hT j, map_mul, GradedHom.map_grading]

end CliffordSystem

end Transport

/-- `U 1 U⁻¹ = 1`. -/
lemma EvenUnitary.conj_one' {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Cᵐᵒᵖ E] [CStarModule Cᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule C E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Cᵐᵒᵖ E'] [CStarModule Cᵐᵒᵖ E']
    [CompleteSpace E'] [GradedHilbertModule C E'] (U : EvenUnitary C E E') :
    U.conj (1 : 𝓛[C](E)) = 1 :=
  Adjointable.ext fun y => by
    rw [EvenUnitary.conj_apply]
    exact U.apply_symm_apply y

/-- `W T W⁻¹` is compact for compact `T`. -/
lemma EvenUnitary.conj_mem_compacts {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
    [CompleteSpace E'] [GradedHilbertModule B E'] (W : EvenUnitary B E E') {T : 𝓛[B](E)}
    (hT : T ∈ 𝒦[B](E)) : W.conj T ∈ 𝒦[B](E') := by
  have h := (W.toIsometry.embCompacts ⟨T, hT⟩).2
  rwa [EvenUnitary.embCompacts_toIsometry] at h

/-! ### Properties, item 1: unitary invariance -/

section UnitaryInvariance

variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F']

variable (k) in
/-- Vault `dirac_class_properties`, item 1: the even unitary
`𝕎 = 1 ⊗ W : L²(ℝᵏ) ⊗ F → L²(ℝᵏ) ⊗ F'` (vault `hilbert_space_tensor_carrier_maps`, item 1). -/
abbrev ampU (W : EvenUnitary C F F') : EvenUnitary C (L2F C F k) (L2F C F' k) :=
  moduleUnitary C (L2H k) W

/-- `𝕎 (X ⊗ 1) 𝕎⁻¹ = X ⊗ 1`. -/
theorem ampU_conj_ampl (W : EvenUnitary C F F') (X : L2 k →L[ℂ] L2 k) :
    (ampU k W).conj (ampl X) = ampl (C := C) (F := F') X :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    change moduleUnitary C (L2H k) W (ampl (C := C) (F := F) X (tmul C ξ x)) =
      ampl (C := C) (F := F') X (moduleUnitary C (L2H k) W (tmul C ξ x))
    rw [ampl_tmul, moduleUnitary_tmul, moduleUnitary_tmul, ampl_tmul]

/-- `𝕎 (1 ⊗ T) 𝕎⁻¹ = 1 ⊗ W T W⁻¹`. -/
theorem ampU_conj_idT (W : EvenUnitary C F F') (T : 𝓛[C](F)) :
    (ampU k W).conj (idT T) = idT (W.conj T) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    change moduleUnitary C (L2H k) W (idT T (tmul C ξ x)) =
      idT (W.conj T) (moduleUnitary C (L2H k) W (tmul C ξ x))
    rw [idT_tmul, moduleUnitary_tmul, moduleUnitary_tmul, idT_tmul,
      EvenUnitary.conj_apply_apply]

/-- Vault `dirac_class_properties`, item 1: `𝕎 M_h 𝕎⁻¹ = M_{W h W⁻¹}`. -/
theorem ampU_conj_mulHom (W : EvenUnitary C F F') (h : C₀(Rk k, 𝓛[C](F))) :
    (ampU k W).conj (mulHom h) = mulHom (C0.map W.conj h) := by
  refine induction_elem (P := fun h => (ampU k W).conj (mulHom h) = mulHom (C0.map W.conj h))
    (isClosed_eq ((ampU k W).conj.continuous.comp
        (mulHom (C := C) (F := F) (k := k)).continuous)
      ((mulHom (C := C) (F := F') (k := k)).continuous.comp (C0.map W.conj).continuous))
    (by simp only [map_zero])
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map W.conj (elem φ T) = elem φ (W.conj T) :=
    ZeroAtInftyContinuousMap.ext fun x => map_smul W.conj (φ x) T
  change (ampU k W).conj (mulHom (elem φ T)) = mulHom (C0.map W.conj (elem φ T))
  rw [e, mulHom_elem, mulHom_elem, map_mul, ampU_conj_ampl, ampU_conj_idT]

/-- Vault `dirac_class_properties`, item 1: `𝕎 f(D^δ_t) 𝕎⁻¹ = f(D^{δ'}_t)` for
`δ'_j = W δ_j W⁻¹`. -/
theorem ampU_conj_diracCalc (δ : CliffordSystem k C F) (W : EvenUnitary C F F') {t : ℝ}
    (ht : 0 < t) (f : 𝒮) :
    (ampU k W).conj (δ.diracCalc t f) = (δ.map W.conj (EvenUnitary.conj_one' W)).diracCalc t f := by
  rw [δ.diracCalc_eq ht, (δ.map W.conj (EvenUnitary.conj_one' W)).diracCalc_eq ht, map_add, map_sum,
    ampU_conj_ampl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ampU_conj_ampl, ampU_conj_idT]
  rfl

/-- Vault `dirac_class_properties`, item 1: `Ad W ∘ Ψ` takes values in `𝓛_C(F')^{δ'}`. -/
lemma conj_comp_mem_commutant (δ : CliffordSystem k C F) (W : EvenUnitary C F F')
    {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} (hc : ∀ f x, Ψ f x ∈ δ.commutant) (f : 𝒮) (x : Rk k) :
    (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant :=
  δ.map_mem_commutant _ _ (hc f x)

/-- Vault `dirac_class_properties`, item 1: `Ad W ∘ Ψ` has compact values. -/
lemma conj_comp_mem_compacts (W : EvenUnitary C F F') {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))}
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (f : 𝒮) (x : Rk k) :
    (C0.map W.conj).comp Ψ f x ∈ 𝒦[C](F') :=
  EvenUnitary.conj_mem_compacts W (hK f x)

/-- Vault `dirac_class_properties`, item 1: `𝔄(Ad 𝕎) ∘ σ^Ψ = σ^{Ad W ∘ Ψ}`. -/
theorem map_ampU_conj_comp_diracSum (δ : CliffordSystem k C F) (W : EvenUnitary C F F')
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant) :
    (AsymptoticAlgebra.map (ampU k W).conj).comp (δ.diracSum Ψ hc) =
      (δ.map W.conj (EvenUnitary.conj_one' W)).diracSum ((C0.map W.conj).comp Ψ) hc' := by
  rw [CliffordSystem.diracSum, gradedSum_comp]
  refine gradedSum_congr _ _ (GradedHom.ext fun f => ?_) (GradedHom.ext fun f => ?_)
  · change AsymptoticAlgebra.map _ (AsymptoticAlgebra.mk _ _) = AsymptoticAlgebra.mk _ _
    rw [AsymptoticAlgebra.map_mk]
    exact congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
      ampU_conj_diracCalc δ W (lt_of_lt_of_le one_pos t.2) f)
  · change AsymptoticAlgebra.map _ (AsymptoticAlgebra.mk _ _) = AsymptoticAlgebra.mk _ _
    rw [AsymptoticAlgebra.map_mk]
    exact congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
      (ampU_conj_mulHom W _).trans (congrArg mulHom (C0_map_dil W.conj t (Ψ f))))

/-- The hom-level identity behind unitary invariance: transporting `σ^Ψ` (in `𝔄 K`) along
`𝕎 = 1 ⊗ W` gives `σ^{Ad W ∘ Ψ}`. -/
theorem map_ampU_comp_diracSumK (δ : CliffordSystem k C F) (W : EvenUnitary C F F')
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant)
    (hK' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ 𝒦[C](F')) :
    (AsymptoticAlgebra.map (ampU k W).toIsometry.embCompacts).comp
      (δ.diracSumK Ψ hc hK) =
      (δ.map W.conj (EvenUnitary.conj_one' W)).diracSumK ((C0.map W.conj).comp Ψ) hc' hK' := by
  have hincl : (𝒦[C](L2FG C F' k)).incl.comp (ampU k W).toIsometry.embCompacts =
      (ampU k W).conj.comp (𝒦[C](L2FG C F k)).incl :=
    GradedHom.ext fun K => EvenUnitary.embCompacts_toIsometry _ K
  refine map_comp_injective _ (ClosedStarIdeal.incl_injective _) ?_
  calc (AsymptoticAlgebra.map (𝒦[C](L2FG C F' k)).incl).comp
        ((AsymptoticAlgebra.map (ampU k W).toIsometry.embCompacts).comp (δ.diracSumK Ψ hc hK))
      = ((AsymptoticAlgebra.map (𝒦[C](L2FG C F' k)).incl).comp
          (AsymptoticAlgebra.map (ampU k W).toIsometry.embCompacts)).comp
          (δ.diracSumK Ψ hc hK) := rfl
    _ = (AsymptoticAlgebra.map ((𝒦[C](L2FG C F' k)).incl.comp
          (ampU k W).toIsometry.embCompacts)).comp (δ.diracSumK Ψ hc hK) :=
        congrArg (fun r => GradedHom.comp r (δ.diracSumK Ψ hc hK))
          (AsymptoticAlgebra.map_comp_map _ _)
    _ = (AsymptoticAlgebra.map ((ampU k W).conj.comp (𝒦[C](L2FG C F k)).incl)).comp
          (δ.diracSumK Ψ hc hK) :=
        congrArg (fun r => GradedHom.comp (AsymptoticAlgebra.map r) (δ.diracSumK Ψ hc hK))
          hincl
    _ = ((AsymptoticAlgebra.map (ampU k W).conj).comp
          (AsymptoticAlgebra.map (𝒦[C](L2FG C F k)).incl)).comp (δ.diracSumK Ψ hc hK) :=
        congrArg (fun r => GradedHom.comp r (δ.diracSumK Ψ hc hK))
          (AsymptoticAlgebra.map_comp_map _ _).symm
    _ = (AsymptoticAlgebra.map (ampU k W).conj).comp (δ.diracSum Ψ hc) :=
        congrArg (GradedHom.comp (AsymptoticAlgebra.map (ampU k W).conj))
          (δ.map_incl_comp_diracSumK Ψ hc hK)
    _ = _ := map_ampU_conj_comp_diracSum δ W Ψ hc hc'
    _ = _ := ((δ.map W.conj (EvenUnitary.conj_one' W)).map_incl_comp_diracSumK _ hc' hK').symm

/-- Vault `dirac_class_properties`, item 1 (**unitary invariance**): for an even unitary
`W : F → F'` and `δ'_j = W δ_j W⁻¹`, `∂_{δ'}(Ad W ∘ Ψ) = ∂_δ(Ψ)`. -/
theorem diracClass_conj (δ : CliffordSystem k C F) (W : EvenUnitary C F F')
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant)
    (hK' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ 𝒦[C](F')) :
    (δ.map W.conj (EvenUnitary.conj_one' W)).diracClass ((C0.map W.conj).comp Ψ) hc' hK' =
      δ.diracClass Ψ hc hK := by
  have key := map_ampU_comp_diracSumK δ W Ψ hc hK hc' hK'
  calc (δ.map W.conj (EvenUnitary.conj_one' W)).diracClass ((C0.map W.conj).comp Ψ) hc' hK'
      = cayleyClass (L2FG C F' k) ((AsymptoticAlgebra.map (ampU k W).toIsometry.embCompacts).comp
          (δ.diracSumK Ψ hc hK)) := congrArg (cayleyClass (L2FG C F' k)) key.symm
    _ = δ.diracClass Ψ hc hK :=
      cayleyClass_embCompacts (B := C) (G := L2FG C F k) (G' := L2FG C F' k)
        (ampU k W).toIsometry (δ.diracSumK Ψ hc hK)

/-- Vault `dirac_class_properties`, item 1: if `(χ_t)` lifts `σ^Ψ` with values in `K`, then
`(𝕎 χ_t 𝕎⁻¹)` lifts `σ^{Ad W ∘ Ψ}` with values in `K'`. -/
theorem isLift_ampU_conj (δ : CliffordSystem k C F) (W : EvenUnitary C F F')
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, (C0.map W.conj).comp Ψ f x ∈ (δ.map W.conj (EvenUnitary.conj_one' W)).commutant)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))}
    (h : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc)) :
    IsLift ((BoundedPath.map (𝒦[C](L2FG C F' k)).incl).comp
        ((BoundedPath.map (ampU k W).toIsometry.embCompacts).comp χt))
      ((δ.map W.conj (EvenUnitary.conj_one' W)).diracSum ((C0.map W.conj).comp Ψ) hc') := by
  have h' := h.map (ampU k W).conj
  rw [map_ampU_conj_comp_diracSum δ W Ψ hc hc'] at h'
  have e : (BoundedPath.map (ampU k W).conj).comp
      ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) =
      (BoundedPath.map (𝒦[C](L2FG C F' k)).incl).comp
        ((BoundedPath.map (ampU k W).toIsometry.embCompacts).comp χt) :=
    GradedHom.ext fun f => BoundedContinuousFunction.ext fun s =>
      (EvenUnitary.embCompacts_toIsometry _ (χt f s)).symm
  rwa [e] at h'

end UnitaryInvariance

/-! ### Properties, item 2: coefficient change -/

section CoefficientChange

variable {C' : Type u} [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  [Grading C'] (ρ : C →⋆ᵍ C')

/-- `1 ⊗ 1 = 1` on `E ⊗_ρ C'`. -/
lemma tensorOneHom_one {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Cᵐᵒᵖ E]
    [CStarModule Cᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule C E] :
    InteriorTensor.tensorOneHom (leftMulHom.comp ρ) (1 : 𝓛[C](E)) = 1 :=
  Adjointable.ext fun u => InteriorTensor.eq_of_tmul (leftMulHom.comp ρ)
    (f := fun u => InteriorTensor.tensorOne (leftMulHom.comp ρ) (1 : 𝓛[C](E)) u)
    (g := fun u => u) (InteriorTensor.continuous_tensorOne _ _) continuous_id
    (fun _ _ => Adjointable.map_add _ _ _) (fun _ _ => rfl)
    (fun x y => by rw [InteriorTensor.tensorOne_tmul]; rfl) u

/-- `T ⊗ 1` is compact for compact `T` (vault `graded_interior_tensor_product_structure`, item 3,
with `lance_compacts_on_the_algebra`). -/
lemma tensorOneHom_mem_compacts {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Cᵐᵒᵖ E] [CStarModule Cᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule C E]
    {T : 𝓛[C](E)} (hT : T ∈ 𝒦[C](E)) :
    InteriorTensor.tensorOneHom (leftMulHom.comp ρ) T ∈ 𝒦[C'](E ⊗_[leftMulHom.comp ρ] C') :=
  InteriorTensor.tensorOne_mem_compacts _ (fun a => leftMul_mem_compacts (ρ a)) hT

/-- Vault `dirac_class_properties`, item 2: the Clifford system `δ'_j = δ_j ⊗ 1` on
`F' = F ⊗_ρ C'`. -/
def CliffordSystem.coeff (δ : CliffordSystem k C F) :
    CliffordSystem k C' (F ⊗_[leftMulHom.comp ρ] C') :=
  δ.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) (tensorOneHom_one ρ)

variable (k F) in
/-- Vault `dirac_class_properties`, item 2: `ρ'(X) = U (X ⊗ 1) U⁻¹`, a graded ⋆-homomorphism
`𝓛_C(L²(ℝᵏ) ⊗ F) → 𝓛_{C'}(L²(ℝᵏ) ⊗ F')`, with the even unitary
`U : (L²(ℝᵏ) ⊗ F) ⊗_ρ C' → L²(ℝᵏ) ⊗ F'` of `hilbert_space_tensor_carrier_maps`, item 3. -/
def coeffHom : 𝓛[C](L2F C F k) →⋆ᵍ 𝓛[C'](L2F C' (F ⊗_[leftMulHom.comp ρ] C') k) :=
  (coeffUnitary C (L2H k) F ρ).conj.comp (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))

/-- `ρ'(X ⊗ 1) = X ⊗ 1`. -/
theorem coeffHom_ampl (X : L2 k →L[ℂ] L2 k) :
    coeffHom k F ρ (ampl X) = ampl (C := C') (F := F ⊗_[leftMulHom.comp ρ] C') X :=
  InteriorTensor.conj_eq_of_tmul_tmul_left (scalarHom C F) (leftMulHom.comp ρ) _
    fun ξ x c => by
      change coeffUnitary C (L2H k) F ρ (InteriorTensor.tensorOne (leftMulHom.comp ρ)
          (ampl (C := C) (F := F) X) (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul C ξ x) c)) =
        ampl (C := C') (F := F ⊗_[leftMulHom.comp ρ] C') X
          (coeffUnitary C (L2H k) F ρ (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul C ξ x) c))
      rw [InteriorTensor.tensorOne_tmul, ampl_tmul, coeffUnitary_tmul_tmul,
        coeffUnitary_tmul_tmul, ampl_tmul]

/-- `ρ'(1 ⊗ T) = 1 ⊗ (T ⊗ 1)`. -/
theorem coeffHom_idT (T : 𝓛[C](F)) :
    coeffHom k F ρ (idT T) = idT (InteriorTensor.tensorOneHom (leftMulHom.comp ρ) T) :=
  InteriorTensor.conj_eq_of_tmul_tmul_left (scalarHom C F) (leftMulHom.comp ρ) _
    fun ξ x c => by
      change coeffUnitary C (L2H k) F ρ (InteriorTensor.tensorOne (leftMulHom.comp ρ)
          (idT (k := k) T) (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul C ξ x) c)) =
        idT (InteriorTensor.tensorOne (leftMulHom.comp ρ) T)
          (coeffUnitary C (L2H k) F ρ (InteriorTensor.tmul (leftMulHom.comp ρ) (tmul C ξ x) c))
      rw [InteriorTensor.tensorOne_tmul, idT_tmul, coeffUnitary_tmul_tmul,
        coeffUnitary_tmul_tmul, idT_tmul, InteriorTensor.tensorOne_tmul]

/-- Vault `dirac_class_properties`, item 2: `ρ'(M_h) = M_{h ⊗ 1}`. -/
theorem coeffHom_mulHom (h : C₀(Rk k, 𝓛[C](F))) :
    coeffHom k F ρ (mulHom h) =
      mulHom (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) h) := by
  refine induction_elem (P := fun h => coeffHom k F ρ (mulHom h) =
      mulHom (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) h))
    (isClosed_eq ((coeffHom k F ρ).continuous.comp
        (mulHom (C := C) (F := F) (k := k)).continuous)
      ((mulHom (C := C') (F := F ⊗_[leftMulHom.comp ρ] C') (k := k)).continuous.comp
        (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).continuous))
    (by simp only [map_zero])
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) (elem φ T) =
      elem φ (InteriorTensor.tensorOneHom (leftMulHom.comp ρ) T) :=
    ZeroAtInftyContinuousMap.ext fun x =>
      map_smul (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) (φ x) T
  change coeffHom k F ρ (mulHom (elem φ T)) =
    mulHom (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ)) (elem φ T))
  rw [e, mulHom_elem, mulHom_elem, map_mul, coeffHom_ampl, coeffHom_idT]

/-- Vault `dirac_class_properties`, item 2: `ρ'(f(D^δ_t)) = f(D^{δ'}_t)`. -/
theorem coeffHom_diracCalc (δ : CliffordSystem k C F) {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    coeffHom k F ρ (δ.diracCalc t f) = (δ.coeff ρ).diracCalc t f := by
  rw [δ.diracCalc_eq ht, (δ.coeff ρ).diracCalc_eq ht, map_add, map_sum, coeffHom_ampl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, coeffHom_ampl, coeffHom_idT]
  rfl

/-- `ρ'` maps compact operators to compact operators. -/
theorem coeffHom_mem_compacts {X : 𝓛[C](L2F C F k)} (hX : X ∈ 𝒦[C](L2F C F k)) :
    coeffHom k F ρ X ∈ 𝒦[C'](L2F C' (F ⊗_[leftMulHom.comp ρ] C') k) :=
  EvenUnitary.conj_mem_compacts _ (tensorOneHom_mem_compacts ρ hX)

/-- Vault `dirac_class_properties`, item 2: `(C', F', δ', Ψ')` is again such data (values in the
commutant). -/
lemma coeff_comp_mem_commutant (δ : CliffordSystem k C F) {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))}
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (f : 𝒮) (x : Rk k) :
    (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      (δ.coeff ρ).commutant :=
  δ.map_mem_commutant _ _ (hc f x)

/-- Vault `dirac_class_properties`, item 2: `Ψ'` has compact values. -/
lemma coeff_comp_mem_compacts {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))}
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (f : 𝒮) (x : Rk k) :
    (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      𝒦[C'](F ⊗_[leftMulHom.comp ρ] C') :=
  tensorOneHom_mem_compacts ρ (hK f x)

/-- Vault `dirac_class_properties`, item 2: `𝔄ρ' ∘ σ^Ψ = σ^{Ψ'}`, `Ψ'(f)(x) = Ψ(f)(x) ⊗ 1`. -/
theorem map_coeffHom_comp_diracSum (δ : CliffordSystem k C F)
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      (δ.coeff ρ).commutant) :
    (AsymptoticAlgebra.map (coeffHom k F ρ)).comp (δ.diracSum Ψ hc) =
      (δ.coeff ρ).diracSum
        ((C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ) hc' := by
  rw [CliffordSystem.diracSum, gradedSum_comp]
  refine gradedSum_congr _ _ (GradedHom.ext fun f => ?_) (GradedHom.ext fun f => ?_)
  · exact (AsymptoticAlgebra.map_mk (coeffHom k F ρ) (BoundedPath.ofHomFamily
      (fun t : Ray => δ.diracCalc t) δ.continuous_diracCalc_ray f)).trans
      (congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
        coeffHom_diracCalc ρ δ (lt_of_lt_of_le one_pos t.2) f))
  · exact (AsymptoticAlgebra.map_mk (coeffHom k F ρ) (BoundedPath.ofHomFamily
      (fun t : Ray => (mulHom (C := C) (F := F) (k := k)).comp (dil t))
      continuous_mulHom_dil_ray (Ψ f))).trans
      (congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
        (coeffHom_mulHom ρ _).trans (congrArg mulHom (C0_map_dil _ t (Ψ f)))))

variable (k F) in
/-- `ρ'` restricted to compact operators: `X ↦ U (X ⊗ 1) U⁻¹`,
`𝒦_C(L²(ℝᵏ) ⊗ F) → 𝒦_{C'}(L²(ℝᵏ) ⊗ F')`
(`U ∘ ρ_*`, the pushforward of compacts followed by `U`). -/
def coeffCompactsL2 :
    𝒦[C](L2FG C F k) →⋆ᵍ 𝒦[C'](L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k) :=
  (coeffUnitary C (L2H k) F ρ).toIsometry.embCompacts.comp
    (pushforwardHom ρ (GradedHom.id 𝒦[C](L2FG C F k)))

lemma incl_comp_coeffCompactsL2 :
    (𝒦[C'](L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k)).incl.comp (coeffCompactsL2 k F ρ) =
      (coeffHom k F ρ).comp (𝒦[C](L2FG C F k)).incl :=
  GradedHom.ext fun _ => EvenUnitary.embCompacts_toIsometry _ _

/-- Vault `dirac_class_properties`, item 2: `(ρ' ∘ χ_t)` lifts `σ^{Ψ'}` for every lift `(χ_t)` of
`σ^Ψ` with values in `K`. -/
theorem isLift_coeff (δ : CliffordSystem k C F)
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      (δ.coeff ρ).commutant)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k))}
    (h : IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) (δ.diracSum Ψ hc)) :
    IsLift ((BoundedPath.map (𝒦[C'](L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k)).incl).comp
        ((BoundedPath.map (coeffCompactsL2 k F ρ)).comp χt))
      ((δ.coeff ρ).diracSum
        ((C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ) hc') := by
  have h' := h.map (coeffHom k F ρ)
  rw [map_coeffHom_comp_diracSum ρ δ Ψ hc hc'] at h'
  have e : (BoundedPath.map (coeffHom k F ρ)).comp
      ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp χt) =
      (BoundedPath.map (𝒦[C'](L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k)).incl).comp
        ((BoundedPath.map (coeffCompactsL2 k F ρ)).comp χt) :=
    GradedHom.ext fun f => BoundedContinuousFunction.ext fun s =>
      (DFunLike.congr_fun (incl_comp_coeffCompactsL2 (k := k) (F := F) ρ) (χt f s)).symm
  rwa [e] at h'

/-- Vault `dirac_class_properties`, item 2 (**coefficient change**): for a graded
⋆-homomorphism `ρ : C → C'`, `F' = F ⊗_ρ C'`, `δ'_j = δ_j ⊗ 1` and `Ψ'(f)(x) = Ψ(f)(x) ⊗ 1`,
`∂_{δ'}(Ψ') = ρ_* ∂_δ(Ψ)`. -/
theorem diracClass_coeff (δ : CliffordSystem k C F)
    (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hc' : ∀ f x, (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      (δ.coeff ρ).commutant)
    (hK' : ∀ f x, (C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ f x ∈
      𝒦[C'](F ⊗_[leftMulHom.comp ρ] C')) :
    (δ.coeff ρ).diracClass ((C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ)
      hc' hK' = K.map ρ (δ.diracClass Ψ hc hK) := by
  obtain ⟨χt, hχt⟩ := δ.exists_isLift_compacts Ψ hc hK
  obtain ⟨t, -⟩ : ∃ t : Ray, t = ⟨1, Set.mem_Ici.2 le_rfl⟩ := ⟨_, rfl⟩
  have e2 : (BoundedPath.eval t).comp ((BoundedPath.map (coeffCompactsL2 k F ρ)).comp χt) =
      (coeffUnitary C (L2H k) F ρ).toIsometry.embCompacts.comp
        (pushforwardHom ρ ((BoundedPath.eval t).comp χt)) :=
    GradedHom.ext fun _ => rfl
  calc (δ.coeff ρ).diracClass
        ((C0.map (InteriorTensor.tensorOneHom (leftMulHom.comp ρ))).comp Ψ) hc' hK'
      = K.mk (liftCycle (L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k)
          ((BoundedPath.map (coeffCompactsL2 k F ρ)).comp χt) t) :=
        (δ.coeff ρ).diracClass_eq _ hc' hK' (isLift_coeff ρ δ Ψ hc hc' hχt) t
    _ = K.mk ⟨L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k,
          (coeffUnitary C (L2H k) F ρ).toIsometry.embCompacts.comp
            (pushforwardHom ρ ((BoundedPath.eval t).comp χt))⟩ :=
        congrArg (fun φ => K.mk ⟨L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k, φ⟩) e2
    _ = K.mk ⟨GHilb.of ((L2F C F k) ⊗_[leftMulHom.comp ρ] C'),
          pushforwardHom ρ ((BoundedPath.eval t).comp χt)⟩ :=
        K.mk_embCompacts (G := GHilb.of ((L2F C F k) ⊗_[leftMulHom.comp ρ] C'))
          (G' := L2FG C' (F ⊗_[leftMulHom.comp ρ] C') k)
          (coeffUnitary C (L2H k) F ρ).toIsometry
          (pushforwardHom ρ ((BoundedPath.eval t).comp χt))
    _ = K.map ρ (K.mk (liftCycle (L2FG C F k) χt t)) := rfl
    _ = K.map ρ (δ.diracClass Ψ hc hK) := congrArg (K.map ρ) (δ.diracClass_eq Ψ hc hK hχt t).symm

end CoefficientChange

/-! ### Properties, item 5: constant factors -/

section ConstantFactors

/-- `GradedCommute φ ψ` gives graded commutation of every `φ(a)` with every homogeneous `ψ(b)`. -/
lemma gradedCommutesWith_of_gradedCommute {A B L : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra L] [Grading L]
    {φ : A →⋆ᵍ L} {ψ : B →⋆ᵍ L} (h : GradedHom.GradedCommute φ ψ) (a : A) {b : B}
    (hb : IsEven b ∨ IsOdd b) : GradedCommutesWith (φ a) (ψ b) := by
  have he : Grading.evenPart (φ a) = φ (Grading.evenPart a) := by
    simp only [Grading.evenPart, map_smul, map_add, φ.map_grading]
  have ho : Grading.oddPart (φ a) = φ (Grading.oddPart a) := by
    simp only [Grading.oddPart, map_smul, map_sub, φ.map_grading]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact (h.even_left _ b (Grading.isEven_evenPart a)).symm
  · rw [ho]
    rcases hb with hb | hb
    · rw [(IsEven.map ψ hb).grading_eq]
      exact (h.even_right _ b hb).symm
    · rw [(IsOdd.map ψ hb).grading_eq, neg_mul, h.odd_odd _ b (Grading.isOdd_oddPart a) hb,
        neg_neg]

/-- `GradedCommute φ ψ` gives graded commutation of every `φ(a)` with every homogeneous value
`ψ(b)`. -/
lemma gradedCommutesWith_of_gradedCommute' {A B L : Type*} [NonUnitalCStarAlgebra A]
    [Grading A] [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra L] [Grading L]
    {φ : A →⋆ᵍ L} {ψ : B →⋆ᵍ L} (h : GradedHom.GradedCommute φ ψ) (a : A) {b : B}
    (hb : IsEven (ψ b) ∨ IsOdd (ψ b)) : GradedCommutesWith (φ a) (ψ b) := by
  have he : ψ (Grading.evenPart b) = Grading.evenPart (ψ b) := by
    simp only [Grading.evenPart, map_smul, map_add, ψ.map_grading]
  have ho : ψ (Grading.oddPart b) = Grading.oddPart (ψ b) := by
    simp only [Grading.oddPart, map_smul, map_sub, ψ.map_grading]
  rcases hb with hb | hb
  · rw [← Grading.evenPart_of_isEven hb, ← he]
    exact gradedCommutesWith_of_gradedCommute h a (Or.inl (Grading.isEven_evenPart b))
  · rw [← Grading.oddPart_of_isOdd hb, ← ho]
    exact gradedCommutesWith_of_gradedCommute h a (Or.inr (Grading.isOdd_oddPart b))

/-- Conversely, graded commutation of every `φ(a)` with every homogeneous `ψ(b)` gives
`GradedCommute φ ψ`. -/
lemma gradedCommute_of_gradedCommutesWith {A B L : Type*} [NonUnitalCStarAlgebra A]
    [Grading A] [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra L] [Grading L]
    {φ : A →⋆ᵍ L} {ψ : B →⋆ᵍ L}
    (h : ∀ a b, IsEven b ∨ IsOdd b → GradedCommutesWith (φ a) (ψ b)) :
    GradedHom.GradedCommute φ ψ where
  even_left a b ha := by
    have h0 := (GradedCommutesWith.iff_of_isEven_left (IsEven.map φ ha)).1
      (h a _ (Or.inl (Grading.isEven_evenPart b)))
    have h1 := (GradedCommutesWith.iff_of_isEven_left (IsEven.map φ ha)).1
      (h a _ (Or.inr (Grading.isOdd_oddPart b)))
    rw [← Grading.evenPart_add_oddPart b, map_add, add_mul, mul_add, h0, h1]
  even_right a b hb :=
    ((GradedCommutesWith.iff_of_isEven (IsEven.map ψ hb)).1 (h a b (Or.inl hb))).symm
  odd_odd a b ha hb := by
    have h1 := (GradedCommutesWith.iff_of_isOdd_left (IsOdd.map φ ha)).1 (h a b (Or.inr hb))
    rw [(IsOdd.map ψ hb).grading_eq, neg_mul] at h1
    rw [h1, neg_neg]

/-- Graded sums of homomorphisms with products in a closed ⋆-ideal lie in the ideal. -/
lemma gradedSum_mem_ideal {L : Type*} [NonUnitalCStarAlgebra L] [Grading L]
    (J : ClosedStarIdeal L) {φ ψ : 𝒮 →⋆ᵍ L} (h : GradedHom.GradedCommute φ ψ)
    (hJ : ∀ a b, φ a * ψ b ∈ J) (f : 𝒮) : gradedSum φ ψ h f ∈ J :=
  gradedSum_mem φ ψ h J.toNonUnitalStarSubalgebra J.isClosed' hJ f

lemma ring_aux {R : Type*} [NonUnitalRing R] (a b c d e f : R) :
    (a * b + c * d) * e + c * b * f = a * (b * e) + c * (d * e + b * f) := by
  noncomm_ring

/-- `x ↦ h(x) T` for `h ∈ C₀(ℝᵏ, D)` and `T ∈ D`. -/
def rmulC0 {D : Type*} [NonUnitalCStarAlgebra D] (h : C₀(Rk k, D)) (T : D) : C₀(Rk k, D) where
  toFun x := h x * T
  continuous_toFun := h.continuous.mul continuous_const
  zero_at_infty' := by
    simpa using (ZeroAtInftyContinuousMapClass.zero_at_infty h).mul_const T

@[simp] lemma rmulC0_apply {D : Type*} [NonUnitalCStarAlgebra D] (h : C₀(Rk k, D)) (T : D)
    (x : Rk k) : rmulC0 h T x = h x * T := rfl

lemma continuous_rmulC0 {D : Type*} [NonUnitalCStarAlgebra D] (T : D) :
    Continuous fun h : C₀(Rk k, D) => rmulC0 h T := by
  refine (LipschitzWith.of_dist_le_mul fun h h' => ?_ : LipschitzWith ‖T‖₊ _).continuous
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
  change dist (h x * T) (h' x * T) ≤ _
  rw [dist_eq_norm, ← sub_mul, coe_nnNorm, mul_comm]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← dist_eq_norm]
  exact (h.toBCF.dist_coe_le_dist (g := h'.toBCF) x)

lemma dil_rmulC0 {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] (t : ℝ) (h : C₀(Rk k, D))
    (T : D) : dil t (rmulC0 h T) = rmulC0 (dil t h) T := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [dil, dite_true]
    rfl
  · exact ZeroAtInftyContinuousMap.ext fun x => by
      rw [dil_apply ht, rmulC0_apply, rmulC0_apply, dil_apply ht]

/-- `M_{h T} = M_h (1 ⊗ T)` (vault `dirac_class_properties_proof`, item 5). -/
theorem mulHom_rmulC0 (h : C₀(Rk k, 𝓛[C](F))) (T : 𝓛[C](F)) :
    mulHom (rmulC0 h T) = mulHom h * idT T := by
  refine induction_elem (P := fun h => mulHom (rmulC0 h T) = mulHom h * idT T)
    (isClosed_eq ((mulHom (C := C) (F := F) (k := k)).continuous.comp (continuous_rmulC0 T))
      ((mulHom (C := C) (F := F) (k := k)).continuous.mul continuous_const))
    ?_ (fun a b ha hb => ?_) (fun c a ha => ?_) (fun φ S _ => ?_) h
  · have : rmulC0 (0 : C₀(Rk k, 𝓛[C](F))) T = 0 :=
      ZeroAtInftyContinuousMap.ext fun x => zero_mul T
    change mulHom (rmulC0 0 T) = mulHom 0 * idT T
    rw [this, map_zero, zero_mul]
  · have : rmulC0 (a + b) T = rmulC0 a T + rmulC0 b T :=
      ZeroAtInftyContinuousMap.ext fun x => add_mul (a x) (b x) T
    change mulHom (rmulC0 (a + b) T) = mulHom (a + b) * idT T
    rw [this, map_add, map_add, ha, hb, add_mul]
  · have : rmulC0 (c • a) T = c • rmulC0 a T :=
      ZeroAtInftyContinuousMap.ext fun x => smul_mul_assoc c (a x) T
    change mulHom (rmulC0 (c • a) T) = mulHom (c • a) * idT T
    rw [this, map_smul, map_smul, ha, smul_mul_assoc]
  · have : rmulC0 (elem φ S) T = elem φ (S * T) :=
      ZeroAtInftyContinuousMap.ext fun x => smul_mul_assoc (φ x) S T
    change mulHom (rmulC0 (elem φ S) T) = mulHom (elem φ S) * idT T
    rw [this, mulHom_elem, mulHom_elem, idT_mul, mul_assoc]

/-- `[t ↦ M_{(h T)_t}] = [t ↦ M_{h_t}] [t ↦ 1 ⊗ T]`. -/
theorem mulAsymp_rmulC0 (h : C₀(Rk k, 𝓛[C](F))) (T : 𝓛[C](F)) :
    mulAsymp (rmulC0 h T) =
      mulAsymp h * AsymptoticAlgebra.const 𝓛[C](L2F C F k) (idT T) := by
  refine (congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t => ?_)).trans
    (map_mul (AsymptoticAlgebra.mk 𝓛[C](L2F C F k)) _ _)
  change mulHom (dil (t : ℝ) (rmulC0 h T)) = mulHom (dil (t : ℝ) h) * idT T
  rw [dil_rmulC0, mulHom_rmulC0]

variable (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (Θ : 𝒮 →⋆ᵍ 𝓛[C](F))
  (hΘΨ : ∀ x, GradedHom.GradedCommute (C0.evFamily Ψ x) Θ)

/-- Vault `dirac_class_properties`, item 5: `Ψ ⋆ Θ : 𝒮 → C₀(ℝᵏ, 𝓛_C(F))`,
`(Ψ ⋆ Θ)(f)(x) = (Ψ(·)(x) ⋆ Θ)(f)`. -/
def starConst : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)) :=
  C0.ofHomFamily (fun x => gradedSum (C0.evFamily Ψ x) Θ (hΘΨ x))
    (fun f => continuous_gradedSum_family _ _ hΘΨ
      (fun a b => (C0.continuous_evFamily Ψ a).mul continuous_const) f)
    (fun f => tendsto_gradedSum_family _ _ hΘΨ
      (fun a b => by simpa using (C0.tendsto_evFamily Ψ a).mul_const (Θ b)) f)

lemma starConst_apply (f : 𝒮) (x : Rk k) :
    starConst Ψ Θ hΘΨ f x = gradedSum (C0.evFamily Ψ x) Θ (hΘΨ x) f := rfl

lemma starConst_u : starConst Ψ Θ hΘΨ SpectralAlgebra.u =
    rmulC0 (Ψ SpectralAlgebra.u) (Θ SpectralAlgebra.u) :=
  ZeroAtInftyContinuousMap.ext fun _ => gradedSum_u _ _ _

lemma starConst_v : starConst Ψ Θ hΘΨ SpectralAlgebra.v =
    rmulC0 (Ψ SpectralAlgebra.v) (Θ SpectralAlgebra.u) +
      rmulC0 (Ψ SpectralAlgebra.u) (Θ SpectralAlgebra.v) :=
  ZeroAtInftyContinuousMap.ext fun _ => gradedSum_v _ _ _

/-- Vault `dirac_class_properties`, item 5: `Ψ ⋆ Θ` has values in `𝓛_C(F)^δ`. -/
theorem starConst_mem_commutant (δ : CliffordSystem k C F) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hΘc : ∀ f, Θ f ∈ δ.commutant) (f : 𝒮) (x : Rk k) :
    starConst Ψ Θ hΘΨ f x ∈ δ.commutant :=
  gradedSum_mem _ _ _ δ.commutant.toNonUnitalStarSubalgebra δ.commutant.isClosed'
    (fun a b => δ.commutant.mul_mem' (hc a x) (hΘc b)) f

/-- Vault `dirac_class_properties`, item 5: `Ψ ⋆ Θ` has compact values. -/
theorem starConst_mem_compacts (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (f : 𝒮) (x : Rk k) :
    starConst Ψ Θ hΘΨ f x ∈ 𝒦[C](F) :=
  gradedSum_mem_ideal _ (hΘΨ x) (fun a _ => ClosedStarIdeal.mul_mem_right (hK a x) _) f

/-- `G = Θ(𝒮)_hom`, the homogeneous elements of `Θ(𝒮)`. -/
def homImage : Set 𝓛[C](F) := {S | (∃ f, Θ f = S) ∧ (IsEven S ∨ IsOdd S)}

lemma homImage_hom : ∀ S ∈ homImage Θ, IsEven S ∨ IsOdd S := fun _ h => h.2

lemma homImage_star : ∀ S ∈ homImage Θ, star S ∈ homImage Θ := by
  rintro _ ⟨⟨f, rfl⟩, h⟩
  exact ⟨⟨star f, map_star Θ f⟩, h.imp IsEven.star IsOdd.star⟩

variable (k) in
/-- `K^G` for `G = Θ(𝒮)_hom`. -/
abbrev thetaCommutant : GradedSubalgebra 𝓛[C](L2F C F k) :=
  compactCommutant k (homImage Θ) (homImage_hom Θ) (homImage_star Θ)

variable (k) in
/-- `T ↦ 1 ⊗ T`. -/
abbrev idTHom : 𝓛[C](F) →⋆ᵍ 𝓛[C](L2F C F k) := oneTensor C (L2H k) F

/-- Values in `K^G` graded-commute with `1 ⊗ Θ`. -/
lemma gradedCommute_thetaCommutant (χ : 𝒮 →⋆ᵍ (thetaCommutant k Θ).Carrier) :
    GradedHom.GradedCommute ((thetaCommutant k Θ).incl.comp χ) ((idTHom k).comp Θ) :=
  gradedCommute_of_gradedCommutesWith fun a b hb =>
    (mem_compactCommutant.1 (χ a).2).1 (Θ b) ⟨⟨b, rfl⟩, hb.imp (IsEven.map Θ) (IsOdd.map Θ)⟩

/-- Vault `dirac_class_properties`, item 5: the lift `(χ_t ⋆ (1 ⊗ Θ))_t` with values in `K`,
for a lift `(χ_t)` with values in `K^G`, `G = Θ(𝒮)_hom`. -/
def liftStarConst (χt : 𝒮 →⋆ᵍ (Ray →ᵇ (thetaCommutant k Θ).Carrier)) :
    𝒮 →⋆ᵍ (Ray →ᵇ 𝒦[C](L2FG C F k)) :=
  BoundedPath.ofHomFamily (fun t => (𝒦[C](L2FG C F k)).codRestrict
      (gradedSum ((thetaCommutant k Θ).incl.comp ((BoundedPath.eval t).comp χt))
        ((idTHom k).comp Θ) (gradedCommute_thetaCommutant Θ _))
      (gradedSum_mem_ideal _ _ fun a _ => ClosedStarIdeal.mul_mem_right
        (mem_compactCommutant.1 (χt a t).2).2 _))
    fun f => (continuous_gradedSum_family
      (fun t => (thetaCommutant k Θ).incl.comp ((BoundedPath.eval t).comp χt))
      (fun _ => (idTHom k).comp Θ) (fun _ => gradedCommute_thetaCommutant Θ _)
      (fun a _ => (continuous_subtypeVal.comp (χt a).continuous).mul continuous_const)
      f).subtype_mk _

lemma liftStarConst_apply (χt : 𝒮 →⋆ᵍ (Ray →ᵇ (thetaCommutant k Θ).Carrier)) (f : 𝒮)
    (t : Ray) : (liftStarConst Θ χt f t : 𝓛[C](L2F C F k)) =
      gradedSum ((thetaCommutant k Θ).incl.comp ((BoundedPath.eval t).comp χt))
        ((idTHom k).comp Θ) (gradedCommute_thetaCommutant Θ _) f := rfl

/-- The constant path `t ↦ X`. -/
abbrev constPath {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] (X : D) : Ray →ᵇ D :=
  BoundedPath.ofHomFamily (fun _ => GradedHom.id D) (fun _ => continuous_const) X

variable (k) in
/-- The constant class `[t ↦ 1 ⊗ X] ∈ 𝔄 𝓛_C(L²(ℝᵏ) ⊗ F)`. -/
abbrev idTConst (X : 𝓛[C](F)) : 𝔄 𝓛[C](L2F C F k) :=
  AsymptoticAlgebra.const 𝓛[C](L2F C F k) (idT X)

/-- Vault `dirac_class_properties`, item 5: if `(χ_t)` lifts `σ^Ψ` with values in `K^G`,
`G = Θ(𝒮)_hom`, then `(χ_t ⋆ (1 ⊗ Θ))` lifts `σ^{Ψ ⋆ Θ}` with values in `K`. -/
theorem isLift_liftStarConst (δ : CliffordSystem k C F) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, starConst Ψ Θ hΘΨ f x ∈ δ.commutant)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (thetaCommutant k Θ).Carrier)}
    (h : IsLift ((BoundedPath.map (thetaCommutant k Θ).incl).comp χt) (δ.diracSum Ψ hc)) :
    IsLift ((BoundedPath.map (𝒦[C](L2FG C F k)).incl).comp (liftStarConst Θ χt))
      (δ.diracSum (starConst Ψ Θ hΘΨ) hc') := by
  have hχ : ∀ f, AsymptoticAlgebra.mk _ (BoundedPath.map (thetaCommutant k Θ).incl (χt f)) =
      δ.diracSum Ψ hc f := fun f => DFunLike.congr_fun h f
  have hΛu : BoundedPath.map (𝒦[C](L2FG C F k)).incl (liftStarConst Θ χt SpectralAlgebra.u) =
      BoundedPath.map (thetaCommutant k Θ).incl (χt SpectralAlgebra.u) *
        constPath (idT (k := k) (Θ SpectralAlgebra.u)) :=
    BoundedContinuousFunction.ext fun t => gradedSum_u _ _ _
  have hΛv : BoundedPath.map (𝒦[C](L2FG C F k)).incl (liftStarConst Θ χt SpectralAlgebra.v) =
      BoundedPath.map (thetaCommutant k Θ).incl (χt SpectralAlgebra.v) *
          constPath (idT (k := k) (Θ SpectralAlgebra.u)) +
        BoundedPath.map (thetaCommutant k Θ).incl (χt SpectralAlgebra.u) *
          constPath (idT (k := k) (Θ SpectralAlgebra.v)) :=
    BoundedContinuousFunction.ext fun t => gradedSum_v _ _ _
  have e1 : δ.diracSum Ψ hc SpectralAlgebra.u =
      δ.diracAsymp SpectralAlgebra.u * mulAsymp (Ψ SpectralAlgebra.u) :=
    gradedSum_u _ _ _
  have e2 : δ.diracSum Ψ hc SpectralAlgebra.v =
      δ.diracAsymp SpectralAlgebra.v * mulAsymp (Ψ SpectralAlgebra.u) +
      δ.diracAsymp SpectralAlgebra.u * mulAsymp (Ψ SpectralAlgebra.v) := gradedSum_v _ _ _
  have e3 : δ.diracSum (starConst Ψ Θ hΘΨ) hc' SpectralAlgebra.u =
      δ.diracAsymp SpectralAlgebra.u * mulAsymp (starConst Ψ Θ hΘΨ SpectralAlgebra.u) :=
    gradedSum_u _ _ _
  have e4 : δ.diracSum (starConst Ψ Θ hΘΨ) hc' SpectralAlgebra.v =
      δ.diracAsymp SpectralAlgebra.v * mulAsymp (starConst Ψ Θ hΘΨ SpectralAlgebra.u) +
        δ.diracAsymp SpectralAlgebra.u * mulAsymp (starConst Ψ Θ hΘΨ SpectralAlgebra.v) :=
    gradedSum_v _ _ _
  have e5 : mulAsymp (starConst Ψ Θ hΘΨ SpectralAlgebra.u) =
      mulAsymp (Ψ SpectralAlgebra.u) * idTConst k (Θ SpectralAlgebra.u) :=
    (congrArg mulAsymp (starConst_u Ψ Θ hΘΨ)).trans (mulAsymp_rmulC0 _ _)
  have e6 : mulAsymp (starConst Ψ Θ hΘΨ SpectralAlgebra.v) =
      mulAsymp (Ψ SpectralAlgebra.v) * idTConst k (Θ SpectralAlgebra.u) +
        mulAsymp (Ψ SpectralAlgebra.u) * idTConst k (Θ SpectralAlgebra.v) :=
    (congrArg mulAsymp (starConst_v Ψ Θ hΘΨ)).trans ((map_add mulAsymp _ _).trans
      (congrArg₂ (· + ·) (mulAsymp_rmulC0 _ _) (mulAsymp_rmulC0 _ _)))
  refine gradedHom_ext_of_u_v ?_ ?_
  · calc AsymptoticAlgebra.mk _ (BoundedPath.map (𝒦[C](L2FG C F k)).incl
          (liftStarConst Θ χt SpectralAlgebra.u))
        = AsymptoticAlgebra.mk _ (BoundedPath.map (thetaCommutant k Θ).incl
            (χt SpectralAlgebra.u)) * idTConst k (Θ SpectralAlgebra.u) :=
          (congrArg (AsymptoticAlgebra.mk _) hΛu).trans (map_mul _ _ _)
      _ = δ.diracAsymp SpectralAlgebra.u * mulAsymp (Ψ SpectralAlgebra.u) *
          idTConst k (Θ SpectralAlgebra.u) := by
          rw [hχ, e1]
      _ = δ.diracSum (starConst Ψ Θ hΘΨ) hc' SpectralAlgebra.u := by
          rw [e3, e5, mul_assoc]
  · have L1 : AsymptoticAlgebra.mk _ (BoundedPath.map (𝒦[C](L2FG C F k)).incl
          (liftStarConst Θ χt SpectralAlgebra.v)) =
        AsymptoticAlgebra.mk _ (BoundedPath.map (thetaCommutant k Θ).incl
            (χt SpectralAlgebra.v)) * idTConst k (Θ SpectralAlgebra.u) +
          AsymptoticAlgebra.mk _ (BoundedPath.map (thetaCommutant k Θ).incl
            (χt SpectralAlgebra.u)) * idTConst k (Θ SpectralAlgebra.v) :=
      (congrArg (AsymptoticAlgebra.mk _) hΛv).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (map_mul _ _ _) (map_mul _ _ _)))
    have L2 := (hχ SpectralAlgebra.v).trans e2
    have L3 := (hχ SpectralAlgebra.u).trans e1
    exact L1.trans ((congrArg₂ (fun a b => a * idTConst k (Θ SpectralAlgebra.u) +
        b * idTConst k (Θ SpectralAlgebra.v)) L2 L3).trans ((ring_aux _ _ _ _ _ _).trans
      ((congrArg₂ (fun a b => δ.diracAsymp SpectralAlgebra.v * a +
        δ.diracAsymp SpectralAlgebra.u * b) e5.symm e6.symm).trans e4.symm)))

/-- Vault `dirac_class_properties`, item 5 (**constant factors**):
`∂_δ(Ψ ⋆ Θ) = [L²(ℝᵏ) ⊗ F, χ_t ⋆ (1 ⊗ Θ)]` for every lift `(χ_t)` of `σ^Ψ` with values in `K^G`,
`G = Θ(𝒮)_hom`, and every `t`. -/
theorem diracClass_starConst (δ : CliffordSystem k C F) (hc : ∀ f x, Ψ f x ∈ δ.commutant)
    (hc' : ∀ f x, starConst Ψ Θ hΘΨ f x ∈ δ.commutant)
    (hK' : ∀ f x, starConst Ψ Θ hΘΨ f x ∈ 𝒦[C](F))
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (thetaCommutant k Θ).Carrier)}
    (h : IsLift ((BoundedPath.map (thetaCommutant k Θ).incl).comp χt) (δ.diracSum Ψ hc))
    (t : Ray) :
    δ.diracClass (starConst Ψ Θ hΘΨ) hc' hK' =
      K.mk (liftCycle (L2FG C F k) (liftStarConst Θ χt) t) :=
  δ.diracClass_eq _ hc' hK' (isLift_liftStarConst Ψ Θ hΘΨ δ hc hc' h) t

include hΘΨ in
/-- Vault `dirac_class_properties`, item 5: lifts with values in `K^G`, `G = Θ(𝒮)_hom`, exist
when `Θ` takes values in `𝓛_C(F)^δ` and graded-commutes with the values of `Ψ`. -/
theorem exists_isLift_thetaCommutant (δ : CliffordSystem k C F)
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hΘc : ∀ f, Θ f ∈ δ.commutant) :
    ∃ χt : 𝒮 →⋆ᵍ (Ray →ᵇ (thetaCommutant k Θ).Carrier),
      IsLift ((BoundedPath.map (thetaCommutant k Θ).incl).comp χt) (δ.diracSum Ψ hc) :=
  δ.exists_isLift_compactCommutant Ψ hc hK (fun S hS => by
      obtain ⟨⟨f, rfl⟩, -⟩ := hS
      exact hΘc f)
    (fun S hS f x => by
      obtain ⟨⟨g, rfl⟩, hg⟩ := hS
      exact gradedCommutesWith_of_gradedCommute' (hΘΨ x) f hg)

end ConstantFactors

/-! ### Properties, item 4: additivity -/

section Additivity

section BlockDiag

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E]
  [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] [GradedHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B E']

variable (B E E') in
/-- `(S, T) ↦ S ⊕ T`, a graded ⋆-homomorphism `𝓛_B(E) × 𝓛_B(E') → 𝓛_B(E ⊕ E')`. -/
def blockDiagHom : 𝓛[B](E) × 𝓛[B](E') →⋆ᵍ 𝓛[B](E ⊕[B] E') where
  toFun p := p.1.blockDiag p.2
  map_smul' _ _ := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  map_zero' := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  map_add' _ _ := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  map_mul' _ _ := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  map_star' _ := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl
  map_grading' _ := Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl

@[simp] lemma blockDiagHom_apply (p : 𝓛[B](E) × 𝓛[B](E')) :
    blockDiagHom B E E' p = p.1.blockDiag p.2 := rfl

lemma blockDiagHom_one : blockDiagHom B E E' (1, 1) = 1 :=
  Adjointable.ext fun _ => HilbertModules.DirectSum.ext rfl rfl

/-- Vault `direct_sums_of_cycles`: `‖S ⊕ T‖ ≤ max(‖S‖, ‖T‖)` (a ⋆-homomorphism of C⋆-algebras is
contractive, and the norm of `𝓛_B(E) × 𝓛_B(E')` is the maximum norm). -/
theorem norm_blockDiag_le (S : 𝓛[B](E)) (T : 𝓛[B](E')) : ‖S.blockDiag T‖ ≤ max ‖S‖ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le (blockDiagHom B E E').toNonUnitalStarAlgHom (S, T)

omit [Grading B] [CompleteSpace E] [GradedHilbertModule B E] [CompleteSpace E']
  [GradedHilbertModule B E'] in
lemma blockDiag_mk (S : 𝓛[B](E)) (T : 𝓛[B](E')) (x : E) (y : E') :
    S.blockDiag T (HilbertModules.DirectSum.mk (A := B) x y) =
      HilbertModules.DirectSum.mk (A := B) (S x) (T y) := rfl

variable (B E E') in
/-- `S ↦ S ⊕ 0`. -/
def inlHom : 𝓛[B](E) →⋆ᵍ 𝓛[B](E ⊕[B] E') :=
  (blockDiagHom B E E').comp ((GradedHom.id _).prod 0)

variable (B E E') in
/-- `T ↦ 0 ⊕ T`. -/
def inrHom : 𝓛[B](E') →⋆ᵍ 𝓛[B](E ⊕[B] E') :=
  (blockDiagHom B E E').comp ((0 : 𝓛[B](E') →⋆ᵍ 𝓛[B](E)).prod (GradedHom.id _))

lemma inlHom_apply (S : 𝓛[B](E)) : inlHom B E E' S = blockDiagHom B E E' (S, 0) := rfl

lemma inrHom_apply (T : 𝓛[B](E')) : inrHom B E E' T = blockDiagHom B E E' (0, T) := rfl

lemma blockDiagHom_eq_add (S : 𝓛[B](E)) (T : 𝓛[B](E')) :
    blockDiagHom B E E' (S, T) = inlHom B E E' S + inrHom B E E' T :=
  (congrArg (blockDiagHom B E E') (Prod.ext (add_zero S).symm (zero_add T).symm)).trans
    (map_add _ _ _)

lemma blockDiagHom_mul (S S' : 𝓛[B](E)) (T T' : 𝓛[B](E')) :
    blockDiagHom B E E' (S * S', T * T') =
      blockDiagHom B E E' (S, T) * blockDiagHom B E E' (S', T') :=
  map_mul (blockDiagHom B E E') (S, T) (S', T')

lemma blockDiagHom_add (S S' : 𝓛[B](E)) (T T' : 𝓛[B](E')) :
    blockDiagHom B E E' (S + S', T + T') =
      blockDiagHom B E E' (S, T) + blockDiagHom B E E' (S', T') :=
  map_add (blockDiagHom B E E') (S, T) (S', T')

lemma blockDiagHom_sum {ι : Type*} (s : Finset ι) (S : ι → 𝓛[B](E)) (T : ι → 𝓛[B](E')) :
    blockDiagHom B E E' (∑ i ∈ s, S i, ∑ i ∈ s, T i) =
      ∑ i ∈ s, blockDiagHom B E E' (S i, T i) := by
  rw [← map_sum]
  congr 1
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

end BlockDiag

/-! #### The asymptotic algebra of a direct sum -/

section AsympProd

variable {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D']
  [Grading D']

/-- `𝔄(pr₁)` and `𝔄(pr₂)` are jointly injective on `𝔄(D × D')`. -/
lemma asymp_prod_ext {x y : 𝔄 (D × D')}
    (h1 : AsymptoticAlgebra.map (GradedHom.fst D D') x =
      AsymptoticAlgebra.map (GradedHom.fst D D') y)
    (h2 : AsymptoticAlgebra.map (GradedHom.snd D D') x =
      AsymptoticAlgebra.map (GradedHom.snd D D') y) : x = y := by
  obtain ⟨p, rfl⟩ := AsymptoticAlgebra.mk_surjective x
  obtain ⟨q, rfl⟩ := AsymptoticAlgebra.mk_surjective y
  rw [AsymptoticAlgebra.map_mk, AsymptoticAlgebra.map_mk, AsymptoticAlgebra.mk_eq_mk_iff] at h1 h2
  rw [AsymptoticAlgebra.mk_eq_mk_iff]
  have := h1.max h2
  rw [max_self] at this
  exact this.congr fun t => rfl

/-- Graded commutation in `𝔄(D × D')` can be checked componentwise. -/
lemma gradedCommute_of_prod {A B : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra B] [Grading B] {X : A →⋆ᵍ 𝔄 (D × D')} {Y : B →⋆ᵍ 𝔄 (D × D')}
    (h1 : GradedHom.GradedCommute ((AsymptoticAlgebra.map (GradedHom.fst D D')).comp X)
      ((AsymptoticAlgebra.map (GradedHom.fst D D')).comp Y))
    (h2 : GradedHom.GradedCommute ((AsymptoticAlgebra.map (GradedHom.snd D D')).comp X)
      ((AsymptoticAlgebra.map (GradedHom.snd D D')).comp Y)) :
    GradedHom.GradedCommute X Y where
  even_left a b ha := asymp_prod_ext
    ((map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).trans ((h1.even_left a b ha).trans
      (map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).symm))
    ((map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).trans ((h2.even_left a b ha).trans
      (map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).symm))
  even_right a b hb := asymp_prod_ext
    ((map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).trans
      ((h1.even_right a b hb).trans
        (map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).symm))
    ((map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).trans
      ((h2.even_right a b hb).trans
        (map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).symm))
  odd_odd a b ha hb := asymp_prod_ext
    ((map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).trans
      ((h1.odd_odd a b ha hb).trans
      ((congrArg Neg.neg (map_mul (AsymptoticAlgebra.map (GradedHom.fst D D')) _ _).symm).trans
        (map_neg (AsymptoticAlgebra.map (GradedHom.fst D D')) _).symm)))
    ((map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).trans
      ((h2.odd_odd a b ha hb).trans
      ((congrArg Neg.neg (map_mul (AsymptoticAlgebra.map (GradedHom.snd D D')) _ _).symm).trans
        (map_neg (AsymptoticAlgebra.map (GradedHom.snd D D')) _).symm)))

end AsympProd

variable {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F']

/-- Vault `dirac_class_properties`, item 4: the Clifford system `δ ⊕ δ'` on `F ⊕ F'`. -/
def CliffordSystem.sum (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F') :
    CliffordSystem k C (F ⊕[C] F') where
  δ j := blockDiagHom C F F' (δ.δ j, δ'.δ j)
  isOdd j := IsOdd.map (blockDiagHom C F F') (Prod.ext (δ.isOdd j) (δ'.isOdd j))
  isSelfAdjoint j := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg _ (Prod.ext (δ.isSelfAdjoint j) (δ'.isSelfAdjoint j))
  anticomm i j := by
    rw [← map_mul, ← map_mul, ← map_add, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk_add_mk,
      δ.anticomm, δ'.anticomm]
    split_ifs
    · rw [show ((2 : 𝓛[C](F)), (2 : 𝓛[C](F'))) = (1, 1) + (1, 1) from
        Prod.ext one_add_one_eq_two.symm one_add_one_eq_two.symm, map_add, blockDiagHom_one,
        one_add_one_eq_two]
    · exact map_zero _

lemma CliffordSystem.sum_mem_commutant (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F')
    {S : 𝓛[C](F)} {T : 𝓛[C](F')} (hS : S ∈ δ.commutant) (hT : T ∈ δ'.commutant) :
    blockDiagHom C F F' (S, T) ∈ (δ.sum δ').commutant := fun j => by
  change blockDiagHom C F F' (S, T) * blockDiagHom C F F' (δ.δ j, δ'.δ j) =
    blockDiagHom C F F' (δ.δ j, δ'.δ j) * grading (blockDiagHom C F F' (S, T))
  rw [← map_mul, ← GradedHom.map_grading, ← map_mul, Prod.mk_mul_mk, Prod.grading_def,
    Prod.mk_mul_mk, hS j, hT j]

/-- Vault `dirac_class_properties`, item 4: `Ψ ⊕ Ψ'`, `(Ψ ⊕ Ψ')(f)(x) = Ψ(f)(x) ⊕ Ψ'(f)(x)`. -/
def sumC0 (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))) :
    𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F ⊕[C] F')) :=
  C0.ofHomFamily (fun x => (blockDiagHom C F F').comp
      ((C0.evFamily Ψ x).prod (C0.evFamily Ψ' x)))
    (fun f => (blockDiagHom C F F').continuous.comp
      ((Ψ f).continuous.prodMk (Ψ' f).continuous))
    (fun f => by
      have h := ((blockDiagHom C F F').continuous.tendsto (0 : 𝓛[C](F) × 𝓛[C](F'))).comp
        ((C0.tendsto_evFamily Ψ f).prodMk_nhds (C0.tendsto_evFamily Ψ' f))
      rwa [map_zero] at h)

@[simp] lemma sumC0_apply (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F')))
    (f : 𝒮) (x : Rk k) : sumC0 Ψ Ψ' f x = blockDiagHom C F F' (Ψ f x, Ψ' f x) := rfl

lemma sumC0_mem_commutant (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F')
    {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} {Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))}
    (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant) (f : 𝒮)
    (x : Rk k) : sumC0 Ψ Ψ' f x ∈ (δ.sum δ').commutant :=
  δ.sum_mem_commutant δ' (hc f x) (hc' f x)

lemma sumC0_mem_compacts {Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))} {Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))}
    (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F')) (f : 𝒮) (x : Rk k) :
    sumC0 Ψ Ψ' f x ∈ 𝒦[C](F ⊕[C] F') :=
  Adjointable.blockDiag_mem_compacts (hK f x) (hK' f x)

variable (k F F') in
/-- Vault `dirac_class_properties`, item 4: the even unitary
`L²(ℝᵏ) ⊗ (F ⊕ F') → (L²(ℝᵏ) ⊗ F) ⊕ (L²(ℝᵏ) ⊗ F')` of `hilbert_space_tensor_carrier_maps`,
item 2. -/
abbrev sumU : EvenUnitary C (L2F C (F ⊕[C] F') k) ((L2F C F k) ⊕[C] (L2F C F' k)) :=
  sumUnitaryRight C (L2H k) F F'

theorem sumU_conj_ampl (X : L2 k →L[ℂ] L2 k) :
    (sumU k F F').conj (ampl X) =
      blockDiagHom C (L2F C F k) (L2F C F' k) (ampl X, ampl X) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    change sumUnitaryRight C (L2H k) F F' (ampl (C := C) (F := F ⊕[C] F') X (tmul C ξ x)) =
      blockDiagHom C (L2F C F k) (L2F C F' k) (ampl X, ampl X)
        (sumUnitaryRight C (L2H k) F F' (tmul C ξ x))
    rw [ampl_tmul, sumUnitaryRight_tmul, sumUnitaryRight_tmul, blockDiagHom_apply, blockDiag_mk,
      ampl_tmul, ampl_tmul]

theorem sumU_conj_idT (S : 𝓛[C](F)) (T : 𝓛[C](F')) :
    (sumU k F F').conj (idT (blockDiagHom C F F' (S, T))) =
      blockDiagHom C (L2F C F k) (L2F C F' k) (idT S, idT T) :=
  InteriorTensor.conj_eq_of_tmul _ _ fun ξ x => by
    change sumUnitaryRight C (L2H k) F F' (idT (blockDiagHom C F F' (S, T)) (tmul C ξ x)) =
      blockDiagHom C (L2F C F k) (L2F C F' k) (idT S, idT T)
        (sumUnitaryRight C (L2H k) F F' (tmul C ξ x))
    rw [idT_tmul, sumUnitaryRight_tmul, sumUnitaryRight_tmul]
    exact HilbertModules.DirectSum.ext (idT_tmul S ξ x.1).symm (idT_tmul T ξ x.2).symm

theorem sumU_conj_mulHom_inl (h : C₀(Rk k, 𝓛[C](F))) :
    (sumU k F F').conj (mulHom (C0.map (inlHom C F F') h)) =
      inlHom C (L2F C F k) (L2F C F' k) (mulHom h) := by
  refine induction_elem (P := fun h => (sumU (C := C) k F F').conj
      (mulHom (C0.map (inlHom C F F') h)) = inlHom C (L2F C F k) (L2F C F' k) (mulHom h))
    (isClosed_eq ((sumU (C := C) k F F').conj.continuous.comp
        ((mulHom (C := C) (F := F ⊕[C] F') (k := k)).continuous.comp
          (C0.map (inlHom C F F')).continuous))
      ((inlHom C (L2F C F k) (L2F C F' k)).continuous.comp
        (mulHom (C := C) (F := F) (k := k)).continuous))
    (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map (inlHom C F F') (elem φ T) = elem φ (blockDiagHom C F F' (T, 0)) :=
    ZeroAtInftyContinuousMap.ext fun x => map_smul (inlHom C F F') (φ x) T
  have hz : idT (k := k) (0 : 𝓛[C](F')) = 0 := map_zero (oneTensor C (L2H k) F')
  calc (sumU (C := C) k F F').conj (mulHom (C0.map (inlHom C F F') (elem φ T)))
      = (sumU (C := C) k F F').conj (mulL φ.toBCF * idT (blockDiagHom C F F' (T, 0))) :=
        congrArg _ ((congrArg mulHom e).trans (mulHom_elem _ _))
    _ = blockDiagHom C (L2F C F k) (L2F C F' k) (mulL φ.toBCF, mulL φ.toBCF) *
          blockDiagHom C (L2F C F k) (L2F C F' k) (idT T, idT 0) :=
        (map_mul _ _ _).trans (congrArg₂ (· * ·) (sumU_conj_ampl _) (sumU_conj_idT _ _))
    _ = inlHom C (L2F C F k) (L2F C F' k) (mulHom (elem φ T)) := by
        rw [← blockDiagHom_mul, mulHom_elem, inlHom_apply, hz]
        exact congrArg (blockDiagHom C (L2F C F k) (L2F C F' k)) (Prod.ext rfl (mul_zero _))

theorem sumU_conj_mulHom_inr (h : C₀(Rk k, 𝓛[C](F'))) :
    (sumU k F F').conj (mulHom (C0.map (inrHom C F F') h)) =
      inrHom C (L2F C F k) (L2F C F' k) (mulHom h) := by
  refine induction_elem (P := fun h => (sumU (C := C) k F F').conj
      (mulHom (C0.map (inrHom C F F') h)) = inrHom C (L2F C F k) (L2F C F' k) (mulHom h))
    (isClosed_eq ((sumU (C := C) k F F').conj.continuous.comp
        ((mulHom (C := C) (F := F ⊕[C] F') (k := k)).continuous.comp
          (C0.map (inrHom C F F')).continuous))
      ((inrHom C (L2F C F k) (L2F C F' k)).continuous.comp
        (mulHom (C := C) (F := F') (k := k)).continuous))
    (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map (inrHom C F F') (elem φ T) = elem φ (blockDiagHom C F F' (0, T)) :=
    ZeroAtInftyContinuousMap.ext fun x => map_smul (inrHom C F F') (φ x) T
  have hz : idT (k := k) (0 : 𝓛[C](F)) = 0 := map_zero (oneTensor C (L2H k) F)
  calc (sumU (C := C) k F F').conj (mulHom (C0.map (inrHom C F F') (elem φ T)))
      = (sumU (C := C) k F F').conj (mulL φ.toBCF * idT (blockDiagHom C F F' (0, T))) :=
        congrArg _ ((congrArg mulHom e).trans (mulHom_elem _ _))
    _ = blockDiagHom C (L2F C F k) (L2F C F' k) (mulL φ.toBCF, mulL φ.toBCF) *
          blockDiagHom C (L2F C F k) (L2F C F' k) (idT 0, idT T) :=
        (map_mul _ _ _).trans (congrArg₂ (· * ·) (sumU_conj_ampl _) (sumU_conj_idT _ _))
    _ = inrHom C (L2F C F k) (L2F C F' k) (mulHom (elem φ T)) := by
        rw [← blockDiagHom_mul, mulHom_elem, inrHom_apply, hz]
        exact congrArg (blockDiagHom C (L2F C F k) (L2F C F' k)) (Prod.ext (mul_zero _) rfl)

lemma sumC0_eq (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))) (f : 𝒮) :
    sumC0 Ψ Ψ' f = C0.map (inlHom C F F') (Ψ f) + C0.map (inrHom C F F') (Ψ' f) :=
  ZeroAtInftyContinuousMap.ext fun _ => blockDiagHom_eq_add _ _

/-- Vault `dirac_class_properties`, item 4: `M_{h ⊕ h'}` corresponds to `M_h ⊕ M_{h'}`. -/
theorem sumU_conj_mulHom_sumC0 (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F)))
    (Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F'))) (t : ℝ) (f : 𝒮) :
    (sumU k F F').conj (mulHom (dil t (sumC0 Ψ Ψ' f))) =
      blockDiagHom C (L2F C F k) (L2F C F' k)
        (mulHom (dil t (Ψ f)), mulHom (dil t (Ψ' f))) := by
  have e : dil t (sumC0 Ψ Ψ' f) =
      C0.map (inlHom C F F') (dil t (Ψ f)) + C0.map (inrHom C F F') (dil t (Ψ' f)) := by
    rw [sumC0_eq, map_add, C0_map_dil, C0_map_dil]
  rw [e]
  exact ((congrArg (sumU (C := C) k F F').conj
      (map_add (mulHom (C := C) (F := F ⊕[C] F') (k := k)) _ _)).trans
      (map_add (sumU (C := C) k F F').conj _ _)).trans
    ((congrArg₂ (· + ·) (sumU_conj_mulHom_inl (dil t (Ψ f)))
      (sumU_conj_mulHom_inr (dil t (Ψ' f)))).trans (blockDiagHom_eq_add _ _).symm)

lemma sumU_conj_aux (a : L2 k →L[ℂ] L2 k) (b : Fin k → L2 k →L[ℂ] L2 k) (c : Fin k → 𝓛[C](F))
    (c' : Fin k → 𝓛[C](F')) :
    (sumU k F F').conj (ampl a + ∑ j, ampl (b j) * idT (blockDiagHom C F F' (c j, c' j))) =
      blockDiagHom C (L2F C F k) (L2F C F' k)
        (ampl a + ∑ j, ampl (b j) * idT (c j), ampl a + ∑ j, ampl (b j) * idT (c' j)) := by
  refine ((map_add (sumU (C := C) k F F').conj _ _).trans
    (congrArg₂ (· + ·) (sumU_conj_ampl a) ((map_sum (sumU (C := C) k F F').conj _ _).trans
      (Finset.sum_congr rfl fun j _ => (map_mul (sumU (C := C) k F F').conj _ _).trans
        ((congrArg₂ (· * ·) (sumU_conj_ampl (b j)) (sumU_conj_idT (c j) (c' j))).trans
          (blockDiagHom_mul _ _ _ _).symm))))).trans ?_
  exact (congrArg (blockDiagHom C (L2F C F k) (L2F C F' k) (ampl a, ampl a) + ·)
    (blockDiagHom_sum _ _ _).symm).trans (blockDiagHom_add _ _ _ _).symm

/-- Vault `dirac_class_properties`, item 4: `f(D^{δ ⊕ δ'}_t)` corresponds to
`f(D^δ_t) ⊕ f(D^{δ'}_t)`. -/
theorem sumU_conj_diracCalc (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F') {t : ℝ}
    (ht : 0 < t) (f : 𝒮) :
    (sumU k F F').conj ((δ.sum δ').diracCalc t f) =
      blockDiagHom C (L2F C F k) (L2F C F' k) (δ.diracCalc t f, δ'.diracCalc t f) := by
  rw [(δ.sum δ').diracCalc_eq ht, δ.diracCalc_eq ht, δ'.diracCalc_eq ht]
  exact sumU_conj_aux _ _ _ _

set_option maxHeartbeats 400000 in
-- elaboration through the product of operator algebras is slow
lemma map_blockDiagHom_eq (z : 𝔄 (𝓛[C](L2F C F k) × 𝓛[C](L2F C F' k))) :
    AsymptoticAlgebra.map (blockDiagHom C (L2F C F k) (L2F C F' k)) z =
      AsymptoticAlgebra.map (inlHom C (L2F C F k) (L2F C F' k))
          (AsymptoticAlgebra.map (GradedHom.fst _ _) z) +
        AsymptoticAlgebra.map (inrHom C (L2F C F k) (L2F C F' k))
          (AsymptoticAlgebra.map (GradedHom.snd _ _) z) := by
  obtain ⟨p, rfl⟩ := AsymptoticAlgebra.mk_surjective z
  exact (AsymptoticAlgebra.map_mk _ p).trans ((congrArg (AsymptoticAlgebra.mk _)
    (BoundedContinuousFunction.ext fun t => blockDiagHom_eq_add (p t).1 (p t).2 :
      BoundedPath.map (blockDiagHom C (L2F C F k) (L2F C F' k)) p =
        BoundedPath.map (inlHom C (L2F C F k) (L2F C F' k))
            (BoundedPath.map (GradedHom.fst _ _) p) +
          BoundedPath.map (inrHom C (L2F C F k) (L2F C F' k))
            (BoundedPath.map (GradedHom.snd _ _) p))).trans (map_add _ _ _))

variable (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F')
  (Ψ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))) (Ψ' : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F')))

/-- `f ↦ [t ↦ (f(D^δ_t), f(D^{δ'}_t))]`. -/
def diracAsympPair : 𝒮 →⋆ᵍ 𝔄 (𝓛[C](L2F C F k) × 𝓛[C](L2F C F' k)) :=
  AsymptoticAlgebra.ofHomFamily (fun t : Ray => (δ.diracCalc t).prod (δ'.diracCalc t))
    fun f => (δ.continuous_diracCalc_ray f).prodMk (δ'.continuous_diracCalc_ray f)

/-- `f ↦ [t ↦ (M_{Ψ(f)_t}, M_{Ψ'(f)_t})]`. -/
def fieldAsympPair : 𝒮 →⋆ᵍ 𝔄 (𝓛[C](L2F C F k) × 𝓛[C](L2F C F' k)) :=
  AsymptoticAlgebra.ofHomFamily (fun t : Ray =>
      ((mulHom (C := C) (F := F) (k := k)).comp ((dil (t : ℝ)).comp Ψ)).prod
        ((mulHom (C := C) (F := F') (k := k)).comp ((dil (t : ℝ)).comp Ψ')))
    fun f => (continuous_mulHom_dil_ray (Ψ f)).prodMk (continuous_mulHom_dil_ray (Ψ' f))

lemma fst_comp_diracAsympPair :
    (AsymptoticAlgebra.map (GradedHom.fst _ _)).comp (diracAsympPair δ δ') = δ.diracAsymp :=
  GradedHom.ext fun _ => AsymptoticAlgebra.map_mk _ _

lemma snd_comp_diracAsympPair :
    (AsymptoticAlgebra.map (GradedHom.snd _ _)).comp (diracAsympPair δ δ') = δ'.diracAsymp :=
  GradedHom.ext fun _ => AsymptoticAlgebra.map_mk _ _

lemma fst_comp_fieldAsympPair :
    (AsymptoticAlgebra.map (GradedHom.fst _ _)).comp (fieldAsympPair Ψ Ψ') =
      (mulAsymp (C := C) (F := F) (k := k)).comp Ψ :=
  GradedHom.ext fun _ => AsymptoticAlgebra.map_mk _ _

lemma snd_comp_fieldAsympPair :
    (AsymptoticAlgebra.map (GradedHom.snd _ _)).comp (fieldAsympPair Ψ Ψ') =
      (mulAsymp (C := C) (F := F') (k := k)).comp Ψ' :=
  GradedHom.ext fun _ => AsymptoticAlgebra.map_mk _ _

variable {Ψ Ψ'} (hc : ∀ f x, Ψ f x ∈ δ.commutant) (hc' : ∀ f x, Ψ' f x ∈ δ'.commutant)

include hc hc' in
lemma gradedCommute_pair :
    GradedHom.GradedCommute (diracAsympPair δ δ') (fieldAsympPair Ψ Ψ') :=
  gradedCommute_of_prod
    (by rw [fst_comp_diracAsympPair, fst_comp_fieldAsympPair]
        exact δ.gradedCommute_diracAsymp_fieldAsymp Ψ hc)
    (by rw [snd_comp_diracAsympPair, snd_comp_fieldAsympPair]
        exact δ'.gradedCommute_diracAsymp_fieldAsymp Ψ' hc')

/-- The pair `(σ^Ψ, σ^{Ψ'})` as one graded sum in `𝔄(L × L')`. -/
def diracSumPair : 𝒮 →⋆ᵍ 𝔄 (𝓛[C](L2F C F k) × 𝓛[C](L2F C F' k)) :=
  gradedSum (diracAsympPair δ δ') (fieldAsympPair Ψ Ψ') (gradedCommute_pair δ δ' hc hc')

lemma fst_comp_diracSumPair :
    (AsymptoticAlgebra.map (GradedHom.fst _ _)).comp (diracSumPair δ δ' hc hc') =
      δ.diracSum Ψ hc :=
  (gradedSum_comp _ _ _ _).trans (gradedSum_congr _ _ (fst_comp_diracAsympPair δ δ')
    (fst_comp_fieldAsympPair Ψ Ψ'))

lemma snd_comp_diracSumPair :
    (AsymptoticAlgebra.map (GradedHom.snd _ _)).comp (diracSumPair δ δ' hc hc') =
      δ'.diracSum Ψ' hc' :=
  (gradedSum_comp _ _ _ _).trans (gradedSum_congr _ _ (snd_comp_diracAsympPair δ δ')
    (snd_comp_fieldAsympPair Ψ Ψ'))

/-- Vault `dirac_class_properties`, item 4: under the unitary
`L²(ℝᵏ) ⊗ (F ⊕ F') ≅ (L²(ℝᵏ) ⊗ F) ⊕ (L²(ℝᵏ) ⊗ F')`, `σ^{Ψ ⊕ Ψ'}` corresponds to
`σ^Ψ ⊕ σ^{Ψ'}`. -/
theorem map_sumU_conj_comp_diracSum
    (hcs : ∀ f x, sumC0 Ψ Ψ' f x ∈ (δ.sum δ').commutant) :
    (AsymptoticAlgebra.map (sumU (C := C) k F F').conj).comp
        ((δ.sum δ').diracSum (sumC0 Ψ Ψ') hcs) =
      (AsymptoticAlgebra.map (blockDiagHom C (L2F C F k) (L2F C F' k))).comp
        (diracSumPair δ δ' hc hc') := by
  refine (gradedSum_comp _ _ _ _).trans ((gradedSum_congr _ _ ?_ ?_).trans
    (gradedSum_comp _ _ _ _).symm)
  · exact GradedHom.ext fun f => (AsymptoticAlgebra.map_mk _ _).trans
      ((congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
        sumU_conj_diracCalc δ δ' (lt_of_lt_of_le one_pos t.2) f)).trans
        (AsymptoticAlgebra.map_mk _ _).symm)
  · exact GradedHom.ext fun f => (AsymptoticAlgebra.map_mk _ _).trans
      ((congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun t =>
        sumU_conj_mulHom_sumC0 Ψ Ψ' t f)).trans (AsymptoticAlgebra.map_mk _ _).symm)

set_option maxHeartbeats 400000 in
-- the carriers `GHilb.sum` and `⊕[C]` are unified through their instances
/-- The hom-level identity behind additivity: `σ^{Ψ⊕Ψ'}`, transported along `L²(ℝᵏ) ⊗ (F ⊕ F') ≅
(L²(ℝᵏ) ⊗ F) ⊕ (L²(ℝᵏ) ⊗ F')`, is `σ^Ψ ⊕ σ^{Ψ'}`. -/
theorem map_sumU_comp_diracSumK_apply (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F))
    (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F'))
    (hcs : ∀ f x, sumC0 Ψ Ψ' f x ∈ (δ.sum δ').commutant)
    (hKs : ∀ f x, sumC0 Ψ Ψ' f x ∈ 𝒦[C](F ⊕[C] F')) :
    ∀ f, ((AsymptoticAlgebra.map (sumU (C := C) k F F').toIsometry.embCompacts).comp
    ((δ.sum δ').diracSumK (sumC0 Ψ Ψ') hcs hKs)) f =
    AsymptoticAlgebra.map (EvenIsometry.inl C (L2FG C F k) (L2FG C F' k)).embCompacts
        (δ.diracSumK Ψ hc hK f) +
      AsymptoticAlgebra.map (EvenIsometry.inr C (L2FG C F k) (L2FG C F' k)).embCompacts
        (δ'.diracSumK Ψ' hc' hK' f) := by
  have hj : (𝒦[C]((L2FG C F k).sum (L2FG C F' k))).incl.comp
      (sumU (C := C) k F F').toIsometry.embCompacts =
      (sumU (C := C) k F F').conj.comp (𝒦[C](L2FG C (F ⊕[C] F') k)).incl :=
    GradedHom.ext fun K => EvenUnitary.embCompacts_toIsometry _ K
  have hl : (𝒦[C]((L2FG C F k).sum (L2FG C F' k))).incl.comp
      (EvenIsometry.inl C (L2FG C F k) (L2FG C F' k)).embCompacts =
      (inlHom C (L2F C F k) (L2F C F' k)).comp (𝒦[C](L2FG C F k)).incl :=
    GradedHom.ext fun K => EvenIsometry.embCompacts_eq_of_isEmb
      (EvenIsometry.isEmb_inl (K : 𝓛[C](L2F C F k)))
  have hr : (𝒦[C]((L2FG C F k).sum (L2FG C F' k))).incl.comp
      (EvenIsometry.inr C (L2FG C F k) (L2FG C F' k)).embCompacts =
      (inrHom C (L2F C F k) (L2F C F' k)).comp (𝒦[C](L2FG C F' k)).incl :=
    GradedHom.ext fun K => EvenIsometry.embCompacts_eq_of_isEmb
      (EvenIsometry.isEmb_inr (K : 𝓛[C](L2F C F' k)))
  intro f
  refine AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _) ?_
  have hσ := DFunLike.congr_fun
    ((δ.sum δ').map_incl_comp_diracSumK (sumC0 Ψ Ψ') hcs hKs) f
  have hσ1 := DFunLike.congr_fun (δ.map_incl_comp_diracSumK Ψ hc hK) f
  have hσ2 := DFunLike.congr_fun (δ'.map_incl_comp_diracSumK Ψ' hc' hK') f
  have hp := DFunLike.congr_fun (map_sumU_conj_comp_diracSum δ δ' hc hc' hcs) f
  have hp1 := DFunLike.congr_fun (fst_comp_diracSumPair δ δ' hc hc') f
  have hp2 := DFunLike.congr_fun (snd_comp_diracSumPair δ δ' hc hc') f
  refine ((AsymptoticAlgebra.map_map _ _ _).trans
    ((congrArg (fun r => AsymptoticAlgebra.map r
      ((δ.sum δ').diracSumK (sumC0 Ψ Ψ') hcs hKs f)) hj).trans
    ((AsymptoticAlgebra.map_map _ _ _).symm.trans
    ((congrArg (AsymptoticAlgebra.map (sumU (C := C) k F F').conj) hσ).trans
    (hp.trans (map_blockDiagHom_eq _)))))).trans ?_
  refine Eq.trans ?_ (map_add _ _ _).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg (AsymptoticAlgebra.map (inlHom C (L2F C F k) (L2F C F' k)))
      (hp1.trans hσ1.symm)).trans ((AsymptoticAlgebra.map_map _ _ _).trans ?_)
    exact (congrArg (fun r => AsymptoticAlgebra.map r (δ.diracSumK Ψ hc hK f)) hl.symm).trans
      (AsymptoticAlgebra.map_map _ _ _).symm
  · refine (congrArg (AsymptoticAlgebra.map (inrHom C (L2F C F k) (L2F C F' k)))
      (hp2.trans hσ2.symm)).trans ((AsymptoticAlgebra.map_map _ _ _).trans ?_)
    exact (congrArg (fun r => AsymptoticAlgebra.map r (δ'.diracSumK Ψ' hc' hK' f))
      hr.symm).trans (AsymptoticAlgebra.map_map _ _ _).symm

set_option maxHeartbeats 400000 in
-- the carriers `GHilb.sum` and `⊕[C]` are unified through their instances
/-- Vault `dirac_class_properties`, item 4 (**additivity**):
`∂_{δ ⊕ δ'}(Ψ ⊕ Ψ') = ∂_δ(Ψ) + ∂_{δ'}(Ψ')`. -/
theorem diracClass_sum (hK : ∀ f x, Ψ f x ∈ 𝒦[C](F)) (hK' : ∀ f x, Ψ' f x ∈ 𝒦[C](F'))
    (hcs : ∀ f x, sumC0 Ψ Ψ' f x ∈ (δ.sum δ').commutant)
    (hKs : ∀ f x, sumC0 Ψ Ψ' f x ∈ 𝒦[C](F ⊕[C] F')) :
    (δ.sum δ').diracClass (sumC0 Ψ Ψ') hcs hKs =
      δ.diracClass Ψ hc hK + δ'.diracClass Ψ' hc' hK' := by
  have h := map_sumU_comp_diracSumK_apply δ δ' hc hc' hK hK' hcs hKs
  calc (δ.sum δ').diracClass (sumC0 Ψ Ψ') hcs hKs
      = cayleyClass ((L2FG C F k).sum (L2FG C F' k))
          ((AsymptoticAlgebra.map (sumU (C := C) k F F').toIsometry.embCompacts).comp
            ((δ.sum δ').diracSumK (sumC0 Ψ Ψ') hcs hKs)) :=
        (cayleyClass_embCompacts (B := C) (G := L2FG C (F ⊕[C] F') k)
          (G' := (L2FG C F k).sum (L2FG C F' k)) (sumU (C := C) k F F').toIsometry _).symm
    _ = _ := cayleyClass_add _ _ _ h

end Additivity

end IndexTheory.Bott
