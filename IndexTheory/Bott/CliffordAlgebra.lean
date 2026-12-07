/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.ScalarHilbert
public import IndexTheory.HilbertModules.HilbertSpaceTensorIdentities
public import IndexTheory.Analysis.ExteriorAlgebra
public import IndexTheory.CStarAlgebra.Parity
public import IndexTheory.CStarAlgebra.GradedSubalgebra

@[expose] public section

/-!
# Graded commutants and Clifford coefficient algebras

Vault: `statements/graded_commutant_subalgebra.md` (and its proof),
`definitions/clifford_coefficient_algebra.md` (item 1),
`definitions/clifford_coefficient_homomorphisms.md` (items 1–3, values),
`statements/clifford_coefficient_homomorphisms_properties.md` (item 1, values),
`definitions/clifford_orthogonal_action.md` (value level). Plain (complex) versions only.

## Main definitions

* `GradedCommutesWith T s`: `T₀ s = s T₀` and `T₁ s = ε(s) T₁` (even/odd parts of `T`).
* `GradedSubalgebra.gradedCommutant S hhom hstar`: the graded commutant `L^S` of a set `S` of
  homogeneous elements closed under `s ↦ ±s⋆`, a `GradedSubalgebra L`;
  `GradedSubalgebra.infIdeal B J`: `B ∩ J` for a grading-invariant closed ⋆-ideal `J`.
* `ExtH m`: `Λ_m` as a graded Hilbert space (the carrier of `GHilb.exterior m`);
  `cliffOp m v = ĉ(v) = c₋(v)` in `𝓛_ℂ(Λ_m)`; `cliffTensor A F m v = ĉ(v) ⊗ 1` on `Λ_m ⊗ F`.
* `cliffCommutant A F m`, `cliffCompactsGen A F m` (commutant ∩ compacts) for any graded Hilbert
  `A`-module `F`; `cliffCompacts H A m = 𝒦^H_{m,A}` (`F = H ⊗ A`), `cliffCoeff A m = D_{m,A}`
  (`F = A`).
* `extUnitary g = Λ(g)` (even unitary of `Λ_m`), `extTensor A F g = Λ(g) ⊗ 1`, and
  `cliffRho A F g`: conjugation by `Λ(g) ⊗ 1` as a graded ⋆-homomorphism of
  `cliffCompactsGen A F m` (vault `ρ_g` on values; `cliffCompactsRho`, `cliffCoeffRho`).
* `pointUnitary A F : Λ_0 ⊗ F ≅ F` and `pointHom A = ε_A : A → D_{0,A}`.
* `TwistedIsometry E E' ψ` (`⟨jx, jy⟩ = ψ⟨x, y⟩`), its pushforward isometry `push : E ⊗_ψ A' → E'`
  and `compacts : 𝒦_A(E) → 𝒦_{A'}(E')`, `T ↦ j_*(U (T ⊗ 1) U⁻¹)`; `coeffMap ψ H`
  (`ξ ⊗ a ↦ ξ ⊗ ψ a`), `coeffCompacts ψ H`, and `cliffCoeffHom ψ m = id ⊗ ψ : D_{m,A} → D_{m,A'}`.
* General `V`: `cliffBasis V`, `cliffOpV`, `cliffTensorV`, `cliffCompactsV H A V`,
  `cliffCoeffV A V`, `orthCoord ι`, `cliffRhoV A F ι`.

## Main statements

* `GradedCommutesWith.iff_of_isEven`, `iff_of_isOdd`, `iff_of_isEven_left`, `iff_of_isOdd_left`;
  `GradedSubalgebra.map_mem_gradedCommutant`.
* `mem_cliffCommutant_iff`, `mem_cliffCommutant_iff_basis` (basis vectors suffice),
  `mem_cliffCompacts_iff`, `mem_cliffCoeff_iff`, `mem_cliffCompactsGen_dim_zero`.
* `extUnitary_conj_cliffOp`, `extTensor_conj_cliffTensor`: `Λ(g) ĉ(v) Λ(g)⁻¹ = ĉ(gv)`.
* `cliffRho_one`, `cliffRho_mul`, `cliffRho_bijective`; `pointHom_apply_tmul`,
  `pointHom_bijective`; `cliffCoeffHom_apply`, `cliffCoeffHom_apply_tmul`, `cliffCoeffHom_id`,
  `cliffCoeffHom_comp`, `cliffCoeffHom_comp_cliffRho`; `TwistedIsometry.compacts_θ`.

## Deviations

* Graded commutation of an arbitrary `T` with `s` is defined through the even and odd parts of `T`
  and `ε(s)` instead of `(-1)^{∂s}`; for homogeneous `s` this is the vault's definition
  (`iff_of_isEven`, `iff_of_isOdd`, and for homogeneous `T` `iff_of_isEven_left`,
  `iff_of_isOdd_left`).
* The Clifford commutants are defined for `Λ_m ⊗ F` with an arbitrary graded Hilbert `A`-module
  `F` (`cliffCompactsGen`); `𝒦^H_{m,A}` and `D_{m,A}` are the abbreviations `F = H ⊗ A` and
  `F = A`. As in the vault's construction they are graded subalgebras of `𝓛_A(Λ_m ⊗ F)` (commutant
  in `𝓛` intersected with the compacts), all of whose elements are compact.
* `Λ_0` is `EuclideanSpace ℂ (Finset (Fin 0))`, not literally `ℂ`; `ε_A` uses the even unitary
  `Λ_0 ⊗ A ≅ A`, `ξ ⊗ b ↦ ξ(∅) b` (`pointUnitary`), and its value formula is
  `ε_A(a)(ξ ⊗ b) = ξ ⊗ a b`.
* Only the values of `ρ_ι`, `ε_A`, `id ⊗ ψ` are treated (maps between `D_{m,A}`, resp.
  `𝒦^H_{m,A}` for `ρ`); the function algebras `C₀(V, D_{V,A})` come in a later file.
* Isometries: only orthogonal transformations `g ∈ O(m)` of `ℝ^m` (and `ι ∈ O(V)`) are treated;
  `extMap` is only defined for `ℝ^m ≃ ℝ^m`, and an isometry `V ≃ V'` forces `dim V = dim V'`.
* `id ⊗ ψ`: the vault's `(j_ψ)_* ∘ Ad(U_ψ)` (with `E_ψ` the image of `U_ψ`) is
  `EvenIsometry.embCompacts` of the even isometry `U_ψ = (coeffTwisted ψ H).push`, which needs
  neither an adjoint of `U_ψ` nor the image submodule; it is characterised by
  `θ_{x,y} ↦ θ_{U x, U y}` (`TwistedIsometry.compacts_θ`). The value formula is stated as
  `(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `Λ_m ⊗ A` (`cliffCoeffHom_apply`). The family
  version on `𝒦^H_{m,A}` (properties item 3) is not part of this file.
* General `V` (DESIGN decision 4, change of model): `Λ_V := Λ_{dim V}` with
  `ĉ_V(v) := ĉ(b.repr v)` for the fixed orthonormal basis `b = stdOrthonormalBasis ℝ V`, and
  `Λ(ι) := Λ(b.repr ∘ ι ∘ b.repr⁻¹)` for `ι ∈ O(V)`. The commutant does not depend on `b`
  (`mem_cliffCommutant_iff_V`: it is the commutant of `{ĉ(w) ⊗ 1 | w ∈ ℝ^{dim V}}`).
-/

open scoped RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory

open HilbertModules

/-! ### Graded commutation with a homogeneous element -/

section GradedCommutant

variable {L : Type*} [NonUnitalCStarAlgebra L] [Grading L]

/-- `T` **graded-commutes** with `s` (vault `graded_commutant_subalgebra`): the even and odd parts
`T₀ = (T + ε T)/2`, `T₁ = (T - ε T)/2` satisfy `T₀ s = s T₀` and `T₁ s = ε(s) T₁`. For homogeneous
`s` (`ε s = (-1)^{∂s} s`) this is the vault's `T_j s = (-1)^{j ∂s} s T_j`; the formulation with
`ε(s)` needs no degree and is linear in `s`. -/
def GradedCommutesWith (T s : L) : Prop :=
  Grading.evenPart T * s = s * Grading.evenPart T ∧
    Grading.oddPart T * s = grading s * Grading.oddPart T

namespace GradedCommutesWith

variable {T T' s s' : L}

/-- For an even `s`, graded commutation is commutation. -/
theorem iff_of_isEven (hs : IsEven s) : GradedCommutesWith T s ↔ T * s = s * T := by
  constructor
  · rintro ⟨h0, h1⟩
    rw [hs.grading_eq] at h1
    conv_lhs => rw [← Grading.evenPart_add_oddPart T]
    conv_rhs => rw [← Grading.evenPart_add_oddPart T]
    rw [add_mul, mul_add, h0, h1]
  · intro h
    have hε : grading T * s = s * grading T := by
      have := congrArg grading h
      rwa [map_mul, map_mul, hs.grading_eq] at this
    refine ⟨?_, ?_⟩
    · simp only [Grading.evenPart, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h, hε]
    · simp only [Grading.oddPart, hs.grading_eq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
        h, hε]

/-- For an odd `s`, graded commutation means `T s = s ε(T)`. -/
theorem iff_of_isOdd (hs : IsOdd s) : GradedCommutesWith T s ↔ T * s = s * grading T := by
  constructor
  · rintro ⟨h0, h1⟩
    rw [hs.grading_eq] at h1
    conv_lhs => rw [← Grading.evenPart_add_oddPart T]
    rw [← Grading.evenPart_sub_oddPart T, add_mul, h0, h1, mul_sub, neg_mul, sub_eq_add_neg]
  · intro h
    have hε : grading T * s = s * T := by
      have := congrArg grading h
      rw [map_mul, map_mul, hs.grading_eq, Grading.grading_grading, mul_neg, neg_mul] at this
      exact neg_injective this
    refine ⟨?_, ?_⟩
    · simp only [Grading.evenPart, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h, hε,
        add_comm]
    · simp only [Grading.oddPart, hs.grading_eq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
        h, hε, neg_mul, neg_sub_neg]

/-- For an even `T`, graded commutation with `s` is commutation (vault: `Ts = (-1)^{∂T ∂s} sT`
with `∂T = 0`). -/
theorem iff_of_isEven_left (hT : IsEven T) : GradedCommutesWith T s ↔ T * s = s * T := by
  rw [GradedCommutesWith, Grading.evenPart_of_isEven hT, Grading.oddPart_of_isEven hT, zero_mul,
    mul_zero]
  exact and_iff_left rfl

/-- For an odd `T`, graded commutation with `s` means `T s = ε(s) T` (vault:
`Ts = (-1)^{∂s} sT` for homogeneous `s`). -/
theorem iff_of_isOdd_left (hT : IsOdd T) : GradedCommutesWith T s ↔ T * s = grading s * T := by
  rw [GradedCommutesWith, Grading.evenPart_of_isOdd hT, Grading.oddPart_of_isOdd hT, zero_mul,
    mul_zero]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

lemma zero_left (s : L) : GradedCommutesWith (0 : L) s := by
  simp [GradedCommutesWith]

lemma zero_right (T : L) : GradedCommutesWith T (0 : L) := by
  simp [GradedCommutesWith]

lemma add_left (h : GradedCommutesWith T s) (h' : GradedCommutesWith T' s) :
    GradedCommutesWith (T + T') s := by
  refine ⟨?_, ?_⟩
  · rw [Grading.evenPart_add, add_mul, mul_add, h.1, h'.1]
  · rw [Grading.oddPart_add, add_mul, mul_add, h.2, h'.2]

lemma smul_left (h : GradedCommutesWith T s) (c : ℂ) : GradedCommutesWith (c • T) s := by
  refine ⟨?_, ?_⟩
  · rw [Grading.evenPart_smul, smul_mul_assoc, mul_smul_comm, h.1]
  · rw [Grading.oddPart_smul, smul_mul_assoc, mul_smul_comm, h.2]

lemma add_right (h : GradedCommutesWith T s) (h' : GradedCommutesWith T s') :
    GradedCommutesWith T (s + s') := by
  refine ⟨?_, ?_⟩
  · rw [mul_add, add_mul, h.1, h'.1]
  · rw [mul_add, map_add, add_mul, h.2, h'.2]

lemma smul_right (h : GradedCommutesWith T s) (c : ℂ) : GradedCommutesWith T (c • s) := by
  refine ⟨?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, h.1]
  · rw [mul_smul_comm, map_smul, smul_mul_assoc, h.2]

lemma neg_right (h : GradedCommutesWith T s) : GradedCommutesWith T (-s) := by
  simpa using h.smul_right (-1)

lemma of_neg_right (h : GradedCommutesWith T (-s)) : GradedCommutesWith T s := by
  simpa using h.neg_right

lemma sum_right {ι : Type*} (t : Finset ι) {f : ι → L} (h : ∀ i ∈ t, GradedCommutesWith T (f i)) :
    GradedCommutesWith T (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_right T
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add_right
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma grading_left (h : GradedCommutesWith T s) : GradedCommutesWith (grading T) s := by
  refine ⟨?_, ?_⟩
  · rw [Grading.evenPart_grading, h.1]
  · rw [Grading.oddPart_grading, neg_mul, mul_neg, h.2]

/-- Graded ⋆-homomorphisms preserve graded commutation. -/
lemma map {L' : Type*} [NonUnitalCStarAlgebra L'] [Grading L'] (f : L →⋆ᵍ L')
    (h : GradedCommutesWith T s) : GradedCommutesWith (f T) (f s) := by
  have he : f (Grading.evenPart T) = Grading.evenPart (f T) := by
    simp only [Grading.evenPart, map_smul, map_add, f.map_grading]
  have ho : f (Grading.oddPart T) = Grading.oddPart (f T) := by
    simp only [Grading.oddPart, map_smul, map_sub, f.map_grading]
  refine ⟨?_, ?_⟩
  · rw [← he, ← map_mul, h.1, map_mul]
  · rw [← ho, ← f.map_grading, ← map_mul, h.2, map_mul]

end GradedCommutesWith

namespace GradedSubalgebra

/-- Vault `graded_commutant_subalgebra`: for a set `S` of homogeneous elements of a graded
C⋆-algebra `L` with `s⋆ ∈ S` or `-s⋆ ∈ S` for every `s ∈ S`, the **graded commutant**
`L^S = {T | T graded-commutes with every s ∈ S}` is a norm-closed, grading-invariant
⋆-subalgebra. -/
def gradedCommutant (S : Set L) (hhom : ∀ s ∈ S, IsEven s ∨ IsOdd s)
    (hstar : ∀ s ∈ S, star s ∈ S ∨ -star s ∈ S) : GradedSubalgebra L where
  carrier := {T | ∀ s ∈ S, GradedCommutesWith T s}
  add_mem' hT hT' s hs := (hT s hs).add_left (hT' s hs)
  zero_mem' s _ := GradedCommutesWith.zero_left s
  mul_mem' {T T'} hT hT' s hs := by
    rcases hhom s hs with he | ho
    · have h1 := (GradedCommutesWith.iff_of_isEven he).mp (hT s hs)
      have h2 := (GradedCommutesWith.iff_of_isEven he).mp (hT' s hs)
      rw [GradedCommutesWith.iff_of_isEven he, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    · have h1 := (GradedCommutesWith.iff_of_isOdd ho).mp (hT s hs)
      have h2 := (GradedCommutesWith.iff_of_isOdd ho).mp (hT' s hs)
      rw [GradedCommutesWith.iff_of_isOdd ho, mul_assoc, h2, ← mul_assoc, h1, mul_assoc,
        map_mul]
  smul_mem' c T hT s hs := (hT s hs).smul_left c
  star_mem' {T} hT s hs := by
    have hx : GradedCommutesWith T (star s) := by
      rcases hstar s hs with h | h
      · exact hT _ h
      · exact (hT _ h).of_neg_right
    rcases hhom s hs with he | ho
    · rw [GradedCommutesWith.iff_of_isEven he]
      rw [GradedCommutesWith.iff_of_isEven he.star] at hx
      have := congrArg star hx
      rwa [star_mul, star_mul, star_star, eq_comm] at this
    · rw [GradedCommutesWith.iff_of_isOdd ho]
      rw [GradedCommutesWith.iff_of_isOdd ho.star] at hx
      have h1 := congrArg star hx
      rw [star_mul, star_mul, star_star, ← map_star] at h1
      -- h1 : s * star T = grading (star T) * s
      have h2 := congrArg grading h1
      rw [map_mul, map_mul, ho.grading_eq, Grading.grading_grading, neg_mul, mul_neg] at h2
      exact (neg_injective h2).symm
  isClosed' := by
    have hc0 : Continuous (Grading.evenPart : L → L) :=
      continuous_const.smul (continuous_id.add continuous_grading)
    have hc1 : Continuous (Grading.oddPart : L → L) :=
      continuous_const.smul (continuous_id.sub continuous_grading)
    have : {T : L | ∀ s ∈ S, GradedCommutesWith T s} =
        ⋂ s ∈ S, ({T | Grading.evenPart T * s = s * Grading.evenPart T} ∩
          {T | Grading.oddPart T * s = grading s * Grading.oddPart T}) := by
      ext T
      simp only [Set.mem_iInter, Set.mem_inter_iff, GradedCommutesWith]
      rfl
    change IsClosed {T : L | ∀ s ∈ S, GradedCommutesWith T s}
    rw [this]
    exact isClosed_biInter fun s _ =>
      (isClosed_eq (hc0.mul continuous_const) (continuous_const.mul hc0)).inter
        (isClosed_eq (hc1.mul continuous_const) (continuous_const.mul hc1))
  grading_mem' {T} hT s hs := (hT s hs).grading_left

variable {S : Set L} {hhom : ∀ s ∈ S, IsEven s ∨ IsOdd s}
  {hstar : ∀ s ∈ S, star s ∈ S ∨ -star s ∈ S}

@[simp] lemma mem_gradedCommutant {T : L} :
    T ∈ gradedCommutant S hhom hstar ↔ ∀ s ∈ S, GradedCommutesWith T s := Iff.rfl

/-- Graded ⋆-homomorphisms map graded commutants into graded commutants, provided every element
of the target set is the image of an element of the source set. -/
lemma map_mem_gradedCommutant {L' : Type*} [NonUnitalCStarAlgebra L'] [Grading L']
    (f : L →⋆ᵍ L') {S' : Set L'} {hhom' : ∀ s ∈ S', IsEven s ∨ IsOdd s}
    {hstar' : ∀ s ∈ S', star s ∈ S' ∨ -star s ∈ S'} (hS : S' ⊆ f '' S) {T : L}
    (hT : T ∈ gradedCommutant S hhom hstar) : f T ∈ gradedCommutant S' hhom' hstar' := by
  intro s' hs'
  obtain ⟨s, hs, rfl⟩ := hS hs'
  exact (hT s hs).map f

/-- Vault `graded_commutant_subalgebra` (last sentence): the intersection of a closed graded
⋆-subalgebra with a grading-invariant closed ⋆-ideal is a closed graded ⋆-subalgebra. -/
def infIdeal (B : GradedSubalgebra L) (J : ClosedStarIdeal L) [J.GradingInvariant] :
    GradedSubalgebra L where
  carrier := {T | T ∈ B ∧ T ∈ J}
  add_mem' hT hT' := ⟨B.add_mem' hT.1 hT'.1, add_mem hT.2 hT'.2⟩
  zero_mem' := ⟨B.zero_mem', zero_mem J⟩
  mul_mem' hT hT' := ⟨B.mul_mem' hT.1 hT'.1, mul_mem hT.2 hT'.2⟩
  smul_mem' c _ hT := ⟨B.smul_mem' c hT.1, SMulMemClass.smul_mem c hT.2⟩
  star_mem' hT := ⟨B.star_mem' hT.1, StarMemClass.star_mem hT.2⟩
  isClosed' := B.isClosed'.inter J.isClosed
  grading_mem' hT := ⟨B.grading_mem' hT.1, ClosedStarIdeal.GradingInvariant.grading_mem hT.2⟩

@[simp] lemma mem_infIdeal {B : GradedSubalgebra L} {J : ClosedStarIdeal L} [J.GradingInvariant]
    {T : L} : T ∈ B.infIdeal J ↔ T ∈ B ∧ T ∈ J := Iff.rfl

/-- The inclusion of `B ∩ J` into `J`, as a graded ⋆-homomorphism. -/
def infIdealToIdeal (B : GradedSubalgebra L) (J : ClosedStarIdeal L) [J.GradingInvariant] :
    (B.infIdeal J).Carrier →⋆ᵍ J :=
  J.codRestrict (B.infIdeal J).incl fun T => T.2.2

@[simp] lemma coe_infIdealToIdeal (B : GradedSubalgebra L) (J : ClosedStarIdeal L)
    [J.GradingInvariant] (T : (B.infIdeal J).Carrier) :
    (infIdealToIdeal B J T : L) = (B.infIdeal J).incl T := rfl

end GradedSubalgebra

end GradedCommutant

/-! ### The Clifford operators `ĉ(v)` on `Λ_m` -/

namespace Bott

open KTheory

section CliffOp

open Analysis.Exterior (V stdVec)

variable {m : ℕ}

variable (m) in
/-- `Λ_m` as a graded Hilbert space (`γ e_I = (-1)^{|I|} e_I`): the carrier of
`GHilb.exterior m` (`coe_ghilbExterior`). -/
abbrev ExtH : Type := ScalarHilb (Analysis.Exterior.Λ m) (HilbGrading.exterior m)

variable (m) in
lemma coe_ghilbExterior : ((GHilb.exterior m : GHilb ℂ) : Type) = ExtH m := rfl

variable (m) in
/-- The grading of `GHilb.exterior m` is the grading operator `γ_Λ` of `ExteriorAlgebra`. -/
lemma exterior_toCLM : (HilbGrading.exterior m).toCLM = Analysis.Exterior.grading m :=
  ContinuousLinearMap.ext fun x => PiLp.ext fun I => by
    rw [HilbGrading.toCLM_apply, HilbGrading.exterior_apply, Analysis.Exterior.grading_apply]

variable (m) in
/-- Vault `clifford_coefficient_algebra`: the odd operator `ĉ(v) = c₋(v)` of
`exterior_algebra_operators`, as an adjointable operator on the graded Hilbert space `Λ_m`. -/
def cliffOp (v : V m) : 𝓛[ℂ](ExtH m) :=
  ScalarHilb.toAdjointable (HilbGrading.exterior m) (Analysis.Exterior.cMinus m v)

lemma cliffOp_apply (v : V m) (x : ExtH m) :
    cliffOp m v x = Analysis.Exterior.cMinus m v (show Analysis.Exterior.Λ m from x) := rfl

/-- `ĉ(v)` is odd. -/
theorem isOdd_cliffOp (v : V m) : IsOdd (cliffOp m v) := by
  rw [IsOdd, cliffOp, ScalarHilb.grading_toAdjointable, exterior_toCLM,
    Analysis.Exterior.grading_mul_cMinus, neg_mul, mul_assoc, Analysis.Exterior.grading_mul_self,
    mul_one, map_neg]

/-- `ĉ(v)⋆ = -ĉ(v)`. -/
theorem star_cliffOp (v : V m) : star (cliffOp m v) = -cliffOp m v := by
  rw [cliffOp, ← map_star, Analysis.Exterior.star_cMinus, map_neg]

lemma cliffOp_neg (v : V m) : cliffOp m (-v) = -cliffOp m v := by
  rw [cliffOp, map_neg, map_neg]
  rfl

lemma cliffOp_zero : cliffOp m 0 = 0 := by
  rw [cliffOp, map_zero, map_zero]

/-- `c₋(v) = ∑ⱼ vⱼ c₋(e_j)`. -/
lemma cMinus_eq_sum (v : V m) :
    Analysis.Exterior.cMinus m v =
      ∑ j, ((v j : ℝ) : ℂ) • Analysis.Exterior.cMinus m (stdVec j) := by
  simp only [Analysis.Exterior.cMinus, LinearMap.sub_apply, Analysis.Exterior.eps_stdVec,
    Analysis.Exterior.iota_stdVec, smul_sub, Finset.sum_sub_distrib]
  rfl

/-- `ĉ(v) = ∑ⱼ vⱼ ĉ(e_j)`. -/
lemma cliffOp_eq_sum (v : V m) : cliffOp m v = ∑ j, ((v j : ℝ) : ℂ) • cliffOp m (stdVec j) := by
  rw [cliffOp, cMinus_eq_sum, map_sum]
  simp only [map_smul]
  rfl

/-- On `ℝ⁰` every `ĉ(v)` vanishes. -/
lemma cliffOp_dim_zero (v : V 0) : cliffOp 0 v = 0 := by
  have : v = 0 := PiLp.ext fun i => i.elim0
  rw [this, cliffOp_zero]

end CliffOp

/-! ### Clifford commutants -/

section Commutant

open Analysis.Exterior (V stdVec)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]
variable (m : ℕ)

/-- `ĉ(v) ⊗ 1` on `Λ_m ⊗ F` (vault `clifford_coefficient_algebra`, item 1). -/
def cliffTensor (v : V m) : 𝓛[A](ExtH m ⊗ᴴ[A] F) := HilbTensor.tensorOne A (ExtH m) F (cliffOp m v)

variable {m}

/-- `ĉ(v) ⊗ 1` is odd. -/
theorem isOdd_cliffTensor (v : V m) : IsOdd (cliffTensor A F m v) :=
  (isOdd_cliffOp v).map _

/-- `(ĉ(v) ⊗ 1)⋆ = ĉ(-v) ⊗ 1 = -(ĉ(v) ⊗ 1)`. -/
theorem star_cliffTensor (v : V m) : star (cliffTensor A F m v) = cliffTensor A F m (-v) := by
  rw [cliffTensor, ← map_star, star_cliffOp, ← cliffOp_neg]
  rfl

lemma cliffTensor_neg (v : V m) : cliffTensor A F m (-v) = -cliffTensor A F m v := by
  rw [cliffTensor, cliffOp_neg, map_neg]
  rfl

lemma cliffTensor_eq_sum (v : V m) :
    cliffTensor A F m v = ∑ j, ((v j : ℝ) : ℂ) • cliffTensor A F m (stdVec j) := by
  rw [cliffTensor, cliffOp_eq_sum, map_sum]
  simp only [map_smul]
  rfl

lemma cliffTensor_dim_zero (v : V 0) : cliffTensor A F 0 v = 0 := by
  rw [cliffTensor, cliffOp_dim_zero, map_zero]

variable (m)

/-- The set `{ĉ(v) ⊗ 1 | v ∈ ℝ^m}` of odd operators on `Λ_m ⊗ F`. -/
def cliffSet : Set 𝓛[A](ExtH m ⊗ᴴ[A] F) := Set.range (cliffTensor A F m)

lemma cliffSet_homogeneous : ∀ s ∈ cliffSet A F m, IsEven s ∨ IsOdd s := by
  rintro _ ⟨v, rfl⟩
  exact Or.inr (isOdd_cliffTensor A F v)

lemma cliffSet_star : ∀ s ∈ cliffSet A F m, star s ∈ cliffSet A F m ∨ -star s ∈ cliffSet A F m := by
  rintro _ ⟨v, rfl⟩
  exact Or.inl ⟨-v, (star_cliffTensor A F v).symm⟩

/-- The graded commutant of `{ĉ(v) ⊗ 1}` in `𝓛_A(Λ_m ⊗ F)` (vault `graded_commutant_subalgebra`
applied to `clifford_coefficient_algebra`, item 1). -/
def cliffCommutant : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] F) :=
  GradedSubalgebra.gradedCommutant (cliffSet A F m) (cliffSet_homogeneous A F m)
    (cliffSet_star A F m)

/-- The compact operators on `Λ_m ⊗ F` graded-commuting with all `ĉ(v) ⊗ 1`, a closed graded
⋆-subalgebra of `𝓛_A(Λ_m ⊗ F)` (vault `clifford_coefficient_algebra`, item 1, for an arbitrary
graded Hilbert `A`-module `F` in place of `H ⊗ A` resp. `A`). -/
def cliffCompactsGen : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] F) :=
  (cliffCommutant A F m).infIdeal 𝒦[A](ExtH m ⊗ᴴ[A] F)


/-- Vault `clifford_coefficient_algebra`, item 1: `𝒦^H_{m,A}`, the compact operators on
`K^H = Λ_m ⊗ (H ⊗ A)` graded-commuting with all `ĉ(v) ⊗ 1`, `v ∈ ℝ^m`. -/
abbrev cliffCompacts (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (m : ℕ) :
    GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  cliffCompactsGen A (H ⊗ᴴ[A] A) m

/-- Vault `clifford_coefficient_algebra`, item 1: the Clifford coefficient algebra `D_{m,A}`, the
compact operators on `G = Λ_m ⊗ A` graded-commuting with all `ĉ(v) ⊗ 1`, `v ∈ ℝ^m`. -/
abbrev cliffCoeff : GradedSubalgebra 𝓛[A](ExtH m ⊗ᴴ[A] A) := cliffCompactsGen A A m

variable {A F m}

lemma mem_cliffCommutant_iff_gradedCommutesWith {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔ ∀ v, GradedCommutesWith T (cliffTensor A F m v) :=
  ⟨fun h v => h _ ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ => hv ▸ h v⟩

/-- Membership in the Clifford commutant: `T (ĉ(v) ⊗ 1) = (ĉ(v) ⊗ 1) ε(T)` for all `v`. -/
theorem mem_cliffCommutant_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔
      ∀ v, T * cliffTensor A F m v = cliffTensor A F m v * grading T := by
  rw [mem_cliffCommutant_iff_gradedCommutesWith]
  exact forall_congr' fun v => GradedCommutesWith.iff_of_isOdd (isOdd_cliffTensor A F v)

/-- Vault `clifford_coefficient_algebra`, item 1 (parenthetical remark): it suffices to check the
standard basis vectors `e_j`. -/
theorem mem_cliffCommutant_iff_basis {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F m ↔
      ∀ j, T * cliffTensor A F m (stdVec j) = cliffTensor A F m (stdVec j) * grading T := by
  rw [mem_cliffCommutant_iff]
  refine ⟨fun h j => h _, fun h v => ?_⟩
  rw [cliffTensor_eq_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc, h j]

lemma mem_cliffCompactsGen_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) ∧
      ∀ v, T * cliffTensor A F m v = cliffTensor A F m v * grading T := by
  rw [cliffCompactsGen, GradedSubalgebra.mem_infIdeal, mem_cliffCommutant_iff, and_comm]

lemma mem_cliffCompactsGen_iff_basis {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] F) ∧
      ∀ j, T * cliffTensor A F m (stdVec j) = cliffTensor A F m (stdVec j) * grading T := by
  rw [cliffCompactsGen, GradedSubalgebra.mem_infIdeal, mem_cliffCommutant_iff_basis, and_comm]

/-- Membership in `𝒦^H_{m,A}`. -/
theorem mem_cliffCompacts_iff {H : GHilb ℂ} {T : 𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))} :
    T ∈ cliffCompacts H A m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ∧
      ∀ v, T * cliffTensor A _ m v = cliffTensor A _ m v * grading T :=
  mem_cliffCompactsGen_iff

/-- Membership in `D_{m,A}`. -/
theorem mem_cliffCoeff_iff {T : 𝓛[A](ExtH m ⊗ᴴ[A] A)} :
    T ∈ cliffCoeff A m ↔ T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) ∧
      ∀ v, T * cliffTensor A A m v = cliffTensor A A m v * grading T :=
  mem_cliffCompactsGen_iff

/-- For `m = 0` the commutant condition is empty. -/
lemma mem_cliffCommutant_dim_zero (T : 𝓛[A](ExtH 0 ⊗ᴴ[A] F)) : T ∈ cliffCommutant A F 0 :=
  mem_cliffCommutant_iff.mpr fun v => by rw [cliffTensor_dim_zero, mul_zero, zero_mul]

lemma mem_cliffCompactsGen_dim_zero {T : 𝓛[A](ExtH 0 ⊗ᴴ[A] F)} :
    T ∈ cliffCompactsGen A F 0 ↔ T ∈ 𝒦[A](ExtH 0 ⊗ᴴ[A] F) :=
  ⟨fun h => h.2, fun h => ⟨mem_cliffCommutant_dim_zero T, h⟩⟩

end Commutant

/-! ### Orthogonal transformations -/

section Orthogonal

open Analysis.Exterior (V stdVec extMap)

variable {m : ℕ}

/-- `Λ(g)` (`extMap g` of `ExteriorAlgebra`) as an even unitary of the graded Hilbert space
`Λ_m`, for `g ∈ O(m)`. -/
def extUnitary (g : V m ≃ₗᵢ[ℝ] V m) : EvenUnitary ℂ (ExtH m) (ExtH m) :=
  ScalarHilb.evenUnitary (extMap g) fun x => by
    have h := congrArg (fun T : Analysis.Exterior.Λ m →L[ℂ] Analysis.Exterior.Λ m => T x)
      (Analysis.Exterior.extMapOp_mul_grading g)
    change extMap g ((HilbGrading.exterior m).toCLM x) =
      (HilbGrading.exterior m).toCLM (extMap g x)
    rw [exterior_toCLM]
    exact h

lemma extUnitary_apply (g : V m ≃ₗᵢ[ℝ] V m) (x : ExtH m) :
    extUnitary g x = extMap g (show Analysis.Exterior.Λ m from x) := rfl

/-- Vault `exterior_algebra_relations`, item 5, for `ĉ`: `Λ(g) ĉ(v) Λ(g)⁻¹ = ĉ(gv)`
(vault `clifford_orthogonal_action`). -/
theorem extUnitary_conj_cliffOp (g : V m ≃ₗᵢ[ℝ] V m) (v : V m) :
    (extUnitary g).conj (cliffOp m v) = cliffOp m (g v) :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by
    have h := congrArg (fun T : Analysis.Exterior.Λ m →L[ℂ] Analysis.Exterior.Λ m => T x)
      (Analysis.Exterior.extMapOp_mul_cMinus g v)
    exact h

lemma extUnitary_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (x : ExtH m) :
    extUnitary (g * g') x = extUnitary g (extUnitary g' x) := by
  rw [extUnitary_apply, Analysis.Exterior.extMap_mul]
  rfl

lemma extUnitary_one (x : ExtH m) : extUnitary (1 : V m ≃ₗᵢ[ℝ] V m) x = x := by
  rw [extUnitary_apply, Analysis.Exterior.extMap_one]
  rfl

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- The even unitary `Λ(g) ⊗ 1` of `Λ_m ⊗ F`. -/
def extTensor (g : V m ≃ₗᵢ[ℝ] V m) : EvenUnitary A (ExtH m ⊗ᴴ[A] F) (ExtH m ⊗ᴴ[A] F) :=
  InteriorTensor.unitaryTensor (scalarHom A F) (extUnitary g)

variable {A F}

@[simp] lemma extTensor_tmul (g : V m ≃ₗᵢ[ℝ] V m) (ξ : ExtH m) (x : F) :
    extTensor A F g (HilbTensor.tmul A ξ x) = HilbTensor.tmul A (extUnitary g ξ) x :=
  InteriorTensor.unitaryTensor_tmul _ _ ξ x

lemma extTensor_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (u : ExtH m ⊗ᴴ[A] F) :
    extTensor A F (g * g') u = extTensor A F g (extTensor A F g' u) :=
  InteriorTensor.eq_of_tmul _ (EvenUnitary.continuous_coe _)
    ((EvenUnitary.continuous_coe _).comp (EvenUnitary.continuous_coe _))
    (EvenUnitary.map_add _) (fun u v => by
      simp only [Function.comp_apply, EvenUnitary.map_add])
    (fun ξ x => by
      change extTensor A F (g * g') (HilbTensor.tmul A ξ x) =
        extTensor A F g (extTensor A F g' (HilbTensor.tmul A ξ x))
      rw [extTensor_tmul, extTensor_tmul, extTensor_tmul, extUnitary_mul]) u

lemma extTensor_one (u : ExtH m ⊗ᴴ[A] F) : extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m) u = u :=
  InteriorTensor.eq_of_tmul (f := fun u => extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m) u) (g := id) _
    (EvenUnitary.continuous_coe _) continuous_id (EvenUnitary.map_add _) (fun _ _ => rfl)
    (fun ξ x => by
      change extTensor A F 1 (HilbTensor.tmul A ξ x) = HilbTensor.tmul A ξ x
      rw [extTensor_tmul, extUnitary_one]) u

/-- `(Λ(g) ⊗ 1)(ĉ(v) ⊗ 1)(Λ(g) ⊗ 1)⁻¹ = ĉ(gv) ⊗ 1`. -/
theorem extTensor_conj_cliffTensor (g : V m ≃ₗᵢ[ℝ] V m) (v : V m) :
    (extTensor A F g).conj (cliffTensor A F m v) = cliffTensor A F m (g v) :=
  (HilbTensor.unitaryTensor_conj_tensorOne A (extUnitary g) (cliffOp m v)).trans
    (congrArg (HilbTensor.tensorOne A (ExtH m) F) (extUnitary_conj_cliffOp g v))

lemma extTensor_conj_mul (g g' : V m ≃ₗᵢ[ℝ] V m) (T : 𝓛[A](ExtH m ⊗ᴴ[A] F)) :
    (extTensor A F (g * g')).conj T = (extTensor A F g).conj ((extTensor A F g').conj T) :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by
    simp only [extTensor_mul, EvenUnitary.conj_apply_apply]

lemma extTensor_conj_one (T : 𝓛[A](ExtH m ⊗ᴴ[A] F)) :
    (extTensor A F (1 : V m ≃ₗᵢ[ℝ] V m)).conj T = T :=
  (EvenUnitary.conj_eq_iff _).mpr fun x => by rw [extTensor_one, extTensor_one]

/-- Conjugation by `Λ(g) ⊗ 1` preserves the Clifford commutant and compactness (vault
`clifford_coefficient_homomorphisms`, item 1, and `clifford_orthogonal_action`). -/
theorem extTensor_conj_mem (g : V m ≃ₗᵢ[ℝ] V m) {T : 𝓛[A](ExtH m ⊗ᴴ[A] F)}
    (hT : T ∈ cliffCompactsGen A F m) : (extTensor A F g).conj T ∈ cliffCompactsGen A F m := by
  refine ⟨GradedSubalgebra.map_mem_gradedCommutant (extTensor A F g).conj ?_ hT.1, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨cliffTensor A F m (g.symm w), ⟨_, rfl⟩, by
      rw [extTensor_conj_cliffTensor, LinearIsometryEquiv.apply_symm_apply]⟩
  · rw [← EvenUnitary.embCompacts_toIsometry (extTensor A F g) ⟨T, hT.2⟩]
    exact (EvenIsometry.embCompacts (extTensor A F g).toIsometry ⟨T, hT.2⟩).2

variable (A F)

/-- Vault `clifford_coefficient_homomorphisms`, item 1, and `clifford_orthogonal_action`, at the
level of values: conjugation `T ↦ (Λ(g) ⊗ 1) T (Λ(g) ⊗ 1)⁻¹` by the even unitary `Λ(g) ⊗ 1`,
`g ∈ O(m)`, as a graded ⋆-homomorphism of `𝒦_{m}(F)` (`F = H ⊗ A`: `𝒦^H_{m,A}`; `F = A`:
`D_{m,A}`). -/
def cliffRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCompactsGen A F m).Carrier →⋆ᵍ (cliffCompactsGen A F m).Carrier :=
  (cliffCompactsGen A F m).lift ((extTensor A F g).conj.comp (cliffCompactsGen A F m).incl)
    fun T => extTensor_conj_mem g T.2

variable {A F}

@[simp] lemma incl_cliffRho (g : V m ≃ₗᵢ[ℝ] V m) (T : (cliffCompactsGen A F m).Carrier) :
    (cliffCompactsGen A F m).incl (cliffRho A F g T) =
      (extTensor A F g).conj ((cliffCompactsGen A F m).incl T) := rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_{id} = id`. -/
theorem cliffRho_one : cliffRho A F (1 : V m ≃ₗᵢ[ℝ] V m) = GradedHom.id _ :=
  GradedHom.ext fun _ => GradedSubalgebra.ext (extTensor_conj_one _)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g ρ_{g'} = ρ_{g g'}`. -/
theorem cliffRho_mul (g g' : V m ≃ₗᵢ[ℝ] V m) :
    cliffRho A F (g * g') = (cliffRho A F g).comp (cliffRho A F g') :=
  GradedHom.ext fun _ => GradedSubalgebra.ext (extTensor_conj_mul g g' _)

lemma cliffRho_inv_comp (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffRho A F g⁻¹).comp (cliffRho A F g) = GradedHom.id _ := by
  rw [← cliffRho_mul, inv_mul_cancel, cliffRho_one]

lemma cliffRho_comp_inv (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffRho A F g).comp (cliffRho A F g⁻¹) = GradedHom.id _ := by
  rw [← cliffRho_mul, mul_inv_cancel, cliffRho_one]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ρ_g` is a graded
⋆-isomorphism (with inverse `ρ_{g⁻¹}`). -/
theorem cliffRho_bijective (g : V m ≃ₗᵢ[ℝ] V m) : Function.Bijective (cliffRho A F g) :=
  ⟨Function.LeftInverse.injective (g := cliffRho A F g⁻¹) fun T =>
      congrArg (fun f => f T) (cliffRho_inv_comp g),
    Function.RightInverse.surjective (g := cliffRho A F g⁻¹) fun T =>
      congrArg (fun f => f T) (cliffRho_comp_inv g)⟩

/-- `ρ_g` on `𝒦^H_{m,A}` (vault `clifford_orthogonal_action`, values). -/
abbrev cliffCompactsRho (H : GHilb ℂ) (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCompacts H A m).Carrier →⋆ᵍ (cliffCompacts H A m).Carrier :=
  cliffRho A (H ⊗ᴴ[A] A) g

/-- `ρ_g` on `D_{m,A}` (vault `clifford_coefficient_homomorphisms`, item 1, values). -/
abbrev cliffCoeffRho (g : V m ≃ₗᵢ[ℝ] V m) :
    (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A m).Carrier :=
  cliffRho A A g

end Orthogonal

/-! ### The point: `Λ_0 ⊗ F ≅ F` and `ε_A : A ≅ D_{0,A}` -/

section Point

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- The coordinate `ξ ↦ ξ(∅)` of `Λ_0 = ℂ e_∅`. -/
def extEv0 : ExtH 0 →ₗ[ℂ] ℂ :=
  (EuclideanSpace.proj (∅ : Finset (Fin 0)) : Analysis.Exterior.Λ 0 →L[ℂ] ℂ).toLinearMap ∘ₗ
    (ScalarHilb.equiv (HilbGrading.exterior 0)).symm.toLinearEquiv.toLinearMap

lemma extEv0_apply (ξ : ExtH 0) : extEv0 ξ = (show Analysis.Exterior.Λ 0 from ξ) ∅ := rfl

lemma extEv0_gradingOp (ξ : ExtH 0) : extEv0 (gradingOp (A := ℂ) ξ) = extEv0 ξ := by
  rw [extEv0_apply, extEv0_apply, ScalarHilb.gradingOp_eq, HilbGrading.exterior_apply]
  simp

lemma hinner_ext0 (ξ η : ExtH 0) : ⟪ξ, η⟫_[ℂ] = star (extEv0 ξ) * extEv0 η := by
  rw [ScalarHilb.hinner_eq_inner, extEv0_apply, extEv0_apply]
  change inner ℂ (show Analysis.Exterior.Λ 0 from ξ) (show Analysis.Exterior.Λ 0 from η) = _
  rw [PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply']
  rfl

/-- The basis vector `e_∅` of `Λ_0`. -/
def extUnit0 : ExtH 0 := Analysis.Exterior.basisVec (∅ : Finset (Fin 0))

lemma extEv0_unit0 : extEv0 extUnit0 = 1 := by
  rw [extEv0_apply, extUnit0, Analysis.Exterior.basisVec_apply]
  exact ite_eq_left_iff.mpr fun h => absurd rfl h

/-- `ξ ⊗ x ↦ ξ(∅) x` on the algebraic tensor product. -/
def pointLinear : ExtH 0 ⊗[ℂ] F →ₗ[ℂ] F := TensorProduct.lift ((LinearMap.lsmul ℂ F).comp extEv0)

variable {A F}

lemma pointLinear_tmul (ξ : ExtH 0) (x : F) : pointLinear F (ξ ⊗ₜ x) = extEv0 ξ • x := rfl

lemma pointLinear_hinner (z w : ExtH 0 ⊗[ℂ] F) :
    ⟪pointLinear F z, pointLinear F w⟫_[A] = InteriorTensor.tinner (scalarHom A F) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul η y =>
      rw [pointLinear_tmul, pointLinear_tmul, HilbTensor.tinner_tmul_tmul, hinner_ext0,
        hinner_smul_left, hinner_smul_right, smul_smul]

lemma pointLinear_rightAct (b : A) (z : ExtH 0 ⊗[ℂ] F) :
    pointLinear F (InteriorTensor.rightAct b z) = pointLinear F z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ x =>
    rw [InteriorTensor.rightAct_tmul, pointLinear_tmul, pointLinear_tmul, smul_op_smul_complex]

lemma pointLinear_gradingTensor (z : ExtH 0 ⊗[ℂ] F) :
    pointLinear F (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A) (pointLinear F z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A) (E := F)).map_add _ _).symm
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, pointLinear_tmul, pointLinear_tmul, extEv0_gradingOp,
      LinearMap.map_smul]

lemma dense_range_pointLinear : Dense (Set.range (pointLinear F)) := by
  have : Set.range (pointLinear F) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨extUnit0 ⊗ₜ x, by rw [pointLinear_tmul, extEv0_unit0, one_smul]⟩
  rw [this]
  exact dense_univ

variable (A F)

/-- The even unitary `Λ_0 ⊗ F ≅ F`, `ξ ⊗ x ↦ ξ(∅) x` (for `F = A`: the identification
`ℂ ⊗ A ≅ A`, `λ ⊗ b ↦ λ b`, of vault `clifford_coefficient_homomorphisms`, item 2). -/
def pointUnitary : EvenUnitary A (ExtH 0 ⊗ᴴ[A] F) F :=
  InteriorTensor.unitary (scalarHom A F) (pointLinear F) pointLinear_hinner pointLinear_rightAct
    pointLinear_gradingTensor dense_range_pointLinear

variable {A F}

@[simp] lemma pointUnitary_tmul (ξ : ExtH 0) (x : F) :
    pointUnitary A F (HilbTensor.tmul A ξ x) = extEv0 ξ • x :=
  InteriorTensor.lift_tmul _ _ _ ξ x

variable (A)

/-- `a ↦ U⁻¹ L_a U` with `U : Λ_0 ⊗ A ≅ A`, as a graded ⋆-homomorphism into `𝓛_A(Λ_0 ⊗ A)`. -/
def pointHomAux : A →⋆ᵍ 𝓛[A](ExtH 0 ⊗ᴴ[A] A) :=
  (pointUnitary A A).symm.conj.comp ((ClosedStarIdeal.incl 𝒦[A](A)).comp (leftMulCompacts A))

lemma pointHomAux_apply (a : A) :
    pointHomAux A a = (pointUnitary A A).symm.conj (leftMul a) := rfl

lemma pointHomAux_mem (a : A) : pointHomAux A a ∈ cliffCoeff A 0 := by
  refine mem_cliffCompactsGen_dim_zero.mpr ?_
  rw [pointHomAux_apply, ← coe_leftMulCompacts,
    ← EvenUnitary.embCompacts_toIsometry (pointUnitary A A).symm (leftMulCompacts A a)]
  exact (EvenIsometry.embCompacts _ _).2

/-- Vault `clifford_coefficient_homomorphisms`, item 2: `ε_A : A → D_{0,A}`, `a` ↦ the left
multiplication `L_a` transported by the even unitary `Λ_0 ⊗ A ≅ A`
(`pointHom_apply_tmul`: `ε_A(a)(λ ⊗ b) = λ ⊗ a b`). -/
def pointHom : A →⋆ᵍ (cliffCoeff A 0).Carrier :=
  (cliffCoeff A 0).lift (pointHomAux A) (pointHomAux_mem A)

variable {A}

@[simp] lemma incl_pointHom (a : A) :
    (cliffCoeff A 0).incl (pointHom A a) = (pointUnitary A A).symm.conj (leftMul a) := rfl

/-- `ε_A(a)(ξ ⊗ b) = ξ ⊗ a b`. -/
theorem pointHom_apply_tmul (a : A) (ξ : ExtH 0) (b : A) :
    (cliffCoeff A 0).incl (pointHom A a) (HilbTensor.tmul A ξ b) = HilbTensor.tmul A ξ (a * b) := by
  set U := pointUnitary A A
  have h1 : HilbTensor.tmul A ξ b = U.symm (U (HilbTensor.tmul A ξ b)) :=
    (U.symm_apply_apply _).symm
  have h2 : HilbTensor.tmul A ξ (a * b) = U.symm (U (HilbTensor.tmul A ξ (a * b))) :=
    (U.symm_apply_apply _).symm
  rw [incl_pointHom, h1, EvenUnitary.conj_apply_apply, h2, pointUnitary_tmul, pointUnitary_tmul,
    leftMul_apply, mul_smul_comm]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `ε_A` is a graded
⋆-isomorphism `A ≅ D_{0,A}`. -/
theorem pointHom_bijective : Function.Bijective (pointHom A) := by
  set U := pointUnitary A A
  refine ⟨fun a b hab => ?_, fun T => ?_⟩
  · have h := congrArg (fun T => (pointUnitary A A).symm.symm.conj ((cliffCoeff A 0).incl T)) hab
    simp only [incl_pointHom, EvenUnitary.conj_symm_conj] at h
    exact (leftMulCompacts_bijective A).1 (Subtype.ext h)
  · have hT : (cliffCoeff A 0).incl T ∈ 𝒦[A](ExtH 0 ⊗ᴴ[A] A) := T.2.2
    obtain ⟨a, ha⟩ := (leftMulCompacts_bijective A).2
      (U.toIsometry.embCompacts ⟨(cliffCoeff A 0).incl T, hT⟩)
    refine ⟨a, GradedSubalgebra.ext ?_⟩
    have ha' : leftMul a = U.conj ((cliffCoeff A 0).incl T) := by
      rw [← coe_leftMulCompacts, ha, EvenUnitary.embCompacts_toIsometry]
    rw [incl_pointHom, ha', EvenUnitary.conj_symm_conj]

end Point

/-! ### Transport of compact operators: multipliers and rank-one operators -/

section EmbMul

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B E']

/-- If `S = j K j⋆` and `X' j = j X`, `X'⋆ j = j X⋆`, then `S X' = j (K X) j⋆`. -/
lemma isEmb_mul_right {j : EvenIsometry B E E'} {K : 𝓛[B](E)} {S : 𝓛[B](E')}
    (h : EvenIsometry.IsEmb j K S) {X : 𝓛[B](E)} {X' : 𝓛[B](E')}
    (hX : ∀ e, X' (j e) = j (X e)) (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    EvenIsometry.IsEmb j (K * X) (S * X') where
  comm e := by rw [Adjointable.mul_apply, Adjointable.mul_apply, hX, h.comm]
  comm_adj e := by
    change X'.adjoint (S.adjoint (j e)) = j (X.adjoint (K.adjoint e))
    rw [h.comm_adj, hXa]
  range y := h.range (X' y)
  range_adj y := by
    change X'.adjoint (S.adjoint y) ∈ Set.range j
    obtain ⟨e, he⟩ := h.range_adj y
    exact ⟨X.adjoint e, by rw [← he, hXa]⟩

/-- If `S = j K j⋆` and `X' j = j X`, `X'⋆ j = j X⋆`, then `X' S = j (X K) j⋆`. -/
lemma isEmb_mul_left {j : EvenIsometry B E E'} {K : 𝓛[B](E)} {S : 𝓛[B](E')}
    (h : EvenIsometry.IsEmb j K S) {X : 𝓛[B](E)} {X' : 𝓛[B](E')}
    (hX : ∀ e, X' (j e) = j (X e)) (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    EvenIsometry.IsEmb j (X * K) (X' * S) where
  comm e := by rw [Adjointable.mul_apply, Adjointable.mul_apply, h.comm, hX]
  comm_adj e := by
    change S.adjoint (X'.adjoint (j e)) = j (K.adjoint (X.adjoint e))
    rw [hXa, h.comm_adj]
  range y := by
    change X' (S y) ∈ Set.range j
    obtain ⟨e, he⟩ := h.range y
    exact ⟨X e, by rw [← he, hX]⟩
  range_adj y := h.range_adj (X'.adjoint y)

/-- `j_*(K X) = j_*(K) X'` for `X' j = j X`, `X'⋆ j = j X⋆`. -/
lemma embCompacts_mul_right (j : EvenIsometry B E E') (K : 𝒦[B](E)) {X : 𝓛[B](E)}
    {X' : 𝓛[B](E')} (hX : ∀ e, X' (j e) = j (X e))
    (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    (j.embCompacts ⟨(K : 𝓛[B](E)) * X, ClosedStarIdeal.mul_mem_right K.2 X⟩ : 𝓛[B](E')) =
      (j.embCompacts K : 𝓛[B](E')) * X' :=
  EvenIsometry.embCompacts_eq_of_isEmb
    (isEmb_mul_right (EvenIsometry.isEmb_embCompacts j K) hX hXa)

/-- `j_*(X K) = X' j_*(K)` for `X' j = j X`, `X'⋆ j = j X⋆`. -/
lemma embCompacts_mul_left (j : EvenIsometry B E E') (K : 𝒦[B](E)) {X : 𝓛[B](E)}
    {X' : 𝓛[B](E')} (hX : ∀ e, X' (j e) = j (X e))
    (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    (j.embCompacts ⟨X * (K : 𝓛[B](E)), ClosedStarIdeal.mul_mem_left X K.2⟩ : 𝓛[B](E')) =
      X' * (j.embCompacts K : 𝓛[B](E')) :=
  EvenIsometry.embCompacts_eq_of_isEmb
    (isEmb_mul_left (EvenIsometry.isEmb_embCompacts j K) hX hXa)

/-- Graded ⋆-homomorphisms out of `𝒦_B(E)` are determined by their values on the rank-one
operators `θ_{x,y}`. -/
lemma compacts_hom_ext {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    {f g : 𝒦[B](E) →⋆ᵍ X}
    (h : ∀ x y : E, f ⟨θ B x y, θ_mem_compacts x y⟩ = g ⟨θ B x y, θ_mem_compacts x y⟩) :
    f = g := by
  refine GradedHom.ext fun K => ?_
  have hK : K ∈ (Submodule.span ℂ (Set.range fun p : E × E =>
      (⟨θ B p.1 p.2, θ_mem_compacts p.1 p.2⟩ : 𝒦[B](E)))).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact EvenIsometry.dense_span_θ_compacts K
  exact map_mem_of_mem_closure_span
    (p := (GradedSubalgebra.equalizer f g).toNonUnitalStarSubalgebra)
    (GradedSubalgebra.equalizer f g).isClosed' (LinearMap.id : 𝒦[B](E) →ₗ[ℂ] 𝒦[B](E))
    continuous_id (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y) hK

end EmbMul

/-! ### Maps twisted by a graded ⋆-homomorphism and their pushforward isometries -/

section Twisted

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable {E E' E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul A''ᵐᵒᵖ E''] [CStarModule A''ᵐᵒᵖ E'']
  [CompleteSpace E''] [GradedHilbertModule A'' E'']

variable (E E') in
/-- A bounded linear map `j : E → E'` from a graded Hilbert `A`-module to a graded Hilbert
`A'`-module, **twisted** by a graded ⋆-homomorphism `ψ : A → A'`: `⟨j x, j y⟩ = ψ ⟨x, y⟩`,
`j (x a) = j(x) ψ(a)`, and `j` commutes with the gradings. (Example: `ξ ⊗ a ↦ ξ ⊗ ψ(a)`,
`H ⊗ A → H ⊗ A'`, `coeffTwisted`.) -/
structure TwistedIsometry (ψ : A →⋆ᵍ A') where
  /-- The underlying bounded linear map. -/
  toCLM : E →L[ℂ] E'
  /-- `⟨j x, j y⟩ = ψ ⟨x, y⟩`. -/
  hinner_map' : ∀ x y, ⟪toCLM x, toCLM y⟫_[A'] = ψ ⟪x, y⟫_[A]
  /-- `j` commutes with the grading operators. -/
  map_gradingOp' : ∀ x, toCLM (gradingOp (A := A) x) = gradingOp (A := A') (toCLM x)
  /-- `j (x a) = j(x) ψ(a)`. -/
  map_smul_op' : ∀ x a, toCLM (x <• a) = toCLM x <• ψ a

namespace TwistedIsometry

variable {ψ : A →⋆ᵍ A'} (τ : TwistedIsometry E E' ψ)

instance : CoeFun (TwistedIsometry E E' ψ) (fun _ => E → E') := ⟨fun τ => τ.toCLM⟩

lemma hinner_map (x y : E) : ⟪τ x, τ y⟫_[A'] = ψ ⟪x, y⟫_[A] := τ.hinner_map' x y

lemma map_smul_op (x : E) (a : A) : τ (x <• a) = τ x <• ψ a := τ.map_smul_op' x a

lemma continuous : Continuous τ := τ.toCLM.continuous

/-- The even isometry `E ⊗_ψ A' → E'`, `x ⊗ c ↦ j(x) c` (vault
`pushforward_tensor_isometry` / `pushforward_of_hilbert_space_cycles`: `U`, for
`j : (ξ ⊗ b) ↦ ξ ⊗ ψ(b)`). -/
def push : EvenIsometry A' (E ⊗_[leftMulHom.comp ψ] A') E' where
  toLinearMap := (InteriorTensor.lift (leftMulHom.comp ψ)
    (InteriorTensor.pushLinear τ.toCLM.toLinearMap)
    (InteriorTensor.pushLinear_hinner _ τ.hinner_map')).toLinearMap
  map_smul_op' u b := InteriorTensor.lift_smul_op _ _ _ (InteriorTensor.pushLinear_rightAct _) u b
  hinner_map' := InteriorTensor.hinner_lift _ _ _
  map_gradingOp' := InteriorTensor.lift_gradingOp _ _ _
    (InteriorTensor.pushLinear_gradingTensor _ τ.map_gradingOp')

@[simp] lemma push_tmul (x : E) (c : A') :
    τ.push (InteriorTensor.tmul (leftMulHom.comp ψ) x c) = τ x <• c :=
  InteriorTensor.lift_tmul _ _ _ x c

/-- `U (C ⊗ 1) = C' U` if `j C = C' j`. -/
lemma push_tensorOne {C : 𝓛[A](E)} {C' : 𝓛[A'](E')} (hC : ∀ x, τ (C x) = C' (τ x))
    (u : E ⊗_[leftMulHom.comp ψ] A') :
    τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C u) = C' (τ.push u) :=
  InteriorTensor.eq_of_tmul (leftMulHom.comp ψ)
    (f := fun u => τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C u))
    (g := fun u => C' (τ.push u))
    (τ.push.continuous.comp (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C).continuous)
    (C'.continuous.comp τ.push.continuous)
    (fun u v => by rw [Adjointable.map_add, EvenIsometry.map_add])
    (fun u v => by rw [EvenIsometry.map_add, Adjointable.map_add])
    (fun x c => by
      change τ.push (InteriorTensor.tensorOne (leftMulHom.comp ψ) C _) = _
      rw [InteriorTensor.tensorOne_tmul, push_tmul, push_tmul, hC, Adjointable.map_smul_op]) u

/-- `j θ_{x,y} = θ_{jx,jy} j`. -/
lemma apply_θ (x y z : E) : τ (θ A x y z) = θ A' (τ x) (τ y) (τ z) := by
  rw [θ_apply, θ_apply, map_smul_op, hinner_map]

/-- `U (θ_{x,y} ⊗ 1) U⋆ = θ_{jx, jy}`. -/
lemma isEmb_push_θ (x y : E) :
    EvenIsometry.IsEmb τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (θ A x y))
      (θ A' (τ x) (τ y)) where
  comm u := (τ.push_tensorOne (τ.apply_θ x y) u).symm
  comm_adj u := by
    change θ A' (τ y) (τ x) (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (θ A x y))) u)
    rw [← map_star, star_θ]
    exact (τ.push_tensorOne (τ.apply_θ y x) u).symm
  range w := ⟨InteriorTensor.tmul (leftMulHom.comp ψ) x ⟪τ y, w⟫_[A'], by
    rw [push_tmul, θ_apply]⟩
  range_adj w := ⟨InteriorTensor.tmul (leftMulHom.comp ψ) y ⟪τ x, w⟫_[A'], by
    change _ = θ A' (τ y) (τ x) w
    rw [push_tmul, θ_apply]⟩

/-- The graded ⋆-homomorphism `𝒦_A(E) → 𝒦_{A'}(E')`, `T ↦ j_*(U (T ⊗ 1) U⁻¹)` (vault
`clifford_coefficient_homomorphisms`, item 3, and `pushforward_of_hilbert_space_cycles`):
`T ⊗ 1` is compact on `E ⊗_ψ A'` (`pushforwardHom`), and `j_* ∘ Ad(U)` is the transport
`EvenIsometry.embCompacts` along the even isometry `U = τ.push`. -/
def compacts : 𝒦[A](E) →⋆ᵍ 𝒦[A'](E') :=
  τ.push.embCompacts.comp (pushforwardHom ψ (GradedHom.id 𝒦[A](E)))

lemma compacts_eq (K : 𝒦[A](E)) :
    τ.compacts K = τ.push.embCompacts ⟨InteriorTensor.tensorOneHom (leftMulHom.comp ψ) K,
      (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2⟩ := rfl

/-- On rank-one operators: `θ_{x,y} ↦ θ_{jx,jy}` (vault `pushforward_of_hilbert_space_cycles`,
last sentence). -/
theorem compacts_θ (x y : E) :
    (τ.compacts ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A'](E')) = θ A' (τ x) (τ y) :=
  EvenIsometry.embCompacts_eq_of_isEmb (τ.isEmb_push_θ x y)

lemma compacts_θ' (x y : E) :
    τ.compacts ⟨θ A x y, θ_mem_compacts x y⟩ = ⟨θ A' (τ x) (τ y), θ_mem_compacts _ _⟩ :=
  Subtype.ext (τ.compacts_θ x y)

lemma compacts_apply_smul_op (K : 𝒦[A](E)) (x : E) (c : A') :
    (τ.compacts K : 𝓛[A'](E')) (τ x <• c) = τ ((K : 𝓛[A](E)) x) <• c := by
  rw [← push_tmul, compacts_eq, EvenIsometry.embCompacts_apply]
  change τ.push (InteriorTensor.tensorOne (leftMulHom.comp ψ) (K : 𝓛[A](E)) _) = _
  rw [InteriorTensor.tensorOne_tmul, push_tmul]

/-- The value formula: `(j_* Ad(U)(T ⊗ 1)) (j x) = j (T x)`. -/
theorem compacts_apply (K : 𝒦[A](E)) (x : E) :
    (τ.compacts K : 𝓛[A'](E')) (τ x) = τ ((K : 𝓛[A](E)) x) := by
  have hcl : IsClosed {w : E | (τ.compacts K : 𝓛[A'](E')) (τ w) = τ ((K : 𝓛[A](E)) w)} :=
    isClosed_eq ((τ.compacts K : 𝓛[A'](E')).continuous.comp τ.continuous)
      (τ.continuous.comp (K : 𝓛[A](E)).continuous)
  refine hcl.closure_subset_iff.mpr ?_ (mem_closure_range_smul_op (A := A) x)
  rintro _ ⟨a, rfl⟩
  change (τ.compacts K : 𝓛[A'](E')) (τ (x <• a)) = τ ((K : 𝓛[A](E)) (x <• a))
  rw [map_smul_op, compacts_apply_smul_op, Adjointable.map_smul_op, map_smul_op]

/-- Functoriality: if `j'' = j' ∘ j` then `j''_* = j'_* ∘ j_*`. -/
theorem compacts_comp {χ : A' →⋆ᵍ A''} (τ' : TwistedIsometry E' E'' χ)
    (τ'' : TwistedIsometry E E'' (χ.comp ψ)) (h : ∀ x, τ'' x = τ' (τ x)) :
    τ''.compacts = τ'.compacts.comp τ.compacts :=
  compacts_hom_ext fun x y => by
    rw [GradedHom.comp_apply, compacts_θ', compacts_θ', compacts_θ', h, h]

/-- Functoriality: if `j = id` then `j_* = id`. -/
theorem compacts_id (τ : TwistedIsometry E E (GradedHom.id A)) (h : ∀ x, τ x = x) :
    τ.compacts = GradedHom.id _ :=
  compacts_hom_ext fun x y => by
    rw [compacts_θ', GradedHom.id_apply, h, h]

/-- Compatibility with conjugation by even isometries intertwined by `j`. -/
theorem compacts_embCompacts (W : EvenIsometry A E E) (W' : EvenIsometry A' E' E')
    (h : ∀ x, τ (W x) = W' (τ x)) :
    τ.compacts.comp W.embCompacts = W'.embCompacts.comp τ.compacts :=
  compacts_hom_ext fun x y => by
    have h1 : W.embCompacts ⟨θ A x y, θ_mem_compacts x y⟩ =
        ⟨θ A (W x) (W y), θ_mem_compacts _ _⟩ := Subtype.ext (EvenIsometry.embCompacts_θ W x y)
    have h2 : W'.embCompacts ⟨θ A' (τ x) (τ y), θ_mem_compacts _ _⟩ =
        ⟨θ A' (W' (τ x)) (W' (τ y)), θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ W' _ _)
    rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, compacts_θ', compacts_θ', h2, h, h]

/-- `j_*(T C) = j_*(T) C'` whenever `j C = C' j` and `j C⋆ = C'⋆ j`. -/
theorem compacts_mul_right (K : 𝒦[A](E)) {C : 𝓛[A](E)} {C' : 𝓛[A'](E')}
    (hC : ∀ x, τ (C x) = C' (τ x)) (hCa : ∀ x, τ (star C x) = star C' (τ x)) :
    (τ.compacts ⟨(K : 𝓛[A](E)) * C, ClosedStarIdeal.mul_mem_right K.2 C⟩ : 𝓛[A'](E')) =
      (τ.compacts K : 𝓛[A'](E')) * C' := by
  have hK : pushforwardHom ψ (GradedHom.id 𝒦[A](E))
      ⟨(K : 𝓛[A](E)) * C, ClosedStarIdeal.mul_mem_right K.2 C⟩ =
      ⟨(pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K : 𝓛[A'](E ⊗_[leftMulHom.comp ψ] A')) *
        InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C,
        ClosedStarIdeal.mul_mem_right (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2 _⟩ :=
    Subtype.ext (map_mul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _)
  rw [compacts, GradedHom.comp_apply, hK, embCompacts_mul_right]
  · rfl
  · exact fun u => (τ.push_tensorOne hC u).symm
  · intro u
    change (star C') (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C)) u)
    rw [← map_star]
    exact (τ.push_tensorOne hCa u).symm

/-- `j_*(C T) = C' j_*(T)` whenever `j C = C' j` and `j C⋆ = C'⋆ j`. -/
theorem compacts_mul_left (K : 𝒦[A](E)) {C : 𝓛[A](E)} {C' : 𝓛[A'](E')}
    (hC : ∀ x, τ (C x) = C' (τ x)) (hCa : ∀ x, τ (star C x) = star C' (τ x)) :
    (τ.compacts ⟨C * (K : 𝓛[A](E)), ClosedStarIdeal.mul_mem_left C K.2⟩ : 𝓛[A'](E')) =
      C' * (τ.compacts K : 𝓛[A'](E')) := by
  have hK : pushforwardHom ψ (GradedHom.id 𝒦[A](E))
      ⟨C * (K : 𝓛[A](E)), ClosedStarIdeal.mul_mem_left C K.2⟩ =
      ⟨InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C *
        (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K : 𝓛[A'](E ⊗_[leftMulHom.comp ψ] A')),
        ClosedStarIdeal.mul_mem_left _ (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2⟩ :=
    Subtype.ext (map_mul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _)
  rw [compacts, GradedHom.comp_apply, hK, embCompacts_mul_left]
  · rfl
  · exact fun u => (τ.push_tensorOne hC u).symm
  · intro u
    change (star C') (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C)) u)
    rw [← map_star]
    exact (τ.push_tensorOne hCa u).symm

end TwistedIsometry

end Twisted

/-! ### Coefficient homomorphisms `id ⊗ ψ` -/

section Coeff

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable (ψ : A →⋆ᵍ A') (χ : A' →⋆ᵍ A'')
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]

/-- A graded ⋆-homomorphism as a linear map. -/
def coeffHomLinear : A →ₗ[ℂ] A' where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ

/-- `ξ ⊗ a ↦ ξ ⊗ ψ(a)` on the algebraic tensor product. -/
def coeffLinear : H ⊗[ℂ] A →ₗ[ℂ] H ⊗ᴴ[A'] A' :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom A' A')).compl₂ (coeffHomLinear ψ))

variable {H}

lemma coeffLinear_tmul (ξ : H) (a : A) :
    coeffLinear ψ H (ξ ⊗ₜ a) = HilbTensor.tmul A' ξ (ψ a) := rfl

lemma coeffLinear_hinner (z w : H ⊗[ℂ] A) :
    ⟪coeffLinear ψ H z, coeffLinear ψ H w⟫_[A'] =
      ψ (InteriorTensor.tinner (scalarHom A A) z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left, map_add]
  | tmul ξ a =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right, map_add]
    | tmul η b =>
      rw [coeffLinear_tmul, coeffLinear_tmul, HilbTensor.hinner_tmul_tmul,
        HilbTensor.tinner_tmul_tmul, map_smul, hinner_self_def, hinner_self_def, map_mul,
        map_star]

lemma coeffLinear_gradingTensor (z : H ⊗[ℂ] A) :
    coeffLinear ψ H (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A') (coeffLinear ψ H z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A') (E := H ⊗ᴴ[A'] A')).map_add _ _).symm
  | tmul ξ a =>
    rw [InteriorTensor.gradingTensor_tmul, coeffLinear_tmul, coeffLinear_tmul,
      HilbTensor.gradingOp_tmul]
    exact congrArg (HilbTensor.tmul A' _) (ψ.map_grading a)

variable (H)

/-- Vault `pushforward_tensor_isometry`, `clifford_coefficient_homomorphisms`, item 3: the
`ψ`-twisted map `H ⊗ A → H ⊗ A'`, `ξ ⊗ a ↦ ξ ⊗ ψ(a)`; `U_ψ ((ξ ⊗ a) ⊗ c) = ξ ⊗ ψ(a) c` is its
pushforward isometry `(coeffTwisted ψ H).push`. -/
def coeffMap : H ⊗ᴴ[A] A →L[ℂ] H ⊗ᴴ[A'] A' :=
  InteriorTensor.twistedLift (scalarHom A A) ψ (coeffLinear ψ H) (coeffLinear_hinner ψ)

variable {H}

@[simp] lemma coeffMap_tmul (ξ : H) (a : A) :
    coeffMap ψ H (HilbTensor.tmul A ξ a) = HilbTensor.tmul A' ξ (ψ a) :=
  InteriorTensor.twistedLift_tmul _ _ _ _ ξ a

lemma coeffMap_smul_op (u : H ⊗ᴴ[A] A) (a : A) :
    coeffMap ψ H (u <• a) = coeffMap ψ H u <• ψ a :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap ψ H (u <• a))
    (g := fun u => coeffMap ψ H u <• ψ a)
    ((coeffMap ψ H).continuous.comp (InteriorTensor.continuous_smul_op _ a))
    ((continuous_smul_op (ψ a)).comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [smul_op_add, map_add])
    (fun u v => by simp only [smul_op_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (HilbTensor.tmul A ξ b <• a) =
        coeffMap ψ H (HilbTensor.tmul A ξ b) <• ψ a
      rw [InteriorTensor.tmul_smul_op, coeffMap_tmul, coeffMap_tmul, InteriorTensor.tmul_smul_op]
      exact congrArg (HilbTensor.tmul A' ξ) (map_mul ψ b a)) u

variable (H)

/-- `ξ ⊗ a ↦ ξ ⊗ ψ(a)` as a `ψ`-twisted map. -/
def coeffTwisted : TwistedIsometry (H ⊗ᴴ[A] A) (H ⊗ᴴ[A'] A') ψ where
  toCLM := coeffMap ψ H
  hinner_map' := InteriorTensor.hinner_twistedLift _ _ _ _
  map_gradingOp' := InteriorTensor.twistedLift_gradingOp _ _ _ _ (coeffLinear_gradingTensor ψ)
  map_smul_op' := coeffMap_smul_op ψ

variable {H}

@[simp] lemma coeffTwisted_apply (u : H ⊗ᴴ[A] A) : coeffTwisted ψ H u = coeffMap ψ H u := rfl

/-- The vault's `U_ψ : (H ⊗ A) ⊗_ψ A' → H ⊗ A'`: `(ξ ⊗ a) ⊗ c ↦ ξ ⊗ ψ(a) c`. -/
theorem coeffTwisted_push_tmul (ξ : H) (a : A) (c : A') :
    (coeffTwisted ψ H).push
        (InteriorTensor.tmul (leftMulHom.comp ψ) (HilbTensor.tmul A ξ a) c) =
      HilbTensor.tmul A' ξ (ψ a * c) := by
  rw [TwistedIsometry.push_tmul, coeffTwisted_apply, coeffMap_tmul, InteriorTensor.tmul_smul_op]
  rfl

/-- `(id ⊗ ψ)(X ⊗ 1) = (X ⊗ 1)(id ⊗ ψ)` for operators `X` on `H`. -/
lemma coeffMap_tensorOne (X : 𝓛[ℂ](H)) (u : H ⊗ᴴ[A] A) :
    coeffMap ψ H (HilbTensor.tensorOne A H A X u) =
      HilbTensor.tensorOne A' H A' X (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A)
    (f := fun u => coeffMap ψ H (HilbTensor.tensorOne A H A X u))
    (g := fun u => HilbTensor.tensorOne A' H A' X (coeffMap ψ H u))
    ((coeffMap ψ H).continuous.comp (HilbTensor.tensorOne A H A X).continuous)
    ((HilbTensor.tensorOne A' H A' X).continuous.comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (HilbTensor.tensorOne A H A X (HilbTensor.tmul A ξ b)) =
        HilbTensor.tensorOne A' H A' X (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [HilbTensor.tensorOne_tmul, coeffMap_tmul, coeffMap_tmul, HilbTensor.tensorOne_tmul]) u

/-- `(id ⊗ ψ)(U ⊗ 1) = (U ⊗ 1)(id ⊗ ψ)` for even unitaries `U` of `H`. -/
lemma coeffMap_unitaryTensor (U : EvenUnitary ℂ H H) (u : H ⊗ᴴ[A] A) :
    coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U u) =
      InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A)
    (f := fun u => coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U u))
    (g := fun u => InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H u))
    ((coeffMap ψ H).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U
          (HilbTensor.tmul A ξ b)) =
        InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [InteriorTensor.unitaryTensor_tmul, coeffMap_tmul, coeffMap_tmul,
        InteriorTensor.unitaryTensor_tmul]) u

lemma coeffMap_id (u : H ⊗ᴴ[A] A) : coeffMap (GradedHom.id A) H u = u :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap (GradedHom.id A) H u)
    (g := id) (coeffMap (GradedHom.id A) H).continuous continuous_id (map_add _)
    (fun _ _ => rfl)
    (fun ξ b => by
      change coeffMap (GradedHom.id A) H (HilbTensor.tmul A ξ b) = HilbTensor.tmul A ξ b
      rw [coeffMap_tmul]
      rfl) u

lemma coeffMap_comp (u : H ⊗ᴴ[A] A) :
    coeffMap (χ.comp ψ) H u = coeffMap χ H (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap (χ.comp ψ) H u)
    (g := fun u => coeffMap χ H (coeffMap ψ H u)) (coeffMap (χ.comp ψ) H).continuous
    ((coeffMap χ H).continuous.comp (coeffMap ψ H).continuous) (map_add _)
    (fun u v => by simp only [map_add])
    (fun ξ b => by
      change coeffMap (χ.comp ψ) H (HilbTensor.tmul A ξ b) =
        coeffMap χ H (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [coeffMap_tmul, coeffMap_tmul, coeffMap_tmul]
      rfl) u

variable (H)

/-- Vault `clifford_coefficient_homomorphisms`, item 3 (values): `T ↦ j_*(U_ψ (T ⊗ 1) U_ψ⁻¹)`,
`𝒦_A(H ⊗ A) → 𝒦_{A'}(H ⊗ A')`, with `U_ψ ((ξ ⊗ a) ⊗ c) = ξ ⊗ ψ(a) c`. -/
def coeffCompacts : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝒦[A'](H ⊗ᴴ[A'] A') := (coeffTwisted ψ H).compacts

variable {H}

/-- The value formula: `(id ⊗ ψ)(T) (ξ ⊗ ψ(a)) = (id ⊗ ψ)(T (ξ ⊗ a))`, more generally
`(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `H ⊗ A`. -/
theorem coeffCompacts_apply (K : 𝒦[A](H ⊗ᴴ[A] A)) (u : H ⊗ᴴ[A] A) :
    (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) (coeffMap ψ H u) =
      coeffMap ψ H ((K : 𝓛[A](H ⊗ᴴ[A] A)) u) :=
  (coeffTwisted ψ H).compacts_apply K u

/-- On rank-one operators: `θ_{x,y} ↦ θ_{(id ⊗ ψ) x, (id ⊗ ψ) y}`. -/
theorem coeffCompacts_θ (x y : H ⊗ᴴ[A] A) :
    (coeffCompacts ψ H ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      θ A' (coeffMap ψ H x) (coeffMap ψ H y) :=
  (coeffTwisted ψ H).compacts_θ x y

variable (H)

/-- Functoriality: `id ⊗ id = id`. -/
theorem coeffCompacts_id : coeffCompacts (GradedHom.id A) H = GradedHom.id _ :=
  (coeffTwisted (GradedHom.id A) H).compacts_id coeffMap_id

/-- Functoriality: `id ⊗ χψ = (id ⊗ χ)(id ⊗ ψ)`. -/
theorem coeffCompacts_comp :
    coeffCompacts (χ.comp ψ) H = (coeffCompacts χ H).comp (coeffCompacts ψ H) :=
  (coeffTwisted ψ H).compacts_comp (coeffTwisted χ H) (coeffTwisted (χ.comp ψ) H)
    (coeffMap_comp ψ χ)

variable {H}

/-- `(id ⊗ ψ)` commutes with conjugation by `U ⊗ 1` for even unitaries `U` of `H`. -/
theorem coeffCompacts_unitaryTensor (U : EvenUnitary ℂ H H) :
    (coeffCompacts ψ H).comp
        (InteriorTensor.unitaryTensor (scalarHom A A) U).toIsometry.embCompacts =
      (InteriorTensor.unitaryTensor (scalarHom A' A') U).toIsometry.embCompacts.comp
        (coeffCompacts ψ H) :=
  (coeffTwisted ψ H).compacts_embCompacts _ _ (coeffMap_unitaryTensor ψ U)

/-- `(id ⊗ ψ)(T (X ⊗ 1)) = (id ⊗ ψ)(T) (X ⊗ 1)`. -/
lemma coeffCompacts_mul_tensorOne (K : 𝒦[A](H ⊗ᴴ[A] A)) (X : 𝓛[ℂ](H)) :
    (coeffCompacts ψ H ⟨(K : 𝓛[A](H ⊗ᴴ[A] A)) * HilbTensor.tensorOne A H A X,
      ClosedStarIdeal.mul_mem_right K.2 _⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) * HilbTensor.tensorOne A' H A' X :=
  (coeffTwisted ψ H).compacts_mul_right K (coeffMap_tensorOne ψ X) fun u => by
    rw [← map_star, ← map_star]
    exact coeffMap_tensorOne ψ (star X) u

/-- `(id ⊗ ψ)((X ⊗ 1) T) = (X ⊗ 1) (id ⊗ ψ)(T)`. -/
lemma coeffCompacts_tensorOne_mul (K : 𝒦[A](H ⊗ᴴ[A] A)) (X : 𝓛[ℂ](H)) :
    (coeffCompacts ψ H ⟨HilbTensor.tensorOne A H A X * (K : 𝓛[A](H ⊗ᴴ[A] A)),
      ClosedStarIdeal.mul_mem_left _ K.2⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      HilbTensor.tensorOne A' H A' X * (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) :=
  (coeffTwisted ψ H).compacts_mul_left K (coeffMap_tensorOne ψ X) fun u => by
    rw [← map_star, ← map_star]
    exact coeffMap_tensorOne ψ (star X) u

/-! #### The coefficient homomorphism of Clifford coefficient algebras -/

variable (m : ℕ)

lemma coeffCompacts_mem_cliffCoeff (T : (cliffCoeff A m).Carrier) :
    (coeffCompacts ψ (ExtH m)
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] A')) ∈ cliffCoeff A' m := by
  set K := GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T
  have hT : (K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) ∈ cliffCommutant A A m := T.2.1
  refine ⟨mem_cliffCommutant_iff.mpr fun v => ?_, (coeffCompacts ψ (ExtH m) K).2⟩
  have hK : (K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) * cliffTensor A A m v =
      cliffTensor A A m v * ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] A)) : 𝓛[A](ExtH m ⊗ᴴ[A] A)) :=
    mem_cliffCommutant_iff.mp hT v
  have h1 := coeffCompacts_mul_tensorOne ψ K (cliffOp m v)
  have h2 := coeffCompacts_tensorOne_mul ψ (grading K) (cliffOp m v)
  have h3 : (⟨(K : 𝓛[A](ExtH m ⊗ᴴ[A] A)) * HilbTensor.tensorOne A (ExtH m) A (cliffOp m v),
      ClosedStarIdeal.mul_mem_right K.2 _⟩ : 𝒦[A](ExtH m ⊗ᴴ[A] A)) =
      ⟨HilbTensor.tensorOne A (ExtH m) A (cliffOp m v) *
        ((grading K : 𝒦[A](ExtH m ⊗ᴴ[A] A)) : 𝓛[A](ExtH m ⊗ᴴ[A] A)),
        ClosedStarIdeal.mul_mem_left _ (grading K).2⟩ := Subtype.ext hK
  rw [h3, h2, GradedHom.map_grading] at h1
  exact h1.symm

/-- Vault `clifford_coefficient_homomorphisms`, item 3, and
`clifford_coefficient_homomorphisms_properties`, item 1 (values): the coefficient homomorphism
`id ⊗ ψ : D_{m,A} → D_{m,A'}`, `T ↦ j_ψ_*(U_ψ (T ⊗ 1) U_ψ⁻¹)`; it is a graded
⋆-homomorphism. -/
def cliffCoeffHom : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier :=
  (cliffCoeff A' m).lift ((ClosedStarIdeal.incl 𝒦[A'](ExtH m ⊗ᴴ[A'] A')).comp
    ((coeffCompacts ψ (ExtH m)).comp
      (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A))))
    (coeffCompacts_mem_cliffCoeff ψ m)

variable {m}

lemma incl_cliffCoeffHom (T : (cliffCoeff A m).Carrier) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) =
      (coeffCompacts ψ (ExtH m)
        (GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A) T) :
          𝓛[A'](ExtH m ⊗ᴴ[A'] A')) := rfl

/-- The value formula of `id ⊗ ψ`: `(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `Λ_m ⊗ A`. -/
theorem cliffCoeffHom_apply (T : (cliffCoeff A m).Carrier) (u : ExtH m ⊗ᴴ[A] A) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) (coeffMap ψ (ExtH m) u) =
      coeffMap ψ (ExtH m) ((cliffCoeff A m).incl T u) :=
  coeffCompacts_apply ψ _ u

/-- On simple tensors: `(id ⊗ ψ)(T)(ξ ⊗ ψ(a)) = (id ⊗ ψ)(T(ξ ⊗ a))`. -/
theorem cliffCoeffHom_apply_tmul (T : (cliffCoeff A m).Carrier) (ξ : ExtH m) (a : A) :
    (cliffCoeff A' m).incl (cliffCoeffHom ψ m T) (HilbTensor.tmul A' ξ (ψ a)) =
      coeffMap ψ (ExtH m) ((cliffCoeff A m).incl T (HilbTensor.tmul A ξ a)) := by
  rw [← coeffMap_tmul, cliffCoeffHom_apply]

variable (m)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: `id ⊗ id = id`. -/
theorem cliffCoeffHom_id : cliffCoeffHom (GradedHom.id A) m = GradedHom.id _ :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffCoeffHom, coeffCompacts_id]
    rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1: functoriality
`id ⊗ χψ = (id ⊗ χ)(id ⊗ ψ)`. -/
theorem cliffCoeffHom_comp :
    cliffCoeffHom (χ.comp ψ) m = (cliffCoeffHom χ m).comp (cliffCoeffHom ψ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    rw [incl_cliffCoeffHom, coeffCompacts_comp]
    rfl

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1:
`(id ⊗ ψ) ∘ ρ_g = ρ_g ∘ (id ⊗ ψ)` for `g ∈ O(m)`. -/
theorem cliffCoeffHom_comp_cliffRho (g : Analysis.Exterior.V m ≃ₗᵢ[ℝ] Analysis.Exterior.V m) :
    (cliffCoeffHom ψ m).comp (cliffRho A A g) = (cliffRho A' A' g).comp (cliffCoeffHom ψ m) :=
  GradedHom.ext fun T => GradedSubalgebra.ext <| by
    have hT : (cliffCoeff A m).incl T ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) := T.2.2
    have h1 : GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A)
        (cliffRho A A g T) = (extTensor A A g).toIsometry.embCompacts ⟨_, hT⟩ :=
      Subtype.ext (EvenUnitary.embCompacts_toIsometry (extTensor A A g) ⟨_, hT⟩).symm
    have h2 := congrArg (fun f => (f ⟨_, hT⟩ : 𝒦[A'](ExtH m ⊗ᴴ[A'] A')))
      (coeffCompacts_unitaryTensor ψ (extUnitary g))
    simp only [GradedHom.comp_apply] at h2
    rw [GradedHom.comp_apply, GradedHom.comp_apply, incl_cliffCoeffHom, h1]
    change (coeffCompacts ψ (ExtH m) ((InteriorTensor.unitaryTensor (scalarHom A A)
      (extUnitary g)).toIsometry.embCompacts ⟨_, hT⟩) : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')) = _
    rw [h2, EvenUnitary.embCompacts_toIsometry]
    rfl

end Coeff

/-! ### General finite-dimensional inner product spaces (change of model) -/

section GeneralV

open Module (finrank)

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed orthonormal basis `b` of `V`, indexed by `Fin (finrank ℝ V)`, used to model `Λ_V`
as `Λ_{dim V}` (DESIGN decision 4). -/
abbrev cliffBasis : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

variable {V}

/-- `ĉ_V(v) := ĉ(b.repr v)` on `Λ_V := Λ_{dim V}`. -/
def cliffOpV (v : V) : 𝓛[ℂ](ExtH (finrank ℝ V)) := cliffOp _ ((cliffBasis V).repr v)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

/-- `ĉ_V(v) ⊗ 1` on `Λ_V ⊗ F`. -/
def cliffTensorV (v : V) : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] F) :=
  cliffTensor A F _ ((cliffBasis V).repr v)

/-- Vault `clifford_coefficient_algebra`, item 1, for `V`: `𝒦^H_{V,A}`. -/
abbrev cliffCompactsV (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    GradedSubalgebra 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  cliffCompacts H A (finrank ℝ V)

/-- Vault `clifford_coefficient_algebra`, item 1, for `V`: `D_{V,A}`. -/
abbrev cliffCoeffV (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : GradedSubalgebra 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A) :=
  cliffCoeff A (finrank ℝ V)

variable {A F}

/-- The Clifford commutant of `Λ_V ⊗ F` is the commutant of `{ĉ_V(v) ⊗ 1 | v ∈ V}`; this does
not depend on the choice of the basis `b`. -/
theorem mem_cliffCommutant_iff_V {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] F)} :
    T ∈ cliffCommutant A F (finrank ℝ V) ↔
      ∀ v : V, T * cliffTensorV A F v = cliffTensorV A F v * grading T := by
  rw [mem_cliffCommutant_iff]
  refine ⟨fun h v => h _, fun h w => ?_⟩
  have := h ((cliffBasis V).repr.symm w)
  rwa [cliffTensorV, LinearIsometryEquiv.apply_symm_apply] at this

/-- Membership in `D_{V,A}`. -/
theorem mem_cliffCoeffV_iff {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A)} :
    T ∈ cliffCoeffV A V ↔ T ∈ 𝒦[A](ExtH (finrank ℝ V) ⊗ᴴ[A] A) ∧
      ∀ v : V, T * cliffTensorV A A v = cliffTensorV A A v * grading T := by
  refine GradedSubalgebra.mem_infIdeal.trans ?_
  rw [mem_cliffCommutant_iff_V, and_comm]

/-- Membership in `𝒦^H_{V,A}`. -/
theorem mem_cliffCompactsV_iff {H : GHilb ℂ}
    {T : 𝓛[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A))} :
    T ∈ cliffCompactsV H A V ↔ T ∈ 𝒦[A](ExtH (finrank ℝ V) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) ∧
      ∀ v : V, T * cliffTensorV A (H ⊗ᴴ[A] A) v = cliffTensorV A (H ⊗ᴴ[A] A) v * grading T := by
  refine GradedSubalgebra.mem_infIdeal.trans ?_
  rw [mem_cliffCommutant_iff_V, and_comm]

/-- An orthogonal transformation `ι` of `V` in the coordinates `b`: `b.repr ∘ ι ∘ b.repr⁻¹`. -/
def orthCoord (ι : V ≃ₗᵢ[ℝ] V) :
    Analysis.Exterior.V (finrank ℝ V) ≃ₗᵢ[ℝ] Analysis.Exterior.V (finrank ℝ V) :=
  ((cliffBasis V).repr.symm.trans ι).trans (cliffBasis V).repr

lemma orthCoord_repr (ι : V ≃ₗᵢ[ℝ] V) (v : V) :
    orthCoord ι ((cliffBasis V).repr v) = (cliffBasis V).repr (ι v) := by
  simp [orthCoord]

lemma orthCoord_mul (ι ι' : V ≃ₗᵢ[ℝ] V) : orthCoord (ι * ι') = orthCoord ι * orthCoord ι' :=
  LinearIsometryEquiv.ext fun x => by simp [orthCoord]

lemma orthCoord_one : orthCoord (1 : V ≃ₗᵢ[ℝ] V) = 1 :=
  LinearIsometryEquiv.ext fun x => by simp [orthCoord]

/-- `Λ(ι) ĉ_V(v) Λ(ι)⁻¹ = ĉ_V(ι v)` with `Λ(ι) := Λ(b.repr ∘ ι ∘ b.repr⁻¹)`. -/
theorem extTensor_conj_cliffTensorV (ι : V ≃ₗᵢ[ℝ] V) (v : V) :
    (extTensor A F (orthCoord ι)).conj (cliffTensorV A F v) = cliffTensorV A F (ι v) := by
  rw [cliffTensorV, extTensor_conj_cliffTensor, orthCoord_repr]
  rfl

variable (A F) in
/-- Vault `clifford_coefficient_homomorphisms`, item 1 (values), for an orthogonal
transformation `ι` of `V`: conjugation by `Λ(ι) ⊗ 1`. -/
abbrev cliffRhoV (ι : V ≃ₗᵢ[ℝ] V) :
    (cliffCompactsGen A F (finrank ℝ V)).Carrier →⋆ᵍ (cliffCompactsGen A F (finrank ℝ V)).Carrier :=
  cliffRho A F (orthCoord ι)

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `V`: `ρ_{id} = id`. -/
theorem cliffRhoV_one : cliffRhoV A F (1 : V ≃ₗᵢ[ℝ] V) = GradedHom.id _ := by
  rw [cliffRhoV, orthCoord_one, cliffRho_one]

/-- Vault `clifford_coefficient_homomorphisms_properties`, item 1, for `V`:
`ρ_ι ρ_{ι'} = ρ_{ι ι'}`. -/
theorem cliffRhoV_mul (ι ι' : V ≃ₗᵢ[ℝ] V) :
    cliffRhoV A F (ι * ι') = (cliffRhoV A F ι).comp (cliffRhoV A F ι') := by
  rw [cliffRhoV, orthCoord_mul, cliffRho_mul]

end GeneralV

end Bott

end IndexTheory

end
