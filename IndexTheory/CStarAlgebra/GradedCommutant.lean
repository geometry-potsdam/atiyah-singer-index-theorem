/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.Parity
public import IndexTheory.CStarAlgebra.GradedSubalgebra
public import IndexTheory.CStarAlgebra.MaxGradedTensorMaps

@[expose] public section

/-!
# Graded commutants

Vault: `statements/graded_commutant_subalgebra.md` (and its proof).

## Main definitions

* `GradedCommutesWith T s`: `T₀ s = s T₀` and `T₁ s = ε(s) T₁` (even/odd parts of `T`).
* `GradedSubalgebra.gradedCommutant S hhom hstar`: the graded commutant `L^S` of a set `S` of
  homogeneous elements closed under `s ↦ ±s⋆`, a `GradedSubalgebra L`;
  `GradedSubalgebra.infIdeal B J`: `B ∩ J` for a grading-invariant closed ⋆-ideal `J`.

## Main statements

* `GradedCommutesWith.iff_of_isEven`, `iff_of_isOdd`, `iff_of_isEven_left`, `iff_of_isOdd_left`;
  `GradedSubalgebra.map_mem_gradedCommutant`.

## Deviations

* Graded commutation of an arbitrary `T` with `s` is defined through the even and odd parts of `T`
  and `ε(s)` instead of `(-1)^{∂s}`; for homogeneous `s` this is the vault's definition
  (`iff_of_isEven`, `iff_of_isOdd`, and for homogeneous `T` `iff_of_isEven_left`,
  `iff_of_isOdd_left`).
-/

set_option linter.unusedSectionVars false

noncomputable section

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

end IndexTheory

end
