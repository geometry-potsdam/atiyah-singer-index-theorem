/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Suspension

@[expose] public section

/-!
# Mapping cones of graded ⋆-homomorphisms

Vault: `definitions/mapping_cone_algebra.md`.

* `MappingCone ψ = C_ψ = {(a, f) ∈ A ⊕ CB | f 0 = ψ a}` for a graded ⋆-homomorphism
  `ψ : A → B`, a closed graded ⋆-subalgebra of the direct sum `A ⊕ CB`.
* `MappingCone.p ψ : C_ψ → A`, `(a, f) ↦ a`, and `MappingCone.j ψ : SB → C_ψ`, `f ↦ (0, f)`
  (item 3); also the second coordinate `MappingCone.toCone ψ : C_ψ → CB`.
* `MappingCone.kernelInclusion ι ψ h : J → C_ψ`, `x ↦ (ι x, 0)`, for `ψ ∘ ι = 0` (item 4).
* `MappingCone.map α β h : C_ψ → C_ψ'`, `(a, f) ↦ (α a, β ∘ f)`, for `β ∘ ψ = ψ' ∘ α` (item 5),
  and its compatibility with `kernelInclusion` and `j`.

Plain version only.
-/

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {J A B J' A' B' : Type u}
  [NonUnitalCStarAlgebra J] [Grading J] [NonUnitalCStarAlgebra A] [Grading A]
  [NonUnitalCStarAlgebra B] [Grading B] [NonUnitalCStarAlgebra J'] [Grading J']
  [NonUnitalCStarAlgebra A'] [Grading A'] [NonUnitalCStarAlgebra B'] [Grading B']

/-- The mapping cone as a closed graded ⋆-subalgebra of `A ⊕ CB`: the set on which the graded
⋆-homomorphisms `(a, f) ↦ f 0` and `(a, f) ↦ ψ a` agree. -/
def mappingConeSubalgebra (ψ : A →⋆ᵍ B) : GradedSubalgebra (A × Cone B) :=
  .equalizer (((ev 0).comp (coneSubalgebra B).incl).comp (GradedHom.snd A (Cone B)))
    (ψ.comp (GradedHom.fst A (Cone B)))

/-- The **mapping cone** `C_ψ = {(a, f) ∈ A ⊕ CB | f 0 = ψ a}` of a graded ⋆-homomorphism
`ψ : A → B` (vault `mapping_cone_algebra`, item 2). -/
abbrev MappingCone (ψ : A →⋆ᵍ B) : Type u := (mappingConeSubalgebra ψ).Carrier

lemma mem_mappingConeSubalgebra {ψ : A →⋆ᵍ B} {x : A × Cone B} :
    x ∈ mappingConeSubalgebra ψ ↔ x.2 0 = ψ x.1 := Iff.rfl

namespace MappingCone

variable (ψ : A →⋆ᵍ B)

/-- `p_ψ : C_ψ → A`, `(a, f) ↦ a` (vault `mapping_cone_algebra`, item 3). -/
def p : MappingCone ψ →⋆ᵍ A := (GradedHom.fst A (Cone B)).comp (mappingConeSubalgebra ψ).incl

/-- The second coordinate `C_ψ → CB`, `(a, f) ↦ f`. -/
def toCone : MappingCone ψ →⋆ᵍ Cone B :=
  (GradedHom.snd A (Cone B)).comp (mappingConeSubalgebra ψ).incl

variable {ψ}

/-- The defining condition `f 0 = ψ a` of `(a, f) ∈ C_ψ`. -/
lemma toCone_apply_zero (x : MappingCone ψ) : toCone ψ x 0 = ψ (p ψ x) :=
  mem_mappingConeSubalgebra.1 x.2

@[ext] lemma ext {x y : MappingCone ψ} (h₁ : p ψ x = p ψ y) (h₂ : toCone ψ x = toCone ψ y) :
    x = y :=
  GradedSubalgebra.incl_injective (Prod.ext h₁ h₂)

/-- The element `(a, f)` of `C_ψ`, for `f 0 = ψ a`. -/
def of (a : A) (f : Cone B) (h : f 0 = ψ a) : MappingCone ψ :=
  (mappingConeSubalgebra ψ).of (a, f) h

@[simp] lemma p_of (a : A) (f : Cone B) (h : f 0 = ψ a) : p ψ (of a f h) = a := rfl

@[simp] lemma toCone_of (a : A) (f : Cone B) (h : f 0 = ψ a) : toCone ψ (of a f h) = f := rfl

variable (ψ)

/-- `j_ψ : SB → C_ψ`, `f ↦ (0, f)` (vault `mapping_cone_algebra`, item 3). -/
def j : Suspension B →⋆ᵍ MappingCone ψ :=
  (mappingConeSubalgebra ψ).lift ((0 : Suspension B →⋆ᵍ A).prod (Suspension.toCone B)) fun f =>
    mem_mappingConeSubalgebra.2 <| by
      change f 0 = ψ 0
      rw [Suspension.apply_zero, map_zero]

@[simp] lemma p_j (f : Suspension B) : p ψ (j ψ f) = 0 := rfl

@[simp] lemma toCone_j (f : Suspension B) : toCone ψ (j ψ f) = Suspension.toCone B f := rfl

lemma p_comp_j : (p ψ).comp (j ψ) = 0 := rfl

/-- The **kernel inclusion** `e : J → C_ψ`, `x ↦ (ι x, 0)`, for `ψ ∘ ι = 0` (vault
`mapping_cone_algebra`, item 4, where `0 → J → A → B → 0` is a short exact sequence). -/
def kernelInclusion (ι : J →⋆ᵍ A) (ψ : A →⋆ᵍ B) (h : ψ.comp ι = 0) : J →⋆ᵍ MappingCone ψ :=
  (mappingConeSubalgebra ψ).lift (ι.prod (0 : J →⋆ᵍ Cone B)) fun x =>
    mem_mappingConeSubalgebra.2 <| by
      change (0 : B) = ψ (ι x)
      rw [← GradedHom.comp_apply, h]
      rfl

@[simp] lemma p_kernelInclusion (ι : J →⋆ᵍ A) (h : ψ.comp ι = 0) (x : J) :
    p ψ (kernelInclusion ι ψ h x) = ι x := rfl

@[simp] lemma toCone_kernelInclusion (ι : J →⋆ᵍ A) (h : ψ.comp ι = 0) (x : J) :
    toCone ψ (kernelInclusion ι ψ h x) = 0 := rfl

/-- `p_ψ ∘ e = ι`. -/
lemma p_comp_kernelInclusion (ι : J →⋆ᵍ A) (h : ψ.comp ι = 0) :
    (p ψ).comp (kernelInclusion ι ψ h) = ι := rfl

variable {ψ} {ψ' : A' →⋆ᵍ B'}

/-- The **induced map** `C(α, β) : C_ψ → C_ψ'`, `(a, f) ↦ (α a, β ∘ f)`, for `β ∘ ψ = ψ' ∘ α`
(vault `mapping_cone_algebra`, item 5). -/
def map (α : A →⋆ᵍ A') (β : B →⋆ᵍ B') (h : β.comp ψ = ψ'.comp α) :
    MappingCone ψ →⋆ᵍ MappingCone ψ' :=
  (mappingConeSubalgebra ψ').lift ((α.comp (p ψ)).prod ((Cone.map β).comp (toCone ψ))) fun x =>
    mem_mappingConeSubalgebra.2 <| by
      change β (toCone ψ x 0) = ψ' (α (p ψ x))
      rw [toCone_apply_zero, ← GradedHom.comp_apply, h]
      rfl

@[simp] lemma p_map (α : A →⋆ᵍ A') (β : B →⋆ᵍ B') (h : β.comp ψ = ψ'.comp α)
    (x : MappingCone ψ) : p ψ' (map α β h x) = α (p ψ x) := rfl

@[simp] lemma toCone_map (α : A →⋆ᵍ A') (β : B →⋆ᵍ B') (h : β.comp ψ = ψ'.comp α)
    (x : MappingCone ψ) : toCone ψ' (map α β h x) = Cone.map β (toCone ψ x) := rfl

/-- `C(α, β) ∘ e = e' ∘ α_J` for a morphism `(α_J, α, β)` of sequences. -/
lemma map_comp_kernelInclusion (α : A →⋆ᵍ A') (β : B →⋆ᵍ B') (h : β.comp ψ = ψ'.comp α)
    {ι : J →⋆ᵍ A} {ι' : J' →⋆ᵍ A'} (hι : ψ.comp ι = 0) (hι' : ψ'.comp ι' = 0) (αJ : J →⋆ᵍ J')
    (hJ : α.comp ι = ι'.comp αJ) :
    (map α β h).comp (kernelInclusion ι ψ hι) = (kernelInclusion ι' ψ' hι').comp αJ := by
  refine GradedHom.ext fun x => MappingCone.ext ?_ ?_
  · exact congrArg (fun f => f x) hJ
  · exact map_zero (Cone.map β)

/-- `C(α, β) ∘ j_ψ = j_ψ' ∘ Sβ`. -/
lemma map_comp_j (α : A →⋆ᵍ A') (β : B →⋆ᵍ B') (h : β.comp ψ = ψ'.comp α) :
    (map α β h).comp (j ψ) = (j ψ').comp (Suspension.map β) := by
  refine GradedHom.ext fun f => MappingCone.ext ?_ ?_
  · exact map_zero α
  · rfl

end MappingCone

end IndexTheory.KTheory

end
