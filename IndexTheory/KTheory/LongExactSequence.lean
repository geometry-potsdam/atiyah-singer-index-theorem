/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.MappingConeSequence

@[expose] public section

/-!
# The long exact sequence of spectral K-theory

Vault: `definitions/higher_spectral_k_groups.md`,
`definitions/connecting_map_of_short_exact_sequence.md`,
`statements/long_exact_sequence_of_k_theory.md`.

For a short exact sequence `0 → J --ι--> A --π--> B → 0` of graded C⋆-algebras the sequence
```
⋯ → K_{n+1}(J) → K_{n+1}(A) → K_{n+1}(B) --∂_n--> K_n(J) → K_n(A) → K_n(B) → ⋯ → K_0(B)
```
is exact at every term except the last one.

The setup follows Mathlib's long exact homology sequence
(`Mathlib/Algebra/Homology/HomologySequence.lean`): the short exact sequence is a property
`h : ShortExact ι π` of a composable pair, the connecting homomorphism is `h.δ n` (as
`CategoryTheory.ShortComplex.ShortExact.δ`), and the results are `h.δ_comp`, `h.comp_δ`,
`h.K_exact₁`, `h.K_exact₂`, `h.K_exact₃` and `ShortExact.δ_naturality`. Since the K-groups are
plain abelian groups, exactness is Mathlib's `Function.Exact` rather than exactness of a
`ShortComplex` in an abelian category.

* `HigherK n A = K_n(A) = K(SⁿA)` and `HigherK.map n ψ = (Sⁿψ)_*`.
* `ShortExact.connecting : K(SB) →+ K(J)`, `∂ = (e_*)⁻¹ ∘ (j_π)_*`, and
  `ShortExact.δ n : K_{n+1}(B) →+ K_n(J)`, the connecting map of `0 → SⁿJ → SⁿA → SⁿB → 0`.
  Both are group homomorphisms by construction (part 1 of the vault statement).
* `ShortExact.K_exact₁`, `K_exact₂`, `K_exact₃`: exactness at `K_n(J)`, `K_n(A)`, `K_{n+1}(B)`
  (part 2); `ShortExact.long_exact_sequence` collects them.
* `ShortExact.δ_naturality` (part 3).

Plain version only.
-/

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {J A B J' A' B' : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NonUnitalCStarAlgebra J'] [PartialOrder J'] [StarOrderedRing J'] [Grading J']
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']

/-! ### The connecting map of a short exact sequence -/

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} {ι' : J' →⋆ᵍ A'} {π' : A' →⋆ᵍ B'}

/-- `e_* : K(J) ≃ K(C_π)` (vault `mapping_cone_excision`). -/
def excisionEquiv (h : ShortExact ι π) : K J ≃+ K (MappingCone π) :=
  AddEquiv.ofBijective (K.map h.kernelInclusion) h.bijective_map_kernelInclusion

@[simp] lemma excisionEquiv_apply (h : ShortExact ι π) (x : K J) :
    h.excisionEquiv x = K.map h.kernelInclusion x := rfl

/-- The **connecting map** `∂ = (e_*)⁻¹ ∘ (j_π)_* : K_1(B) = K(SB) → K(J)` of a short exact
sequence (vault `connecting_map_of_short_exact_sequence`). -/
def connecting (h : ShortExact ι π) : K (Suspension B) →+ K J :=
  h.excisionEquiv.symm.toAddMonoidHom.comp (K.map (MappingCone.j π))

/-- `e_* ∘ ∂ = (j_π)_*`. -/
lemma map_kernelInclusion_connecting (h : ShortExact ι π) (y : K (Suspension B)) :
    K.map h.kernelInclusion (h.connecting y) = K.map (MappingCone.j π) y :=
  h.excisionEquiv.apply_symm_apply _

/-- `K(SA) --(Sπ)_*--> K(SB) --∂--> K(J)` is exact at `K(SB)`. -/
theorem exact_map_connecting (h : ShortExact ι π) :
    Function.Exact (K.map (Suspension.map π)) h.connecting :=
  Chase.exact_comp_symm _ _ h.excisionEquiv (MappingCone.exact_map_suspension_map_j π)

/-- `K(SB) --∂--> K(J) --ι_*--> K(A)` is exact at `K(J)`. -/
theorem exact_connecting_map (h : ShortExact ι π) :
    Function.Exact h.connecting (K.map ι) :=
  Chase.exact_symm_comp _ _ h.excisionEquiv _ (MappingCone.exact_map_j_map_p π) fun x => by
    rw [excisionEquiv_apply, ← K.map_comp_apply]; rfl

/-- Naturality of the connecting map: for a morphism `(α_J, α_A, α_B)` of short exact
sequences, `(α_J)_* ∘ ∂ = ∂' ∘ (Sα_B)_*`. -/
theorem connecting_naturality (h : ShortExact ι π) (h' : ShortExact ι' π')
    (αJ : J →⋆ᵍ J') (αA : A →⋆ᵍ A') (αB : B →⋆ᵍ B')
    (hι : αA.comp ι = ι'.comp αJ) (hπ : αB.comp π = π'.comp αA) :
    (K.map αJ).comp h.connecting = h'.connecting.comp (K.map (Suspension.map αB)) := by
  have he : (MappingCone.map αA αB hπ).comp h.kernelInclusion = h'.kernelInclusion.comp αJ :=
    MappingCone.map_comp_kernelInclusion αA αB hπ h.comp_eq_zero h'.comp_eq_zero αJ hι
  exact Chase.naturality_symm_comp _ _ _ _ _ (K.map (MappingCone.map αA αB hπ)) _
    (fun x => by
      rw [excisionEquiv_apply, excisionEquiv_apply, ← K.map_comp_apply, ← he,
        K.map_comp_apply])
    (fun y => by rw [← K.map_comp_apply, ← K.map_comp_apply, MappingCone.map_comp_j])

end ShortExact

/-! ### Higher K-groups -/

/-- The **`n`-th spectral K-group** `K_n(A) = K(SⁿA)` (vault `higher_spectral_k_groups`). -/
abbrev HigherK (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] : Type (u + 1) :=
  K (Suspension.iter A n)

/-- The **induced map** `ψ_* = (Sⁿψ)_* : K_n(A) → K_n(B)` in degree `n` (vault
`higher_spectral_k_groups`). -/
def HigherK.map (n : ℕ) (ψ : A →⋆ᵍ B) : HigherK n A →+ HigherK n B :=
  K.map (Suspension.iterMap ψ n)

lemma HigherK.map_comp (n : ℕ) (χ : B →⋆ᵍ B') (ψ : A →⋆ᵍ B) :
    HigherK.map n (χ.comp ψ) = (HigherK.map n χ).comp (HigherK.map n ψ) := by
  rw [HigherK.map, Suspension.iterMap_comp, K.map_comp]; rfl

@[simp] lemma HigherK.map_id (n : ℕ) :
    HigherK.map n (GradedHom.id A) = AddMonoidHom.id (HigherK n A) := by
  rw [HigherK.map, Suspension.iterMap_id, K.map_id]

/-! ### The long exact sequence -/

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} {ι' : J' →⋆ᵍ A'} {π' : A' →⋆ᵍ B'}

/-- The **connecting map in degree `n`**, `∂_n : K_{n+1}(B) → K_n(J)`: the connecting map of the
short exact sequence `0 → SⁿJ → SⁿA → SⁿB → 0` (vault `connecting_map_of_short_exact_sequence`).
It is a homomorphism of abelian groups (vault `long_exact_sequence_of_k_theory`, part 1). -/
def δ (h : ShortExact ι π) (n : ℕ) : HigherK (n + 1) B →+ HigherK n J :=
  (h.iterSuspension n).connecting

/-- Vault `long_exact_sequence_of_k_theory`, part 2: exactness at `K_n(J)`,
`∂_n(K_{n+1}(B)) = ker ι_*`. -/
theorem K_exact₁ (h : ShortExact ι π) (n : ℕ) :
    Function.Exact (h.δ n) (HigherK.map n ι) :=
  (h.iterSuspension n).exact_connecting_map

/-- Vault `long_exact_sequence_of_k_theory`, part 2: exactness at `K_n(A)`,
`ι_*(K_n(J)) = ker π_*`. -/
theorem K_exact₂ (h : ShortExact ι π) (n : ℕ) :
    Function.Exact (HigherK.map n ι) (HigherK.map n π) :=
  K.half_exact (h.iterSuspension n)

/-- Vault `long_exact_sequence_of_k_theory`, part 2: exactness at `K_{n+1}(B)`,
`π_*(K_{n+1}(A)) = ker ∂_n`. -/
theorem K_exact₃ (h : ShortExact ι π) (n : ℕ) :
    Function.Exact (HigherK.map (n + 1) π) (h.δ n) :=
  (h.iterSuspension n).exact_map_connecting

/-- `ι_* ∘ ∂_n = 0`. -/
lemma δ_comp (h : ShortExact ι π) (n : ℕ) : (HigherK.map n ι).comp (h.δ n) = 0 :=
  AddMonoidHom.ext (h.K_exact₁ n).apply_apply_eq_zero

/-- `∂_n ∘ π_* = 0`. -/
lemma comp_δ (h : ShortExact ι π) (n : ℕ) : (h.δ n).comp (HigherK.map (n + 1) π) = 0 :=
  AddMonoidHom.ext (h.K_exact₃ n).apply_apply_eq_zero

/-- `π_* ∘ ι_* = 0` in every degree. -/
lemma map_comp_map (h : ShortExact ι π) (n : ℕ) :
    (HigherK.map n π).comp (HigherK.map n ι) = 0 :=
  AddMonoidHom.ext (h.K_exact₂ n).apply_apply_eq_zero

/-- **The long exact sequence of spectral K-theory** (vault `long_exact_sequence_of_k_theory`,
part 2). For a short exact sequence `0 → J → A → B → 0` of graded C⋆-algebras, the sequence
```
⋯ → K_{n+1}(A) --π_*--> K_{n+1}(B) --∂_n--> K_n(J) --ι_*--> K_n(A) --π_*--> K_n(B) → ⋯
```
ending at `K_0(B)` is exact at `K_{n+1}(B)`, `K_n(J)` and `K_n(A)` for every `n ≥ 0`, i.e. at
every term except `K_0(B)`. -/
theorem long_exact_sequence (h : ShortExact ι π) (n : ℕ) :
    Function.Exact (HigherK.map (n + 1) π) (h.δ n) ∧
      Function.Exact (h.δ n) (HigherK.map n ι) ∧
      Function.Exact (HigherK.map n ι) (HigherK.map n π) :=
  ⟨h.K_exact₃ n, h.K_exact₁ n, h.K_exact₂ n⟩

/-- Vault `long_exact_sequence_of_k_theory`, part 3 (naturality): for a morphism
`(α_J, α_A, α_B)` of short exact sequences, `(α_J)_* ∘ ∂_n = ∂'_n ∘ (α_B)_*` as maps
`K_{n+1}(B) → K_n(J')`. -/
theorem δ_naturality (h : ShortExact ι π) (h' : ShortExact ι' π')
    (αJ : J →⋆ᵍ J') (αA : A →⋆ᵍ A') (αB : B →⋆ᵍ B')
    (hι : αA.comp ι = ι'.comp αJ) (hπ : αB.comp π = π'.comp αA) (n : ℕ) :
    (HigherK.map n αJ).comp (h.δ n) = (h'.δ n).comp (HigherK.map (n + 1) αB) :=
  (h.iterSuspension n).connecting_naturality (h'.iterSuspension n)
    (Suspension.iterMap αJ n) (Suspension.iterMap αA n) (Suspension.iterMap αB n)
    (by rw [← Suspension.iterMap_comp, hι, Suspension.iterMap_comp])
    (by rw [← Suspension.iterMap_comp, hπ, Suspension.iterMap_comp])

end ShortExact

end IndexTheory.KTheory

end
