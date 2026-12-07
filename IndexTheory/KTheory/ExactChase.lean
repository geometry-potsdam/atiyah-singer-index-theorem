/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Equiv.Basic

@[expose] public section

/-!
# Diagram chases for half-exact functors

Vault: `statements/mapping_cone_exactness.md`, `statements/mapping_cone_excision.md`,
`statements/mapping_cone_puppe_sequence.md`, `statements/long_exact_sequence_of_k_theory.md`.

The exact sequences of a mapping cone and the long exact sequence are derived in the vault from
functoriality, homotopy invariance, half-exactness and `0_* = 0` alone. The diagram chases are
stated here as lemmas about additive maps of abelian groups, with the consequences of these
properties as hypotheses, so that they apply to every such functor (`K` in
`KTheory/MappingConeSequence.lean`, `KTheory/LongExactSequence.lean`; also the Real version).
-/

namespace IndexTheory.KTheory.Chase

variable {G₁ G₂ G₃ G₄ G₅ G₆ G₇ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
  [AddCommGroup G₄] [AddCommGroup G₅] [AddCommGroup G₆] [AddCommGroup G₇]

/-- The chase of `mapping_cone_exactness`: with the mapping cylinder `Z` (`G₄`), `r ∘ c = id`,
`c ∘ r ≃ id`, `p = r ∘ i`, `ψ = q ∘ c` and `G₁ --i--> G₄ --q--> G₃` exact, the sequence
`G₁ --p--> G₂ --ψ--> G₃` is exact. -/
lemma exact_of_cylinder (fp : G₁ →+ G₂) (fψ : G₂ →+ G₃) (fi : G₁ →+ G₄) (fq : G₄ →+ G₃)
    (fr : G₄ →+ G₂) (fc : G₂ →+ G₄) (hcr : ∀ z, fc (fr z) = z) (hrc : ∀ y, fr (fc y) = y)
    (hp : ∀ z, fp z = fr (fi z)) (hψ : ∀ y, fψ y = fq (fc y)) (hiq : Function.Exact fi fq) :
    Function.Exact fp fψ := by
  intro y
  constructor
  · intro hy
    rw [hψ] at hy
    obtain ⟨z, hz⟩ := (hiq _).1 hy
    exact ⟨z, by rw [hp, hz, hrc]⟩
  · rintro ⟨z, rfl⟩
    rw [hψ, hp, hcr]
    exact hiq.apply_apply_eq_zero z

/-- The chase of `mapping_cone_excision`: `e : G₁ → G₂` (`K(J) → K(C_π)`) is bijective if
`G₃ --p_e--> G₁ --e--> G₂` is exact, `σ : G₃ → G₄` (`K(C_e) → K(S(CB))`) vanishes and
`G₅ --k--> G₃ --σ--> G₄` is exact with `G₅ = 0` (`K(CJ)`), and `G₁ --e--> G₂ --ρ--> G₆` is exact
with `ρ = 0` (`K(CB)`). -/
lemma bijective_of_excision (fe : G₁ →+ G₂) (fpe : G₃ →+ G₁) (hpe : Function.Exact fpe fe)
    (fσ : G₃ →+ G₄) (hσ : ∀ z, fσ z = 0) (fk : G₅ →+ G₃) (hk : Function.Exact fk fσ)
    (h₅ : ∀ w : G₅, w = 0) (fρ : G₂ →+ G₆) (hρe : Function.Exact fe fρ) (hρ : ∀ z, fρ z = 0) :
    Function.Bijective fe := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (hpe x).1 hx
    obtain ⟨w, rfl⟩ := (hk z).1 (hσ z)
    rw [h₅ w, map_zero, map_zero]
  · intro z
    exact (hρe z).1 (hρ z)

/-- The chase of `mapping_cone_puppe_sequence` at `K(SB)`: with `e : G₂ → G₄` injective
(`K(SB) → K(C_p)`), `G₁ --jp--> G₄ --pp--> G₃` exact, `j = pp ∘ e`, `jp = e ∘ Sψ ∘ Φ` and
`Φ ∘ Φ = id`, the sequence `G₁ --Sψ--> G₂ --j--> G₃` is exact. -/
lemma exact_of_puppe (fSψ : G₁ →+ G₂) (fj : G₂ →+ G₃) (fe : G₂ →+ G₄) (he : Function.Injective fe)
    (fjp : G₁ →+ G₄) (fpp : G₄ →+ G₃) (h2 : Function.Exact fjp fpp)
    (h3 : ∀ y, fj y = fpp (fe y)) (fflip : G₁ →+ G₁) (h4 : ∀ w, fjp w = fe (fSψ (fflip w)))
    (hflip : ∀ w, fflip (fflip w) = w) : Function.Exact fSψ fj := by
  intro y
  rw [h3, h2]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, he ((h4 w).symm.trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fflip w, by rw [h4, hflip]⟩

/-! ### The connecting map `∂ = e⁻¹ ∘ j` -/

/-- Exactness at `K(SB)`: if `G₁ --Sπ--> G₂ --j--> G₃` is exact and `e : G₄ ≃ G₃`, then
`G₁ --Sπ--> G₂ --e⁻¹ j--> G₄` is exact. -/
lemma exact_comp_symm (fSπ : G₁ →+ G₂) (fj : G₂ →+ G₃) (e : G₄ ≃+ G₃)
    (h : Function.Exact fSπ fj) : Function.Exact fSπ (e.symm.toAddMonoidHom.comp fj) :=
  fun y => by
    rw [← h y]
    exact e.symm.map_eq_zero_iff

/-- Exactness at `K(J)`: if `G₂ --j--> G₃ --p--> G₅` is exact, `e : G₄ ≃ G₃` and `ι = p ∘ e`,
then `G₂ --e⁻¹ j--> G₄ --ι--> G₅` is exact. -/
lemma exact_symm_comp (fj : G₂ →+ G₃) (fp : G₃ →+ G₅) (e : G₄ ≃+ G₃) (fι : G₄ →+ G₅)
    (h : Function.Exact fj fp) (hι : ∀ x, fι x = fp (e x)) :
    Function.Exact (e.symm.toAddMonoidHom.comp fj) fι := fun x => by
  rw [hι, h (e x)]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, e.injective (by rw [← hy]; exact e.apply_symm_apply _)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (e.apply_symm_apply _).symm⟩

/-- Naturality of `∂ = e⁻¹ j`: if `e' ∘ αJ = m ∘ e` and `m ∘ j = j' ∘ SαB`, then
`αJ ∘ e⁻¹ j = e'⁻¹ j' ∘ SαB`. -/
lemma naturality_symm_comp (fj : G₂ →+ G₃) (e : G₄ ≃+ G₃) (fj' : G₅ →+ G₆) (e' : G₇ ≃+ G₆)
    (fαJ : G₄ →+ G₇) (fm : G₃ →+ G₆) (fSαB : G₂ →+ G₅) (he : ∀ x, e' (fαJ x) = fm (e x))
    (hj : ∀ y, fm (fj y) = fj' (fSαB y)) :
    fαJ.comp (e.symm.toAddMonoidHom.comp fj) =
      (e'.symm.toAddMonoidHom.comp fj').comp fSαB :=
  AddMonoidHom.ext fun y => e'.injective <| by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    rw [he, AddEquiv.apply_symm_apply, hj]

end IndexTheory.KTheory.Chase
