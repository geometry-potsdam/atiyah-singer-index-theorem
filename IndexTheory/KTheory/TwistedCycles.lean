/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.TwistedIsometry
public import IndexTheory.KTheory.AsymptoticMorphism

@[expose] public section

/-!
# Pushforwards of cycles along twisted isometries

Vault: `statements/pushforward_of_hilbert_space_cycles.md` (plain version).

* `K_map_mk_twisted`: `ϑ_*[E, Φ] = [E', j_* ∘ Ad(U) ∘ (Φ ⊗ 1)]`, where
  `j_* ∘ Ad(U) ∘ (· ⊗ 1) = τ.compacts` for a map `τ : E → E'` twisted by `ϑ`
  (e.g. `ξ ⊗ b ↦ ξ ⊗ ϑ(b)` on `H ⊗ B`, `coeffTwisted`).

## Deviations

* The statement is proved for an arbitrary map `τ : E → E'` twisted by `ϑ` (`TwistedIsometry`), not
  only for `ξ ⊗ b ↦ ξ ⊗ ϑ(b)` on `H ⊗ B`; the vault's statement is the instance
  `τ = coeffTwisted ϑ H`. The rank-one formula is `TwistedIsometry.compacts_θ`.
-/

open scoped RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open HilbertModules SpectralAlgebra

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

end IndexTheory.KTheory

end
