/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.FunctionModules
public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.KTheory.Functoriality

@[expose] public section

/-!
# Evaluation of cycles over `C₀(Y, A)`

Vault: `statements/standard_module_over_function_algebra.md` (item 3),
`statements/continuous_families_of_compacts.md` (item 3), plain versions.

With the notation of `HilbertModules/FunctionModules.lean` (`B = C₀(Y, A)`):

* `C0.stdEvalUnitary_tensorOne`: `W_{y₀} (Φ(f) ⊗ 1) = φ_{y₀}(f) W_{y₀}` for the family
  `φ = C0.familyOfHom H Φ` of `Φ : C →⋆ᵍ 𝒦_B(H ⊗ B)`.
* Downstream interface: `C0.evalCycleIso` / `C0.evalCycleIsoOfFamily` (the cycle isomorphism
  `(ev_{y₀})_* (H ⊗ B, Φ) ≅ (H ⊗ A, φ_{y₀})`), `C0.K_map_ev_mk` / `C0.K_map_ev_mk_homOfFamily`
  (their K-theory forms), and for an arbitrary carrier `E`, `C0.evalCycleIsoModule` /
  `C0.K_map_ev_mk_module` (`(ev_{y₀})_* (C₀(Y, E), M ∘ Ψ) ≅ (E, ev_{y₀} ∘ Ψ)`).

## Deviations

* The cycle-level statements take `Y : Type` so that `C₀(Y, A)` lives in the universe of `A`.
-/

open scoped ZeroAtInfty BoundedContinuousFunction RightActions CStarAlgebra Topology ComplexOrder
  TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MulOpposite

namespace C0

/-! ### The intertwining relation of the family of a homomorphism -/

section Families

variable {Y : Type*} [TopologicalSpace Y]
variable [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- Vault `standard_module_over_function_algebra`, item 3: `W_{y₀} (Φ(f) ⊗ 1) = φ_{y₀}(f) W_{y₀}`
with `φ_{y₀}(f) = familyOfHom H Φ f y₀`. -/
theorem stdEvalUnitary_tensorOne (Φ : C →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y)
    (f : C) (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀))
        (Φ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) u) =
      (evFamily (familyOfHom H Φ) y₀ f : 𝓛[A](H ⊗ᴴ[A] A)) (stdEvalUnitary A H y₀ u) :=
  stdEvalUnitary_tensorOne_of_conj H y₀ (stdUnitary_conj_familyOfHom H Φ f) u

/-- `W_{y₀} (Φ(f) ⊗ 1) = Ψ(f)(y₀) W_{y₀}` for `Φ = homOfFamily H Ψ`. -/
theorem stdEvalUnitary_tensorOne_homOfFamily (Ψ : C →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y)
    (f : C) (u : (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)) ⊗_[leftMulHom.comp (ev A y₀)] A) :
    stdEvalUnitary A H y₀ (InteriorTensor.tensorOne (leftMulHom.comp (ev A y₀))
        (homOfFamily H Ψ f : 𝓛[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) u) =
      (evFamily Ψ y₀ f : 𝓛[A](H ⊗ᴴ[A] A)) (stdEvalUnitary A H y₀ u) :=
  stdEvalUnitary_tensorOne_of_conj H y₀ (stdUnitary_conj_homOfFamily H Ψ f) u

end Families

/-! ### Cycles: `(ev_{y₀})_* (H ⊗ B, Φ) ≅ (H ⊗ A, φ_{y₀})` -/

section Cycles

universe u

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable (H : GHilb ℂ)

/-- Vault `standard_module_over_function_algebra`, item 3, for cycles: the pushforward along
`ev_{y₀}` of the cycle `(H ⊗ B, Φ)` over `B = C₀(Y, A)` is isomorphic (by `W_{y₀}`) to the cycle
`(H ⊗ A, φ_{y₀})` of the family `φ = familyOfHom H Φ`. -/
def evalCycleIso (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y) :
    ((⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩ : Cycle C₀(Y, A)).pushforward (ev A y₀)).Iso
      ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily (familyOfHom H Φ) y₀⟩ where
  U := stdEvalUnitary A H y₀
  conj f u := (stdEvalUnitary_tensorOne H Φ y₀ f u).symm

/-- The cycle `(H ⊗ B, Φ)` of a family `Ψ : 𝒮 → C₀(Y, 𝒦_A(H ⊗ A))` (with `Φ = homOfFamily H Ψ`)
pushes forward along `ev_{y₀}` to `(H ⊗ A, ev_{y₀} ∘ Ψ)`. -/
def evalCycleIsoOfFamily (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y) :
    ((⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), homOfFamily H Ψ⟩ : Cycle C₀(Y, A)).pushforward
      (ev A y₀)).Iso ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily Ψ y₀⟩ where
  U := stdEvalUnitary A H y₀
  conj f u := (stdEvalUnitary_tensorOne_homOfFamily H Ψ y₀ f u).symm

/-- K-theory form of `evalCycleIso`: `(ev_{y₀})_* [H ⊗ B, Φ] = [H ⊗ A, φ_{y₀}]`. -/
theorem K_map_ev_mk (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily (familyOfHom H Φ) y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIso H Φ y₀⟩)

/-- K-theory form of `evalCycleIsoOfFamily`:
`(ev_{y₀})_* [H ⊗ B, homOfFamily H Ψ] = [H ⊗ A, ev_{y₀} ∘ Ψ]`. -/
theorem K_map_ev_mk_homOfFamily (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](H ⊗ᴴ[A] A))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), homOfFamily H Ψ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[A] A), evFamily Ψ y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIsoOfFamily H Ψ y₀⟩)

/-- `(ev_{y₀})_* (C₀(Y, E), M ∘ Ψ) ≅ (E, ev_{y₀} ∘ Ψ)` for a family `Ψ : 𝒮 → C₀(Y, 𝒦_A(E))` on an
arbitrary graded Hilbert `A`-module `E`, by `V_{y₀}` (vault `evaluation_of_continuous_families`,
`continuous_families_of_compacts`, item 3). -/
def evalCycleIsoModule (E : GHilb A) (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](E))) (y₀ : Y) :
    ((⟨GHilb.of C₀(Y, E), famHom.comp Ψ⟩ : Cycle C₀(Y, A)).pushforward (ev A y₀)).Iso
      ⟨E, evFamily Ψ y₀⟩ where
  U := evalUnitary E y₀
  conj f u := (evalUnitary_tensorOne y₀ (Ψ f) u).symm

/-- K-theory form of `evalCycleIsoModule`:
`(ev_{y₀})_* [C₀(Y, E), M ∘ Ψ] = [E, ev_{y₀} ∘ Ψ]`. -/
theorem K_map_ev_mk_module (E : GHilb A) (Ψ : 𝒮 →⋆ᵍ C₀(Y, 𝒦[A](E))) (y₀ : Y) :
    K.map (ev A y₀) (K.mk ⟨GHilb.of C₀(Y, E), famHom.comp Ψ⟩) = K.mk ⟨E, evFamily Ψ y₀⟩ := by
  rw [K.map_mk]
  exact K.mk_eq_mk.2 (.of_iso ⟨evalCycleIsoModule E Ψ y₀⟩)

/-- The instances of `C₀(Y, A)` as a Hilbert module over itself used here are those of generic
code (checked by `with_reducible_and_instances rfl`). -/
example : (fun (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [Grading B] => Cycle B) C₀(Y, A) = Cycle C₀(Y, A) := by
  with_reducible_and_instances rfl

example (Φ : 𝒮 →⋆ᵍ 𝒦[C₀(Y, A)](H ⊗ᴴ[C₀(Y, A)] C₀(Y, A))) :
    (fun (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [Grading B] (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) => (⟨GHilb.of (H ⊗ᴴ[B] B), Φ⟩ : Cycle B))
      C₀(Y, A) Φ = ⟨GHilb.of (H ⊗ᴴ[C₀(Y, A)] C₀(Y, A)), Φ⟩ := by
  with_reducible_and_instances rfl

end Cycles

end C0

end IndexTheory.KTheory

end
