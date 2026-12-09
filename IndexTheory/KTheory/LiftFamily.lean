/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.HomFamilyOps
public import IndexTheory.KTheory.PushforwardSurjective
public import IndexTheory.KTheory.SpectralPathLifting
public import IndexTheory.KTheory.StandardModulePushforward

@[expose] public section

/-!
# Lifting a path of homomorphisms along a surjection

Vault: `proofs/half_exactness_of_spectral_k_theory_proof.md`, Step 3.

`exists_lift_homFamily`: let `π : A → B` be surjective and `(E', φ')` a cycle over `A`. A path
`(χ_s)` of homomorphisms on `(E' ⊗_π B) ⊕ Ĥ_B` starting at `(φ' ⊗ 1) ⊕ 0` is, at its end, the
pushforward of a cycle equivalent to `(E', φ')`: transport the path to
`(E' ⊕ Ĥ_A) ⊗_π B ≅ (E' ⊗_π B) ⊕ Ĥ_B`, lift it along the surjection
`𝒦_A(E' ⊕ Ĥ_A) → 𝒦_B((E' ⊕ Ĥ_A) ⊗_π B)` starting at `φ' ⊕ 0`
(`exists_lift_path_hom`), and use that a path of homomorphisms on `E' ⊕ Ĥ_A` gives an
equivalence, and that `(E' ⊕ Ĥ_A, φ' ⊕ 0) ∼ (E', φ')`.
-/

open scoped RightActions CStarAlgebra unitInterval

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

theorem exists_lift_homFamily (π : A →⋆ᵍ B) (hπ : Function.Surjective π) (x' : Cycle A)
    (χ : HomFamily 𝒮 B ((x'.pushforward π).E ⊕[B] StandardModule B))
    (h0 : χ.toFun 0 = (x'.pushforward π).φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[B](StandardModule B))) :
    ∃ x'' : Cycle A, Cycle.Equiv x'' x' ∧ Nonempty ((x''.pushforward π).Iso
      ⟨(x'.pushforward π).E.sum (GHilb.of (StandardModule B)), χ.toFun 1⟩) := by
  -- the cycle `x₀ = (E' ⊕ Ĥ_A, φ' ⊕ 0)` and the isomorphism `π_* x₀ ≅ π_* x' ⊕ (Ĥ_B, 0)`
  set x₀ : Cycle A := x'.sum (Cycle.zeroOn (GHilb.of (StandardModule A))) with hx₀
  have i : (x₀.pushforward π).Iso
      ((x'.pushforward π).sum (Cycle.zeroOn (GHilb.of (StandardModule B)))) :=
    (Cycle.Iso.pushforwardSum π x' _).trans
      (Cycle.Iso.sumCongr (Cycle.Iso.refl _) (StandardModule.pushforwardIso π hπ))
  -- the transported path on `(E' ⊕ Ĥ_A) ⊗_π B`
  let ψ : I → 𝒮 →⋆ᵍ 𝒦[B]((x₀.pushforward π).E) := fun s =>
    i.symm.U.toIsometry.embCompacts.comp (χ.toFun s)
  have hψ : ∀ f, Continuous fun s => ψ s f := fun f =>
    i.symm.U.toIsometry.embCompacts.continuous.comp
      (continuous_induced_rng.2 (χ.continuous_apply f))
  have hQ0 : (pushforwardCompacts π x₀.E).comp x₀.φ = ψ 0 := GradedHom.ext fun f => by
    change (x₀.pushforward π).φ f = i.symm.U.toIsometry.embCompacts (χ.toFun 0 f)
    rw [h0]
    exact i.symm.φ_eq f
  obtain ⟨Φ, hΦc, hΦ0, hΦ⟩ := exists_lift_path_hom (pushforwardCompacts π x₀.E)
    (surjective_pushforwardCompacts π hπ) ψ hψ x₀.φ hQ0
  refine ⟨⟨x₀.E, Φ 1⟩, ?_, ⟨⟨i.U, fun f e => ?_⟩⟩⟩
  · -- `(E' ⊕ Ĥ_A, Φ₁) ∼ (E' ⊕ Ĥ_A, Φ₀) = x₀ ∼ x'`
    have hfam : Cycle.Equiv ⟨x₀.E, Φ 0⟩ ⟨x₀.E, Φ 1⟩ := Cycle.Equiv.of_homFamily (H := x₀.E)
      ⟨Φ, fun f => continuous_subtype_val.comp (hΦc f)⟩
    rw [hΦ0] at hfam
    exact hfam.symm.trans (Cycle.Equiv.zeroSummand x' _).symm
  · -- `π_*(E' ⊕ Ĥ_A, Φ₁)` has the operators `V⁻¹ χ₁(f) V`
    have h1 : ((⟨x₀.E, Φ 1⟩ : Cycle A).pushforward π).op f =
        (i.symm.U.toIsometry.embCompacts (χ.toFun 1 f) : 𝓛[B]((x₀.pushforward π).E)) :=
      congrArg (fun Θ : 𝒮 →⋆ᵍ 𝒦[B]((x₀.pushforward π).E) =>
        ((Θ f : 𝒦[B]((x₀.pushforward π).E)) : 𝓛[B]((x₀.pushforward π).E))) (hΦ 1)
    have h2 := EvenIsometry.embCompacts_apply i.symm.U.toIsometry (χ.toFun 1 f) (i.U e)
    have h3 : i.symm.U.toIsometry (i.U e) = e := i.U.symm_apply_apply e
    rw [h3] at h2
    rw [h1]
    exact ((congrArg i.U h2).trans (i.U.apply_symm_apply _)).symm

end IndexTheory.KTheory

end
