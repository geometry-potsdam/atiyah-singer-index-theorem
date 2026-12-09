/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Concordances
public import IndexTheory.Real.MaxGradedTensor
public import IndexTheory.KTheory.Inverse

@[expose] public section

/-!
# Inverses in `KR(A)`

Vault: `statements/spectral_comultiplication.md`, `statements/graded_sum_properties.md`,
`proofs/k_group_is_abelian_group_proof.md` (inverses), Real versions.

* `isReal_comul`: the comultiplication `Δ : 𝒮 → 𝒮 ⊗̂ 𝒮` is Real. Both `Δ̄ ∘ τ` and `τ ∘ Δ` are
  ⋆-homomorphisms `𝒮 → (𝒮 ⊗̂ 𝒮)‾`, and they agree on the real-valued generators `u, v`
  (`ext_of_u_v`). Hence graded sums `φ ⋆ ψ = m_{φ,ψ} ∘ Δ` of Real homomorphisms are Real.
* For a Real cycle `x = (E, φ)`, the plain homotopy `χ` from `Φ = φ ⊕ φ ∘ ε` on `E ⊕ Eᵒᵖ` to `0`
  (`KTheory/Inverse.lean`) consists of Real homomorphisms: the flip `X` is Real, hence so are
  `ψ_s(f) = f₀(s) + f₁(s) X` (as `(f̄)₀ = conj f₀`), and `χ_s = Φ ⋆ ψ_s`.
  So `x ⊕ (-x) ∼ 0` (`RCycle.sum_neg_equiv_zero`).
-/

open scoped RightActions CStarAlgebra ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj SpectralAlgebra

universe u

local notation "I" => unitInterval

/-! ### The comultiplication and graded sums -/

lemma realConj_u : realConj u = u := star_u

lemma realConj_v : realConj v = v := star_v

/-- The comultiplication `Δ` is Real (vault `spectral_comultiplication`, Real version). -/
theorem isReal_comul : (comul).IsReal := by
  have h := ext_of_u_v (C := Conj (HilbertModules.MaxGradedTensor 𝒮 𝒮))
    (ρ₁ := ((mapGraded comul).comp RealStructure.conjHom).toNonUnitalStarAlgHom)
    (ρ₂ := (RealStructure.conjHom.comp comul).toNonUnitalStarAlgHom)
    (ofConj_injective <| by
      change comul (realConj u) = realConj (comul u)
      rw [realConj_u, comul_u, Real.MaxGradedTensor.realConj_tmul, realConj_u])
    (ofConj_injective <| by
      change comul (realConj v) = realConj (comul v)
      rw [realConj_v, comul_v, realConj_add, Real.MaxGradedTensor.realConj_tmul,
        Real.MaxGradedTensor.realConj_tmul, realConj_u, realConj_v])
  exact fun f => congrArg ofConj (DFunLike.congr_fun h f)

/-- Graded sums of Real homomorphisms are Real. -/
theorem isReal_gradedSum {C : Type*} [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]
    {φ ψ : 𝒮 →⋆ᵍ C} (h : GradedHom.GradedCommute φ ψ) (hφ : φ.IsReal) (hψ : ψ.IsReal) :
    (gradedSum φ ψ h).IsReal :=
  (Real.MaxGradedTensor.isReal_lift h hφ hψ).comp isReal_comul

/-! ### The homotopy `χ` of a Real cycle -/

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule A E] [RealHilbertModule A E]

@[simp] lemma realConj_one_adjointable : realConj (1 : 𝓛[A](E)) = 1 := by
  ext e
  rw [realConj_adjointable_apply]
  exact RealHilbertModule.realOp_realOp (A := A) e

end One

lemma evenPart_star (f : 𝒮) (s : ℝ) : evenPart (star f) s = conj (evenPart f s) := by
  simp [evenPart, SpectralAlgebra.star_apply, map_div₀, map_ofNat]

lemma oddPart_star (f : 𝒮) (s : ℝ) : oddPart (star f) s = conj (oddPart f s) := by
  simp [oddPart, SpectralAlgebra.star_apply, map_div₀, map_ofNat]

namespace RCycle

variable (x : RCycle A)

/-- The Real structure of `E ⊕ Eᵒᵖ`, on the carrier of the plain cycle `x ⊕ (-x)`, so that the
plain constructions of `KTheory/Inverse.lean` can be used verbatim. -/
instance instRealHilbertModuleSumNeg : RealHilbertModule A (x.toCycle.sum x.toCycle.neg).E :=
  (x.sum x.neg).E.instReal

lemma realConj_flip : realConj x.toCycle.flip = x.toCycle.flip := by
  ext v
  refine HilbertModules.DirectSum.ext (A := A) ?_ ?_
  · exact RealHilbertModule.realOp_realOp (A := A) (show x.E from v.2)
  · exact RealHilbertModule.realOp_realOp (A := A) (show x.E from v.1)

lemma isReal_bigPhi : x.toCycle.bigPhi.IsReal := fun f => by
  change (((x.sum x.neg).φ (realConj f) : 𝒦[A]((x.sum x.neg).E)) : 𝓛[A]((x.sum x.neg).E)) =
    realConj (((x.sum x.neg).φ f : 𝒦[A]((x.sum x.neg).E)) : 𝓛[A]((x.sum x.neg).E))
  rw [(x.sum x.neg).isReal f, coe_realConj_compacts]

lemma isReal_psi (s : ℝ) : (x.toCycle.psi s).IsReal := fun f => by
  change evenPart (realConj f) s • (1 : 𝓛[A]((x.toCycle.sum x.toCycle.neg).E)) +
      oddPart (realConj f) s • x.toCycle.flip =
    realConj (evenPart f s • (1 : 𝓛[A]((x.toCycle.sum x.toCycle.neg).E)) +
      oddPart f s • x.toCycle.flip)
  rw [realConj_add, realConj_smul, realConj_smul, realConj_one_adjointable, realConj_flip,
    realConj_spectral, evenPart_star, oddPart_star]

lemma isReal_chiL (s : ℝ) : (x.toCycle.chiL s).IsReal :=
  isReal_gradedSum _ x.isReal_bigPhi (x.isReal_psi s)

lemma isReal_chi (s : ℝ) : (x.toCycle.chi s).IsReal := fun f =>
  Subtype.ext <| by
    rw [coe_realConj_compacts]
    exact x.isReal_chiL s f

lemma isReal_chiFamily (t : I) : (x.toCycle.chiFamily.toFun t).IsReal := by
  change (x.toCycle.chiFamilyFun t).IsReal
  unfold Cycle.chiFamilyFun
  split_ifs
  · exact fun _ => realConj_zero.symm
  · exact x.isReal_chi _

/-- `(E, 0) ∼ (0, 0)` for a Real module `E`. -/
lemma Equiv.zeroOn_zero (E : RGHilb A) : RCycle.Equiv (zeroOn E) (zero A) :=
  (((Equiv.zeroSummand (zero A) E).trans (.of_iso (RIso.sumComm _ _))).trans
    (.of_iso (RIso.sumZero _))).symm

/-- Vault `k_group_is_abelian_group`, item 3 (Real version): `x ⊕ (-x) ∼ (0, 0)`. -/
theorem sum_neg_equiv_zero : RCycle.Equiv (x.sum x.neg) (zero A) :=
  (Equiv.of_homFamily (H := (x.sum x.neg).E) x.toCycle.chiFamily x.isReal_chiFamily
    x.toCycle.chiFamily_zero x.toCycle.chiFamily_one (x.sum x.neg).isReal
    (fun _ => realConj_zero.symm)).trans (Equiv.zeroOn_zero _)

end RCycle

end IndexTheory.Real
