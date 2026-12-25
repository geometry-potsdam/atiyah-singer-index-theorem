/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Exterior
public import IndexTheory.Real.Amplification
public import IndexTheory.Real.Suspension
public import IndexTheory.Real.InteriorTensorMaps
public import IndexTheory.Real.EssentialEmbedding

@[expose] public section

/-!
# Real Clifford commutants and Clifford coefficient algebras (values)

Vault: `definitions/clifford_coefficient_algebra.md`,
`definitions/clifford_coefficient_homomorphisms.md`
(Real versions; `content/bott_periodicity_guide.md`: the coefficients have real form `Cl_{n,0}`).

* The graded commutant of a `τ`-stable set is Real-invariant; so are intersections with
  Real-invariant ideals. Since `ĉ(v) ⊗ 1` is Real, `cliffCommutant A F m`, `cliffCompactsGen A F m`
  (in particular `𝒦^H_{m,A}` and `D_{m,A}`) are Real graded C⋆-algebras by instance.
* `Λ(g) ⊗ 1`, conjugation by a Real unitary, `ρ_g`, `Λ_0 ⊗ F ≅ F` and `ε_A` are Real.
* A twisted isometry commuting with the conjugations has Real pushforward isometry and Real
  transport of compacts; hence `id ⊗ ψ` (`coeffCompacts`, `cliffCoeffHom`) is Real for Real `ψ`.
-/

open scoped ComplexConjugate RightActions ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Real

open HilbertModules Conj IndexTheory.Bott

/-! ### Graded commutants -/

section Commutant

variable {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] [RealStructure L]

lemma _root_.IndexTheory.GradedCommutesWith.realConj {T s : L} (h : GradedCommutesWith T s) :
    GradedCommutesWith (realConj T) (realConj s) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← realConj_evenPart, ← realConj_mul, h0, realConj_mul]
  · rw [← realConj_oddPart, ← realConj_mul, h1, realConj_mul, realConj_grading]

lemma realInvariant_gradedCommutant {S : Set L} (hhom : ∀ s ∈ S, IsEven s ∨ IsOdd s)
    (hstar : ∀ s ∈ S, star s ∈ S ∨ -star s ∈ S) (hS : ∀ s ∈ S, realConj s ∈ S) :
    (GradedSubalgebra.gradedCommutant S hhom hstar).RealInvariant :=
  ⟨fun {T} hT s hs => by
    have := (hT _ (hS s hs)).realConj
    rwa [realConj_realConj] at this⟩

instance realInvariant_infIdeal (B : GradedSubalgebra L) [B.RealInvariant] (J : ClosedStarIdeal L)
    [J.GradingInvariant] [J.RealInvariant] : (B.infIdeal J).RealInvariant :=
  ⟨fun hT => ⟨GradedSubalgebra.RealInvariant.realConj_mem hT.1,
    ClosedStarIdeal.RealInvariant.realConj_mem hT.2⟩⟩

end Commutant

/-! ### Conjugation by Real unitaries -/

section Conj

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E'] [RealHilbertModule A E']

/-- Conjugation `T ↦ U T U⁻¹` by a Real even unitary is Real. -/
lemma isReal_unitaryConj {U : EvenUnitary A E E'} (hU : U.IsReal) : U.conj.IsReal := fun T =>
  Adjointable.ext fun y => by
    rw [EvenUnitary.conj_apply, realConj_adjointable_apply, realConj_adjointable_apply,
      EvenUnitary.conj_apply, ← hU, ← hU.symm]

end Conj

/-! ### Clifford commutants -/

section Clifford

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F] [RealHilbertModule A F]
variable {m : ℕ}

open Analysis.Exterior (V)

/-- `ĉ(v) ⊗ 1` is Real. -/
lemma realConj_cliffTensor (v : V m) : realConj (cliffTensor A F m v) = cliffTensor A F m v := by
  rw [cliffTensor, ← isReal_tensorOne (B := A) (ExtH m) F, Bott.realConj_cliffOp]

variable (m)

instance realInvariant_cliffCommutant : (cliffCommutant A F m).RealInvariant :=
  realInvariant_gradedCommutant _ _ fun _ ⟨v, hv⟩ => ⟨v, by rw [← hv, realConj_cliffTensor]⟩

instance realInvariant_cliffCompactsGen : (cliffCompactsGen A F m).RealInvariant :=
  realInvariant_infIdeal _ _

example : RealStructure (cliffCoeff A m).Carrier := inferInstance

variable {A F m}

/-- `Λ(g) ⊗ 1` is Real. -/
lemma isReal_extTensor (g : V m ≃ₗᵢ[ℝ] V m) : (extTensor A F g).IsReal :=
  InteriorTensor.isReal_unitaryTensor (scalarHom A F) (Bott.isReal_extUnitary g)

/-- `ρ_g` is Real. -/
lemma isReal_cliffRho (g : V m ≃ₗᵢ[ℝ] V m) : (cliffRho A F g).IsReal := fun _ =>
  GradedSubalgebra.incl_injective (isReal_unitaryConj (isReal_extTensor g) _)

/-- The point evaluation `Λ_0 → ℂ` commutes with the conjugations. -/
lemma extEv0_realOp (ξ : ExtH 0) : extEv0 (realOp (A := ℂ) ξ) = conj (extEv0 ξ) := rfl

variable (A F) in
/-- `Λ_0 ⊗ F ≅ F` is Real. -/
lemma isReal_pointUnitary : (pointUnitary A F).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom A F) (pointUnitary A F).toLinearMap
    (pointUnitary A F).toIsometry.continuous fun ξ x => by
      change pointUnitary A F (HilbTensor.tmul A _ _) =
        realOp (A := A) (pointUnitary A F (HilbTensor.tmul A ξ x))
      rw [pointUnitary_tmul, pointUnitary_tmul, extEv0_realOp, (realOp (A := A)).map_smulₛₗ]

variable (A) in
/-- `ε_A : A → D_{0,A}` is Real. -/
lemma isReal_pointHom : (pointHom A).IsReal := fun a =>
  GradedSubalgebra.incl_injective <| by
    change (pointUnitary A A).symm.conj (leftMul (realConj a)) =
      realConj ((pointUnitary A A).symm.conj (leftMul a))
    rw [← isReal_unitaryConj (isReal_pointUnitary A A).symm]
    exact congrArg _ (isReal_leftMulHom a)

end Clifford

/-! ### Twisted isometries and `id ⊗ ψ` -/

section Twisted

variable {A A' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A']
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E'] [RealHilbertModule A' E']
variable {ψ : A →⋆ᵍ A'} [ψ.IsRealHom]

/-- A twisted isometry is **Real** if it commutes with the conjugations. -/
def _root_.IndexTheory.HilbertModules.TwistedIsometry.IsReal (τ : TwistedIsometry E E' ψ) : Prop :=
  ∀ x, τ (realOp (A := A) x) = realOp (A := A') (τ x)

lemma isReal_twistedPush {τ : TwistedIsometry E E' ψ} (hτ : τ.IsReal) : τ.push.IsReal :=
  InteriorTensor.realOp_comm_of_tmul (leftMulHom.comp ψ) τ.push.toLinearMap τ.push.continuous
    fun x c => by
      change τ.push (InteriorTensor.tmul _ _ _) =
        realOp (A := A') (τ.push (InteriorTensor.tmul _ _ _))
      rw [TwistedIsometry.push_tmul, TwistedIsometry.push_tmul, hτ,
        RealHilbertModule.realOp_smul_op, realOp_self]

lemma isReal_twistedCompacts {τ : TwistedIsometry E E' ψ} (hτ : τ.IsReal) :
    τ.compacts.IsReal :=
  (isReal_embCompacts (isReal_twistedPush hτ)).comp
    (isReal_pushforwardHom ψ GradedHom.isReal_id)

section Coeff

variable (ψ)
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]

/-- `ξ ⊗ a ↦ ξ ⊗ ψ(a)` is Real for Real `ψ`. -/
lemma isReal_coeffTwisted : (coeffTwisted ψ H).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom A A) (coeffMap ψ H).toLinearMap
    (coeffMap ψ H).continuous fun ξ a => by
      change coeffMap ψ H (HilbTensor.tmul A _ _) =
        realOp (A := A') (coeffMap ψ H (HilbTensor.tmul A ξ a))
      rw [coeffMap_tmul, coeffMap_tmul, realOp_hilbTensor_tmul, realOp_self,
        (GradedHom.IsRealHom.out : ψ.IsReal) a, realOp_self]

lemma isReal_coeffCompacts : (coeffCompacts ψ H).IsReal :=
  isReal_twistedCompacts (isReal_coeffTwisted ψ H)

end Coeff

variable (ψ) in
/-- `id ⊗ ψ : D_{m,A} → D_{m,A'}` is Real for Real `ψ`. -/
lemma isReal_cliffCoeffHom (m : ℕ) : (cliffCoeffHom ψ m).IsReal := fun T =>
  GradedSubalgebra.incl_injective (by
    change ((coeffCompacts ψ (ExtH m) ⟨_, (realConj T).2.2⟩ : 𝒦[A'](ExtH m ⊗ᴴ[A'] A')) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] A')) =
      realConj ((coeffCompacts ψ (ExtH m) ⟨_, T.2.2⟩ : 𝒦[A'](ExtH m ⊗ᴴ[A'] A')) :
        𝓛[A'](ExtH m ⊗ᴴ[A'] A'))
    exact congrArg Subtype.val (isReal_coeffCompacts ψ (ExtH m) ⟨_, T.2.2⟩))

end Twisted

end IndexTheory.Real
