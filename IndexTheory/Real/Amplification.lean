/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.AsymptoticAlgebra
public import IndexTheory.Real.InteriorTensor
public import IndexTheory.Real.MaxGradedTensor
public import IndexTheory.KTheory.Amplification

@[expose] public section

/-!
# Real Hilbert-space tensors and Real amplification

Vault: `definitions/hilbert_space_tensor_maps.md`, `statements/compact_operator_amplification.md`
(Real versions).

* For a Real graded Hilbert space `H` (a Real graded Hilbert `ℂ`-module, `ℂ` with complex
  conjugation) and a Real module `F`, the scalar action `ℂ → 𝓛_B(F)` is Real, so `H ⊗ F` is Real
  by instance, with `τ(ξ ⊗ x) = τξ ⊗ τx`.
* `X ↦ X ⊗ 1` and `T ↦ 1 ⊗̂ T` are Real; hence `J_H^A`, `Q_H^F`, `ampLeft`, `ampRight` and
  `ampIncl` are Real.
* `amp H ρ` and `ampSusp H d` are Real for Real `ρ`, `d`: the conjugate `τ ∘ d_H ∘ τ` satisfies
  the defining formula of `d_H`, so it equals `d_H` by uniqueness (`ampSusp_unique`).
-/

open scoped ComplexConjugate BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

/-! ### Conjugating a graded homomorphism -/

section Conjugate

variable {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X] [RealStructure X]
  [NonUnitalCStarAlgebra Y] [Grading Y] [RealStructure Y]

/-- The conjugate `x ↦ τ(ψ(τ x))` of a graded ⋆-homomorphism. -/
def _root_.IndexTheory.HilbertModules.GradedHom.realConjugate (ψ : X →⋆ᵍ Y) : X →⋆ᵍ Y :=
  conjConj.comp ((mapGraded RealStructure.conjHom).comp ((mapGraded ψ).comp RealStructure.conjHom))

@[simp] lemma _root_.IndexTheory.HilbertModules.GradedHom.realConjugate_apply (ψ : X →⋆ᵍ Y)
    (x : X) : ψ.realConjugate x = realConj (ψ (realConj x)) := rfl

lemma _root_.IndexTheory.HilbertModules.GradedHom.isReal_of_realConjugate_eq {ψ : X →⋆ᵍ Y}
    (h : ψ.realConjugate = ψ) : ψ.IsReal := fun x => by
  conv_lhs => rw [← h]
  rw [GradedHom.realConjugate_apply, realConj_realConj]

end Conjugate

/-! ### Real Hilbert-space tensors -/

section HilbTensor

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

/-- The scalar action `λ ↦ λ · 1` is Real. -/
lemma isReal_scalarHom : (scalarHom B F).IsReal := fun z => by
  change (conj z) • (1 : 𝓛[B](F)) = realConj (z • (1 : 𝓛[B](F)))
  rw [realConj_smul, realConj_one_adjointable]

instance isRealHom_scalarHom : (scalarHom B F).IsRealHom := ⟨isReal_scalarHom⟩

example : RealHilbertModule B (H ⊗ᴴ[B] F) := inferInstance

@[simp] lemma realOp_hilbTensor_tmul (ξ : H) (x : F) :
    realOp (A := B) (HilbTensor.tmul B ξ x) =
      HilbTensor.tmul B (realOp (A := ℂ) ξ) (realOp (A := B) x) :=
  InteriorTensor.realOp_tmul (scalarHom B F) ξ x

lemma realOp_evenProj (ξ : H) :
    realOp (A := ℂ) (HilbTensor.evenProj H ξ) = HilbTensor.evenProj H (realOp (A := ℂ) ξ) := by
  rw [HilbTensor.evenProj_apply, HilbTensor.evenProj_apply, (realOp (A := ℂ)).map_smulₛₗ,
    map_add, RealHilbertModule.realOp_gradingOp]
  congr 1
  simpa using Complex.conj_ofReal 2

lemma realOp_oddProj (ξ : H) :
    realOp (A := ℂ) (HilbTensor.oddProj H ξ) = HilbTensor.oddProj H (realOp (A := ℂ) ξ) := by
  rw [HilbTensor.oddProj_apply, HilbTensor.oddProj_apply, (realOp (A := ℂ)).map_smulₛₗ,
    map_sub, RealHilbertModule.realOp_gradingOp]
  congr 1
  simpa using Complex.conj_ofReal 2

variable (H) in
/-- `τ(1 ⊗̂ T)τ = 1 ⊗̂ τTτ`. -/
lemma realConj_oneTensor (T : 𝓛[B](F)) :
    realConj (HilbTensor.oneTensor B H F T) = HilbTensor.oneTensor B H F (realConj T) :=
  HilbTensor.adjointable_ext_tmul B fun ξ x => by
    rw [realConj_adjointable_apply, realOp_hilbTensor_tmul, HilbTensor.oneTensor_tmul',
      HilbTensor.oneTensor_tmul', map_add, realOp_hilbTensor_tmul, realOp_hilbTensor_tmul,
      realOp_evenProj, realOp_oddProj, RealHilbertModule.realOp_realOp,
      ← realConj_adjointable_apply, ← realConj_adjointable_apply, realConj_grading]

variable (H F) in
lemma isReal_oneTensor : (HilbTensor.oneTensor B H F).IsReal := fun T =>
  (realConj_oneTensor H T).symm

variable (H F) in
lemma isReal_tensorOne : (HilbTensor.tensorOne B H F).IsReal :=
  InteriorTensor.isReal_tensorOneHom (scalarHom B F)

end HilbTensor

/-! ### Even and odd parts -/

section Parts

variable {X : Type*} [NonUnitalCStarAlgebra X] [Grading X] [RealStructure X]

lemma realConj_evenPart (x : X) :
    realConj (Grading.evenPart x) = Grading.evenPart (realConj x) := by
  rw [Grading.evenPart, Grading.evenPart, realConj_smul, realConj_add, realConj_grading]
  congr 1
  simpa using Complex.conj_ofReal 2⁻¹

lemma realConj_oddPart (x : X) :
    realConj (Grading.oddPart x) = Grading.oddPart (realConj x) := by
  rw [Grading.oddPart, Grading.oddPart, realConj_smul, realConj_sub, realConj_grading]
  congr 1
  simpa using Complex.conj_ofReal 2⁻¹

end Parts

/-! ### Real amplification -/

section Amplification

universe u

variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [TopologicalSpace.SeparableSpace H]
  [RealHilbertModule ℂ H]
variable {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

lemma isReal_compactsIncl {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G]
    [CStarModule Bᵐᵒᵖ G] [CompleteSpace G] [GradedHilbertModule B G] [RealHilbertModule B G] :
    (𝒦[B](G)).incl.IsReal := fun _ => rfl

variable (A) in
lemma isReal_ampJ : (ampJ H A).IsReal := fun z => Subtype.ext <|
  MaxGradedTensor.isReal_lift _ ((isReal_tensorOne (B := A) H A).comp isReal_compactsIncl)
    ((isReal_oneTensor (B := A) H A).comp isReal_leftMulHom) z

variable (B F) in
lemma isReal_ampQ : (ampQ H B F).IsReal := fun z => Subtype.ext <|
  MaxGradedTensor.isReal_lift _ ((isReal_tensorOne (B := B) H F).comp isReal_compactsIncl)
    ((isReal_oneTensor (B := B) H F).comp isReal_compactsIncl) z

variable (B F) in
lemma isReal_ampLeft : (ampLeft H B F).IsReal :=
  isReal_asymptoticConst.comp ((isReal_tensorOne (B := B) H F).comp isReal_compactsIncl)

variable (B F) in
lemma isReal_ampRight : (ampRight H B F).IsReal :=
  isReal_asymptoticMap ((isReal_oneTensor (B := B) H F).comp isReal_compactsIncl)

variable (B F) in
lemma isReal_ampIncl : (ampIncl H B F).IsReal := isReal_asymptoticMap isReal_compactsIncl

/-- `ρ_H` is Real for Real `ρ`: its conjugate satisfies the defining formula. -/
lemma isReal_amp {ρ : A →⋆ᵍ 𝔄 𝒦[B](F)} (hρ : ρ.IsReal) : (amp H ρ).IsReal :=
  GradedHom.isReal_of_realConjugate_eq <| amp_unique H ρ _ fun k a => by
    have hJ : realConj (ampJ H A (MaxGradedTensor.tmul k a)) =
        ampJ H A (MaxGradedTensor.tmul (realConj k) (realConj a)) := by
      exact (isReal_ampJ H A (MaxGradedTensor.tmul k a)).symm.trans
        (congrArg (ampJ H A) (MaxGradedTensor.realConj_tmul k a))
    rw [GradedHom.realConjugate_apply, isReal_ampIncl H B F, hJ, amp_ampJ_tmul, realConj_mul,
      ← isReal_ampLeft H B F (realConj k), ← isReal_ampRight H B F, ← hρ (realConj a),
      realConj_realConj, realConj_realConj]

/-- `d_H` is Real for Real `d`: its conjugate satisfies the defining formula. -/
lemma isReal_ampSusp {d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)} (hd : d.IsReal) :
    (ampSusp H d).IsReal :=
  GradedHom.isReal_of_realConjugate_eq <| ampSusp_unique H d _ fun f k a => by
    have hJ : realConj (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))) =
        MaxGradedTensor.tmul (realConj f)
          (ampJ H A (MaxGradedTensor.tmul (realConj k) (realConj a))) :=
      (MaxGradedTensor.realConj_tmul f _).trans
        (congrArg _ ((isReal_ampJ H A (MaxGradedTensor.tmul k a)).symm.trans
          (congrArg (ampJ H A) (MaxGradedTensor.realConj_tmul k a))))
    have hd₀ : ∀ (g : 𝒮), realConj (d (MaxGradedTensor.tmul (realConj g) (realConj a))) =
        d (MaxGradedTensor.tmul g a) := fun g =>
      (congrArg realConj ((congrArg d (MaxGradedTensor.realConj_tmul g a).symm).trans
        (hd _))).trans (realConj_realConj _)
    have hl : ∀ x : 𝒦[ℂ](H), realConj (ampLeft H B F x) = ampLeft H B F (realConj x) :=
      fun x => (isReal_ampLeft H B F x).symm
    have hr : ∀ x : 𝔄 𝒦[B](F), realConj (ampRight H B F x) = ampRight H B F (realConj x) :=
      fun x => (isReal_ampRight H B F x).symm
    rw [GradedHom.realConjugate_apply, isReal_ampIncl H B F]
    -- (`rw [hJ]` is slow: keyed matching unfolds the tensor instances)
    refine (congrArg (fun y => realConj (ampIncl H B F (ampSusp H d y))) hJ).trans ?_
    rw [ampSusp_tmul_J, realConj_add,
      realConj_mul, realConj_mul, hl, hl, hr, hr, realConj_evenPart, realConj_oddPart,
      realConj_realConj, ← realConj_grading, hd₀, hd₀]

end Amplification

end IndexTheory.Real
