/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.CliffordBridge
public import IndexTheory.Real.AsymptoticMorphism

@[expose] public section

/-!
# Real Hilbert-space cycles and Real Clifford families

Vault: `statements/invariants_of_hilbert_space_cycles.md`, `definitions/clifford_family_class.md`,
`statements/clifford_family_class_properties.md` (Real versions).

* `RCycle.hilb H hΦ = [H ⊗ B, Φ]` for a Real separable graded Hilbert space `H`;
  `KR.mk_zeroOn`, `KR_mk_sumUnitary`.
* `rhilbCycle_descent`: an assignment on Real homomorphisms `Φ : 𝒮 → 𝒦_B(H ⊗ B)`, invariant under
  Real unitaries of `H` and Real homotopies, additive and vanishing on `0`, descends uniquely to
  `KR(B)`. The proof is the plain one (`hilbCycle_descent`) with Real choices.
-/

open scoped ZeroAtInfty ComplexOrder RightActions

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V)

lemma isReal_zeroHom {X Y : Type*} [NonUnitalCStarAlgebra X] [Grading X] [RealStructure X]
    [NonUnitalCStarAlgebra Y] [Grading Y] [RealStructure Y] : (0 : X →⋆ᵍ Y).IsReal :=
  fun _ => realConj_zero.symm

section HilbCycles

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]

/-- The Real cycle `[H ⊗ B, Φ]` of a Real Hilbert space `H`. -/
abbrev RCycle.hilb (H : RGHilb ℂ) {Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)} (hΦ : Φ.IsReal) : RCycle B :=
  ⟨RGHilb.of (H ⊗ᴴ[B] B), Φ, hΦ⟩

lemma KR.mk_zeroOn (E : RGHilb B) : KR.mk (RCycle.zeroOn E) = 0 := by
  have h := KR.mk_eq_mk.2 (RCycle.Equiv.zeroSummand (RCycle.zero B) E)
  rw [← KR.mk_add_mk, KR.mk_zero] at h
  exact (add_eq_left.1 h.symm).trans rfl |>.symm ▸ rfl

/-- `Ψ = U₃⁻¹ (Φ ⊕ Φ') U₃` on `(H ⊕ H') ⊗ B` has class `[H ⊗ B, Φ] + [H' ⊗ B, Φ']`. -/
lemma KR_mk_sumUnitary {H H' : RGHilb ℂ} {Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)} (hΦ : Φ.IsReal)
    {Φ' : 𝒮 →⋆ᵍ 𝒦[B](H' ⊗ᴴ[B] B)} (hΦ' : Φ'.IsReal)
    {Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum H' : RGHilb ℂ) ⊗ᴴ[B] B)} (hΨ : Ψ.IsReal)
    (h : ∀ f, Ψ f = (InteriorTensor.sumUnitary (E := H) (E' := H')
      (scalarHom B B)).symm.toIsometry.embCompacts
        ⟨((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
          ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B)),
          Adjointable.blockDiag_mem_compacts (Φ f).2 (Φ' f).2⟩) :
    KR.mk (RCycle.hilb (H.sum H') hΨ) = KR.mk (RCycle.hilb H hΦ) + KR.mk (RCycle.hilb H' hΦ') := by
  refine (KR.mk_eq_mk.2 (.of_iso ⟨⟨InteriorTensor.sumUnitary (scalarHom B B), fun f e => ?_⟩,
    InteriorTensor.isReal_sumUnitary (scalarHom B B)⟩)).trans (KR.mk_add_mk _ _).symm
  change ((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
      ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B))
      (InteriorTensor.sumUnitary (scalarHom B B) e) =
    InteriorTensor.sumUnitary (scalarHom B B)
      (((Ψ f : 𝒦[B]((H.sum H' : RGHilb ℂ) ⊗ᴴ[B] B)) :
        𝓛[B]((H.sum H' : RGHilb ℂ) ⊗ᴴ[B] B)) e)
  rw [h, EvenIsometry.embCompacts_unitary_apply, EvenUnitary.apply_symm_apply,
    evenUnitary_symm_symm_apply]

/-- A Real separable graded Hilbert space `H` admits a Real even unitary `H ⊕ ℓ̂² ≅ ℓ̂²`. -/
lemma exists_isReal_sum_stdHilb_unitary (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
    [TopologicalSpace.SeparableSpace H] [RealHilbertModule ℂ H] :
    ∃ u : EvenUnitary ℂ (H ⊕[ℂ] StdHilb) StdHilb, u.IsReal := by
  have hone : ∀ x : H, x <• (1 : ℂ) = x := fun x =>
    hinner_ext (A := ℂ) fun z => by rw [hinner_smul_op_right, mul_one]
  have hcg : CountablyGenerated ℂ H := by
    refine ⟨TopologicalSpace.denseSeq H, (TopologicalSpace.denseRange_denseSeq H).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨(n, 1), hone _⟩
  exact exists_isReal_stabilization (StandardModule.coordinates ℂ)
    StandardModule.isReal_coordinates hcg.inMultiplier

lemma isReal_unitaryTensorConj {H H' : RGHilb ℂ} {w : EvenUnitary ℂ H H'} (hw : w.IsReal)
    {Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)} (hΦ : Φ.IsReal) :
    ((InteriorTensor.unitaryTensor (scalarHom B B) w).toIsometry.embCompacts.comp Φ).IsReal :=
  (isReal_embCompacts (InteriorTensor.isReal_unitaryTensor (scalarHom B B) hw).toIsometry).comp hΦ

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- **Real descent for Hilbert-space cycles** (Real version of `hilbCycle_descent`). -/
theorem rhilbCycle_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)), Φ.IsReal → Z)
    (h1 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H') (hw : w.IsReal)
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) (hΦ : Φ.IsReal),
      J H' ((InteriorTensor.unitaryTensor (scalarHom B B) w).toIsometry.embCompacts.comp Φ)
        (isReal_unitaryTensorConj (H := H) (H' := H') hw hΦ) = J H Φ hΦ)
    (h2 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : unitInterval → 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)), (∀ f, Continuous fun s => Φ s f) →
        ∀ hr : ∀ s, (Φ s).IsReal, J H (Φ 0) (hr 0) = J H (Φ 1) (hr 1))
    (h3 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) (hΦ : Φ.IsReal) (Φ' : 𝒮 →⋆ᵍ 𝒦[B](H' ⊗ᴴ[B] B))
      (hΦ' : Φ'.IsReal) (Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum H' : RGHilb ℂ) ⊗ᴴ[B] B)) (hΨ : Ψ.IsReal),
      (∀ f, Ψ f = (InteriorTensor.sumUnitary (E := H) (E' := H')
        (scalarHom B B)).symm.toIsometry.embCompacts
          ⟨((Φ f : 𝒦[B](H ⊗ᴴ[B] B)) : 𝓛[B](H ⊗ᴴ[B] B)).blockDiag
            ((Φ' f : 𝒦[B](H' ⊗ᴴ[B] B)) : 𝓛[B](H' ⊗ᴴ[B] B)),
            Adjointable.blockDiag_mem_compacts (Φ f).2 (Φ' f).2⟩) →
        J (H.sum H') Ψ hΨ = J H Φ hΦ + J H' Φ' hΦ')
    (h0 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 isReal_zeroHom = 0) :
    ∃! Jbar : KR B →+ Z, ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) (hΦ : Φ.IsReal),
        Jbar (KR.mk (RCycle.hilb H hΦ)) = J H Φ hΦ := by
  have hJ : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      {Φ Φ' : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)} (_ : Φ = Φ') (hΦ : Φ.IsReal) (hΦ' : Φ'.IsReal),
      J H Φ hΦ = J H Φ' hΦ' := by
    intro H _ Φ Φ' h hΦ hΦ'; subst h; rfl
  obtain ⟨U, hU⟩ := exists_isReal_stdHilbTensorUnitary B
  let S : RGHilb ℂ := RGHilb.of StdHilb
  obtain ⟨w, hw⟩ := exists_isReal_stabilization_standard (A := ℂ)
  let R : (φ : StandardHom B) → φ.IsReal → Z := fun φ hφ =>
    J S (U.symm.toIsometry.embCompacts.comp φ) (isReal_stdTransport hU hφ)
  have hR : ∀ φ φ' hφ hφ', RStandardEquiv φ φ' → R φ hφ = R φ' hφ' := by
    rintro _ _ hφ hφ' ⟨χ, hr, rfl, rfl⟩
    exact h2 S (fun s => U.symm.toIsometry.embCompacts.comp (χ.toFun s)) (fun f =>
      (gradedHom_continuous U.symm.toIsometry.embCompacts).comp
        (continuous_induced_rng.2 (χ.continuous_apply f)))
      (fun s => isReal_stdTransport hU (hr s))
  have hSS : TopologicalSpace.SeparableSpace (S.sum S) :=
    w.symm.surjective.denseRange.separableSpace w.symm.continuous_coe
  have hS : TopologicalSpace.SeparableSpace S := StdHilb.instSeparableSpace
  have hadd : ∀ (φ φ' : StandardHom B) (hφ : φ.IsReal) (hφ' : φ'.IsReal),
      R _ (isReal_conjSum (isReal_stdSumUnitary hU hw) hφ hφ') = R φ hφ + R φ' hφ' := by
    intro φ φ' hφ hφ'
    let Ψ : 𝒮 →⋆ᵍ 𝒦[B]((S.sum S : RGHilb ℂ) ⊗ᴴ[B] B) :=
      (InteriorTensor.sumUnitary (E := S) (E' := S)
        (scalarHom B B)).symm.toIsometry.embCompacts.comp
        ((U.symm.toIsometry.embCompacts.comp φ).directSum (U.symm.toIsometry.embCompacts.comp φ'))
    have hΨ : Ψ.IsReal :=
      (isReal_embCompacts (InteriorTensor.isReal_sumUnitary (scalarHom B B)).symm.toIsometry).comp
        (isReal_directSum (isReal_stdTransport hU hφ) (isReal_stdTransport hU hφ'))
    have hc : ∀ X Y : 𝓛[B](StandardModule B),
        U.symm.conj ((stdSumUnitary U w).conj (X.blockDiag Y)) =
          (InteriorTensor.unitaryTensor (scalarHom B B) w).conj
            ((InteriorTensor.sumUnitary (E := StdHilb) (E' := StdHilb) (scalarHom B B)).symm.conj
              ((U.symm.conj X).blockDiag (U.symm.conj Y))) := fun X Y => by
      rw [stdSumUnitary, EvenUnitary.conj_trans, EvenUnitary.conj_trans,
        EvenUnitary.conj_symm_conj, tensorSumUnitary, EvenUnitary.conj_trans,
        sumMap_conj_blockDiag]
    have e : U.symm.toIsometry.embCompacts.comp
        ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')) =
        (InteriorTensor.unitaryTensor (scalarHom B B) w).toIsometry.embCompacts.comp Ψ :=
      GradedHom.ext fun f => Subtype.ext <|
        ((EvenUnitary.embCompacts_toIsometry _ _).trans
          ((congrArg U.symm.conj (EvenUnitary.embCompacts_toIsometry _ _)).trans
            (hc _ _))).trans
        ((EvenUnitary.embCompacts_toIsometry _ _).trans
          (congrArg (InteriorTensor.unitaryTensor (scalarHom B B) w).conj
            ((EvenUnitary.embCompacts_toIsometry _ _).trans
              (congrArg (InteriorTensor.sumUnitary (E := StdHilb) (E' := StdHilb)
                (scalarHom B B)).symm.conj
                (congrArg₂ Adjointable.blockDiag
                  (EvenUnitary.embCompacts_toIsometry _ _)
                  (EvenUnitary.embCompacts_toIsometry _ _)))))).symm
    have q2 := @h1 (S.sum S) S hSS hS w hw Ψ hΨ
    have q3 := @h3 S S hS hS hSS (U.symm.toIsometry.embCompacts.comp φ)
      (isReal_stdTransport hU hφ) (U.symm.toIsometry.embCompacts.comp φ')
      (isReal_stdTransport hU hφ') Ψ hΨ fun _ => rfl
    exact (hJ S e _ _).trans (q2.trans q3)
  have hform : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] B)) (hΦ : Φ.IsReal),
        KR.liftStandardHom R hR (isReal_stdSumUnitary hU hw) hadd
          (KR.mk (RCycle.hilb H hΦ)) = J H Φ hΦ := by
    intro H _ Φ hΦ
    obtain ⟨u, hu⟩ := exists_isReal_sum_stdHilb_unitary H
    have hHS : TopologicalSpace.SeparableSpace (H.sum S) :=
      u.symm.surjective.denseRange.separableSpace u.symm.continuous_coe
    let Ψ : 𝒮 →⋆ᵍ 𝒦[B]((H.sum S : RGHilb ℂ) ⊗ᴴ[B] B) :=
      (InteriorTensor.sumUnitary (E := H) (E' := S)
        (scalarHom B B)).symm.toIsometry.embCompacts.comp
        (Φ.directSum (0 : 𝒮 →⋆ᵍ 𝒦[B](StdHilb ⊗ᴴ[B] B)))
    have hΨr : Ψ.IsReal :=
      (isReal_embCompacts (InteriorTensor.isReal_sumUnitary (scalarHom B B)).symm.toIsometry).comp
        (isReal_directSum hΦ isReal_zeroHom)
    have hΨ : J (H.sum S) Ψ hΨr = J H Φ hΦ := by
      rw [@h3 H S _ hS hHS Φ hΦ 0 isReal_zeroHom Ψ hΨr fun _ => rfl, @h0 S hS, add_zero]
    have hK : KR.mk (RCycle.hilb H hΦ) = KR.mk (RCycle.hilb (H.sum S) hΨr) := by
      rw [KR_mk_sumUnitary hΦ (isReal_zeroHom (X := 𝒮) (Y := 𝒦[B](StdHilb ⊗ᴴ[B] B))) hΨr
        fun _ => rfl]
      exact (add_eq_left.2 (KR.mk_zeroOn (RGHilb.of (StdHilb ⊗ᴴ[B] B)))).symm
    set j := U.toIsometry.comp (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry
    have hj : j.IsReal := hU.toIsometry.comp
      (InteriorTensor.isReal_unitaryTensor (scalarHom B B) hu).toIsometry
    have hm : KR.mk (RCycle.hilb (H.sum S) hΨr) =
        KR.mk (RCycle.standard ((isReal_embCompacts hj).comp hΨr)) :=
      KR.mk_eq_mk.2 ((RCycle.EssEmb.refl _).equiv ⟨j, hj, fun _ => rfl⟩)
    have e : U.symm.toIsometry.comp j =
        (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry :=
      EvenIsometry.ext fun x => U.symm_apply_apply _
    have ht : U.symm.toIsometry.embCompacts.comp (j.embCompacts.comp Ψ) =
        (InteriorTensor.unitaryTensor (scalarHom B B) u).toIsometry.embCompacts.comp Ψ :=
      GradedHom.ext fun f =>
        (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry j) (Ψ f)).symm.trans
          (congrArg (fun k : EvenIsometry B _ (StdHilb ⊗ᴴ[B] B) => k.embCompacts (Ψ f)) e)
    rw [hK, hm, KR.liftStandardHom_mk_standard]
    exact (hJ S ht _ _).trans ((@h1 (H.sum S) S hHS hS u hu Ψ hΨr).trans hΨ)
  refine ⟨KR.liftStandardHom R hR (isReal_stdSumUnitary hU hw) hadd, hform, fun κ hκ => ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  exact (hκ S Φ hΦ).trans (hform S Φ hΦ).symm

end HilbCycles

/-! ### Real Clifford families and their classes -/

section Class

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] {l : ℕ}

/-- The class `[Θ]_l = [H ⊗ (𝒞_l ⊗̂ A), Θ_H⁻¹ ∘ Θ] ∈ KR(𝒞_l ⊗̂ A)` of a Real `l`-family `Θ` on a
Real separable graded Hilbert space `H`. -/
def rcliffFamilyClass (H : RGHilb ℂ) {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    KR (cliffCoeffAlg A l) :=
  KR.mk (RCycle.hilb H ((isReal_cliffBridgeInv H A l).comp hΘ))

lemma forget_rcliffFamilyClass (H : RGHilb ℂ) {Θ : CliffFamily H.toGHilb A l}
    (hΘ : Θ.IsReal) : KR.forget (rcliffFamilyClass H hΘ) = cliffFamilyClass Θ := rfl

/-- `[Θ_H ∘ Φ]_l = [H ⊗ B, Φ]`. -/
theorem rcliffFamilyClass_cliffBridge_comp (H : RGHilb ℂ)
    {Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A l](H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)}
    (hΦ : Φ.IsReal) :
    rcliffFamilyClass H ((isReal_cliffBridge H A l).comp hΦ) = KR.mk (RCycle.hilb H hΦ) :=
  congrArg KR.mk (RCycle.mk_congr (GradedHom.ext fun f => cliffBridgeInv_cliffBridge (Φ f)) _ _)

set_option maxHeartbeats 2000000 in
-- the unification of the transported Real cycles unfolds the tensor carriers
/-- Real item 1: `[Ad(1 ⊗ (w ⊗ 1)) ∘ Θ]_l = [Θ]_l` for a Real even unitary `w`. -/
theorem rcliffFamilyClass_conj {H H' : RGHilb ℂ} {w : EvenUnitary ℂ H H'} (hw : w.IsReal)
    {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal)
    (hΘ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Θ).IsReal) :
    rcliffFamilyClass H' hΘ' = rcliffFamilyClass H hΘ := by
  set U := InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l)) w
  have key : ∀ f, cliffFamilyCycleHom H'.toGHilb A l (cliffFamilyConj w Θ) f =
      U.toIsometry.embCompacts (cliffFamilyCycleHom H.toGHilb A l Θ f) := fun f =>
    (cliffBridge_bijective H'.toGHilb A l).1 (ZeroAtInftyContinuousMap.ext fun x =>
      (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (cliffFamilyConj w Θ f)) x).trans
        ((congrArg (cliffConjHom A (InteriorTensor.unitaryTensor (scalarHom A A) w) l)
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ f)) x)).symm.trans
          (cliffBridge_unitaryTensor w _ x).symm))
  refine (KR.mk_eq_mk.2 (.of_iso ⟨⟨U, fun f e => ?_⟩,
    InteriorTensor.isReal_unitaryTensor _ hw⟩)).symm
  exact (congrArg (fun K : 𝒦[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l) =>
    (K : 𝓛[cliffCoeffAlg A l](H' ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)) (U e)) (key f)).trans
    (EvenIsometry.embCompacts_apply U.toIsometry _ e)

/-- Real item 2: `[Θ_0]_l = [Θ_1]_l` for a norm-continuous path of Real families. -/
theorem rcliffFamilyClass_eq_of_homotopy (H : RGHilb ℂ)
    (Θ : unitInterval → CliffFamily H.toGHilb A l) (hΘ : ∀ f, Continuous fun s => Θ s f)
    (hr : ∀ s, (Θ s).IsReal) : rcliffFamilyClass H (hr 0) = rcliffFamilyClass H (hr 1) :=
  KR.mk_eq_mk.2 (RCycle.Equiv.of_homFamily
    (H := RGHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l))
    ⟨fun s => cliffFamilyCycleHom H.toGHilb A l (Θ s), fun f =>
      continuous_subtype_val.comp
        ((gradedHom_continuous (cliffBridgeInv H.toGHilb A l)).comp (hΘ f))⟩
    (fun s => (isReal_cliffBridgeInv H A l).comp (hr s)) rfl rfl _ _)

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- Real item 3: `[Θ ⊕ Θ']_l = [Θ]_l + [Θ']_l`. -/
theorem rcliffFamilyClass_sum {H H' : RGHilb ℂ} {Θ : CliffFamily H.toGHilb A l}
    (hΘ : Θ.IsReal) {Θ' : CliffFamily H'.toGHilb A l} (hΘ' : Θ'.IsReal)
    (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ').IsReal) :
    rcliffFamilyClass (H.sum H') hs = rcliffFamilyClass H hΘ + rcliffFamilyClass H' hΘ' :=
  KR_mk_sumUnitary _ _ _ fun f =>
    (cliffBridge_bijective (H.toGHilb.sum H'.toGHilb) A l).1 (ZeroAtInftyContinuousMap.ext fun x =>
      (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (cliffFamilySum Θ Θ' f)) x).trans
        ((congrArg₂ (fun a b => cliffSumHom H.toGHilb H'.toGHilb A l (a, b))
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ f)) x).symm
          (DFunLike.congr_fun (cliffBridge_cliffBridgeInv (Θ' f)) x).symm).trans
          (cliffBridge_blockDiag _ _ x).symm))

/-- Real item 3: `[0]_l = 0`. -/
theorem rcliffFamilyClass_zero (H : RGHilb ℂ) :
    rcliffFamilyClass H
      (isReal_zeroHom (X := 𝒮) (Y := C₀(V l, (cliffCompacts H.toGHilb A l).Carrier))) = 0 :=
  (congrArg KR.mk (RCycle.mk_congr (GradedHom.ext fun _ => map_zero (cliffBridgeInv H.toGHilb A l))
    _ (fun _ => realConj_zero.symm))).trans
    (KR.mk_zeroOn (RGHilb.of (H ⊗ᴴ[cliffCoeffAlg A l] cliffCoeffAlg A l)))

variable (A l) in
/-- Real item 4 (surjectivity): every element of `KR(𝒞_l ⊗̂ A)` is `[Θ]_l` for a Real `l`-family
on `ℓ̂²`. -/
theorem rcliffFamilyClass_surjective (x : KR (cliffCoeffAlg A l)) :
    ∃ (Θ : CliffFamily (GHilb.of StdHilb) A l) (hΘ : Θ.IsReal),
      rcliffFamilyClass (RGHilb.of StdHilb) hΘ = x := by
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  exact ⟨_, (isReal_cliffBridge (RGHilb.of StdHilb) A l).comp hΦ,
    rcliffFamilyClass_cliffBridge_comp (RGHilb.of StdHilb) hΦ⟩

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- Real item 5 (descent): an assignment `J` on Real `l`-families, invariant under Real unitaries
and Real homotopies, additive for direct sums and vanishing on `0`, descends to a unique group
homomorphism `KR(𝒞_l ⊗̂ A) → Z` with `J̄[Θ]_l = J(Θ)`. -/
theorem rcliffFamilyClass_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H.toGHilb A l), Θ.IsReal → Z)
    (h1 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H') (_ : w.IsReal)
      (Θ : CliffFamily H.toGHilb A l) (hΘ : Θ.IsReal)
      (hΘ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Θ).IsReal),
      J H' _ hΘ' = J H Θ hΘ)
    (h2 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : unitInterval → CliffFamily H.toGHilb A l), (∀ f, Continuous fun s => Θ s f) →
        ∀ hr : ∀ s, (Θ s).IsReal, J H (Θ 0) (hr 0) = J H (Θ 1) (hr 1))
    (h3 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Θ : CliffFamily H.toGHilb A l) (hΘ : Θ.IsReal) (Θ' : CliffFamily H'.toGHilb A l)
      (hΘ' : Θ'.IsReal)
      (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ').IsReal),
      J (H.sum H') _ hs = J H Θ hΘ + J H' Θ' hΘ')
    (h0 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 isReal_zeroHom = 0) :
    ∃! Jbar : KR (cliffCoeffAlg A l) →+ Z, ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H.toGHilb A l) (hΘ : Θ.IsReal),
        Jbar (rcliffFamilyClass H hΘ) = J H Θ hΘ := by
  have hJ : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      {Θ Θ' : CliffFamily H.toGHilb A l} (_ : Θ = Θ') (hΘ : Θ.IsReal) (hΘ' : Θ'.IsReal),
      J H Θ hΘ = J H Θ' hΘ' := by
    intro H _ Θ Θ' h hΘ hΘ'; subst h; rfl
  obtain ⟨Jbar, hJbar, huniq⟩ := rhilbCycle_descent (B := cliffCoeffAlg A l)
    (fun H _ Φ hΦ => J H ((cliffBridge H.toGHilb A l).comp Φ)
      ((isReal_cliffBridge H A l).comp hΦ))
    (fun H H' _ _ w hw Φ hΦ => by
      have e : (cliffBridge H'.toGHilb A l).comp
          ((InteriorTensor.unitaryTensor (scalarHom (cliffCoeffAlg A l) (cliffCoeffAlg A l))
            w).toIsometry.embCompacts.comp Φ) =
          cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w
            ((cliffBridge H.toGHilb A l).comp Φ) :=
        GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
          cliffBridge_unitaryTensor w (Φ f) x
      have hc : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w
          ((cliffBridge H.toGHilb A l).comp Φ)).IsReal :=
        e ▸ (isReal_cliffBridge H' A l).comp (isReal_unitaryTensorConj hw hΦ)
      exact (hJ H' e _ hc).trans (h1 H H' w hw _ _ hc))
    (fun H _ Φ hΦ hr => h2 H (fun s => (cliffBridge H.toGHilb A l).comp (Φ s))
      (fun f => (gradedHom_continuous (cliffBridge H.toGHilb A l)).comp (hΦ f))
      (fun s => (isReal_cliffBridge H A l).comp (hr s)))
    (fun H H' _ _ _ Φ hΦ Φ' hΦ' Ψ hΨ hΨe => by
      have e : (cliffBridge (H.toGHilb.sum H'.toGHilb) A l).comp Ψ =
          cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb)
            ((cliffBridge H.toGHilb A l).comp Φ) ((cliffBridge H'.toGHilb A l).comp Φ') :=
        GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
          (congrArg (fun T => cliffBridge (H.toGHilb.sum H'.toGHilb) A l T x) (hΨe f)).trans
            (cliffBridge_blockDiag (Φ f) (Φ' f) x)
      have hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb)
          ((cliffBridge H.toGHilb A l).comp Φ) ((cliffBridge H'.toGHilb A l).comp Φ')).IsReal :=
        e ▸ (isReal_cliffBridge (H.sum H') A l).comp hΨ
      exact (hJ (H.sum H') e _ hs).trans (h3 H H' _ _ _ _ hs))
    (fun H _ => (hJ H (GradedHom.ext fun _ => map_zero (cliffBridge H.toGHilb A l)) _
      isReal_zeroHom).trans (h0 H))
  refine ⟨Jbar, fun H _ Θ hΘ => (hJbar H _ _).trans
    (hJ H (GradedHom.ext fun f => cliffBridge_cliffBridgeInv (Θ f)) _ hΘ),
    fun κ hκ => huniq κ fun H _ Φ hΦ => ?_⟩
  exact (congrArg κ (rcliffFamilyClass_cliffBridge_comp H hΦ)).symm.trans
    (hκ H _ ((isReal_cliffBridge H A l).comp hΦ))

end Class

/-! ### The case `l = 0` (classes in `KR(A)`) -/

section Class0

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

lemma isReal_infIdealToIdeal {L : Type*} [NonUnitalCStarAlgebra L] [Grading L] [RealStructure L]
    (B : GradedSubalgebra L) [B.RealInvariant] (J : ClosedStarIdeal L) [J.GradingInvariant]
    [J.RealInvariant] : (GradedSubalgebra.infIdealToIdeal B J).IsReal := fun _ => rfl

lemma isReal_C0const {Y D : Type*} [TopologicalSpace Y] [CompactSpace Y] [NonUnitalCStarAlgebra D]
    [Grading D] [RealStructure D] : (C0const Y D).IsReal := fun _ => rfl

lemma isReal_cliffFamilyHom0 {H : RGHilb ℂ} {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal) :
    (cliffFamilyHom0 H.toGHilb A Θ).IsReal :=
  (isReal_embCompacts (isReal_pointUnitary A (H ⊗ᴴ[A] A)).toIsometry).comp
    ((isReal_infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp ((isReal_C0ev (0 : V 0)).comp hΘ))

lemma isReal_cliffFamilyOfHom0 {H : RGHilb ℂ} {Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)} (hΦ : Φ.IsReal) :
    (cliffFamilyOfHom0 H.toGHilb A Φ).IsReal := fun f => by
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  apply GradedSubalgebra.incl_injective
  change (((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts (Φ (realConj f)) :
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))) : 𝓛[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))) =
    realConj (((pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry.embCompacts (Φ f) :
      𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))) : 𝓛[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
  exact congrArg Subtype.val
    ((isReal_embCompacts (isReal_pointUnitary A (H ⊗ᴴ[A] A)).symm.toIsometry).comp hΦ f)

/-- The class `[Θ]_0 = [H ⊗ A, θ] ∈ KR(A)` of a Real `0`-family. -/
def rcliffFamilyClass0 (H : RGHilb ℂ) {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal) : KR A :=
  KR.mk (RCycle.hilb H (isReal_cliffFamilyHom0 hΘ))

lemma forget_rcliffFamilyClass0 (H : RGHilb ℂ) {Θ : CliffFamily H.toGHilb A 0}
    (hΘ : Θ.IsReal) : KR.forget (rcliffFamilyClass0 H hΘ) = cliffFamilyClass0 Θ := rfl

lemma rcliffFamilyClass0_ofHom0 (H : RGHilb ℂ) {Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)} (hΦ : Φ.IsReal) :
    rcliffFamilyClass0 H (isReal_cliffFamilyOfHom0 hΦ) = KR.mk (RCycle.hilb H hΦ) :=
  congrArg KR.mk (RCycle.mk_congr (cliffFamilyHom0_ofHom0 Φ) _ _)

set_option maxHeartbeats 2000000 in
-- the unification of the transported Real cycles unfolds the tensor carriers
theorem rcliffFamilyClass0_conj {H H' : RGHilb ℂ} {w : EvenUnitary ℂ H H'} (hw : w.IsReal)
    {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal)
    (hΘ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Θ).IsReal) :
    rcliffFamilyClass0 H' hΘ' = rcliffFamilyClass0 H hΘ := by
  set U := InteriorTensor.unitaryTensor (scalarHom A A) w
  refine (KR.mk_eq_mk.2 (.of_iso ⟨⟨U, fun f e => ?_⟩,
    InteriorTensor.isReal_unitaryTensor _ hw⟩)).symm
  exact (congrArg (fun K : 𝒦[A](H' ⊗ᴴ[A] A) => (K : 𝓛[A](H' ⊗ᴴ[A] A)) (U e))
    (cliffFamilyHom0_conj w Θ f)).trans (EvenIsometry.embCompacts_apply U.toIsometry _ e)

theorem rcliffFamilyClass0_eq_of_homotopy (H : RGHilb ℂ)
    (Θ : unitInterval → CliffFamily H.toGHilb A 0) (hΘ : ∀ f, Continuous fun s => Θ s f)
    (hr : ∀ s, (Θ s).IsReal) : rcliffFamilyClass0 H (hr 0) = rcliffFamilyClass0 H (hr 1) :=
  KR.mk_eq_mk.2 (RCycle.Equiv.of_homFamily (H := RGHilb.of (H ⊗ᴴ[A] A))
    ⟨fun s => cliffFamilyHom0 H.toGHilb A (Θ s), fun f =>
      continuous_subtype_val.comp ((gradedHom_continuous
        ((pointUnitary A (H ⊗ᴴ[A] A)).toIsometry.embCompacts.comp
          ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
            𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp (C0.ev _ (0 : V 0))))).comp (hΘ f))⟩
    (fun s => isReal_cliffFamilyHom0 (hr s)) rfl rfl _ _)

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
theorem rcliffFamilyClass0_sum {H H' : RGHilb ℂ} {Θ : CliffFamily H.toGHilb A 0}
    (hΘ : Θ.IsReal) {Θ' : CliffFamily H'.toGHilb A 0} (hΘ' : Θ'.IsReal)
    (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ').IsReal) :
    rcliffFamilyClass0 (H.sum H') hs = rcliffFamilyClass0 H hΘ + rcliffFamilyClass0 H' hΘ' :=
  KR_mk_sumUnitary _ _ _ (cliffFamilyHom0_sum Θ Θ')

theorem rcliffFamilyClass0_zero (H : RGHilb ℂ) :
    rcliffFamilyClass0 H
      (isReal_zeroHom (X := 𝒮) (Y := C₀(V 0, (cliffCompacts H.toGHilb A 0).Carrier))) = 0 :=
  (congrArg KR.mk (RCycle.mk_congr (GradedHom.ext fun _ => map_zero
    ((pointUnitary A (H ⊗ᴴ[A] A)).toIsometry.embCompacts.comp
      ((GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) 0)
        𝒦[A](ExtH 0 ⊗ᴴ[A] (H ⊗ᴴ[A] A))).comp (C0.ev _ (0 : V 0))))) _
    (fun _ => realConj_zero.symm))).trans (KR.mk_zeroOn (RGHilb.of (H ⊗ᴴ[A] A)))

variable (A) in
theorem rcliffFamilyClass0_surjective (x : KR A) :
    ∃ (Θ : CliffFamily (GHilb.of StdHilb) A 0) (hΘ : Θ.IsReal),
      rcliffFamilyClass0 (RGHilb.of StdHilb) hΘ = x := by
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  exact ⟨_, isReal_cliffFamilyOfHom0 (H := RGHilb.of StdHilb) hΦ,
    rcliffFamilyClass0_ofHom0 (RGHilb.of StdHilb) hΦ⟩

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
/-- Real item 5 for `l = 0`. -/
theorem rcliffFamilyClass0_descent {Z : Type*} [AddCommGroup Z]
    (J : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H.toGHilb A 0), Θ.IsReal → Z)
    (h1 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] (w : EvenUnitary ℂ H H') (_ : w.IsReal)
      (Θ : CliffFamily H.toGHilb A 0) (hΘ : Θ.IsReal)
      (hΘ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Θ).IsReal),
      J H' _ hΘ' = J H Θ hΘ)
    (h2 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : unitInterval → CliffFamily H.toGHilb A 0), (∀ f, Continuous fun s => Θ s f) →
        ∀ hr : ∀ s, (Θ s).IsReal, J H (Θ 0) (hr 0) = J H (Θ 1) (hr 1))
    (h3 : ∀ (H H' : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
      (Θ : CliffFamily H.toGHilb A 0) (hΘ : Θ.IsReal) (Θ' : CliffFamily H'.toGHilb A 0)
      (hΘ' : Θ'.IsReal)
      (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ').IsReal),
      J (H.sum H') _ hs = J H Θ hΘ + J H' Θ' hΘ')
    (h0 : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H], J H 0 isReal_zeroHom = 0) :
    ∃! Jbar : KR A →+ Z, ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Θ : CliffFamily H.toGHilb A 0) (hΘ : Θ.IsReal),
        Jbar (rcliffFamilyClass0 H hΘ) = J H Θ hΘ := by
  have hJ : ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      {Θ Θ' : CliffFamily H.toGHilb A 0} (_ : Θ = Θ') (hΘ : Θ.IsReal) (hΘ' : Θ'.IsReal),
      J H Θ hΘ = J H Θ' hΘ' := by
    intro H _ Θ Θ' h hΘ hΘ'; subst h; rfl
  obtain ⟨Jbar, hJbar, huniq⟩ := rhilbCycle_descent (B := A)
    (fun H _ Φ hΦ => J H (cliffFamilyOfHom0 H.toGHilb A Φ) (isReal_cliffFamilyOfHom0 hΦ))
    (fun H H' _ _ w hw Φ hΦ => by
      have e := cliffFamilyOfHom0_unitaryTensor (H := H.toGHilb) (H' := H'.toGHilb) (A := A) w Φ
      have hc : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w
          (cliffFamilyOfHom0 H.toGHilb A Φ)).IsReal :=
        e ▸ isReal_cliffFamilyOfHom0 (H := H') (isReal_unitaryTensorConj hw hΦ)
      exact (hJ H' e _ hc).trans (h1 H H' w hw _ _ hc))
    (fun H _ Φ hΦ hr => h2 H (fun s => cliffFamilyOfHom0 H.toGHilb A (Φ s))
      (fun f => continuous_cliffFamilyOfHom0 hΦ f) (fun s => isReal_cliffFamilyOfHom0 (hr s)))
    (fun H H' _ _ _ Φ hΦ Φ' hΦ' Ψ hΨ hΨe => by
      have e := cliffFamilyOfHom0_blockDiag (H := H.toGHilb) (H' := H'.toGHilb) Φ Φ' Ψ hΨe
      have hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb)
          (cliffFamilyOfHom0 H.toGHilb A Φ) (cliffFamilyOfHom0 H'.toGHilb A Φ')).IsReal :=
        e ▸ isReal_cliffFamilyOfHom0 (H := H.sum H') hΨ
      exact (hJ (H.sum H') e _ hs).trans (h3 H H' _ _ _ _ hs))
    (fun H _ => (hJ H cliffFamilyOfHom0_zero _ isReal_zeroHom).trans (h0 H))
  refine ⟨Jbar, fun H _ Θ hΘ => (hJbar H _ _).trans
    (hJ H (cliffFamilyOfHom0_hom0 Θ) _ hΘ), fun κ hκ => huniq κ fun H _ Φ hΦ => ?_⟩
  exact (congrArg κ (rcliffFamilyClass0_ofHom0 H hΦ)).symm.trans
    (hκ H _ (isReal_cliffFamilyOfHom0 hΦ))

end Class0

end IndexTheory.Real
