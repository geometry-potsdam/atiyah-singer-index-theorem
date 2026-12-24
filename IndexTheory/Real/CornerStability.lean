/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.AsymptoticMorphism
public import IndexTheory.Real.CliffordBridge
public import IndexTheory.Real.DiracClass
public import IndexTheory.KTheory.CornerStability

@[expose] public section

/-!
# Real corner stability: `KR(B) ≅ KR(𝒦_B(S ⊗ B))`

Vault: `statements/real_graded_finite_corner.md` (Real version), through the Morita route of the
plain `KTheory/CornerStability.lean`. For a Real adjointable even isometry `J : B → F`
(`(csIsom J hJ hJg).IsReal`) all ingredients are Real: `J⋆` (`cs_adjoint_realOp`), the corner
`η = csEta` (`isReal_csEta`), the kets `T_x` (`realConj_csKet`), the unitaries `W`, `V`
(`isReal_csW`, `isReal_csV`), `Γ_H` and `ψ_H` (`isReal_csGamma`, `isReal_csAmp`). The Morita map
is the Real map `rcsR` of the constant asymptotic morphism `𝒦_B(F) ↪ 𝒦_B(F)` (through
`isReal_counitExt`), and the plain hom-level identities `Γ_H ∘ ψ_H = id`, `ψ_H ∘ Γ_H = id` give
`KR_map_csEta_bijective`. For a real even unit vector `e` of a Real graded Hilbert space `S`,
`rcornerKEquiv : KR B ≃+ KR (CompactsAlg B (S ⊗ B))`.
-/

open scoped ComplexOrder RightActions

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Real

open HilbertModules KTheory Conj

/-! ### Generic Realness lemmas -/

section Basic

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule B E] [RealHilbertModule B E]

instance instRealStructureCompactsAlg : RealStructure (CompactsAlg B E) :=
  inferInstanceAs (RealStructure 𝒦[B](E))

lemma isReal_compactsAlgOf : (CompactsAlg.of B E).IsReal := fun _ => rfl

lemma isReal_compactsAlgTo : (CompactsAlg.to B E).IsReal := fun _ => rfl

lemma isReal_leftMulCompacts : (leftMulCompacts (A := B)).IsReal := fun b =>
  Subtype.ext (isReal_leftMulHom b)

lemma isReal_gradedHomInverse {D D' : Type*} [NonUnitalCStarAlgebra D] [Grading D]
    [RealStructure D] [NonUnitalCStarAlgebra D'] [Grading D'] [RealStructure D']
    {f : D →⋆ᵍ D'} (hf : Function.Bijective f) (hr : f.IsReal) :
    (gradedHomInverse f hf).IsReal := fun d => by
  obtain ⟨a, rfl⟩ := hf.2 d
  rw [gradedHomInverse_apply, ← hr, gradedHomInverse_apply]

/-- `x ⊗ (y ⊗ z)`-free form: the coefficient change unitary `(H ⊗ F) ⊗_ρ C ≅ H ⊗ (F ⊗_ρ C)` is
Real for Real `ρ`. -/
lemma isReal_coeffUnitary {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] [RealStructure C] (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
    [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H] (ρ : B →⋆ᵍ C) [ρ.IsRealHom] :
    (HilbTensor.coeffUnitary B H E ρ).IsReal :=
  realOp_comm_of_tmul_tmul (scalarHom B E) (leftMulHom.comp ρ)
    (HilbTensor.coeffUnitary B H E ρ).toLinearMap
    (HilbTensor.coeffUnitary B H E ρ).toIsometry.continuous fun ξ x c => by
      change HilbTensor.coeffUnitary B H E ρ _ =
        realOp (A := C) (HilbTensor.coeffUnitary B H E ρ _)
      rw [HilbTensor.coeffUnitary_tmul_tmul, HilbTensor.coeffUnitary_tmul_tmul,
        realOp_hilbTensor_tmul, InteriorTensor.realOp_tmul]

end Basic

/-! ### The generic corner -/

section Generic

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]
variable {J : 𝓛[B](B, F)} {hJ : ∀ a b : B, ⟪J a, J b⟫_[B] = ⟪a, b⟫_[B]}
  {hJg : ∀ b : B, J (gradingOp (A := B) b) = gradingOp (A := B) (J b)}
  (hJr : (csIsom J hJ hJg).IsReal)

include hJr

/-- `J⋆` is Real. -/
lemma cs_adjoint_realOp (y : F) : J.adjoint (realOp (A := B) y) = realConj (J.adjoint y) := by
  refine hinner_ext (A := B) fun a => ?_
  have hr : ∀ b, J (realConj b) = realOp (A := B) (J b) := hJr
  rw [← Adjointable.hinner_adjoint, hinner_realOp_right (A := B), ← hr,
    Adjointable.hinner_adjoint]
  exact (hinner_realOp_right (A := B) a _).symm

lemma isReal_csEta : (csEta J hJ hJg).IsReal :=
  GradedHom.IsReal.comp isReal_compactsAlgOf
    ((isReal_embCompacts hJr).comp isReal_leftMulCompacts)

lemma realConj_csKet (x : F) : realConj (csKet J x) = csKet J (realOp (A := B) x) :=
  Adjointable.ext fun y => by
    rw [realConj_adjointable_apply, csKet_apply, csKet_apply, RealHilbertModule.realOp_smul_op,
      cs_adjoint_realOp hJr, realConj_realConj]

lemma realConj_csKetK (x : F) : realConj (csKetK J x) = csKetK J (realOp (A := B) x) :=
  Subtype.ext (realConj_csKet hJr x)

lemma isReal_csι : (csι J hJ hJg).IsReal := isReal_leftMulHom.comp (isReal_csEta hJr)

lemma isReal_csW [(csι J hJ hJg).IsRealHom] : (csW J hJ hJg).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (csι J hJ hJg) (csW J hJ hJg).toLinearMap
    (csW J hJ hJg).toIsometry.continuous fun x d => by
      change csW J hJ hJg (InteriorTensor.tmul _ _ _) =
        realOp (A := CompactsAlg B F) (csW J hJ hJg (InteriorTensor.tmul _ x d))
      rw [csW_tmul, csW_tmul]
      change csKetK J (realOp (A := B) x) * realConj d = realConj (csKetK J x * d)
      rw [realConj_mul, realConj_csKetK hJr]

variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]

lemma isReal_csV [(csEta J hJ hJg).IsRealHom] [(csι J hJ hJg).IsRealHom] :
    (csV J hJ hJg H).IsReal :=
  (isReal_coeffUnitary H (csEta J hJ hJg)).trans
    (isReal_moduleUnitary H (isReal_csW hJr))

lemma isReal_csGamma [(csEta J hJ hJg).IsRealHom] [(csι J hJ hJg).IsRealHom] :
    (csGamma J hJ hJg H).IsReal :=
  (isReal_embCompacts (isReal_csV hJr H).toIsometry).comp
    (isReal_pushforwardHom (csEta J hJ hJg) GradedHom.isReal_id)

omit hJr in
lemma isReal_csAmp [TopologicalSpace.SeparableSpace H] : (csAmp B F H).IsReal :=
  (isReal_ampQ H B F).comp ((MaxGradedTensor.isReal_map GradedHom.isReal_id
    isReal_compactsAlgTo).comp (isReal_gradedHomInverse _ (isReal_ampJ H (CompactsAlg B F))))

end Generic

section ModIsom

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule B E] [RealHilbertModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

lemma isReal_csModIsom {w : EvenIsometry B E F} (hw : w.IsReal) : (csModIsom H w).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom B E) (csModIsom H w).toLinearMap
    (csModIsom H w).continuous fun ξ x => by
      change csModIsom H w (HilbTensor.tmul B _ _) =
        realOp (A := B) (csModIsom H w (HilbTensor.tmul B ξ x))
      rw [csModIsom_tmul, csModIsom_tmul, hw, realOp_hilbTensor_tmul]

end ModIsom

/-! ### The Real Morita map -/

section Morita

variable {A D : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D]

/-- The counit extension of a Real homomorphism is Real. -/
lemma isReal_counitExt {ρ : A →⋆ᵍ D} (hρ : ρ.IsReal) : (counitExt ρ).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| MaxGradedTensor.hom_ext fun f a => by
    apply ofConj_injective
    change counitExt ρ (realConj (MaxGradedTensor.tmul f a)) =
      realConj (counitExt ρ (MaxGradedTensor.tmul f a))
    rw [MaxGradedTensor.realConj_tmul, counitExt_tmul, counitExt_tmul, hρ, realConj_smul,
      realConj_spectral]
    rfl

/-- Vault `spectral_comultiplication` (Real version): the counit `ε(f) = f(0)`, `𝒮 → ℂ`, is Real
for complex conjugation on `ℂ`: `ε(f̄) = conj (ε f)`. -/
theorem isReal_scalarCounit : (scalarCounit).IsReal := fun f => by
  change scalarCounit (realConj f) = starRingEnd ℂ (scalarCounit f)
  rw [scalarCounit_apply, scalarCounit_apply, realConj_spectral, SpectralAlgebra.star_apply]
  rfl

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

variable (B F) in
lemma isReal_csRHom :
    (counitExt ((AsymptoticAlgebra.const 𝒦[B](F)).comp (CompactsAlg.to B F))).IsReal :=
  isReal_counitExt (isReal_asymptoticConst.comp isReal_compactsAlgTo)

variable (B F) in
/-- The Real Morita map `R : KR(𝒦_B(F)) → KR(B)` of the constant asymptotic morphism
`𝒦_B(F) ↪ 𝒦_B(F)`. -/
def rcsR : KR (CompactsAlg B F) →+ KR B :=
  rsuspKMap (F := RGHilb.of F) (isReal_csRHom B F)

set_option maxHeartbeats 800000 in
-- as in the plain `csR_mk`, the `GHilb.of F`-instances are unified with those of `F`
/-- `R [H ⊗ D, Φ] = [H ⊗ F, ψ_H ∘ Φ]`. -/
theorem rcsR_mk (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
    {Φ : 𝒮 →⋆ᵍ 𝒦[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F)} (hΦ : Φ.IsReal) :
    rcsR B F (KR.mk ⟨RGHilb.of (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F), Φ, hΦ⟩) =
      KR.mk ⟨RGHilb.of (H ⊗ᴴ[B] F), (csAmp B F H).comp Φ, (isReal_csAmp H).comp hΦ⟩ := by
  have e : suspCycleHom (F := GHilb.of F) (counitExt ((AsymptoticAlgebra.const 𝒦[B](F)).comp
      (CompactsAlg.to B F))) H.toGHilb Φ =
      (AsymptoticAlgebra.const 𝒦[B](H ⊗ᴴ[B] F)).comp ((csAmp B F H).comp Φ) :=
    (suspCycleHom_counitExt (F := GHilb.of F)
      ((AsymptoticAlgebra.const 𝒦[B](F)).comp (CompactsAlg.to B F)) H.toGHilb Φ).trans
      ((congrArg (fun r => r.comp Φ) (amp_const H (CompactsAlg.to B F) (csAmp B F H)
        (csAmp_comp_ampJ H))).trans (GradedHom.ext fun _ => rfl))
  exact (rsuspKMap_mk (F := RGHilb.of F) (isReal_csRHom B F) H Φ hΦ).trans
    ((rcayleyClass_congr' e).trans (rcayleyClass_const _ _))

end Morita

/-! ### Real corner stability -/

section Stability

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]
variable {J : 𝓛[B](B, F)} {hJ : ∀ a b : B, ⟪J a, J b⟫_[B] = ⟪a, b⟫_[B]}
  {hJg : ∀ b : B, J (gradingOp (A := B) b) = gradingOp (A := B) (J b)}
  (hJr : (csIsom J hJ hJg).IsReal)

include hJr

/-- `η : B → 𝒦_B(F)` for a Real `J`, as a Real homomorphism. -/
def rcsEta : B →⋆ᵍʳ CompactsAlg B F := ⟨csEta J hJ hJg, isReal_csEta hJr⟩

theorem rKR_map_csEta_mk [(csEta J hJ hJg).IsRealHom]
    (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H]
    [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
    {φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] F)} (hφ : φ.IsReal) :
    KR.map (rcsEta hJr) (KR.mk ⟨RGHilb.of (H ⊗ᴴ[B] F), φ, hφ⟩) =
      KR.mk ⟨RGHilb.of (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F), (csGamma J hJ hJg H).comp φ,
        (isReal_csGamma hJr H).comp hφ⟩ :=
  haveI : (csι J hJ hJg).IsRealHom := ⟨isReal_csι hJr⟩
  (KR.map_mk _ _).trans (KR.mk_eq_mk.2 (RCycle.EssEmb.equiv (RCycle.EssEmb.refl _)
    ⟨(csV J hJ hJg H).toIsometry, (isReal_csV hJr H).toIsometry, fun _ => rfl⟩))

theorem rcsR_KR_map_csEta (x : KR B) : rcsR B F (KR.map (rcsEta hJr) x) = x := by
  have : (csEta J hJ hJg).IsRealHom := ⟨isReal_csEta hJr⟩
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  have hj := isReal_csModIsom StdHilb (w := csIsom J hJ hJg) hJr
  have hx : KR.mk ⟨RGHilb.of (StdHilb ⊗ᴴ[B] B), Φ, hΦ⟩ =
      KR.mk ⟨RGHilb.of (StdHilb ⊗ᴴ[B] F), (csModIsom StdHilb (csIsom J hJ hJg)).embCompacts.comp Φ,
        (isReal_embCompacts hj).comp hΦ⟩ :=
    KR.mk_eq_mk.2 (RCycle.EssEmb.equiv (RCycle.EssEmb.refl _) ⟨_, hj, fun _ => rfl⟩)
  rw [hx, rKR_map_csEta_mk hJr]
  refine (rcsR_mk (RGHilb.of StdHilb) _).trans (congrArg KR.mk (RCycle.mk_congr ?_ _ _))
  exact GradedHom.ext fun f => csAmp_csGamma J hJ hJg StdHilb _

theorem KR_map_csEta_rcsR (y : KR (CompactsAlg B F)) :
    KR.map (rcsEta hJr) (rcsR B F y) = y := by
  have : (csEta J hJ hJg).IsRealHom := ⟨isReal_csEta hJr⟩
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor y
  refine (congrArg (KR.map (rcsEta hJr)) (rcsR_mk (RGHilb.of StdHilb) hΦ)).trans
    ((rKR_map_csEta_mk hJr StdHilb _).trans (congrArg KR.mk (RCycle.mk_congr ?_ _ _)))
  exact GradedHom.ext fun f => DFunLike.congr_fun (csGamma_comp_csAmp J hJ hJg StdHilb) (Φ f)

/-- **Real corner stability** (generic form). -/
theorem KR_map_csEta_bijective : Function.Bijective (KR.map (rcsEta hJr)) :=
  ⟨Function.LeftInverse.injective (rcsR_KR_map_csEta hJr),
    Function.RightInverse.surjective (KR_map_csEta_rcsR hJr)⟩

end Stability

/-! ### Real corner stability for `S ⊗ B` -/

section Corner

variable (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B] (S : RGHilb ℂ)

lemma isReal_cornerIsom {e : S} (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (her : realOp (A := ℂ) e = e) :
    (csIsom (cornerIncl B S.toGHilb e) (cornerIncl_hinner B he1)
      (cornerIncl_gradingOp B he)).IsReal := fun b => by
  change HilbTensor.tmul B e (realOp (A := B) b) = realOp (A := B) (HilbTensor.tmul B e b)
  rw [realOp_hilbTensor_tmul, her]

lemma isReal_cornerHom {e : S} (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (her : realOp (A := ℂ) e = e) : (cornerHom B S.toGHilb e he he1).IsReal :=
  isReal_csEta (isReal_cornerIsom B S he he1 her)

/-- `η_e : B → 𝒦_B(S ⊗ B)` for a real even unit vector `e`, as a Real homomorphism. -/
def rcornerHom {e : S} (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (her : realOp (A := ℂ) e = e) : B →⋆ᵍʳ CompactsAlg B (S ⊗ᴴ[B] B) :=
  ⟨cornerHom B S.toGHilb e he he1, isReal_cornerHom B S he he1 her⟩

/-- **Real corner stability**: for a real even unit vector `e` of a Real graded Hilbert space
`S`, `η_* : KR(B) → KR(𝒦_B(S ⊗ B))` is bijective. -/
theorem KR_map_cornerHom_bijective {e : S} (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (her : realOp (A := ℂ) e = e) : Function.Bijective (KR.map (rcornerHom B S he he1 her)) :=
  KR_map_csEta_bijective (isReal_cornerIsom B S he he1 her)

/-- **Real corner stability** as an isomorphism `KR(B) ≅ KR(𝒦_B(S ⊗ B))`. -/
def rcornerKEquiv {e : S} (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (her : realOp (A := ℂ) e = e) : KR B ≃+ KR (CompactsAlg B (S ⊗ᴴ[B] B)) :=
  AddEquiv.ofBijective (KR.map (rcornerHom B S he he1 her))
    (KR_map_cornerHom_bijective B S he he1 her)

end Corner

end IndexTheory.Real
