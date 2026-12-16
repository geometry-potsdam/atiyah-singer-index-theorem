/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Amplification
public import IndexTheory.Real.StandardForm
public import IndexTheory.Real.CayleyClass
public import IndexTheory.Real.InteriorTensorMaps
public import IndexTheory.KTheory.AsymptoticMorphism

@[expose] public section

/-!
# Real asymptotic morphisms induce maps of KR-groups

Vault: `statements/asymptotic_morphism_induces_k_homomorphism.md` (Real version).

A Real suspended asymptotic morphism `d : 𝒮 ⊗̂ A ⇢ 𝒦_B(F)` (with `F` Real) induces
`d_* : KR(A) → KR(B)` with `d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄` for every Real
separable graded Hilbert space `H` (`rsuspKMap`, `rsuspKMap_mk`). The construction is the plain
one (`suspKMap`) with Real choices: a Real unitary `ℓ̂² ⊗ A ≅ Ĥ_A`, a Real `ℓ̂² ⊕ ℓ̂² ≅ ℓ̂²`, Real
Cayley classes, and the Real standard form theorem `KR.liftStandardHom`. The plain identities of
the unified formula (`suspCycleHom_add`, `suspCycleHom_isometryTensor`, `stdTransport_sum`) are
reused as they are.
-/

open scoped ComplexOrder RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

/-! ### Real maps of maximal tensor products -/

lemma MaxGradedTensor.isReal_map {A₁ A₂ B₁ B₂ : Type*} [NonUnitalCStarAlgebra A₁] [Grading A₁]
    [RealStructure A₁] [NonUnitalCStarAlgebra A₂] [Grading A₂] [RealStructure A₂]
    [NonUnitalCStarAlgebra B₁] [Grading B₁] [RealStructure B₁] [NonUnitalCStarAlgebra B₂]
    [Grading B₂] [RealStructure B₂] {φ : A₁ →⋆ᵍ B₁} {ψ : A₂ →⋆ᵍ B₂} (hφ : φ.IsReal)
    (hψ : ψ.IsReal) : (HilbertModules.MaxGradedTensor.map φ ψ).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| HilbertModules.MaxGradedTensor.hom_ext fun a b => by
    apply ofConj_injective
    change HilbertModules.MaxGradedTensor.map φ ψ
        (realConj (HilbertModules.MaxGradedTensor.tmul a b)) =
      realConj (HilbertModules.MaxGradedTensor.map φ ψ (HilbertModules.MaxGradedTensor.tmul a b))
    rw [MaxGradedTensor.realConj_tmul, HilbertModules.MaxGradedTensor.map_tmul,
      HilbertModules.MaxGradedTensor.map_tmul, MaxGradedTensor.realConj_tmul, hφ, hψ]

section Maps

open HilbertModules.MaxGradedTensor

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [Grading B] [RealStructure B]
  [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]

/-- Vault `maximal_graded_tensor_product_maps` (Real version): the graded flip
`A ⊗̂ B → B ⊗̂ A` is Real. -/
lemma MaxGradedTensor.isReal_comm : (comm A B).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext fun a b => by
    apply ofConj_injective
    change comm A B (realConj (tmul a b)) = realConj (comm A B (tmul a b))
    rw [realConj_tmul, comm_tmul, comm_tmul, realConj_add, realConj_tmul, realConj_tmul,
      realConj_evenPart, realConj_oddPart, realConj_grading]

/-- Vault `maximal_graded_tensor_product_maps` (Real version): `ℂ ⊗̂ A → A` is Real, for complex
conjugation on `ℂ`. -/
lemma MaxGradedTensor.isReal_lid : (lid A).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext fun c a => by
    apply ofConj_injective
    change lid A (realConj (tmul c a)) = realConj (lid A (tmul c a))
    rw [realConj_tmul, lid_tmul, lid_tmul, realConj_smul]
    rfl

/-- Vault `maximal_graded_tensor_product_maps` (Real version): `A ⊗̂ ℂ → A` is Real, for complex
conjugation on `ℂ`. -/
lemma MaxGradedTensor.isReal_rid : (rid A).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext fun a c => by
    apply ofConj_injective
    change rid A (realConj (tmul a c)) = realConj (rid A (tmul a c))
    rw [realConj_tmul, rid_tmul, rid_tmul, realConj_smul]
    rfl

/-- Vault `maximal_graded_tensor_product_associativity` (Real version): the associativity
isomorphism `(A ⊗̂ B) ⊗̂ C → A ⊗̂ (B ⊗̂ C)` is Real. The proof is a term chain with the type
arguments of `realConj_tmul` pinned: `rw` on triple products times out in unification. -/
lemma MaxGradedTensor.isReal_assoc : (assoc A B C).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext_left fun a b c => by
    have e1 := realConj_tmul (A := MaxGradedTensor A B) (B := C) (tmul a b) c
    have e2 := realConj_tmul (A := A) (B := MaxGradedTensor B C) a (tmul b c)
    have e3 := realConj_tmul (A := A) (B := B) a b
    have e4 := realConj_tmul (A := B) (B := C) b c
    have key : assoc A B C (realConj (tmul (tmul a b) c)) =
        realConj (assoc A B C (tmul (tmul a b) c)) :=
      ((congrArg (assoc A B C) (e1.trans (congrArg (tmul · (realConj c)) e3))).trans
        (assoc_tmul _ _ _)).trans
        ((congrArg (tmul (realConj a)) e4.symm).trans
          (e2.symm.trans (congrArg realConj (assoc_tmul a b c).symm)))
    exact congrArg toConj key

/-- Vault `maximal_graded_tensor_product_associativity` (Real version): the signed regrouping
`G : A ⊗̂ (B ⊗̂ C) → B ⊗̂ (A ⊗̂ C)` is Real. As for `isReal_assoc`, the proof is a term chain. -/
lemma MaxGradedTensor.isReal_leftComm : (leftComm A B C).IsReal :=
  (GradedHom.isReal_iff_comp _).mpr <| hom_ext_right fun a b c => by
    have e1 := realConj_tmul (A := A) (B := MaxGradedTensor B C) a (tmul b c)
    have e2 := realConj_tmul (A := B) (B := C) b c
    have e3 (b' : B) (a' : A) := realConj_tmul (A := B) (B := MaxGradedTensor A C) b' (tmul a' c)
    have e4 (a' : A) := realConj_tmul (A := A) (B := C) a' c
    have key : leftComm A B C (realConj (tmul a (tmul b c))) =
        realConj (leftComm A B C (tmul a (tmul b c))) :=
      (congrArg (leftComm A B C) (e1.trans (congrArg (tmul (realConj a)) e2))).trans
        ((leftComm_tmul _ _ _).trans (Eq.symm ((congrArg realConj (leftComm_tmul a b c)).trans
          ((realConj_add _ _).trans (congrArg₂ (· + ·)
            ((e3 _ _).trans (congrArg₂ tmul (realConj_evenPart b) (e4 a)))
            ((e3 _ _).trans (congrArg₂ tmul (realConj_oddPart b)
              ((e4 _).trans (congrArg (tmul · (realConj c)) (realConj_grading a))))))))))
    exact congrArg toConj key

end Maps

/-! ### Real maps of Hilbert-space tensors -/

section Tensor

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]
variable {H H' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H]
  [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H'] [SMul ℂᵐᵒᵖ H'] [CStarModule ℂᵐᵒᵖ H']
  [CompleteSpace H'] [GradedHilbertModule ℂ H'] [RealHilbertModule ℂ H']

variable (B F) in
/-- `V ⊗ 1` is Real for Real `V`. -/
lemma isReal_isometryTensor {V : EvenIsometry ℂ H H'} (hV : V.IsReal) :
    (HilbTensor.isometryTensor B F V).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom B F) (HilbTensor.isometryTensor B F V).toLinearMap
    (HilbTensor.isometryTensor B F V).continuous fun ξ x => by
      change HilbTensor.isometryTensor B F V (HilbTensor.tmul B _ _) =
        realOp (A := B) (HilbTensor.isometryTensor B F V (HilbTensor.tmul B ξ x))
      rw [HilbTensor.isometryTensor_tmul, HilbTensor.isometryTensor_tmul, hV,
        realOp_hilbTensor_tmul]

variable (B F) in
lemma isReal_tensorSumUnitary {w : EvenUnitary ℂ (H ⊕[ℂ] H) H} (hw : w.IsReal) :
    (tensorSumUnitary B F w).IsReal :=
  (InteriorTensor.isReal_sumUnitary (scalarHom B F)).symm.trans
    (InteriorTensor.isReal_unitaryTensor (scalarHom B F) hw)

end Tensor

/-! ### Real identifications with `ℓ̂²` -/

section Std

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

lemma realOp_basisVec (p : Bool × ℕ) : realOp (A := ℂ) (StdHilb.basisVec p) = StdHilb.basisVec p :=
  (StandardModule.isReal_coordinates (A := ℂ) p 1).symm.trans (by
    change StandardModule.coord ℂ p (starRingEnd ℂ 1) = _
    rw [map_one]; rfl)

variable (A) in
lemma isReal_stdHilbTensorCoordinates : (stdHilbTensorCoordinates A).IsReal := fun p a => by
  change HilbTensor.tmul A (StdHilb.basisVec p) (realConj a) =
    realOp (A := A) (HilbTensor.tmul A (StdHilb.basisVec p) a)
  rw [realOp_hilbTensor_tmul, realOp_basisVec, realOp_self]

/-- Real version of `StandardCoordinates.unique`. -/
theorem exists_isReal_unitary_of_coordinates {H G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul Aᵐᵒᵖ H] [CStarModule Aᵐᵒᵖ H] [CompleteSpace H]
    [GradedHilbertModule A H] [RealHilbertModule A H]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G] [CompleteSpace G]
    [GradedHilbertModule A G] [RealHilbertModule A G]
    {c : StandardCoordinates A H} (hc : c.IsReal) {c' : StandardCoordinates A G} (hc' : c'.IsReal) :
    ∃ U : EvenUnitary A H G, U.IsReal := by
  obtain ⟨U, hU⟩ := exists_isReal_stabilization c hc c'.countablyGeneratedInMultiplier
  obtain ⟨V, hV⟩ := exists_isReal_stabilization c' hc' c.countablyGeneratedInMultiplier
  exact ⟨(U.symm.trans (EvenUnitary.sumComm A G H)).trans V,
    (hU.symm.trans EvenUnitary.isReal_sumComm).trans hV⟩

variable (A) in
/-- Real version of `nonempty_stdHilbTensorUnitary`: `ℓ̂² ⊗ A ≅ Ĥ_A` by a Real even unitary. -/
theorem exists_isReal_stdHilbTensorUnitary :
    ∃ U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A), U.IsReal :=
  exists_isReal_unitary_of_coordinates (isReal_stdHilbTensorCoordinates A)
    StandardModule.isReal_coordinates

/-- Real version of `nonempty_evenIsometry_stdHilb`: every Real separable graded Hilbert space
embeds in `ℓ̂²` by a Real even isometry. -/
theorem exists_isReal_evenIsometry_stdHilb (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
    [GradedHilbertModule ℂ H] [TopologicalSpace.SeparableSpace H] [RealHilbertModule ℂ H] :
    ∃ V : EvenIsometry ℂ H StdHilb, V.IsReal := by
  have hone : ∀ x : H, x <• (1 : ℂ) = x := fun x =>
    hinner_ext (A := ℂ) fun z => by rw [hinner_smul_op_right, mul_one]
  have hcg : CountablyGenerated ℂ H := by
    refine ⟨TopologicalSpace.denseSeq H, (TopologicalSpace.denseRange_denseSeq H).mono ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨(n, 1), hone _⟩
  obtain ⟨W, hW⟩ := exists_isReal_stabilization (E := H) (StandardModule.coordinates ℂ)
    StandardModule.isReal_coordinates hcg.inMultiplier
  exact ⟨W.toIsometry.comp (EvenIsometry.inl ℂ H (StandardModule ℂ)),
    hW.toIsometry.comp isReal_isometry_inl⟩

end Std

/-! ### Real Cayley classes along an internal sum decomposition -/

section SumOfUnitary

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]

/-- Real version of `cayleyClass_add_of_unitary`. -/
theorem rcayleyClass_add_of_unitary {G : RGHilb B} {T : EvenUnitary B (G ⊕[B] G) G}
    (hT : T.IsReal) (k₁ k₂ : EvenIsometry B G G)
    (h₁ : ∀ u, T (EvenIsometry.inl B G G u) = k₁ u)
    (h₂ : ∀ u, T (EvenIsometry.inr B G G u) = k₂ u)
    {χ χ' σ : 𝒮 →⋆ᵍ 𝔄 𝒦[B](G)} (hχ : χ.IsReal) (hχ' : χ'.IsReal) (hσr : σ.IsReal)
    (h : ∀ f, σ f = AsymptoticAlgebra.map k₁.embCompacts (χ f) +
      AsymptoticAlgebra.map k₂.embCompacts (χ' f)) :
    rcayleyClass G hσr = rcayleyClass G hχ + rcayleyClass G hχ' := by
  have e₁ : T.symm.toIsometry.comp k₁ = EvenIsometry.inl B G G := EvenIsometry.ext fun u => by
    change T.symm (k₁ u) = _
    rw [← h₁, EvenUnitary.symm_apply_apply]
  have e₂ : T.symm.toIsometry.comp k₂ = EvenIsometry.inr B G G := EvenIsometry.ext fun u => by
    change T.symm (k₂ u) = _
    rw [← h₂, EvenUnitary.symm_apply_apply]
  have hs : ∀ (k : EvenIsometry B G G) (j : EvenIsometry B G (G ⊕[B] G))
      (_ : T.symm.toIsometry.comp k = j) (x : 𝔄 𝒦[B](G)),
      AsymptoticAlgebra.map T.symm.toIsometry.embCompacts
        (AsymptoticAlgebra.map k.embCompacts x) = AsymptoticAlgebra.map j.embCompacts x :=
    fun k j e x => (AsymptoticAlgebra.map_map _ _ x).trans
      (congrArg (fun ρ : 𝒦[B](G) →⋆ᵍ 𝒦[B](G ⊕[B] G) => AsymptoticAlgebra.map ρ x)
        ((EvenIsometry.embCompacts_comp T.symm.toIsometry k).symm.trans
          (congrArg EvenIsometry.embCompacts e)))
  have hTs : T.symm.toIsometry.IsReal := hT.symm.toIsometry
  have hσ' := (isReal_asymptoticMap (isReal_embCompacts hTs)).comp hσr
  have hσ : ∀ f, (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts).comp σ f =
      AsymptoticAlgebra.map (EvenIsometry.inl B G G).embCompacts (χ f) +
        AsymptoticAlgebra.map (EvenIsometry.inr B G G).embCompacts (χ' f) := fun f =>
    (GradedHom.comp_apply _ _ f).trans
      ((congrArg (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts) (h f)).trans
        ((map_add (AsymptoticAlgebra.map T.symm.toIsometry.embCompacts) _ _).trans
          (congrArg₂ (· + ·) (hs k₁ _ e₁ (χ f)) (hs k₂ _ e₂ (χ' f)))))
  exact (rcayleyClass_embCompacts (G' := G.sum G) hTs hσr).symm.trans
    (rcayleyClass_add hχ hχ' hσ' hσ)

end SumOfUnitary

/-! ### The unified construction -/

section Unified

variable {A B : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B]
variable {F : RGHilb B}

/-- `χ_Φ = d_H ∘ (id ⊗̂ Φ) ∘ Δ` is Real for Real `d` and `Φ`. -/
lemma isReal_suspCycleHom {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) (H : RGHilb ℂ)
    [TopologicalSpace.SeparableSpace H] {Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)} (hΦ : Φ.IsReal) :
    (suspCycleHom d H.toGHilb Φ).IsReal := fun f =>
  -- term mode: `rw` under `ampSusp` is slow (keyed matching unfolds the tensor instances)
  (suspCycleHom_apply d H.toGHilb Φ (realConj f)).trans
    ((congrArg (ampSusp H d) ((congrArg (HilbertModules.MaxGradedTensor.map (GradedHom.id 𝒮) Φ)
      (isReal_comul f)).trans
        (MaxGradedTensor.isReal_map (GradedHom.isReal_id (A := 𝒮)) hΦ (comul f)))).trans
      ((isReal_ampSusp H hd _).trans
        (congrArg realConj (suspCycleHom_apply d H.toGHilb Φ f).symm)))

lemma isReal_stdTransport {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)}
    (hU : U.IsReal) {φ : StandardHom A} (hφ : φ.IsReal) : (stdTransport U φ).IsReal :=
  (isReal_embCompacts hU.symm.toIsometry).comp hφ

/-- The Real class `R(φ) = [ℓ̂² ⊗ F, χ_Φ]_𝔄` of a Real standard homomorphism. -/
def rstdClass {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal)
    {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)} (hU : U.IsReal)
    {φ : StandardHom A} (hφ : φ.IsReal) : KR B :=
  rcayleyClass (RGHilb.of (StdHilb ⊗ᴴ[B] F))
    (isReal_suspCycleHom hd (RGHilb.of StdHilb) (isReal_stdTransport hU hφ))

lemma forget_rstdClass {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal)
    {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)} (hU : U.IsReal)
    {φ : StandardHom A} (hφ : φ.IsReal) :
    KR.forget (rstdClass hd hU hφ) = stdClass d U φ :=
  forget_rcayleyClass _ _

theorem rstdClass_eq_of_rstandardEquiv {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal)
    {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)} (hU : U.IsReal)
    {φ φ' : StandardHom A} (hφ : φ.IsReal) (hφ' : φ'.IsReal) (h : RStandardEquiv φ φ') :
    rstdClass hd hU hφ = rstdClass hd hU hφ' := by
  obtain ⟨χ, hr, rfl, rfl⟩ := h
  have hc : ∀ f, Continuous fun s => stdTransport U (χ.toFun s) f := fun f =>
    U.symm.toIsometry.embCompacts.continuous.comp
      (continuous_induced_rng.2 (χ.continuous_apply f))
  exact rcayleyClass_eq_of_homotopy (RGHilb.of (StdHilb ⊗ᴴ[B] F))
    (fun s => suspCycleHom d (GHilb.of StdHilb) (stdTransport U (χ.toFun s)))
    (fun f => continuous_suspCycleHom d (GHilb.of StdHilb)
      (fun s => stdTransport U (χ.toFun s)) hc f)
    (fun s => isReal_suspCycleHom hd (RGHilb.of StdHilb) (isReal_stdTransport hU (hr s)))

lemma isReal_stdSumUnitary {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)}
    (hU : U.IsReal) {w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb} (hw : w.IsReal) :
    (stdSumUnitary U w).IsReal :=
  (hU.symm.sumMap hU.symm).trans ((isReal_tensorSumUnitary A A hw).trans hU)

/-- Additivity of the Real class. -/
theorem rstdClass_add {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal)
    {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)} (hU : U.IsReal)
    {w : EvenUnitary ℂ (StdHilb ⊕[ℂ] StdHilb) StdHilb} (hw : w.IsReal)
    {φ φ' : StandardHom A} (hφ : φ.IsReal) (hφ' : φ'.IsReal) :
    rstdClass hd hU (isReal_conjSum (isReal_stdSumUnitary hU hw) hφ hφ') =
      rstdClass hd hU hφ + rstdClass hd hU hφ' := by
  have hn : ∀ (v : EvenIsometry ℂ StdHilb StdHilb) (Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A)) (f : 𝒮),
      suspCycleHom d (GHilb.of StdHilb) ((HilbTensor.isometryTensor A A v).embCompacts.comp Φ) f =
        AsymptoticAlgebra.map (HilbTensor.isometryTensor B F v).embCompacts
          (suspCycleHom d (GHilb.of StdHilb) Φ f) := fun v Φ f =>
    (DFunLike.congr_fun (suspCycleHom_isometryTensor d (H := GHilb.of StdHilb)
      (H' := GHilb.of StdHilb) v Φ) f).trans (GradedHom.comp_apply _ _ f)
  have hσ : ∀ f, suspCycleHom d (GHilb.of StdHilb) (stdTransport U
        ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ'))) f =
      AsymptoticAlgebra.map (HilbTensor.isometryTensor B F
          (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts
        (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ) f) +
      AsymptoticAlgebra.map (HilbTensor.isometryTensor B F
          (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts
        (suspCycleHom d (GHilb.of StdHilb) (stdTransport U φ') f) := fun f =>
    (suspCycleHom_add d (GHilb.of StdHilb)
      (stdTransport U ((stdSumUnitary U w).toIsometry.embCompacts.comp (φ.directSum φ')))
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ))
      ((HilbTensor.isometryTensor A A
        (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb))).embCompacts.comp
          (stdTransport U φ'))
      (stdTransport_sum U w φ φ') f).trans
      (congrArg₂ (· + ·)
        (hn (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb)) (stdTransport U φ) f)
        (hn (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb)) (stdTransport U φ') f))
  exact rcayleyClass_add_of_unitary (G := RGHilb.of (StdHilb ⊗ᴴ[B] F))
    (isReal_tensorSumUnitary B F hw)
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inl ℂ StdHilb StdHilb)))
    (HilbTensor.isometryTensor B F (w.toIsometry.comp (EvenIsometry.inr ℂ StdHilb StdHilb)))
    (tensorSumUnitary_inl B F w) (tensorSumUnitary_inr B F w) _ _ _ hσ

/-- Real version of `stdClass_isometryTensor`. -/
theorem rstdClass_isometryTensor {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal)
    {U : EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)} (hU : U.IsReal) (H : RGHilb ℂ)
    [TopologicalSpace.SeparableSpace H] {v : EvenIsometry ℂ H StdHilb} (hv : v.IsReal)
    {Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)} (hΦ : Φ.IsReal) :
    rstdClass hd hU ((isReal_embCompacts
        (hU.toIsometry.comp (isReal_isometryTensor A A hv))).comp hΦ) =
      rcayleyClass (RGHilb.of (H ⊗ᴴ[B] F)) (isReal_suspCycleHom hd H hΦ) := by
  have e : U.symm.toIsometry.comp (U.toIsometry.comp (HilbTensor.isometryTensor A A v)) =
      HilbTensor.isometryTensor A A v := EvenIsometry.ext fun x => U.symm_apply_apply _
  have ht : stdTransport U
      ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ) =
      (HilbTensor.isometryTensor A A v).embCompacts.comp Φ := GradedHom.ext fun f =>
    (DFunLike.congr_fun (EvenIsometry.embCompacts_comp U.symm.toIsometry
      (U.toIsometry.comp (HilbTensor.isometryTensor A A v))) (Φ f)).symm.trans
      (congrArg (fun k : EvenIsometry A (H ⊗ᴴ[A] A) (StdHilb ⊗ᴴ[A] A) => k.embCompacts (Φ f)) e)
  have h1 : suspCycleHom d (GHilb.of StdHilb) (stdTransport U
      ((U.toIsometry.comp (HilbTensor.isometryTensor A A v)).embCompacts.comp Φ)) =
      (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F v).embCompacts).comp
        (suspCycleHom d H.toGHilb Φ) :=
    (congrArg (suspCycleHom d (GHilb.of StdHilb)) ht).trans
      (suspCycleHom_isometryTensor d (H := H.toGHilb) (H' := GHilb.of StdHilb) v Φ)
  have key := rcayleyClass_embCompacts (G := RGHilb.of (H ⊗ᴴ[B] F))
    (G' := RGHilb.of (StdHilb ⊗ᴴ[B] F)) (isReal_isometryTensor B F hv)
    (isReal_suspCycleHom hd H hΦ)
  refine Eq.trans ?_ key
  unfold rstdClass
  congr 1

/-- **Real version of `asymptotic_morphism_induces_k_homomorphism`.** A Real suspended asymptotic
morphism `d : 𝒮 ⊗̂ A ⇢ 𝒦_B(F)` induces a group homomorphism `d_* : KR(A) → KR(B)` with
`d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄` for every Real separable graded Hilbert space
`H`. -/
theorem exists_rsuspKMap {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) :
    ∃ κ : KR A →+ KR B, ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
      (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) (hΦ : Φ.IsReal),
      κ (KR.mk ⟨RGHilb.of (H ⊗ᴴ[A] A), Φ, hΦ⟩) =
        rcayleyClass (RGHilb.of (H ⊗ᴴ[B] F)) (isReal_suspCycleHom hd H hΦ) := by
  obtain ⟨U, hU⟩ := exists_isReal_stdHilbTensorUnitary A
  obtain ⟨w, hw⟩ := exists_isReal_stabilization_standard (A := ℂ)
  refine ⟨KR.liftStandardHom (fun φ hφ => rstdClass hd hU hφ)
    (fun φ φ' hφ hφ' h => rstdClass_eq_of_rstandardEquiv hd hU hφ hφ' h)
    (isReal_stdSumUnitary hU hw) (fun φ φ' hφ hφ' => rstdClass_add hd hU hw hφ hφ'),
    fun H _ Φ hΦ => ?_⟩
  obtain ⟨v, hv⟩ := exists_isReal_evenIsometry_stdHilb H
  have hj := hU.toIsometry.comp (isReal_isometryTensor A A hv)
  have hm : KR.mk ⟨RGHilb.of (H ⊗ᴴ[A] A), Φ, hΦ⟩ =
      KR.mk (RCycle.standard ((isReal_embCompacts hj).comp hΦ)) :=
    KR.mk_eq_mk.2 ((RCycle.EssEmb.refl _).equiv ⟨_, hj, fun _ => rfl⟩)
  rw [hm, KR.liftStandardHom_mk_standard]
  exact rstdClass_isometryTensor hd hU H hv hΦ

/-- The homomorphism `d_* : KR(A) → KR(B)` induced by a Real suspended asymptotic morphism. -/
def rsuspKMap {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) : KR A →+ KR B :=
  (exists_rsuspKMap hd).choose

/-- The defining formula `d_*[H ⊗ A, Φ] = [H ⊗ F, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄`. -/
theorem rsuspKMap_mk {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) (H : RGHilb ℂ)
    [TopologicalSpace.SeparableSpace H] (Φ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) (hΦ : Φ.IsReal) :
    rsuspKMap hd (KR.mk ⟨RGHilb.of (H ⊗ᴴ[A] A), Φ, hΦ⟩) =
      rcayleyClass (RGHilb.of (H ⊗ᴴ[B] F)) (isReal_suspCycleHom hd H hΦ) :=
  (exists_rsuspKMap hd).choose_spec H Φ hΦ

/-- Every class in `KR(A)` is represented on `ℓ̂² ⊗ A`. -/
theorem KR.exists_mk_stdHilbTensor (x : KR A) :
    ∃ (Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A)) (hΦ : Φ.IsReal),
      x = KR.mk ⟨RGHilb.of (StdHilb ⊗ᴴ[A] A), Φ, hΦ⟩ := by
  obtain ⟨φ, hφ, rfl⟩ := KR.exists_mk_standard x
  obtain ⟨U, hU⟩ := exists_isReal_stdHilbTensorUnitary A
  have hj := hU.symm.toIsometry
  exact ⟨_, (isReal_embCompacts hj).comp hφ,
    KR.mk_eq_mk.2 ((RCycle.EssEmb.refl _).equiv ⟨_, hj, fun _ => rfl⟩)⟩

/-- Uniqueness: `d_*` is determined by the formula on Real cycles with carrier `ℓ̂² ⊗ A`. -/
theorem rsuspKMap_unique {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) (κ : KR A →+ KR B)
    (h : ∀ (Φ : 𝒮 →⋆ᵍ 𝒦[A](StdHilb ⊗ᴴ[A] A)) (hΦ : Φ.IsReal),
      κ (KR.mk ⟨RGHilb.of (StdHilb ⊗ᴴ[A] A), Φ, hΦ⟩) =
        rcayleyClass (RGHilb.of (StdHilb ⊗ᴴ[B] F))
          (isReal_suspCycleHom hd (RGHilb.of StdHilb) hΦ)) :
    κ = rsuspKMap hd := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  exact (h Φ hΦ).trans (rsuspKMap_mk hd (RGHilb.of StdHilb) Φ hΦ).symm

/-- The forgetful map intertwines `d_*` on `KR` and on `K`. -/
theorem forget_rsuspKMap {d : SuspAsymptoticHom A 𝒦[B](F)} (hd : d.IsReal) (x : KR A) :
    KR.forget (rsuspKMap hd x) = suspKMap d (KR.forget x) := by
  obtain ⟨Φ, hΦ, rfl⟩ := KR.exists_mk_stdHilbTensor x
  rw [rsuspKMap_mk hd (RGHilb.of StdHilb) Φ hΦ, forget_rcayleyClass]
  exact (suspKMap_mk d (GHilb.of StdHilb) Φ).symm

end Unified

end IndexTheory.Real
