/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.CliffordCoefficients
public import IndexTheory.Real.DiracCalc
public import IndexTheory.Real.Inverse
public import IndexTheory.Bott.BottFamily

@[expose] public section

/-!
# Real Bott families and the Real Bott maps `β`

Vault: `definitions/clifford_bott_family.md`, `statements/clifford_bott_family_properties.md`
(Real versions).

* Real Clifford systems (`τ δ_j τ = δ_j`, e.g. `c₊(e_j)` on `Λ_k`) have Real calculus
  `g ↦ g(d(ξ))` (`isReal_cliffHom`).
* `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}` and `𝗃_F` are Real (real wedge coefficients).
* `β^k Θ` is Real for Real `Θ` (`isReal_cliffBottFamily`).
* `rcliffBottHom k l A : KR(𝒞_l ⊗̂ A) → KR(𝒞_{k+l} ⊗̂ A)` and
  `rcliffBottHom0 k A : KR(A) → KR(𝒞_k ⊗̂ A)` by Real descent, with
  `β[Θ] = [β^k Θ]`, uniqueness, and compatibility with the plain maps.
-/

noncomputable section

open ComplexConjugate
open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V stdVec)
open Exterior (conjΛ isRealOp_cPlus)

universe u

/-! ### Real Clifford systems -/

section CliffSystem

variable {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] [RealStructure C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule C F] [RealHilbertModule C F]

/-- A Clifford system is **Real** if `τ δ_j τ = δ_j`. -/
def _root_.IndexTheory.Bott.CliffordSystem.IsReal (δ : CliffordSystem k C F) : Prop :=
  ∀ j, realConj (δ.δ j) = δ.δ j

lemma realConj_dOp {δ : CliffordSystem k C F} (hδ : δ.IsReal) (ξ : Bott.Rk k) :
    realConj (δ.dOp ξ) = δ.dOp ξ := by
  rw [CliffordSystem.dOp, realConj_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realConj_smul, hδ j, Complex.conj_ofReal]

/-- The calculus `g ↦ g(d(ξ))` of a Real Clifford system is Real. -/
theorem isReal_cliffHom {δ : CliffordSystem k C F} (hδ : δ.IsReal) (ξ : Bott.Rk k) :
    (δ.cliffHom ξ).IsReal := fun g => by
  rw [CliffordSystem.cliffHom_apply, CliffordSystem.cliffHom_apply, CliffordSystem.cliffFun,
    CliffordSystem.cliffFun, realConj_add, realConj_smul, realConj_smul,
    realConj_one_adjointable, realConj_dOp hδ, realConj_spectral]
  simp only [KTheory.evenPart, KTheory.oddPart, SpectralAlgebra.star_apply, map_div₀,
    map_add, map_sub, map_mul, map_inv₀, Complex.conj_ofReal, map_ofNat, Complex.star_def]

end CliffSystem

/-! ### The Clifford system `c₊(e_j)` on `Λ_k` and the unitary `𝗃` -/

section Ext

variable {k l : ℕ}

lemma isReal_cliffBottCliffSystem : (cliffBottCliffSystem k).IsReal := fun j =>
  Adjointable.ext fun x => by
    rw [realConj_adjointable_apply]
    change conjΛ (Analysis.OscFactor.cSym k (stdVec j) (conjΛ (show Analysis.Exterior.Λ k from x)))
      = Analysis.OscFactor.cSym k (stdVec j) (show Analysis.Exterior.Λ k from x)
    rw [show Analysis.OscFactor.cSym k = Analysis.Exterior.cPlus k from rfl, isRealOp_cPlus,
      Exterior.conjΛ_conjΛ]

lemma conjΛ_sumMap_tmul (a : Analysis.Exterior.Λ k) (b : Analysis.Exterior.Λ l) :
    conjΛ (Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul a b)) =
      Analysis.Exterior.sumMap k l (Analysis.Exterior.tmul (conjΛ a) (conjΛ b)) := by
  ext K
  simp only [Exterior.conjΛ_apply, Analysis.Exterior.sumMap,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  generalize (Analysis.Exterior.finsetSumEquiv k l).symm K = p
  obtain ⟨I, J⟩ := p
  simp [Analysis.Exterior.tmul_apply]

variable (k l) in
/-- `𝗃 : Λ_k ⊗ Λ_l ≅ Λ_{k+l}` is Real. -/
lemma isReal_cliffBottSumUnitary : (cliffBottSumUnitary k l).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom ℂ (ExtH l))
    (cliffBottSumUnitary k l).toLinearMap (cliffBottSumUnitary k l).toIsometry.continuous
    fun a b => by
      change cliffBottSumUnitary k l (HilbTensor.tmul ℂ _ _) =
        realOp (A := ℂ) (cliffBottSumUnitary k l (HilbTensor.tmul ℂ a b))
      rw [cliffBottSumUnitary_tmul', cliffBottSumUnitary_tmul']
      exact (conjΛ_sumMap_tmul _ _).symm

variable (k l) in
lemma isReal_cliffBottSumTensor (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [RealStructure A] (F : Type u) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
    [GradedHilbertModule A F] [RealHilbertModule A F] :
    (cliffBottSumTensor A F k l).IsReal :=
  (isReal_hilbAssoc A (ExtH k) (ExtH l) F).symm.trans
    (InteriorTensor.isReal_unitaryTensor (scalarHom A F) (isReal_cliffBottSumUnitary k l))

end Ext

/-! ### The Bott family -/

section Family

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] {k l : ℕ}
variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G] [RealHilbertModule A G]

lemma isReal_cliffBottLeft (x : V k) : (cliffBottLeft A G x).IsReal :=
  (isReal_tensorOne (B := A) (ExtH k) G).comp (isReal_cliffHom isReal_cliffBottCliffSystem x)

lemma isReal_cliffBottSumHom (x : V k) {φ : 𝒮 →⋆ᵍ 𝓛[A](G)} (hφ : φ.IsReal) :
    (cliffBottSumHom x φ).IsReal :=
  isReal_gradedSum _ (isReal_cliffBottLeft x) ((isReal_oneTensor (B := A) (ExtH k) G).comp hφ)

variable {H : RGHilb ℂ}

lemma isReal_cliffBottFiber {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) (y : V l) :
    (cliffBottFiber Θ y).IsReal :=
  (GradedHom.IsRealHom.out : (cliffCompacts H.toGHilb A l).incl.IsReal).comp
    ((isReal_C0ev y).comp hΘ)

lemma isReal_cliffBottValueAt {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) (x : V k)
    (y : V l) : (cliffBottValueAt k Θ x y).IsReal :=
  (isReal_unitaryConj (isReal_cliffBottSumTensor k l A (H ⊗ᴴ[A] A))).comp
    (isReal_cliffBottSumHom x (isReal_cliffBottFiber hΘ y))

variable (k) in
/-- **The Bott family of a Real family is Real.** -/
theorem isReal_cliffBottFamily {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    (cliffBottFamily k Θ).IsReal := fun f =>
  ZeroAtInftyContinuousMap.ext fun z => GradedSubalgebra.incl_injective <|
    (incl_cliffBottFamily_apply' Θ (realConj f) z).trans
      (isReal_cliffBottValueAt hΘ (cliffBottSplitL z) (cliffBottSplitR z) f)

end Family

/-! ### The Real Bott maps -/

section Maps

variable (k l : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A]

variable {l} in
/-- `Θ ↦ [β^k Θ]`, the assignment to be descended. -/
def rbottJ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H.toGHilb A l)
    (hΘ : Θ.IsReal) : KR (cliffCoeffAlg A (k + l)) :=
  rcliffFamilyClass H (isReal_cliffBottFamily k hΘ)

variable {k l A}

lemma rbottJ_congr {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    {Θ Θ' : CliffFamily H.toGHilb (A := A) l} (h : Θ = Θ') (hΘ : Θ.IsReal) (hΘ' : Θ'.IsReal) :
    rbottJ k A H Θ hΘ = rbottJ k A H Θ' hΘ' := by subst h; rfl

lemma rcliffFamilyClass_congr {H : RGHilb ℂ} {m : ℕ}
    {Θ Θ' : CliffFamily H.toGHilb A m} (h : Θ = Θ') (hΘ : Θ.IsReal) (hΘ' : Θ'.IsReal) :
    rcliffFamilyClass H hΘ = rcliffFamilyClass H hΘ' := by subst h; rfl

set_option maxHeartbeats 1000000 in
-- unfolds the Real cycle on the transported family
lemma rbottJ_conj {H H' : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    [TopologicalSpace.SeparableSpace H'] {w : EvenUnitary ℂ H H'} (hw : w.IsReal)
    {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal)
    (hΘ' : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w Θ).IsReal) :
    rbottJ k A H' _ hΘ' = rbottJ k A H Θ hΘ := by
  have e := cliffBottFamily_conj (k := k) (H := H.toGHilb) (H' := H'.toGHilb) w Θ
  have h1 : (cliffFamilyConj (H := H.toGHilb) (H' := H'.toGHilb) w
      (cliffBottFamily k Θ)).IsReal :=
    (congrArg (fun φ => GradedHom.IsReal φ) e).mp (isReal_cliffBottFamily k hΘ')
  exact (rcliffFamilyClass_congr e _ h1).trans
    (rcliffFamilyClass_conj hw (isReal_cliffBottFamily k hΘ) h1)

lemma rbottJ_homotopy (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H]
    (Θ : unitInterval → CliffFamily H.toGHilb A l) (hΘ : ∀ f, Continuous fun s => Θ s f)
    (hr : ∀ s, (Θ s).IsReal) : rbottJ k A H (Θ 0) (hr 0) = rbottJ k A H (Θ 1) (hr 1) :=
  rcliffFamilyClass_eq_of_homotopy H (fun s => cliffBottFamily k (Θ s))
    (continuous_cliffBottFamily Θ hΘ) (fun s => isReal_cliffBottFamily k (hr s))

set_option maxHeartbeats 4000000 in
-- the defeq checks between `H.sum H'` and the direct-sum module structures are slow
lemma rbottJ_sum {H H' : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    [TopologicalSpace.SeparableSpace H'] [TopologicalSpace.SeparableSpace (H.sum H')]
    {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal)
    {Θ' : CliffFamily H'.toGHilb A l} (hΘ' : Θ'.IsReal)
    (hs : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ').IsReal) :
    rbottJ k A (H.sum H') _ hs = rbottJ k A H Θ hΘ + rbottJ k A H' Θ' hΘ' := by
  have e := cliffBottFamily_sum (k := k) (H := H.toGHilb) (H' := H'.toGHilb) Θ Θ'
  have hb := isReal_cliffBottFamily (H := H.sum H') k hs
  have h1 : (cliffFamilySum (H := H.toGHilb) (H' := H'.toGHilb) (cliffBottFamily k Θ)
      (cliffBottFamily k Θ')).IsReal := (congrArg (fun φ => GradedHom.IsReal φ) e).mp hb
  have h2 := rcliffFamilyClass_congr (H := H.sum H') e hb h1
  have h3 := rcliffFamilyClass_sum (isReal_cliffBottFamily k hΘ) (isReal_cliffBottFamily k hΘ') h1
  unfold rbottJ
  exact h2.trans h3

lemma rbottJ_zero (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H] :
    rbottJ k A H (0 : CliffFamily H.toGHilb A l) isReal_zeroHom = 0 :=
  (rcliffFamilyClass_congr (cliffBottFamily_zero (k := k) (H := H.toGHilb) (A := A) (l := l)) _
    isReal_zeroHom).trans (rcliffFamilyClass_zero H)

variable (k l A)

theorem existsUnique_rcliffBottHom :
    ∃! J : KR (cliffCoeffAlg A l) →+ KR (cliffCoeffAlg A (k + l)),
      ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H.toGHilb A l)
        (hΘ : Θ.IsReal), J (rcliffFamilyClass H hΘ) = rbottJ k A H Θ hΘ :=
  rcliffFamilyClass_descent (rbottJ k A) (fun _ _ _ _ _ hw _ hΘ hΘ' => rbottJ_conj hw hΘ hΘ')
    (fun H _ Θ hΘ hr => rbottJ_homotopy H Θ hΘ hr)
    (fun _ _ _ _ _ _ hΘ _ hΘ' hs => rbottJ_sum hΘ hΘ' hs) (fun H _ => rbottJ_zero H)

/-- Real `β^k_{l,A} : KR(𝒞_l ⊗̂ A) → KR(𝒞_{k+l} ⊗̂ A)`. -/
def rcliffBottHom : KR (cliffCoeffAlg A l) →+ KR (cliffCoeffAlg A (k + l)) :=
  (existsUnique_rcliffBottHom k l A).exists.choose

variable {k l A}

theorem rcliffBottHom_rcliffFamilyClass {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    {Θ : CliffFamily H.toGHilb A l} (hΘ : Θ.IsReal) :
    rcliffBottHom k l A (rcliffFamilyClass H hΘ) =
      rcliffFamilyClass H (isReal_cliffBottFamily k hΘ) :=
  (existsUnique_rcliffBottHom k l A).exists.choose_spec H Θ hΘ

variable (k A) in
theorem existsUnique_rcliffBottHom0 :
    ∃! J : KR A →+ KR (cliffCoeffAlg A (k + 0)),
      ∀ (H : RGHilb ℂ) [TopologicalSpace.SeparableSpace H] (Θ : CliffFamily H.toGHilb A 0)
        (hΘ : Θ.IsReal), J (rcliffFamilyClass0 H hΘ) = rbottJ k A H Θ hΘ :=
  rcliffFamilyClass0_descent (rbottJ k A) (fun _ _ _ _ _ hw _ hΘ hΘ' => rbottJ_conj hw hΘ hΘ')
    (fun H _ Θ hΘ hr => rbottJ_homotopy H Θ hΘ hr)
    (fun _ _ _ _ _ _ hΘ _ hΘ' hs => rbottJ_sum hΘ hΘ' hs) (fun H _ => rbottJ_zero H)

variable (k A) in
/-- Real `β^k_{0,A} : KR(A) → KR(𝒞_k ⊗̂ A)`. -/
def rcliffBottHom0 : KR A →+ KR (cliffCoeffAlg A k) :=
  (existsUnique_rcliffBottHom0 k A).exists.choose

theorem rcliffBottHom0_rcliffFamilyClass0 {H : RGHilb ℂ} [TopologicalSpace.SeparableSpace H]
    {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal) :
    rcliffBottHom0 k A (rcliffFamilyClass0 H hΘ) =
      rcliffFamilyClass H (isReal_cliffBottFamily k hΘ) :=
  (existsUnique_rcliffBottHom0 k A).exists.choose_spec H Θ hΘ

/-- `forget ∘ β = β ∘ forget` (for `l = 0`). -/
theorem forget_rcliffBottHom0 (x : KR A) :
    KR.forget (rcliffBottHom0 k A x) = cliffBottHom0 k A (KR.forget x) := by
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass0_surjective A x
  rw [rcliffBottHom0_rcliffFamilyClass0, forget_rcliffFamilyClass, forget_rcliffFamilyClass0,
    cliffBottHom0_cliffFamilyClass0]

theorem forget_rcliffBottHom (x : KR (cliffCoeffAlg A l)) :
    KR.forget (rcliffBottHom k l A x) = cliffBottHom k l A (KR.forget x) := by
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass_surjective A l x
  rw [rcliffBottHom_rcliffFamilyClass, forget_rcliffFamilyClass, forget_rcliffFamilyClass,
    cliffBottHom_cliffFamilyClass]

end Maps

end IndexTheory.Real
