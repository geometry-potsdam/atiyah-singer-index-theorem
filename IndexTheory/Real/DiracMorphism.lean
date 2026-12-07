/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.DiracCalc
public import IndexTheory.Real.CliffordAlgebra
public import IndexTheory.Real.FunctionAlgebrasC0
public import IndexTheory.Real.AsymptoticMorphism
public import IndexTheory.Bott.DiracMorphism

@[expose] public section

/-!
# The Real Dirac morphism

Vault: `statements/dirac_asymptotic_morphism.md` (Real version),
`content/bott_periodicity_guide.md` ("Which conjugation does the Dirac operator need?").

* `M_h` is Real: `τ M_h τ = M_{τ∘h}` (`isReal_mulHom`, by density of `φ ⊗ T`), and so are the
  dilations and `h ↦ [M_{h_t}]`.
* For an anti-Real Clifford system, `f ↦ [f(D_t)]` is Real (`isReal_diracAsymp`).
* The Clifford system `δ_j = i ĉ(e_j) ⊗ 1` is anti-Real, so `d_{n,A}` is Real
  (`isReal_diracMorphism`), and `rdiracKMap = (d_{n,A})_* : KR(𝒞_n ⊗̂ A) → KR(A)`.
-/

noncomputable section

open MeasureTheory ComplexConjugate
open scoped ZeroAtInfty BoundedContinuousFunction ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott HilbTensor
open IndexTheory.Analysis.FourierMult IndexTheory.Real.FourierConj
open Analysis.Exterior (V stdVec)

universe u

variable {k : ℕ}

/-! ### Multiplication operators -/

lemma starConjCLM_mulOp (φ : Rk k →ᵇ ℂ) : starConjCLM (mulOp φ) = mulOp (star φ) :=
  ContinuousLinearMap.ext fun u => by
    refine Lp.ext ?_
    change ((starL2 (mulOp φ (starL2 u)) : L2 k) : Rk k → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_star (mulOp φ (star u)), coeFn_mulOp φ (star u),
      Lp.coeFn_star u, coeFn_mulOp (star φ) u] with x h1 h2 h3 h4
    change _ = _ at h1
    simp only [Pi.star_apply] at h1 h3
    change ((star (mulOp φ (star u)) : L2 k) : Rk k → ℂ) x = _
    rw [h1, h2, h3, h4]
    simp

section Mul

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  [RealStructure C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule C F] [RealHilbertModule C F]

lemma realConj_elem (φ : C₀(Rk k, ℂ)) (T : 𝓛[C](F)) :
    realConj (elem φ T) = elem (star φ) (realConj T) :=
  ZeroAtInftyContinuousMap.ext fun y => by
    rw [realConj_C0_apply, elem_apply, elem_apply, realConj_smul]; rfl

/-- `M_h` is Real: `τ M_h τ = M_{τ ∘ h}`. -/
theorem isReal_mulHom : (mulHom (C := C) (F := F) (k := k)).IsReal := fun h => by
  refine induction_elem (P := fun h : C₀(Rk k, 𝓛[C](F)) =>
      mulHom (C := C) (F := F) (k := k) (realConj h) = realConj (mulHom h)) ?_ ?_ ?_ ?_ ?_ h
  · exact isClosed_eq ((mulHom (C := C) (F := F) (k := k)).continuous.comp continuous_realConj)
      (continuous_realConj.comp (mulHom (C := C) (F := F) (k := k)).continuous)
  · change mulHom (realConj 0) = realConj (mulHom (C := C) (F := F) (k := k) 0)
    rw [realConj_zero, map_zero, realConj_zero]
  · intro a b ha hb
    beta_reduce
    change mulHom (C := C) (F := F) (k := k) (realConj (a + b)) =
      realConj (mulHom (C := C) (F := F) (k := k) (a + b))
    rw [realConj_add, map_add, map_add, ha, hb, realConj_add]
  · intro c a ha
    beta_reduce
    change mulHom (C := C) (F := F) (k := k) (realConj (c • a)) =
      realConj (mulHom (C := C) (F := F) (k := k) (c • a))
    rw [realConj_smul, map_smul, map_smul, ha, realConj_smul]
  · intro φ T _
    beta_reduce
    change mulHom (C := C) (F := F) (k := k) (realConj (elem φ T)) =
      realConj (mulHom (C := C) (F := F) (k := k) (elem φ T))
    rw [realConj_elem, mulHom_elem, mulHom_elem, realConj_mul, realConj_ampl, realConj_idT,
      starConjCLM_mulOp]
    rfl

lemma isReal_dil {D : Type*} [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D] (t : ℝ) :
    (dil (k := k) (D := D) t).IsReal := by
  unfold dil
  split_ifs
  · exact GradedHom.isReal_id
  · exact isReal_C0pullbackHomeomorph _

/-- `h ↦ [M_{h_t}]` is Real. -/
theorem isReal_mulAsymp : (mulAsymp (C := C) (F := F) (k := k)).IsReal :=
  isReal_asymptoticOfHomFamily _ fun t => isReal_mulHom.comp (isReal_dil t)

/-- `f ↦ [f(D_t)]` is Real for an anti-Real Clifford system. -/
theorem isReal_diracAsymp {δ : CliffordSystem k C F} (hδ : δ.IsAntiReal) :
    δ.diracAsymp.IsReal :=
  isReal_asymptoticOfHomFamily _ fun t =>
    isReal_diracCalc hδ (lt_of_lt_of_le one_pos t.2)

end Mul

/-! ### The Dirac morphism `d_{n,A}` -/

section Dirac

variable (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A]

/-- `δ_j = i ĉ(e_j) ⊗ 1` is anti-Real. -/
lemma isAntiReal_diracCliffSystem : (diracCliffSystem n A).IsAntiReal := fun j => by
  rw [diracCliffSystem_δ, realConj_smul, realConj_cliffTensor, Complex.conj_I, neg_smul]

lemma isReal_diracCoeffIncl : (diracCoeffIncl n A).IsReal :=
  isReal_C0map (fun _ => rfl)

/-- **The Dirac morphism is Real**: `𝔄(incl) ∘ d_{n,A}` is the product map of the Real maps
`f ↦ [f(D_t)]` and `h ↦ [M_{h_t}]`, and `𝔄(incl)` is injective and Real. -/
theorem isReal_diracMorphism : (diracMorphism n A).IsReal := fun z => by
  have hspec := diracMorphism_spec n A
  have hl := MaxGradedTensor.isReal_lift (gradedCommute_dirac n A)
    (isReal_diracAsymp (isAntiReal_diracCliffSystem n A))
    (isReal_mulAsymp.comp (isReal_diracCoeffIncl n A))
  refine AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _) ?_
  exact ((GradedHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun hspec (realConj z))).trans
    ((hl z).trans ((congrArg realConj
      ((DFunLike.congr_fun hspec z).symm.trans (GradedHom.comp_apply _ _ _))).trans
      (isReal_asymptoticMap (fun _ => rfl) _).symm))

/-- The Real Dirac module `F_D = L²(ℝⁿ) ⊗ (Λ_n ⊗ A)`. -/
abbrev rdiracModule : RGHilb A := RGHilb.of (diracModule n A)

/-- `(d_{n,A})_* : KR(𝒞_n ⊗̂ A) → KR(A)`. -/
def rdiracKMap : KR (cliffCoeffAlg A n) →+ KR A :=
  rsuspKMap (F := rdiracModule n A) (isReal_diracMorphism n A)

lemma forget_rdiracKMap (x : KR (cliffCoeffAlg A n)) :
    KR.forget (rdiracKMap n A x) = diracKMap n A (KR.forget x) :=
  forget_rsuspKMap _ x

end Dirac

end IndexTheory.Real
