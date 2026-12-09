/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.CliffordAlgebra
public import IndexTheory.Real.FunctionModules
public import IndexTheory.Bott.CliffordFamilies

@[expose] public section

/-!
# The Real Clifford bridge

Vault: `statements/clifford_bridge.md` (Real version).

* `realOp_comm_of_dense`: a continuous linear map commuting with the conjugations on a set with
  dense span commutes with them everywhere (used for unitaries on nested tensor products,
  checked on `(ξ ⊗ b) ⊗ g`).
* The multiplication unitary `(K ⊗ D) ⊗_ι G ≅ K ⊗ G`, the flip `H₁ ⊗ (H₂ ⊗ F) ≅ H₂ ⊗ (H₁ ⊗ F)`,
  `S ↦ S ⊗ 1`, `κ_H`, `T ↦ (T_x)_x` and the Clifford bridge `Θ_H` (and its inverse) are Real.
-/

open scoped ZeroAtInfty ComplexOrder RightActions ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott

/-! ### Commuting with the conjugations on a dense set -/

lemma realOp_comm_of_dense {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (f : M →ₗ[ℂ] N) (hf : Continuous f)
    (τM : M →ₗ⋆[ℂ] M) (hτM : Continuous τM) (τN : N →ₗ⋆[ℂ] N) (hτN : Continuous τN)
    {S : Set M} (hS : Dense (Submodule.span ℂ S : Set M)) (h : ∀ x ∈ S, f (τM x) = τN (f x))
    (u : M) : f (τM u) = τN (f u) := by
  let P : Submodule ℂ M :=
    { carrier := {u | f (τM u) = τN (f u)}
      add_mem' := fun {a b} (ha : f (τM a) = τN (f a)) (hb : f (τM b) = τN (f b)) =>
        show f (τM (a + b)) = τN (f (a + b)) by rw [map_add, map_add, ha, hb, map_add, map_add]
      zero_mem' := show f (τM 0) = τN (f 0) by simp
      smul_mem' := fun c a (ha : f (τM a) = τN (f a)) =>
        show f (τM (c • a)) = τN (f (c • a)) by
          rw [τM.map_smulₛₗ, map_smul, ha, map_smul, τN.map_smulₛₗ] }
  have hP : IsClosed (P : Set M) :=
    isClosed_eq (hf.comp hτM) (hτN.comp hf)
  have hle : Submodule.span ℂ S ≤ P := Submodule.span_le.2 h
  exact closure_minimal hle hP (hS u)

/-! ### Nested interior tensor products -/

section Nested

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] [RealStructure C]
variable {E F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F] [RealHilbertModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F'] [CStarModule Cᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule C F'] [RealHilbertModule C F']
variable (ι : A →⋆ᵍ 𝓛[B](F)) [ι.IsRealHom] (κ : B →⋆ᵍ 𝓛[C](F')) [κ.IsRealHom]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Cᵐᵒᵖ G] [CStarModule Cᵐᵒᵖ G]
  [GradedHilbertModule C G] [RealHilbertModule C G]

/-- A continuous linear map out of `(E ⊗_ι F) ⊗_κ F'` commutes with the conjugations if it does on
the simple tensors `(x ⊗ y) ⊗ z`. -/
lemma realOp_comm_of_tmul_tmul (f : (E ⊗_[ι] F) ⊗_[κ] F' →ₗ[ℂ] G) (hf : Continuous f)
    (h : ∀ x y z, f (InteriorTensor.tmul κ (InteriorTensor.tmul ι (realOp (A := A) x)
      (realOp (A := B) y)) (realOp (A := C) z)) =
        realOp (A := C) (f (InteriorTensor.tmul κ (InteriorTensor.tmul ι x y) z)))
    (u : (E ⊗_[ι] F) ⊗_[κ] F') : f (realOp (A := C) u) = realOp (A := C) (f u) :=
  realOp_comm_of_dense f hf (realOp (A := C)) continuous_realOp (realOp (A := C)) continuous_realOp
    (InteriorTensor.dense_span_tmul_tmul_left ι κ) (by
      rintro _ ⟨⟨x, y, z⟩, rfl⟩
      change f (realOp (A := C) (InteriorTensor.tmul κ (InteriorTensor.tmul ι x y) z)) = _
      rw [InteriorTensor.realOp_tmul, InteriorTensor.realOp_tmul]
      exact h x y z) u

end Nested

/-! ### Hilbert-space tensor identities -/

section HilbIdentities

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [SMul ℂᵐᵒᵖ H₁]
  [CStarModule ℂᵐᵒᵖ H₁] [CompleteSpace H₁] [GradedHilbertModule ℂ H₁] [RealHilbertModule ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [SMul ℂᵐᵒᵖ H₂] [CStarModule ℂᵐᵒᵖ H₂]
  [CompleteSpace H₂] [GradedHilbertModule ℂ H₂] [RealHilbertModule ℂ H₂]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]

/-- The flip `H₁ ⊗ H₂ ≅ H₂ ⊗ H₁`, `ξ ⊗ η ↦ η ⊗ ξ₀ + γη ⊗ ξ₁`, is Real. -/
lemma isReal_hilbFlip : (HilbTensor.hilbFlip H₁ H₂).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom ℂ H₂) (HilbTensor.hilbFlip H₁ H₂).toLinearMap
    (HilbTensor.hilbFlip H₁ H₂).toIsometry.continuous fun ξ η => by
      change HilbTensor.hilbFlip H₁ H₂ (HilbTensor.tmul ℂ _ _) =
        realOp (A := ℂ) (HilbTensor.hilbFlip H₁ H₂ (HilbTensor.tmul ℂ ξ η))
      rw [HilbTensor.hilbFlip_tmul, HilbTensor.hilbFlip_tmul, map_add, realOp_hilbTensor_tmul,
        realOp_hilbTensor_tmul, realOp_evenProj, realOp_oddProj,
        RealHilbertModule.realOp_gradingOp]

/-- The associativity unitary `(H₁ ⊗ H₂) ⊗ F ≅ H₁ ⊗ (H₂ ⊗ F)` is Real. -/
lemma isReal_hilbAssoc : (HilbTensor.assoc B H₁ H₂ F).IsReal :=
  realOp_comm_of_tmul_tmul (scalarHom ℂ H₂) (scalarHom B F)
    (HilbTensor.assoc B H₁ H₂ F).toLinearMap (HilbTensor.assoc B H₁ H₂ F).toIsometry.continuous
    fun ξ η x => by
      change HilbTensor.assoc B H₁ H₂ F (HilbTensor.tmul B (HilbTensor.tmul ℂ _ _) _) =
        realOp (A := B) (HilbTensor.assoc B H₁ H₂ F (HilbTensor.tmul B (HilbTensor.tmul ℂ ξ η) x))
      rw [HilbTensor.assoc_tmul_tmul, HilbTensor.assoc_tmul_tmul, realOp_hilbTensor_tmul,
        realOp_hilbTensor_tmul]

/-- The flip `H₁ ⊗ (H₂ ⊗ F) ≅ H₂ ⊗ (H₁ ⊗ F)` is Real. -/
lemma isReal_flipUnitary : (HilbTensor.flipUnitary B H₁ H₂ F).IsReal :=
  (isReal_hilbAssoc B H₁ H₂ F).symm.trans
    ((InteriorTensor.isReal_unitaryTensor (scalarHom B F) (isReal_hilbFlip H₁ H₂)).trans
      (isReal_hilbAssoc B H₂ H₁ F))

end HilbIdentities

/-! ### The multiplication unitary and `κ` -/

section Kappa

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
  [RealStructure D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G] [RealHilbertModule A G]
variable (ι : D →⋆ᵍ 𝓛[A](G)) [hιr : ι.IsRealHom]
variable (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
variable (hιK : ∀ d, ι d ∈ 𝒦[A](G))
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K] [RealHilbertModule ℂ K]

lemma realOp_apply_of_isReal (d : D) (g : G) :
    ι (realConj d) (realOp (A := A) g) = realOp (A := A) (ι d g) := by
  rw [hιr.out d, realConj_adjointable_apply, RealHilbertModule.realOp_realOp]

/-- The multiplication unitary `(K ⊗ D) ⊗_ι G ≅ K ⊗ G` is Real. -/
lemma isReal_nondegMulUnitary : (nondegMulUnitary ι hι K).IsReal :=
  realOp_comm_of_tmul_tmul (scalarHom D D) ι (nondegMulUnitary ι hι K).toLinearMap
    (nondegMulUnitary ι hι K).toIsometry.continuous fun ξ d g => by
      change nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D _ _) _) =
        realOp (A := A) (nondegMulUnitary ι hι K
          (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d) g))
      rw [nondegMulUnitary_tmul_tmul, nondegMulUnitary_tmul_tmul, realOp_self,
        realOp_apply_of_isReal, realOp_hilbTensor_tmul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule D E] [RealHilbertModule D E]

lemma isReal_compactsTensorOne : (compactsTensorOne (E := E) ι hιK).IsReal := fun S =>
  Subtype.ext (InteriorTensor.realConj_tensorOne ι (S : 𝓛[D](E))).symm

lemma isReal_nondegKappa : (nondegKappa ι hι hιK K).IsReal :=
  (isReal_embCompacts (isReal_nondegMulUnitary ι hι K).toIsometry).comp
    (isReal_compactsTensorOne ι hιK)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E']
  [CStarModule Aᵐᵒᵖ E'] [CompleteSpace E'] [GradedHilbertModule A E'] [RealHilbertModule A E']

lemma isReal_nondegKappaW {W : EvenUnitary A (K ⊗ᴴ[A] G) E'} (hW : W.IsReal) :
    (nondegKappaW ι hι hιK K W).IsReal :=
  (isReal_embCompacts hW.toIsometry).comp (isReal_nondegKappa ι hι hιK K)

end Kappa

/-! ### The Clifford bridge -/

section Bridge

variable (H : RGHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] [RealStructure A] (m : ℕ)

lemma isReal_cliffKappaK : (cliffKappaK H.toGHilb A m).IsReal :=
  isReal_nondegKappaW (cliffCoeff A m).incl _ _ H
    (isReal_flipUnitary A H (ExtH m) A)

lemma isReal_cliffKappa : (cliffKappa H.toGHilb A m).IsReal := fun S =>
  GradedSubalgebra.incl_injective (by
    change ((cliffKappaK H.toGHilb A m (realConj S) : 𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) :
        𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) =
      realConj ((cliffKappaK H.toGHilb A m S : 𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A))) :
        𝓛[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)))
    exact congrArg Subtype.val (isReal_cliffKappaK H A m S))

lemma isReal_cliffStdFamily : (cliffStdFamily H.toGHilb A m).IsReal :=
  isReal_famInv.comp (isReal_embCompacts (isReal_stdUnitary H).toIsometry)

/-- Vault `clifford_bridge` (Real version): the Clifford bridge `Θ_H` is Real. -/
lemma isReal_cliffBridge : (cliffBridge H.toGHilb A m).IsReal :=
  (isReal_C0map (isReal_cliffKappa H A m)).comp (isReal_cliffStdFamily H A m)

lemma isReal_cliffBridgeInv : (cliffBridgeInv H.toGHilb A m).IsReal :=
  isReal_gradedHomInv _ (isReal_cliffBridge H A m)

end Bridge

end IndexTheory.Real
