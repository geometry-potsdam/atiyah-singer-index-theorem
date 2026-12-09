/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.InteriorTensor
public import IndexTheory.HilbertModules.InteriorTensorIso
public import IndexTheory.HilbertModules.Isometries

@[expose] public section

/-!
# Realness of the canonical maps between interior tensor products

Vault: `statements/interior_tensor_product_maps.md`, items 1–4 (Real version): the plain even
unitaries

1. `idUnitary : E ⊗_id A ≅ E`, `e ⊗ a ↦ e a`,
2. `compUnitary : (E ⊗_ψ B) ⊗_χ C ≅ E ⊗_{χψ} C`, `(e ⊗ b) ⊗ c ↦ e ⊗ χ(b) c`,
3. `sumUnitary : (E ⊕ E') ⊗_ι F ≅ (E ⊗_ι F) ⊕ (E' ⊗_ι F)`,
4. `unitaryTensor ι W = W ⊗ 1` for a Real even unitary `W`,

are Real. All four follow from `InteriorTensor.realOp_comm_of_tmul`: a continuous `ℂ`-linear map
out of `E ⊗_ι F` into a Real module commutes with the Real structures as soon as it does on simple
tensors (the plain `ext_of_tmul`, applied to maps into the conjugate module).
-/

open scoped RightActions TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj InteriorTensor

/-! ### Real homomorphisms -/

section IsRealHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [Grading A] [Grading B] [Grading C]
  [RealStructure A] [RealStructure B] [RealStructure C]

instance isRealHom_id : (GradedHom.id A).IsRealHom := ⟨GradedHom.isReal_id⟩

instance isRealHom_comp (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) [hχ : χ.IsRealHom] [hψ : ψ.IsRealHom] :
    (χ.comp ψ).IsRealHom :=
  ⟨hχ.out.comp hψ.out⟩

end IsRealHom

variable {A B C D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B] [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] [RealStructure C] [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [Grading D] [RealStructure D]

/-! ### Maps out of interior tensor products -/

namespace InteriorTensor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F] [RealHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F)) [ι.IsRealHom]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Dᵐᵒᵖ G] [CStarModule Dᵐᵒᵖ G]
  [GradedHilbertModule D G] [RealHilbertModule D G]

/-- A continuous `ℂ`-linear map `f` out of `E ⊗_ι F` into a Real module commutes with the Real
structures if `f (τx ⊗ τy) = τ (f (x ⊗ y))` for all simple tensors. -/
lemma realOp_comm_of_tmul (f : E ⊗_[ι] F →ₗ[ℂ] G) (hf : Continuous f)
    (h : ∀ x y, f (tmul ι (realOp (A := A) x) (realOp (A := B) y)) =
      realOp (A := D) (f (tmul ι x y))) (u : E ⊗_[ι] F) :
    f (realOp (A := B) u) = realOp (A := D) (f u) := by
  have key := ext_of_tmul ι (ofSemilinear (f.comp (realOp (A := B))))
    (ofSemilinear ((realOp (A := D)).comp f))
    (continuous_toConj.comp (hf.comp continuous_realOp))
    (continuous_toConj.comp (continuous_realOp.comp hf)) fun x y => by
      simp only [ofSemilinear_apply, LinearMap.comp_apply, realOp_tmul, h]
  exact congrArg ofConj (LinearMap.congr_fun key u)

/-! #### Item 4: `W ⊗ 1` -/

variable {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E'] [RealHilbertModule A E']

/-- Vault `interior_tensor_product_maps`, item 4 (Real version): `W ⊗ 1` is Real for Real `W`. -/
lemma isReal_unitaryTensor {W : EvenUnitary A E E'} (hW : W.IsReal) :
    (unitaryTensor ι W (F := F)).IsReal :=
  realOp_comm_of_tmul ι (unitaryTensor ι W).toLinearMap (unitaryTensor ι W).toIsometry.continuous
    fun x y => by
      change unitaryTensor ι W _ = realOp (A := B) (unitaryTensor ι W _)
      rw [unitaryTensor_tmul, unitaryTensor_tmul, hW, realOp_tmul]

/-! #### Item 3: direct sums -/

/-- Vault `interior_tensor_product_maps`, item 3 (Real version). -/
lemma isReal_sumUnitary : (sumUnitary ι (E := E) (E' := E')).IsReal :=
  realOp_comm_of_tmul ι (sumUnitary ι).toLinearMap (sumUnitary ι).toIsometry.continuous
    fun x y => by
      change sumUnitary ι _ = realOp (A := B) (sumUnitary ι _)
      simp only [sumUnitary, unitary_apply, lift_tmul, sumLinear_tmul]
      rw [realOp_directSum]
      ext <;> simp [realOp_directSum]

end InteriorTensor

/-! #### Item 1: `E ⊗_id A ≅ E` -/

section Id

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]

/-- Vault `interior_tensor_product_maps`, item 1 (Real version). -/
lemma isReal_idUnitary : (idUnitary A E).IsReal :=
  realOp_comm_of_tmul (leftMulHom.comp (GradedHom.id A)) (idUnitary A E).toLinearMap
    (idUnitary A E).toIsometry.continuous fun e a => by
      change idUnitary A E _ = realOp (A := A) (idUnitary A E _)
      rw [idUnitary_tmul, idUnitary_tmul, RealHilbertModule.realOp_smul_op, realOp_self]

end Id

/-! #### Item 2: associativity -/

section Comp

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
variable (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) [χ.IsRealHom] [ψ.IsRealHom]

lemma compMap_realOp (ξ : E ⊗_[leftMulHom.comp ψ] B) :
    compMap E χ ψ (realOp (A := B) ξ) = realOp (A := C) (compMap E χ ψ ξ) :=
  realOp_comm_of_tmul (leftMulHom.comp ψ) (compMap E χ ψ).toLinearMap (compMap E χ ψ).continuous
    (fun e b => by
      change compMap E χ ψ _ = realOp (A := C) (compMap E χ ψ _)
      rw [compMap_tmul, compMap_tmul, realOp_tmul, realOp_self,
        (GradedHom.IsRealHom.out : χ.IsReal) b, realOp_self])
    ξ

/-- Vault `interior_tensor_product_maps`, item 2 (Real version). -/
lemma isReal_compUnitary : (compUnitary E χ ψ).IsReal :=
  realOp_comm_of_tmul (leftMulHom.comp χ) (compUnitary E χ ψ).toLinearMap
    (compUnitary E χ ψ).toIsometry.continuous fun ξ c => by
      change compUnitary E χ ψ _ = realOp (A := C) (compUnitary E χ ψ _)
      rw [compUnitary_tmul, compUnitary_tmul, compMap_realOp, RealHilbertModule.realOp_smul_op,
        realOp_self]

end Comp

end IndexTheory.Real
