/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.FunctionAlgebrasC0
public import IndexTheory.Real.Amplification
public import IndexTheory.Real.EssentialEmbedding
public import IndexTheory.HilbertModules.FunctionModules

@[expose] public section

/-!
# Real continuous families of Hilbert modules

Vault: `definitions/continuous_family_module.md`, `statements/continuous_families_of_compacts.md`,
`statements/standard_module_over_function_algebra.md` (Real versions, pointwise conjugation).

* `C₀(Y, E)` is a Real graded Hilbert `C₀(Y, A)`-module, `(τ f)(y) = τ_E (f y)`.
* `famHom : C₀(Y, 𝒦_A(E)) ≅ 𝒦_{C₀(Y,A)}(C₀(Y, E))` and its inverse `famInv` are Real; so is the
  standard unitary `H ⊗ C₀(Y, A) ≅ C₀(Y, H ⊗ A)` for a Real Hilbert space `H`.
* `isReal_gradedHomInv`: the inverse of a bijective Real graded ⋆-homomorphism is Real.
-/

open scoped ZeroAtInfty ComplexOrder RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

/-- The inverse of a bijective Real graded ⋆-homomorphism is Real. -/
lemma isReal_gradedHomInv {C D : Type*} [NonUnitalCStarAlgebra C] [Grading C] [RealStructure C]
    [NonUnitalCStarAlgebra D] [Grading D] [RealStructure D] {φ : C →⋆ᵍ D}
    (hφ : Function.Bijective φ) (hr : φ.IsReal) : (gradedHomInv φ hφ).IsReal := fun d =>
  hφ.1 <| by rw [apply_gradedHomInv, hr, apply_gradedHomInv]

variable {Y : Type*} [TopologicalSpace Y]
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E] [RealHilbertModule A E]

/-- The pointwise conjugation of `C₀(Y, E)`. -/
def c0RealOp : C₀(Y, E) →ₗ⋆[ℂ] C₀(Y, E) where
  toFun f :=
    { toFun := fun y => realOp (A := A) (f y)
      continuous_toFun := continuous_realOp.comp f.continuous
      zero_at_infty' := C0.tendsto_zero_of_norm_le f 1 fun y => by
        rw [one_mul, norm_realOp] }
  map_add' f g := ZeroAtInftyContinuousMap.ext fun y => map_add (realOp (A := A)) (f y) (g y)
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun y => (realOp (A := A)).map_smulₛₗ c (f y)

/-- `C₀(Y, E)` is a Real graded Hilbert `C₀(Y, A)`-module (pointwise). -/
instance instRealHilbertModuleC0 : RealHilbertModule (C₀(Y, A)) C₀(Y, E) :=
  RealHilbertModule.ofRealOp c0RealOp
    (fun f => ZeroAtInftyContinuousMap.ext fun y => RealHilbertModule.realOp_realOp (A := A) (f y))
    (fun f b => ZeroAtInftyContinuousMap.ext fun y =>
      RealHilbertModule.realOp_smul_op (A := A) (f y) (b y))
    (fun f g => ZeroAtInftyContinuousMap.ext fun y =>
      RealHilbertModule.hinner_realOp (A := A) (f y) (g y))
    (fun f => ZeroAtInftyContinuousMap.ext fun y =>
      RealHilbertModule.realOp_gradingOp (A := A) (f y))

@[simp] lemma realOp_C0_apply (f : C₀(Y, E)) (y : Y) :
    realOp (A := C₀(Y, A)) f y = realOp (A := A) (f y) := rfl

variable [CompleteSpace E] [T2Space Y] [LocallyCompactSpace Y]

/-- `T ↦ M_T` is Real. -/
lemma isReal_famHom : (C0.famHom : C₀(Y, 𝒦[A](E)) →⋆ᵍ 𝒦[C₀(Y, A)](C₀(Y, E))).IsReal := fun T =>
  Subtype.ext <| Adjointable.ext fun f => ZeroAtInftyContinuousMap.ext fun y => rfl

/-- The inverse of `T ↦ M_T` is Real. -/
lemma isReal_famInv : (C0.famInv : 𝒦[C₀(Y, A)](C₀(Y, E)) →⋆ᵍ C₀(Y, 𝒦[A](E))).IsReal :=
  isReal_gradedHomInv _ isReal_famHom

/-- Vault `evaluation_of_continuous_families` (Real version, for the trivial involution on `Y`):
the evaluation unitary `V_{y₀} : C₀(Y, E) ⊗_{ev_{y₀}} A → E`, `f ⊗ a ↦ f(y₀) a`, is Real. -/
theorem isReal_evalUnitary (y₀ : Y) : (C0.evalUnitary (A := A) E y₀).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (leftMulHom.comp (C0.ev A y₀))
    (C0.evalUnitary (A := A) E y₀).toLinearMap
    (C0.evalUnitary (A := A) E y₀).toIsometry.continuous fun f a => by
      change C0.evalUnitary (A := A) E y₀ _ = realOp (A := A) (C0.evalUnitary (A := A) E y₀ _)
      rw [C0.evalUnitary_tmul, C0.evalUnitary_tmul, realOp_C0_apply, realOp_self,
        RealHilbertModule.realOp_smul_op]

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H] [RealHilbertModule ℂ H]

/-- The standard unitary `H ⊗ C₀(Y, A) ≅ C₀(Y, H ⊗ A)` is Real. -/
lemma isReal_stdUnitary : (C0.stdUnitary (Y := Y) (A := A) H).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom C₀(Y, A) C₀(Y, A))
    (C0.stdUnitary (Y := Y) (A := A) H).toLinearMap
    (C0.stdUnitary (Y := Y) (A := A) H).toIsometry.continuous fun ξ f => by
      change C0.stdUnitary H (HilbTensor.tmul C₀(Y, A) _ _) =
        realOp (A := C₀(Y, A)) (C0.stdUnitary H (HilbTensor.tmul C₀(Y, A) ξ f))
      refine ZeroAtInftyContinuousMap.ext fun y => ?_
      rw [C0.stdUnitary_tmul_apply, realOp_C0_apply, C0.stdUnitary_tmul_apply,
        realOp_hilbTensor_tmul, realOp_self, realOp_self]
      rfl

end IndexTheory.Real
