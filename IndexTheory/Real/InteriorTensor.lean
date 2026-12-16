/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.Operators
public import IndexTheory.HilbertModules.InteriorTensorMaps

@[expose] public section

/-!
# The Real structure on the interior tensor product

Vault: `statements/graded_interior_tensor_product_structure.md` (Real version),
`definitions/graded_interior_tensor_product.md` (`E ⊗_ψ B`, Real version).

Let `E` be a Real graded Hilbert `A`-module, `F` a Real graded Hilbert `B`-module and
`ι : A → 𝓛_B(F)` a Real graded ⋆-homomorphism. The Real structure `τ(x ⊗ y) = τ_E x ⊗ τ_F y` on
`E ⊗_ι F` is the plain even unitary `InteriorTensor.unitary` extending the `ℂ`-linear map

`L : E ⊗[ℂ] F → Conj (E ⊗_ι F)`, `x ⊗ y ↦ τ_E x ⊗ τ_F y`,

into the conjugate module. Preservation of inner products is the computation
`τ_B ⟨τ_F y, ι(τ_A ⟨x, x'⟩) τ_F y'⟩ = ⟨y, ι ⟨x, x'⟩ y'⟩`, which uses that `ι` is Real; no
statement about the completion or the null space is needed beyond the plain lift.

## Main definitions and statements

* `InteriorTensor.instRealHilbertModule`: the Real structure on `E ⊗_ι F` (Realness of `ι` is
  supplied as `[ι.IsRealHom]`), with `realOp_tmul : τ (x ⊗ y) = τx ⊗ τy`.
* `InteriorTensor.realConj_tensorOne`: `τ (T ⊗ 1) τ = (τ T τ) ⊗ 1`; `isReal_tensorOneHom`.
* `isReal_leftMulHom`: `b ↦ L_b` is Real, so `E ⊗_ψ B = E ⊗_[leftMulHom.comp ψ] B` is Real for
  Real `ψ` (instance `isRealHom_leftMulHom_comp`).
-/

open scoped RightActions TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj MulOpposite InteriorTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F] [RealHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

namespace InteriorTensor

/-- `x ⊗ y ↦ τ_E x ⊗ τ_F y`, a `ℂ`-linear map into the conjugate of `E ⊗_ι F`. -/
def conjLinear : E ⊗[ℂ] F →ₗ[ℂ] Conj (E ⊗_[ι] F) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun x y => toConj (tmul ι (realOp (A := A) x) (realOp (A := B) y)))
    (fun _ _ _ => by apply ofConj_injective; simp)
    (fun _ _ _ => by apply ofConj_injective; simp)
    (fun _ _ _ => by apply ofConj_injective; simp)
    (fun _ _ _ => by apply ofConj_injective; simp)

@[simp] lemma ofConj_conjLinear_tmul (x : E) (y : F) :
    ofConj (conjLinear ι (x ⊗ₜ y)) = tmul ι (realOp (A := A) x) (realOp (A := B) y) := rfl

variable {ι}

/-- `L` preserves inner products; this is where `ι` must be Real. -/
lemma hinner_conjLinear (hι : ι.IsReal) (z w : E ⊗[ℂ] F) :
    ⟪conjLinear ι z, conjLinear ι w⟫_[B] = tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left]
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul x₂ y₂ =>
      rw [hinner_conj, ofConj_conjLinear_tmul, ofConj_conjLinear_tmul, hinner_tmul,
        RealHilbertModule.hinner_realOp, hι, realConj_adjointable_apply,
        RealHilbertModule.realOp_realOp, RealHilbertModule.hinner_realOp, realConj_realConj,
        tinner_tmul]

variable (ι)

lemma conjLinear_rightAct (b : B) (z : E ⊗[ℂ] F) :
    conjLinear ι (rightAct b z) = conjLinear ι z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul x y =>
    apply ofConj_injective
    change tmul ι (realOp (A := A) x) (realOp (A := B) (y <• b)) =
      tmul ι (realOp (A := A) x) (realOp (A := B) y) <• realConj b
    rw [RealHilbertModule.realOp_smul_op, tmul_smul_op]

lemma conjLinear_gradingTensor (z : E ⊗[ℂ] F) :
    conjLinear ι (gradingTensor A B z) = gradingOp (A := B) (conjLinear ι z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    apply ofConj_injective
    rw [gradingTensor_tmul, ofConj_conjLinear_tmul, ofConj_gradingOp, ofConj_conjLinear_tmul,
      gradingOp_tmul, RealHilbertModule.realOp_gradingOp, RealHilbertModule.realOp_gradingOp]

lemma dense_range_conjLinear : Dense (Set.range (conjLinear ι (E := E))) := by
  have hmem : ∀ u ∈ Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2),
      toConj u ∈ Set.range (conjLinear ι (E := E)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hu
      refine ⟨realOp (A := A) x ⊗ₜ realOp (A := B) y, ofConj_injective ?_⟩
      simp
    | zero => exact ⟨0, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨z, hz⟩ := hu; obtain ⟨w, hw⟩ := hv
      exact ⟨z + w, by rw [map_add, hz, hw]; rfl⟩
    | smul c u _ hu =>
      obtain ⟨z, hz⟩ := hu
      refine ⟨starRingEnd ℂ c • z, ?_⟩
      rw [map_smul, hz]
      apply ofConj_injective
      simp
  exact (dense_span_tmul ι).mono fun u hu => hmem u hu

variable {ι}

/-- The Real structure of `E ⊗_ι F` as an even unitary `E ⊗_ι F → Conj (E ⊗_ι F)`: the plain
`InteriorTensor.unitary` of `conjLinear`. -/
def conjUnitary (hι : ι.IsReal) : EvenUnitary B (E ⊗_[ι] F) (Conj (E ⊗_[ι] F)) :=
  unitary ι (conjLinear ι) (hinner_conjLinear hι) (conjLinear_rightAct ι)
    (conjLinear_gradingTensor ι) (dense_range_conjLinear ι)

lemma ofConj_conjUnitary_tmul (hι : ι.IsReal) (x : E) (y : F) :
    ofConj (conjUnitary hι (tmul ι x y)) = tmul ι (realOp (A := A) x) (realOp (A := B) y) := by
  rw [conjUnitary, unitary_apply, lift_tmul]; rfl

lemma continuous_conjUnitary (hι : ι.IsReal) :
    Continuous (conjUnitary hι : E ⊗_[ι] F → Conj (E ⊗_[ι] F)) :=
  (lift ι (conjLinear ι) (hinner_conjLinear hι)).continuous

/-- `u ↦ τ (τ u)` as a `ℂ`-linear map. -/
def conjUnitarySq (hι : ι.IsReal) : E ⊗_[ι] F →ₗ[ℂ] E ⊗_[ι] F where
  toFun u := ofConj (conjUnitary hι (ofConj (conjUnitary hι u)))
  map_add' u v := by
    change ofConj ((conjUnitary hι).toLinearMap
        (ofConj ((conjUnitary hι).toLinearMap (u + v)))) = _
    rw [map_add, ofConj_add, map_add, ofConj_add]; rfl
  map_smul' c u := by
    change ofConj ((conjUnitary hι).toLinearMap
        (ofConj ((conjUnitary hι).toLinearMap (c • u)))) = _
    rw [map_smul, ofConj_smul, map_smul, ofConj_smul, Complex.conj_conj]; rfl

lemma conjUnitarySq_eq_id (hι : ι.IsReal) : conjUnitarySq hι (E := E) = LinearMap.id :=
  ext_of_tmul ι _ _
    (continuous_ofConj.comp ((continuous_conjUnitary hι).comp
      (continuous_ofConj.comp (continuous_conjUnitary hι))))
    continuous_id fun x y => by
      change ofConj (conjUnitary hι (ofConj (conjUnitary hι (tmul ι x y)))) = tmul ι x y
      rw [ofConj_conjUnitary_tmul, ofConj_conjUnitary_tmul, RealHilbertModule.realOp_realOp,
        RealHilbertModule.realOp_realOp]

variable (ι)

/-- The interior tensor product of Real modules along a Real `ι` is a Real graded Hilbert
`B`-module, with `τ(x ⊗ y) = τ_E x ⊗ τ_F y` (vault `graded_interior_tensor_product_structure`,
item 1, Real version). -/
instance instRealHilbertModule [hι : ι.IsRealHom] : RealHilbertModule B (E ⊗_[ι] F) where
  conjOp := conjUnitary hι.out
  conjOp_conjOp u := LinearMap.congr_fun (conjUnitarySq_eq_id hι.out) u

variable [ι.IsRealHom]

@[simp] lemma realOp_tmul (x : E) (y : F) :
    realOp (A := B) (tmul ι x y) = tmul ι (realOp (A := A) x) (realOp (A := B) y) :=
  ofConj_conjUnitary_tmul _ x y

/-- Vault `graded_interior_tensor_product_structure`, item 1 (uniqueness, Real version): `τ` is the
only bounded conjugate-linear map on `E ⊗_ι F` with `τ(x ⊗ y) = τ_E x ⊗ τ_F y`. -/
theorem realOp_unique (g : E ⊗_[ι] F →ₗ⋆[ℂ] E ⊗_[ι] F) (hg_cont : Continuous g)
    (hg : ∀ x y, g (tmul ι x y) = tmul ι (realOp (A := A) x) (realOp (A := B) y)) :
    g = realOp (A := B) := by
  have key := ext_of_tmul ι (ofSemilinear g) (ofSemilinear (realOp (A := B)))
    (continuous_toConj.comp hg_cont) (continuous_toConj.comp continuous_realOp) fun x y => by
      simp only [ofSemilinear_apply, hg, realOp_tmul]
  exact LinearMap.ext fun u => congrArg ofConj (LinearMap.congr_fun key u)

/-- `τ (T ⊗ 1) τ = (τ T τ) ⊗ 1` (vault `graded_interior_tensor_product_structure`, item 2, Real
version). -/
lemma realConj_tensorOne (T : 𝓛[A](E)) : realConj (tensorOne ι T) = tensorOne ι (realConj T) :=
  Adjointable.ext fun u => LinearMap.congr_fun (ext_of_tmul ι
    (realConj (tensorOne ι T)).toLinearMap (tensorOne ι (realConj T)).toLinearMap
    (Adjointable.continuous _) (Adjointable.continuous _) fun x y => by
      change realOp (A := B) (tensorOne ι T (realOp (A := B) (tmul ι x y))) =
        tensorOne ι (realConj T) (tmul ι x y)
      rw [realOp_tmul, tensorOne_tmul, realOp_tmul, RealHilbertModule.realOp_realOp,
        tensorOne_tmul, realConj_adjointable_apply]) u

/-- `T ↦ T ⊗ 1` is Real. -/
lemma isReal_tensorOneHom : (tensorOneHom ι (E := E)).IsReal := fun T => by
  rw [tensorOneHom_apply, tensorOneHom_apply, realConj_tensorOne]

end InteriorTensor

/-! ### `E ⊗_ψ B` -/

/-- Left multiplication `b ↦ L_b` is Real: `τ_B L_b τ_B = L_{τ_B b}`. -/
lemma isReal_leftMulHom : (leftMulHom (B := B)).IsReal := fun b => by
  ext z
  change realConj b * z = realConj (b * realConj z)
  rw [realConj_mul, realConj_realConj]

instance isRealHom_leftMulHom_comp (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom] :
    ((leftMulHom (B := B)).comp ψ).IsRealHom :=
  ⟨isReal_leftMulHom.comp hψ.out⟩

/-- The pushforward module `E ⊗_ψ B` along a Real `ψ` is Real (by instance). -/
example (ψ : A →⋆ᵍ B) [ψ.IsRealHom] :
    RealHilbertModule B (E ⊗_[(leftMulHom (B := B)).comp ψ] B) := inferInstance

end IndexTheory.Real
