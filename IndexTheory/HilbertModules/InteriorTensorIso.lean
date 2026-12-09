/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.InteriorTensorMaps
public import IndexTheory.CStarAlgebra.GradedSubalgebra

@[expose] public section

/-!
# Isomorphisms of interior tensor products

Vault: `statements/interior_tensor_product_isomorphisms.md` (parts 1, 2 and 4) and its proof.

* `InteriorTensor.twistedLift`: a complex-linear `L : E ⊗[ℂ] F → G` into a Hilbert `C`-module with
  `⟨L z, L w⟩ = χ ⟨z, w⟩` for a graded ⋆-homomorphism `χ : B → C` descends through the null space
  and extends to a contraction `E ⊗_ι F → G` with the same property. (For `χ = id` this is
  `InteriorTensor.lift`.)
* `InteriorTensor.idUnitary`: `E ⊗_id A ≅ E`, `e ⊗ a ↦ e a` (part 1).
* `InteriorTensor.compUnitary`: `(E ⊗_ψ B) ⊗_χ C ≅ E ⊗_{χψ} C`, `(e ⊗ b) ⊗ c ↦ e ⊗ χ(b) c`
  (part 2).
* `InteriorTensor.unitaryTensor`: `U ⊗ 1 : E ⊗_ι F ≅ E' ⊗_ι F` for an even unitary `U : E → E'`
  (part 4).

Each comes with its compatibility with `T ⊗ 1`.
-/

open scoped RightActions CStarAlgebra TensorProduct Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite UniformSpace TensorProduct Filter

namespace InteriorTensor

/-! ### Lifting maps that preserve the inner product up to a homomorphism -/

section TwistedLift

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Cᵐᵒᵖ G] [CStarModule Cᵐᵒᵖ G] [CompleteSpace G]
variable (ι : A →⋆ᵍ 𝓛[B](F)) (χ : B →⋆ᵍ C)
variable (L : E ⊗[ℂ] F →ₗ[ℂ] G) (hL : ∀ z w, ⟪L z, L w⟫_[C] = χ (tinner ι z w))

include hL in
lemma nullSpace_le_ker_of_twisted : nullSpace E ι ≤ LinearMap.ker L := by
  intro z hz
  rw [LinearMap.mem_ker]
  have h0 : inner Cᵐᵒᵖ (L z) (L z) = 0 := by
    rw [← op_hinner, hL, (mem_nullSpace ι).mp hz, map_zero, op_zero]
  exact CStarModule.inner_self.mp h0

/-- `L` descended to `E ⊗_A F`. -/
def Alg.twistedLift : Alg E ι →ₗ[ℂ] G :=
  (nullSpace E ι).liftQ L (nullSpace_le_ker_of_twisted ι χ L hL)

@[simp] lemma Alg.twistedLift_mk (z : E ⊗[ℂ] F) :
    Alg.twistedLift ι χ L hL (Alg.mk E ι z) = L z := rfl

lemma Alg.norm_twistedLift_le (q : Alg E ι) : ‖Alg.twistedLift ι χ L hL q‖ ≤ 1 * ‖q‖ := by
  induction q using Alg.induction_on with | _ z => ?_
  rw [one_mul, Alg.twistedLift_mk, norm_eq_sqrt_norm_hinner (A := C), hL, Alg.norm_mk]
  exact Real.sqrt_le_sqrt (χ.norm_apply_le _)

/-- The contractive extension `E ⊗_ι F → G` of `L`. -/
def twistedLift : E ⊗_[ι] F →L[ℂ] G :=
  ((Alg.twistedLift ι χ L hL).mkContinuous 1 (Alg.norm_twistedLift_le ι χ L hL)).extend
    (toCompl ι)

lemma twistedLift_toCompl_mk (z : E ⊗[ℂ] F) :
    twistedLift ι χ L hL (toCompl ι (Alg.mk E ι z)) = L z :=
  ContinuousLinearMap.extend_eq _ (denseRange_toCompl ι) (isUniformInducing_toCompl ι) _

@[simp] lemma twistedLift_tmul (x : E) (y : F) :
    twistedLift ι χ L hL (tmul ι x y) = L (x ⊗ₜ y) :=
  twistedLift_toCompl_mk ι χ L hL _

lemma hinner_twistedLift (u v : E ⊗_[ι] F) :
    ⟪twistedLift ι χ L hL u, twistedLift ι χ L hL v⟫_[C] = χ ⟪u, v⟫_[B] := by
  induction u, v using induction_on₂ ι with
  | hP =>
    exact isClosed_eq
      (((twistedLift ι χ L hL).continuous.comp continuous_fst).hinner
        ((twistedLift ι χ L hL).continuous.comp continuous_snd))
      (χ.continuous.comp (continuous_hinner' ι continuous_fst continuous_snd))
  | h p q =>
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [twistedLift_toCompl_mk, twistedLift_toCompl_mk, hL, hinner_toCompl_mk]

variable [GradedHilbertModule C G]
  (hγ : ∀ z, L (gradingTensor A B z) = gradingOp (A := C) (L z))

include hγ in
lemma twistedLift_gradingOp (u : E ⊗_[ι] F) :
    twistedLift ι χ L hL (gradingOp (A := B) u) = gradingOp (A := C) (twistedLift ι χ L hL u) := by
  induction u using induction_on ι with
  | hP =>
    exact isClosed_eq ((twistedLift ι χ L hL).continuous.comp (gradingCLM ι).continuous)
      (continuous_gradingOp.comp (twistedLift ι χ L hL).continuous)
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    rw [gradingOp_toCompl_mk, twistedLift_toCompl_mk, twistedLift_toCompl_mk, hγ]

end TwistedLift

/-! ### `E ⊗_id A ≅ E` -/

section Id

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

variable (A E) in
/-- Vault `interior_tensor_product_isomorphisms`, part 1: the even unitary `E ⊗_id A ≅ E`,
`e ⊗ a ↦ e a`. -/
def idUnitary : EvenUnitary A (E ⊗_[leftMulHom.comp (GradedHom.id A)] A) E :=
  pushUnitary (ψ := GradedHom.id A) (LinearMap.id : E →ₗ[ℂ] E) (fun _ _ => rfl) (fun _ => rfl)
    (dense_span_smul_op_of_surjective Function.surjective_id)

@[simp] lemma idUnitary_tmul (e : E) (a : A) :
    idUnitary A E (tmul (leftMulHom.comp (GradedHom.id A)) e a) = e <• a :=
  pushUnitary_tmul _ _ _ _ e a

/-- `U₁ (T ⊗ 1) = T U₁`. -/
lemma idUnitary_tensorOne (T : 𝓛[A](E)) (u : E ⊗_[leftMulHom.comp (GradedHom.id A)] A) :
    idUnitary A E (tensorOne (leftMulHom.comp (GradedHom.id A)) T u) = T (idUnitary A E u) :=
  pushUnitary_tensorOne (ψ := GradedHom.id A) (LinearMap.id : E →ₗ[ℂ] E) (fun _ _ => rfl)
    (fun _ => rfl) (dense_span_smul_op_of_surjective Function.surjective_id) T T (fun _ => rfl) u

end Id

/-! ### `(E ⊗_ψ B) ⊗_χ C ≅ E ⊗_{χψ} C` -/

section Comp

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
variable (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B)

variable (E) in
/-- `e ⊗ b ↦ e ⊗ χ(b)`, from `E ⊗[ℂ] B` to `E ⊗_{χψ} C`. -/
def compLinear : E ⊗[ℂ] B →ₗ[ℂ] E ⊗_[leftMulHom.comp (χ.comp ψ)] C :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun e b => tmul (leftMulHom.comp (χ.comp ψ)) e (χ b))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

@[simp] lemma compLinear_tmul (e : E) (b : B) :
    compLinear E χ ψ (e ⊗ₜ b) = tmul (leftMulHom.comp (χ.comp ψ)) e (χ b) := rfl

lemma compLinear_hinner (z w : E ⊗[ℂ] B) :
    ⟪compLinear E χ ψ z, compLinear E χ ψ w⟫_[C] = χ (tinner (leftMulHom.comp ψ) z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left, map_add]
  | tmul e b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right, map_add]
    | tmul e' b' =>
      rw [compLinear_tmul, compLinear_tmul, hinner_tmul, tinner_tmul]
      change star (χ b) * (χ (ψ ⟪e, e'⟫_[A]) * χ b') = χ (star b * (ψ ⟪e, e'⟫_[A] * b'))
      rw [map_mul, map_mul, map_star]

lemma compLinear_gradingTensor (z : E ⊗[ℂ] B) :
    compLinear E χ ψ (gradingTensor A B z) = gradingOp (A := C) (compLinear E χ ψ z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := C) (E := E ⊗_[leftMulHom.comp (χ.comp ψ)] C)).map_add _ _).symm
  | tmul e b =>
    rw [gradingTensor_tmul, compLinear_tmul, compLinear_tmul, gradingOp_tmul]
    change tmul _ _ (χ (grading b)) = tmul _ _ (grading (χ b))
    rw [χ.map_grading]

variable (E) in
/-- `e ⊗ b ↦ e ⊗ χ(b)`, as a bounded map `E ⊗_ψ B → E ⊗_{χψ} C`. -/
def compMap : E ⊗_[leftMulHom.comp ψ] B →L[ℂ] E ⊗_[leftMulHom.comp (χ.comp ψ)] C :=
  twistedLift (leftMulHom.comp ψ) χ (compLinear E χ ψ) (compLinear_hinner χ ψ)

@[simp] lemma compMap_tmul (e : E) (b : B) :
    compMap E χ ψ (tmul (leftMulHom.comp ψ) e b) = tmul (leftMulHom.comp (χ.comp ψ)) e (χ b) :=
  twistedLift_tmul _ _ _ _ e b

lemma hinner_compMap (u v : E ⊗_[leftMulHom.comp ψ] B) :
    ⟪compMap E χ ψ u, compMap E χ ψ v⟫_[C] = χ ⟪u, v⟫_[B] :=
  hinner_twistedLift _ _ _ _ u v

lemma compMap_gradingOp (u : E ⊗_[leftMulHom.comp ψ] B) :
    compMap E χ ψ (gradingOp (A := B) u) = gradingOp (A := C) (compMap E χ ψ u) :=
  twistedLift_gradingOp _ _ _ _ (compLinear_gradingTensor χ ψ) u

end Comp

/-- `x ↦ x ⊗ y` is continuous. -/
lemma continuous_tmul_fst {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    [GradedHilbertModule A E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
    [GradedHilbertModule B F] (ι : A →⋆ᵍ 𝓛[B](F)) (y : F) :
    Continuous fun x : E => tmul ι x y :=
  AddMonoidHomClass.continuous_of_bound ((tmulₗ ι).flip y) ‖y‖ fun x => by
    rw [mul_comm]; exact norm_tmul_le_mul ι x y

section Comp

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
variable (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B)

/-- The vectors `(e ⊗ χ(b)) c` span a dense subspace of `E ⊗_{χψ} C`: already the vectors
`e a ⊗ c = (e ⊗ χ(ψ(a))) c` do, since `E A` is dense in `E`. -/
lemma dense_span_compMap_smul_op :
    Dense (Submodule.span ℂ (Set.range fun p : (E ⊗_[leftMulHom.comp ψ] B) × C =>
      compMap E χ ψ p.1 <• p.2) : Set (E ⊗_[leftMulHom.comp (χ.comp ψ)] C)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span ℂ (Set.range fun p : (E ⊗_[leftMulHom.comp ψ] B) × C =>
      compMap E χ ψ p.1 <• p.2) := ⟨_, rfl⟩
  rw [← hS]
  have h1 : ∀ (e : E) (c : C), tmul (leftMulHom.comp (χ.comp ψ)) e c ∈ closure (S : Set _) := by
    intro e c
    refine map_mem_closure (f := fun e' : E => tmul (leftMulHom.comp (χ.comp ψ)) e' c)
      (continuous_tmul_fst (leftMulHom.comp (χ.comp ψ)) c)
      (mem_closure_range_smul_op (A := A) e) ?_
    rintro _ ⟨a, rfl⟩
    rw [hS]
    refine Submodule.subset_span ⟨(tmul (leftMulHom.comp ψ) e (ψ a), c), ?_⟩
    change compMap E χ ψ (tmul _ e (ψ a)) <• c = tmul _ (e <• a) c
    rw [compMap_tmul, tmul_smul_op, smul_op_tmul]
    rfl
  have h2 : Submodule.span ℂ (Set.range fun p : E × C => tmul (leftMulHom.comp (χ.comp ψ)) p.1 p.2)
      ≤ S.topologicalClosure :=
    Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h1 p.1 p.2)
  intro u
  have h3 : u ∈ (S.topologicalClosure : Set _) :=
    closure_minimal h2 S.isClosed_topologicalClosure (dense_span_tmul _ u)
  rwa [Submodule.topologicalClosure_coe] at h3

variable (E) in
/-- Vault `interior_tensor_product_isomorphisms`, part 2: the even unitary
`(E ⊗_ψ B) ⊗_χ C ≅ E ⊗_{χψ} C`, `(e ⊗ b) ⊗ c ↦ e ⊗ χ(b) c`. -/
def compUnitary :
    EvenUnitary C ((E ⊗_[leftMulHom.comp ψ] B) ⊗_[leftMulHom.comp χ] C)
      (E ⊗_[leftMulHom.comp (χ.comp ψ)] C) :=
  pushUnitary (ψ := χ) (compMap E χ ψ).toLinearMap (hinner_compMap χ ψ) (compMap_gradingOp χ ψ)
    (dense_span_compMap_smul_op χ ψ)

@[simp] lemma compUnitary_tmul (ξ : E ⊗_[leftMulHom.comp ψ] B) (c : C) :
    compUnitary E χ ψ (tmul (leftMulHom.comp χ) ξ c) = compMap E χ ψ ξ <• c :=
  pushUnitary_tmul _ _ _ _ ξ c

/-- `(e ⊗ b ↦ e ⊗ χ(b))` intertwines `T ⊗ 1` on `E ⊗_ψ B` and on `E ⊗_{χψ} C`. -/
lemma compMap_tensorOne (T : 𝓛[A](E)) (ξ : E ⊗_[leftMulHom.comp ψ] B) :
    compMap E χ ψ (tensorOne (leftMulHom.comp ψ) T ξ) =
      tensorOne (leftMulHom.comp (χ.comp ψ)) T (compMap E χ ψ ξ) := by
  have h := ext_of_tmul (leftMulHom.comp ψ)
    ((compMap E χ ψ).toLinearMap ∘ₗ (tensorOne (leftMulHom.comp ψ) T).toLinearMap)
    ((tensorOne (leftMulHom.comp (χ.comp ψ)) T).toLinearMap ∘ₗ (compMap E χ ψ).toLinearMap)
    ((compMap E χ ψ).continuous.comp (tensorOne (leftMulHom.comp ψ) T).continuous)
    ((tensorOne (leftMulHom.comp (χ.comp ψ)) T).continuous.comp (compMap E χ ψ).continuous)
    (fun e b => by
      change compMap E χ ψ (tensorOne (leftMulHom.comp ψ) T (tmul (leftMulHom.comp ψ) e b)) =
        tensorOne (leftMulHom.comp (χ.comp ψ)) T (compMap E χ ψ (tmul (leftMulHom.comp ψ) e b))
      rw [tensorOne_tmul, compMap_tmul, compMap_tmul, tensorOne_tmul])
  exact congrArg (fun f => f ξ) h

/-- `U₂ ((T ⊗ 1) ⊗ 1) = (T ⊗ 1) U₂`. -/
lemma compUnitary_tensorOne (T : 𝓛[A](E))
    (u : (E ⊗_[leftMulHom.comp ψ] B) ⊗_[leftMulHom.comp χ] C) :
    compUnitary E χ ψ (tensorOne (leftMulHom.comp χ) (tensorOne (leftMulHom.comp ψ) T) u) =
      tensorOne (leftMulHom.comp (χ.comp ψ)) T (compUnitary E χ ψ u) :=
  pushUnitary_tensorOne (ψ := χ) (compMap E χ ψ).toLinearMap (hinner_compMap χ ψ)
    (compMap_gradingOp χ ψ) (dense_span_compMap_smul_op χ ψ) _ _ (compMap_tensorOne χ ψ T) u

end Comp

/-! ### `U ⊗ 1` -/

section UnitaryTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F)) (U : EvenUnitary A E E')

/-- `x ⊗ y ↦ U(x) ⊗ y` on the algebraic tensor product. -/
def unitaryTensorLinear : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗_[ι] F :=
  TensorProduct.lift ((tmulₗ ι).comp U.toLinearMap)

@[simp] lemma unitaryTensorLinear_tmul (x : E) (y : F) :
    unitaryTensorLinear ι U (x ⊗ₜ y) = tmul ι (U x) y := rfl

lemma unitaryTensorLinear_hinner (z w : E ⊗[ℂ] F) :
    ⟪unitaryTensorLinear ι U z, unitaryTensorLinear ι U w⟫_[B] = tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left]
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul x' y' =>
      rw [unitaryTensorLinear_tmul, unitaryTensorLinear_tmul, hinner_tmul, tinner_tmul,
        U.hinner_map]

lemma unitaryTensorLinear_rightAct (b : B) (z : E ⊗[ℂ] F) :
    unitaryTensorLinear ι U (rightAct b z) = unitaryTensorLinear ι U z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul x y =>
    rw [rightAct_tmul, unitaryTensorLinear_tmul, unitaryTensorLinear_tmul, tmul_smul_op]

lemma unitaryTensorLinear_gradingTensor (z : E ⊗[ℂ] F) :
    unitaryTensorLinear ι U (gradingTensor A B z) =
      gradingOp (A := B) (unitaryTensorLinear ι U z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := B) (E := E' ⊗_[ι] F)).map_add _ _).symm
  | tmul x y =>
    rw [gradingTensor_tmul, unitaryTensorLinear_tmul, unitaryTensorLinear_tmul, gradingOp_tmul]
    congr 1
    exact U.map_gradingOp' x

lemma dense_range_unitaryTensorLinear : Dense (Set.range (unitaryTensorLinear ι U)) := by
  refine (dense_span_tmul ι).mono ?_
  change _ ≤ LinearMap.range (unitaryTensorLinear ι U)
  rw [Submodule.span_le]
  rintro _ ⟨⟨x', y⟩, rfl⟩
  obtain ⟨x, rfl⟩ := U.surjective' x'
  exact ⟨x ⊗ₜ y, rfl⟩

/-- Vault `interior_tensor_product_isomorphisms`, part 4: the even unitary
`U ⊗ 1 : E ⊗_ι F ≅ E' ⊗_ι F`, `x ⊗ y ↦ U(x) ⊗ y`. -/
def unitaryTensor : EvenUnitary B (E ⊗_[ι] F) (E' ⊗_[ι] F) :=
  unitary ι (unitaryTensorLinear ι U) (unitaryTensorLinear_hinner ι U)
    (unitaryTensorLinear_rightAct ι U) (unitaryTensorLinear_gradingTensor ι U)
    (dense_range_unitaryTensorLinear ι U)

@[simp] lemma unitaryTensor_tmul (x : E) (y : F) :
    unitaryTensor ι U (tmul ι x y) = tmul ι (U x) y :=
  lift_tmul ι _ _ x y

/-- `(U ⊗ 1)(T ⊗ 1) = (T' ⊗ 1)(U ⊗ 1)` whenever `U T = T' U`. -/
lemma unitaryTensor_tensorOne (T : 𝓛[A](E)) (T' : 𝓛[A](E')) (h : ∀ e, U (T e) = T' (U e))
    (u : E ⊗_[ι] F) :
    unitaryTensor ι U (tensorOne ι T u) = tensorOne ι T' (unitaryTensor ι U u) :=
  unitary_tensorOne ι _ _ _ _ _ T (tensorOne ι T') (fun x y => by
    rw [unitaryTensorLinear_tmul, unitaryTensorLinear_tmul, tensorOne_tmul, h]) u

end UnitaryTensor

end InteriorTensor

end IndexTheory.HilbertModules

end
