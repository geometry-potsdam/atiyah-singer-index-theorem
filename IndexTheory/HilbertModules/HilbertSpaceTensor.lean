/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.CStarAlgebra.MaxGradedTensorMaps
public import IndexTheory.HilbertModules.InteriorTensorIso
public import IndexTheory.HilbertModules.Isometries
public import IndexTheory.HilbertModules.StandardModule

@[expose] public section

/-!
# Tensor products with graded Hilbert spaces

Vault: `statements/hilbert_space_tensor_maps.md`, `statements/hilbert_space_tensor_identities.md`
(item 3), `definitions/koszul_twisted_operators.md`, `statements/lance_compacts_on_the_algebra.md`,
`definitions/standard_hilbert_module.md`.

**Status.** Complete. The untwisted operator `1 ⊗ T` (`HilbTensor.idTensor`) is built as
`T ⊗ 1` is in `InteriorTensor.lean` (every `T ∈ 𝓛_B(F)` commutes with the scalar action), and
`1 ⊗̂ T = (P₀ ⊗ 1)(1 ⊗ T) + (P₁ ⊗ 1)(1 ⊗ ε(T))` (`HilbTensor.twist`) for the even and odd
projections `P₀`, `P₁` of `H`.

## Design

* A **graded Hilbert space** is a graded Hilbert `ℂ`-module `H` (with `ℂ` trivially graded), i.e.
  `[CStarModule ℂᵐᵒᵖ H] [GradedHilbertModule ℂ H]`. Bounded operators are `𝓛[ℂ](H)` and compact
  operators are `𝒦[ℂ](H)`.
* As in the vault, `H ⊗ F` is the interior tensor product `H ⊗_ι F` along the scalar action
  `ι : ℂ → 𝓛_B(F)` (`scalarHom`). It is written `H ⊗ᴴ[B] F` (`HilbTensor`). So the existing
  interior tensor product supplies `X ⊗ 1` (`HilbTensor.tensorOne = InteriorTensor.tensorOneHom`),
  the creation operators `x ↦ ξ ⊗ x` (`InteriorTensor.creation`), unitaries `U ⊗ 1`
  (`InteriorTensor.unitaryTensor`) and `(H ⊕ H') ⊗ F ≅ (H ⊗ F) ⊕ (H' ⊗ F)`
  (`HilbTensor.sumUnitary`).
* New here: the Koszul-twisted operator `1 ⊗̂ T` (`HilbTensor.oneTensor`), written without
  homogeneity as `(1 ⊗̂ T)(ξ ⊗ x) = ξ₀ ⊗ T x + ξ₁ ⊗ ε(T) x`; the isometry `V ⊗ 1` of a
  not necessarily surjective even isometry `V : H → H'` (`HilbTensor.isometryTensor`);
  `A ≅ 𝒦_A(A)` (`leftMulCompacts`); and `ℓ̂² ⊗ A ≅ Ĥ_A` for Lean's `StandardModule A`.
* `Ad(V ⊗ 1)` on compact operators is `EvenIsometry.embCompacts`, which needs no adjoint of `V`.

Associativity and flip of iterated Hilbert space tensor products (`hilbert_space_tensor_maps`,
items 1, 2), and module unitaries, sums and coefficient change in the second variable
(`hilbert_space_tensor_carrier_maps`) are in `HilbertModules/HilbertSpaceTensorIdentities.lean`.
-/

open scoped ComplexOrder

noncomputable section

namespace IndexTheory.HilbertModules

variable (B : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable (H H' : Type*)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule ℂ H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H'] [SMul ℂᵐᵒᵖ H'] [CStarModule ℂᵐᵒᵖ H']
  [CompleteSpace H'] [GradedHilbertModule ℂ H']
variable (F : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]

/-! ### The module `H ⊗ F` -/

/-- The scalar action `ι : ℂ → 𝓛_B(F)`, `λ ↦ λ · 1`. -/
def scalarHom : ℂ →⋆ᵍ 𝓛[B](F) where
  toFun z := z • (1 : 𝓛[B](F))
  map_smul' _ _ := smul_assoc _ _ _
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _
  map_mul' _ _ := by rw [smul_mul_smul_comm, mul_one]
  map_star' _ := by rw [star_smul, star_one]
  map_grading' z := by
    change z • (1 : 𝓛[B](F)) = grading (z • (1 : 𝓛[B](F)))
    rw [map_smul]
    congr 1
    ext x
    rw [grading_adjointable_apply, Adjointable.one_apply, Adjointable.one_apply,
      GradedHilbertModule.gradingOp_gradingOp]

@[simp] lemma scalarHom_apply (z : ℂ) : scalarHom B F z = z • (1 : 𝓛[B](F)) := rfl

lemma scalarHom_apply_apply (z : ℂ) (y : F) : scalarHom B F z y = z • y := rfl

/-- `H ⊗ F` for a graded Hilbert space `H` and a graded Hilbert `B`-module `F`: the interior tensor
product along the scalar action (vault `hilbert_space_tensor_maps`). -/
abbrev HilbTensor : Type _ := H ⊗_[scalarHom B F] F

@[inherit_doc] scoped notation:100 H:100 " ⊗ᴴ[" B "] " F:101 => HilbTensor B H F

namespace HilbTensor

variable {H H' F}

/-- The simple tensor `ξ ⊗ x ∈ H ⊗ F`. -/
abbrev tmul (ξ : H) (x : F) : H ⊗ᴴ[B] F := InteriorTensor.tmul (scalarHom B F) ξ x

variable (H F) in
/-- `X ↦ X ⊗ 1`, a unital graded ⋆-homomorphism `𝓑(H) → 𝓛_B(H ⊗ F)`. -/
abbrev tensorOne : 𝓛[ℂ](H) →⋆ᵍ 𝓛[B](H ⊗ᴴ[B] F) :=
  InteriorTensor.tensorOneHom (scalarHom B F)

lemma tensorOne_tmul (X : 𝓛[ℂ](H)) (ξ : H) (x : F) :
    tensorOne B H F X (tmul B ξ x) = tmul B (X ξ) x :=
  InteriorTensor.tensorOne_tmul (scalarHom B F) X ξ x

/-! ### Simple tensors -/

/-- Adjointable operators on `H ⊗ F` that agree on simple tensors are equal. -/
lemma adjointable_ext_tmul {S T : 𝓛[B](H ⊗ᴴ[B] F)}
    (h : ∀ (ξ : H) (x : F), S (tmul B ξ x) = T (tmul B ξ x)) : S = T :=
  Adjointable.ext fun u => congrArg (fun L : (H ⊗ᴴ[B] F) →ₗ[ℂ] (H ⊗ᴴ[B] F) => L u)
    (InteriorTensor.ext_of_tmul (scalarHom B F) S.toLinearMap T.toLinearMap S.continuous
      T.continuous h)

lemma tmul_add_left (ξ η : H) (x : F) : tmul B (ξ + η) x = tmul B ξ x + tmul B η x :=
  InteriorTensor.tmul_add_left _ _ _ _

lemma tmul_add_right (ξ : H) (x y : F) : tmul B ξ (x + y) = tmul B ξ x + tmul B ξ y :=
  InteriorTensor.tmul_add_right _ _ _ _

lemma tmul_smul_left (c : ℂ) (ξ : H) (x : F) : tmul B (c • ξ) x = c • tmul B ξ x :=
  InteriorTensor.tmul_smul_left _ _ _ _

lemma tmul_smul_right (c : ℂ) (ξ : H) (x : F) : tmul B ξ (c • x) = c • tmul B ξ x :=
  InteriorTensor.tmul_smul_right _ _ _ _

lemma tmul_zero_left (x : F) : tmul B (0 : H) x = 0 := InteriorTensor.tmul_zero_left _ _

lemma tmul_zero_right (ξ : H) : tmul B ξ (0 : F) = 0 := InteriorTensor.tmul_zero_right _ _

lemma tmul_neg_left (ξ : H) (x : F) : tmul B (-ξ) x = -tmul B ξ x := by
  rw [← neg_one_smul ℂ ξ, tmul_smul_left, neg_one_smul]

lemma tmul_sub_left (ξ η : H) (x : F) : tmul B (ξ - η) x = tmul B ξ x - tmul B η x := by
  rw [sub_eq_add_neg, tmul_add_left, tmul_neg_left, ← sub_eq_add_neg]

lemma tmul_neg_right (ξ : H) (x : F) : tmul B ξ (-x) = -tmul B ξ x := by
  rw [← neg_one_smul ℂ x, tmul_smul_right, neg_one_smul]

lemma tmul_sub_right (ξ : H) (x y : F) : tmul B ξ (x - y) = tmul B ξ x - tmul B ξ y := by
  rw [sub_eq_add_neg, tmul_add_right, tmul_neg_right, ← sub_eq_add_neg]

lemma gradingOp_tmul (ξ : H) (x : F) :
    gradingOp (A := B) (tmul B ξ x) = tmul B (gradingOp (A := ℂ) ξ) (gradingOp (A := B) x) :=
  InteriorTensor.gradingOp_tmul _ _ _

open scoped RightActions in
/-- The tensor product over `ℂ` is balanced: `ξ c ⊗ x = c (ξ ⊗ x)`. -/
lemma smul_op_tmul (ξ : H) (c : ℂ) (x : F) : tmul B (ξ <• c) x = c • tmul B ξ x := by
  rw [← tmul_smul_right]
  exact InteriorTensor.smul_op_tmul (scalarHom B F) ξ c x

/-! ### The grading operator of a graded Hilbert space -/

/-- The grading operator of a graded Hilbert space is self-adjoint. -/
lemma hinner_gradingOp_complex (ξ η : H) :
    ⟪gradingOp (A := ℂ) ξ, η⟫_[ℂ] = ⟪ξ, gradingOp (A := ℂ) η⟫_[ℂ] :=
  hinner_gradingOp_left (A := ℂ) ξ η

variable (H) in
/-- The grading operator `γ_H` of a graded Hilbert space, as an adjointable operator. -/
def gradingAdj : 𝓛[ℂ](H) :=
  ⟨fun ξ => gradingOp (A := ℂ) ξ, fun ξ => gradingOp (A := ℂ) ξ, hinner_gradingOp_complex⟩

@[simp] lemma gradingAdj_apply (ξ : H) : gradingAdj H ξ = gradingOp (A := ℂ) ξ := rfl

variable (H) in
/-- The projection of a graded Hilbert space onto its even part. -/
def evenProj : 𝓛[ℂ](H) := (2⁻¹ : ℂ) • (1 + gradingAdj H)

variable (H) in
/-- The projection of a graded Hilbert space onto its odd part. -/
def oddProj : 𝓛[ℂ](H) := (2⁻¹ : ℂ) • (1 - gradingAdj H)

lemma evenProj_apply (ξ : H) : evenProj H ξ = (2⁻¹ : ℂ) • (ξ + gradingOp (A := ℂ) ξ) := rfl

lemma oddProj_apply (ξ : H) : oddProj H ξ = (2⁻¹ : ℂ) • (ξ - gradingOp (A := ℂ) ξ) := rfl

lemma star_gradingAdj : star (gradingAdj H) = gradingAdj H := Adjointable.ext fun _ => rfl

lemma star_evenProj : star (evenProj H) = evenProj H := by
  rw [evenProj, star_smul, star_add, star_one, star_gradingAdj]
  simp

lemma star_oddProj : star (oddProj H) = oddProj H := by
  rw [oddProj, star_smul, star_sub, star_one, star_gradingAdj]
  simp

lemma evenProj_evenProj (ξ : H) : evenProj H (evenProj H ξ) = evenProj H ξ := by
  simp only [evenProj_apply, map_add, map_smul, GradedHilbertModule.gradingOp_gradingOp]
  module

lemma oddProj_oddProj (ξ : H) : oddProj H (oddProj H ξ) = oddProj H ξ := by
  simp only [oddProj_apply, map_sub, map_smul, GradedHilbertModule.gradingOp_gradingOp]
  module

lemma evenProj_oddProj (ξ : H) : evenProj H (oddProj H ξ) = 0 := by
  simp only [evenProj_apply, oddProj_apply, map_sub, map_smul,
    GradedHilbertModule.gradingOp_gradingOp]
  module

lemma oddProj_evenProj (ξ : H) : oddProj H (evenProj H ξ) = 0 := by
  simp only [evenProj_apply, oddProj_apply, map_add, map_smul,
    GradedHilbertModule.gradingOp_gradingOp]
  module

lemma evenProj_gradingOp (ξ : H) :
    evenProj H (gradingOp (A := ℂ) ξ) = gradingOp (A := ℂ) (evenProj H ξ) := by
  simp only [evenProj_apply, map_add, map_smul, GradedHilbertModule.gradingOp_gradingOp]

lemma oddProj_gradingOp (ξ : H) :
    oddProj H (gradingOp (A := ℂ) ξ) = gradingOp (A := ℂ) (oddProj H ξ) := by
  simp only [oddProj_apply, map_sub, map_smul, GradedHilbertModule.gradingOp_gradingOp]

lemma gradingOp_evenProj (ξ : H) : gradingOp (A := ℂ) (evenProj H ξ) = evenProj H ξ := by
  simp only [evenProj_apply, map_add, map_smul, GradedHilbertModule.gradingOp_gradingOp]
  module

lemma gradingOp_oddProj (ξ : H) : gradingOp (A := ℂ) (oddProj H ξ) = -oddProj H ξ := by
  simp only [oddProj_apply, map_sub, map_smul, GradedHilbertModule.gradingOp_gradingOp]
  module

lemma evenProj_add_oddProj (ξ : H) : evenProj H ξ + oddProj H ξ = ξ := by
  simp only [evenProj_apply, oddProj_apply]
  module

/-! ### The untwisted operator `1 ⊗ T` -/

section Untwisted

open scoped TensorProduct
open InteriorTensor

variable {B}

/-- `id ⊗ T` on `H ⊗[ℂ] F`. -/
def idMap (T : 𝓛[B](F)) : H ⊗[ℂ] F →ₗ[ℂ] H ⊗[ℂ] F :=
  TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) T.toLinearMap

omit [Grading B] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
  [CompleteSpace F] [GradedHilbertModule B F] in
@[simp] lemma idMap_tmul (T : 𝓛[B](F)) (ξ : H) (x : F) :
    idMap (H := H) T (ξ ⊗ₜ[ℂ] x) = ξ ⊗ₜ[ℂ] T x := rfl

/-- `⟨(1 ⊗ T) z, w⟩ = ⟨z, (1 ⊗ T⋆) w⟩` on `H ⊗[ℂ] F`: every adjointable operator commutes with
the scalar action. -/
lemma tinner_idMap_left (T : 𝓛[B](F)) (z w : H ⊗[ℂ] F) :
    tinner (scalarHom B F) (idMap T z) w = tinner (scalarHom B F) z (idMap (star T) w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, tinner_add_left, hz, hz']
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, tinner_add_right, hw, hw']
    | tmul η y =>
      rw [idMap_tmul, idMap_tmul, tinner_tmul, tinner_tmul, scalarHom_apply_apply,
        scalarHom_apply_apply, Adjointable.hinner_adjoint]
      exact congrArg (fun v => ⟪x, v⟫_[B]) ((star T).map_smul _ y)

omit [Grading B] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
  [CompleteSpace F] [GradedHilbertModule B F] in
lemma idMap_add (S T : 𝓛[B](F)) (z : H ⊗[ℂ] F) : idMap (S + T) z = idMap S z + idMap T z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']; abel
  | tmul ξ x => exact TensorProduct.tmul_add ξ (S x) (T x)

omit [Grading B] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
  [CompleteSpace F] [GradedHilbertModule B F] in
lemma idMap_mul (S T : 𝓛[B](F)) (z : H ⊗[ℂ] F) : idMap (S * T) z = idMap S (idMap T z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ x => rfl

/-- The estimate (4.6) of Lance for `1 ⊗ T`, with `S⋆ S = ‖T‖² - T⋆ T`. -/
lemma exists_tinner_idMap_add (T : 𝓛[B](F)) : ∃ S : 𝓛[B](F), ∀ z : H ⊗[ℂ] F,
    tinner (scalarHom B F) (idMap T z) (idMap T z) +
        tinner (scalarHom B F) (idMap S z) (idMap S z) =
      ((‖T‖ ^ 2 : ℝ) : ℂ) • tinner (scalarHom B F) z z := by
  let _ := CStarAlgebra.spectralOrder 𝓛[B](F)
  let _ := CStarAlgebra.spectralOrderedRing 𝓛[B](F)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq T))
  refine ⟨S, fun z => ?_⟩
  have hop : star T * T + star S * S = ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : 𝓛[B](F)) := by
    rw [← hS, add_sub_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hz : idMap (star T * T + star S * S) z = ((‖T‖ ^ 2 : ℝ) : ℂ) • z := by
    rw [hop]
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, hz, hz', smul_add]
    | tmul ξ x => exact TensorProduct.tmul_smul _ ξ x
  rw [tinner_idMap_left, tinner_idMap_left, ← tinner_add_right, ← idMap_mul, ← idMap_mul,
    ← idMap_add, hz, tinner_smul_right]

/-- `id ⊗ T` preserves the null space. -/
lemma nullSpace_le_comap_idMap (T : 𝓛[B](F)) :
    nullSpace H (scalarHom B F) ≤ (nullSpace H (scalarHom B F)).comap (idMap T) := by
  intro z hz
  obtain ⟨S, hS⟩ := exists_tinner_idMap_add (H := H) T
  have h := hS z
  rw [(mem_nullSpace _).mp hz, smul_zero] at h
  rw [Submodule.mem_comap, mem_nullSpace]
  refine le_antisymm ?_ (tinner_self_nonneg _ _)
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_nonpos.mpr (tinner_self_nonneg _ _)

/-- `‖(1 ⊗ T) z‖ ≤ ‖T‖ ‖z‖`. -/
lemma idMap_bounded (T : 𝓛[B](F)) : ∃ C, ∀ q : Alg H (scalarHom B F),
    ‖Alg.map H (scalarHom B F) _ (nullSpace_le_comap_idMap T) q‖ ≤ C * ‖q‖ := by
  obtain ⟨S, hS⟩ := exists_tinner_idMap_add (H := H) T
  refine ⟨‖T‖, fun q => ?_⟩
  induction q using Alg.induction_on with | _ z => ?_
  rw [Alg.map_mk, Alg.norm_mk, Alg.norm_mk]
  have h1 : ‖tinner (scalarHom B F) (idMap T z) (idMap T z)‖ ≤
      ‖T‖ ^ 2 * ‖tinner (scalarHom B F) z z‖ := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (le_add_of_nonneg_right (a := tinner (scalarHom B F) (idMap T z) (idMap T z))
        (tinner_self_nonneg (scalarHom B F) (idMap S z)))
      (tinner_self_nonneg _ _)
    rwa [hS z, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
  calc √‖tinner (scalarHom B F) (idMap T z) (idMap T z)‖
      ≤ √(‖T‖ ^ 2 * ‖tinner (scalarHom B F) z z‖) := Real.sqrt_le_sqrt h1
    _ = ‖T‖ * √‖tinner (scalarHom B F) z z‖ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

variable (H) in
/-- `1 ⊗ T` on `H ⊗ F` as a bounded operator, `ξ ⊗ x ↦ ξ ⊗ T x`. -/
def idTensorCLM (T : 𝓛[B](F)) : H ⊗ᴴ[B] F →L[ℂ] H ⊗ᴴ[B] F :=
  descend (scalarHom B F) _ (nullSpace_le_comap_idMap T) (idMap_bounded T)

lemma idTensorCLM_toCompl_mk (T : 𝓛[B](F)) (z : H ⊗[ℂ] F) :
    idTensorCLM H T (toCompl (scalarHom B F) (Alg.mk H (scalarHom B F) z)) =
      toCompl (scalarHom B F) (Alg.mk H (scalarHom B F) (idMap T z)) :=
  descend_toCompl_mk _ _ _ _ z

lemma idTensorCLM_adjoint (T : 𝓛[B](F)) (u v : H ⊗ᴴ[B] F) :
    ⟪idTensorCLM H T u, v⟫_[B] = ⟪u, idTensorCLM H (star T) v⟫_[B] := by
  induction u, v using induction_on₂ (scalarHom B F) with
  | hP =>
    exact isClosed_eq
      (continuous_hinner' _ ((idTensorCLM H T).continuous.comp continuous_fst) continuous_snd)
      (continuous_hinner' _ continuous_fst
        ((idTensorCLM H (star T)).continuous.comp continuous_snd))
  | h p q =>
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [idTensorCLM_toCompl_mk, idTensorCLM_toCompl_mk, hinner_toCompl_mk, hinner_toCompl_mk,
      tinner_idMap_left]

variable (H) in
/-- The untwisted operator `1 ⊗ T ∈ 𝓛_B(H ⊗ F)`, `ξ ⊗ x ↦ ξ ⊗ T x`. -/
def idTensor (T : 𝓛[B](F)) : 𝓛[B](H ⊗ᴴ[B] F) :=
  ⟨idTensorCLM H T, idTensorCLM H (star T), idTensorCLM_adjoint T⟩

@[simp] lemma idTensor_tmul (T : 𝓛[B](F)) (ξ : H) (x : F) :
    idTensor H T (tmul B ξ x) = tmul B ξ (T x) :=
  idTensorCLM_toCompl_mk T _

lemma star_idTensor (T : 𝓛[B](F)) : star (idTensor H T) = idTensor H (star T) :=
  Adjointable.ext fun _ => rfl

/-- `X ⊗ 1` and `1 ⊗ T` commute. -/
lemma tensorOne_mul_idTensor (X : 𝓛[ℂ](H)) (T : 𝓛[B](F)) :
    tensorOne B H F X * idTensor H T = idTensor H T * tensorOne B H F X :=
  adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.mul_apply, Adjointable.mul_apply, idTensor_tmul, tensorOne_tmul,
      tensorOne_tmul, idTensor_tmul]

end Untwisted

/-! ### The Koszul-twisted operator `1 ⊗̂ T` -/

variable (H) in
/-- The Koszul-twisted operator `1 ⊗̂ T = (P₀ ⊗ 1)(1 ⊗ T) + (P₁ ⊗ 1)(1 ⊗ ε(T))`, for the even and
odd projections `P₀`, `P₁` of `H`. -/
def twist (T : 𝓛[B](F)) : 𝓛[B](H ⊗ᴴ[B] F) :=
  tensorOne B H F (evenProj H) * idTensor H T +
    tensorOne B H F (oddProj H) * idTensor H (grading T)

lemma twist_tmul (T : 𝓛[B](F)) (ξ : H) (x : F) :
    twist B H T (tmul B ξ x) =
      tmul B (evenProj H ξ) (T x) + tmul B (oddProj H ξ) (grading T x) := by
  rw [twist, Adjointable.add_apply, Adjointable.mul_apply, Adjointable.mul_apply, idTensor_tmul,
    idTensor_tmul, tensorOne_tmul, tensorOne_tmul]

lemma twist_smul (c : ℂ) (T : 𝓛[B](F)) : twist B H (c • T) = c • twist B H T :=
  adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.smul_apply, twist_tmul, twist_tmul, map_smul, Adjointable.smul_apply,
      Adjointable.smul_apply, tmul_smul_right, tmul_smul_right, smul_add]

lemma twist_add (S T : 𝓛[B](F)) : twist B H (S + T) = twist B H S + twist B H T :=
  adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.add_apply, twist_tmul, twist_tmul, twist_tmul, map_add,
      Adjointable.add_apply, Adjointable.add_apply, tmul_add_right, tmul_add_right]
    abel

lemma twist_mul (S T : 𝓛[B](F)) : twist B H (S * T) = twist B H S * twist B H T :=
  adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.mul_apply, twist_tmul B T, Adjointable.map_add, twist_tmul, twist_tmul,
      twist_tmul, evenProj_evenProj, oddProj_evenProj, evenProj_oddProj, oddProj_oddProj,
      tmul_zero_left, tmul_zero_left, add_zero, zero_add, map_mul]
    rfl

lemma star_twist (T : 𝓛[B](F)) : star (twist B H T) = twist B H (star T) := by
  have h1 : star (tensorOne B H F (evenProj H)) = tensorOne B H F (evenProj H) := by
    rw [← map_star, star_evenProj]
  have h2 : star (tensorOne B H F (oddProj H)) = tensorOne B H F (oddProj H) := by
    rw [← map_star, star_oddProj]
  rw [twist, twist, star_add, star_mul, star_mul, h1, h2, star_idTensor, star_idTensor,
    tensorOne_mul_idTensor, tensorOne_mul_idTensor, map_star]

lemma twist_grading (T : 𝓛[B](F)) : twist B H (grading T) = grading (twist B H T) :=
  adjointable_ext_tmul B fun ξ x => by
    rw [twist_tmul, grading_adjointable_apply (twist B H T), gradingOp_tmul, twist_tmul, map_add,
      gradingOp_tmul, gradingOp_tmul, evenProj_gradingOp, oddProj_gradingOp,
      GradedHilbertModule.gradingOp_gradingOp, GradedHilbertModule.gradingOp_gradingOp,
      ← grading_adjointable_apply, ← grading_adjointable_apply]

variable (H F) in
/-- Vault `koszul_twisted_operator_existence` for the scalar action (the graded commutant of
`ι(ℂ)` is all of `𝓛_B(F)`). -/
theorem exists_oneTensor :
    ∃ τ : 𝓛[B](F) →⋆ᵍ 𝓛[B](H ⊗ᴴ[B] F), ∀ (T : 𝓛[B](F)) (ξ : H) (x : F),
      τ T (tmul B ξ x) =
        tmul B ((2⁻¹ : ℂ) • (ξ + gradingOp (A := ℂ) ξ)) (T x) +
          tmul B ((2⁻¹ : ℂ) • (ξ - gradingOp (A := ℂ) ξ)) (grading T x) :=
  ⟨{ toFun := twist B H
     map_smul' := twist_smul B
     map_zero' := by simpa using twist_smul B (H := H) (F := F) 0 0
     map_add' := twist_add B
     map_mul' := twist_mul B
     map_star' := fun T => (star_twist B T).symm
     map_grading' := twist_grading B }, twist_tmul B⟩

variable (H F) in
/-- The **Koszul-twisted operator** `T ↦ 1 ⊗̂ T`, a graded ⋆-homomorphism
`𝓛_B(F) → 𝓛_B(H ⊗ F)` with `(1 ⊗̂ T)(ξ ⊗ x) = (-1)^{∂T ∂ξ} ξ ⊗ T x` on homogeneous elements
(vault `koszul_twisted_operators`, `hilbert_space_tensor_identities`). -/
def oneTensor : 𝓛[B](F) →⋆ᵍ 𝓛[B](H ⊗ᴴ[B] F) := (exists_oneTensor B H F).choose

lemma oneTensor_tmul (T : 𝓛[B](F)) (ξ : H) (x : F) :
    oneTensor B H F T (tmul B ξ x) =
      tmul B ((2⁻¹ : ℂ) • (ξ + gradingOp (A := ℂ) ξ)) (T x) +
        tmul B ((2⁻¹ : ℂ) • (ξ - gradingOp (A := ℂ) ξ)) (grading T x) :=
  (exists_oneTensor B H F).choose_spec T ξ x

/-- The defining formula of `1 ⊗̂ T` in terms of the even and odd projections of `H`. -/
lemma oneTensor_tmul' (T : 𝓛[B](F)) (ξ : H) (x : F) :
    oneTensor B H F T (tmul B ξ x) =
      tmul B (evenProj H ξ) (T x) + tmul B (oddProj H ξ) (grading T x) :=
  oneTensor_tmul B T ξ x

/-- On even vectors there is no sign. -/
lemma oneTensor_tmul_of_even (T : 𝓛[B](F)) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ) (x : F) :
    oneTensor B H F T (tmul B ξ x) = tmul B ξ (T x) := by
  have h : (2⁻¹ : ℂ) • (ξ + ξ) = ξ := by module
  rw [oneTensor_tmul, hξ, sub_self, smul_zero, tmul_zero_left, add_zero, h]

/-- On odd vectors `1 ⊗̂ T` acts through `ε(T)`. -/
lemma oneTensor_tmul_of_odd (T : 𝓛[B](F)) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ) (x : F) :
    oneTensor B H F T (tmul B ξ x) = tmul B ξ (grading T x) := by
  have h : (2⁻¹ : ℂ) • (ξ - -ξ) = ξ := by module
  rw [oneTensor_tmul, hξ, add_neg_cancel, smul_zero, tmul_zero_left, zero_add, h]

/-- For even `T` there is no sign: `1 ⊗̂ T = 1 ⊗ T`. -/
lemma oneTensor_tmul_of_isEven {T : 𝓛[B](F)} (hT : IsEven T) (ξ : H) (x : F) :
    oneTensor B H F T (tmul B ξ x) = tmul B ξ (T x) := by
  rw [oneTensor_tmul', hT, ← tmul_add_left, evenProj_add_oddProj]

/-- For odd `T`: `(1 ⊗̂ T)(ξ ⊗ x) = γ ξ ⊗ T x`. -/
lemma oneTensor_tmul_of_isOdd {T : 𝓛[B](F)} (hT : IsOdd T) (ξ : H) (x : F) :
    oneTensor B H F T (tmul B ξ x) = tmul B (gradingOp (A := ℂ) ξ) (T x) := by
  have h : evenProj H ξ - oddProj H ξ = gradingOp (A := ℂ) ξ := by
    simp only [evenProj_apply, oddProj_apply]
    module
  rw [oneTensor_tmul', hT, Adjointable.neg_apply, tmul_neg_right, ← sub_eq_add_neg,
    ← tmul_sub_left, h]

/-- An even operator on a graded Hilbert space commutes with the grading operator. -/
lemma gradingOp_apply_of_isEven {X : 𝓛[ℂ](H)} (hX : IsEven X) (ξ : H) :
    gradingOp (A := ℂ) (X ξ) = X (gradingOp (A := ℂ) ξ) := by
  have h := congrArg (fun Y : 𝓛[ℂ](H) => Y (gradingOp (A := ℂ) ξ)) hX
  simp only [grading_adjointable_apply, GradedHilbertModule.gradingOp_gradingOp] at h
  exact h

/-- An odd operator on a graded Hilbert space anticommutes with the grading operator. -/
lemma gradingOp_apply_of_isOdd {X : 𝓛[ℂ](H)} (hX : IsOdd X) (ξ : H) :
    gradingOp (A := ℂ) (X ξ) = -X (gradingOp (A := ℂ) ξ) := by
  have h := congrArg (fun Y : 𝓛[ℂ](H) => Y (gradingOp (A := ℂ) ξ)) hX
  simp only [grading_adjointable_apply, GradedHilbertModule.gradingOp_gradingOp,
    Adjointable.neg_apply] at h
  exact h

variable (H F) in
/-- Vault `hilbert_space_tensor_identities`, item 3: `X ⊗ 1` and `1 ⊗̂ T` graded-commute. -/
theorem gradedCommute_tensorOne_oneTensor :
    GradedHom.GradedCommute (tensorOne B H F) (oneTensor B H F) where
  even_left X T hX := adjointable_ext_tmul B fun ξ x => by
    have h0 : evenProj H (X ξ) = X (evenProj H ξ) := by
      rw [evenProj_apply, evenProj_apply, gradingOp_apply_of_isEven hX, X.map_smul, X.map_add]
    have h1 : oddProj H (X ξ) = X (oddProj H ξ) := by
      rw [oddProj_apply, oddProj_apply, gradingOp_apply_of_isEven hX, X.map_smul,
        sub_eq_add_neg, sub_eq_add_neg, X.map_add, X.map_neg]
    rw [Adjointable.mul_apply, Adjointable.mul_apply, tensorOne_tmul, oneTensor_tmul',
      oneTensor_tmul', Adjointable.map_add, tensorOne_tmul, tensorOne_tmul, h0, h1]
  even_right X T hT := adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.mul_apply, Adjointable.mul_apply, tensorOne_tmul,
      oneTensor_tmul_of_isEven B hT, oneTensor_tmul_of_isEven B hT, tensorOne_tmul]
  odd_odd X T hX hT := adjointable_ext_tmul B fun ξ x => by
    rw [Adjointable.neg_apply, Adjointable.mul_apply, Adjointable.mul_apply, tensorOne_tmul,
      oneTensor_tmul_of_isOdd B hT, oneTensor_tmul_of_isOdd B hT, tensorOne_tmul,
      gradingOp_apply_of_isOdd hX, tmul_neg_left]

lemma hinner_evenProj (η ζ : H) : ⟪evenProj H η, ζ⟫_[ℂ] = ⟪η, evenProj H ζ⟫_[ℂ] := by
  rw [Adjointable.hinner_adjoint, ← Adjointable.star_apply, star_evenProj]

lemma hinner_oddProj (η ζ : H) : ⟪oddProj H η, ζ⟫_[ℂ] = ⟪η, oddProj H ζ⟫_[ℂ] := by
  rw [Adjointable.hinner_adjoint, ← Adjointable.star_apply, star_oddProj]

/-- `(θ_{ξ,η} ⊗ 1)(1 ⊗̂ T) = θ_ξ T θ_{η₀}⋆ + θ_ξ ε(T) θ_{η₁}⋆` for the creation operators `θ_ξ` and
the even and odd parts `η₀`, `η₁` of `η`. -/
lemma tensorOne_θ_mul_oneTensor (ξ η : H) (T : 𝓛[B](F)) :
    tensorOne B H F (θ ℂ ξ η) * oneTensor B H F T =
      (InteriorTensor.creation (scalarHom B F) ξ).comp
          (T.comp (InteriorTensor.creation (scalarHom B F) (evenProj H η)).adj) +
        (InteriorTensor.creation (scalarHom B F) ξ).comp
          ((grading T).comp (InteriorTensor.creation (scalarHom B F) (oddProj H η)).adj) :=
  adjointable_ext_tmul B fun ζ x => by
    rw [Adjointable.mul_apply, oneTensor_tmul', Adjointable.map_add, tensorOne_tmul,
      tensorOne_tmul, θ_apply, θ_apply, smul_op_tmul, smul_op_tmul]
    simp only [Adjointable.add_apply, Adjointable.comp_apply, Adjointable.adj_apply,
      InteriorTensor.creation_apply, InteriorTensor.creation_adjoint_tmul, scalarHom_apply_apply,
      Adjointable.map_smul, hinner_evenProj, hinner_oddProj]

/-- Vault `hilbert_space_tensor_identities`, item 3: `X ⊗̂ T = (X ⊗ 1)(1 ⊗̂ T)` is compact if `X`
and `T` are. -/
theorem tensorOne_mul_oneTensor_mem_compacts {X : 𝓛[ℂ](H)} (hX : X ∈ 𝒦[ℂ](H)) {T : 𝓛[B](F)}
    (hT : T ∈ 𝒦[B](F)) : tensorOne B H F X * oneTensor B H F T ∈ 𝒦[B](H ⊗ᴴ[B] F) := by
  have hcl : IsClosed ((𝒦[B](H ⊗ᴴ[B] F) : Set 𝓛[B](H ⊗ᴴ[B] F))) := ClosedStarIdeal.isClosed _
  let f : 𝓛[ℂ](H) →ₗ[ℂ] 𝓛[B](H ⊗ᴴ[B] F) :=
    { toFun := fun X => tensorOne B H F X * oneTensor B H F T
      map_add' := fun X Y => by rw [map_add, add_mul]
      map_smul' := fun c X => by rw [map_smul, smul_mul_assoc]; rfl }
  have hf : Continuous f :=
    (InteriorTensor.continuous_tensorOneHom (scalarHom B F)).mul continuous_const
  refine map_mem_of_mem_closure_span (s := Set.range fun p : H × H => θ ℂ p.1 p.2)
    (p := 𝒦[B](H ⊗ᴴ[B] F)) hcl f hf ?_ hX
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  change tensorOne B H F (θ ℂ ξ η) * oneTensor B H F T ∈ 𝒦[B](H ⊗ᴴ[B] F)
  rw [tensorOne_θ_mul_oneTensor, mem_compacts_iff]
  exact add_mem
    (comp_mem_compactOperators_left _ (comp_mem_compactOperators_right hT _))
    (comp_mem_compactOperators_left _
      (comp_mem_compactOperators_right (grading_mem_compacts hT) _))

/-! ### Isometries and sums in the Hilbert space variable -/

section IsometryLinear

open scoped TensorProduct RightActions
open InteriorTensor

/-- `ξ ⊗ x ↦ V ξ ⊗ x` on the algebraic tensor product. -/
def isometryTensorLinear (V : EvenIsometry ℂ H H') : H ⊗[ℂ] F →ₗ[ℂ] H' ⊗ᴴ[B] F :=
  TensorProduct.lift ((tmulₗ (scalarHom B F)).comp V.toLinearMap)

omit [CompleteSpace H] in
@[simp] lemma isometryTensorLinear_tmul (V : EvenIsometry ℂ H H') (ξ : H) (x : F) :
    isometryTensorLinear B V (ξ ⊗ₜ[ℂ] x) = tmul B (V ξ) x := rfl

lemma isometryTensorLinear_hinner (V : EvenIsometry ℂ H H') (z w : H ⊗[ℂ] F) :
    ⟪isometryTensorLinear B V z, isometryTensorLinear B V w⟫_[B] =
      tinner (scalarHom B F) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', tinner_add_left]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul η y =>
      rw [isometryTensorLinear_tmul, isometryTensorLinear_tmul, hinner_tmul, tinner_tmul,
        V.hinner_map]

lemma isometryTensorLinear_rightAct (V : EvenIsometry ℂ H H') (b : B) (z : H ⊗[ℂ] F) :
    isometryTensorLinear B V (rightAct b z) = isometryTensorLinear B V z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ x =>
    rw [rightAct_tmul, isometryTensorLinear_tmul, isometryTensorLinear_tmul,
      InteriorTensor.tmul_smul_op]

lemma isometryTensorLinear_gradingTensor (V : EvenIsometry ℂ H H') (z : H ⊗[ℂ] F) :
    isometryTensorLinear B V (gradingTensor ℂ B z) =
      gradingOp (A := B) (isometryTensorLinear B V z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := B) (E := H' ⊗ᴴ[B] F)).map_add _ _).symm
  | tmul ξ x =>
    rw [gradingTensor_tmul, isometryTensorLinear_tmul, isometryTensorLinear_tmul,
      InteriorTensor.gradingOp_tmul, V.map_gradingOp]

end IsometryLinear

variable (F) in
/-- Vault `hilbert_space_tensor_maps`, item 3 (existence). -/
theorem exists_isometryTensor (V : EvenIsometry ℂ H H') :
    ∃ W : EvenIsometry B (H ⊗ᴴ[B] F) (H' ⊗ᴴ[B] F), ∀ (ξ : H) (x : F),
      W (tmul B ξ x) = tmul B (V ξ) x :=
  ⟨{ toLinearMap := (InteriorTensor.lift (scalarHom B F) (isometryTensorLinear B V)
        (isometryTensorLinear_hinner B V)).toLinearMap
     map_smul_op' := fun u b => InteriorTensor.lift_smul_op _ _ _
        (isometryTensorLinear_rightAct B V) u b
     hinner_map' := InteriorTensor.hinner_lift _ _ _
     map_gradingOp' := InteriorTensor.lift_gradingOp _ _ _
        (isometryTensorLinear_gradingTensor B V) },
    fun ξ x => InteriorTensor.lift_tmul _ _ _ ξ x⟩

variable (F) in
/-- The even isometry `V ⊗ 1 : H ⊗ F → H' ⊗ F` of an even isometry `V : H → H'` of graded Hilbert
spaces; surjectivity of `V` is not required. `Ad(V ⊗ 1)` on compact operators is
`(isometryTensor B F V).embCompacts`. -/
def isometryTensor (V : EvenIsometry ℂ H H') : EvenIsometry B (H ⊗ᴴ[B] F) (H' ⊗ᴴ[B] F) :=
  (exists_isometryTensor B F V).choose

@[simp] lemma isometryTensor_tmul (V : EvenIsometry ℂ H H') (ξ : H) (x : F) :
    isometryTensor B F V (tmul B ξ x) = tmul B (V ξ) x :=
  (exists_isometryTensor B F V).choose_spec ξ x

/-- `(Y ⊗ 1)(V ⊗ 1) = (V ⊗ 1)(X ⊗ 1)` whenever `Y V = V X`. -/
lemma tensorOne_isometryTensor (V : EvenIsometry ℂ H H') (X : 𝓛[ℂ](H)) (Y : 𝓛[ℂ](H'))
    (h : ∀ ξ, Y (V ξ) = V (X ξ)) (u : H ⊗ᴴ[B] F) :
    tensorOne B H' F Y (isometryTensor B F V u) =
      isometryTensor B F V (tensorOne B H F X u) := by
  have h' := InteriorTensor.ext_of_tmul (scalarHom B F)
    ((tensorOne B H' F Y).toLinearMap ∘ₗ (isometryTensor B F V).toLinearMap)
    ((isometryTensor B F V).toLinearMap ∘ₗ (tensorOne B H F X).toLinearMap)
    ((tensorOne B H' F Y).continuous.comp (isometryTensor B F V).continuous)
    ((isometryTensor B F V).continuous.comp (tensorOne B H F X).continuous)
    (fun ξ x => by
      change tensorOne B H' F Y (isometryTensor B F V (tmul B ξ x)) =
        isometryTensor B F V (tensorOne B H F X (tmul B ξ x))
      rw [isometryTensor_tmul, tensorOne_tmul, tensorOne_tmul, isometryTensor_tmul, h])
  exact congrArg (fun L : (H ⊗ᴴ[B] F) →ₗ[ℂ] (H' ⊗ᴴ[B] F) => L u) h'

/-- `(1 ⊗̂ T)(V ⊗ 1) = (V ⊗ 1)(1 ⊗̂ T)`. -/
lemma oneTensor_isometryTensor (V : EvenIsometry ℂ H H') (T : 𝓛[B](F)) (u : H ⊗ᴴ[B] F) :
    oneTensor B H' F T (isometryTensor B F V u) =
      isometryTensor B F V (oneTensor B H F T u) := by
  have h' := InteriorTensor.ext_of_tmul (scalarHom B F)
    ((oneTensor B H' F T).toLinearMap ∘ₗ (isometryTensor B F V).toLinearMap)
    ((isometryTensor B F V).toLinearMap ∘ₗ (oneTensor B H F T).toLinearMap)
    ((oneTensor B H' F T).continuous.comp (isometryTensor B F V).continuous)
    ((isometryTensor B F V).continuous.comp (oneTensor B H F T).continuous)
    (fun ξ x => by
      change oneTensor B H' F T (isometryTensor B F V (tmul B ξ x)) =
        isometryTensor B F V (oneTensor B H F T (tmul B ξ x))
      have h0 : evenProj H' (V ξ) = V (evenProj H ξ) := by
        rw [evenProj_apply, evenProj_apply, V.map_smul, V.map_add, V.map_gradingOp]
      have h1 : oddProj H' (V ξ) = V (oddProj H ξ) := by
        rw [oddProj_apply, oddProj_apply, V.map_smul, V.map_sub, V.map_gradingOp]
      rw [isometryTensor_tmul, oneTensor_tmul', oneTensor_tmul', EvenIsometry.map_add,
        isometryTensor_tmul, isometryTensor_tmul, h0, h1])
  exact congrArg (fun L : (H ⊗ᴴ[B] F) →ₗ[ℂ] (H' ⊗ᴴ[B] F) => L u) h'

/-- If `Y` maps `H'` into `V(H)`, then `Y ⊗ 1` maps `H' ⊗ F` into `(V ⊗ 1)(H ⊗ F)`. -/
lemma tensorOne_mem_range_isometryTensor (V : EvenIsometry ℂ H H') (Y : 𝓛[ℂ](H'))
    (hY : ∀ η, Y η ∈ Set.range V) (y : H' ⊗ᴴ[B] F) :
    tensorOne B H' F Y y ∈ Set.range (isometryTensor B F V) := by
  have hp : IsClosed ((LinearMap.range (isometryTensor B F V).toLinearMap :
      Submodule ℂ (H' ⊗ᴴ[B] F)) : Set (H' ⊗ᴴ[B] F)) :=
    (isometryTensor B F V).isClosed_range
  refine mem_of_dense_span (InteriorTensor.dense_span_tmul (scalarHom B F)) hp
    (tensorOne B H' F Y).toLinearMap (tensorOne B H' F Y).continuous ?_ y
  rintro _ ⟨⟨η, x⟩, rfl⟩
  obtain ⟨ξ, hξ⟩ := hY η
  refine ⟨tmul B ξ x, ?_⟩
  change isometryTensor B F V (tmul B ξ x) = tensorOne B H' F Y (tmul B η x)
  rw [isometryTensor_tmul, tensorOne_tmul, hξ]

/-- The adjoint of `(Z ⊗ 1)(1 ⊗̂ T)` is `(1 ⊗̂ T⋆)(Z⋆ ⊗ 1)`. -/
lemma adjoint_tensorOne_mul_oneTensor (Z : 𝓛[ℂ](H)) (T : 𝓛[B](F)) (y : H ⊗ᴴ[B] F) :
    (tensorOne B H F Z * oneTensor B H F T).adjoint y =
      oneTensor B H F (star T) (tensorOne B H F (star Z) y) := by
  change (oneTensor B H F T).adjoint ((tensorOne B H F Z).adjoint y) = _
  rw [← Adjointable.star_apply, ← Adjointable.star_apply, ← map_star, ← map_star]

/-- `Ad(V ⊗ 1)(X ⊗̂ T) = Ad(V)(X) ⊗̂ T` for compact `X` on `H`. -/
theorem isEmb_isometryTensor (V : EvenIsometry ℂ H H') (X : 𝒦[ℂ](H)) (T : 𝓛[B](F)) :
    EvenIsometry.IsEmb (isometryTensor B F V)
      (tensorOne B H F (X : 𝓛[ℂ](H)) * oneTensor B H F T)
      (tensorOne B H' F (V.embCompacts X : 𝓛[ℂ](H')) * oneTensor B H' F T) := by
  have hX := EvenIsometry.isEmb_embCompacts V X
  refine ⟨fun e => ?_, fun e => ?_, fun y => ?_, fun y => ?_⟩
  · rw [Adjointable.mul_apply, Adjointable.mul_apply, oneTensor_isometryTensor,
      tensorOne_isometryTensor B V _ _ hX.comm]
  · rw [adjoint_tensorOne_mul_oneTensor, adjoint_tensorOne_mul_oneTensor,
      tensorOne_isometryTensor B V (star (X : 𝓛[ℂ](H))) _ hX.comm_adj,
      oneTensor_isometryTensor]
  · rw [Adjointable.mul_apply]
    exact tensorOne_mem_range_isometryTensor B V _ hX.range _
  · rw [adjoint_tensorOne_mul_oneTensor]
    obtain ⟨e, he⟩ := tensorOne_mem_range_isometryTensor B V
      (star (V.embCompacts X : 𝓛[ℂ](H'))) hX.range_adj y
    rw [← he, oneTensor_isometryTensor]
    exact ⟨_, rfl⟩

variable (H H' F) in
/-- `(H ⊕ H') ⊗ F ≅ (H ⊗ F) ⊕ (H' ⊗ F)` (vault `interior_tensor_product_maps`, item 3). -/
abbrev sumUnitary :
    EvenUnitary B ((H ⊕[ℂ] H') ⊗ᴴ[B] F) ((H ⊗ᴴ[B] F) ⊕[B] (H' ⊗ᴴ[B] F)) :=
  InteriorTensor.sumUnitary (scalarHom B F)

end HilbTensor

/-! ### Compact operators on the algebra -/

section LeftMul

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- `a ↦ L_a` as a graded ⋆-homomorphism `A → 𝒦_A(A)`. -/
def leftMulCompacts : A →⋆ᵍ 𝒦[A](A) where
  toFun a := ⟨leftMul a, leftMul_mem_compacts a⟩
  map_smul' c a := Subtype.ext (map_smul leftMulHom c a)
  map_zero' := Subtype.ext (map_zero leftMulHom)
  map_add' a b := Subtype.ext (map_add leftMulHom a b)
  map_mul' a b := Subtype.ext (map_mul leftMulHom a b)
  map_star' a := Subtype.ext (map_star leftMulHom a)
  map_grading' a := Subtype.ext (leftMulHom.map_grading a)

variable {A}

@[simp] lemma coe_leftMulCompacts (a : A) : (leftMulCompacts A a : 𝓛[A](A)) = leftMul a := rfl

lemma norm_leftMul (a : A) : ‖leftMul a‖ = ‖a‖ := by
  apply le_antisymm
  · exact NonUnitalStarAlgHom.norm_apply_le (leftMulHom (B := A)).toNonUnitalStarAlgHom a
  · by_cases h : a = 0
    · rw [h, norm_zero]; exact norm_nonneg _
    have h1 : ‖a‖ * ‖a‖ ≤ ‖leftMul a‖ * ‖a‖ :=
      calc ‖a‖ * ‖a‖ = ‖leftMul a (star a)‖ := CStarRing.norm_self_mul_star.symm
        _ ≤ ‖leftMul a‖ * ‖star a‖ := Adjointable.norm_apply_le _ _
        _ = ‖leftMul a‖ * ‖a‖ := by rw [norm_star]
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr h)

lemma norm_leftMulCompacts (a : A) : ‖leftMulCompacts A a‖ = ‖a‖ := norm_leftMul a

omit [Grading A] in
open scoped RightActions in
/-- `θ_{a,b} = L_{a b⋆}`. -/
lemma θ_self_eq_leftMul (a b : A) : θ A a b = leftMul (a * star b) := by
  ext z
  change a * (star b * z) = a * star b * z
  rw [mul_assoc]

variable (A) in
/-- Vault `lance_compacts_on_the_algebra`: `a ↦ L_a` is an isomorphism `A ≅ 𝒦_A(A)`. -/
theorem leftMulCompacts_bijective : Function.Bijective (leftMulCompacts A) := by
  have hiso : Isometry (leftMulCompacts A) :=
    AddMonoidHomClass.isometry_of_norm (leftMulCompacts A) norm_leftMulCompacts
  refine ⟨hiso.injective, fun K => ?_⟩
  let f : A →ₗ[ℂ] 𝒦[A](A) :=
    { toFun := leftMulCompacts A, map_add' := map_add _, map_smul' := map_smul _ }
  have hp : IsClosed ((LinearMap.range f : Submodule ℂ 𝒦[A](A)) : Set 𝒦[A](A)) :=
    hiso.isClosedEmbedding.isClosed_range
  exact mem_of_dense_span (EvenIsometry.dense_span_θ_compacts (A := A) (E := A)) hp
    (LinearMap.id : 𝒦[A](A) →ₗ[ℂ] 𝒦[A](A)) continuous_id (by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨a * star b, Subtype.ext (θ_self_eq_leftMul a b).symm⟩) K

end LeftMul

/-! ### The standard graded Hilbert space -/

section Standard

/-- The **standard graded Hilbert space** `ℓ̂² = ℓ²(ℕ) ⊕ ℓ²(ℕ)ᵒᵖ`, realised as Lean's standard
module over `ℂ`. -/
abbrev StdHilb : Type := StandardModule ℂ

/-- The standard orthonormal basis vector `δ_p` of `ℓ̂²`. -/
def StdHilb.basisVec (p : Bool × ℕ) : StdHilb := StandardModule.coord ℂ p (1 : ℂ)

lemma StdHilb.dense_span_basisVec :
    Dense (Submodule.span ℂ (Set.range StdHilb.basisVec) : Set StdHilb) := by
  refine (StandardModule.coordinates ℂ).dense.mono ?_
  change Submodule.span ℂ _ ≤ Submodule.span ℂ (Set.range StdHilb.basisVec)
  rw [Submodule.span_le]
  rintro _ ⟨⟨p, a⟩, rfl⟩
  have h : StandardModule.coord ℂ p a = a • StdHilb.basisVec p := by
    rw [StdHilb.basisVec, ← Adjointable.map_smul, smul_eq_mul, mul_one]
  change StandardModule.coord ℂ p a ∈ _
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

lemma StdHilb.hinner_basisVec (p q : Bool × ℕ) :
    ⟪StdHilb.basisVec p, StdHilb.basisVec q⟫_[ℂ] = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst h
    rw [ite_eq_left rfl]
    exact ((StandardModule.coordinates ℂ).hinner_coord_self p 1 1).trans (by simp)
  · rw [ite_eq_right h]
    exact (StandardModule.coordinates ℂ).hinner_coord_of_ne h 1 1

lemma StdHilb.gradingOp_basisVec (p : Bool × ℕ) :
    gradingOp (A := ℂ) (StdHilb.basisVec p) = degreeSign p.1 • StdHilb.basisVec p := by
  have h : StdHilb.basisVec p = degreeSign p.1 • gradingOp (A := ℂ) (StdHilb.basisVec p) :=
    (StandardModule.coordinates ℂ).hasDegree p 1
  conv_rhs => rw [h]
  rw [smul_smul, degreeSign_mul_self, one_smul]

instance StdHilb.instSeparableSpace : TopologicalSpace.SeparableSpace StdHilb := by
  have hs : (Set.range StdHilb.basisVec).Countable := Set.countable_range _
  have hsep : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℂ (Set.range StdHilb.basisVec) : Set StdHilb)) :=
    (hs.isSeparable.span (R := ℂ)).closure
  rw [StdHilb.dense_span_basisVec.closure_eq] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- The standard coordinates `a ↦ ξ_p ⊗ a` of `ℓ̂² ⊗ A`. -/
def stdHilbTensorCoordinates : StandardCoordinates A (StdHilb ⊗ᴴ[A] A) where
  coord p := InteriorTensor.creation (scalarHom A A) (StdHilb.basisVec p)
  adj_comp_coord p q := by
    ext a
    change (InteriorTensor.creation (scalarHom A A) (StdHilb.basisVec p)).adjoint
      (InteriorTensor.tmul (scalarHom A A) (StdHilb.basisVec q) a) = _
    rw [InteriorTensor.creation_adjoint_tmul, scalarHom_apply_apply, StdHilb.hinner_basisVec]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h, one_smul]; rfl
    · rw [ite_eq_right h, ite_eq_right h, zero_smul]; rfl
  hasDegree p a := by
    change HilbTensor.tmul A (StdHilb.basisVec p) (grading a) =
      degreeSign p.1 • gradingOp (A := A) (HilbTensor.tmul A (StdHilb.basisVec p) a)
    rw [HilbTensor.gradingOp_tmul, StdHilb.gradingOp_basisVec, HilbTensor.tmul_smul_left,
      smul_smul, degreeSign_mul_self, one_smul]
    rfl
  dense := by
    obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span ℂ (Set.range fun q : (Bool × ℕ) × A =>
        InteriorTensor.creation (scalarHom A A) (StdHilb.basisVec q.1) q.2) := ⟨_, rfl⟩
    rw [← hS]
    have h1 : ∀ (ξ : StdHilb) (a : A), HilbTensor.tmul A ξ a ∈ S.topologicalClosure := by
      intro ξ a
      refine mem_of_dense_span StdHilb.dense_span_basisVec S.isClosed_topologicalClosure
        ((InteriorTensor.tmulₗ (scalarHom A A)).flip a)
        (InteriorTensor.continuous_tmul_fst (scalarHom A A) a) ?_ ξ
      rintro _ ⟨p, rfl⟩
      refine S.le_topologicalClosure ?_
      rw [hS]
      exact Submodule.subset_span ⟨(p, a), rfl⟩
    have h2 : Submodule.span ℂ (Set.range fun p : StdHilb × A => HilbTensor.tmul A p.1 p.2) ≤
        S.topologicalClosure :=
      Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h1 p.1 p.2)
    intro u
    have h3 : u ∈ (S.topologicalClosure : Set _) :=
      closure_minimal h2 S.isClosed_topologicalClosure
        (InteriorTensor.dense_span_tmul (scalarHom A A) u)
    rwa [Submodule.topologicalClosure_coe] at h3

@[simp] lemma stdHilbTensorCoordinates_coord (p : Bool × ℕ) :
    (stdHilbTensorCoordinates A).coord p =
      InteriorTensor.creation (scalarHom A A) (StdHilb.basisVec p) := rfl

/-- `ℓ̂² ⊗ A` carries standard coordinates `a ↦ ξ_p ⊗ a`. -/
theorem nonempty_standardCoordinates_stdHilb_tensor :
    Nonempty (StandardCoordinates A (StdHilb ⊗ᴴ[A] A)) :=
  ⟨stdHilbTensorCoordinates A⟩

/-- Vault `standard_hilbert_module`: `ℓ̂² ⊗ A` is the standard module `Ĥ_A`
(`StandardModule A`, defined in Lean as the completion of finitely supported sequences). -/
theorem nonempty_stdHilbTensorUnitary :
    Nonempty (EvenUnitary A (StdHilb ⊗ᴴ[A] A) (StandardModule A)) := by
  obtain ⟨c⟩ := nonempty_standardCoordinates_stdHilb_tensor A
  exact c.unique (StandardModule.coordinates A)

end Standard

end IndexTheory.HilbertModules

end
