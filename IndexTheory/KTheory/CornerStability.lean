/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.CompactsAlgebra
public import IndexTheory.KTheory.AsymptoticMorphism
public import IndexTheory.HilbertModules.HilbertSpaceTensorIdentities

@[expose] public section

/-!
# Corner stability: `K(B) ≅ K(𝒦_B(S ⊗ B))`

Vault: `statements/graded_matrix_corner_comparison.md` and its proof
`proofs/graded_matrix_corner_comparison_proof.md` (with `standard_matrix_corner_restriction`,
`standard_form_theorem`), generalized from `S = ℂ^{1|1}`, `B` trivially graded and matrices to an
arbitrary graded Hilbert space `S`, an arbitrary graded C⋆-algebra `B` and no matrix entries.

**Status.** Complete (no `sorry`).

## Main definitions and statements

* `cornerHom B S e he he1 : B →⋆ᵍ CompactsAlg B (S ⊗ᴴ[B] B)`, `b ↦ ι_e L_b ι_e⋆` for an even
  (`he : γ e = e`) unit (`he1 : ‖e‖ = 1`) vector `e ∈ S`, with `ι_e(b) = e ⊗ b`
  (`cornerIncl`, the creation operator of `e`); on simple tensors
  `η(b)(s ⊗ b') = ⟨e, s⟩ (e ⊗ b b')` (`cornerHom_apply_tmul`).
* `K_map_cornerHom_bijective`: `η_* : K(B) → K(𝒦_B(S ⊗ B))` is bijective;
  `cornerKEquiv B S e he he1 : K B ≃+ K (CompactsAlg B (S ⊗ᴴ[B] B))` with `toFun = K.map η`
  (`cornerKEquiv_apply`) and inverse the Morita map `csR` (`cornerKEquiv_symm_apply`).
* Generic form: for any graded Hilbert `B`-module `F` and any adjointable even isometry
  `J : B → F`, `csEta J … : B → 𝒦_B(F)`, `b ↦ J L_b J⋆`, and `K_map_csEta_bijective`.

## Proof (Morita route)

Write `D = 𝒦_B(F)` and `η = csEta J …`.

* `T_x = |x⟩ J⋆ ∈ D` (`csKet`, `csKetK`) for `x ∈ F`; `T_x⋆ T_y = η⟨x, y⟩`, `T T_x = T_{T x}`,
  `ε(T_x) = T_{γ x}`; `T_x θ_{J c, y} = θ_{x c, y}` shows that the `T_x d` are dense in `D`.
  Hence `W : F ⊗_η D ≅ D`, `x ⊗ d ↦ T_x d` (`csW`), and, with the coefficient change unitary,
  `V : (H ⊗ F) ⊗_η D ≅ H ⊗ D`, `(ξ ⊗ x) ⊗ d ↦ ξ ⊗ T_x d` (`csV`) — the vault's
  multiplication unitary `U`, with `F` in place of the first-column module.
* `Γ_H = V (· ⊗ 1) V⁻¹ : 𝒦_B(H ⊗ F) → 𝒦_D(H ⊗ D)` (`csGamma`), so that
  `η_*[H ⊗ F, φ] = [H ⊗ D, Γ_H ∘ φ]` (`K_map_csEta_mk`).
* The inverse map is the Morita map `R : K(D) → K(B)` (`csR`), the map of the constant asymptotic
  morphism `D ↪ 𝒦_B(F)` (`asympKMap`): `R[H ⊗ D, Φ] = [H ⊗ F, ψ_H ∘ Φ]` (`csR_mk`), where
  `ψ_H(k ⊗̂ L_d) = k ⊗̂ d` (`csAmp`). It is a well-defined homomorphism for free.
* `Γ_H ∘ ψ_H = id` is checked on the generators `k ⊗̂ L_d` (`csV_conj_tensorOne_mul_oneTensor`);
  `Γ_H` is injective because `η` is faithful, so also `ψ_H ∘ Γ_H = id`.
* `η_* R = id` is then immediate on standard cycles `[ℓ̂² ⊗ D, Φ]`, and `R η_* = id` on
  `[ℓ̂² ⊗ B, Φ] = [ℓ̂² ⊗ F, (1 ⊗ J)_* Φ]` (`csModIsom`, the even isometry `1 ⊗ J`).

## Deviations

* General graded `S`, `B` and the generic isometry `J` instead of `S = ℂ^{1|1}`, trivially graded
  `B`, `D = M₂(B)` and matrix units: no matrix entries are used (Real-friendly formulation).
* The inverse `R` is not defined by corner restriction of standard cycles and the standard-form
  descent; it is the Morita map `asympKMap` of the inclusion `𝒦_B(F) ↪ 𝒦_B(F)`, whose
  well-definedness is already proved. The vault's identities `η_* R = 1` (multiplication unitary)
  and `R η_* = 1` become `Γ_H ψ_H = id` and `ψ_H Γ_H = id`; the zero-summand argument of the vault
  is replaced by the isometry `1 ⊗ J : ℓ̂² ⊗ B → ℓ̂² ⊗ F` and `K.mk_embCompacts`.
* "Even unit vector" is `gradingOp e = e` and `‖e‖ = 1`. Separability of `S` is not used; the
  instance argument is kept in the statements of `K_map_cornerHom_bijective` and `cornerKEquiv`
  only to match the design contract.
-/

open scoped ComplexOrder RightActions TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open HilbertModules MulOpposite

/-! ### Faithful actions -/

section Faithful

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule D E]

/-- For a faithful action `ι : D → 𝓛_A(G)`, `S ⊗ 1 = 0` forces `S = 0`: if `S ⊗ 1 = 0` then
`⟨g, ι⟨Sz, x'⟩ g'⟩ = ⟨(S ⊗ 1)(z ⊗ g), x' ⊗ g'⟩ = 0`. -/
lemma cs_tensorOne_eq_zero (ι : D →⋆ᵍ 𝓛[A](G)) (hιinj : Function.Injective ι) {S : 𝓛[D](E)}
    (h : InteriorTensor.tensorOne ι S = 0) : S = 0 := by
  refine Adjointable.ext fun z => ?_
  rw [Adjointable.zero_apply]
  refine hinner_ext (A := D) fun x' => ?_
  rw [hinner_zero_right, ← star_hinner]
  have hd : ι ⟪S z, x'⟫_[D] = 0 := by
    refine Adjointable.ext fun g' => hinner_ext (A := A) fun g => ?_
    have h1 := InteriorTensor.hinner_tmul ι (S z) x' g g'
    rw [← InteriorTensor.tensorOne_tmul ι S z g, h, Adjointable.zero_apply,
      hinner_zero_left] at h1
    rw [← h1, Adjointable.zero_apply, hinner_zero_right]
  rw [hιinj (hd.trans (map_zero ι).symm), star_zero]

end Faithful

/-! ### Module isometries `1 ⊗ w : H ⊗ E → H ⊗ F` -/

section ModIsom

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (w : EvenIsometry B E F)

variable (H) in
/-- `ξ ⊗ x ↦ ξ ⊗ w x` on the algebraic tensor product. -/
def csModLinear : H ⊗[ℂ] E →ₗ[ℂ] H ⊗ᴴ[B] F :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom B F)).compl₂ w.toLinearMap)

lemma csModLinear_tmul (ξ : H) (x : E) :
    csModLinear H w (ξ ⊗ₜ x) = HilbTensor.tmul B ξ (w x) := rfl

lemma csModLinear_hinner (z z' : H ⊗[ℂ] E) :
    ⟪csModLinear H w z, csModLinear H w z'⟫_[B] =
      InteriorTensor.tinner (scalarHom B E) z z' := by
  induction z using TensorProduct.inductionOn with
  | add z z₁ hz hz₁ => rw [map_add, hinner_add_left, hz, hz₁, InteriorTensor.tinner_add_left]
  | tmul ξ x =>
    induction z' using TensorProduct.inductionOn with
    | add w₀ w₁ hw hw₁ =>
      rw [map_add, hinner_add_right, hw, hw₁, InteriorTensor.tinner_add_right]
    | tmul η y =>
      rw [csModLinear_tmul, csModLinear_tmul, HilbTensor.hinner_tmul_tmul,
        HilbTensor.tinner_tmul_tmul, w.hinner_map]

lemma csModLinear_rightAct (b : B) (z : H ⊗[ℂ] E) :
    csModLinear H w (InteriorTensor.rightAct b z) = csModLinear H w z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_op_add]
  | tmul ξ x =>
    rw [InteriorTensor.rightAct_tmul, csModLinear_tmul, csModLinear_tmul, w.map_smul_op,
      InteriorTensor.tmul_smul_op]

lemma csModLinear_gradingTensor (z : H ⊗[ℂ] E) :
    csModLinear H w (InteriorTensor.gradingTensor ℂ B z) =
      gradingOp (A := B) (csModLinear H w z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, csModLinear_tmul, csModLinear_tmul,
      HilbTensor.gradingOp_tmul, w.map_gradingOp]

variable (H) in
/-- The even isometry `1 ⊗ w : H ⊗ E → H ⊗ F`, `ξ ⊗ x ↦ ξ ⊗ w x`, of an even isometry
`w : E → F` (`HilbTensor.moduleUnitary` is the case of a unitary). -/
def csModIsom : EvenIsometry B (H ⊗ᴴ[B] E) (H ⊗ᴴ[B] F) where
  toLinearMap := (InteriorTensor.lift (scalarHom B E) (csModLinear H w)
    (csModLinear_hinner w)).toLinearMap
  map_smul_op' u b := InteriorTensor.lift_smul_op _ _ _ (csModLinear_rightAct w) u b
  hinner_map' := InteriorTensor.hinner_lift _ _ _
  map_gradingOp' := InteriorTensor.lift_gradingOp _ _ _ (csModLinear_gradingTensor w)

variable {w} in
lemma csModIsom_tmul (ξ : H) (x : E) :
    csModIsom H w (HilbTensor.tmul B ξ x) = HilbTensor.tmul B ξ (w x) :=
  InteriorTensor.lift_tmul _ _ _ ξ x

end ModIsom

/-! ### The generic corner of an even isometry `J : B → F` -/

section Generic

variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F]
variable (J : 𝓛[B](B, F)) (hJ : ∀ a b : B, ⟪J a, J b⟫_[B] = ⟪a, b⟫_[B])
  (hJg : ∀ b : B, J (gradingOp (A := B) b) = gradingOp (A := B) (J b))

/-- The adjointable even isometry `J : B → F` as an `EvenIsometry`. -/
def csIsom : EvenIsometry B B F where
  toLinearMap := J.toLinearMap
  map_smul_op' := J.map_smul_op
  hinner_map' := hJ
  map_gradingOp' := hJg

@[simp] lemma csIsom_apply (b : B) : csIsom J hJ hJg b = J b := rfl

include hJ in
/-- `J⋆ J = 1`. -/
lemma cs_adjoint_apply (b : B) : J.adjoint (J b) = b :=
  hinner_ext (A := B) fun a => by rw [← Adjointable.hinner_adjoint, hJ]

include hJ hJg in
/-- `J⋆` commutes with the gradings. -/
lemma cs_adjoint_gradingOp (y : F) :
    J.adjoint (gradingOp (A := B) y) = grading (J.adjoint y) := by
  refine hinner_ext (A := B) fun a => ?_
  rw [← Adjointable.hinner_adjoint]
  calc ⟪J a, gradingOp (A := B) y⟫_[B]
      = ⟪gradingOp (A := B) (J (gradingOp (A := B) a)), gradingOp (A := B) y⟫_[B] := by
        rw [hJg, GradedHilbertModule.gradingOp_gradingOp]
    _ = grading ⟪J (gradingOp (A := B) a), y⟫_[B] := GradedHilbertModule.hinner_gradingOp _ _
    _ = grading ⟪gradingOp (A := B) a, J.adjoint y⟫_[B] := by rw [Adjointable.hinner_adjoint]
    _ = ⟪gradingOp (A := B) (gradingOp (A := B) a), gradingOp (A := B) (J.adjoint y)⟫_[B] :=
        (GradedHilbertModule.hinner_gradingOp _ _).symm
    _ = ⟪a, grading (J.adjoint y)⟫_[B] := by
        rw [GradedHilbertModule.gradingOp_gradingOp]; rfl

/-- `J L_b J⋆` as an adjointable operator on `F`. -/
def csCorner (b : B) : 𝓛[B](F) := J.comp ((leftMul b).comp J.adj)

lemma csCorner_apply (b : B) (y : F) : csCorner J b y = J (b * J.adjoint y) := rfl

include hJ in
/-- `J L_b J⋆` is the transport of `L_b` along `J`. -/
lemma isEmb_csCorner (b : B) :
    EvenIsometry.IsEmb (csIsom J hJ hJg) (leftMul b) (csCorner J b) where
  comm a := by
    change J (b * J.adjoint (J a)) = J (b * a)
    rw [cs_adjoint_apply J hJ]
  comm_adj a := by
    change J (star b * J.adjoint (J a)) = J (star b * a)
    rw [cs_adjoint_apply J hJ]
  range y := ⟨b * J.adjoint y, rfl⟩
  range_adj y := ⟨star b * J.adjoint y, rfl⟩

/-- The **corner homomorphism** `η : B → 𝒦_B(F)`, `b ↦ J L_b J⋆`. -/
def csEta : B →⋆ᵍ CompactsAlg B F :=
  (CompactsAlg.of B F).comp ((csIsom J hJ hJg).embCompacts.comp (leftMulCompacts B))

omit [CompleteSpace F] in
variable (B F) in
/-- The operator of an element of `CompactsAlg B F`. -/
abbrev csOp (d : CompactsAlg B F) : 𝓛[B](F) := ((CompactsAlg.to B F d : 𝒦[B](F)) : 𝓛[B](F))

/-- `η(b) = J L_b J⋆`. -/
lemma csOp_csEta (b : B) : csOp B F (csEta J hJ hJg b) = csCorner J b :=
  EvenIsometry.embCompacts_eq_of_isEmb (K := leftMulCompacts B b) (isEmb_csCorner J hJ hJg b)

/-- `η(b) y = J (b J⋆ y)`. -/
lemma csEta_apply (b : B) (y : F) : csOp B F (csEta J hJ hJg b) y = J (b * J.adjoint y) := by
  rw [csOp_csEta]; rfl

/-! #### The operators `T_x = |x⟩ J⋆` -/

/-- `T_x = |x⟩ J⋆ : y ↦ x ⟨J⋆ y⟩`, with adjoint `z ↦ J ⟨x, z⟩`. -/
def csKet (x : F) : 𝓛[B](F) :=
  ⟨fun y => x <• J.adjoint y, fun z => J ⟪x, z⟫_[B], fun y z => by
    rw [hinner_smul_op_left, ← Adjointable.adjoint_hinner, hinner_self_def]⟩

lemma csKet_apply (x y : F) : csKet J x y = x <• J.adjoint y := rfl

lemma csKet_adjoint (x z : F) : (csKet J x).adjoint z = J ⟪x, z⟫_[B] := rfl

/-- `T_{x c} = θ_{x, J c⋆}`. -/
lemma csKet_smul_op (x : F) (c : B) : csKet J (x <• c) = θ B x (J (star c)) := by
  ext y
  rw [csKet_apply, θ_apply, Adjointable.hinner_adjoint, hinner_self_def, star_star,
    smul_op_smul_op]

/-- `x ↦ T_x` as a linear map. -/
def csKetₗ : F →ₗ[ℂ] 𝓛[B](F) where
  toFun := csKet J
  map_add' x x' := Adjointable.ext fun _ => smul_op_add x x' _
  map_smul' c x := Adjointable.ext fun _ => smul_op_smul_complex c x _

lemma norm_csKet_le (x : F) : ‖csKet J x‖ ≤ ‖J.adj‖ * ‖x‖ := by
  rw [Adjointable.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  change ‖x <• J.adjoint y‖ ≤ _
  calc ‖x <• J.adjoint y‖ ≤ ‖x‖ * ‖J.adj y‖ := norm_smul_op_le _ _
    _ ≤ ‖x‖ * (‖J.adj‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (Adjointable.norm_apply_le _ _) (norm_nonneg _)
    _ = ‖J.adj‖ * ‖x‖ * ‖y‖ := by ring

lemma continuous_csKet : Continuous (csKet J) :=
  AddMonoidHomClass.continuous_of_bound (csKetₗ J) ‖J.adj‖ (norm_csKet_le J)

/-- `T_x` is compact. -/
lemma csKet_mem (x : F) : csKet J x ∈ 𝒦[B](F) := by
  have h := map_mem_closure (continuous_csKet J) (mem_closure_range_smul_op (A := B) x)
    (t := (𝒦[B](F) : Set 𝓛[B](F))) (by
      rintro _ ⟨c, rfl⟩
      change csKet J (x <• c) ∈ 𝒦[B](F)
      rw [csKet_smul_op]
      exact θ_mem_compacts _ _)
  rwa [(ClosedStarIdeal.isClosed _).closure_eq] at h

/-- `T T_x = T_{T x}`. -/
lemma mul_csKet (T : 𝓛[B](F)) (x : F) : T * csKet J x = csKet J (T x) :=
  Adjointable.ext fun _ => Adjointable.map_smul_op T x _

/-- `T_x⋆ T_y = J L_{⟨x, y⟩} J⋆`. -/
lemma star_csKet_mul_csKet (x y : F) :
    star (csKet J x) * csKet J y = csCorner J ⟪x, y⟫_[B] :=
  Adjointable.ext fun z => by
    change J ⟪x, y <• J.adjoint z⟫_[B] = J (⟪x, y⟫_[B] * J.adjoint z)
    rw [hinner_smul_op_right]

include hJ hJg in
/-- `ε(T_x) = T_{γ x}`. -/
lemma grading_csKet (x : F) : grading (csKet J x) = csKet J (gradingOp (A := B) x) :=
  Adjointable.ext fun y => by
    rw [grading_adjointable_apply, csKet_apply, csKet_apply,
      GradedHilbertModule.gradingOp_smul_op, cs_adjoint_gradingOp J hJ hJg,
      Grading.grading_grading]

/-! #### `T_x` in `D = CompactsAlg B F` -/

lemma csOp_injective : Function.Injective (csOp B F) := fun _ _ h => Subtype.ext h

/-- `T_x` as an element of `D = 𝒦_B(F)`. -/
def csKetK (x : F) : CompactsAlg B F := CompactsAlg.of B F ⟨csKet J x, csKet_mem J x⟩

lemma csOp_csKetK (x : F) : csOp B F (csKetK J x) = csKet J x := rfl

/-- `x ↦ T_x ∈ D` as a linear map. -/
def csKetKₗ : F →ₗ[ℂ] CompactsAlg B F where
  toFun := csKetK J
  map_add' x x' := csOp_injective ((csKetₗ J).map_add x x')
  map_smul' c x := csOp_injective ((csKetₗ J).map_smul c x)

lemma csKetKₗ_apply (x : F) : csKetKₗ J x = csKetK J x := rfl

/-- `d T_x = T_{d x}` in `D`. -/
lemma mul_csKetK (d : CompactsAlg B F) (x : F) :
    d * csKetK J x = csKetK J (csOp B F d x) :=
  csOp_injective (mul_csKet J (csOp B F d) x)

/-- `T_x⋆ T_y = η⟨x, y⟩` in `D`. -/
lemma star_csKetK_mul_csKetK (x y : F) :
    star (csKetK J x) * csKetK J y = csEta J hJ hJg ⟪x, y⟫_[B] :=
  csOp_injective ((star_csKet_mul_csKet J x y).trans (csOp_csEta J hJ hJg _).symm)

include hJ hJg in
/-- `ε(T_x) = T_{γ x}` in `D`. -/
lemma grading_csKetK (x : F) : grading (csKetK J x) = csKetK J (gradingOp (A := B) x) :=
  csOp_injective (grading_csKet J hJ hJg x)

/-! #### The unitary `W : F ⊗_η D ≅ D`, `x ⊗ d ↦ T_x d` -/

/-- `x ⊗ d ↦ T_x d` on the algebraic tensor product. -/
def csWₗ : F ⊗[ℂ] CompactsAlg B F →ₗ[ℂ] CompactsAlg B F :=
  TensorProduct.lift ((LinearMap.mul ℂ (CompactsAlg B F)).comp (csKetKₗ J))

lemma csWₗ_tmul (x : F) (d : CompactsAlg B F) :
    csWₗ J (x ⊗ₜ[ℂ] d) = csKetK J x * d := rfl

/-- The left action `b ↦ L_{η(b)}` of `B` on `D`. -/
abbrev csι : B →⋆ᵍ 𝓛[CompactsAlg B F](CompactsAlg B F) := leftMulHom.comp (csEta J hJ hJg)

lemma csWₗ_hinner (z w : F ⊗[ℂ] CompactsAlg B F) :
    ⟪csWₗ J z, csWₗ J w⟫_[CompactsAlg B F] = InteriorTensor.tinner (csι J hJ hJg) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left]
  | tmul x d =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right]
    | tmul y d' =>
      rw [csWₗ_tmul, csWₗ_tmul, InteriorTensor.tinner_tmul, hinner_self_def, hinner_self_def]
      change star (csKetK J x * d) * (csKetK J y * d') =
        star d * (csEta J hJ hJg ⟪x, y⟫_[B] * d')
      rw [← star_csKetK_mul_csKetK J hJ hJg]
      simp only [star_mul, mul_assoc]

lemma csWₗ_rightAct (d'' : CompactsAlg B F) (z : F ⊗[ℂ] CompactsAlg B F) :
    csWₗ J (InteriorTensor.rightAct d'' z) = csWₗ J z <• d'' := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul x d =>
    rw [InteriorTensor.rightAct_tmul, csWₗ_tmul, csWₗ_tmul]
    exact (mul_assoc _ _ _).symm

include hJ hJg in
lemma csWₗ_gradingTensor (z : F ⊗[ℂ] CompactsAlg B F) :
    csWₗ J (InteriorTensor.gradingTensor B (CompactsAlg B F) z) =
      gradingOp (A := CompactsAlg B F) (csWₗ J z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul x d =>
    rw [InteriorTensor.gradingTensor_tmul, csWₗ_tmul, csWₗ_tmul]
    change csKetK J (gradingOp (A := B) x) * grading d = grading (csKetK J x * d)
    rw [map_mul, grading_csKetK J hJ hJg]

include hJ in
/-- `T_x θ_{J c, y} = θ_{x c, y}`. -/
lemma csKetK_mul_θ (x y : F) (c : B) :
    csKetK J x * CompactsAlg.of B F ⟨θ B (J c) y, θ_mem_compacts _ _⟩ =
      CompactsAlg.of B F ⟨θ B (x <• c) y, θ_mem_compacts _ _⟩ :=
  csOp_injective ((mul_θ (csKet J x) (J c) y).trans
    (by rw [csKet_apply, cs_adjoint_apply J hJ]; rfl))

include hJ in
/-- The `T_x d` span a dense subspace of `D`: `θ_{x c, y} = T_x θ_{J c, y}` and `x c → x`. -/
lemma dense_range_csWₗ : Dense (Set.range (csWₗ J)) := by
  set p := (LinearMap.range (csWₗ J)).topologicalClosure
  have hp : IsClosed (p : Set (CompactsAlg B F)) :=
    (LinearMap.range (csWₗ J)).isClosed_topologicalClosure
  have hθ : ∀ x y : F, CompactsAlg.of B F ⟨θ B x y, θ_mem_compacts x y⟩ ∈ p := by
    intro x y
    have hc : Continuous fun z : F => CompactsAlg.of B F ⟨θ B z y, θ_mem_compacts z y⟩ :=
      (EvenIsometry.continuous_θ continuous_id continuous_const).subtype_mk _
    have h := map_mem_closure hc (mem_closure_range_smul_op (A := B) x)
      (t := (p : Set (CompactsAlg B F))) (by
        rintro _ ⟨c, rfl⟩
        exact (LinearMap.range (csWₗ J)).le_topologicalClosure
          (LinearMap.mem_range.2 ⟨_, (csWₗ_tmul J x _).trans (csKetK_mul_θ J hJ x y c)⟩))
    rwa [hp.closure_eq] at h
  intro d
  have h := mem_of_dense_span (EvenIsometry.dense_span_θ_compacts (A := B) (E := F)) (p := p)
    hp
    { toFun := CompactsAlg.of B F, map_add' := map_add _, map_smul' := map_smul _ }
    continuous_id (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hθ x y) d
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h

/-- The even unitary `W : F ⊗_η D ≅ D`, `x ⊗ d ↦ T_x d`. -/
def csW : EvenUnitary (CompactsAlg B F) (F ⊗_[csι J hJ hJg] CompactsAlg B F) (CompactsAlg B F) :=
  InteriorTensor.unitary (csι J hJ hJg) (csWₗ J) (csWₗ_hinner J hJ hJg) (csWₗ_rightAct J)
    (csWₗ_gradingTensor J hJ hJg) (dense_range_csWₗ J hJ)

lemma csW_tmul (x : F) (d : CompactsAlg B F) :
    csW J hJ hJg (InteriorTensor.tmul (csι J hJ hJg) x d) = csKetK J x * d :=
  InteriorTensor.lift_tmul _ _ _ x d

/-! #### The unitary `V : (H ⊗ F) ⊗_η D ≅ H ⊗ D` and the map `Γ_H` -/

section Hilb

variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]

/-- The even unitary `V : (H ⊗ F) ⊗_η D ≅ H ⊗ D`, `(ξ ⊗ x) ⊗ d ↦ ξ ⊗ T_x d`. -/
def csV : EvenUnitary (CompactsAlg B F) ((H ⊗ᴴ[B] F) ⊗_[csι J hJ hJg] CompactsAlg B F)
    (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F) :=
  (HilbTensor.coeffUnitary B H F (csEta J hJ hJg)).trans
    (HilbTensor.moduleUnitary (CompactsAlg B F) H (csW J hJ hJg))

variable {H} in
lemma csV_tmul_tmul (ξ : H) (x : F) (d : CompactsAlg B F) :
    csV J hJ hJg H (InteriorTensor.tmul (csι J hJ hJg) (HilbTensor.tmul B ξ x) d) =
      HilbTensor.tmul (CompactsAlg B F) ξ (csKetK J x * d) := by
  rw [csV, EvenUnitary.trans_apply, HilbTensor.coeffUnitary_tmul_tmul,
    HilbTensor.moduleUnitary_tmul, csW_tmul]

/-- `Γ_H : 𝒦_B(H ⊗ F) → 𝒦_D(H ⊗ D)`, `T ↦ V (T ⊗ 1) V⁻¹`. -/
def csGamma : 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ 𝒦[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F) :=
  (csV J hJ hJg H).toIsometry.embCompacts.comp
    (pushforwardHom (csEta J hJ hJg) (GradedHom.id 𝒦[B](H ⊗ᴴ[B] F)))

variable {H} in
lemma coe_csGamma (T : 𝒦[B](H ⊗ᴴ[B] F)) :
    (csGamma J hJ hJg H T : 𝓛[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F)) =
      (csV J hJ hJg H).conj (InteriorTensor.tensorOne (csι J hJ hJg) (T : 𝓛[B](H ⊗ᴴ[B] F))) :=
  EvenUnitary.embCompacts_toIsometry _ _

variable {H} in
/-- `V ((X ⊗̂ d) ⊗ 1) V⁻¹ = X ⊗̂ L_d` for `X ∈ 𝓑(H)`, `d ∈ D`. -/
lemma csV_conj_tensorOne_mul_oneTensor (X : 𝓛[ℂ](H)) (d : CompactsAlg B F) :
    (csV J hJ hJg H).conj (InteriorTensor.tensorOne (csι J hJ hJg)
        (HilbTensor.tensorOne B H F X * HilbTensor.oneTensor B H F (csOp B F d))) =
      HilbTensor.tensorOne (CompactsAlg B F) H (CompactsAlg B F) X *
        HilbTensor.oneTensor (CompactsAlg B F) H (CompactsAlg B F) (leftMul d) := by
  refine InteriorTensor.conj_eq_of_tmul_tmul_left (scalarHom B F) (csι J hJ hJg)
    (csV J hJ hJg H) fun ξ x d' => ?_
  have h0 : d * (csKetK J x * d') = csKetK J (csOp B F d x) * d' := by
    rw [← mul_assoc, mul_csKetK]
  have h1 : grading (leftMul d) (csKetK J x * d') =
      csKetK J (grading (csOp B F d) x) * d' := by
    rw [show grading (leftMul d) = leftMul (grading d) from (leftMulHom.map_grading d).symm]
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * d') (mul_csKetK J (grading d) x))
  rw [InteriorTensor.tensorOne_tmul, Adjointable.mul_apply, HilbTensor.oneTensor_tmul',
    Adjointable.map_add, HilbTensor.tensorOne_tmul, HilbTensor.tensorOne_tmul,
    InteriorTensor.tmul_add_left, EvenUnitary.map_add, csV_tmul_tmul, csV_tmul_tmul,
    csV_tmul_tmul, Adjointable.mul_apply, HilbTensor.oneTensor_tmul', Adjointable.map_add,
    HilbTensor.tensorOne_tmul, HilbTensor.tensorOne_tmul, h1]
  exact congrArg₂ (· + ·) (congrArg _ h0.symm) rfl

/-- `η` is injective. -/
lemma csEta_injective : Function.Injective (csEta J hJ hJg) := fun _ _ h =>
  ((EvenIsometry.embCompacts_injective _).comp (leftMulCompacts_bijective B).1) h

/-- The action `b ↦ L_{η(b)}` of `B` on `D` is faithful. -/
lemma csι_injective : Function.Injective (csι J hJ hJg) := fun _ _ h =>
  csEta_injective J hJ hJg ((leftMulCompacts_bijective (CompactsAlg B F)).1 (Subtype.ext h))

/-- `Γ_H` is injective. -/
lemma csGamma_injective : Function.Injective (csGamma J hJ hJg H) :=
  (EvenIsometry.embCompacts_injective _).comp ((injective_iff_map_eq_zero
    (pushforwardHom (csEta J hJ hJg) (GradedHom.id 𝒦[B](H ⊗ᴴ[B] F)))).2 fun _ hS =>
    Subtype.ext (cs_tensorOne_eq_zero (csι J hJ hJg) (csι_injective J hJ hJg)
      (congrArg Subtype.val hS)))

variable [TopologicalSpace.SeparableSpace H]

variable (B F) in
/-- `ψ_H : 𝒦_D(H ⊗ D) → 𝒦_B(H ⊗ F)`, `k ⊗̂ L_d ↦ k ⊗̂ d` (the amplification of the inclusion
`D = 𝒦_B(F)`), defined as `Q ∘ (id ⊗̂ incl) ∘ J⁻¹`. -/
def csAmp : 𝒦[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F) →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] F) :=
  (ampQ H B F).comp ((MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) (CompactsAlg.to B F)).comp
    (gradedHomInverse (ampJ H (CompactsAlg B F)) (ampJ_bijective H (CompactsAlg B F))))

/-- `ψ_H (k ⊗̂ L_d) = k ⊗̂ d`. -/
lemma csAmp_ampJ_tmul (k : 𝒦[ℂ](H)) (d : CompactsAlg B F) :
    csAmp B F H (ampJ H (CompactsAlg B F) (MaxGradedTensor.tmul k d)) =
      ampQ H B F (MaxGradedTensor.tmul k (CompactsAlg.to B F d)) :=
  (congrArg (fun w => ampQ H B F (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H))
      (CompactsAlg.to B F) w))
    (gradedHomInverse_apply (ampJ H (CompactsAlg B F)) (ampJ_bijective H (CompactsAlg B F))
      (MaxGradedTensor.tmul k d))).trans
    (congrArg (ampQ H B F) (MaxGradedTensor.map_tmul (GradedHom.id 𝒦[ℂ](H))
      (CompactsAlg.to B F) k d))

/-- `Γ_H ∘ ψ_H = id`. -/
lemma csGamma_comp_csAmp : (csGamma J hJ hJg H).comp (csAmp B F H) = GradedHom.id _ :=
  hom_ext_ampJ H (CompactsAlg B F) fun k d => by
    have h2 : (csGamma J hJ hJg H (ampQ H B F (MaxGradedTensor.tmul k (CompactsAlg.to B F d))) :
        𝓛[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F)) =
        (ampJ H (CompactsAlg B F) (MaxGradedTensor.tmul k d) :
          𝓛[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F)) :=
      (coe_csGamma J hJ hJg _).trans (((congrArg (fun T => (csV J hJ hJg H).conj
        (InteriorTensor.tensorOne (csι J hJ hJg) T))
          (coe_ampQ_tmul H B F k (CompactsAlg.to B F d))).trans
        (csV_conj_tensorOne_mul_oneTensor J hJ hJg (k : 𝓛[ℂ](H)) d)).trans
        (coe_ampJ_tmul H (CompactsAlg B F) k d).symm)
    exact (congrArg (csGamma J hJ hJg H) (csAmp_ampJ_tmul H k d)).trans (Subtype.ext h2)

/-- `ψ_H ∘ J = Q ∘ (id ⊗̂ incl)`. -/
lemma csAmp_comp_ampJ :
    (csAmp B F H).comp (ampJ H (CompactsAlg B F)) =
      (ampQ H B F).comp (MaxGradedTensor.map (GradedHom.id 𝒦[ℂ](H)) (CompactsAlg.to B F)) :=
  MaxGradedTensor.hom_ext fun k d => (csAmp_ampJ_tmul H k d).trans
    (congrArg (ampQ H B F) (MaxGradedTensor.map_tmul (GradedHom.id 𝒦[ℂ](H))
      (CompactsAlg.to B F) k d)).symm

/-- `ψ_H ∘ Γ_H = id`. -/
lemma csAmp_csGamma (T : 𝒦[B](H ⊗ᴴ[B] F)) : csAmp B F H (csGamma J hJ hJg H T) = T :=
  csGamma_injective J hJ hJg H
    (DFunLike.congr_fun (csGamma_comp_csAmp J hJ hJg H) (csGamma J hJ hJg H T))

end Hilb

/-! #### The Morita map `R : K(D) → K(B)` -/

variable (B F) in
/-- The Morita map `R : K(𝒦_B(F)) → K(B)`, `[H ⊗ D, Φ] ↦ [H ⊗ F, ψ_H ∘ Φ]`: the map induced by
the (constant) asymptotic morphism `D = 𝒦_B(F) ↪ 𝒦_B(F)`. -/
def csR : K (CompactsAlg B F) →+ K B :=
  asympKMap (F := GHilb.of F) ((AsymptoticAlgebra.const 𝒦[B](F)).comp (CompactsAlg.to B F))

set_option maxHeartbeats 400000 in
-- the rewrite with `amp_const` unifies `GHilb.of F`-instances with those of `F`
/-- `R [H ⊗ D, Φ] = [H ⊗ F, ψ_H ∘ Φ]`. -/
theorem csR_mk (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
    (Φ : 𝒮 →⋆ᵍ 𝒦[CompactsAlg B F](H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F)) :
    csR B F (K.mk ⟨GHilb.of (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F), Φ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[B] F), (csAmp B F H).comp Φ⟩ := by
  have h1 := asympKMap_mk (F := GHilb.of F)
    ((AsymptoticAlgebra.const 𝒦[B](F)).comp (CompactsAlg.to B F)) H Φ
  have h2 : amp H ((AsymptoticAlgebra.const 𝒦[B](F)).comp (CompactsAlg.to B F)) =
      (AsymptoticAlgebra.const 𝒦[B](H ⊗ᴴ[B] F)).comp (csAmp B F H) :=
    amp_const H (CompactsAlg.to B F) (csAmp B F H) (csAmp_comp_ampJ H)
  have h3 : ((AsymptoticAlgebra.const 𝒦[B](H ⊗ᴴ[B] F)).comp (csAmp B F H)).comp Φ =
      (AsymptoticAlgebra.const 𝒦[B](H ⊗ᴴ[B] F)).comp ((csAmp B F H).comp Φ) :=
    GradedHom.ext fun _ => rfl
  have h4 := cayleyClass_const (GHilb.of (H ⊗ᴴ[B] F)) ((csAmp B F H).comp Φ)
  refine h1.trans (Eq.trans ?_ h4)
  rw [h2, h3]

/-- `η_* [H ⊗ F, φ] = [H ⊗ D, Γ_H ∘ φ]`. -/
theorem K_map_csEta_mk (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H]
    [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H] [GradedHilbertModule ℂ H]
    (φ : 𝒮 →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] F)) :
    K.map (csEta J hJ hJg) (K.mk ⟨GHilb.of (H ⊗ᴴ[B] F), φ⟩) =
      K.mk ⟨GHilb.of (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F), (csGamma J hJ hJg H).comp φ⟩ :=
  (K.map_mk _ _).trans (K.mk_embCompacts
    (G := GHilb.of ((H ⊗ᴴ[B] F) ⊗_[csι J hJ hJg] CompactsAlg B F))
    (G' := GHilb.of (H ⊗ᴴ[CompactsAlg B F] CompactsAlg B F))
    (csV J hJ hJg H).toIsometry (pushforwardHom (csEta J hJ hJg) φ)).symm

/-- `R ∘ η_* = id`. -/
theorem csR_K_map_csEta (x : K B) : csR B F (K.map (csEta J hJ hJg) x) = x := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : 𝒮 →⋆ᵍ 𝒦[B](↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B),
      x = K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B), Φ⟩ :=
    K.exists_mk_stdHilbTensor x
  have hx : K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B), Φ⟩ =
      K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] F),
        (csModIsom (GHilb.of StdHilb : GHilb ℂ) (csIsom J hJ hJg)).embCompacts.comp Φ⟩ :=
    (K.mk_embCompacts (G := GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] B))
      (G' := GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] F))
      (csModIsom (GHilb.of StdHilb : GHilb ℂ) (csIsom J hJ hJg)) Φ).symm
  rw [hx, K_map_csEta_mk]
  exact (csR_mk (GHilb.of StdHilb) _).trans
    (congrArg (fun φ => K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[B] F), φ⟩)
      (GradedHom.ext fun f => csAmp_csGamma J hJ hJg (GHilb.of StdHilb : GHilb ℂ) _))

/-- `η_* ∘ R = id`. -/
theorem K_map_csEta_csR (y : K (CompactsAlg B F)) : K.map (csEta J hJ hJg) (csR B F y) = y := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : 𝒮 →⋆ᵍ 𝒦[CompactsAlg B F](↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[
        CompactsAlg B F] CompactsAlg B F),
      y = K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[CompactsAlg B F] CompactsAlg B F),
        Φ⟩ :=
    K.exists_mk_stdHilbTensor y
  refine (congrArg (K.map (csEta J hJ hJg)) (csR_mk (GHilb.of StdHilb) Φ)).trans
    ((K_map_csEta_mk J hJ hJg _ _).trans ?_)
  exact congrArg (fun φ => K.mk ⟨GHilb.of (↥(GHilb.of StdHilb : GHilb ℂ) ⊗ᴴ[CompactsAlg B F]
      CompactsAlg B F), φ⟩)
    (GradedHom.ext fun f => DFunLike.congr_fun
      (csGamma_comp_csAmp J hJ hJg (GHilb.of StdHilb : GHilb ℂ)) (Φ f))

/-- **Corner stability** (generic form): for an adjointable even isometry `J : B → F`, the corner
homomorphism `η : B → 𝒦_B(F)`, `b ↦ J L_b J⋆`, induces an isomorphism `K(B) ≅ K(𝒦_B(F))`. -/
theorem K_map_csEta_bijective : Function.Bijective (K.map (csEta J hJ hJg)) :=
  ⟨Function.LeftInverse.injective (csR_K_map_csEta J hJ hJg),
    Function.RightInverse.surjective (K_map_csEta_csR J hJ hJg)⟩

end Generic

/-! ### Corner stability for `S ⊗ B` -/

section Corner

variable (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable (S : GHilb ℂ)

/-- A unit vector has `⟨e, e⟩ = 1`. -/
lemma cs_hinner_self_eq_one_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul ℂᵐᵒᵖ E] [CStarModule ℂᵐᵒᵖ E] {e : E} (he1 : ‖e‖ = 1) : ⟪e, e⟫_[ℂ] = 1 := by
  have h0 : 0 ≤ ⟪e, e⟫_[ℂ] := MulOpposite.unop_nonneg.2 CStarModule.inner_self_nonneg
  rw [Complex.eq_coe_norm_of_nonneg h0, ← norm_sq_eq_norm_hinner, he1]
  norm_num

/-- `ι_e : B → S ⊗ B`, `b ↦ e ⊗ b` (the creation operator of `e`). -/
abbrev cornerIncl (e : S) : 𝓛[B](B, S ⊗ᴴ[B] B) := InteriorTensor.creation (scalarHom B B) e

variable {S}

lemma cornerIncl_hinner {e : S} (he1 : ‖e‖ = 1) (a b : B) :
    ⟪cornerIncl B S e a, cornerIncl B S e b⟫_[B] = ⟪a, b⟫_[B] := by
  rw [InteriorTensor.creation_apply, InteriorTensor.creation_apply, HilbTensor.hinner_tmul_tmul,
    cs_hinner_self_eq_one_of_norm he1, one_smul]

lemma cornerIncl_gradingOp {e : S} (he : gradingOp (A := ℂ) e = e) (b : B) :
    cornerIncl B S e (gradingOp (A := B) b) = gradingOp (A := B) (cornerIncl B S e b) := by
  rw [InteriorTensor.creation_apply, InteriorTensor.creation_apply, HilbTensor.gradingOp_tmul, he]

variable (S)

/-- The **corner homomorphism** `B → 𝒦_B(S ⊗ B)`, `b ↦ ι_e L_b ι_e⋆`, of an even unit vector
`e` of a graded Hilbert space `S`, where `ι_e(b) = e ⊗ b`. -/
def cornerHom (e : S) (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1) :
    B →⋆ᵍ CompactsAlg B (S ⊗ᴴ[B] B) :=
  csEta (cornerIncl B S e) (cornerIncl_hinner B he1) (cornerIncl_gradingOp B he)

/-- `η(b)(s ⊗ b') = ⟨e, s⟩ (e ⊗ b b')`. -/
theorem cornerHom_apply_tmul (e : S) (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1)
    (b : B) (s : S) (b' : B) :
    ((CompactsAlg.to B (S ⊗ᴴ[B] B) (cornerHom B S e he he1 b) : 𝒦[B](S ⊗ᴴ[B] B)) :
        𝓛[B](S ⊗ᴴ[B] B)) (HilbTensor.tmul B s b') =
      ⟪e, s⟫_[ℂ] • HilbTensor.tmul B e (b * b') := by
  refine (csEta_apply _ _ _ b _).trans ?_
  rw [InteriorTensor.creation_adjoint_tmul, scalarHom_apply_apply, mul_smul_comm,
    Adjointable.map_smul, InteriorTensor.creation_apply]

/-- **Corner stability**: for an even unit vector `e` of a separable graded Hilbert space `S` and
any graded C⋆-algebra `B`, the corner homomorphism `B → 𝒦_B(S ⊗ B)` induces an isomorphism
`K(B) ≅ K(𝒦_B(S ⊗ B))`. -/
theorem K_map_cornerHom_bijective [TopologicalSpace.SeparableSpace S] (e : S)
    (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1) :
    Function.Bijective (K.map (cornerHom B S e he he1)) :=
  K_map_csEta_bijective _ _ _

/-- The corner stability isomorphism `K(B) ≅ K(𝒦_B(S ⊗ B))`, `x ↦ η_* x`. -/
def cornerKEquiv [TopologicalSpace.SeparableSpace S] (e : S) (he : gradingOp (A := ℂ) e = e)
    (he1 : ‖e‖ = 1) : K B ≃+ K (CompactsAlg B (S ⊗ᴴ[B] B)) :=
  AddEquiv.ofBijective (K.map (cornerHom B S e he he1)) (K_map_cornerHom_bijective B S e he he1)

@[simp] theorem cornerKEquiv_apply [TopologicalSpace.SeparableSpace S] (e : S)
    (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1) (x : K B) :
    cornerKEquiv B S e he he1 x = K.map (cornerHom B S e he he1) x := rfl

@[simp] theorem cornerKEquiv_symm_apply [TopologicalSpace.SeparableSpace S] (e : S)
    (he : gradingOp (A := ℂ) e = e) (he1 : ‖e‖ = 1) (y : K (CompactsAlg B (S ⊗ᴴ[B] B))) :
    (cornerKEquiv B S e he he1).symm y = csR B (S ⊗ᴴ[B] B) y :=
  (AddEquiv.symm_apply_eq _).2 (K_map_csEta_csR _ _ _ y).symm

end Corner

end IndexTheory.KTheory

end
