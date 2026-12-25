/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Continuity
public import IndexTheory.HilbertModules.InteriorTensor
public import IndexTheory.HilbertModules.Unitaries
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

/-!
# Maps out of the interior tensor product

Vault: `propositions/lance_interior_tensor_product.md`,
`propositions/lance_approximate_unit_density.md`,
`statements/evaluation_of_interval_submodules.md` (the construction of `V_t`),
`statements/interior_tensor_product_isomorphisms.md` (part 3, direct sums).

* Values on simple tensors: `inner_tmul`, `tmul_smul_op`, `gradingOp_tmul`, `tensorOne_tmul`, and
  density of their span (`dense_span_tmul`).
* `InteriorTensor.lift L`: a complex-linear `L : E ⊗[ℂ] F → G` into a Hilbert `B`-module with
  `⟨L z, L w⟩ = ⟨z, w⟩` (Lance's form) descends through the null space and extends isometrically to
  `E ⊗_ι F`. If `L` is `B`-linear, grading preserving and has dense range, the extension is an even
  unitary (`InteriorTensor.unitary`), and it intertwines `T ⊗ 1` with any `T'` such that
  `L ∘ (T ⊗ id) = T' ∘ L` (`unitary_tensorOne`).
* `mem_closure_range_smul_op`: `x ∈ closure {x a : a ∈ A}` in every Hilbert `A`-module (via an
  approximate unit).
* `InteriorTensor.pushUnitary`: the **abstract evaluation lemma**. For `ψ : A → B` and a
  `ψ`-linear, inner-product preserving (`⟨j ξ, j η⟩ = ψ ⟨ξ, η⟩`), grading preserving
  `j : M → G` whose values `j(ξ) b` span a dense subspace, `ξ ⊗ b ↦ j(ξ) b` is an even unitary
  `M ⊗_ψ B ≅ G`.
* `InteriorTensor.sumUnitary`: `(E ⊕ F) ⊗_ψ B ≅ (E ⊗_ψ B) ⊕ (F ⊗_ψ B)`.
* `InteriorTensor.creation x`: the creation operator `y ↦ x ⊗ y`, adjointable with adjoint
  `x' ⊗ y ↦ ι(⟨x, x'⟩) y`; `tensorOne_mem_compacts` (Lance, Prop. 4.7): `T ⊗ 1` is compact for
  compact `T` when `ι(A) ⊆ 𝒦_B(F)`, from `θ_{x a, x'} ⊗ 1 = θ_x ι(a) θ_{x'}⋆`.
* `leftMul_mem_compacts` and the pushforward `pushforwardHom ψ φ : C → 𝒦_B(E ⊗_ψ B)` (vault
  `pushforward_lands_in_compacts`).
-/

open scoped RightActions CStarAlgebra TensorProduct Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite UniformSpace TensorProduct Filter

/-! ### Density of `E A` in `E` (approximate units) -/

section Density

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- Vault `lance_approximate_unit_density`: along an increasing approximate unit `(e)`,
`x e → x`. Indeed `⟨x e - x, x e - x⟩ = e a e - e a - a e + a` with `a = ⟨x, x⟩`. -/
lemma tendsto_smul_op_approximateUnit (x : E) :
    Tendsto (fun e : A => x <• e) (CStarAlgebra.approximateUnit A) (𝓝 x) := by
  set l := CStarAlgebra.approximateUnit A
  have hl := CStarAlgebra.increasingApproximateUnit (A := A)
  set a := ⟪x, x⟫_[A]
  -- `e a e → a`
  have h1 : Tendsto (fun e : A => e * a * e) l (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun e : A => ‖a * e - a‖ + ‖e * a - a‖) l (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_left a)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right a)))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hl.eventually_norm] with e he
    calc ‖e * a * e - a‖ = ‖e * (a * e - a) + (e * a - a)‖ := by congr 1; noncomm_ring
      _ ≤ ‖e‖ * ‖a * e - a‖ + ‖e * a - a‖ := (norm_add_le _ _).trans
          (add_le_add_left (norm_mul_le _ _) _)
      _ ≤ ‖a * e - a‖ + ‖e * a - a‖ := by
          gcongr; exact mul_le_of_le_one_left (norm_nonneg _) he
  have h3 : Tendsto (fun e : A => ⟪x <• e - x, x <• e - x⟫_[A]) l (𝓝 0) := by
    have h4 : Tendsto (fun e : A => e * a * e - e * a - a * e + a) l (𝓝 (a - a - a + a)) :=
      ((h1.sub (hl.tendsto_mul_right a)).sub (hl.tendsto_mul_left a)).add
        (tendsto_const_nhds (x := a))
    rw [show a - a - a + a = 0 by abel] at h4
    refine h4.congr' ?_
    filter_upwards [hl.eventually_star_eq] with e he
    simp only [hinner_sub_left, hinner_sub_right, hinner_smul_op_left, hinner_smul_op_right, he, a]
    noncomm_ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 := (continuous_norm.tendsto (0 : A)).comp h3
  rw [norm_zero] at h5
  have h6 := (Real.continuous_sqrt.tendsto 0).comp h5
  rw [Real.sqrt_zero] at h6
  refine h6.congr fun e => ?_
  simp only [Function.comp_apply]
  rw [← norm_eq_sqrt_norm_hinner (A := A)]

/-- `x` lies in the closure of `{x a : a ∈ A}`. -/
lemma mem_closure_range_smul_op (x : E) : x ∈ closure (Set.range fun a : A => x <• a) := by
  have : (CStarAlgebra.approximateUnit A).NeBot :=
    (CStarAlgebra.increasingApproximateUnit (A := A)).neBot
  exact mem_closure_of_tendsto (tendsto_smul_op_approximateUnit x)
    (Eventually.of_forall fun e => ⟨e, rfl⟩)

/-- If the values of a map `j : M → E` exhaust `E`, then the vectors `j(ξ) a` span a dense
subspace. -/
lemma dense_span_smul_op_of_surjective {M : Type*} {j : M → E} (hj : Function.Surjective j) :
    Dense (Submodule.span ℂ (Set.range fun p : M × A => j p.1 <• p.2) : Set E) := by
  intro x
  obtain ⟨ξ, rfl⟩ := hj x
  refine closure_mono ?_ (mem_closure_range_smul_op (A := A) (j ξ))
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨(ξ, a), rfl⟩

end Density

namespace InteriorTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

/-! ### Values on simple tensors -/

@[simp] lemma hinner_tmul (x x' : E) (y y' : F) :
    ⟪tmul ι x y, tmul ι x' y'⟫_[B] = ⟪y, ι ⟪x, x'⟫_[A] y'⟫_[B] := by
  rw [tmul_def, tmul_def, hinner_toCompl_mk, tinner_tmul]

@[simp] lemma tmul_smul_op (x : E) (y : F) (b : B) : tmul ι x y <• b = tmul ι x (y <• b) := by
  rw [tmul_def, toCompl_mk_smul_op]; rfl

/-- `(x, y) ↦ x ⊗ y` as a bilinear map. -/
def tmulₗ : E →ₗ[ℂ] F →ₗ[ℂ] E ⊗_[ι] F :=
  (TensorProduct.mk ℂ E F).compr₂ ((toCompl ι).toLinearMap ∘ₗ Alg.mk E ι)

@[simp] lemma tmulₗ_apply (x : E) (y : F) : tmulₗ ι x y = tmul ι x y := rfl

@[simp] lemma tmul_add_left (x x' : E) (y : F) :
    tmul ι (x + x') y = tmul ι x y + tmul ι x' y := by
  simp only [← tmulₗ_apply, map_add, LinearMap.add_apply]

@[simp] lemma tmul_add_right (x : E) (y y' : F) :
    tmul ι x (y + y') = tmul ι x y + tmul ι x y' := by
  simp only [← tmulₗ_apply, map_add]

@[simp] lemma tmul_smul_left (c : ℂ) (x : E) (y : F) : tmul ι (c • x) y = c • tmul ι x y := by
  simp only [← tmulₗ_apply, map_smul, LinearMap.smul_apply]

@[simp] lemma tmul_smul_right (c : ℂ) (x : E) (y : F) : tmul ι x (c • y) = c • tmul ι x y := by
  simp only [← tmulₗ_apply, map_smul]

@[simp] lemma tmul_zero_left (y : F) : tmul ι (0 : E) y = 0 := by
  simp only [← tmulₗ_apply, map_zero, LinearMap.zero_apply]

@[simp] lemma tmul_zero_right (x : E) : tmul ι x (0 : F) = 0 := by
  simp only [← tmulₗ_apply, map_zero]

lemma gradingOp_toCompl_mk (z : E ⊗[ℂ] F) :
    gradingOp (A := B) (toCompl ι (Alg.mk E ι z)) =
      toCompl ι (Alg.mk E ι (gradingTensor A B z)) :=
  gradingCLM_toCompl_mk ι z

@[simp] lemma gradingOp_tmul (x : E) (y : F) :
    gradingOp (A := B) (tmul ι x y) = tmul ι (gradingOp (A := A) x) (gradingOp (A := B) y) :=
  gradingOp_toCompl_mk ι _

@[simp] lemma tensorOne_tmul (T : 𝓛[A](E)) (x : E) (y : F) :
    tensorOne ι T (tmul ι x y) = tmul ι (T x) y :=
  tensorOne_toCompl_mk ι T _

/-- For a faithful action `ι`, `S ↦ S ⊗ 1` is injective: if `S ⊗ 1 = 0` then
`⟨g, ι⟨Sz, x'⟩ g'⟩ = ⟨(S ⊗ 1)(z ⊗ g), x' ⊗ g'⟩ = 0` for all `g, g'`, so `⟨Sz, x'⟩ = 0`. -/
lemma tensorOne_eq_zero_of_injective (hι : Function.Injective ι) {S : 𝓛[A](E)}
    (h : tensorOne ι S = 0) : S = 0 := by
  refine Adjointable.ext fun z => ?_
  rw [Adjointable.zero_apply]
  refine hinner_ext (A := A) fun x' => ?_
  rw [hinner_zero_right, ← star_hinner]
  have hd : ι ⟪S z, x'⟫_[A] = 0 := by
    refine Adjointable.ext fun g' => hinner_ext (A := B) fun g => ?_
    have h1 := hinner_tmul ι (S z) x' g g'
    rw [← tensorOne_tmul ι S z g, h, Adjointable.zero_apply, hinner_zero_left] at h1
    rw [← h1, Adjointable.zero_apply, hinner_zero_right]
  rw [hι (hd.trans (map_zero ι).symm), star_zero]

lemma continuous_tensorOne (T : 𝓛[A](E)) : Continuous (tensorOne ι T) :=
  (tensorOneCLM ι T).continuous

/-- The image of `E ⊗[ℂ] F` in the completion lies in the span of the simple tensors. -/
lemma toCompl_mk_mem_span (z : E ⊗[ℂ] F) :
    toCompl ι (Alg.mk E ι z) ∈ Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.subset_span ⟨(x, y), rfl⟩
  | add z w hz hw => rw [map_add, map_add]; exact Submodule.add_mem _ hz hw

/-- The simple tensors span a dense subspace of `E ⊗_ι F`. -/
lemma dense_span_tmul :
    Dense (Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2) : Set (E ⊗_[ι] F)) := by
  refine (denseRange_toCompl ι).mono ?_
  rintro _ ⟨q, rfl⟩
  induction q using Alg.induction_on with | _ z => exact toCompl_mk_mem_span ι z

/-- Two continuous maps out of `E ⊗_ι F` that are additive and agree on simple tensors agree. -/
lemma ext_of_tmul {G : Type*} [TopologicalSpace G] [T2Space G] [AddCommGroup G] [Module ℂ G]
    (f g : E ⊗_[ι] F →ₗ[ℂ] G) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y, f (tmul ι x y) = g (tmul ι x y)) : f = g := by
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2), f u = g u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨p, rfl⟩ := hu; exact h p.1 p.2
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [hu]
  exact LinearMap.ext fun u => congrFun ((Continuous.ext_on (dense_span_tmul ι) hf hg) hspan) u

/-- Vault `graded_interior_tensor_product_structure`, item 1 (uniqueness): the grading `γ` of
`E ⊗_ι F` is the only bounded linear map with `γ(x ⊗ y) = γ_E x ⊗ γ_F y`. -/
theorem gradingCLM_unique (g : E ⊗_[ι] F →L[ℂ] E ⊗_[ι] F)
    (hg : ∀ x y, g (tmul ι x y) = tmul ι (gradingOp (A := A) x) (gradingOp (A := B) y)) :
    g = gradingCLM ι :=
  ContinuousLinearMap.coe_injective <| ext_of_tmul ι g.toLinearMap (gradingCLM ι).toLinearMap
    g.continuous (gradingCLM ι).continuous fun x y => by
      rw [ContinuousLinearMap.coe_coe, hg]
      exact (gradingOp_tmul ι x y).symm

/-! ### Lifting isometric maps -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [CompleteSpace G]

section Lift

variable (L : E ⊗[ℂ] F →ₗ[ℂ] G) (hL : ∀ z w, ⟪L z, L w⟫_[B] = tinner ι z w)

include hL in
lemma nullSpace_le_ker : nullSpace E ι ≤ LinearMap.ker L := by
  intro z hz
  rw [LinearMap.mem_ker]
  have h0 : inner Bᵐᵒᵖ (L z) (L z) = 0 := by
    rw [← op_hinner, hL, (mem_nullSpace ι).mp hz, op_zero]
  exact CStarModule.inner_self.mp h0

/-- `L` descended to `E ⊗_A F`. -/
def Alg.lift : Alg E ι →ₗ[ℂ] G := (nullSpace E ι).liftQ L (nullSpace_le_ker ι L hL)

@[simp] lemma Alg.lift_mk (z : E ⊗[ℂ] F) : Alg.lift ι L hL (Alg.mk E ι z) = L z := rfl

lemma Alg.norm_lift (q : Alg E ι) : ‖Alg.lift ι L hL q‖ = ‖q‖ := by
  induction q using Alg.induction_on with | _ z => ?_
  rw [Alg.lift_mk, norm_eq_sqrt_norm_hinner (A := B), hL,
    CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) (Alg.mk E ι z), Alg.inner_mk, norm_op]

/-- `L` descended to `E ⊗_A F`, as a bounded operator. -/
def Alg.liftCLM : Alg E ι →L[ℂ] G :=
  (Alg.lift ι L hL).mkContinuous 1 fun q => by rw [one_mul, Alg.norm_lift]

/-- The isometric extension `E ⊗_ι F → G` of `L`. -/
def lift : E ⊗_[ι] F →L[ℂ] G := (Alg.liftCLM ι L hL).extend (toCompl ι)

lemma lift_toCompl (q : Alg E ι) : lift ι L hL (toCompl ι q) = Alg.lift ι L hL q :=
  ContinuousLinearMap.extend_eq _ (denseRange_toCompl ι) (isUniformInducing_toCompl ι) q

lemma lift_toCompl_mk (z : E ⊗[ℂ] F) : lift ι L hL (toCompl ι (Alg.mk E ι z)) = L z :=
  lift_toCompl ι L hL _

@[simp] lemma lift_tmul (x : E) (y : F) : lift ι L hL (tmul ι x y) = L (x ⊗ₜ y) :=
  lift_toCompl_mk ι L hL _

lemma norm_lift (u : E ⊗_[ι] F) : ‖lift ι L hL u‖ = ‖u‖ := by
  induction u using induction_on ι with
  | hP => exact isClosed_eq (continuous_norm.comp (lift ι L hL).continuous) continuous_norm
  | h q => rw [lift_toCompl, Alg.norm_lift, norm_toCompl]

lemma hinner_lift (u v : E ⊗_[ι] F) : ⟪lift ι L hL u, lift ι L hL v⟫_[B] = ⟪u, v⟫_[B] := by
  induction u, v using induction_on₂ ι with
  | hP =>
    exact isClosed_eq (((lift ι L hL).continuous.comp continuous_fst).hinner
      ((lift ι L hL).continuous.comp continuous_snd))
      (continuous_unop.comp (continuous_inner ι))
  | h p q =>
    induction p using Alg.induction_on with | _ z => ?_
    induction q using Alg.induction_on with | _ w => ?_
    rw [lift_toCompl_mk, lift_toCompl_mk, hL, hinner_toCompl_mk]

lemma isometry_lift : Isometry (lift ι L hL) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_lift ι L hL)

/-- If `L` has dense range, its extension is surjective. -/
lemma lift_surjective (hdense : Dense (Set.range L)) : Function.Surjective (lift ι L hL) := by
  have hclosed : IsClosed (Set.range (lift ι L hL)) :=
    (isometry_lift ι L hL).isUniformInducing.isComplete_range.isClosed
  have hsub : Set.range L ⊆ Set.range (lift ι L hL) := by
    rintro _ ⟨z, rfl⟩; exact ⟨_, lift_toCompl_mk ι L hL z⟩
  intro g
  exact hclosed.closure_subset_iff.mpr hsub (hdense g)

variable (hLb : ∀ (b : B) z, L (rightAct b z) = L z <• b)

include hLb in
lemma lift_smul_op (u : E ⊗_[ι] F) (b : B) : lift ι L hL (u <• b) = lift ι L hL u <• b := by
  induction u using induction_on ι with
  | hP =>
    exact isClosed_eq ((lift ι L hL).continuous.comp (continuous_smul_op ι b))
      ((HilbertModules.continuous_smul_op (A := B) b).comp (lift ι L hL).continuous)
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    rw [toCompl_mk_smul_op, lift_toCompl_mk, lift_toCompl_mk, hLb]

variable [GradedHilbertModule B G]
  (hγ : ∀ z, L (gradingTensor A B z) = gradingOp (A := B) (L z))

include hγ in
lemma lift_gradingOp (u : E ⊗_[ι] F) :
    lift ι L hL (gradingOp (A := B) u) = gradingOp (A := B) (lift ι L hL u) := by
  have hc : Continuous (gradingOp (A := B) : E ⊗_[ι] F →ₗ[ℂ] E ⊗_[ι] F) :=
    (descend ι (gradingTensor A B (E := E)) (nullSpace_le_comap_gradingTensor ι)
      (gradingTensor_bounded ι)).continuous
  induction u using induction_on ι with
  | hP =>
    exact isClosed_eq ((lift ι L hL).continuous.comp hc)
      (continuous_gradingOp.comp (lift ι L hL).continuous)
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    rw [gradingOp_toCompl_mk, lift_toCompl_mk, lift_toCompl_mk, hγ]

/-- The even unitary `E ⊗_ι F ≅ G` extending `L`. -/
def unitary (hdense : Dense (Set.range L)) : EvenUnitary B (E ⊗_[ι] F) G where
  toLinearMap := (lift ι L hL).toLinearMap
  map_smul_op' u b := lift_smul_op ι L hL hLb u b
  hinner_map' := hinner_lift ι L hL
  surjective' := lift_surjective ι L hL hdense
  map_gradingOp' := lift_gradingOp ι L hL hγ

@[simp] lemma unitary_apply (hdense : Dense (Set.range L)) (u : E ⊗_[ι] F) :
    unitary ι L hL hLb hγ hdense u = lift ι L hL u := rfl

/-- The unitary intertwines `T ⊗ 1` with `T'` when `L ∘ (T ⊗ id) = T' ∘ L` on simple tensors. -/
lemma unitary_tensorOne (hdense : Dense (Set.range L)) (T : 𝓛[A](E)) (T' : 𝓛[B](G))
    (h : ∀ x y, L (T x ⊗ₜ y) = T' (L (x ⊗ₜ y))) (u : E ⊗_[ι] F) :
    unitary ι L hL hLb hγ hdense (tensorOne ι T u) = T' (unitary ι L hL hLb hγ hdense u) := by
  simp only [unitary_apply]
  induction u using induction_on ι with
  | hP =>
    exact isClosed_eq ((lift ι L hL).continuous.comp (continuous_tensorOne ι T))
      (T'.continuous.comp (lift ι L hL).continuous)
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    rw [tensorOne_toCompl_mk, lift_toCompl_mk, lift_toCompl_mk]
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h x y
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, Adjointable.map_add]

end Lift

/-! ### The abstract evaluation lemma -/

@[simp] lemma tinner_zero_right (z : E ⊗[ℂ] F) : tinner ι z 0 = 0 := map_zero _

section Push

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Bᵐᵒᵖ G] [CStarModule Bᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule B G]
variable (ψ : A →⋆ᵍ B)
variable {M : Type*}
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M] [CompleteSpace M]
  [GradedHilbertModule A M]

/-- `ξ ⊗ b ↦ j(ξ) b`, on the algebraic tensor product `M ⊗[ℂ] B`. -/
def pushLinear (j : M →ₗ[ℂ] G) : M ⊗[ℂ] B →ₗ[ℂ] G :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun ξ b => j ξ <• b)
    (fun ξ ξ' b => by rw [map_add, smul_op_add])
    (fun c ξ b => by rw [map_smul, smul_op_smul_complex])
    (fun ξ b b' => smul_op_add_right _ _ _)
    (fun c ξ b => smul_op_smul_complex_right _ _ _)

@[simp] lemma pushLinear_tmul (j : M →ₗ[ℂ] G) (ξ : M) (b : B) :
    pushLinear j (ξ ⊗ₜ b) = j ξ <• b := rfl

variable {ψ} (j : M →ₗ[ℂ] G) (hj : ∀ ξ η, ⟪j ξ, j η⟫_[B] = ψ ⟪ξ, η⟫_[A])

include hj in
lemma pushLinear_hinner (z w : M ⊗[ℂ] B) :
    ⟪pushLinear j z, pushLinear j w⟫_[B] = tinner (leftMulHom.comp ψ) z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp [hz, hz']
  | tmul ξ b =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul η b' =>
      rw [pushLinear_tmul, pushLinear_tmul, tinner_tmul, hinner_smul_op_left,
        hinner_smul_op_right, hj]
      rfl

lemma pushLinear_rightAct (b : B) (z : M ⊗[ℂ] B) :
    pushLinear j (rightAct b z) = pushLinear j z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul ξ b' =>
    rw [rightAct_tmul, pushLinear_tmul, pushLinear_tmul, smul_op_smul_op]
    rfl

variable (hγ : ∀ ξ, j (gradingOp (A := A) ξ) = gradingOp (A := B) (j ξ))

include hγ in
lemma pushLinear_gradingTensor (z : M ⊗[ℂ] B) :
    pushLinear j (gradingTensor A B z) = gradingOp (A := B) (pushLinear j z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add (pushLinear j)]
    exact ((gradingOp (A := B) (E := G)).map_add _ _).symm
  | tmul ξ b =>
    change j (gradingOp (A := A) ξ) <• grading b = gradingOp (A := B) (j ξ <• b)
    rw [hγ, GradedHilbertModule.gradingOp_smul_op]

variable (hdense : Dense (Submodule.span ℂ (Set.range fun p : M × B => j p.1 <• p.2) : Set G))

include hdense in
lemma dense_range_pushLinear : Dense (Set.range (pushLinear (B := B) j)) := by
  refine hdense.mono ?_
  change _ ≤ LinearMap.range (pushLinear (B := B) j)
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact ⟨p.1 ⊗ₜ p.2, rfl⟩

/-- **Abstract evaluation lemma** (the construction of `V_t` in vault
`evaluation_of_interval_submodules`, for an arbitrary `ψ`): `ξ ⊗ b ↦ j(ξ) b` is an even unitary
`M ⊗_ψ B ≅ G`. -/
def pushUnitary : EvenUnitary B (M ⊗_[leftMulHom.comp ψ] B) G :=
  unitary (leftMulHom.comp ψ) (pushLinear j) (pushLinear_hinner j hj) (pushLinear_rightAct j)
    (pushLinear_gradingTensor j hγ) (dense_range_pushLinear j hdense)

@[simp] lemma pushUnitary_tmul (ξ : M) (b : B) :
    pushUnitary j hj hγ hdense (tmul (leftMulHom.comp ψ) ξ b) = j ξ <• b :=
  lift_tmul _ _ _ _ _

/-- `V (R ⊗ 1) = T V` whenever `j ∘ R = T ∘ j`. -/
lemma pushUnitary_tensorOne (R : 𝓛[A](M)) (T : 𝓛[B](G)) (h : ∀ ξ, j (R ξ) = T (j ξ))
    (u : M ⊗_[leftMulHom.comp ψ] B) :
    pushUnitary j hj hγ hdense (tensorOne (leftMulHom.comp ψ) R u) =
      T (pushUnitary j hj hγ hdense u) :=
  unitary_tensorOne _ _ _ _ _ _ R T (fun ξ b => by
    rw [pushLinear_tmul, pushLinear_tmul, h, Adjointable.map_smul_op]) u

end Push

/-! ### Direct sums: `(E ⊕ E') ⊗_ι F ≅ (E ⊗_ι F) ⊕ (E' ⊗_ι F)` -/

section Sum

variable {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E'] [CompleteSpace E']
  [GradedHilbertModule A E']

/-- `(x, x') ⊗ y ↦ (x ⊗ y, x' ⊗ y)`. -/
def sumLinear : (E ⊕[A] E') ⊗[ℂ] F →ₗ[ℂ] (E ⊗_[ι] F) ⊕[B] (E' ⊗_[ι] F) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun x y => DirectSum.mk (A := B) (tmul ι x.1 y) (tmul ι x.2 y))
    (fun x x' y => by ext <;> simp)
    (fun c x y => by ext <;> simp)
    (fun x y y' => by ext <;> simp)
    (fun c x y => by ext <;> simp)

@[simp] lemma sumLinear_tmul (x : E ⊕[A] E') (y : F) :
    sumLinear ι (x ⊗ₜ y) = DirectSum.mk (A := B) (tmul ι x.1 y) (tmul ι x.2 y) := rfl

lemma sumLinear_hinner (z w : (E ⊕[A] E') ⊗[ℂ] F) :
    ⟪sumLinear ι z, sumLinear ι w⟫_[B] = tinner ι z w := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp [hz, hz']
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hinner_add_right, hw, hw', tinner_add_right]
    | tmul x' y' =>
      rw [sumLinear_tmul, sumLinear_tmul, DirectSum.hinner_def, tinner_tmul, DirectSum.mk_fst,
        DirectSum.mk_fst, DirectSum.mk_snd, DirectSum.mk_snd, hinner_tmul, hinner_tmul,
        DirectSum.hinner_def x x', map_add, Adjointable.add_apply, hinner_add_right]

lemma sumLinear_rightAct (b : B) (z : (E ⊕[A] E') ⊗[ℂ] F) :
    sumLinear ι (rightAct b z) = sumLinear ι z <• b := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, smul_op_add]
  | tmul x y => ext <;> simp

lemma sumLinear_gradingTensor (z : (E ⊕[A] E') ⊗[ℂ] F) :
    sumLinear ι (gradingTensor A B z) = gradingOp (A := B) (sumLinear ι z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add (sumLinear ι)]
    exact ((gradingOp (A := B) (E := (E ⊗_[ι] F) ⊕[B] (E' ⊗_[ι] F))).map_add _ _).symm
  | tmul x y =>
    change sumLinear ι (gradingOp (A := A) x ⊗ₜ gradingOp (A := B) y) = _
    ext <;> simp

lemma dense_range_sumLinear : Dense (Set.range (sumLinear ι (E := E) (E' := E'))) := by
  set S₁ := Submodule.span ℂ (Set.range fun p : E × F => tmul ι p.1 p.2)
  set S₂ := Submodule.span ℂ (Set.range fun p : E' × F => tmul ι p.1 p.2)
  have h₁ : ∀ u ∈ S₁, DirectSum.mk (A := B) u (0 : E' ⊗_[ι] F) ∈ LinearMap.range (sumLinear ι) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hu
      exact ⟨DirectSum.mk (A := A) x (0 : E') ⊗ₜ y, by ext <;> simp⟩
    | zero => exact ⟨0, by ext <;> simp⟩
    | add u v _ _ hu hv =>
      convert Submodule.add_mem _ hu hv using 1; ext <;> simp
    | smul c u _ hu =>
      convert Submodule.smul_mem _ c hu using 1; ext <;> simp
  have h₂ : ∀ v ∈ S₂, DirectSum.mk (A := B) (0 : E ⊗_[ι] F) v ∈ LinearMap.range (sumLinear ι) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hv
      exact ⟨DirectSum.mk (A := A) (0 : E) x ⊗ₜ y, by ext <;> simp⟩
    | zero => exact ⟨0, by ext <;> simp⟩
    | add u v _ _ hu hv =>
      convert Submodule.add_mem _ hu hv using 1; ext <;> simp
    | smul c u _ hu =>
      convert Submodule.smul_mem _ c hu using 1; ext <;> simp
  have hprod : Dense ((S₁ : Set (E ⊗_[ι] F)) ×ˢ (S₂ : Set (E' ⊗_[ι] F))) :=
    (dense_span_tmul ι).prod (dense_span_tmul ι)
  have himage := (WithCStarModule.uniformEquiv (A := Bᵐᵒᵖ)
    (E := (E ⊗_[ι] F) × (E' ⊗_[ι] F))).symm.surjective.denseRange.dense_image
    (WithCStarModule.uniformEquiv (A := Bᵐᵒᵖ)
      (E := (E ⊗_[ι] F) × (E' ⊗_[ι] F))).symm.continuous hprod
  refine himage.mono ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  obtain ⟨w, hw⟩ := Submodule.add_mem _ (h₁ u hu) (h₂ v hv)
  exact ⟨w, by rw [hw]; ext <;> simp <;> rfl⟩

/-- Vault `interior_tensor_product_isomorphisms`, part 3:
`(E ⊕ E') ⊗_ι F ≅ (E ⊗_ι F) ⊕ (E' ⊗_ι F)`, `(x, x') ⊗ y ↦ (x ⊗ y, x' ⊗ y)`. -/
def sumUnitary : EvenUnitary B ((E ⊕[A] E') ⊗_[ι] F) ((E ⊗_[ι] F) ⊕[B] (E' ⊗_[ι] F)) :=
  unitary ι (sumLinear ι) (sumLinear_hinner ι) (sumLinear_rightAct ι)
    (sumLinear_gradingTensor ι) (dense_range_sumLinear ι)

/-- The unitary carries `(S ⊕ T) ⊗ 1` to `(S ⊗ 1) ⊕ (T ⊗ 1)`. -/
lemma sumUnitary_tensorOne (S : 𝓛[A](E)) (T : 𝓛[A](E')) (u : (E ⊕[A] E') ⊗_[ι] F) :
    sumUnitary ι (tensorOne ι (S.blockDiag T) u) =
      (tensorOne ι S).blockDiag (tensorOne ι T) (sumUnitary ι u) :=
  unitary_tensorOne _ _ _ _ _ _ _ _ (fun x y => by ext <;> simp) u

end Sum

end InteriorTensor

/-! ### Creation operators and compactness of `T ⊗ 1` (Lance, Prop. 4.7) -/

namespace InteriorTensor

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

/-- The tensor product is balanced: `x a ⊗ y = x ⊗ ι(a) y`. -/
lemma smul_op_tmul (x : E) (a : A) (y : F) : tmul ι (x <• a) y = tmul ι x (ι a y) := by
  refine hinner_ext (A := B) fun u => ?_
  induction u using induction_on ι with
  | hP =>
    exact isClosed_eq (continuous_hinner' ι continuous_id continuous_const)
      (continuous_hinner' ι continuous_id continuous_const)
  | h q =>
    induction q using Alg.induction_on with | _ z => ?_
    rw [tmul_def, tmul_def, hinner_toCompl_mk, hinner_toCompl_mk]
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [tinner_add_left, tinner_add_left, hz, hz']
    | tmul x' y' =>
      rw [tinner_tmul, tinner_tmul, hinner_smul_op_right, map_mul]
      rfl

/-- `‖x ⊗ y‖ ≤ ‖x‖ ‖y‖`. -/
lemma norm_tmul_le_mul (x : E) (y : F) : ‖tmul ι x y‖ ≤ ‖x‖ * ‖y‖ := by
  have h : ‖tmul ι x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [norm_sq_eq_norm_hinner (A := B), hinner_tmul, mul_pow, norm_sq_eq_norm_hinner (A := A) x]
    calc ‖⟪y, ι ⟪x, x⟫_[A] y⟫_[B]‖ ≤ ‖y‖ * ‖ι ⟪x, x⟫_[A] y‖ := Adjointable.norm_hinner_le _ _
      _ ≤ ‖y‖ * (‖ι ⟪x, x⟫_[A]‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (Adjointable.norm_apply_le _ _) (norm_nonneg _)
      _ ≤ ‖y‖ * (‖⟪x, x⟫_[A]‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le ι.toNonUnitalStarAlgHom _) (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖⟪x, x⟫_[A]‖ * ‖y‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- `x' ⊗ y ↦ ι(⟨x, x'⟩) y` on `E ⊗[ℂ] F`: the adjoint of `y ↦ x ⊗ y` before completion. -/
def annihLinear (x : E) : E ⊗[ℂ] F →ₗ[ℂ] F :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x' y => ι ⟪x, x'⟫_[A] y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [Adjointable.map_add]) (fun _ _ _ => by simp [Adjointable.map_smul])

@[simp] lemma annihLinear_tmul (x x' : E) (y : F) :
    annihLinear ι x (x' ⊗ₜ[ℂ] y) = ι ⟪x, x'⟫_[A] y := rfl

lemma hinner_annihLinear (x : E) (y : F) (w : E ⊗[ℂ] F) :
    ⟪y, annihLinear ι x w⟫_[B] = tinner ι (x ⊗ₜ[ℂ] y) w := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => rw [map_add, hinner_add_right, hw, hw', tinner_add_right]
  | tmul x' y' => rw [annihLinear_tmul, tinner_tmul]

lemma nullSpace_le_ker_annihLinear (x : E) :
    nullSpace E ι ≤ LinearMap.ker (annihLinear ι x) := by
  intro w hw
  rw [LinearMap.mem_ker]
  refine hinner_ext (A := B) fun y => ?_
  rw [hinner_annihLinear, hinner_zero_right]
  exact tinner_eq_zero_of_null ι hw

/-- `annihLinear` descended to `E ⊗_A F`. -/
def Alg.annih (x : E) : Alg E ι →ₗ[ℂ] F :=
  (nullSpace E ι).liftQ (annihLinear ι x) (nullSpace_le_ker_annihLinear ι x)

@[simp] lemma Alg.annih_mk (x : E) (w : E ⊗[ℂ] F) :
    Alg.annih ι x (Alg.mk E ι w) = annihLinear ι x w := rfl

lemma Alg.norm_annih_le (x : E) (q : Alg E ι) : ‖Alg.annih ι x q‖ ≤ ‖x‖ * ‖q‖ := by
  induction q using Alg.induction_on with | _ w => ?_
  rw [Alg.annih_mk]
  obtain ⟨a, ha⟩ : ∃ a, a = annihLinear ι x w := ⟨_, rfl⟩
  rw [← ha]
  have h : ‖a‖ ^ 2 ≤ ‖x‖ * ‖a‖ * ‖Alg.mk E ι w‖ := by
    calc ‖a‖ ^ 2 = ‖⟪tmul ι x a, toCompl ι (Alg.mk E ι w)⟫_[B]‖ := by
          rw [norm_sq_eq_norm_hinner (A := B), tmul_def, hinner_toCompl_mk]
          nth_rewrite 2 [ha]
          rw [hinner_annihLinear]
      _ ≤ ‖tmul ι x a‖ * ‖toCompl ι (Alg.mk E ι w)‖ := Adjointable.norm_hinner_le _ _
      _ ≤ ‖x‖ * ‖a‖ * ‖Alg.mk E ι w‖ := by
          rw [norm_toCompl]
          exact mul_le_mul_of_nonneg_right (norm_tmul_le_mul ι x a) (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg a) with h0 | h0
  · rw [← h0]; positivity
  · have h' : ‖a‖ * ‖a‖ ≤ ‖a‖ * (‖x‖ * ‖Alg.mk E ι w‖) := by nlinarith [h]
    exact le_of_mul_le_mul_left h' h0

/-- The adjoint `x' ⊗ y ↦ ι(⟨x, x'⟩) y` of the creation operator, on `E ⊗_ι F`. -/
def annihCLM (x : E) : E ⊗_[ι] F →L[ℂ] F :=
  ((Alg.annih ι x).mkContinuous ‖x‖ (Alg.norm_annih_le ι x)).extend (toCompl ι)

lemma annihCLM_toCompl_mk (x : E) (w : E ⊗[ℂ] F) :
    annihCLM ι x (toCompl ι (Alg.mk E ι w)) = annihLinear ι x w :=
  ContinuousLinearMap.extend_eq _ (denseRange_toCompl ι) (isUniformInducing_toCompl ι) _

@[simp] lemma annihCLM_tmul (x x' : E) (y : F) :
    annihCLM ι x (tmul ι x' y) = ι ⟪x, x'⟫_[A] y :=
  annihCLM_toCompl_mk ι x _

/-- Lance's **creation operator** `y ↦ x ⊗ y : F → E ⊗_ι F`; it is adjointable with adjoint
`x' ⊗ y ↦ ι(⟨x, x'⟩) y`. -/
def creation (x : E) : 𝓛[B](F, E ⊗_[ι] F) :=
  ⟨fun y => tmul ι x y, annihCLM ι x, fun y u => by
    induction u using induction_on ι with
    | hP =>
      exact isClosed_eq (continuous_hinner' ι continuous_const continuous_id)
        (continuous_const.hinner (annihCLM ι x).continuous)
    | h q =>
      induction q using Alg.induction_on with | _ w => ?_
      rw [annihCLM_toCompl_mk, hinner_annihLinear, tmul_def, hinner_toCompl_mk]⟩

@[simp] lemma creation_apply (x : E) (y : F) : creation ι x y = tmul ι x y := rfl

@[simp] lemma creation_adjoint_tmul (x x' : E) (y : F) :
    (creation ι x).adjoint (tmul ι x' y) = ι ⟪x, x'⟫_[A] y := annihCLM_tmul ι x x' y

/-- `θ_{x a, x'} ⊗ 1 = θ_x ι(a) θ_{x'}⋆` for the creation operators `θ_x`. -/
lemma tensorOne_θ_smul_op (x x' : E) (a : A) :
    tensorOne ι (θ A (x <• a) x') =
      (creation ι x).comp ((ι a).comp (creation ι x').adj) := by
  refine Adjointable.ext fun u => ?_
  have h := ext_of_tmul ι (tensorOne ι (θ A (x <• a) x')).toLinearMap
    ((creation ι x).comp ((ι a).comp (creation ι x').adj)).toLinearMap
    (Adjointable.continuous _) (Adjointable.continuous _) (fun x'' y'' => by
      change tensorOne ι (θ A (x <• a) x') (tmul ι x'' y'') =
        tmul ι x (ι a ((creation ι x').adjoint (tmul ι x'' y'')))
      rw [tensorOne_tmul, θ_apply, creation_adjoint_tmul, smul_op_smul_op, smul_op_tmul, map_mul]
      rfl)
  exact congrArg (fun L => L u) h

/-- `‖θ_{x,y}‖ ≤ ‖x‖ ‖y‖`. -/
lemma norm_θ_le_mul (x y : E) : ‖θ A x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Adjointable.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖x <• ⟪y, z⟫_[A]‖ ≤ _
  calc ‖x <• ⟪y, z⟫_[A]‖ ≤ ‖x‖ * ‖⟪y, z⟫_[A]‖ := norm_smul_op_le _ _
    _ ≤ ‖x‖ * (‖y‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (Adjointable.norm_hinner_le _ _) (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

lemma continuous_tensorOneHom : Continuous (tensorOneHom ι : 𝓛[A](E) → 𝓛[B](E ⊗_[ι] F)) :=
  AddMonoidHomClass.continuous_of_bound (tensorOneHom ι).toNonUnitalStarAlgHom 1 fun T => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ T

/-- Vault `graded_interior_tensor_product_structure` (3) / Lance, Prop. 4.7: if `ι(A) ⊆ 𝒦_B(F)`
then `T ⊗ 1 ∈ 𝒦_B(E ⊗_ι F)` for `T ∈ 𝒦_A(E)`. For `T = θ_{x a, x'}` this is the factorization
`T ⊗ 1 = θ_x ι(a) θ_{x'}⋆`; the general case follows since `E A` is dense in `E`. -/
lemma tensorOne_mem_compacts (hι : ∀ a, ι a ∈ 𝒦[B](F)) {T : 𝓛[A](E)} (hT : T ∈ 𝒦[A](E)) :
    tensorOne ι T ∈ 𝒦[B](E ⊗_[ι] F) := by
  have hcl : IsClosed ((𝒦[B](E ⊗_[ι] F) : Set 𝓛[B](E ⊗_[ι] F))) := ClosedStarIdeal.isClosed _
  refine map_mem_of_mem_closure_span (s := Set.range fun p : E × E => θ A p.1 p.2)
    (p := 𝒦[B](E ⊗_[ι] F)) hcl (tensorOneHom ι).toNonUnitalStarAlgHom
    (continuous_tensorOneHom ι) ?_ hT
  rintro _ ⟨⟨x, x'⟩, rfl⟩
  change tensorOne ι (θ A x x') ∈ 𝒦[B](E ⊗_[ι] F)
  -- `e ↦ θ_{e, x'} ⊗ 1` is continuous and maps `{x a}` into the compacts
  let g : E →+ 𝓛[A](E) :=
    { toFun := fun e => θ A e x'
      map_zero' := by ext z; simp
      map_add' := fun e e' => by ext z; simp [smul_op_add] }
  have hg : Continuous g := AddMonoidHomClass.continuous_of_bound g ‖x'‖ fun e => by
    rw [mul_comm]; exact norm_θ_le_mul e x'
  have hsub : (Set.range fun a : A => x <• a) ⊆
      (fun e => tensorOneHom ι (g e)) ⁻¹' (𝒦[B](E ⊗_[ι] F) : Set 𝓛[B](E ⊗_[ι] F)) := by
    rintro _ ⟨a, rfl⟩
    change tensorOne ι (θ A (x <• a) x') ∈ 𝒦[B](E ⊗_[ι] F)
    rw [tensorOne_θ_smul_op, mem_compacts_iff]
    exact comp_mem_compactOperators_left _ (comp_mem_compactOperators_right (hι a) _)
  exact closure_minimal hsub (hcl.preimage ((continuous_tensorOneHom ι).comp hg))
    (mem_closure_range_smul_op (A := A) x)

end InteriorTensor

/-! ### `E ⊗_ψ B` and the pushforward of cycles -/

section Pushforward

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- Lance, p. 10: `𝒦_B(B) ⊇ {L_b}`. Along an approximate unit `(e)`, `L_{b e} = θ_{b, e⋆}`
converges to `L_b`. -/
lemma leftMul_mem_compacts (b : B) : leftMul b ∈ 𝒦[B](B) := by
  have hcl : IsClosed ((𝒦[B](B) : Set 𝓛[B](B))) := ClosedStarIdeal.isClosed _
  have hl := CStarAlgebra.increasingApproximateUnit (A := B)
  have : (CStarAlgebra.approximateUnit B).NeBot := hl.neBot
  have hcont : Continuous (leftMulHom : B → 𝓛[B](B)) :=
    AddMonoidHomClass.continuous_of_bound (leftMulHom (B := B)).toNonUnitalStarAlgHom 1 fun c => by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ c
  have ht : Tendsto (fun e : B => leftMul (b * e)) (CStarAlgebra.approximateUnit B)
      (𝓝 (leftMul b)) := (hcont.tendsto b).comp (hl.tendsto_mul_left b)
  refine hcl.mem_of_tendsto ht (Eventually.of_forall fun e => ?_)
  have he : leftMul (b * e) = θ B b (star e) := by
    ext z
    change b * e * z = b * (star (star e) * z)
    rw [star_star, mul_assoc]
  rw [he]
  exact θ_mem_compacts _ _

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

variable {C : Type*} [NonUnitalCStarAlgebra C] [Grading C]

/-- Vault `pushforward_lands_in_compacts`: for `φ : C → 𝒦_A(E)` graded, `f ↦ φ(f) ⊗ 1` is a graded
⋆-homomorphism `C → 𝒦_B(E ⊗_ψ B)` (used with `C = 𝒮`). Here
`E ⊗_ψ B = E ⊗_[leftMulHom.comp ψ] B`, i.e. `ι(a) = L_{ψ(a)}`. -/
def pushforwardHom (ψ : A →⋆ᵍ B) (φ : C →⋆ᵍ 𝒦[A](E)) : C →⋆ᵍ 𝒦[B](E ⊗_[leftMulHom.comp ψ] B) where
  toFun f := ⟨InteriorTensor.tensorOne _ (φ f : 𝓛[A](E)),
    InteriorTensor.tensorOne_mem_compacts _ (fun a => leftMul_mem_compacts (ψ a)) (φ f).2⟩
  map_smul' c f := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ (c • f) : 𝓛[A](E))) =
      c • InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ f : 𝓛[A](E))
    rw [map_smul]; exact map_smul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) c _
  map_zero' := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ 0 : 𝓛[A](E))) = 0
    rw [map_zero]; exact map_zero (InteriorTensor.tensorOneHom (leftMulHom.comp ψ))
  map_add' f g := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ (f + g) : 𝓛[A](E))) =
      InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ f : 𝓛[A](E)) + InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ g : 𝓛[A](E))
    rw [map_add]; exact map_add (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _
  map_mul' f g := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ (f * g) : 𝓛[A](E))) =
      InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ f : 𝓛[A](E)) * InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ g : 𝓛[A](E))
    rw [map_mul]; exact map_mul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _
  map_star' f := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ (star f) : 𝓛[A](E))) =
      star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ f : 𝓛[A](E)))
    rw [map_star]; exact map_star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _
  map_grading' f := Subtype.ext <| by
    change InteriorTensor.tensorOneHom (leftMulHom.comp ψ) ((φ (grading f) : 𝓛[A](E))) =
      grading (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (φ f : 𝓛[A](E)))
    rw [GradedHom.map_grading, coe_grading_compacts]
    exact GradedHom.map_grading (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _

end Pushforward

end IndexTheory.HilbertModules

end
