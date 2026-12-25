/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.Continuity
public import IndexTheory.HilbertModules.Unitaries
public import IndexTheory.HilbertModules.DirectSum

@[expose] public section

/-!
# Even isometries of Hilbert modules and the induced maps of compact operators

Vault: `statements/isometric_embeddings_of_compacts.md`,
`definitions/isometric_embedding_compact_map.md`.

* `EvenIsometry A E F`: an `A`-linear map `j : E → F` of graded Hilbert `A`-modules preserving
  inner products and commuting with the grading operators. It need not be adjointable.
* `EvenIsometry.IsEmb j K S`: the operator `S ∈ 𝓛(F)` is the *transport* of `K ∈ 𝓛(E)` along
  `j`: `S j = j K`, `S⋆ j = j K⋆`, and `S`, `S⋆` have range in `j(E)`. The transport is unique
  (`IsEmb.unique`) and isometric (`IsEmb.norm_eq`); `θ_{jx,jy}` is the transport of `θ_{x,y}`.
* `EvenIsometry.embCompacts j : 𝒦(E) →⋆ᵍ 𝒦(F)`, the graded ⋆-homomorphism `j_*` with
  `j_*(θ_{x,y}) = θ_{jx,jy}` (part 1 of the vault statement); it is isometric, functorial, and
  depends continuously on `j` (part 2).

The vault proof computes the norm of a finite-rank operator through Gram matrices. Here the
transport relation is used instead: the pairs `(K, S)` with `IsEmb j K S` form a closed
⋆-subalgebra of `𝓛(E) × 𝓛(F)` on which `‖S‖ = ‖K‖`, and it contains the pairs
`(θ_{x,y}, θ_{jx,jy})`.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

open MulOpposite

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [GradedHilbertModule A G]

variable (A E F) in
/-- An **even isometry** `j : E → F` of graded Hilbert `A`-modules: an `A`-linear map preserving
inner products and commuting with the grading operators (not necessarily adjointable or
surjective). -/
structure EvenIsometry where
  /-- The underlying complex-linear map. -/
  toLinearMap : E →ₗ[ℂ] F
  map_smul_op' : ∀ (e : E) (a : A), toLinearMap (e <• a) = toLinearMap e <• a
  hinner_map' : ∀ e e' : E, ⟪toLinearMap e, toLinearMap e'⟫_[A] = ⟪e, e'⟫_[A]
  map_gradingOp' : ∀ e : E, toLinearMap (gradingOp A e) = gradingOp A (toLinearMap e)

namespace EvenIsometry

instance : FunLike (EvenIsometry A E F) E F where
  coe j := j.toLinearMap
  coe_injective j k h := by
    cases j; cases k; congr; exact LinearMap.coe_injective h

@[ext] lemma ext {j k : EvenIsometry A E F} (h : ∀ e, j e = k e) : j = k := DFunLike.ext _ _ h

variable (j : EvenIsometry A E F)

@[simp] lemma coe_toLinearMap : ⇑j.toLinearMap = j := rfl

@[simp] lemma hinner_map (e e' : E) : ⟪j e, j e'⟫_[A] = ⟪e, e'⟫_[A] := j.hinner_map' e e'

lemma map_smul_op (e : E) (a : A) : j (e <• a) = j e <• a := j.map_smul_op' e a

lemma map_gradingOp (e : E) : j (gradingOp A e) = gradingOp A (j e) := j.map_gradingOp' e

@[simp] lemma map_add (e e' : E) : j (e + e') = j e + j e' := j.toLinearMap.map_add e e'

@[simp] lemma map_sub (e e' : E) : j (e - e') = j e - j e' := j.toLinearMap.map_sub e e'

@[simp] lemma map_smul (c : ℂ) (e : E) : j (c • e) = c • j e := j.toLinearMap.map_smul c e

/-- Even isometries are complex-linear, so Mathlib's `map_add`, `map_sum`, … apply. -/
instance : LinearMapClass (EvenIsometry A E F) ℂ E F where
  map_add j := j.map_add
  map_smulₛₗ j := j.map_smul

@[simp] lemma map_zero : j 0 = 0 := j.toLinearMap.map_zero

@[simp] lemma norm_map (e : E) : ‖j e‖ = ‖e‖ := by
  rw [norm_eq_sqrt_norm_hinner (A := A), hinner_map, ← norm_eq_sqrt_norm_hinner]

lemma isometry : Isometry j := AddMonoidHomClass.isometry_of_norm j.toLinearMap j.norm_map

lemma continuous : Continuous j := j.isometry.continuous

lemma injective : Function.Injective j := j.isometry.injective

lemma isClosed_range [CompleteSpace E] : IsClosed (Set.range j) :=
  j.isometry.isClosedEmbedding.isClosed_range

variable (A E) in
/-- The identity. -/
def refl : EvenIsometry A E E where
  toLinearMap := LinearMap.id
  map_smul_op' _ _ := rfl
  hinner_map' _ _ := rfl
  map_gradingOp' _ := rfl

@[simp] lemma refl_apply (e : E) : refl A E e = e := rfl

/-- Composition of even isometries. -/
def comp (k : EvenIsometry A F G) (j : EvenIsometry A E F) : EvenIsometry A E G where
  toLinearMap := k.toLinearMap ∘ₗ j.toLinearMap
  map_smul_op' e a := by
    change k (j (e <• a)) = k (j e) <• a
    rw [map_smul_op, map_smul_op]
  hinner_map' e e' := by
    change ⟪k (j e), k (j e')⟫_[A] = _
    rw [hinner_map, hinner_map]
  map_gradingOp' e := by
    change k (j _) = gradingOp A (k (j e))
    rw [map_gradingOp, map_gradingOp]

@[simp] lemma comp_apply (k : EvenIsometry A F G) (j : EvenIsometry A E F) (e : E) :
    k.comp j e = k (j e) := rfl

end EvenIsometry

/-- An even unitary is an even isometry. -/
def EvenUnitary.toIsometry (U : EvenUnitary A E F) : EvenIsometry A E F where
  toLinearMap := U.toLinearMap
  map_smul_op' := U.map_smul_op'
  hinner_map' := U.hinner_map'
  map_gradingOp' := U.map_gradingOp'

@[simp] lemma EvenUnitary.toIsometry_apply (U : EvenUnitary A E F) (e : E) :
    U.toIsometry e = U e := rfl

namespace EvenIsometry

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-! ### Transport of operators -/

/-- `S ∈ 𝓛(F)` is the **transport** of `K ∈ 𝓛(E)` along the even isometry `j`: `S j = j K`,
`S⋆ j = j K⋆`, and `S` and `S⋆` map `F` into `j(E)`. Formally `S = j K j⋆`, although `j` need
not be adjointable. -/
structure IsEmb (j : EvenIsometry A E F) (K : 𝓛[A](E)) (S : 𝓛[A](F)) : Prop where
  comm : ∀ e, S (j e) = j (K e)
  comm_adj : ∀ e, S.adjoint (j e) = j (K.adjoint e)
  range : ∀ y, S y ∈ Set.range j
  range_adj : ∀ y, S.adjoint y ∈ Set.range j

namespace IsEmb

variable {j : EvenIsometry A E F} {K K' : 𝓛[A](E)} {S S' : 𝓛[A](F)}

lemma zero : IsEmb j 0 0 :=
  ⟨fun _ => j.map_zero.symm, fun _ => j.map_zero.symm, fun _ => ⟨0, j.map_zero⟩,
    fun _ => ⟨0, j.map_zero⟩⟩

lemma add (h : IsEmb j K S) (h' : IsEmb j K' S') : IsEmb j (K + K') (S + S') where
  comm e := by
    change S (j e) + S' (j e) = j (K e + K' e)
    rw [h.comm, h'.comm, j.map_add]
  comm_adj e := by
    change S.adjoint (j e) + S'.adjoint (j e) = j (K.adjoint e + K'.adjoint e)
    rw [h.comm_adj, h'.comm_adj, j.map_add]
  range y := by
    obtain ⟨u, hu⟩ := h.range y
    obtain ⟨u', hu'⟩ := h'.range y
    exact ⟨u + u', by rw [j.map_add, hu, hu']; rfl⟩
  range_adj y := by
    obtain ⟨u, hu⟩ := h.range_adj y
    obtain ⟨u', hu'⟩ := h'.range_adj y
    exact ⟨u + u', by rw [j.map_add, hu, hu']; rfl⟩

lemma smul (h : IsEmb j K S) (c : ℂ) : IsEmb j (c • K) (c • S) where
  comm e := by
    change c • S (j e) = j (c • K e)
    rw [h.comm, j.map_smul]
  comm_adj e := by
    change star c • S.adjoint (j e) = j (star c • K.adjoint e)
    rw [h.comm_adj, j.map_smul]
  range y := by
    obtain ⟨u, hu⟩ := h.range y
    exact ⟨c • u, by rw [j.map_smul, hu]; rfl⟩
  range_adj y := by
    obtain ⟨u, hu⟩ := h.range_adj y
    exact ⟨star c • u, by rw [j.map_smul, hu]; rfl⟩

lemma neg (h : IsEmb j K S) : IsEmb j (-K) (-S) := by
  have := h.smul (-1)
  rwa [neg_one_smul, neg_one_smul] at this

lemma sub (h : IsEmb j K S) (h' : IsEmb j K' S') : IsEmb j (K - K') (S - S') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

lemma star (h : IsEmb j K S) : IsEmb j (star K) (star S) :=
  ⟨h.comm_adj, h.comm, h.range_adj, h.range⟩

lemma mul (h : IsEmb j K S) (h' : IsEmb j K' S') : IsEmb j (K * K') (S * S') where
  comm e := by
    change S (S' (j e)) = j (K (K' e))
    rw [h'.comm, h.comm]
  comm_adj e := by
    change S'.adjoint (S.adjoint (j e)) = j (K'.adjoint (K.adjoint e))
    rw [h.comm_adj, h'.comm_adj]
  range y := h.range _
  range_adj y := h'.range_adj _

/-- The transport of the grading conjugate is the grading conjugate of the transport. -/
lemma grading (h : IsEmb j K S) : IsEmb j (grading K) (grading S) where
  comm e := by
    change gradingOp A (S (gradingOp A (j e))) = j (gradingOp A (K (gradingOp A e)))
    rw [← j.map_gradingOp, h.comm, j.map_gradingOp]
  comm_adj e := by
    change gradingOp A (S.adjoint (gradingOp A (j e))) =
      j (gradingOp A (K.adjoint (gradingOp A e)))
    rw [← j.map_gradingOp, h.comm_adj, j.map_gradingOp]
  range y := by
    obtain ⟨u, hu⟩ := h.range (gradingOp A y)
    exact ⟨gradingOp A u, by rw [j.map_gradingOp, hu]; rfl⟩
  range_adj y := by
    obtain ⟨u, hu⟩ := h.range_adj (gradingOp A y)
    exact ⟨gradingOp A u, by rw [j.map_gradingOp, hu]; rfl⟩

/-- The transport is unique. -/
lemma unique (h : IsEmb j K S) (h' : IsEmb j K S') : S = S' := by
  refine Adjointable.ext fun y => ?_
  obtain ⟨u, hu⟩ := h.range y
  obtain ⟨u', hu'⟩ := h'.range y
  have huu' : u = u' := hinner_ext (A := A) fun e => by
    rw [← j.hinner_map e u, ← j.hinner_map e u', hu, hu', ← Adjointable.adjoint_hinner,
      ← Adjointable.adjoint_hinner S', h.comm_adj, h'.comm_adj]
  rw [← hu, ← hu', huu']

/-- If `S y = j u` then `‖u‖ ≤ ‖K‖ ‖y‖`. -/
private lemma norm_le_of_apply_eq (h : IsEmb j K S) {y : F} {u : E} (hu : j u = S y) :
    ‖u‖ ≤ ‖K‖ * ‖y‖ := by
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
  have h1 : ⟪u, u⟫_[A] = ⟪j (K.adjoint u), y⟫_[A] :=
    calc ⟪u, u⟫_[A] = ⟪j u, j u⟫_[A] := (j.hinner_map u u).symm
      _ = ⟪j u, S y⟫_[A] := congrArg (fun w => ⟪j u, w⟫_[A]) hu
      _ = ⟪S.adjoint (j u), y⟫_[A] := (Adjointable.adjoint_hinner S y (j u)).symm
      _ = ⟪j (K.adjoint u), y⟫_[A] := by rw [h.comm_adj]
  have h2 : ‖u‖ * ‖u‖ ≤ ‖K‖ * ‖y‖ * ‖u‖ :=
    calc ‖u‖ * ‖u‖ = ‖⟪u, u⟫_[A]‖ := by rw [← sq, norm_sq_eq_norm_hinner (A := A)]
      _ = ‖⟪j (K.adjoint u), y⟫_[A]‖ := by rw [h1]
      _ ≤ ‖j (K.adjoint u)‖ * ‖y‖ := Adjointable.norm_hinner_le _ _
      _ = ‖K.adj u‖ * ‖y‖ := by rw [j.norm_map]; rfl
      _ ≤ ‖K.adj‖ * ‖u‖ * ‖y‖ := by gcongr; exact Adjointable.norm_apply_le _ _
      _ = ‖K‖ * ‖y‖ * ‖u‖ := by rw [Adjointable.norm_adj]; ring
  exact le_of_mul_le_mul_right h2 hpos

/-- The transport is isometric: `‖S‖ = ‖K‖`. -/
lemma norm_eq (h : IsEmb j K S) : ‖S‖ = ‖K‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    obtain ⟨u, hu⟩ := h.range y
    change ‖S y‖ ≤ ‖K‖ * ‖y‖
    rw [← hu, j.norm_map]
    exact h.norm_le_of_apply_eq hu
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun e => ?_
    change ‖K e‖ ≤ ‖S‖ * ‖e‖
    rw [← j.norm_map (K e), ← h.comm, ← j.norm_map e]
    exact Adjointable.norm_apply_le _ _

/-- `θ_{jx,jy}` is the transport of `θ_{x,y}`. -/
lemma θ (j : EvenIsometry A E F) (x y : E) : IsEmb j (θ A x y) (θ A (j x) (j y)) where
  comm e := by rw [θ_apply, θ_apply, j.hinner_map, j.map_smul_op]
  comm_adj e := by
    change j y <• ⟪j x, j e⟫_[A] = j (y <• ⟪x, e⟫_[A])
    rw [j.hinner_map, j.map_smul_op]
  range z := ⟨x <• ⟪j y, z⟫_[A], by rw [j.map_smul_op]; rfl⟩
  range_adj z := ⟨y <• ⟪j x, z⟫_[A], by rw [j.map_smul_op]; rfl⟩

/-- The identity transports every operator to itself. -/
lemma refl (K : 𝓛[A](E)) : IsEmb (EvenIsometry.refl A E) K K :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

end IsEmb

/-! ### Closedness of the transport relation -/

omit [CompleteSpace E] [CompleteSpace F] in
private lemma continuous_apply_const {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
    [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
    [CompleteSpace F'] (x : E') : Continuous fun t : 𝓛[A](E', F') => t x :=
  (ContinuousLinearMap.apply ℂ F' x).continuous.comp Adjointable.isometry_toCLM.continuous

omit [CompleteSpace E] [CompleteSpace F] in
private lemma continuous_adjoint_apply_const {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Aᵐᵒᵖ E'] [CStarModule Aᵐᵒᵖ E']
    [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
    [CompleteSpace F'] (y : F') : Continuous fun t : 𝓛[A](E', F') => t.adjoint y :=
  (continuous_apply_const (A := A) y).comp
    (AddMonoidHomClass.isometry_of_norm (Adjointable.adjAddHom : 𝓛[A](E', F') →+ 𝓛[A](F', E'))
      Adjointable.norm_adj).continuous

/-- The transport relation is closed in `𝓛(E) × 𝓛(F)`. -/
lemma isClosed_setOf_isEmb (j : EvenIsometry A E F) :
    IsClosed {p : 𝓛[A](E) × 𝓛[A](F) | IsEmb j p.1 p.2} := by
  have hset : {p : 𝓛[A](E) × 𝓛[A](F) | IsEmb j p.1 p.2} =
      ((⋂ e, {p : 𝓛[A](E) × 𝓛[A](F) | p.2 (j e) = j (p.1 e)}) ∩
        (⋂ e, {p : 𝓛[A](E) × 𝓛[A](F) | p.2.adjoint (j e) = j (p.1.adjoint e)})) ∩
      ((⋂ y, {p : 𝓛[A](E) × 𝓛[A](F) | p.2 y ∈ Set.range j}) ∩
        (⋂ y, {p : 𝓛[A](E) × 𝓛[A](F) | p.2.adjoint y ∈ Set.range j})) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.comm, h.comm_adj⟩, h.range, h.range_adj⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  rw [hset]
  refine ((isClosed_iInter fun e => ?_).inter (isClosed_iInter fun e => ?_)).inter
    ((isClosed_iInter fun y => ?_).inter (isClosed_iInter fun y => ?_))
  · exact isClosed_eq ((continuous_apply_const (j e)).comp continuous_snd)
      (j.continuous.comp ((continuous_apply_const e).comp continuous_fst))
  · exact isClosed_eq ((continuous_adjoint_apply_const (j e)).comp continuous_snd)
      (j.continuous.comp ((continuous_adjoint_apply_const e).comp continuous_fst))
  · exact j.isClosed_range.preimage ((continuous_apply_const y).comp continuous_snd)
  · exact j.isClosed_range.preimage ((continuous_adjoint_apply_const y).comp continuous_snd)

/-! ### The induced map of compact operators -/

/-- Every compact operator `K` on `E` has a compact transport along `j`. -/
lemma exists_isEmb_of_mem_compacts (j : EvenIsometry A E F) {K : 𝓛[A](E)} (hK : K ∈ 𝒦[A](E)) :
    ∃ S, S ∈ 𝒦[A](F) ∧ IsEmb j K S := by
  -- the operators with a compact transport contain the span of the `θ_{x,y}` ...
  have hspan : ∀ K ∈ Submodule.span ℂ (Set.range fun p : E × E => θ A p.1 p.2),
      ∃ S, S ∈ 𝒦[A](F) ∧ IsEmb j K S := fun K hK => by
    induction hK using Submodule.span_induction with
    | mem K h =>
      obtain ⟨⟨x, y⟩, rfl⟩ := h
      exact ⟨θ A (j x) (j y), θ_mem_compacts _ _, IsEmb.θ j x y⟩
    | zero => exact ⟨0, zero_mem _, IsEmb.zero⟩
    | add K K' _ _ h h' =>
      obtain ⟨S, hS, hKS⟩ := h
      obtain ⟨S', hS', hKS'⟩ := h'
      exact ⟨S + S', add_mem hS hS', hKS.add hKS'⟩
    | smul c K _ h =>
      obtain ⟨S, hS, hKS⟩ := h
      exact ⟨c • S, SMulMemClass.smul_mem c hS, hKS.smul c⟩
  -- ... and are closed under limits, the transport being isometric
  have hK' : K ∈ closure (Submodule.span ℂ (Set.range fun p : E × E => θ A p.1 p.2) :
      Set 𝓛[A](E)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hK
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hK'
  choose S hS hKS using fun n => hspan (u n) (hu n)
  have hSc : CauchySeq S := Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε).imp fun N hN m hm n hn => by
      rw [dist_eq_norm, ((hKS m).sub (hKS n)).norm_eq, ← dist_eq_norm]
      exact hN m hm n hn
  obtain ⟨Slim, hSlim⟩ := cauchySeq_tendsto_of_complete hSc
  refine ⟨Slim, (𝒦[A](F)).isClosed.mem_of_tendsto hSlim (Filter.Eventually.of_forall hS), ?_⟩
  exact (isClosed_setOf_isEmb j).mem_of_tendsto (hlim.prodMk_nhds hSlim)
    (Filter.Eventually.of_forall hKS)

/-- The transport `j_*(K)` of a compact operator. -/
def embFun (j : EvenIsometry A E F) (K : 𝒦[A](E)) : 𝒦[A](F) :=
  ⟨Classical.choose (exists_isEmb_of_mem_compacts j K.2),
    (Classical.choose_spec (exists_isEmb_of_mem_compacts j K.2)).1⟩

lemma isEmb_embFun (j : EvenIsometry A E F) (K : 𝒦[A](E)) :
    IsEmb j (K : 𝓛[A](E)) (embFun j K : 𝓛[A](F)) :=
  (Classical.choose_spec (exists_isEmb_of_mem_compacts j K.2)).2

/-- Vault `isometric_embeddings_of_compacts`, part 1: the graded ⋆-homomorphism
`j_* : 𝒦(E) → 𝒦(F)` with `j_*(θ_{x,y}) = θ_{jx,jy}`, for an even isometry `j : E → F`. -/
def embCompacts (j : EvenIsometry A E F) : 𝒦[A](E) →⋆ᵍ 𝒦[A](F) where
  toFun := embFun j
  map_smul' c K := Subtype.ext ((isEmb_embFun j (c • K)).unique ((isEmb_embFun j K).smul c))
  map_zero' := Subtype.ext ((isEmb_embFun j 0).unique IsEmb.zero)
  map_add' K K' := Subtype.ext
    ((isEmb_embFun j (K + K')).unique ((isEmb_embFun j K).add (isEmb_embFun j K')))
  map_mul' K K' := Subtype.ext
    ((isEmb_embFun j (K * K')).unique ((isEmb_embFun j K).mul (isEmb_embFun j K')))
  map_star' K := Subtype.ext ((isEmb_embFun j (star K)).unique (isEmb_embFun j K).star)
  map_grading' K := Subtype.ext
    ((isEmb_embFun j (grading K)).unique (isEmb_embFun j K).grading)

lemma isEmb_embCompacts (j : EvenIsometry A E F) (K : 𝒦[A](E)) :
    IsEmb j (K : 𝓛[A](E)) (embCompacts j K : 𝓛[A](F)) := isEmb_embFun j K

/-- The transport of a compact operator is its image under `j_*`. -/
lemma embCompacts_eq_of_isEmb {j : EvenIsometry A E F} {K : 𝒦[A](E)} {S : 𝓛[A](F)}
    (h : IsEmb j (K : 𝓛[A](E)) S) : (embCompacts j K : 𝓛[A](F)) = S :=
  (isEmb_embCompacts j K).unique h

@[simp] lemma embCompacts_apply (j : EvenIsometry A E F) (K : 𝒦[A](E)) (e : E) :
    (embCompacts j K : 𝓛[A](F)) (j e) = j ((K : 𝓛[A](E)) e) :=
  (isEmb_embCompacts j K).comm e

lemma embCompacts_mem_range (j : EvenIsometry A E F) (K : 𝒦[A](E)) (y : F) :
    (embCompacts j K : 𝓛[A](F)) y ∈ Set.range j :=
  (isEmb_embCompacts j K).range y

lemma embCompacts_θ (j : EvenIsometry A E F) (x y : E) :
    (embCompacts j ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A](F)) = θ A (j x) (j y) :=
  embCompacts_eq_of_isEmb (IsEmb.θ j x y)

/-- `j_*` is isometric. -/
@[simp] lemma norm_embCompacts (j : EvenIsometry A E F) (K : 𝒦[A](E)) :
    ‖embCompacts j K‖ = ‖K‖ := (isEmb_embCompacts j K).norm_eq

lemma embCompacts_injective (j : EvenIsometry A E F) : Function.Injective (embCompacts j) :=
  (injective_iff_map_eq_zero (embCompacts j)).2 fun K hK => by
    rw [← norm_eq_zero, ← norm_embCompacts j, hK, norm_zero]

/-! ### Density of the rank-one operators -/

omit [CompleteSpace F] in
/-- The inclusion `𝒦(E) → 𝓛(E)` as a linear map. -/
private def compactsSubtypeₗ : 𝒦[A](E) →ₗ[ℂ] 𝓛[A](E) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompleteSpace F] in
/-- The rank-one operators span a dense subspace of `𝒦(E)`. -/
lemma dense_span_θ_compacts :
    Dense (Submodule.span ℂ (Set.range fun p : E × E =>
      (⟨θ A p.1 p.2, θ_mem_compacts p.1 p.2⟩ : 𝒦[A](E))) : Set 𝒦[A](E)) := by
  intro K
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have h1 := Submodule.map_coe (compactsSubtypeₗ (A := A) (E := E))
    (Submodule.span ℂ (Set.range fun p : E × E =>
      (⟨θ A p.1 p.2, θ_mem_compacts p.1 p.2⟩ : 𝒦[A](E))))
  rw [Submodule.map_span, ← Set.range_comp] at h1
  have h2 : K.1 ∈ closure (⇑(compactsSubtypeₗ (A := A) (E := E)) ''
      (Submodule.span ℂ (Set.range fun p : E × E =>
        (⟨θ A p.1 p.2, θ_mem_compacts p.1 p.2⟩ : 𝒦[A](E))) : Set 𝒦[A](E))) := by
    rw [← h1, ← Submodule.topologicalClosure_coe]
    exact K.2
  exact h2

/-- `j_*` as a continuous linear map. -/
def embCLM (j : EvenIsometry A E F) : 𝒦[A](E) →L[ℂ] 𝒦[A](F) :=
  LinearMap.mkContinuous
    { toFun := embCompacts j, map_add' := _root_.map_add _, map_smul' := _root_.map_smul _ } 1
    fun K => by rw [one_mul]; exact (norm_embCompacts j K).le

@[simp] lemma embCLM_apply (j : EvenIsometry A E F) (K : 𝒦[A](E)) :
    embCLM j K = embCompacts j K := rfl

/-- `(k ∘ j)_* = k_* ∘ j_*`. -/
lemma embCompacts_comp (k : EvenIsometry A F G) (j : EvenIsometry A E F) :
    embCompacts (k.comp j) = (embCompacts k).comp (embCompacts j) := by
  have h : embCLM (k.comp j) = (embCLM k).comp (embCLM j) :=
    ContinuousLinearMap.ext_on dense_span_θ_compacts (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      apply Subtype.ext
      have hj : embCompacts j ⟨θ A x y, θ_mem_compacts x y⟩ =
          ⟨θ A (j x) (j y), θ_mem_compacts _ _⟩ := Subtype.ext (embCompacts_θ j x y)
      change (embCompacts (k.comp j) ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A](G)) =
        (embCompacts k (embCompacts j ⟨θ A x y, θ_mem_compacts x y⟩) : 𝓛[A](G))
      rw [embCompacts_θ, hj, embCompacts_θ]
      rfl)
  exact GradedHom.ext fun K => congrArg (fun T : 𝒦[A](E) →L[ℂ] 𝒦[A](G) => T K) h

/-- `id_* = id`. -/
lemma embCompacts_refl (K : 𝒦[A](E)) : embCompacts (EvenIsometry.refl A E) K = K :=
  Subtype.ext (embCompacts_eq_of_isEmb (IsEmb.refl _))

/-! ### Continuity in the isometry -/

lemma norm_θ_le (x : F) (y : E) : ‖θ A x y‖ ≤ ‖x‖ * ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    change ‖x <• ⟪y, z⟫_[A]‖ ≤ ‖x‖ * ‖y‖ * ‖z‖
    calc ‖x <• ⟪y, z⟫_[A]‖ ≤ ‖x‖ * ‖⟪y, z⟫_[A]‖ := norm_smul_op_le _ _
      _ ≤ ‖x‖ * (‖y‖ * ‖z‖) := by gcongr; exact Adjointable.norm_hinner_le _ _
      _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

/-- `s ↦ θ_{a(s), b(s)}` is continuous for continuous `a`, `b`. -/
lemma continuous_θ {X : Type*} [TopologicalSpace X] {a : X → F} {b : X → E}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun s => θ A (a s) (b s) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  have hdecomp : ∀ s, θ A (a s) (b s) - θ A (a s₀) (b s₀) =
      θ A (a s - a s₀) (b s) + θ A (a s₀) (b s - b s₀) := fun s =>
    Adjointable.ext fun z => by
      simp only [Adjointable.sub_apply, Adjointable.add_apply, θ_apply, hinner_sub_left,
        smul_op_sub_right, sub_smul_op]
      abel
  have hlim : Filter.Tendsto (fun s => ‖a s - a s₀‖ * ‖b s‖ + ‖a s₀‖ * ‖b s - b s₀‖)
      (nhds s₀) (nhds 0) := by
    have h1 : Filter.Tendsto (fun s => ‖a s - a s₀‖) (nhds s₀) (nhds 0) := by
      have := ((ha.sub (continuous_const (y := a s₀))).norm.tendsto s₀)
      simpa using this
    have h2 : Filter.Tendsto (fun s => ‖b s - b s₀‖) (nhds s₀) (nhds 0) := by
      have := ((hb.sub (continuous_const (y := b s₀))).norm.tendsto s₀)
      simpa using this
    have := (h1.mul (hb.norm.tendsto s₀)).add (h2.const_mul ‖a s₀‖)
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hlim
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (norm_θ_le _ _) (norm_θ_le _ _))

/-- Vault `isometric_embeddings_of_compacts`, part 2: if `s ↦ j_s(e)` is continuous for every
`e ∈ E`, then `s ↦ (j_s)_*(K)` is norm-continuous for every `K ∈ 𝒦(E)`. -/
lemma continuous_embCompacts {X : Type*} [TopologicalSpace X] (j : X → EvenIsometry A E F)
    (hj : ∀ e, Continuous fun s => j s e) (K : 𝒦[A](E)) :
    Continuous fun s => embCompacts (j s) K := by
  refine Dense.induction (P := fun K : 𝒦[A](E) => Continuous fun s => embCompacts (j s) K)
    dense_span_θ_compacts (fun K hK => ?_) ?_ K
  · induction hK using Submodule.span_induction with
    | mem K h =>
      obtain ⟨⟨x, y⟩, rfl⟩ := h
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ fun s => embCompacts (j s) ⟨θ A x y, θ_mem_compacts x y⟩) =
          fun s => θ A (j s x) (j s y) := funext fun s => embCompacts_θ (j s) x y
      rw [this]
      exact continuous_θ (hj x) (hj y)
    | zero =>
      exact (continuous_const (y := (0 : 𝒦[A](F)))).congr fun s => (_root_.map_zero _).symm
    | add K K' _ _ h h' => exact (h.add h').congr fun s => (_root_.map_add _ _ _).symm
    | smul c K _ h =>
      exact (h.const_smul c).congr fun s => (_root_.map_smul (embCompacts (j s)) c K).symm
  · -- a uniform limit of continuous maps is continuous, `(j_s)_*` being isometric
    refine isClosed_of_closure_subset fun K hK => ?_
    refine continuous_iff_continuousAt.2 fun s₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K', hK', hdist⟩ := Metric.mem_closure_iff.1 hK (ε / 3) (by positivity)
    have hK'c : Continuous fun s => embCompacts (j s) K' := hK'
    filter_upwards [Metric.tendsto_nhds.1 (hK'c.tendsto s₀) (ε / 3) (by positivity)] with s hs
    have h1 : ∀ s, dist (embCompacts (j s) K) (embCompacts (j s) K') < ε / 3 := fun s => by
      rw [dist_eq_norm, ← _root_.map_sub, norm_embCompacts, ← dist_eq_norm]
      exact hdist
    calc dist (embCompacts (j s) K) (embCompacts (j s₀) K)
        ≤ dist (embCompacts (j s) K) (embCompacts (j s) K') +
          dist (embCompacts (j s) K') (embCompacts (j s₀) K') +
          dist (embCompacts (j s₀) K') (embCompacts (j s₀) K) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h3 := h1 s₀
          rw [dist_comm] at h3
          exact add_lt_add (add_lt_add (h1 s) hs) h3
      _ = ε := by ring

/-! ### Unitaries -/

omit [CompleteSpace G] in
/-- For an even unitary `U`, `U_*(K) = U K U⁻¹`. -/
lemma embCompacts_unitary_apply (U : EvenUnitary A E F) (K : 𝒦[A](E)) (y : F) :
    (embCompacts U.toIsometry K : 𝓛[A](F)) y = U ((K : 𝓛[A](E)) (U.symm y)) := by
  have := embCompacts_apply U.toIsometry K (U.symm y)
  rwa [EvenUnitary.toIsometry_apply, EvenUnitary.apply_symm_apply] at this

end EvenIsometry

end IndexTheory.HilbertModules

end
