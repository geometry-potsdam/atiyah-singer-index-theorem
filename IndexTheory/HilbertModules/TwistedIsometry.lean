/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.HilbertSpaceTensorIdentities

@[expose] public section

/-!
# Isometries twisted by a graded ⋆-homomorphism, and coefficient homomorphisms

Vault: `definitions/clifford_coefficient_homomorphisms.md` (item 3, the maps `id ⊗ ψ` on
`𝒦(H ⊗ A)`), `statements/pushforward_tensor_isometry.md`.

Let `ψ : A → A'` be a graded ⋆-homomorphism.

## Main definitions

* `TwistedIsometry E E' ψ` (`⟨jx, jy⟩ = ψ⟨x, y⟩`), its pushforward isometry `push : E ⊗_ψ A' → E'`
  and `compacts : 𝒦_A(E) → 𝒦_{A'}(E')`, `T ↦ j_*(U (T ⊗ 1) U⁻¹)`.
* `coeffMap ψ H` (`ξ ⊗ a ↦ ξ ⊗ ψ a`, `H ⊗ A → H ⊗ A'`), the twisted isometry `coeffTwisted ψ H`
  and `coeffCompacts ψ H : 𝒦_A(H ⊗ A) → 𝒦_{A'}(H ⊗ A')`.
* `TwistedIsometry.tensorLeft`: `1 ⊗ τ : K ⊗ F → K ⊗ F'`; `unitaryTwisted W`: an even unitary as a
  map twisted by the identity.

## Main statements

* `isEmb_mul_right`, `embCompacts_mul_right` (and `_left`): `j_*(K X) = j_*(K) X'` for `X' j = j X`;
  `compacts_hom_ext`: homomorphisms out of `𝒦_B(E)` are determined by the `θ_{x,y}`.
* `TwistedIsometry.compacts_θ`, `compacts_apply`, `compacts_comp`, `compacts_mul_right`.
* `coeffCompacts_apply`, `coeffCompacts_id`, `coeffCompacts_comp`.
* `twistedCompacts_comp_embCompacts`, `unitaryTwisted_compacts`: naturality of `τ ↦ τ.compacts`.

## Deviations

* The vault's `(j_ψ)_* ∘ Ad(U_ψ)` (with `E_ψ` the image of `U_ψ`) is
  `EvenIsometry.embCompacts` of the even isometry `U_ψ = (coeffTwisted ψ H).push`, which needs
  neither an adjoint of `U_ψ` nor the image submodule; it is characterised by
  `θ_{x,y} ↦ θ_{U x, U y}` (`TwistedIsometry.compacts_θ`).
-/

open scoped RightActions ComplexOrder TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.HilbertModules

/-! ### Transport of compact operators: multipliers and rank-one operators -/

section EmbMul

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B E']

/-- If `S = j K j⋆` and `X' j = j X`, `X'⋆ j = j X⋆`, then `S X' = j (K X) j⋆`. -/
lemma isEmb_mul_right {j : EvenIsometry B E E'} {K : 𝓛[B](E)} {S : 𝓛[B](E')}
    (h : EvenIsometry.IsEmb j K S) {X : 𝓛[B](E)} {X' : 𝓛[B](E')}
    (hX : ∀ e, X' (j e) = j (X e)) (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    EvenIsometry.IsEmb j (K * X) (S * X') where
  comm e := by rw [Adjointable.mul_apply, Adjointable.mul_apply, hX, h.comm]
  comm_adj e := by
    change X'.adjoint (S.adjoint (j e)) = j (X.adjoint (K.adjoint e))
    rw [h.comm_adj, hXa]
  range y := h.range (X' y)
  range_adj y := by
    change X'.adjoint (S.adjoint y) ∈ Set.range j
    obtain ⟨e, he⟩ := h.range_adj y
    exact ⟨X.adjoint e, by rw [← he, hXa]⟩

/-- If `S = j K j⋆` and `X' j = j X`, `X'⋆ j = j X⋆`, then `X' S = j (X K) j⋆`. -/
lemma isEmb_mul_left {j : EvenIsometry B E E'} {K : 𝓛[B](E)} {S : 𝓛[B](E')}
    (h : EvenIsometry.IsEmb j K S) {X : 𝓛[B](E)} {X' : 𝓛[B](E')}
    (hX : ∀ e, X' (j e) = j (X e)) (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    EvenIsometry.IsEmb j (X * K) (X' * S) where
  comm e := by rw [Adjointable.mul_apply, Adjointable.mul_apply, h.comm, hX]
  comm_adj e := by
    change S.adjoint (X'.adjoint (j e)) = j (K.adjoint (X.adjoint e))
    rw [hXa, h.comm_adj]
  range y := by
    change X' (S y) ∈ Set.range j
    obtain ⟨e, he⟩ := h.range y
    exact ⟨X e, by rw [← he, hX]⟩
  range_adj y := h.range_adj (X'.adjoint y)

/-- `j_*(K X) = j_*(K) X'` for `X' j = j X`, `X'⋆ j = j X⋆`. -/
lemma embCompacts_mul_right (j : EvenIsometry B E E') (K : 𝒦[B](E)) {X : 𝓛[B](E)}
    {X' : 𝓛[B](E')} (hX : ∀ e, X' (j e) = j (X e))
    (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    (j.embCompacts ⟨(K : 𝓛[B](E)) * X, ClosedStarIdeal.mul_mem_right K.2 X⟩ : 𝓛[B](E')) =
      (j.embCompacts K : 𝓛[B](E')) * X' :=
  EvenIsometry.embCompacts_eq_of_isEmb
    (isEmb_mul_right (EvenIsometry.isEmb_embCompacts j K) hX hXa)

/-- `j_*(X K) = X' j_*(K)` for `X' j = j X`, `X'⋆ j = j X⋆`. -/
lemma embCompacts_mul_left (j : EvenIsometry B E E') (K : 𝒦[B](E)) {X : 𝓛[B](E)}
    {X' : 𝓛[B](E')} (hX : ∀ e, X' (j e) = j (X e))
    (hXa : ∀ e, X'.adjoint (j e) = j (X.adjoint e)) :
    (j.embCompacts ⟨X * (K : 𝓛[B](E)), ClosedStarIdeal.mul_mem_left X K.2⟩ : 𝓛[B](E')) =
      X' * (j.embCompacts K : 𝓛[B](E')) :=
  EvenIsometry.embCompacts_eq_of_isEmb
    (isEmb_mul_left (EvenIsometry.isEmb_embCompacts j K) hX hXa)

/-- Graded ⋆-homomorphisms out of `𝒦_B(E)` are determined by their values on the rank-one
operators `θ_{x,y}`. -/
lemma compacts_hom_ext {X : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    {f g : 𝒦[B](E) →⋆ᵍ X}
    (h : ∀ x y : E, f ⟨θ B x y, θ_mem_compacts x y⟩ = g ⟨θ B x y, θ_mem_compacts x y⟩) :
    f = g := by
  refine GradedHom.ext fun K => ?_
  have hK : K ∈ (Submodule.span ℂ (Set.range fun p : E × E =>
      (⟨θ B p.1 p.2, θ_mem_compacts p.1 p.2⟩ : 𝒦[B](E)))).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact EvenIsometry.dense_span_θ_compacts K
  exact map_mem_of_mem_closure_span
    (p := (GradedSubalgebra.equalizer f g).toNonUnitalStarSubalgebra)
    (GradedSubalgebra.equalizer f g).isClosed' (LinearMap.id : 𝒦[B](E) →ₗ[ℂ] 𝒦[B](E))
    continuous_id (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y) hK

end EmbMul

/-! ### Maps twisted by a graded ⋆-homomorphism and their pushforward isometries -/

section Twisted

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable {E E' E'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A'ᵐᵒᵖ E'] [CStarModule A'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule A' E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul A''ᵐᵒᵖ E''] [CStarModule A''ᵐᵒᵖ E'']
  [CompleteSpace E''] [GradedHilbertModule A'' E'']

variable (E E') in
/-- A bounded linear map `j : E → E'` from a graded Hilbert `A`-module to a graded Hilbert
`A'`-module, **twisted** by a graded ⋆-homomorphism `ψ : A → A'`: `⟨j x, j y⟩ = ψ ⟨x, y⟩`,
`j (x a) = j(x) ψ(a)`, and `j` commutes with the gradings. (Example: `ξ ⊗ a ↦ ξ ⊗ ψ(a)`,
`H ⊗ A → H ⊗ A'`, `coeffTwisted`.) -/
structure TwistedIsometry (ψ : A →⋆ᵍ A') where
  /-- The underlying bounded linear map. -/
  toCLM : E →L[ℂ] E'
  /-- `⟨j x, j y⟩ = ψ ⟨x, y⟩`. -/
  hinner_map' : ∀ x y, ⟪toCLM x, toCLM y⟫_[A'] = ψ ⟪x, y⟫_[A]
  /-- `j` commutes with the grading operators. -/
  map_gradingOp' : ∀ x, toCLM (gradingOp (A := A) x) = gradingOp (A := A') (toCLM x)
  /-- `j (x a) = j(x) ψ(a)`. -/
  map_smul_op' : ∀ x a, toCLM (x <• a) = toCLM x <• ψ a

namespace TwistedIsometry

variable {ψ : A →⋆ᵍ A'} (τ : TwistedIsometry E E' ψ)

instance : CoeFun (TwistedIsometry E E' ψ) (fun _ => E → E') := ⟨fun τ => τ.toCLM⟩

lemma hinner_map (x y : E) : ⟪τ x, τ y⟫_[A'] = ψ ⟪x, y⟫_[A] := τ.hinner_map' x y

lemma map_smul_op (x : E) (a : A) : τ (x <• a) = τ x <• ψ a := τ.map_smul_op' x a

lemma continuous : Continuous τ := τ.toCLM.continuous

/-- The even isometry `E ⊗_ψ A' → E'`, `x ⊗ c ↦ j(x) c` (vault
`pushforward_tensor_isometry` / `pushforward_of_hilbert_space_cycles`: `U`, for
`j : (ξ ⊗ b) ↦ ξ ⊗ ψ(b)`). -/
def push : EvenIsometry A' (E ⊗_[leftMulHom.comp ψ] A') E' where
  toLinearMap := (InteriorTensor.lift (leftMulHom.comp ψ)
    (InteriorTensor.pushLinear τ.toCLM.toLinearMap)
    (InteriorTensor.pushLinear_hinner _ τ.hinner_map')).toLinearMap
  map_smul_op' u b := InteriorTensor.lift_smul_op _ _ _ (InteriorTensor.pushLinear_rightAct _) u b
  hinner_map' := InteriorTensor.hinner_lift _ _ _
  map_gradingOp' := InteriorTensor.lift_gradingOp _ _ _
    (InteriorTensor.pushLinear_gradingTensor _ τ.map_gradingOp')

@[simp] lemma push_tmul (x : E) (c : A') :
    τ.push (InteriorTensor.tmul (leftMulHom.comp ψ) x c) = τ x <• c :=
  InteriorTensor.lift_tmul _ _ _ x c

/-- `U (C ⊗ 1) = C' U` if `j C = C' j`. -/
lemma push_tensorOne {C : 𝓛[A](E)} {C' : 𝓛[A'](E')} (hC : ∀ x, τ (C x) = C' (τ x))
    (u : E ⊗_[leftMulHom.comp ψ] A') :
    τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C u) = C' (τ.push u) :=
  InteriorTensor.eq_of_tmul (leftMulHom.comp ψ)
    (f := fun u => τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C u))
    (g := fun u => C' (τ.push u))
    (τ.push.continuous.comp (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C).continuous)
    (C'.continuous.comp τ.push.continuous)
    (fun u v => by rw [Adjointable.map_add, EvenIsometry.map_add])
    (fun u v => by rw [EvenIsometry.map_add, Adjointable.map_add])
    (fun x c => by
      change τ.push (InteriorTensor.tensorOne (leftMulHom.comp ψ) C _) = _
      rw [InteriorTensor.tensorOne_tmul, push_tmul, push_tmul, hC, Adjointable.map_smul_op]) u

/-- `j θ_{x,y} = θ_{jx,jy} j`. -/
lemma apply_θ (x y z : E) : τ (θ A x y z) = θ A' (τ x) (τ y) (τ z) := by
  rw [θ_apply, θ_apply, map_smul_op, hinner_map]

/-- `U (θ_{x,y} ⊗ 1) U⋆ = θ_{jx, jy}`. -/
lemma isEmb_push_θ (x y : E) :
    EvenIsometry.IsEmb τ.push (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (θ A x y))
      (θ A' (τ x) (τ y)) where
  comm u := (τ.push_tensorOne (τ.apply_θ x y) u).symm
  comm_adj u := by
    change θ A' (τ y) (τ x) (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) (θ A x y))) u)
    rw [← map_star, star_θ]
    exact (τ.push_tensorOne (τ.apply_θ y x) u).symm
  range w := ⟨InteriorTensor.tmul (leftMulHom.comp ψ) x ⟪τ y, w⟫_[A'], by
    rw [push_tmul, θ_apply]⟩
  range_adj w := ⟨InteriorTensor.tmul (leftMulHom.comp ψ) y ⟪τ x, w⟫_[A'], by
    change _ = θ A' (τ y) (τ x) w
    rw [push_tmul, θ_apply]⟩

/-- The graded ⋆-homomorphism `𝒦_A(E) → 𝒦_{A'}(E')`, `T ↦ j_*(U (T ⊗ 1) U⁻¹)` (vault
`clifford_coefficient_homomorphisms`, item 3, and `pushforward_of_hilbert_space_cycles`):
`T ⊗ 1` is compact on `E ⊗_ψ A'` (`pushforwardHom`), and `j_* ∘ Ad(U)` is the transport
`EvenIsometry.embCompacts` along the even isometry `U = τ.push`. -/
def compacts : 𝒦[A](E) →⋆ᵍ 𝒦[A'](E') :=
  τ.push.embCompacts.comp (pushforwardHom ψ (GradedHom.id 𝒦[A](E)))

lemma compacts_eq (K : 𝒦[A](E)) :
    τ.compacts K = τ.push.embCompacts ⟨InteriorTensor.tensorOneHom (leftMulHom.comp ψ) K,
      (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2⟩ := rfl

/-- On rank-one operators: `θ_{x,y} ↦ θ_{jx,jy}` (vault `pushforward_of_hilbert_space_cycles`,
last sentence). -/
theorem compacts_θ (x y : E) :
    (τ.compacts ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A'](E')) = θ A' (τ x) (τ y) :=
  EvenIsometry.embCompacts_eq_of_isEmb (τ.isEmb_push_θ x y)

lemma compacts_θ' (x y : E) :
    τ.compacts ⟨θ A x y, θ_mem_compacts x y⟩ = ⟨θ A' (τ x) (τ y), θ_mem_compacts _ _⟩ :=
  Subtype.ext (τ.compacts_θ x y)

lemma compacts_apply_smul_op (K : 𝒦[A](E)) (x : E) (c : A') :
    (τ.compacts K : 𝓛[A'](E')) (τ x <• c) = τ ((K : 𝓛[A](E)) x) <• c := by
  rw [← push_tmul, compacts_eq, EvenIsometry.embCompacts_apply]
  change τ.push (InteriorTensor.tensorOne (leftMulHom.comp ψ) (K : 𝓛[A](E)) _) = _
  rw [InteriorTensor.tensorOne_tmul, push_tmul]

/-- The value formula: `(j_* Ad(U)(T ⊗ 1)) (j x) = j (T x)`. -/
theorem compacts_apply (K : 𝒦[A](E)) (x : E) :
    (τ.compacts K : 𝓛[A'](E')) (τ x) = τ ((K : 𝓛[A](E)) x) := by
  have hcl : IsClosed {w : E | (τ.compacts K : 𝓛[A'](E')) (τ w) = τ ((K : 𝓛[A](E)) w)} :=
    isClosed_eq ((τ.compacts K : 𝓛[A'](E')).continuous.comp τ.continuous)
      (τ.continuous.comp (K : 𝓛[A](E)).continuous)
  refine hcl.closure_subset_iff.mpr ?_ (mem_closure_range_smul_op (A := A) x)
  rintro _ ⟨a, rfl⟩
  change (τ.compacts K : 𝓛[A'](E')) (τ (x <• a)) = τ ((K : 𝓛[A](E)) (x <• a))
  rw [map_smul_op, compacts_apply_smul_op, Adjointable.map_smul_op, map_smul_op]

/-- Functoriality: if `j'' = j' ∘ j` then `j''_* = j'_* ∘ j_*`. -/
theorem compacts_comp {χ : A' →⋆ᵍ A''} (τ' : TwistedIsometry E' E'' χ)
    (τ'' : TwistedIsometry E E'' (χ.comp ψ)) (h : ∀ x, τ'' x = τ' (τ x)) :
    τ''.compacts = τ'.compacts.comp τ.compacts :=
  compacts_hom_ext fun x y => by
    rw [GradedHom.comp_apply, compacts_θ', compacts_θ', compacts_θ', h, h]

/-- Functoriality: if `j = id` then `j_* = id`. -/
theorem compacts_id (τ : TwistedIsometry E E (GradedHom.id A)) (h : ∀ x, τ x = x) :
    τ.compacts = GradedHom.id _ :=
  compacts_hom_ext fun x y => by
    rw [compacts_θ', GradedHom.id_apply, h, h]

/-- Compatibility with conjugation by even isometries intertwined by `j`. -/
theorem compacts_embCompacts (W : EvenIsometry A E E) (W' : EvenIsometry A' E' E')
    (h : ∀ x, τ (W x) = W' (τ x)) :
    τ.compacts.comp W.embCompacts = W'.embCompacts.comp τ.compacts :=
  compacts_hom_ext fun x y => by
    have h1 : W.embCompacts ⟨θ A x y, θ_mem_compacts x y⟩ =
        ⟨θ A (W x) (W y), θ_mem_compacts _ _⟩ := Subtype.ext (EvenIsometry.embCompacts_θ W x y)
    have h2 : W'.embCompacts ⟨θ A' (τ x) (τ y), θ_mem_compacts _ _⟩ =
        ⟨θ A' (W' (τ x)) (W' (τ y)), θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ W' _ _)
    rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, compacts_θ', compacts_θ', h2, h, h]

/-- `j_*(T C) = j_*(T) C'` whenever `j C = C' j` and `j C⋆ = C'⋆ j`. -/
theorem compacts_mul_right (K : 𝒦[A](E)) {C : 𝓛[A](E)} {C' : 𝓛[A'](E')}
    (hC : ∀ x, τ (C x) = C' (τ x)) (hCa : ∀ x, τ (star C x) = star C' (τ x)) :
    (τ.compacts ⟨(K : 𝓛[A](E)) * C, ClosedStarIdeal.mul_mem_right K.2 C⟩ : 𝓛[A'](E')) =
      (τ.compacts K : 𝓛[A'](E')) * C' := by
  have hK : pushforwardHom ψ (GradedHom.id 𝒦[A](E))
      ⟨(K : 𝓛[A](E)) * C, ClosedStarIdeal.mul_mem_right K.2 C⟩ =
      ⟨(pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K : 𝓛[A'](E ⊗_[leftMulHom.comp ψ] A')) *
        InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C,
        ClosedStarIdeal.mul_mem_right (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2 _⟩ :=
    Subtype.ext (map_mul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _)
  rw [compacts, GradedHom.comp_apply, hK, embCompacts_mul_right]
  · rfl
  · exact fun u => (τ.push_tensorOne hC u).symm
  · intro u
    change (star C') (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C)) u)
    rw [← map_star]
    exact (τ.push_tensorOne hCa u).symm

/-- `j_*(C T) = C' j_*(T)` whenever `j C = C' j` and `j C⋆ = C'⋆ j`. -/
theorem compacts_mul_left (K : 𝒦[A](E)) {C : 𝓛[A](E)} {C' : 𝓛[A'](E')}
    (hC : ∀ x, τ (C x) = C' (τ x)) (hCa : ∀ x, τ (star C x) = star C' (τ x)) :
    (τ.compacts ⟨C * (K : 𝓛[A](E)), ClosedStarIdeal.mul_mem_left C K.2⟩ : 𝓛[A'](E')) =
      C' * (τ.compacts K : 𝓛[A'](E')) := by
  have hK : pushforwardHom ψ (GradedHom.id 𝒦[A](E))
      ⟨C * (K : 𝓛[A](E)), ClosedStarIdeal.mul_mem_left C K.2⟩ =
      ⟨InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C *
        (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K : 𝓛[A'](E ⊗_[leftMulHom.comp ψ] A')),
        ClosedStarIdeal.mul_mem_left _ (pushforwardHom ψ (GradedHom.id 𝒦[A](E)) K).2⟩ :=
    Subtype.ext (map_mul (InteriorTensor.tensorOneHom (leftMulHom.comp ψ)) _ _)
  rw [compacts, GradedHom.comp_apply, hK, embCompacts_mul_left]
  · rfl
  · exact fun u => (τ.push_tensorOne hC u).symm
  · intro u
    change (star C') (τ.push u) =
      τ.push ((star (InteriorTensor.tensorOneHom (leftMulHom.comp ψ) C)) u)
    rw [← map_star]
    exact (τ.push_tensorOne hCa u).symm

end TwistedIsometry

end Twisted

/-! ### Coefficient homomorphisms `id ⊗ ψ` -/

section Coeff

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable (ψ : A →⋆ᵍ A') (χ : A' →⋆ᵍ A'')
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H]
  [CompleteSpace H] [GradedHilbertModule ℂ H]

/-- A graded ⋆-homomorphism as a linear map. -/
def coeffHomLinear : A →ₗ[ℂ] A' where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' := map_smul ψ

/-- `ξ ⊗ a ↦ ξ ⊗ ψ(a)` on the algebraic tensor product. -/
def coeffLinear : H ⊗[ℂ] A →ₗ[ℂ] H ⊗ᴴ[A'] A' :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom A' A')).compl₂ (coeffHomLinear ψ))

variable {H}

lemma coeffLinear_tmul (ξ : H) (a : A) :
    coeffLinear ψ H (ξ ⊗ₜ a) = HilbTensor.tmul A' ξ (ψ a) := rfl

lemma coeffLinear_hinner (z w : H ⊗[ℂ] A) :
    ⟪coeffLinear ψ H z, coeffLinear ψ H w⟫_[A'] =
      ψ (InteriorTensor.tinner (scalarHom A A) z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left, map_add]
  | tmul ξ a =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right, map_add]
    | tmul η b =>
      rw [coeffLinear_tmul, coeffLinear_tmul, HilbTensor.hinner_tmul_tmul,
        HilbTensor.tinner_tmul_tmul, map_smul, hinner_self_def, hinner_self_def, map_mul,
        map_star]

lemma coeffLinear_gradingTensor (z : H ⊗[ℂ] A) :
    coeffLinear ψ H (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A') (coeffLinear ψ H z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A') (E := H ⊗ᴴ[A'] A')).map_add _ _).symm
  | tmul ξ a =>
    rw [InteriorTensor.gradingTensor_tmul, coeffLinear_tmul, coeffLinear_tmul,
      HilbTensor.gradingOp_tmul]
    exact congrArg (HilbTensor.tmul A' _) (ψ.map_grading a)

variable (H)

/-- Vault `pushforward_tensor_isometry`, `clifford_coefficient_homomorphisms`, item 3: the
`ψ`-twisted map `H ⊗ A → H ⊗ A'`, `ξ ⊗ a ↦ ξ ⊗ ψ(a)`; `U_ψ ((ξ ⊗ a) ⊗ c) = ξ ⊗ ψ(a) c` is its
pushforward isometry `(coeffTwisted ψ H).push`. -/
def coeffMap : H ⊗ᴴ[A] A →L[ℂ] H ⊗ᴴ[A'] A' :=
  InteriorTensor.twistedLift (scalarHom A A) ψ (coeffLinear ψ H) (coeffLinear_hinner ψ)

variable {H}

@[simp] lemma coeffMap_tmul (ξ : H) (a : A) :
    coeffMap ψ H (HilbTensor.tmul A ξ a) = HilbTensor.tmul A' ξ (ψ a) :=
  InteriorTensor.twistedLift_tmul _ _ _ _ ξ a

lemma coeffMap_smul_op (u : H ⊗ᴴ[A] A) (a : A) :
    coeffMap ψ H (u <• a) = coeffMap ψ H u <• ψ a :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap ψ H (u <• a))
    (g := fun u => coeffMap ψ H u <• ψ a)
    ((coeffMap ψ H).continuous.comp (InteriorTensor.continuous_smul_op _ a))
    ((continuous_smul_op (ψ a)).comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [smul_op_add, map_add])
    (fun u v => by simp only [smul_op_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (HilbTensor.tmul A ξ b <• a) =
        coeffMap ψ H (HilbTensor.tmul A ξ b) <• ψ a
      rw [InteriorTensor.tmul_smul_op, coeffMap_tmul, coeffMap_tmul, InteriorTensor.tmul_smul_op]
      exact congrArg (HilbTensor.tmul A' ξ) (map_mul ψ b a)) u

variable (H)

/-- `ξ ⊗ a ↦ ξ ⊗ ψ(a)` as a `ψ`-twisted map. -/
def coeffTwisted : TwistedIsometry (H ⊗ᴴ[A] A) (H ⊗ᴴ[A'] A') ψ where
  toCLM := coeffMap ψ H
  hinner_map' := InteriorTensor.hinner_twistedLift _ _ _ _
  map_gradingOp' := InteriorTensor.twistedLift_gradingOp _ _ _ _ (coeffLinear_gradingTensor ψ)
  map_smul_op' := coeffMap_smul_op ψ

variable {H}

@[simp] lemma coeffTwisted_apply (u : H ⊗ᴴ[A] A) : coeffTwisted ψ H u = coeffMap ψ H u := rfl

/-- The vault's `U_ψ : (H ⊗ A) ⊗_ψ A' → H ⊗ A'`: `(ξ ⊗ a) ⊗ c ↦ ξ ⊗ ψ(a) c`. -/
theorem coeffTwisted_push_tmul (ξ : H) (a : A) (c : A') :
    (coeffTwisted ψ H).push
        (InteriorTensor.tmul (leftMulHom.comp ψ) (HilbTensor.tmul A ξ a) c) =
      HilbTensor.tmul A' ξ (ψ a * c) := by
  rw [TwistedIsometry.push_tmul, coeffTwisted_apply, coeffMap_tmul, InteriorTensor.tmul_smul_op]
  rfl

/-- `(id ⊗ ψ)(X ⊗ 1) = (X ⊗ 1)(id ⊗ ψ)` for operators `X` on `H`. -/
lemma coeffMap_tensorOne (X : 𝓛[ℂ](H)) (u : H ⊗ᴴ[A] A) :
    coeffMap ψ H (HilbTensor.tensorOne A H A X u) =
      HilbTensor.tensorOne A' H A' X (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A)
    (f := fun u => coeffMap ψ H (HilbTensor.tensorOne A H A X u))
    (g := fun u => HilbTensor.tensorOne A' H A' X (coeffMap ψ H u))
    ((coeffMap ψ H).continuous.comp (HilbTensor.tensorOne A H A X).continuous)
    ((HilbTensor.tensorOne A' H A' X).continuous.comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (HilbTensor.tensorOne A H A X (HilbTensor.tmul A ξ b)) =
        HilbTensor.tensorOne A' H A' X (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [HilbTensor.tensorOne_tmul, coeffMap_tmul, coeffMap_tmul, HilbTensor.tensorOne_tmul]) u

/-- `(id ⊗ ψ)(U ⊗ 1) = (U ⊗ 1)(id ⊗ ψ)` for even unitaries `U` of `H`. -/
lemma coeffMap_unitaryTensor (U : EvenUnitary ℂ H H) (u : H ⊗ᴴ[A] A) :
    coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U u) =
      InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A)
    (f := fun u => coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U u))
    (g := fun u => InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H u))
    ((coeffMap ψ H).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (coeffMap ψ H).continuous)
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun ξ b => by
      change coeffMap ψ H (InteriorTensor.unitaryTensor (scalarHom A A) U
          (HilbTensor.tmul A ξ b)) =
        InteriorTensor.unitaryTensor (scalarHom A' A') U (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [InteriorTensor.unitaryTensor_tmul, coeffMap_tmul, coeffMap_tmul,
        InteriorTensor.unitaryTensor_tmul]) u

lemma coeffMap_id (u : H ⊗ᴴ[A] A) : coeffMap (GradedHom.id A) H u = u :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap (GradedHom.id A) H u)
    (g := id) (coeffMap (GradedHom.id A) H).continuous continuous_id (map_add _)
    (fun _ _ => rfl)
    (fun ξ b => by
      change coeffMap (GradedHom.id A) H (HilbTensor.tmul A ξ b) = HilbTensor.tmul A ξ b
      rw [coeffMap_tmul]
      rfl) u

lemma coeffMap_comp (u : H ⊗ᴴ[A] A) :
    coeffMap (χ.comp ψ) H u = coeffMap χ H (coeffMap ψ H u) :=
  InteriorTensor.eq_of_tmul (scalarHom A A) (f := fun u => coeffMap (χ.comp ψ) H u)
    (g := fun u => coeffMap χ H (coeffMap ψ H u)) (coeffMap (χ.comp ψ) H).continuous
    ((coeffMap χ H).continuous.comp (coeffMap ψ H).continuous) (map_add _)
    (fun u v => by simp only [map_add])
    (fun ξ b => by
      change coeffMap (χ.comp ψ) H (HilbTensor.tmul A ξ b) =
        coeffMap χ H (coeffMap ψ H (HilbTensor.tmul A ξ b))
      rw [coeffMap_tmul, coeffMap_tmul, coeffMap_tmul]
      rfl) u

variable (H)

/-- Vault `clifford_coefficient_homomorphisms`, item 3 (values): `T ↦ j_*(U_ψ (T ⊗ 1) U_ψ⁻¹)`,
`𝒦_A(H ⊗ A) → 𝒦_{A'}(H ⊗ A')`, with `U_ψ ((ξ ⊗ a) ⊗ c) = ξ ⊗ ψ(a) c`. -/
def coeffCompacts : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝒦[A'](H ⊗ᴴ[A'] A') := (coeffTwisted ψ H).compacts

variable {H}

/-- The value formula: `(id ⊗ ψ)(T) (ξ ⊗ ψ(a)) = (id ⊗ ψ)(T (ξ ⊗ a))`, more generally
`(id ⊗ ψ)(T) ∘ (id ⊗ ψ) = (id ⊗ ψ) ∘ T` on `H ⊗ A`. -/
theorem coeffCompacts_apply (K : 𝒦[A](H ⊗ᴴ[A] A)) (u : H ⊗ᴴ[A] A) :
    (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) (coeffMap ψ H u) =
      coeffMap ψ H ((K : 𝓛[A](H ⊗ᴴ[A] A)) u) :=
  (coeffTwisted ψ H).compacts_apply K u

/-- On rank-one operators: `θ_{x,y} ↦ θ_{(id ⊗ ψ) x, (id ⊗ ψ) y}`. -/
theorem coeffCompacts_θ (x y : H ⊗ᴴ[A] A) :
    (coeffCompacts ψ H ⟨θ A x y, θ_mem_compacts x y⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      θ A' (coeffMap ψ H x) (coeffMap ψ H y) :=
  (coeffTwisted ψ H).compacts_θ x y

variable (H)

/-- Functoriality: `id ⊗ id = id`. -/
theorem coeffCompacts_id : coeffCompacts (GradedHom.id A) H = GradedHom.id _ :=
  (coeffTwisted (GradedHom.id A) H).compacts_id coeffMap_id

/-- Functoriality: `id ⊗ χψ = (id ⊗ χ)(id ⊗ ψ)`. -/
theorem coeffCompacts_comp :
    coeffCompacts (χ.comp ψ) H = (coeffCompacts χ H).comp (coeffCompacts ψ H) :=
  (coeffTwisted ψ H).compacts_comp (coeffTwisted χ H) (coeffTwisted (χ.comp ψ) H)
    (coeffMap_comp ψ χ)

variable {H}

/-- `(id ⊗ ψ)` commutes with conjugation by `U ⊗ 1` for even unitaries `U` of `H`. -/
theorem coeffCompacts_unitaryTensor (U : EvenUnitary ℂ H H) :
    (coeffCompacts ψ H).comp
        (InteriorTensor.unitaryTensor (scalarHom A A) U).toIsometry.embCompacts =
      (InteriorTensor.unitaryTensor (scalarHom A' A') U).toIsometry.embCompacts.comp
        (coeffCompacts ψ H) :=
  (coeffTwisted ψ H).compacts_embCompacts _ _ (coeffMap_unitaryTensor ψ U)

/-- `(id ⊗ ψ)(T (X ⊗ 1)) = (id ⊗ ψ)(T) (X ⊗ 1)`. -/
lemma coeffCompacts_mul_tensorOne (K : 𝒦[A](H ⊗ᴴ[A] A)) (X : 𝓛[ℂ](H)) :
    (coeffCompacts ψ H ⟨(K : 𝓛[A](H ⊗ᴴ[A] A)) * HilbTensor.tensorOne A H A X,
      ClosedStarIdeal.mul_mem_right K.2 _⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) * HilbTensor.tensorOne A' H A' X :=
  (coeffTwisted ψ H).compacts_mul_right K (coeffMap_tensorOne ψ X) fun u => by
    rw [← map_star, ← map_star]
    exact coeffMap_tensorOne ψ (star X) u

/-- `(id ⊗ ψ)((X ⊗ 1) T) = (X ⊗ 1) (id ⊗ ψ)(T)`. -/
lemma coeffCompacts_tensorOne_mul (K : 𝒦[A](H ⊗ᴴ[A] A)) (X : 𝓛[ℂ](H)) :
    (coeffCompacts ψ H ⟨HilbTensor.tensorOne A H A X * (K : 𝓛[A](H ⊗ᴴ[A] A)),
      ClosedStarIdeal.mul_mem_left _ K.2⟩ : 𝓛[A'](H ⊗ᴴ[A'] A')) =
      HilbTensor.tensorOne A' H A' X * (coeffCompacts ψ H K : 𝓛[A'](H ⊗ᴴ[A'] A')) :=
  (coeffTwisted ψ H).compacts_mul_left K (coeffMap_tensorOne ψ X) fun u => by
    rw [← map_star, ← map_star]
    exact coeffMap_tensorOne ψ (star X) u

end Coeff

/-! ### Twisted maps on `K ⊗ F` -/

section TensorLeft

variable {A A' A'' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [NonUnitalCStarAlgebra A''] [PartialOrder A''] [StarOrderedRing A''] [Grading A'']
variable {F F' F'' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A'ᵐᵒᵖ F'] [CStarModule A'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A' F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A''ᵐᵒᵖ F''] [CStarModule A''ᵐᵒᵖ F'']
  [CompleteSpace F''] [GradedHilbertModule A'' F'']
variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

namespace TwistedIsometry

variable {ψ : A →⋆ᵍ A'} {χ : A' →⋆ᵍ A''} (τ : TwistedIsometry F F' ψ)

/-- `ξ ⊗ x ↦ ξ ⊗ τ(x)` on the algebraic tensor product `K ⊗ F`. -/
def tensorLeftLinear : K ⊗[ℂ] F →ₗ[ℂ] K ⊗ᴴ[A'] F' :=
  TensorProduct.lift ((InteriorTensor.tmulₗ (scalarHom A' F')).compl₂ τ.toCLM.toLinearMap)

variable {K}

lemma tensorLeftLinear_tmul (ξ : K) (x : F) :
    τ.tensorLeftLinear K (ξ ⊗ₜ x) = HilbTensor.tmul A' ξ (τ x) := rfl

lemma tensorLeftLinear_hinner (z w : K ⊗[ℂ] F) :
    ⟪τ.tensorLeftLinear K z, τ.tensorLeftLinear K w⟫_[A'] =
      ψ (InteriorTensor.tinner (scalarHom A F) z w) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, hinner_add_left, hz, hz', InteriorTensor.tinner_add_left, map_add]
  | tmul ξ x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' =>
      rw [map_add, hinner_add_right, hw, hw', InteriorTensor.tinner_add_right, map_add]
    | tmul η y =>
      rw [tensorLeftLinear_tmul, tensorLeftLinear_tmul, HilbTensor.hinner_tmul_tmul,
        HilbTensor.tinner_tmul_tmul, map_smul, τ.hinner_map]

lemma tensorLeftLinear_gradingTensor (z : K ⊗[ℂ] F) :
    τ.tensorLeftLinear K (InteriorTensor.gradingTensor ℂ A z) =
      gradingOp (A := A') (τ.tensorLeftLinear K z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' =>
    rw [map_add, map_add, hz, hz', map_add]
    exact ((gradingOp (A := A') (E := K ⊗ᴴ[A'] F')).map_add _ _).symm
  | tmul ξ x =>
    rw [InteriorTensor.gradingTensor_tmul, tensorLeftLinear_tmul, tensorLeftLinear_tmul,
      HilbTensor.gradingOp_tmul]
    exact congrArg (HilbTensor.tmul A' _) (τ.map_gradingOp' x)

variable (K)

/-- The bounded map `K ⊗ F → K ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ τ(x)`. -/
def tensorLeftMap : K ⊗ᴴ[A] F →L[ℂ] K ⊗ᴴ[A'] F' :=
  InteriorTensor.twistedLift (scalarHom A F) ψ (τ.tensorLeftLinear K) τ.tensorLeftLinear_hinner

variable {K}

@[simp] lemma tensorLeftMap_tmul (ξ : K) (x : F) :
    τ.tensorLeftMap K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A' ξ (τ x) :=
  InteriorTensor.twistedLift_tmul _ _ _ _ ξ x

lemma tensorLeftMap_smul_op (u : K ⊗ᴴ[A] F) (a : A) :
    τ.tensorLeftMap K (u <• a) = τ.tensorLeftMap K u <• ψ a :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ.tensorLeftMap K (u <• a))
    (g := fun u => τ.tensorLeftMap K u <• ψ a)
    ((τ.tensorLeftMap K).continuous.comp (InteriorTensor.continuous_smul_op _ a))
    ((continuous_smul_op (ψ a)).comp (τ.tensorLeftMap K).continuous)
    (fun u v => by simp only [smul_op_add, map_add])
    (fun u v => by simp only [smul_op_add, map_add])
    (fun ξ x => by
      change τ.tensorLeftMap K (HilbTensor.tmul A ξ x <• a) =
        τ.tensorLeftMap K (HilbTensor.tmul A ξ x) <• ψ a
      rw [InteriorTensor.tmul_smul_op, tensorLeftMap_tmul, tensorLeftMap_tmul,
        InteriorTensor.tmul_smul_op, τ.map_smul_op]) u

variable (K)

/-- For a `ψ`-twisted map `τ : F → F'` and a graded Hilbert space `K`, the `ψ`-twisted map
`1 ⊗ τ : K ⊗ F → K ⊗ F'`, `ξ ⊗ x ↦ ξ ⊗ τ(x)`. -/
def tensorLeft : TwistedIsometry (K ⊗ᴴ[A] F) (K ⊗ᴴ[A'] F') ψ where
  toCLM := τ.tensorLeftMap K
  hinner_map' := InteriorTensor.hinner_twistedLift _ _ _ _
  map_gradingOp' := InteriorTensor.twistedLift_gradingOp _ _ _ _ τ.tensorLeftLinear_gradingTensor
  map_smul_op' := τ.tensorLeftMap_smul_op

variable {K}

@[simp] lemma tensorLeft_tmul (ξ : K) (x : F) :
    τ.tensorLeft K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A' ξ (τ x) :=
  τ.tensorLeftMap_tmul ξ x

/-- `(1 ⊗ τ)(X ⊗ 1) = (X ⊗ 1)(1 ⊗ τ)` for operators `X` on `K`. -/
lemma tensorLeft_tensorOne (X : 𝓛[ℂ](K)) (u : K ⊗ᴴ[A] F) :
    τ.tensorLeft K (HilbTensor.tensorOne A K F X u) =
      HilbTensor.tensorOne A' K F' X (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F)
    (f := fun u => τ.tensorLeft K (HilbTensor.tensorOne A K F X u))
    (g := fun u => HilbTensor.tensorOne A' K F' X (τ.tensorLeft K u))
    ((τ.tensorLeft K).continuous.comp (HilbTensor.tensorOne A K F X).continuous)
    ((HilbTensor.tensorOne A' K F' X).continuous.comp (τ.tensorLeft K).continuous)
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun u v => by simp only [Adjointable.map_add, map_add])
    (fun ξ x => by
      change τ.tensorLeft K (HilbTensor.tensorOne A K F X (HilbTensor.tmul A ξ x)) =
        HilbTensor.tensorOne A' K F' X (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [HilbTensor.tensorOne_tmul, tensorLeft_tmul, tensorLeft_tmul,
        HilbTensor.tensorOne_tmul]) u

/-- `(1 ⊗ τ)(U ⊗ 1) = (U ⊗ 1)(1 ⊗ τ)` for even unitaries `U` of `K`. -/
lemma tensorLeft_unitaryTensor (U : EvenUnitary ℂ K K) (u : K ⊗ᴴ[A] F) :
    τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U u) =
      InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F)
    (f := fun u => τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U u))
    (g := fun u => InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K u))
    ((τ.tensorLeft K).continuous.comp (EvenUnitary.continuous_coe _))
    ((EvenUnitary.continuous_coe _).comp (τ.tensorLeft K).continuous)
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun u v => by simp only [EvenUnitary.map_add, map_add])
    (fun ξ x => by
      change τ.tensorLeft K (InteriorTensor.unitaryTensor (scalarHom A F) U
          (HilbTensor.tmul A ξ x)) =
        InteriorTensor.unitaryTensor (scalarHom A' F') U (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [InteriorTensor.unitaryTensor_tmul, tensorLeft_tmul, tensorLeft_tmul,
        InteriorTensor.unitaryTensor_tmul]) u

/-- Functoriality: `1 ⊗ (τ' ∘ τ) = (1 ⊗ τ') ∘ (1 ⊗ τ)`. -/
lemma tensorLeft_comp (τ' : TwistedIsometry F' F'' χ) (τ'' : TwistedIsometry F F'' (χ.comp ψ))
    (h : ∀ x, τ'' x = τ' (τ x)) (u : K ⊗ᴴ[A] F) :
    τ''.tensorLeft K u = τ'.tensorLeft K (τ.tensorLeft K u) :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ''.tensorLeft K u)
    (g := fun u => τ'.tensorLeft K (τ.tensorLeft K u)) (τ''.tensorLeft K).continuous
    ((τ'.tensorLeft K).continuous.comp (τ.tensorLeft K).continuous) (map_add _)
    (fun u v => by simp only [map_add])
    (fun ξ x => by
      change τ''.tensorLeft K (HilbTensor.tmul A ξ x) =
        τ'.tensorLeft K (τ.tensorLeft K (HilbTensor.tmul A ξ x))
      rw [tensorLeft_tmul, tensorLeft_tmul, tensorLeft_tmul, h]) u

/-- Functoriality: `1 ⊗ id = id`. -/
lemma tensorLeft_id (τ : TwistedIsometry F F (GradedHom.id A)) (h : ∀ x, τ x = x)
    (u : K ⊗ᴴ[A] F) : τ.tensorLeft K u = u :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => τ.tensorLeft K u) (g := id)
    (τ.tensorLeft K).continuous continuous_id (map_add _) (fun _ _ => rfl)
    (fun ξ x => by
      change τ.tensorLeft K (HilbTensor.tmul A ξ x) = HilbTensor.tmul A ξ x
      rw [tensorLeft_tmul, h]) u

end TwistedIsometry

end TensorLeft

/-! ### Even unitaries as twisted maps -/

section Transport

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Aᵐᵒᵖ F'] [CStarModule Aᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule A F']

/-- An even unitary `W : F ≅ F'`, as a map twisted by `id_A`. -/
def unitaryTwisted (W : EvenUnitary A F F') : TwistedIsometry F F' (GradedHom.id A) where
  toCLM := ⟨W.toLinearMap, W.continuous_coe⟩
  hinner_map' x y := W.hinner_map x y
  map_gradingOp' x := W.map_gradingOp x
  map_smul_op' x a := W.map_smul_op x a

/-- `1 ⊗ W` (as a twisted map) is the unitary `moduleUnitary : K ⊗ F ≅ K ⊗ F'`. -/
lemma unitaryTwisted_tensorLeft (W : EvenUnitary A F F') {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K]
    [GradedHilbertModule ℂ K] (u : K ⊗ᴴ[A] F) :
    (unitaryTwisted W).tensorLeft K u = HilbTensor.moduleUnitary A K W u :=
  InteriorTensor.eq_of_tmul (scalarHom A F) (f := fun u => (unitaryTwisted W).tensorLeft K u)
    (g := fun u => HilbTensor.moduleUnitary A K W u) ((unitaryTwisted W).tensorLeft K).continuous
    (EvenUnitary.continuous_coe _) (map_add _) (EvenUnitary.map_add _)
    (fun ξ x => (TwistedIsometry.tensorLeft_tmul _ ξ x).trans
      (HilbTensor.moduleUnitary_tmul A W ξ x).symm) u

end Transport

/-! ### Naturality of `τ ↦ τ_*` -/

section TwistedGeneric

variable {A A' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
variable {E₁ E₁' E₂ E₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul Aᵐᵒᵖ E₁] [CStarModule Aᵐᵒᵖ E₁]
  [CompleteSpace E₁] [GradedHilbertModule A E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul Aᵐᵒᵖ E₂] [CStarModule Aᵐᵒᵖ E₂]
  [CompleteSpace E₂] [GradedHilbertModule A E₂]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [SMul A'ᵐᵒᵖ E₁'] [CStarModule A'ᵐᵒᵖ E₁']
  [CompleteSpace E₁'] [GradedHilbertModule A' E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [SMul A'ᵐᵒᵖ E₂'] [CStarModule A'ᵐᵒᵖ E₂']
  [CompleteSpace E₂'] [GradedHilbertModule A' E₂']

/-- Naturality of `τ ↦ τ_*` along even isometries: if `τ₂ W = W' τ₁` then
`τ₂_* ∘ W_* = W'_* ∘ τ₁_*`. -/
theorem twistedCompacts_comp_embCompacts {ψ : A →⋆ᵍ A'} (τ₁ : TwistedIsometry E₁ E₁' ψ)
    (τ₂ : TwistedIsometry E₂ E₂' ψ) (W : EvenIsometry A E₁ E₂) (W' : EvenIsometry A' E₁' E₂')
    (h : ∀ x, τ₂ (W x) = W' (τ₁ x)) :
    τ₂.compacts.comp W.embCompacts = W'.embCompacts.comp τ₁.compacts :=
  compacts_hom_ext fun x y => by
    have h1 : W.embCompacts ⟨θ A x y, θ_mem_compacts x y⟩ =
        ⟨θ A (W x) (W y), θ_mem_compacts _ _⟩ := Subtype.ext (EvenIsometry.embCompacts_θ W x y)
    have h2 : W'.embCompacts ⟨θ A' (τ₁ x) (τ₁ y), θ_mem_compacts _ _⟩ =
        ⟨θ A' (W' (τ₁ x)) (W' (τ₁ y)), θ_mem_compacts _ _⟩ :=
      Subtype.ext (EvenIsometry.embCompacts_θ W' _ _)
    rw [GradedHom.comp_apply, GradedHom.comp_apply, h1, TwistedIsometry.compacts_θ',
      TwistedIsometry.compacts_θ', h2, h, h]

/-- For an even unitary `W`, the twisted map `W` (over `id`) induces conjugation by `W`. -/
theorem unitaryTwisted_compacts (W : EvenUnitary A E₁ E₂) :
    (unitaryTwisted W).compacts = W.toIsometry.embCompacts :=
  compacts_hom_ext fun x y => by
    rw [TwistedIsometry.compacts_θ']
    exact (Subtype.ext (EvenIsometry.embCompacts_θ W.toIsometry x y)).symm

end TwistedGeneric

end IndexTheory.HilbertModules

end
