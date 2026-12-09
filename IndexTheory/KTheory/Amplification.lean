/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.AsymptoticAlgebra
public import IndexTheory.HilbertModules.HilbertSpaceTensor

@[expose] public section

/-!
# Compact-operator amplification and compact parameters

Vault: `statements/compact_operator_amplification.md`.

**Status.** All statements are proved. `ampSusp_comp_leftComm` uses the signed regrouping
`MaxGradedTensor.leftComm` (its formula `leftComm_tmul`); the construction of `d_H` itself
(`exists_ampSusp`) does not use nested-product isomorphisms.

Throughout, `H` is a separable graded Hilbert space (a graded Hilbert `ℂ`-module in `Type`),
`A, B` are graded C⋆-algebras in `Type u` and `F` is a graded Hilbert `B`-module in `Type u`.
All tensor products `⊗̂` are `MaxGradedTensor`.

## Contents

* `ampJ H A : 𝒦(H) ⊗̂ A ≅ 𝒦_A(H ⊗ A)`, `k ⊗̂ a ↦ k ⊗̂ L_a` (vault `J_H^A`), and
  `ampQ H F : 𝒦(H) ⊗̂ 𝒦_B(F) → 𝒦_B(H ⊗ F)`, `k ⊗̂ T ↦ k ⊗̂ T` (vault `Q_H^F`). Both are universal
  product maps (`MaxGradedTensor.lift`) corestricted to the compact operators.
* `amp ρ H : 𝒦_A(H ⊗ A) → 𝔄 𝒦_B(H ⊗ F)` for an unsuspended asymptotic morphism
  `ρ : A → 𝔄 𝒦_B(F)` (vault `ρ_H`), and `ampSusp d H : 𝒮 ⊗̂ 𝒦_A(H ⊗ A) → 𝔄 𝒦_B(H ⊗ F)` for a
  suspended one `d : 𝒮 ⊗̂ A → 𝔄 𝒦_B(F)` (vault `d_H`).
* Naturality in `H` for even isometries (`amp_naturality`, `ampSusp_naturality`).

## Design

* **No representatives.** The vault characterizes `ρ_H` by
  `ρ_H(J(k ⊗̂ a)) = [t ↦ k ⊗̂ R_a(t)]` for any representative `R_a` of `ρ(a)`. Here the right
  hand side is written with homomorphisms only: in `𝔄 𝓛_B(H ⊗ F)` it is the product
  `ampLeft(k) · ampRight(ρ a)` of `ampLeft(k) = [t ↦ k ⊗ 1]` and `ampRight[R] = [t ↦ 1 ⊗̂ R(t)]`.
  The two maps graded-commute, so they define `ampAux ρ H : 𝒦(H) ⊗̂ A → 𝔄 𝓛_B(H ⊗ F)` by the
  universal property, and `amp ρ H` is characterized by `ι ∘ ρ_H ∘ J = ampAux ρ H` with
  `ι = ampIncl : 𝔄 𝒦_B(H ⊗ F) → 𝔄 𝓛_B(H ⊗ F)` (injective).
* **The Koszul sign of `d_H`.** The vault formula
  `d_H(f ⊗̂ J(k ⊗̂ a)) = (-1)^{∂f ∂k} [t ↦ k ⊗̂ R_{f,a}(t)]` is stated for all `f, k, a` as
  `ampLeft(k₀) · ampRight(d(f ⊗̂ a)) + ampLeft(k₁) · ampRight(d(ε f ⊗̂ a))` with `k₀, k₁` the even
  and odd parts of `k` (`ampSusp_tmul_J`). This involves no nested tensor product. The equivalent
  form through the signed regrouping `G_{𝒦(H), 𝒮, A}` is `ampSusp_comp_leftComm`; it uses the
  nested product `𝒦(H) ⊗̂ (𝒮 ⊗̂ A)`.
* **Sums.** The orthogonal-sum identities of the vault follow from isometry naturality applied to
  the two summand inclusions and additivity, so they are not stated separately.
-/

open scoped ComplexOrder BoundedContinuousFunction

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

universe u

variable (H H' : Type)
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul ℂᵐᵒᵖ H] [CStarModule ℂᵐᵒᵖ H] [CompleteSpace H]
  [GradedHilbertModule ℂ H] [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℂ H'] [SMul ℂᵐᵒᵖ H'] [CStarModule ℂᵐᵒᵖ H']
  [CompleteSpace H'] [GradedHilbertModule ℂ H'] [TopologicalSpace.SeparableSpace H']
variable (A B : Type u)
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
variable (F : Type u)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]

/-! ### General helper lemmas -/

section Helpers

variable {A₁ A₂ D D' : Type*} [NonUnitalCStarAlgebra A₁] [Grading A₁] [NonUnitalCStarAlgebra A₂]
  [Grading A₂] [NonUnitalCStarAlgebra D] [Grading D] [NonUnitalCStarAlgebra D'] [Grading D']

lemma gradedHom_map_evenPart (f : A₁ →⋆ᵍ D) (a : A₁) :
    f (Grading.evenPart a) = Grading.evenPart (f a) := by
  simp only [Grading.evenPart, map_smul, map_add, GradedHom.map_grading]

lemma gradedHom_map_oddPart (f : A₁ →⋆ᵍ D) (a : A₁) :
    f (Grading.oddPart a) = Grading.oddPart (f a) := by
  simp only [Grading.oddPart, map_smul, map_sub, GradedHom.map_grading]

/-- The inverse of a bijective graded ⋆-homomorphism. -/
def gradedHomInverse (f : A₁ →⋆ᵍ D) (hf : Function.Bijective f) : D →⋆ᵍ A₁ where
  toFun := (Equiv.ofBijective f hf).symm
  map_smul' c x := hf.1 (by
    rw [Equiv.ofBijective_apply_symm_apply f hf, map_smul,
      Equiv.ofBijective_apply_symm_apply f hf]; rfl)
  map_zero' := hf.1 (by rw [Equiv.ofBijective_apply_symm_apply f hf, map_zero])
  map_add' x y := hf.1 (by
    rw [Equiv.ofBijective_apply_symm_apply f hf, map_add,
      Equiv.ofBijective_apply_symm_apply f hf, Equiv.ofBijective_apply_symm_apply f hf])
  map_mul' x y := hf.1 (by
    rw [Equiv.ofBijective_apply_symm_apply f hf, map_mul,
      Equiv.ofBijective_apply_symm_apply f hf, Equiv.ofBijective_apply_symm_apply f hf])
  map_star' x := hf.1 (by
    rw [Equiv.ofBijective_apply_symm_apply f hf, map_star,
      Equiv.ofBijective_apply_symm_apply f hf])
  map_grading' x := hf.1 (by
    rw [Equiv.ofBijective_apply_symm_apply f hf, GradedHom.map_grading,
      Equiv.ofBijective_apply_symm_apply f hf])

lemma apply_gradedHomInverse (f : A₁ →⋆ᵍ D) (hf : Function.Bijective f) (x : D) :
    f (gradedHomInverse f hf x) = x := Equiv.ofBijective_apply_symm_apply f hf x

lemma gradedHomInverse_apply (f : A₁ →⋆ᵍ D) (hf : Function.Bijective f) (a : A₁) :
    gradedHomInverse f hf (f a) = a := Equiv.ofBijective_symm_apply_apply f hf a

/-- Graded commutation from the Koszul rule `ψ(b) φ(a) = φ(a) ψ(b₀) + φ(ε(a)) ψ(b₁)`. -/
lemma gradedCommute_of_mul_comm' {φ : A₁ →⋆ᵍ D} {ψ : A₂ →⋆ᵍ D}
    (h : ∀ a b, ψ b * φ a =
      φ a * ψ (Grading.evenPart b) + φ (grading a) * ψ (Grading.oddPart b)) :
    GradedHom.GradedCommute φ ψ where
  even_left a b ha := by
    rw [h a b, ha.grading_eq, ← mul_add, ← map_add, Grading.evenPart_add_oddPart]
  even_right a b hb := by
    rw [h a b, Grading.evenPart_of_isEven hb, Grading.oddPart_of_isEven hb, map_zero, mul_zero,
      add_zero]
  odd_odd a b ha hb := by
    rw [h a b, Grading.evenPart_of_isOdd hb, Grading.oddPart_of_isOdd hb, map_zero, mul_zero,
      zero_add, ha.grading_eq, map_neg, neg_mul]

lemma asymp_const_eq_mk (d : D) : AsymptoticAlgebra.const D d =
    AsymptoticAlgebra.mk D (BoundedContinuousFunction.const Ray d) :=
  (congrArg (AsymptoticAlgebra.mk D) (BoundedContinuousFunction.ext fun _ => rfl) :
    AsymptoticAlgebra.mk D (BoundedPath.ofHomFamily (fun _ => GradedHom.id D)
      (fun _ => continuous_const) d) = _)

lemma asymp_map_const (ρ : D →⋆ᵍ D') (d : D) :
    AsymptoticAlgebra.map ρ (AsymptoticAlgebra.const D d) = AsymptoticAlgebra.const D' (ρ d) := by
  rw [asymp_const_eq_mk, asymp_const_eq_mk, AsymptoticAlgebra.map_mk]
  exact congrArg _ (BoundedContinuousFunction.ext fun _ => rfl)

/-- If `φ` and `ψ` graded-commute, so do `[t ↦ φ(a)]` and `[R] ↦ [t ↦ ψ(R(t))]`. -/
theorem gradedCommute_const_map (φ : A₁ →⋆ᵍ D) (ψ : A₂ →⋆ᵍ D)
    (h : GradedHom.GradedCommute φ ψ) :
    GradedHom.GradedCommute ((AsymptoticAlgebra.const D).comp φ) (AsymptoticAlgebra.map ψ) :=
  gradedCommute_of_mul_comm' fun a x => by
    obtain ⟨R, rfl⟩ := AsymptoticAlgebra.mk_surjective x
    rw [← gradedHom_map_evenPart, ← gradedHom_map_oddPart]
    simp only [GradedHom.comp_apply, asymp_const_eq_mk, AsymptoticAlgebra.map_mk, ← map_mul,
      ← map_add]
    refine congrArg _ (BoundedContinuousFunction.ext fun t => ?_)
    exact h.mul_comm' a (R t)

/-- `b ↦ a ⊗̂ b` as a continuous linear map. -/
def ampTmulRight (a : A₁) : A₂ →L[ℂ] MaxGradedTensor A₁ A₂ :=
  LinearMap.mkContinuous
    { toFun := fun b => MaxGradedTensor.tmul a b
      map_add' := MaxGradedTensor.tmul_add a
      map_smul' := fun c b => MaxGradedTensor.tmul_smul c a b }
    ‖a‖ fun b => MaxGradedTensor.norm_tmul_le a b

@[simp] lemma ampTmulRight_apply (a : A₁) (b : A₂) :
    ampTmulRight a b = MaxGradedTensor.tmul a b := rfl

/-- `a ↦ a ⊗̂ b` as a continuous linear map. -/
def ampTmulLeft (b : A₂) : A₁ →L[ℂ] MaxGradedTensor A₁ A₂ :=
  LinearMap.mkContinuous
    { toFun := fun a => MaxGradedTensor.tmul a b
      map_add' := fun a a' => MaxGradedTensor.add_tmul a a' b
      map_smul' := fun c a => MaxGradedTensor.smul_tmul c a b }
    ‖b‖ fun a => (MaxGradedTensor.norm_tmul_le a b).trans (mul_comm _ _).le

@[simp] lemma ampTmulLeft_apply (b : A₂) (a : A₁) :
    ampTmulLeft b a = MaxGradedTensor.tmul a b := rfl

/-- A graded ⋆-homomorphism as a continuous linear map. -/
def gradedHomCLM (f : A₁ →⋆ᵍ D) : A₁ →L[ℂ] D :=
  ⟨⟨⟨f, map_add f⟩, map_smul f⟩, f.continuous⟩

@[simp] lemma gradedHomCLM_apply (f : A₁ →⋆ᵍ D) (a : A₁) : gradedHomCLM f a = f a := rfl

/-- Continuous linear maps out of `A₁ ⊗̂ A₂` are determined by their values on elementary
tensors. -/
lemma clm_ext_tmul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f g : MaxGradedTensor A₁ A₂ →L[ℂ] G}
    (h : ∀ a b, f (MaxGradedTensor.tmul a b) = g (MaxGradedTensor.tmul a b)) : f = g :=
  ContinuousLinearMap.ext_on MaxGradedTensor.dense_span_tmul (by
    rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

end Helpers

/-! ### Multipliers of `A₁ ⊗̂ A₂` and graded commutation with a product map -/

section Multipliers

open MaxGradedTensor

variable {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [Grading A₁] [NonUnitalCStarAlgebra A₂]
  [Grading A₂]

/-- `(a ⊗̂ 1) z ∈ A₁ ⊗̂ A₂` for `z ∈ A₁ ⊗̂ A₂`. -/
lemma amp_left_mul_mem (a : A₁) (z : MaxGradedTensor A₁ A₂) :
    left A₁ A₂ a * (z : Amb A₁ A₂) ∈ subalgebra A₁ A₂ := by
  refine dense_span_tmul.induction
    (P := fun z : MaxGradedTensor A₁ A₂ => left A₁ A₂ a * (z : Amb A₁ A₂) ∈ subalgebra A₁ A₂)
    (fun y hy => ?_) (isClosed_subalgebra.preimage (continuous_const.mul continuous_subtype_val)) z
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a', b'⟩, rfl⟩ := hy
    change left A₁ A₂ a * (left A₁ A₂ a' * right A₁ A₂ b') ∈ subalgebra A₁ A₂
    rw [← mul_assoc, ← map_mul]
    exact tmul_mem _ _
  | zero =>
    change left A₁ A₂ a * 0 ∈ subalgebra A₁ A₂
    rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz =>
    change left A₁ A₂ a * ((y : Amb A₁ A₂) + z) ∈ subalgebra A₁ A₂
    rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change left A₁ A₂ a * (c • (y : Amb A₁ A₂)) ∈ subalgebra A₁ A₂
    rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy

/-- `(1 ⊗̂ b) z ∈ A₁ ⊗̂ A₂` for `z ∈ A₁ ⊗̂ A₂`. -/
lemma amp_right_mul_mem (b : A₂) (z : MaxGradedTensor A₁ A₂) :
    right A₁ A₂ b * (z : Amb A₁ A₂) ∈ subalgebra A₁ A₂ := by
  refine dense_span_tmul.induction
    (P := fun z : MaxGradedTensor A₁ A₂ => right A₁ A₂ b * (z : Amb A₁ A₂) ∈ subalgebra A₁ A₂)
    (fun y hy => ?_) (isClosed_subalgebra.preimage (continuous_const.mul continuous_subtype_val)) z
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a', b'⟩, rfl⟩ := hy
    change right A₁ A₂ b * (left A₁ A₂ a' * right A₁ A₂ b') ∈ subalgebra A₁ A₂
    rw [← mul_assoc, gradedCommute_left_right.mul_comm' a' b, add_mul, mul_assoc, mul_assoc,
      ← map_mul, ← map_mul]
    exact add_mem (tmul_mem _ _) (tmul_mem _ _)
  | zero =>
    change right A₁ A₂ b * 0 ∈ subalgebra A₁ A₂
    rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz =>
    change right A₁ A₂ b * ((y : Amb A₁ A₂) + z) ∈ subalgebra A₁ A₂
    rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy =>
    change right A₁ A₂ b * (c • (y : Amb A₁ A₂)) ∈ subalgebra A₁ A₂
    rw [mul_smul_comm]; exact SMulMemClass.smul_mem c hy

variable [PartialOrder (MaxGradedTensor A₁ A₂)] [StarOrderedRing (MaxGradedTensor A₁ A₂)]

/-- Left multiplication by `a ⊗̂ 1` as an adjointable operator on the Hilbert module
`A₁ ⊗̂ A₂` over itself. -/
def ampMulLeftOp (a : A₁) : 𝓛[MaxGradedTensor A₁ A₂](MaxGradedTensor A₁ A₂) :=
  ⟨fun z => ⟨left A₁ A₂ a * z, amp_left_mul_mem a z⟩,
    fun w => ⟨left A₁ A₂ (star a) * w, amp_left_mul_mem (star a) w⟩, fun z w => Subtype.ext (by
      change star (left A₁ A₂ a * (z : Amb A₁ A₂)) * (w : Amb A₁ A₂) =
        star (z : Amb A₁ A₂) * (left A₁ A₂ (star a) * w)
      rw [star_mul, map_star, mul_assoc])⟩

/-- Left multiplication by `1 ⊗̂ b` as an adjointable operator on the Hilbert module
`A₁ ⊗̂ A₂` over itself. -/
def ampMulRightOp (b : A₂) : 𝓛[MaxGradedTensor A₁ A₂](MaxGradedTensor A₁ A₂) :=
  ⟨fun z => ⟨right A₁ A₂ b * z, amp_right_mul_mem b z⟩,
    fun w => ⟨right A₁ A₂ (star b) * w, amp_right_mul_mem (star b) w⟩, fun z w => Subtype.ext (by
      change star (right A₁ A₂ b * (z : Amb A₁ A₂)) * (w : Amb A₁ A₂) =
        star (z : Amb A₁ A₂) * (right A₁ A₂ (star b) * w)
      rw [star_mul, map_star, mul_assoc])⟩

variable (A₁ A₂) in
/-- `a ↦ (a ⊗̂ 1) ·`, a graded ⋆-homomorphism `A₁ → 𝓛(A₁ ⊗̂ A₂)`. -/
def ampMulLeft : A₁ →⋆ᵍ 𝓛[MaxGradedTensor A₁ A₂](MaxGradedTensor A₁ A₂) where
  toFun := ampMulLeftOp
  map_smul' c a := Adjointable.ext fun z => Subtype.ext (by
    change left A₁ A₂ (c • a) * (z : Amb A₁ A₂) = c • (left A₁ A₂ a * (z : Amb A₁ A₂))
    rw [map_smul, smul_mul_assoc])
  map_zero' := Adjointable.ext fun z => Subtype.ext (by
    change left A₁ A₂ 0 * (z : Amb A₁ A₂) = 0
    rw [map_zero, zero_mul])
  map_add' a a' := Adjointable.ext fun z => Subtype.ext (by
    change left A₁ A₂ (a + a') * (z : Amb A₁ A₂) =
      left A₁ A₂ a * (z : Amb A₁ A₂) + left A₁ A₂ a' * (z : Amb A₁ A₂)
    rw [map_add, add_mul])
  map_mul' a a' := Adjointable.ext fun z => Subtype.ext (by
    change left A₁ A₂ (a * a') * (z : Amb A₁ A₂) =
      left A₁ A₂ a * (left A₁ A₂ a' * (z : Amb A₁ A₂))
    rw [map_mul, mul_assoc])
  map_star' a := Adjointable.ext fun z => rfl
  map_grading' a := Adjointable.ext fun z => Subtype.ext (by
    change left A₁ A₂ (grading a) * (z : Amb A₁ A₂) =
      grading (left A₁ A₂ a * grading (z : Amb A₁ A₂))
    rw [map_mul, Grading.grading_grading, GradedHom.map_grading])

variable (A₁ A₂) in
/-- `b ↦ (1 ⊗̂ b) ·`, a graded ⋆-homomorphism `A₂ → 𝓛(A₁ ⊗̂ A₂)`. -/
def ampMulRight : A₂ →⋆ᵍ 𝓛[MaxGradedTensor A₁ A₂](MaxGradedTensor A₁ A₂) where
  toFun := ampMulRightOp
  map_smul' c a := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ (c • a) * (z : Amb A₁ A₂) = c • (right A₁ A₂ a * (z : Amb A₁ A₂))
    rw [map_smul, smul_mul_assoc])
  map_zero' := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ 0 * (z : Amb A₁ A₂) = 0
    rw [map_zero, zero_mul])
  map_add' a a' := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ (a + a') * (z : Amb A₁ A₂) =
      right A₁ A₂ a * (z : Amb A₁ A₂) + right A₁ A₂ a' * (z : Amb A₁ A₂)
    rw [map_add, add_mul])
  map_mul' a a' := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ (a * a') * (z : Amb A₁ A₂) =
      right A₁ A₂ a * (right A₁ A₂ a' * (z : Amb A₁ A₂))
    rw [map_mul, mul_assoc])
  map_star' a := Adjointable.ext fun z => rfl
  map_grading' a := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ (grading a) * (z : Amb A₁ A₂) =
      grading (right A₁ A₂ a * grading (z : Amb A₁ A₂))
    rw [map_mul, Grading.grading_grading, GradedHom.map_grading])

/-- `(a ⊗̂ 1)(1 ⊗̂ b) = L_{a ⊗̂ b}` on `A₁ ⊗̂ A₂`. -/
lemma ampMulLeft_mul_ampMulRight (a : A₁) (b : A₂) :
    ampMulLeft A₁ A₂ a * ampMulRight A₁ A₂ b = leftMul (tmul a b) :=
  Adjointable.ext fun _ => Subtype.ext (mul_assoc _ _ _).symm

lemma gradedCommute_ampMulLeft_ampMulRight :
    GradedHom.GradedCommute (ampMulLeft A₁ A₂) (ampMulRight A₁ A₂) where
  even_left a b ha := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ b * (left A₁ A₂ a * (z : Amb A₁ A₂)) =
      left A₁ A₂ a * (right A₁ A₂ b * (z : Amb A₁ A₂))
    rw [← mul_assoc, ← mul_assoc, gradedCommute_left_right.even_left a b ha])
  even_right a b hb := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ b * (left A₁ A₂ a * (z : Amb A₁ A₂)) =
      left A₁ A₂ a * (right A₁ A₂ b * (z : Amb A₁ A₂))
    rw [← mul_assoc, ← mul_assoc, gradedCommute_left_right.even_right a b hb])
  odd_odd a b ha hb := Adjointable.ext fun z => Subtype.ext (by
    change right A₁ A₂ b * (left A₁ A₂ a * (z : Amb A₁ A₂)) =
      -(left A₁ A₂ a * (right A₁ A₂ b * (z : Amb A₁ A₂)))
    rw [← mul_assoc, ← mul_assoc, gradedCommute_left_right.odd_odd a b ha hb, neg_mul])

end Multipliers

section CommuteLift

variable {W C₀ D : Type*} [NonUnitalCStarAlgebra W] [Grading W] [NonUnitalCStarAlgebra C₀]
  [Grading C₀] [NonUnitalCStarAlgebra D] [Grading D]

/-- `ψ(w)` and `ψ(ε(w))` graded-commute with the image of `φ`. -/
def KoszulComm (φ : C₀ →⋆ᵍ D) (ψ : W →⋆ᵍ D) (w : W) : Prop :=
  (∀ c, IsEven c → ψ w * φ c = φ c * ψ w) ∧
    (∀ c, IsOdd c → ψ w * φ c = φ c * ψ (grading w)) ∧
      (∀ c, IsOdd c → ψ (grading w) * φ c = φ c * ψ w)

variable {φ : C₀ →⋆ᵍ D} {ψ : W →⋆ᵍ D}

lemma KoszulComm.add {x y : W} (hx : KoszulComm φ ψ x) (hy : KoszulComm φ ψ y) :
    KoszulComm φ ψ (x + y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [map_add, add_mul, mul_add, hx1 c hc, hy1 c hc]
  · rw [map_add, map_add, map_add, add_mul, mul_add, hx2 c hc, hy2 c hc]
  · rw [map_add, map_add, map_add, add_mul, mul_add, hx3 c hc, hy3 c hc]

lemma KoszulComm.zero : KoszulComm φ ψ (0 : W) := by
  refine ⟨fun c _ => ?_, fun c _ => ?_, fun c _ => ?_⟩ <;>
    simp only [map_zero, zero_mul, mul_zero]

lemma KoszulComm.mul {x y : W} (hx : KoszulComm φ ψ x) (hy : KoszulComm φ ψ y) :
    KoszulComm φ ψ (x * y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [map_mul, mul_assoc, hy1 c hc, ← mul_assoc, hx1 c hc, mul_assoc]
  · rw [map_mul, map_mul, map_mul, mul_assoc, hy2 c hc, ← mul_assoc, hx2 c hc, mul_assoc]
  · rw [map_mul, map_mul, map_mul, mul_assoc, hy3 c hc, ← mul_assoc, hx3 c hc, mul_assoc]

lemma KoszulComm.smul (r : ℂ) {x : W} (hx : KoszulComm φ ψ x) : KoszulComm φ ψ (r • x) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, hx1 c hc]
  · rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, hx2 c hc]
  · rw [map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, hx3 c hc]

lemma KoszulComm.star {x : W} (hx : KoszulComm φ ψ x) : KoszulComm φ ψ (star x) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have h := congrArg Star.star (hx1 (Star.star c) hc.star)
    rw [star_mul, star_mul, ← map_star, ← map_star, star_star] at h
    exact h.symm
  · have h := congrArg Star.star (hx3 (Star.star c) hc.star)
    rw [star_mul, star_mul, ← map_star, ← map_star, ← map_star, star_star] at h
    rw [map_star]
    exact h.symm
  · have h := congrArg Star.star (hx2 (Star.star c) hc.star)
    rw [star_mul, star_mul, ← map_star, ← map_star, ← map_star, star_star] at h
    rw [map_star]
    exact h.symm

lemma isClosed_setOf_koszulComm (φ : C₀ →⋆ᵍ D) (ψ : W →⋆ᵍ D) :
    IsClosed {w : W | KoszulComm φ ψ w} := by
  have hcψ : Continuous ψ := ψ.continuous
  have hcg : Continuous fun w : W => ψ (grading w) := hcψ.comp continuous_grading
  have e : {w : W | KoszulComm φ ψ w} =
      (⋂ c, ⋂ (_ : IsEven c), {w | ψ w * φ c = φ c * ψ w}) ∩
      ((⋂ c, ⋂ (_ : IsOdd c), {w | ψ w * φ c = φ c * ψ (grading w)}) ∩
        (⋂ c, ⋂ (_ : IsOdd c), {w | ψ (grading w) * φ c = φ c * ψ w})) := by
    ext w; simp only [KoszulComm, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (isClosed_iInter fun c => isClosed_iInter fun _ => ?_).inter
    ((isClosed_iInter fun c => isClosed_iInter fun _ => ?_).inter
      (isClosed_iInter fun c => isClosed_iInter fun _ => ?_))
  · exact isClosed_eq (hcψ.mul continuous_const) (continuous_const.mul hcψ)
  · exact isClosed_eq (hcψ.mul continuous_const) (continuous_const.mul hcg)
  · exact isClosed_eq (hcg.mul continuous_const) (continuous_const.mul hcψ)

lemma gradedCommute_of_koszulComm (h : ∀ w, KoszulComm φ ψ w) : GradedHom.GradedCommute φ ψ where
  even_left c w hc := (h w).1 c hc
  even_right c w hw := by
    induction c using Grading.induction_parity with
    | heven c hc => exact (h w).1 c hc
    | hodd c hc => rw [(h w).2.1 c hc, hw.grading_eq]
    | hadd c c' hc hc' => rw [map_add, mul_add, add_mul, hc, hc']
  odd_odd c w hc hw := by rw [(h w).2.1 c hc, hw.grading_eq, map_neg, mul_neg]

variable {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [Grading A₁] [NonUnitalCStarAlgebra A₂]
  [Grading A₂]

lemma koszulComm_lift_tmul (φ : C₀ →⋆ᵍ D) (α : A₁ →⋆ᵍ D) (β : A₂ →⋆ᵍ D)
    (hαβ : GradedHom.GradedCommute α β) (h1 : GradedHom.GradedCommute φ α)
    (h2 : GradedHom.GradedCommute φ β) (a : A₁) (b : A₂) :
    KoszulComm φ (MaxGradedTensor.lift α β hαβ) (MaxGradedTensor.tmul a b) := by
  have hodd : ∀ (a : A₁) (b : A₂) (c : C₀), IsOdd c →
      MaxGradedTensor.lift α β hαβ (MaxGradedTensor.tmul a b) * φ c =
        φ c * MaxGradedTensor.lift α β hαβ (MaxGradedTensor.tmul (grading a) (grading b)) :=
    fun a b c hc => by
      rw [MaxGradedTensor.lift_tmul, MaxGradedTensor.lift_tmul, mul_assoc, h2.odd_left hc b,
        ← mul_assoc, h1.odd_left hc a, mul_assoc]
  have hg : grading (MaxGradedTensor.tmul a b) =
      MaxGradedTensor.tmul (grading a) (grading b) := MaxGradedTensor.grading_tmul a b
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [MaxGradedTensor.lift_tmul, mul_assoc, h2.even_left c b hc, ← mul_assoc,
      h1.even_left c a hc, mul_assoc]
  · exact (hodd a b c hc).trans (congrArg (fun w => φ c * MaxGradedTensor.lift α β hαβ w) hg.symm)
  · have h := hodd (grading a) (grading b) c hc
    rw [Grading.grading_grading, Grading.grading_grading] at h
    exact (congrArg (fun w => MaxGradedTensor.lift α β hαβ w * φ c) hg).trans h

/-- If `φ` graded-commutes with `α` and with `β`, then it graded-commutes with the product map
`m_{α,β}`. -/
theorem gradedCommute_lift_right (φ : C₀ →⋆ᵍ D) (α : A₁ →⋆ᵍ D) (β : A₂ →⋆ᵍ D)
    (hαβ : GradedHom.GradedCommute α β) (h1 : GradedHom.GradedCommute φ α)
    (h2 : GradedHom.GradedCommute φ β) :
    GradedHom.GradedCommute φ (MaxGradedTensor.lift α β hαβ) :=
  gradedCommute_of_koszulComm fun w =>
    MaxGradedTensor.induction_on (P := KoszulComm φ (MaxGradedTensor.lift α β hαβ))
      (isClosed_setOf_koszulComm φ _) (koszulComm_lift_tmul φ α β hαβ h1 h2)
      (fun _ _ hx hy => hx.add hy) KoszulComm.zero (fun _ _ hx hy => hx.mul hy)
      (fun r _ hx => hx.smul r) (fun _ hx => hx.star) w

end CommuteLift

/-! ### Compact matrices: `J` and `Q` -/

/-- `k ⊗̂ a ↦ (k ⊗ 1)(1 ⊗̂ L_a)` with values in `𝓛_A(H ⊗ A)`. -/
def ampJAux : MaxGradedTensor 𝒦[ℂ](H) A →⋆ᵍ 𝓛[A](H ⊗ᴴ[A] A) :=
  MaxGradedTensor.lift ((HilbTensor.tensorOne A H A).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor A H A).comp leftMulHom)
    ((HilbTensor.gradedCommute_tensorOne_oneTensor A H A).comp _ _)

theorem ampJAux_mem (z : MaxGradedTensor 𝒦[ℂ](H) A) : ampJAux H A z ∈ 𝒦[A](H ⊗ᴴ[A] A) :=
  MaxGradedTensor.lift_mem ((HilbTensor.tensorOne A H A).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor A H A).comp leftMulHom) _ (𝒦[A](H ⊗ᴴ[A] A)).toNonUnitalStarSubalgebra
    (𝒦[A](H ⊗ᴴ[A] A)).isClosed
    (fun k a => HilbTensor.tensorOne_mul_oneTensor_mem_compacts A (H := H) (F := A)
      (X := (k : 𝓛[ℂ](H))) k.2 (T := leftMul a) (leftMul_mem_compacts a)) z

/-- Vault `J_H^A : 𝒦(H) ⊗̂ A → 𝒦_A(H ⊗ A)`, `J(k ⊗̂ a) = k ⊗̂ L_a`
(vault `compact_operator_amplification`, part 1). -/
def ampJ : MaxGradedTensor 𝒦[ℂ](H) A →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A) :=
  (𝒦[A](H ⊗ᴴ[A] A)).codRestrict (ampJAux H A) (ampJAux_mem H A)

lemma coe_ampJ_tmul (k : 𝒦[ℂ](H)) (a : A) :
    (ampJ H A (MaxGradedTensor.tmul k a) : 𝓛[A](H ⊗ᴴ[A] A)) =
      HilbTensor.tensorOne A H A (k : 𝓛[ℂ](H)) * HilbTensor.oneTensor A H A (leftMul a) := by
  exact MaxGradedTensor.lift_tmul ((HilbTensor.tensorOne A H A).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor A H A).comp leftMulHom) _ k a

/-! ### `J` is an isomorphism: preliminaries -/

section RankOne

open scoped RightActions

variable {A₀ : Type*} [NonUnitalCStarAlgebra A₀] [PartialOrder A₀] [StarOrderedRing A₀]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A₀ᵐᵒᵖ E]
  [CStarModule A₀ᵐᵒᵖ E] [CompleteSpace E]

lemma θ_add_left (x x' y : E) : θ A₀ (x + x') y = θ A₀ x y + θ A₀ x' y := by
  ext z; simp [smul_op_add]

lemma θ_add_right (x y y' : E) : θ A₀ x (y + y') = θ A₀ x y + θ A₀ x y' := by
  ext z
  simp only [θ_apply, Adjointable.add_apply, hinner_add_left]
  exact smul_op_add_right x _ _

lemma θ_neg_right (x y : E) : θ A₀ x (-y) = -θ A₀ x y := by
  rw [eq_neg_iff_add_eq_zero, ← θ_add_right, neg_add_cancel]
  ext z
  simp only [θ_apply, hinner_zero_left, smul_op_zero_right, Adjointable.zero_apply]

lemma θ_neg_left (x y : E) : θ A₀ (-x) y = -θ A₀ x y := by
  ext z
  simp only [θ_apply, Adjointable.neg_apply, neg_smul_op]

lemma smul_op_complex {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul ℂᵐᵒᵖ E']
    [CStarModule ℂᵐᵒᵖ E'] (x : E') (c : ℂ) : x <• c = c • x :=
  hinner_ext (A := ℂ) fun z => by
    rw [hinner_smul_op_right, hinner_smul_right, smul_eq_mul, mul_comm]

/-- `x ↦ θ_{x,y}` as a linear map. -/
def θLeftₗ (y : E) : E →ₗ[ℂ] 𝓛[A₀](E) where
  toFun x := θ A₀ x y
  map_add' x x' := θ_add_left x x' y
  map_smul' c x := by ext z; simp [smul_op_smul_complex]

lemma continuous_θLeftₗ (y : E) : Continuous (θLeftₗ (A₀ := A₀) y) :=
  AddMonoidHomClass.continuous_of_bound (θLeftₗ (A₀ := A₀) y) ‖y‖ fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖x <• ⟪y, z⟫_[A₀]‖ ≤ ‖y‖ * ‖x‖ * ‖z‖
    calc ‖x <• ⟪y, z⟫_[A₀]‖ ≤ ‖x‖ * ‖⟪y, z⟫_[A₀]‖ := norm_smul_op_le _ _
      _ ≤ ‖x‖ * (‖y‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (Adjointable.norm_hinner_le _ _) (norm_nonneg _)
      _ = ‖y‖ * ‖x‖ * ‖z‖ := by ring

/-- The rank-one operator `θ_{x,y}` as a compact operator. -/
def θK (x y : E) : 𝒦[A₀](E) := ⟨θ A₀ x y, θ_mem_compacts x y⟩

lemma θK_add_left (x x' y : E) : θK (A₀ := A₀) (x + x') y = θK x y + θK x' y :=
  Subtype.ext (θ_add_left x x' y)

lemma θK_add_right (x y y' : E) : θK (A₀ := A₀) x (y + y') = θK x y + θK x y' :=
  Subtype.ext (θ_add_right x y y')

end RankOne

section HilbParity

open scoped RightActions

variable {H}

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- To prove an additive property for all vectors of a graded Hilbert space it suffices to prove
it for even and for odd vectors. -/
lemma hilb_parity_induction {P : H → Prop} (h0 : ∀ ξ, gradingOp (A := ℂ) ξ = ξ → P ξ)
    (h1 : ∀ ξ, gradingOp (A := ℂ) ξ = -ξ → P ξ) (hadd : ∀ ξ ξ', P ξ → P ξ' → P (ξ + ξ'))
    (ξ : H) : P ξ := by
  have h : (2⁻¹ : ℂ) • (ξ + gradingOp (A := ℂ) ξ) + (2⁻¹ : ℂ) • (ξ - gradingOp (A := ℂ) ξ) = ξ := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ ξ, smul_smul]; norm_num
  rw [← h]
  refine hadd _ _ (h0 _ ?_) (h1 _ ?_)
  · simp only [map_smul, map_add, GradedHilbertModule.gradingOp_gradingOp, add_comm]
  · simp only [map_smul, map_sub, GradedHilbertModule.gradingOp_gradingOp, ← smul_neg, neg_sub]

omit [TopologicalSpace.SeparableSpace H] in
lemma θ_mul_mul_θ (ξ ξ' η' η : H) (k : 𝓛[ℂ](H)) :
    θ ℂ ξ ξ' * k * θ ℂ η' η = ⟪ξ', k η'⟫_[ℂ] • θ ℂ ξ η := by
  ext v
  simp only [Adjointable.mul_apply, θ_apply, Adjointable.smul_apply, Adjointable.map_smul_op]
  simp only [smul_op_complex]
  exact smul_comm _ _ _

end HilbParity

omit [TopologicalSpace.SeparableSpace H] in
/-- Adjointable operators on `H ⊗ F` that agree on simple tensors are equal. -/
lemma hilbTensor_adjointable_ext {S T : 𝓛[B](H ⊗ᴴ[B] F)}
    (h : ∀ (ξ : H) (x : F), S (HilbTensor.tmul B ξ x) = T (HilbTensor.tmul B ξ x)) : S = T :=
  Adjointable.ext fun u => congrArg (fun L => L u)
    (InteriorTensor.ext_of_tmul (scalarHom B F) S.toLinearMap T.toLinearMap
      (Adjointable.continuous _) (Adjointable.continuous _) h)

/-! ### `J` is surjective -/

section JSurjective

open InteriorTensor

omit [TopologicalSpace.SeparableSpace H] in
/-- `C_ξ T C_η⋆ = (1 ⊗̂ T)(θ_{ξ,η} ⊗ 1)` for even `ξ`. -/
lemma creation_comp_of_even (T : 𝓛[A](A)) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = ξ) (η : H) :
    (creation (scalarHom A A) ξ).comp (T.comp (creation (scalarHom A A) η).adj) =
      HilbTensor.oneTensor A H A T * HilbTensor.tensorOne A H A (θ ℂ ξ η) :=
  hilbTensor_adjointable_ext H A A fun ζ c => by
    change HilbTensor.tmul A ξ (T ((creation (scalarHom A A) η).adjoint (HilbTensor.tmul A ζ c))) =
      HilbTensor.oneTensor A H A T (HilbTensor.tensorOne A H A (θ ℂ ξ η) (HilbTensor.tmul A ζ c))
    have e : HilbTensor.tmul A (MulOpposite.op ⟪η, ζ⟫_[ℂ] • ξ) c =
        HilbTensor.tmul A ξ (scalarHom A A ⟪η, ζ⟫_[ℂ] c) := smul_op_tmul _ _ _ _
    rw [creation_adjoint_tmul, HilbTensor.tensorOne_tmul, θ_apply, e,
      HilbTensor.oneTensor_tmul_of_even A T hξ]

omit [TopologicalSpace.SeparableSpace H] in
/-- `C_ξ T C_η⋆ = (1 ⊗̂ ε(T))(θ_{ξ,η} ⊗ 1)` for odd `ξ`. -/
lemma creation_comp_of_odd (T : 𝓛[A](A)) {ξ : H} (hξ : gradingOp (A := ℂ) ξ = -ξ) (η : H) :
    (creation (scalarHom A A) ξ).comp (T.comp (creation (scalarHom A A) η).adj) =
      HilbTensor.oneTensor A H A (grading T) * HilbTensor.tensorOne A H A (θ ℂ ξ η) :=
  hilbTensor_adjointable_ext H A A fun ζ c => by
    change HilbTensor.tmul A ξ (T ((creation (scalarHom A A) η).adjoint (HilbTensor.tmul A ζ c))) =
      HilbTensor.oneTensor A H A (grading T)
        (HilbTensor.tensorOne A H A (θ ℂ ξ η) (HilbTensor.tmul A ζ c))
    have e : HilbTensor.tmul A (MulOpposite.op ⟪η, ζ⟫_[ℂ] • ξ) c =
        HilbTensor.tmul A ξ (scalarHom A A ⟪η, ζ⟫_[ℂ] c) := smul_op_tmul _ _ _ _
    rw [creation_adjoint_tmul, HilbTensor.tensorOne_tmul, θ_apply, e,
      HilbTensor.oneTensor_tmul_of_odd A (grading T) hξ, Grading.grading_grading]

/-- The range of `J` in `𝓛_A(H ⊗ A)`, as a ⋆-subalgebra. -/
def ampJRange : NonUnitalStarSubalgebra ℂ 𝓛[A](H ⊗ᴴ[A] A) :=
  NonUnitalStarAlgHom.range (ampJAux H A).toNonUnitalStarAlgHom

omit [TopologicalSpace.SeparableSpace H] in
lemma tensorOne_mul_oneTensor_mem_ampJRange (k : 𝒦[ℂ](H)) (a : A) :
    HilbTensor.tensorOne A H A (k : 𝓛[ℂ](H)) * HilbTensor.oneTensor A H A (leftMul a) ∈
      ampJRange H A :=
  ⟨MaxGradedTensor.tmul k a,
    MaxGradedTensor.lift_tmul ((HilbTensor.tensorOne A H A).comp (𝒦[ℂ](H)).incl)
      ((HilbTensor.oneTensor A H A).comp leftMulHom) _ k a⟩

omit [TopologicalSpace.SeparableSpace H] in
lemma oneTensor_mul_tensorOne_mem_ampJRange (k : 𝒦[ℂ](H)) (a : A) :
    HilbTensor.oneTensor A H A (leftMul a) * HilbTensor.tensorOne A H A (k : 𝓛[ℂ](H)) ∈
      ampJRange H A := by
  have h := star_mem (tensorOne_mul_oneTensor_mem_ampJRange H A (star k) (star a))
  have e : star (HilbTensor.tensorOne A H A ((star k : 𝒦[ℂ](H)) : 𝓛[ℂ](H)) *
      HilbTensor.oneTensor A H A (leftMul (star a))) =
      HilbTensor.oneTensor A H A (leftMul a) * HilbTensor.tensorOne A H A (k : 𝓛[ℂ](H)) := by
    rw [star_mul, ← map_star, ← map_star]
    congr 2
    exact (map_star leftMulHom (star a)).symm.trans (congrArg leftMul (star_star a))
  rwa [e] at h

omit [TopologicalSpace.SeparableSpace H] in
lemma creation_comp_mem_ampJRange (c : A) (ξ η : H) :
    (creation (scalarHom A A) ξ).comp ((leftMul c).comp (creation (scalarHom A A) η).adj) ∈
      ampJRange H A := by
  induction ξ using hilb_parity_induction with
  | h0 ξ hξ =>
    rw [creation_comp_of_even H A _ hξ]
    exact oneTensor_mul_tensorOne_mem_ampJRange H A (θK ξ η) c
  | h1 ξ hξ =>
    have hg : grading (leftMul c) = leftMul (grading c) := (leftMulHom.map_grading c).symm
    rw [creation_comp_of_odd H A _ hξ, hg]
    exact oneTensor_mul_tensorOne_mem_ampJRange H A (θK ξ η) (grading c)
  | hadd ξ ξ' h h' =>
    have e : (creation (scalarHom A A) (ξ + ξ')).comp
        ((leftMul c).comp (creation (scalarHom A A) η).adj) =
        (creation (scalarHom A A) ξ).comp ((leftMul c).comp (creation (scalarHom A A) η).adj) +
          (creation (scalarHom A A) ξ').comp
            ((leftMul c).comp (creation (scalarHom A A) η).adj) :=
      Adjointable.ext fun u => tmul_add_left (scalarHom A A) ξ ξ' _
    rw [e]
    exact add_mem h h'

omit [TopologicalSpace.SeparableSpace H] in
lemma θ_tmul_tmul_mem_ampJRange (ξ η : H) (a b : A) :
    θ A (HilbTensor.tmul A ξ a) (HilbTensor.tmul A η b) ∈ ampJRange H A := by
  have e1 : θ A a b = leftMul (a * star b) := Adjointable.ext fun z => by
    simp [mul_assoc]
  have e2 : θ A (HilbTensor.tmul A ξ a) (HilbTensor.tmul A η b) =
      (creation (scalarHom A A) ξ).comp ((θ A a b).comp (creation (scalarHom A A) η).adj) := by
    rw [θ_comp, comp_θ]
    rfl
  rw [e2, e1]
  exact creation_comp_mem_ampJRange H A _ ξ η

omit [TopologicalSpace.SeparableSpace H] in
lemma mem_closure_span_tmul (x : H ⊗ᴴ[A] A) :
    x ∈ (Submodule.span ℂ (Set.range fun p : H × A =>
      HilbTensor.tmul A p.1 p.2)).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact (dense_span_tmul (scalarHom A A)) x

omit [TopologicalSpace.SeparableSpace H] in
lemma θ_mem_closure_ampJRange (x y : H ⊗ᴴ[A] A) :
    θ A x y ∈ (ampJRange H A).topologicalClosure := by
  have hcl : IsClosed (((ampJRange H A).topologicalClosure :
      NonUnitalStarSubalgebra ℂ 𝓛[A](H ⊗ᴴ[A] A)) : Set 𝓛[A](H ⊗ᴴ[A] A)) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  -- first for `y` a simple tensor
  have h1 : ∀ (x : H ⊗ᴴ[A] A) (η : H) (b : A),
      θ A x (HilbTensor.tmul A η b) ∈ (ampJRange H A).topologicalClosure := fun x η b =>
    map_mem_of_mem_closure_span (p := (ampJRange H A).topologicalClosure) hcl
      (θLeftₗ (A₀ := A) (HilbTensor.tmul A η b)) (continuous_θLeftₗ _)
      (by
        rintro _ ⟨⟨ξ, a⟩, rfl⟩
        exact NonUnitalStarSubalgebra.le_topologicalClosure _
          (θ_tmul_tmul_mem_ampJRange H A ξ η a b))
      (mem_closure_span_tmul H A x)
  have h2 : θ A y x ∈ (ampJRange H A).topologicalClosure :=
    map_mem_of_mem_closure_span (p := (ampJRange H A).topologicalClosure) hcl
      (θLeftₗ (A₀ := A) x) (continuous_θLeftₗ _)
      (by
        rintro _ ⟨⟨η, b⟩, rfl⟩
        exact star_mem (h1 x η b))
      (mem_closure_span_tmul H A y)
  exact star_mem h2

omit [TopologicalSpace.SeparableSpace H] in
lemma compacts_le_closure_ampJRange {T : 𝓛[A](H ⊗ᴴ[A] A)} (hT : T ∈ 𝒦[A](H ⊗ᴴ[A] A)) :
    T ∈ (ampJRange H A).topologicalClosure :=
  map_mem_of_mem_closure_span
    (s := Set.range fun p : (H ⊗ᴴ[A] A) × (H ⊗ᴴ[A] A) => θ A p.1 p.2)
    (p := (ampJRange H A).topologicalClosure)
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _)
    (LinearMap.id : 𝓛[A](H ⊗ᴴ[A] A) →ₗ[ℂ] 𝓛[A](H ⊗ᴴ[A] A)) continuous_id
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact θ_mem_closure_ampJRange H A x y) hT

theorem denseRange_ampJ : DenseRange (ampJ H A) := fun T => by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have h : (T : 𝓛[A](H ⊗ᴴ[A] A)) ∈ closure ((ampJRange H A :
      NonUnitalStarSubalgebra ℂ 𝓛[A](H ⊗ᴴ[A] A)) : Set 𝓛[A](H ⊗ᴴ[A] A)) :=
    compacts_le_closure_ampJRange H A T.2
  refine closure_mono ?_ h
  rintro _ ⟨z, rfl⟩
  exact ⟨ampJ H A z, ⟨z, rfl⟩, rfl⟩

end JSurjective

/-! ### `J` is injective -/

section Helpers2

variable {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [Grading A₁] [NonUnitalCStarAlgebra A₂]
  [Grading A₂]

/-- The inclusion `A₁ ⊗̂ A₂ → T(Ã₁, Ã₂)` as a continuous linear map. -/
def ampVal : MaxGradedTensor A₁ A₂ →L[ℂ] MaxGradedTensor.Amb A₁ A₂ :=
  LinearMap.mkContinuous ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun z => by
    rw [one_mul]; rfl

@[simp] lemma ampVal_apply (z : MaxGradedTensor A₁ A₂) :
    ampVal z = (z : MaxGradedTensor.Amb A₁ A₂) := rfl

/-- The grading as a continuous linear map. -/
def ampGradingCLM (A₁ : Type*) [NonUnitalCStarAlgebra A₁] [Grading A₁] : A₁ →L[ℂ] A₁ :=
  ⟨⟨⟨grading, map_add _⟩, map_smul _⟩, continuous_grading⟩

@[simp] lemma ampGradingCLM_apply (a : A₁) : ampGradingCLM A₁ a = grading a := rfl

end Helpers2

section JInjective

open InteriorTensor

/-- `T ↦ C_ξ⋆ T C_η` as a linear map. -/
def ampCornerₗ (ξ η : H) : 𝒦[A](H ⊗ᴴ[A] A) →ₗ[ℂ] 𝒦[A](A) where
  toFun T := ⟨(creation (scalarHom A A) ξ).adj.comp
      ((T : 𝓛[A](H ⊗ᴴ[A] A)).comp (creation (scalarHom A A) η)),
    comp_mem_compactOperators_left _ (comp_mem_compactOperators_right T.2 _)⟩
  map_add' S T := Subtype.ext (Adjointable.ext fun x =>
    Adjointable.map_add (creation (scalarHom A A) ξ).adj
      ((S : 𝓛[A](H ⊗ᴴ[A] A)) (creation (scalarHom A A) η x))
      ((T : 𝓛[A](H ⊗ᴴ[A] A)) (creation (scalarHom A A) η x)))
  map_smul' c T := Subtype.ext (Adjointable.ext fun x =>
    Adjointable.map_smul (creation (scalarHom A A) ξ).adj c
      ((T : 𝓛[A](H ⊗ᴴ[A] A)) (creation (scalarHom A A) η x)))

omit [TopologicalSpace.SeparableSpace H] in
lemma coe_ampCornerₗ (ξ η : H) (T : 𝒦[A](H ⊗ᴴ[A] A)) :
    (ampCornerₗ H A ξ η T : 𝓛[A](A)) = (creation (scalarHom A A) ξ).adj.comp
      ((T : 𝓛[A](H ⊗ᴴ[A] A)).comp (creation (scalarHom A A) η)) := rfl

omit [TopologicalSpace.SeparableSpace H] in
lemma norm_ampCornerₗ_le (ξ η : H) (T : 𝒦[A](H ⊗ᴴ[A] A)) :
    ‖ampCornerₗ H A ξ η T‖ ≤
      ‖(creation (scalarHom A A) ξ).adj‖ * ‖creation (scalarHom A A) η‖ * ‖T‖ :=
  calc ‖ampCornerₗ H A ξ η T‖ = ‖(ampCornerₗ H A ξ η T : 𝓛[A](A))‖ := rfl
    _ = ‖(creation (scalarHom A A) ξ).adj.comp
          ((T : 𝓛[A](H ⊗ᴴ[A] A)).comp (creation (scalarHom A A) η))‖ := by
        rw [coe_ampCornerₗ]
    _ ≤ ‖(creation (scalarHom A A) ξ).adj‖ *
          ‖(T : 𝓛[A](H ⊗ᴴ[A] A)).comp (creation (scalarHom A A) η)‖ :=
        Adjointable.norm_comp_le _ _
    _ ≤ ‖(creation (scalarHom A A) ξ).adj‖ *
          (‖(T : 𝓛[A](H ⊗ᴴ[A] A))‖ * ‖creation (scalarHom A A) η‖) :=
        mul_le_mul_of_nonneg_left (Adjointable.norm_comp_le _ _) (norm_nonneg _)
    _ = ‖(creation (scalarHom A A) ξ).adj‖ * ‖creation (scalarHom A A) η‖ * ‖T‖ := by
        rw [mul_assoc, mul_comm ‖(T : 𝓛[A](H ⊗ᴴ[A] A))‖]; rfl

/-- `T ↦ C_ξ⋆ T C_η`: the `(ξ, η)` matrix entry of a compact operator on `H ⊗ A`, as a compact
operator on `A`. -/
def ampCorner (ξ η : H) : 𝒦[A](H ⊗ᴴ[A] A) →L[ℂ] 𝒦[A](A) :=
  (ampCornerₗ H A ξ η).mkContinuous _ (norm_ampCornerₗ_le H A ξ η)

omit [TopologicalSpace.SeparableSpace H] in
lemma ampCorner_apply (ξ η : H) (T : 𝒦[A](H ⊗ᴴ[A] A)) (b : A) :
    (ampCorner H A ξ η T : 𝓛[A](A)) b =
      (creation (scalarHom A A) ξ).adjoint ((T : 𝓛[A](H ⊗ᴴ[A] A)) (HilbTensor.tmul A η b)) := rfl

lemma ampCorner_ampJ_of_even (ξ : H) {η : H} (hη : gradingOp (A := ℂ) η = η) (k : 𝒦[ℂ](H))
    (a : A) : ampCorner H A ξ η (ampJ H A (MaxGradedTensor.tmul k a)) =
      leftMulCompacts A (⟪ξ, (k : 𝓛[ℂ](H)) η⟫_[ℂ] • a) :=
  Subtype.ext (Adjointable.ext fun b => by
    rw [ampCorner_apply, coe_ampJ_tmul, Adjointable.mul_apply,
      HilbTensor.oneTensor_tmul_of_even A _ hη, HilbTensor.tensorOne_tmul, creation_adjoint_tmul,
      scalarHom_apply, Adjointable.smul_apply, Adjointable.one_apply, coe_leftMulCompacts,
      leftMul_apply, leftMul_apply, smul_mul_assoc])

lemma ampCorner_ampJ_of_odd (ξ : H) {η : H} (hη : gradingOp (A := ℂ) η = -η) (k : 𝒦[ℂ](H))
    (a : A) : ampCorner H A ξ η (ampJ H A (MaxGradedTensor.tmul k a)) =
      leftMulCompacts A (⟪ξ, (k : 𝓛[ℂ](H)) η⟫_[ℂ] • grading a) :=
  Subtype.ext (Adjointable.ext fun b => by
    have hg : grading (leftMul a) = leftMul (grading a) := (leftMulHom.map_grading a).symm
    rw [ampCorner_apply, coe_ampJ_tmul, Adjointable.mul_apply,
      HilbTensor.oneTensor_tmul_of_odd A _ hη, hg, HilbTensor.tensorOne_tmul,
      creation_adjoint_tmul, scalarHom_apply, Adjointable.smul_apply, Adjointable.one_apply,
      coe_leftMulCompacts, leftMul_apply, leftMul_apply, smul_mul_assoc])

local notation "lf" => MaxGradedTensor.left 𝒦[ℂ](H) A
local notation "rt" => MaxGradedTensor.right 𝒦[ℂ](H) A
local notation "Amb" => MaxGradedTensor.Amb 𝒦[ℂ](H) A

omit [TopologicalSpace.SeparableSpace H] in
lemma corner_algebra {D : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D]
    (P K R M Re T : D) (c : ℂ) (hm : R * M = M * Re) (h3 : P * (K * M) = c • T) :
    P * ((K * R) * M) = c • (T * Re) := by
  rw [mul_assoc K, hm, ← mul_assoc K, ← mul_assoc, h3, smul_mul_assoc]

/-- The corner identity on elementary tensors. -/
theorem ampJ_corner_tmul (e e' : A →L[ℂ] A) (he' : ∀ a, e' (e' a) = a) (ξ ξ' η' η : H)
    (hE : ∀ (k : 𝒦[ℂ](H)) (a : A),
      ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a)) =
        leftMulCompacts A (⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e' a))
    (hm : ∀ a : A, rt a * lf (θK η' η) = lf (θK η' η) * rt (e a))
    (k : 𝒦[ℂ](H)) (a : A) :
    lf (θK ξ ξ') * ((lf k * rt a) * lf (θK η' η)) =
      lf (θK ξ η) * rt (e (e' (gradedHomInverse (leftMulCompacts A)
        (leftMulCompacts_bijective A)
          (ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a)))))) := by
  have h1 : gradedHomInverse (leftMulCompacts A) (leftMulCompacts_bijective A)
      (ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a))) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e' a :=
    (congrArg _ (hE k a)).trans (gradedHomInverse_apply _ _ _)
  have h2 : e (e' (⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e' a)) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e a := by
    rw [map_smul, he', map_smul]
  have hR : e (e' (gradedHomInverse (leftMulCompacts A) (leftMulCompacts_bijective A)
      (ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a))))) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e a := (congrArg (fun w => e (e' w)) h1).trans h2
  have h3 : θK (A₀ := ℂ) ξ ξ' * (k * θK η' η) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • θK ξ η :=
    Subtype.ext ((mul_assoc _ _ _).symm.trans (θ_mul_mul_θ ξ ξ' η' η k))
  have h3' : lf (θK ξ ξ') * (lf k * lf (θK η' η)) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • lf (θK ξ η) :=
    ((congrArg (fun w => lf (θK ξ ξ') * w) (map_mul lf k (θK η' η))).symm.trans
      (map_mul lf (θK ξ ξ') (k * θK η' η)).symm).trans
      ((congrArg lf h3).trans (map_smul lf _ _))
  have hL := corner_algebra (lf (θK ξ ξ')) (lf k) (rt a) (lf (θK η' η)) (rt (e a))
    (lf (θK ξ η)) ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] (hm a) h3'
  have hR' : lf (θK ξ η) * rt (e (e' (gradedHomInverse (leftMulCompacts A)
      (leftMulCompacts_bijective A)
        (ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a)))))) =
      ⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • (lf (θK ξ η) * rt (e a)) :=
    (congrArg (fun w => lf (θK ξ η) * rt w) hR).trans
      ((congrArg (fun w => lf (θK ξ η) * w) (map_smul rt _ (e a))).trans
        (mul_smul_comm _ _ _))
  exact hL.trans hR'.symm

/-- The corner identity: `(θ_{ξ,ξ'} ⊗̂ 1) z (θ_{η',η} ⊗̂ 1)` is a continuous linear function of
the matrix entry `C_{ξ'}⋆ J(z) C_{η'}`. -/
theorem ampJ_corner_zero (e e' : A →L[ℂ] A) (he' : ∀ a, e' (e' a) = a) (ξ ξ' η' η : H)
    (hE : ∀ (k : 𝒦[ℂ](H)) (a : A),
      ampCorner H A ξ' η' (ampJ H A (MaxGradedTensor.tmul k a)) =
        leftMulCompacts A (⟪ξ', (k : 𝓛[ℂ](H)) η'⟫_[ℂ] • e' a))
    (hm : ∀ a : A, rt a * lf (θK η' η) = lf (θK η' η) * rt (e a))
    (z : MaxGradedTensor 𝒦[ℂ](H) A) (hz : ampJ H A z = 0) :
    lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η)) = 0 := by
  let G : 𝒦[A](H ⊗ᴴ[A] A) →L[ℂ] Amb :=
    ampVal.comp ((ampTmulRight (A₁ := 𝒦[ℂ](H)) (A₂ := A) (θK ξ η)).comp (e.comp (e'.comp
      ((gradedHomCLM (gradedHomInverse (leftMulCompacts A) (leftMulCompacts_bijective A))).comp
        (ampCorner H A ξ' η')))))
  let L1 : MaxGradedTensor 𝒦[ℂ](H) A →L[ℂ] Amb :=
    ((ContinuousLinearMap.mul ℂ Amb (lf (θK ξ ξ'))).comp
      ((ContinuousLinearMap.mul ℂ Amb).flip (lf (θK η' η)))).comp ampVal
  have key : L1 = G.comp (gradedHomCLM (ampJ H A)) :=
    clm_ext_tmul (A₁ := 𝒦[ℂ](H)) (A₂ := A) fun k a =>
      ampJ_corner_tmul H A e e' he' ξ ξ' η' η hE hm k a
  have h : L1 z = G (ampJ H A z) := DFunLike.congr_fun key z
  have h2 : G (ampJ H A z) = 0 := (congrArg G hz).trans (map_zero G)
  exact h.trans h2

end JInjective

section JInjective2

local notation "lf" => MaxGradedTensor.left 𝒦[ℂ](H) A
local notation "rt" => MaxGradedTensor.right 𝒦[ℂ](H) A
local notation "Amb" => MaxGradedTensor.Amb 𝒦[ℂ](H) A

theorem ampJ_corner_zero_homog (ξ ξ' η' η : H)
    (hη' : gradingOp (A := ℂ) η' = η' ∨ gradingOp (A := ℂ) η' = -η')
    (hη : gradingOp (A := ℂ) η = η ∨ gradingOp (A := ℂ) η = -η)
    (z : MaxGradedTensor 𝒦[ℂ](H) A) (hz : ampJ H A z = 0) :
    lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η)) = 0 := by
  have hgr : grading (θK (A₀ := ℂ) η' η) = θK (gradingOp (A := ℂ) η') (gradingOp (A := ℂ) η) :=
    Subtype.ext (grading_θ η' η)
  rcases hη' with h' | h' <;> rcases hη with h | h
  · have hm : IsEven (θK (A₀ := ℂ) η' η) := by rw [IsEven, hgr, h', h]
    exact ampJ_corner_zero H A (ContinuousLinearMap.id ℂ A) (ContinuousLinearMap.id ℂ A)
      (fun _ => rfl) ξ ξ' η' η (fun k a => ampCorner_ampJ_of_even H A ξ' h' k a)
      (fun a => MaxGradedTensor.gradedCommute_left_right.even_left _ a hm) z hz
  · have hm : IsOdd (θK (A₀ := ℂ) η' η) := by
      rw [IsOdd, hgr, h', h]; exact Subtype.ext (θ_neg_right η' η)
    exact ampJ_corner_zero H A (ampGradingCLM A) (ContinuousLinearMap.id ℂ A)
      (fun _ => rfl) ξ ξ' η' η (fun k a => ampCorner_ampJ_of_even H A ξ' h' k a)
      (fun a => MaxGradedTensor.gradedCommute_left_right.odd_left hm a) z hz
  · have hm : IsOdd (θK (A₀ := ℂ) η' η) := by
      rw [IsOdd, hgr, h', h]; exact Subtype.ext (θ_neg_left η' η)
    exact ampJ_corner_zero H A (ampGradingCLM A) (ampGradingCLM A)
      (fun a => Grading.grading_grading a) ξ ξ' η' η
      (fun k a => ampCorner_ampJ_of_odd H A ξ' h' k a)
      (fun a => MaxGradedTensor.gradedCommute_left_right.odd_left hm a) z hz
  · have hm : IsEven (θK (A₀ := ℂ) η' η) := by
      rw [IsEven, hgr, h', h]
      exact Subtype.ext ((θ_neg_left _ _).trans ((congrArg Neg.neg (θ_neg_right η' η)).trans
        (neg_neg _)))
    exact ampJ_corner_zero H A (ContinuousLinearMap.id ℂ A) (ampGradingCLM A)
      (fun a => Grading.grading_grading a) ξ ξ' η' η
      (fun k a => ampCorner_ampJ_of_odd H A ξ' h' k a)
      (fun a => MaxGradedTensor.gradedCommute_left_right.even_left _ a hm) z hz

theorem ampJ_corner_zero_θ (ξ ξ' η' η : H) (z : MaxGradedTensor 𝒦[ℂ](H) A)
    (hz : ampJ H A z = 0) : lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η)) = 0 := by
  have step : ∀ η' : H, (gradingOp (A := ℂ) η' = η' ∨ gradingOp (A := ℂ) η' = -η') →
      ∀ η : H, lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η)) = 0 := fun η' h' η => by
    induction η using hilb_parity_induction with
    | h0 η h => exact ampJ_corner_zero_homog H A ξ ξ' η' η h' (Or.inl h) z hz
    | h1 η h => exact ampJ_corner_zero_homog H A ξ ξ' η' η h' (Or.inr h) z hz
    | hadd η₁ η₂ h₁ h₂ =>
      have e : lf (θK ξ ξ') * ((z : Amb) * lf (θK η' (η₁ + η₂))) =
          lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η₁)) +
            lf (θK ξ ξ') * ((z : Amb) * lf (θK η' η₂)) :=
        (congrArg (fun w => lf (θK ξ ξ') * ((z : Amb) * w))
          ((congrArg lf (θK_add_right η' η₁ η₂)).trans (map_add lf _ _))).trans
          ((congrArg (fun w => lf (θK ξ ξ') * w) (mul_add _ _ _)).trans (mul_add _ _ _))
      exact e.trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))
  induction η' using hilb_parity_induction with
  | h0 η' h' => exact step η' (Or.inl h') η
  | h1 η' h' => exact step η' (Or.inr h') η
  | hadd η₁ η₂ h₁ h₂ =>
    have e : lf (θK ξ ξ') * ((z : Amb) * lf (θK (η₁ + η₂) η)) =
        lf (θK ξ ξ') * ((z : Amb) * lf (θK η₁ η)) +
          lf (θK ξ ξ') * ((z : Amb) * lf (θK η₂ η)) :=
      (congrArg (fun w => lf (θK ξ ξ') * ((z : Amb) * w))
        ((congrArg lf (θK_add_left η₁ η₂ η)).trans (map_add lf _ _))).trans
        ((congrArg (fun w => lf (θK ξ ξ') * w) (mul_add _ _ _)).trans (mul_add _ _ _))
    exact e.trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0))

theorem ampJ_left_mul_mul_left (z : MaxGradedTensor 𝒦[ℂ](H) A) (hz : ampJ H A z = 0)
    (k₁ k₂ : 𝒦[ℂ](H)) : lf k₁ * ((z : Amb) * lf k₂) = 0 := by
  have h1 : ∀ (ξ ξ' : H) (k₂ : 𝒦[ℂ](H)), lf (θK ξ ξ') * ((z : Amb) * lf k₂) = 0 :=
    fun ξ ξ' k₂ => by
      have h0 : (ContinuousLinearMap.mul ℂ Amb (lf (θK ξ ξ') * (z : Amb))).comp
          (gradedHomCLM lf) = 0 :=
        ContinuousLinearMap.ext_on EvenIsometry.dense_span_θ_compacts (by
          rintro _ ⟨p, rfl⟩
          exact (mul_assoc _ _ _).trans (ampJ_corner_zero_θ H A ξ ξ' p.1 p.2 z hz))
      exact (mul_assoc _ _ _).symm.trans (DFunLike.congr_fun h0 k₂)
  have h2 : ((ContinuousLinearMap.mul ℂ Amb).flip ((z : Amb) * lf k₂)).comp
      (gradedHomCLM lf) = 0 :=
    ContinuousLinearMap.ext_on EvenIsometry.dense_span_θ_compacts (by
      rintro _ ⟨p, rfl⟩
      exact h1 p.1 p.2 k₂)
  exact DFunLike.congr_fun h2 k₁

omit [TopologicalSpace.SeparableSpace H] in
lemma tmul_algebra {D : Type*} [NonUnitalRing D] (L R R' L0 L1 W : D)
    (e0 : L * R = R * L0 + R' * L1) (h0 : L0 * W = 0) (h1 : L1 * W = 0) : L * R * W = 0 := by
  rw [e0, add_mul, mul_assoc, mul_assoc, h0, h1, mul_zero, mul_zero, add_zero]

theorem ampJ_tmul_mul_mul_tmul (z : MaxGradedTensor 𝒦[ℂ](H) A) (hz : ampJ H A z = 0)
    (k₁ k₂ : 𝒦[ℂ](H)) (a₁ a₂ : A) :
    MaxGradedTensor.tmul k₁ a₁ * (z * MaxGradedTensor.tmul k₂ a₂) = 0 := by
  have hk := ampJ_left_mul_mul_left H A z hz
  have e0 : lf k₁ * rt a₁ = rt a₁ * lf (Grading.evenPart k₁) +
      rt (grading a₁) * lf (Grading.oddPart k₁) :=
    MaxGradedTensor.gradedCommute_left_right.symm.mul_comm' a₁ k₁
  have e1 : ∀ k : 𝒦[ℂ](H), lf k * ((z : Amb) * (lf k₂ * rt a₂)) = 0 := fun k =>
    ((congrArg (fun w => lf k * w) (mul_assoc _ _ _).symm).trans (mul_assoc _ _ _).symm).trans
      ((congrArg (fun w => w * rt a₂) (hk k k₂)).trans (zero_mul _))
  exact Subtype.ext (tmul_algebra (lf k₁) (rt a₁) (rt (grading a₁)) (lf (Grading.evenPart k₁))
    (lf (Grading.oddPart k₁)) ((z : Amb) * (lf k₂ * rt a₂)) e0 (e1 _) (e1 _))

theorem ampJ_mul_mul_eq_zero (z : MaxGradedTensor 𝒦[ℂ](H) A) (hz : ampJ H A z = 0)
    (x y : MaxGradedTensor 𝒦[ℂ](H) A) : x * (z * y) = 0 := by
  have h2 : ∀ (k₂ : 𝒦[ℂ](H)) (a₂ : A), x * (z * MaxGradedTensor.tmul k₂ a₂) = 0 :=
    fun k₂ a₂ => by
      have h0 : (ContinuousLinearMap.mul ℂ (MaxGradedTensor 𝒦[ℂ](H) A)).flip
          (z * MaxGradedTensor.tmul k₂ a₂) = 0 :=
        clm_ext_tmul (A₁ := 𝒦[ℂ](H)) (A₂ := A) fun k₁ a₁ => by
          simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
            zero_apply]
          exact ampJ_tmul_mul_mul_tmul H A z hz k₁ k₂ a₁ a₂
      have h1 := DFunLike.congr_fun h0 x
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
        zero_apply] at h1
      exact h1
  have h0 : ContinuousLinearMap.mul ℂ (MaxGradedTensor 𝒦[ℂ](H) A) (x * z) = 0 :=
    clm_ext_tmul (A₁ := 𝒦[ℂ](H)) (A₂ := A) fun k₂ a₂ => by
      simp only [ContinuousLinearMap.mul_apply', zero_apply]
      exact (mul_assoc _ _ _).trans (h2 k₂ a₂)
  have h1 := DFunLike.congr_fun h0 y
  simp only [ContinuousLinearMap.mul_apply', zero_apply] at h1
  exact (mul_assoc _ _ _).symm.trans h1

omit [TopologicalSpace.SeparableSpace H] in
lemma cstar_eq_zero_of_star_mul_mul {D : Type*} [NonUnitalCStarAlgebra D] (z : D)
    (h : star z * (z * (star z * z)) = 0) : z = 0 := by
  have h5 : star z * z = 0 := by
    have h6 := CStarRing.norm_star_mul_self (x := star z * z)
    rw [star_mul, star_star, mul_assoc, h, norm_zero] at h6
    exact norm_eq_zero.1 (mul_self_eq_zero.1 h6.symm)
  exact star_mul_self_eq_zero.1 h5

theorem ampJ_injective : Function.Injective (ampJ H A) :=
  (injective_iff_map_eq_zero (ampJ H A)).2 fun z hz =>
    cstar_eq_zero_of_star_mul_mul z (ampJ_mul_mul_eq_zero H A z hz _ _)

end JInjective2

/-- `J_H^A` is an isomorphism of graded C⋆-algebras. -/
theorem ampJ_bijective : Function.Bijective (ampJ H A) := by
  refine ⟨ampJ_injective H A, ?_⟩
  have hcl : IsClosed (Set.range (ampJ H A)) :=
    ((ampJ H A).isometry (ampJ_injective H A)).isClosedEmbedding.isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact (denseRange_ampJ H A).closure_range

/-- `k ⊗̂ T ↦ (k ⊗ 1)(1 ⊗̂ T)` with values in `𝓛_B(H ⊗ F)`. -/
def ampQAux : MaxGradedTensor 𝒦[ℂ](H) 𝒦[B](F) →⋆ᵍ 𝓛[B](H ⊗ᴴ[B] F) :=
  MaxGradedTensor.lift ((HilbTensor.tensorOne B H F).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor B H F).comp (𝒦[B](F)).incl)
    ((HilbTensor.gradedCommute_tensorOne_oneTensor B H F).comp _ _)

theorem ampQAux_mem (z : MaxGradedTensor 𝒦[ℂ](H) 𝒦[B](F)) :
    ampQAux H B F z ∈ 𝒦[B](H ⊗ᴴ[B] F) :=
  MaxGradedTensor.lift_mem ((HilbTensor.tensorOne B H F).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor B H F).comp (𝒦[B](F)).incl) _ (𝒦[B](H ⊗ᴴ[B] F)).toNonUnitalStarSubalgebra
    (𝒦[B](H ⊗ᴴ[B] F)).isClosed
    (fun k T => HilbTensor.tensorOne_mul_oneTensor_mem_compacts B (H := H) (F := F)
      (X := (k : 𝓛[ℂ](H))) k.2 (T := (T : 𝓛[B](F))) T.2) z

/-- Vault `Q_H^F : 𝒦(H) ⊗̂ 𝒦_B(F) → 𝒦_B(H ⊗ F)`, `Q(k ⊗̂ T) = k ⊗̂ T`
(vault `compact_operator_amplification`, part 1). -/
def ampQ : MaxGradedTensor 𝒦[ℂ](H) 𝒦[B](F) →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] F) :=
  (𝒦[B](H ⊗ᴴ[B] F)).codRestrict (ampQAux H B F) (ampQAux_mem H B F)

lemma coe_ampQ_tmul (k : 𝒦[ℂ](H)) (T : 𝒦[B](F)) :
    (ampQ H B F (MaxGradedTensor.tmul k T) : 𝓛[B](H ⊗ᴴ[B] F)) =
      HilbTensor.tensorOne B H F (k : 𝓛[ℂ](H)) * HilbTensor.oneTensor B H F (T : 𝓛[B](F)) := by
  exact MaxGradedTensor.lift_tmul ((HilbTensor.tensorOne B H F).comp (𝒦[ℂ](H)).incl)
    ((HilbTensor.oneTensor B H F).comp (𝒦[B](F)).incl) _ k T

variable {H H'} in
/-- Naturality of `J` for an even isometry `V : H → H'`:
`J_{H'} ∘ (Ad(V) ⊗̂ id) = Ad(V ⊗ 1_A) ∘ J_H`. -/
theorem ampJ_naturality (V : EvenIsometry ℂ H H') :
    (ampJ H' A).comp (MaxGradedTensor.map V.embCompacts (GradedHom.id A)) =
      (HilbTensor.isometryTensor A A V).embCompacts.comp (ampJ H A) :=
  MaxGradedTensor.hom_ext fun k a => by
    have h1 : MaxGradedTensor.map V.embCompacts (GradedHom.id A) (MaxGradedTensor.tmul k a) =
        MaxGradedTensor.tmul (V.embCompacts k) a := MaxGradedTensor.map_tmul _ _ k a
    have h2 : (HilbTensor.isometryTensor A A V).embCompacts
        (ampJ H A (MaxGradedTensor.tmul k a)) =
        ampJ H' A (MaxGradedTensor.tmul (V.embCompacts k) a) := Subtype.ext
      ((EvenIsometry.embCompacts_eq_of_isEmb (by
        rw [coe_ampJ_tmul]; exact HilbTensor.isEmb_isometryTensor A V k (leftMul a))).trans
        (coe_ampJ_tmul H' A _ a).symm)
    exact (congrArg (ampJ H' A) h1).trans h2.symm

variable {H H'} in
/-- Naturality of `Q` for an even isometry `V : H → H'`:
`Q_{H'} ∘ (Ad(V) ⊗̂ id) = Ad(V ⊗ 1_F) ∘ Q_H`. -/
theorem ampQ_naturality (V : EvenIsometry ℂ H H') :
    (ampQ H' B F).comp (MaxGradedTensor.map V.embCompacts (GradedHom.id 𝒦[B](F))) =
      (HilbTensor.isometryTensor B F V).embCompacts.comp (ampQ H B F) :=
  MaxGradedTensor.hom_ext fun k T => by
    have h1 : MaxGradedTensor.map V.embCompacts (GradedHom.id 𝒦[B](F))
        (MaxGradedTensor.tmul k T) = MaxGradedTensor.tmul (V.embCompacts k) T :=
      MaxGradedTensor.map_tmul _ _ k T
    have h2 : (HilbTensor.isometryTensor B F V).embCompacts
        (ampQ H B F (MaxGradedTensor.tmul k T)) =
        ampQ H' B F (MaxGradedTensor.tmul (V.embCompacts k) T) := Subtype.ext
      ((EvenIsometry.embCompacts_eq_of_isEmb (by
        rw [coe_ampQ_tmul]; exact HilbTensor.isEmb_isometryTensor B V k (T : 𝓛[B](F)))).trans
        (coe_ampQ_tmul H' B F _ T).symm)
    exact (congrArg (ampQ H' B F) h1).trans h2.symm

/-! ### The three maps into `𝔄 𝓛_B(H ⊗ F)` -/

/-- `k ↦ [t ↦ k ⊗ 1]`, a graded ⋆-homomorphism `𝒦(H) → 𝔄 𝓛_B(H ⊗ F)`. -/
def ampLeft : 𝒦[ℂ](H) →⋆ᵍ 𝔄 𝓛[B](H ⊗ᴴ[B] F) :=
  (AsymptoticAlgebra.const 𝓛[B](H ⊗ᴴ[B] F)).comp
    ((HilbTensor.tensorOne B H F).comp (𝒦[ℂ](H)).incl)

/-- `[R] ↦ [t ↦ 1 ⊗̂ R(t)]`, a graded ⋆-homomorphism `𝔄 𝒦_B(F) → 𝔄 𝓛_B(H ⊗ F)`. -/
def ampRight : 𝔄 𝒦[B](F) →⋆ᵍ 𝔄 𝓛[B](H ⊗ᴴ[B] F) :=
  AsymptoticAlgebra.map ((HilbTensor.oneTensor B H F).comp (𝒦[B](F)).incl)

/-- The inclusion `ι : 𝔄 𝒦_B(H ⊗ F) → 𝔄 𝓛_B(H ⊗ F)`. -/
def ampIncl : 𝔄 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ 𝔄 𝓛[B](H ⊗ᴴ[B] F) :=
  AsymptoticAlgebra.map (𝒦[B](H ⊗ᴴ[B] F)).incl

omit [TopologicalSpace.SeparableSpace H] in
theorem ampIncl_injective : Function.Injective (ampIncl H B F) :=
  AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _)

theorem gradedCommute_ampLeft_ampRight :
    GradedHom.GradedCommute (ampLeft H B F) (ampRight H B F) :=
  gradedCommute_const_map _ _
    ((HilbTensor.gradedCommute_tensorOne_oneTensor B H F).comp (𝒦[ℂ](H)).incl (𝒦[B](F)).incl)

/-- `T ↦ Q(k ⊗̂ T)` as a continuous linear map `𝒦_B(F) → 𝒦_B(H ⊗ F)`. -/
def ampQk (k : 𝒦[ℂ](H)) : 𝒦[B](F) →L[ℂ] 𝒦[B](H ⊗ᴴ[B] F) :=
  LinearMap.mkContinuous
    { toFun := fun T => ampQ H B F (MaxGradedTensor.tmul k T)
      map_add' := fun T T' => (congrArg (ampQ H B F) (MaxGradedTensor.tmul_add k T T')).trans
        (map_add (ampQ H B F) _ _)
      map_smul' := fun c T => (congrArg (ampQ H B F) (MaxGradedTensor.tmul_smul c k T)).trans
        (map_smul (ampQ H B F) c _) }
    ‖k‖ fun T => (GradedHom.norm_apply_le (ampQ H B F) (MaxGradedTensor.tmul k T)).trans
      (MaxGradedTensor.norm_tmul_le k T)

/-- The path `t ↦ k ⊗̂ R(t)` of compact operators on `H ⊗ F`. -/
def ampPath (k : 𝒦[ℂ](H)) (R : Ray →ᵇ 𝒦[B](F)) : Ray →ᵇ 𝒦[B](H ⊗ᴴ[B] F) :=
  (ampQk H B F k).compLeftContinuousBounded Ray R

lemma ampPath_apply (k : 𝒦[ℂ](H)) (R : Ray →ᵇ 𝒦[B](F)) (t : Ray) :
    ampPath H B F k R t = ampQ H B F (MaxGradedTensor.tmul k (R t)) := rfl

/-- `ι[t ↦ k ⊗̂ R(t)] = [t ↦ k ⊗ 1] [t ↦ 1 ⊗̂ R(t)]`. -/
theorem ampIncl_mk_ampPath (k : 𝒦[ℂ](H)) (R : Ray →ᵇ 𝒦[B](F)) :
    ampIncl H B F (AsymptoticAlgebra.mk _ (ampPath H B F k R)) =
      ampLeft H B F k * ampRight H B F (AsymptoticAlgebra.mk _ R) := by
  have h1 : ampLeft H B F k = AsymptoticAlgebra.mk _
      (BoundedContinuousFunction.const Ray (HilbTensor.tensorOne B H F (k : 𝓛[ℂ](H)))) :=
    asymp_const_eq_mk _
  rw [h1]
  unfold ampIncl ampRight
  rw [AsymptoticAlgebra.map_mk, AsymptoticAlgebra.map_mk, ← map_mul]
  exact congrArg _ (BoundedContinuousFunction.ext fun t => coe_ampQ_tmul H B F k (R t))

variable {H H'} in
/-- `𝔄(Ad(V ⊗ 1))[t ↦ k ⊗̂ R(t)] = [t ↦ Ad(V)(k) ⊗̂ R(t)]`. -/
theorem map_embCompacts_mk_ampPath (V : EvenIsometry ℂ H H') (k : 𝒦[ℂ](H))
    (R : Ray →ᵇ 𝒦[B](F)) :
    AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts
        (AsymptoticAlgebra.mk _ (ampPath H B F k R)) =
      AsymptoticAlgebra.mk _ (ampPath H' B F (V.embCompacts k) R) := by
  rw [AsymptoticAlgebra.map_mk]
  refine congrArg _ (BoundedContinuousFunction.ext fun t => ?_)
  have h := DFunLike.congr_fun (ampQ_naturality B F V) (MaxGradedTensor.tmul k (R t))
  exact h.symm.trans (congrArg (ampQ H' B F) (MaxGradedTensor.map_tmul _ _ k (R t)))

/-- `[t ↦ k ⊗̂ R(t)]` lies in `𝔄 𝒦_B(H ⊗ F)`. -/
theorem ampLeft_mul_ampRight_mem (k : 𝒦[ℂ](H)) (x : 𝔄 𝒦[B](F)) :
    ampLeft H B F k * ampRight H B F x ∈ Set.range (ampIncl H B F) := by
  obtain ⟨R, rfl⟩ := AsymptoticAlgebra.mk_surjective x
  exact ⟨_, ampIncl_mk_ampPath H B F k R⟩

variable {H H'} in
/-- If `y = [t ↦ k ⊗̂ R(t)]` then `𝔄(Ad(V ⊗ 1))(y) = [t ↦ Ad(V)(k) ⊗̂ R(t)]`. -/
theorem ampIncl_map_embCompacts (V : EvenIsometry ℂ H H') (k : 𝒦[ℂ](H)) (x : 𝔄 𝒦[B](F))
    (y : 𝔄 𝒦[B](H ⊗ᴴ[B] F)) (hy : ampIncl H B F y = ampLeft H B F k * ampRight H B F x) :
    ampIncl H' B F (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts y) =
      ampLeft H' B F (V.embCompacts k) * ampRight H' B F x := by
  obtain ⟨R, rfl⟩ := AsymptoticAlgebra.mk_surjective x
  have hy' : y = AsymptoticAlgebra.mk _ (ampPath H B F k R) :=
    ampIncl_injective H B F (hy.trans (ampIncl_mk_ampPath H B F k R).symm)
  rw [hy', map_embCompacts_mk_ampPath, ampIncl_mk_ampPath]

omit [TopologicalSpace.SeparableSpace H] in
lemma isClosed_range_ampIncl : IsClosed (Set.range (ampIncl H B F)) :=
  ((ampIncl H B F).isometry (ampIncl_injective H B F)).isClosedEmbedding.isClosed_range

/-- Graded ⋆-homomorphisms out of `𝒦_A(H ⊗ A)` are determined by their values on the
`J(k ⊗̂ a)`. -/
theorem hom_ext_ampJ {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {f g : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ E}
    (h : ∀ (k : 𝒦[ℂ](H)) (a : A), f (ampJ H A (MaxGradedTensor.tmul k a)) =
      g (ampJ H A (MaxGradedTensor.tmul k a))) : f = g := by
  have key : f.comp (ampJ H A) = g.comp (ampJ H A) := MaxGradedTensor.hom_ext h
  refine GradedHom.ext fun T => ?_
  obtain ⟨z, rfl⟩ := (ampJ_bijective H A).2 T
  exact DFunLike.congr_fun key z

/-! ### Amplification of an unsuspended asymptotic morphism -/

section Unsuspended

variable {A' : Type*} [NonUnitalCStarAlgebra A'] [Grading A']
variable {A B F}

/-- `k ⊗̂ a ↦ [t ↦ k ⊗̂ R_a(t)]` with values in `𝔄 𝓛_B(H ⊗ F)`, for an asymptotic morphism
`ρ : A' → 𝔄 𝒦_B(F)` with `ρ(a) = [R_a]`. The source algebra `A'` is an arbitrary graded
C⋆-algebra (for instance `𝒮 ⊗̂ A`). -/
def ampAux (ρ : A' →⋆ᵍ 𝔄 𝒦[B](F)) : MaxGradedTensor 𝒦[ℂ](H) A' →⋆ᵍ 𝔄 𝓛[B](H ⊗ᴴ[B] F) :=
  MaxGradedTensor.lift (ampLeft H B F) ((ampRight H B F).comp ρ)
    ((gradedCommute_ampLeft_ampRight H B F).comp (GradedHom.id _) ρ)

lemma ampAux_tmul (ρ : A' →⋆ᵍ 𝔄 𝒦[B](F)) (k : 𝒦[ℂ](H)) (a : A') :
    ampAux H ρ (MaxGradedTensor.tmul k a) = ampLeft H B F k * ampRight H B F (ρ a) :=
  MaxGradedTensor.lift_tmul (ampLeft H B F) ((ampRight H B F).comp ρ) _ k a

theorem ampAux_mem_range (ρ : A' →⋆ᵍ 𝔄 𝒦[B](F)) (z : MaxGradedTensor 𝒦[ℂ](H) A') :
    ampAux H ρ z ∈ Set.range (ampIncl H B F) :=
  MaxGradedTensor.lift_mem (ampLeft H B F) ((ampRight H B F).comp ρ) _
    (NonUnitalStarAlgHom.range (ampIncl H B F).toNonUnitalStarAlgHom)
    (isClosed_range_ampIncl H B F) (fun k a => ampLeft_mul_ampRight_mem H B F k (ρ a)) z

/-- `k ⊗̂ a ↦ [t ↦ k ⊗̂ R_a(t)]` with values in `𝔄 𝒦_B(H ⊗ F)`. -/
theorem exists_ampAux_factor (ρ : A' →⋆ᵍ 𝔄 𝒦[B](F)) :
    ∃ χ : MaxGradedTensor 𝒦[ℂ](H) A' →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F),
      (ampIncl H B F).comp χ = ampAux H ρ :=
  AsymptoticAlgebra.exists_map_comp_eq (A := MaxGradedTensor 𝒦[ℂ](H) A')
    (𝒦[B](H ⊗ᴴ[B] F)).incl (ClosedStarIdeal.incl_injective _) (ampAux H ρ)
    (ampAux_mem_range H ρ)

/-- Vault `compact_operator_amplification`, part 2 (existence of `ρ_H`). -/
theorem exists_amp (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) :
    ∃ ρH : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F),
      (ampIncl H B F).comp (ρH.comp (ampJ H A)) = ampAux H ρ := by
  have h0 : ∃ χ : MaxGradedTensor 𝒦[ℂ](H) A →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F),
      (ampIncl H B F).comp χ = ampAux H ρ := exists_ampAux_factor (A' := A) H ρ
  obtain ⟨χ, hχ⟩ := h0
  refine ⟨χ.comp (gradedHomInverse (ampJ H A) (ampJ_bijective H A)), GradedHom.ext fun z => ?_⟩
  have h1 : gradedHomInverse (ampJ H A) (ampJ_bijective H A) (ampJ H A z) = z :=
    gradedHomInverse_apply _ _ z
  have h2 : ampIncl H B F (χ z) = ampAux H ρ z :=
    (GradedHom.comp_apply (ampIncl H B F) χ z).symm.trans (DFunLike.congr_fun hχ z)
  have h3 : ((ampIncl H B F).comp ((χ.comp (gradedHomInverse (ampJ H A)
      (ampJ_bijective H A))).comp (ampJ H A))) z = ampIncl H B F (χ
        (gradedHomInverse (ampJ H A) (ampJ_bijective H A) (ampJ H A z))) := rfl
  exact h3.trans ((congrArg (fun w => ampIncl H B F (χ w)) h1).trans h2)

/-- The **amplification** `ρ_H : 𝒦_A(H ⊗ A) → 𝔄 𝒦_B(H ⊗ F)` of an asymptotic morphism
`ρ : A → 𝔄 𝒦_B(F)`, with `ρ_H(J(k ⊗̂ a)) = [t ↦ k ⊗̂ R_a(t)]`. -/
def amp (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F) :=
  (exists_amp H ρ).choose

theorem ampIncl_comp_amp_comp_ampJ (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) :
    (ampIncl H B F).comp ((amp H ρ).comp (ampJ H A)) = ampAux H ρ :=
  (exists_amp H ρ).choose_spec

/-- `ρ_H(J(k ⊗̂ a)) = [t ↦ k ⊗̂ R_a(t)]`. -/
theorem amp_ampJ_tmul (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) (k : 𝒦[ℂ](H)) (a : A) :
    ampIncl H B F (amp H ρ (ampJ H A (MaxGradedTensor.tmul k a))) =
      ampLeft H B F k * ampRight H B F (ρ a) := by
  have h := DFunLike.congr_fun (ampIncl_comp_amp_comp_ampJ H ρ) (MaxGradedTensor.tmul k a)
  simpa only [GradedHom.comp_apply, ampAux_tmul] using h

/-- Uniqueness of the amplification. -/
theorem amp_unique (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) (ρH : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F))
    (h : ∀ (k : 𝒦[ℂ](H)) (a : A), ampIncl H B F (ρH (ampJ H A (MaxGradedTensor.tmul k a))) =
      ampLeft H B F k * ampRight H B F (ρ a)) : ρH = amp H ρ :=
  hom_ext_ampJ H A fun k a =>
    ampIncl_injective H B F ((h k a).trans (amp_ampJ_tmul H ρ k a).symm)

variable {H H'} in
/-- Naturality of the amplification for an even isometry `V : H → H'`:
`ρ_{H'} ∘ Ad(V ⊗ 1_A) = 𝔄(Ad(V ⊗ 1_F)) ∘ ρ_H`. -/
theorem amp_naturality (ρ : A →⋆ᵍ 𝔄 𝒦[B](F)) (V : EvenIsometry ℂ H H') :
    (amp H' ρ).comp (HilbTensor.isometryTensor A A V).embCompacts =
      (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts).comp (amp H ρ) :=
  hom_ext_ampJ H A fun k a => ampIncl_injective H' B F (by
    have hJ : (HilbTensor.isometryTensor A A V).embCompacts
        (ampJ H A (MaxGradedTensor.tmul k a)) =
        ampJ H' A (MaxGradedTensor.tmul (V.embCompacts k) a) :=
      (DFunLike.congr_fun (ampJ_naturality A V) (MaxGradedTensor.tmul k a)).symm.trans
        (congrArg (ampJ H' A) (MaxGradedTensor.map_tmul _ _ k a))
    exact (congrArg (fun w => ampIncl H' B F (amp H' ρ w)) hJ).trans
      ((amp_ampJ_tmul H' ρ (V.embCompacts k) a).trans
        (ampIncl_map_embCompacts B F V k (ρ a) _ (amp_ampJ_tmul H ρ k a)).symm))

/-- The amplification of a constant asymptotic morphism: if `ρ = c ∘ ψ` for a graded
⋆-homomorphism `ψ : A → 𝒦_B(F)`, then `ρ_H = c ∘ ψ_H` with `ψ_H ∘ J = Q ∘ (id ⊗̂ ψ)`. -/
theorem amp_const (ψ : A →⋆ᵍ 𝒦[B](F)) (ψH : 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝒦[B](H ⊗ᴴ[B] F))
    (h : ψH.comp (ampJ H A) = (ampQ H B F).comp (MaxGradedTensor.map (GradedHom.id _) ψ)) :
    amp H ((AsymptoticAlgebra.const 𝒦[B](F)).comp ψ) =
      (AsymptoticAlgebra.const 𝒦[B](H ⊗ᴴ[B] F)).comp ψH :=
  (amp_unique H _ _ fun k a => by
    have h1 : ψH (ampJ H A (MaxGradedTensor.tmul k a)) =
        ampQ H B F (MaxGradedTensor.tmul k (ψ a)) :=
      (DFunLike.congr_fun h (MaxGradedTensor.tmul k a)).trans
        (congrArg (ampQ H B F) (MaxGradedTensor.map_tmul _ _ k a))
    have e1 : AsymptoticAlgebra.const _ (ψH (ampJ H A (MaxGradedTensor.tmul k a))) =
        AsymptoticAlgebra.mk _ (ampPath H B F k (BoundedContinuousFunction.const Ray (ψ a))) :=
      (congrArg (AsymptoticAlgebra.const _) h1).trans ((asymp_const_eq_mk _).trans
        (congrArg (AsymptoticAlgebra.mk _) (BoundedContinuousFunction.ext fun _ => rfl)))
    have e2 : AsymptoticAlgebra.const _ (ψ a) =
        AsymptoticAlgebra.mk _ (BoundedContinuousFunction.const Ray (ψ a)) :=
      asymp_const_eq_mk _
    exact (congrArg (ampIncl H B F) e1).trans ((ampIncl_mk_ampPath H B F k _).trans
      (congrArg (fun w => ampLeft H B F k * ampRight H B F w) e2.symm))).symm

end Unsuspended

/-! ### The regrouping `𝒮 ⊗̂ (𝒦(H) ⊗̂ A) → 𝒦_{𝒮 ⊗̂ A}(H ⊗ (𝒮 ⊗̂ A))` -/

section SuspendedConstruction

variable {B F}
variable [PartialOrder (MaxGradedTensor 𝒮 A)] [StarOrderedRing (MaxGradedTensor 𝒮 A)]

local notation "𝒮A" => MaxGradedTensor 𝒮 A

/-- `f ↦ 1 ⊗̂ ((f ⊗̂ 1) ·)` on `H ⊗ (𝒮 ⊗̂ A)`. -/
def suspφ : 𝒮 →⋆ᵍ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  (HilbTensor.oneTensor 𝒮A H 𝒮A).comp (ampMulLeft 𝒮 A)

/-- `k ↦ k ⊗ 1` on `H ⊗ (𝒮 ⊗̂ A)`. -/
def suspα : 𝒦[ℂ](H) →⋆ᵍ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  (HilbTensor.tensorOne 𝒮A H 𝒮A).comp (𝒦[ℂ](H)).incl

/-- `a ↦ 1 ⊗̂ ((1 ⊗̂ a) ·)` on `H ⊗ (𝒮 ⊗̂ A)`. -/
def suspβ : A →⋆ᵍ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  (HilbTensor.oneTensor 𝒮A H 𝒮A).comp (ampMulRight 𝒮 A)

omit [TopologicalSpace.SeparableSpace H] [PartialOrder A] [StarOrderedRing A] in
lemma gradedCommute_suspα_suspβ : GradedHom.GradedCommute (suspα H A) (suspβ H A) :=
  (HilbTensor.gradedCommute_tensorOne_oneTensor 𝒮A H 𝒮A).comp (𝒦[ℂ](H)).incl (ampMulRight 𝒮 A)

omit [TopologicalSpace.SeparableSpace H] [PartialOrder A] [StarOrderedRing A] in
lemma gradedCommute_suspα_suspφ : GradedHom.GradedCommute (suspα H A) (suspφ H A) :=
  (HilbTensor.gradedCommute_tensorOne_oneTensor 𝒮A H 𝒮A).comp (𝒦[ℂ](H)).incl (ampMulLeft 𝒮 A)

omit [TopologicalSpace.SeparableSpace H] [PartialOrder A] [StarOrderedRing A] in
lemma gradedCommute_suspφ_suspβ : GradedHom.GradedCommute (suspφ H A) (suspβ H A) :=
  (gradedCommute_ampMulLeft_ampMulRight (A₁ := 𝒮) (A₂ := A)).map (HilbTensor.oneTensor 𝒮A H 𝒮A)

/-- `k ⊗̂ a ↦ (k ⊗ 1)(1 ⊗̂ (1 ⊗̂ a))` on `H ⊗ (𝒮 ⊗̂ A)`. -/
def suspψ : MaxGradedTensor 𝒦[ℂ](H) A →⋆ᵍ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  MaxGradedTensor.lift (suspα H A) (suspβ H A) (gradedCommute_suspα_suspβ H A)

/-- `f ⊗̂ (k ⊗̂ a) ↦ (1 ⊗̂ (f ⊗̂ 1))(k ⊗ 1)(1 ⊗̂ (1 ⊗̂ a))` on `H ⊗ (𝒮 ⊗̂ A)`. -/
def suspΓ₀ : MaxGradedTensor 𝒮 (MaxGradedTensor 𝒦[ℂ](H) A) →⋆ᵍ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  MaxGradedTensor.lift (suspφ H A) (suspψ H A)
    (gradedCommute_lift_right (suspφ H A) (suspα H A) (suspβ H A) (gradedCommute_suspα_suspβ H A)
      (gradedCommute_suspα_suspφ H A).symm (gradedCommute_suspφ_suspβ H A))

omit [TopologicalSpace.SeparableSpace H] in
lemma susp_algebra {D : Type*} [NonUnitalRing D] (Φ Φ' K K0 K1 Bt L L' : D)
    (hc : Φ * K = K0 * Φ + K1 * Φ') (h : Φ * Bt = L) (h' : Φ' * Bt = L') :
    Φ * (K * Bt) = K0 * L + K1 * L' := by
  rw [← mul_assoc, hc, add_mul, mul_assoc, mul_assoc, h, h']

omit [TopologicalSpace.SeparableSpace H] [PartialOrder A] [StarOrderedRing A] in
lemma suspφ_mul_suspβ (f : 𝒮) (a : A) :
    suspφ H A f * suspβ H A a =
      HilbTensor.oneTensor 𝒮A H 𝒮A (leftMul (MaxGradedTensor.tmul f a)) :=
  (map_mul (HilbTensor.oneTensor 𝒮A H 𝒮A) _ _).symm.trans
    (congrArg (HilbTensor.oneTensor 𝒮A H 𝒮A) (ampMulLeft_mul_ampMulRight f a))

/-- `(1 ⊗̂ (f ⊗̂ 1))(k ⊗ 1)(1 ⊗̂ (1 ⊗̂ a)) = J(k₀ ⊗̂ (f ⊗̂ a)) + J(k₁ ⊗̂ (ε(f) ⊗̂ a))`. -/
lemma suspφ_mul_suspψ_tmul (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A) :
    suspφ H A f * suspψ H A (MaxGradedTensor.tmul k a) =
      ((ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.evenPart k) (MaxGradedTensor.tmul f a)) :
          𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) : 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) +
        ((ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.oddPart k)
          (MaxGradedTensor.tmul (grading f) a)) : 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) :
            𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) := by
  have e1 : suspψ H A (MaxGradedTensor.tmul k a) = suspα H A k * suspβ H A a :=
    MaxGradedTensor.lift_tmul (suspα H A) (suspβ H A) _ k a
  have e2 := susp_algebra (suspφ H A f) (suspφ H A (grading f)) (suspα H A k)
    (suspα H A (Grading.evenPart k)) (suspα H A (Grading.oddPart k)) (suspβ H A a) _ _
    ((gradedCommute_suspα_suspφ H A).mul_comm'' k f) (suspφ_mul_suspβ H A f a)
    (suspφ_mul_suspβ H A (grading f) a)
  have e3 := coe_ampJ_tmul H 𝒮A (Grading.evenPart k) (MaxGradedTensor.tmul f a)
  have e4 := coe_ampJ_tmul H 𝒮A (Grading.oddPart k) (MaxGradedTensor.tmul (grading f) a)
  exact (congrArg (fun w => suspφ H A f * w) e1).trans
    (e2.trans (congrArg₂ (· + ·) e3.symm e4.symm))

lemma suspφ_mul_suspψ_tmul_mem (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A) :
    suspφ H A f * suspψ H A (MaxGradedTensor.tmul k a) ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) := by
  have h := suspφ_mul_suspψ_tmul H A f k a
  have h3 := ((ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.evenPart k)
    (MaxGradedTensor.tmul f a))) + (ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.oddPart k)
      (MaxGradedTensor.tmul (grading f) a)))).2
  have h4 := h.trans (AddMemClass.coe_add _ _ _).symm
  exact (congrArg (· ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) h4).mpr h3

lemma suspφ_mul_suspψ_mem (f : 𝒮) (w : MaxGradedTensor 𝒦[ℂ](H) A) :
    suspφ H A f * suspψ H A w ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) := by
  let L : MaxGradedTensor 𝒦[ℂ](H) A →L[ℂ] 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
    (ContinuousLinearMap.mul ℂ 𝓛[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) (suspφ H A f)).comp
      (gradedHomCLM (suspψ H A))
  have hL : ∀ w, L w = suspφ H A f * suspψ H A w := fun w => rfl
  have hw : w ∈ (Submodule.span ℂ (Set.range fun p : 𝒦[ℂ](H) × A =>
      MaxGradedTensor.tmul p.1 p.2)).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact MaxGradedTensor.dense_span_tmul w
  have hm : L w ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
    map_mem_of_mem_closure_span (p := 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) (ClosedStarIdeal.isClosed _)
      L L.continuous (fun x hx => by
        obtain ⟨⟨k, a⟩, rfl⟩ := hx
        exact (congrArg (· ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) (hL _)).mpr
          (suspφ_mul_suspψ_tmul_mem H A f k a)) hw
  exact (congrArg (· ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)) (hL w)).mp hm

theorem suspΓ₀_mem (z : MaxGradedTensor 𝒮 (MaxGradedTensor 𝒦[ℂ](H) A)) :
    suspΓ₀ H A z ∈ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  MaxGradedTensor.lift_mem (suspφ H A) (suspψ H A) _
    (𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)).toNonUnitalStarSubalgebra (𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)).isClosed
    (suspφ_mul_suspψ_mem H A) z

/-- The regrouping `𝒮 ⊗̂ (𝒦(H) ⊗̂ A) → 𝒦_{𝒮 ⊗̂ A}(H ⊗ (𝒮 ⊗̂ A))`,
`f ⊗̂ (k ⊗̂ a) ↦ (-1)^{∂f ∂k} J(k ⊗̂ (f ⊗̂ a))`. -/
def suspΓ : MaxGradedTensor 𝒮 (MaxGradedTensor 𝒦[ℂ](H) A) →⋆ᵍ 𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A) :=
  (𝒦[𝒮A](H ⊗ᴴ[𝒮A] 𝒮A)).codRestrict (suspΓ₀ H A) (suspΓ₀_mem H A)

lemma suspΓ_tmul (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A) :
    suspΓ H A (MaxGradedTensor.tmul f (MaxGradedTensor.tmul k a)) =
      ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.evenPart k) (MaxGradedTensor.tmul f a)) +
        ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.oddPart k)
          (MaxGradedTensor.tmul (grading f) a)) :=
  Subtype.ext ((MaxGradedTensor.lift_tmul (suspφ H A) (suspψ H A) _ f
    (MaxGradedTensor.tmul k a)).trans (suspφ_mul_suspψ_tmul H A f k a))

theorem exists_ampSusp_aux (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) :
    ∃ dH : MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F),
      ∀ (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A),
        ampIncl H B F (dH (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
          ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
            ampLeft H B F (Grading.oddPart k) *
              ampRight H B F (d (MaxGradedTensor.tmul (grading f) a)) := by
  refine ⟨((amp H d).comp (suspΓ H A)).comp (MaxGradedTensor.map (GradedHom.id 𝒮)
    (gradedHomInverse (ampJ H A) (ampJ_bijective H A))), fun f k a => ?_⟩
  have e1 : MaxGradedTensor.map (GradedHom.id 𝒮)
      (gradedHomInverse (ampJ H A) (ampJ_bijective H A))
        (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))) =
      MaxGradedTensor.tmul f (MaxGradedTensor.tmul k a) :=
    (MaxGradedTensor.map_tmul (GradedHom.id 𝒮)
      (gradedHomInverse (ampJ H A) (ampJ_bijective H A)) f _).trans
      (congrArg (MaxGradedTensor.tmul f) (gradedHomInverse_apply _ _ _))
  have e2 : amp H d (suspΓ H A (MaxGradedTensor.tmul f (MaxGradedTensor.tmul k a))) =
      amp H d (ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.evenPart k)
        (MaxGradedTensor.tmul f a))) +
      amp H d (ampJ H 𝒮A (MaxGradedTensor.tmul (Grading.oddPart k)
        (MaxGradedTensor.tmul (grading f) a))) :=
    (congrArg (amp H d) (suspΓ_tmul H A f k a)).trans (map_add (amp H d) _ _)
  have e3 := amp_ampJ_tmul H d (Grading.evenPart k) (MaxGradedTensor.tmul f a)
  have e4 := amp_ampJ_tmul H d (Grading.oddPart k) (MaxGradedTensor.tmul (grading f) a)
  exact (congrArg (fun w => ampIncl H B F (amp H d (suspΓ H A w))) e1).trans
    ((congrArg (ampIncl H B F) e2).trans
      ((map_add (ampIncl H B F) _ _).trans (congrArg₂ (· + ·) e3 e4)))

end SuspendedConstruction

/-! ### Amplification of a suspended asymptotic morphism -/

section Suspended

variable {A B F}

theorem hom_ext_susp_aux {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {f g : MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ E}
    (h : ∀ (φ : 𝒮) (k : 𝒦[ℂ](H)) (a : A),
      f (MaxGradedTensor.tmul φ (ampJ H A (MaxGradedTensor.tmul k a))) =
        g (MaxGradedTensor.tmul φ (ampJ H A (MaxGradedTensor.tmul k a)))) (φ : 𝒮) :
    (gradedHomCLM f).comp ((ampTmulRight (A₁ := 𝒮) (A₂ := 𝒦[A](H ⊗ᴴ[A] A)) φ).comp
        (gradedHomCLM (ampJ H A))) =
      (gradedHomCLM g).comp ((ampTmulRight (A₁ := 𝒮) (A₂ := 𝒦[A](H ⊗ᴴ[A] A)) φ).comp
        (gradedHomCLM (ampJ H A))) :=
  clm_ext_tmul (A₁ := 𝒦[ℂ](H)) (A₂ := A) fun k a => by
    simp only [ContinuousLinearMap.comp_apply, gradedHomCLM_apply, ampTmulRight_apply]
    exact h φ k a

/-- Graded ⋆-homomorphisms out of `𝒮 ⊗̂ 𝒦_A(H ⊗ A)` are determined by their values on the
`f ⊗̂ J(k ⊗̂ a)`. -/
theorem hom_ext_susp {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]
    {f g : MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ E}
    (h : ∀ (φ : 𝒮) (k : 𝒦[ℂ](H)) (a : A),
      f (MaxGradedTensor.tmul φ (ampJ H A (MaxGradedTensor.tmul k a))) =
        g (MaxGradedTensor.tmul φ (ampJ H A (MaxGradedTensor.tmul k a)))) : f = g :=
  MaxGradedTensor.hom_ext (A := 𝒮) (B := 𝒦[A](H ⊗ᴴ[A] A)) fun φ T => by
    have hs : ∃ z, ampJ H A z = T := (ampJ_bijective H A).2 T
    obtain ⟨z, hz⟩ := hs
    have key' := DFunLike.congr_fun (hom_ext_susp_aux H h φ) z
    have key'' : f (MaxGradedTensor.tmul φ (ampJ H A z)) =
        g (MaxGradedTensor.tmul φ (ampJ H A z)) := key'
    exact (congrArg (fun w => f (MaxGradedTensor.tmul φ w)) hz).symm.trans
      (key''.trans (congrArg (fun w => g (MaxGradedTensor.tmul φ w)) hz))

/-- Vault `compact_operator_amplification`, part 2 (existence of `d_H`). -/
theorem exists_ampSusp (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) :
    ∃ dH : MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F),
      ∀ (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A),
        ampIncl H B F (dH (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
          ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
            ampLeft H B F (Grading.oddPart k) *
              ampRight H B F (d (MaxGradedTensor.tmul (grading f) a)) := by
  let _ : PartialOrder (MaxGradedTensor 𝒮 A) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (MaxGradedTensor 𝒮 A) := CStarAlgebra.spectralOrderedRing _
  exact exists_ampSusp_aux H A d

/-- The **amplification** `d_H : 𝒮 ⊗̂ 𝒦_A(H ⊗ A) → 𝔄 𝒦_B(H ⊗ F)` of a suspended asymptotic
morphism `d : 𝒮 ⊗̂ A → 𝔄 𝒦_B(F)`, with
`d_H(f ⊗̂ J(k ⊗̂ a)) = (-1)^{∂f ∂k} [t ↦ k ⊗̂ R_{f,a}(t)]` on homogeneous `f, k`. -/
def ampSusp (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) :
    MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F) :=
  (exists_ampSusp H d).choose

/-- The defining formula of `d_H`, for all `f, k, a` (`k₀, k₁` the even and odd parts of `k`). -/
theorem ampSusp_tmul_J (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) (f : 𝒮) (k : 𝒦[ℂ](H))
    (a : A) :
    ampIncl H B F (ampSusp H d (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
      ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
        ampLeft H B F (Grading.oddPart k) *
          ampRight H B F (d (MaxGradedTensor.tmul (grading f) a)) :=
  (exists_ampSusp H d).choose_spec f k a

/-- Uniqueness of the suspended amplification. -/
theorem ampSusp_unique (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F))
    (dH : MaxGradedTensor 𝒮 𝒦[A](H ⊗ᴴ[A] A) →⋆ᵍ 𝔄 𝒦[B](H ⊗ᴴ[B] F))
    (h : ∀ (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A),
      ampIncl H B F (dH (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
        ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
          ampLeft H B F (Grading.oddPart k) *
            ampRight H B F (d (MaxGradedTensor.tmul (grading f) a))) :
    dH = ampSusp H d :=
  hom_ext_susp H fun f k a =>
    ampIncl_injective H B F ((h f k a).trans (ampSusp_tmul_J H d f k a).symm)

theorem ampSusp_tmul_J_even (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) {f : 𝒮} (hf : IsEven f)
    (k : 𝒦[ℂ](H)) (a : A) :
    ampIncl H B F (ampSusp H d (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a)))) =
      ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul f a)) := by
  have h := ampSusp_tmul_J H d f k a
  have h2 : ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
      ampLeft H B F (Grading.oddPart k) *
        ampRight H B F (d (MaxGradedTensor.tmul (grading f) a)) =
      ampLeft H B F (Grading.evenPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) +
      ampLeft H B F (Grading.oddPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) :=
    congrArg (fun g => ampLeft H B F (Grading.evenPart k) *
      ampRight H B F (d (MaxGradedTensor.tmul f a)) + ampLeft H B F (Grading.oddPart k) *
        ampRight H B F (d (MaxGradedTensor.tmul g a))) hf
  have h3 : ampLeft H B F (Grading.evenPart k) + ampLeft H B F (Grading.oddPart k) =
      ampLeft H B F k :=
    (map_add (ampLeft H B F) _ _).symm.trans
      (congrArg (ampLeft H B F) (Grading.evenPart_add_oddPart k))
  exact h.trans (h2.trans ((add_mul _ _ _).symm.trans
    (congrArg (· * ampRight H B F (d (MaxGradedTensor.tmul f a))) h3)))

theorem ampSusp_tmul_J_odd (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) {f : 𝒮} (hf : IsOdd f)
    (k : 𝒦[ℂ](H)) (a : A) :
    ampIncl H B F (ampSusp H d (MaxGradedTensor.tmul f
        (ampJ H A (MaxGradedTensor.tmul (grading k) a)))) =
      ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul f a)) := by
  have h := ampSusp_tmul_J H d f (grading k) a
  have h2 := congrArg₂ (fun u v => ampLeft H B F u *
      ampRight H B F (d (MaxGradedTensor.tmul f a)) + ampLeft H B F v *
        ampRight H B F (d (MaxGradedTensor.tmul (grading f) a)))
    (Grading.evenPart_grading k) (Grading.oddPart_grading k)
  have h2' := congrArg (fun g => ampLeft H B F (Grading.evenPart k) *
      ampRight H B F (d (MaxGradedTensor.tmul f a)) + ampLeft H B F (-Grading.oddPart k) *
        ampRight H B F (d (MaxGradedTensor.tmul g a))) hf.grading_eq
  have h4 : ampLeft H B F (-Grading.oddPart k) *
      ampRight H B F (d (MaxGradedTensor.tmul (-f) a)) =
      ampLeft H B F (Grading.oddPart k) * ampRight H B F (d (MaxGradedTensor.tmul f a)) :=
    (congrArg₂ (· * ·) (map_neg (ampLeft H B F) (Grading.oddPart k))
      ((congrArg (fun x => ampRight H B F (d x)) (MaxGradedTensor.neg_tmul f a)).trans
        ((congrArg (ampRight H B F) (map_neg d _)).trans (map_neg (ampRight H B F) _)))).trans
      (neg_mul_neg _ _)
  have h3 : ampLeft H B F (Grading.evenPart k) + ampLeft H B F (Grading.oddPart k) =
      ampLeft H B F k :=
    (map_add (ampLeft H B F) _ _).symm.trans
      (congrArg (ampLeft H B F) (Grading.evenPart_add_oddPart k))
  exact h.trans (h2.trans (h2'.trans ((congrArg (_ + ·) h4).trans ((add_mul _ _ _).symm.trans
    (congrArg (· * ampRight H B F (d (MaxGradedTensor.tmul f a))) h3)))))

/-- `d_H ∘ (id ⊗̂ J) ∘ G` on elementary tensors `k ⊗̂ (f ⊗̂ a)`. -/
theorem ampSusp_leftComm_tmul (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) (k : 𝒦[ℂ](H)) (f : 𝒮)
    (a : A) :
    ampIncl H B F (ampSusp H d (MaxGradedTensor.map (GradedHom.id 𝒮) (ampJ H A)
      (MaxGradedTensor.leftComm 𝒦[ℂ](H) 𝒮 A
        (MaxGradedTensor.tmul k (MaxGradedTensor.tmul f a))))) =
      ampAux H d (MaxGradedTensor.tmul k (MaxGradedTensor.tmul f a)) := by
  have e1 := MaxGradedTensor.leftComm_tmul k f a
  have e2 : MaxGradedTensor.map (GradedHom.id 𝒮) (ampJ H A)
      (MaxGradedTensor.tmul (Grading.evenPart f) (MaxGradedTensor.tmul k a) +
        MaxGradedTensor.tmul (Grading.oddPart f) (MaxGradedTensor.tmul (grading k) a)) =
      MaxGradedTensor.tmul (Grading.evenPart f) (ampJ H A (MaxGradedTensor.tmul k a)) +
        MaxGradedTensor.tmul (Grading.oddPart f)
          (ampJ H A (MaxGradedTensor.tmul (grading k) a)) :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (MaxGradedTensor.map_tmul _ _ _ _)
      (MaxGradedTensor.map_tmul _ _ _ _))
  have e3 : ampIncl H B F (ampSusp H d
      (MaxGradedTensor.tmul (Grading.evenPart f) (ampJ H A (MaxGradedTensor.tmul k a)) +
        MaxGradedTensor.tmul (Grading.oddPart f)
          (ampJ H A (MaxGradedTensor.tmul (grading k) a)))) =
      ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul (Grading.evenPart f) a)) +
        ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul (Grading.oddPart f) a)) :=
    ((congrArg (ampIncl H B F) (map_add (ampSusp H d) _ _)).trans
      (map_add (ampIncl H B F) _ _)).trans (congrArg₂ (· + ·)
        (ampSusp_tmul_J_even H d (Grading.isEven_evenPart f) k a)
        (ampSusp_tmul_J_odd H d (Grading.isOdd_oddPart f) k a))
  have e4 : ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul (Grading.evenPart f) a)) +
      ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul (Grading.oddPart f) a)) =
      ampLeft H B F k * ampRight H B F (d (MaxGradedTensor.tmul f a)) :=
    (mul_add _ _ _).symm.trans (congrArg (ampLeft H B F k * ·)
      ((map_add (ampRight H B F) _ _).symm.trans (congrArg (ampRight H B F)
        ((map_add d _ _).symm.trans (congrArg d
          ((MaxGradedTensor.add_tmul _ _ a).symm.trans
            (congrArg (MaxGradedTensor.tmul · a) (Grading.evenPart_add_oddPart f))))))))
  exact (congrArg (fun w => ampIncl H B F (ampSusp H d
    (MaxGradedTensor.map (GradedHom.id 𝒮) (ampJ H A) w))) e1).trans
    ((congrArg (fun w => ampIncl H B F (ampSusp H d w)) e2).trans
      (e3.trans (e4.trans (ampAux_tmul H d k (MaxGradedTensor.tmul f a)).symm)))

/-- The vault's construction of `d_H`: through the signed regrouping
`G : 𝒦(H) ⊗̂ (𝒮 ⊗̂ A) ≅ 𝒮 ⊗̂ (𝒦(H) ⊗̂ A)` it is the amplification of `d`, regarded as an
unsuspended asymptotic morphism of the algebra `𝒮 ⊗̂ A`. (Nested tensor products.) -/
theorem ampSusp_comp_leftComm (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F)) :
    (ampIncl H B F).comp ((ampSusp H d).comp
      ((MaxGradedTensor.map (GradedHom.id 𝒮) (ampJ H A)).comp
        (MaxGradedTensor.leftComm 𝒦[ℂ](H) 𝒮 A))) = ampAux H d :=
  MaxGradedTensor.hom_ext fun k w => by
    have key : (gradedHomCLM ((ampIncl H B F).comp ((ampSusp H d).comp
        ((MaxGradedTensor.map (GradedHom.id 𝒮) (ampJ H A)).comp
          (MaxGradedTensor.leftComm 𝒦[ℂ](H) 𝒮 A))))).comp
          (ampTmulRight (A₁ := 𝒦[ℂ](H)) (A₂ := MaxGradedTensor 𝒮 A) k) =
        (gradedHomCLM (ampAux H d)).comp
          (ampTmulRight (A₁ := 𝒦[ℂ](H)) (A₂ := MaxGradedTensor 𝒮 A) k) :=
      clm_ext_tmul (A₁ := 𝒮) (A₂ := A) fun f a => ampSusp_leftComm_tmul H d k f a
    exact DFunLike.congr_fun key w

variable {H H'} in
theorem ampJ_naturality_apply (V : EvenIsometry ℂ H H') (k : 𝒦[ℂ](H)) (a : A) :
    (HilbTensor.isometryTensor A A V).embCompacts (ampJ H A (MaxGradedTensor.tmul k a)) =
      ampJ H' A (MaxGradedTensor.tmul (V.embCompacts k) a) :=
  (DFunLike.congr_fun (ampJ_naturality A V) (MaxGradedTensor.tmul k a)).symm.trans
    (congrArg (ampJ H' A) (MaxGradedTensor.map_tmul _ _ k a))

variable {H H'} in
/-- `ampIncl_map_embCompacts` for a sum of two elementary classes. -/
theorem ampIncl_map_embCompacts₂ (V : EvenIsometry ℂ H H') (k k' : 𝒦[ℂ](H))
    (x x' : 𝔄 𝒦[B](F)) (y : 𝔄 𝒦[B](H ⊗ᴴ[B] F))
    (hy : ampIncl H B F y =
      ampLeft H B F k * ampRight H B F x + ampLeft H B F k' * ampRight H B F x') :
    ampIncl H' B F (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts y) =
      ampLeft H' B F (V.embCompacts k) * ampRight H' B F x +
        ampLeft H' B F (V.embCompacts k') * ampRight H' B F x' := by
  obtain ⟨y₁, hy₁⟩ := ampLeft_mul_ampRight_mem H B F k x
  obtain ⟨y₂, hy₂⟩ := ampLeft_mul_ampRight_mem H B F k' x'
  have hy' : y = y₁ + y₂ := ampIncl_injective H B F (hy.trans (by rw [map_add, hy₁, hy₂]))
  rw [hy', map_add, map_add, ampIncl_map_embCompacts B F V k x y₁ hy₁,
    ampIncl_map_embCompacts B F V k' x' y₂ hy₂]

variable {H H'} in
theorem ampSusp_naturality_apply (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F))
    (V : EvenIsometry ℂ H H') (f : 𝒮) (k : 𝒦[ℂ](H)) (a : A) :
    ampIncl H' B F (ampSusp H' d (MaxGradedTensor.tmul f
        ((HilbTensor.isometryTensor A A V).embCompacts
          (ampJ H A (MaxGradedTensor.tmul k a))))) =
      ampIncl H' B F (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts
        (ampSusp H d (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))))) := by
  have e1 := congrArg (fun w => ampIncl H' B F (ampSusp H' d (MaxGradedTensor.tmul f w)))
    (ampJ_naturality_apply V k a)
  have e2 : ampIncl H' B F (ampSusp H' d (MaxGradedTensor.tmul f
      (ampJ H' A (MaxGradedTensor.tmul (V.embCompacts k) a)))) =
      ampLeft H' B F (V.embCompacts (Grading.evenPart k)) *
          ampRight H' B F (d (MaxGradedTensor.tmul f a)) +
        ampLeft H' B F (V.embCompacts (Grading.oddPart k)) *
          ampRight H' B F (d (MaxGradedTensor.tmul (grading f) a)) := by
    exact (ampSusp_tmul_J H' d f (V.embCompacts k) a).trans
      (congrArg₂ (fun u v => ampLeft H' B F u * ampRight H' B F (d (MaxGradedTensor.tmul f a)) +
          ampLeft H' B F v * ampRight H' B F (d (MaxGradedTensor.tmul (grading f) a)))
        (gradedHom_map_evenPart V.embCompacts k).symm
        (gradedHom_map_oddPart V.embCompacts k).symm)
  have e3 := ampIncl_map_embCompacts₂ V (Grading.evenPart k) (Grading.oddPart k)
    (d (MaxGradedTensor.tmul f a)) (d (MaxGradedTensor.tmul (grading f) a)) _
    (ampSusp_tmul_J H d f k a)
  exact e1.trans (e2.trans e3.symm)

variable {H H'} in
/-- Naturality of the suspended amplification for an even isometry `V : H → H'`:
`d_{H'} ∘ (id ⊗̂ Ad(V ⊗ 1_A)) = 𝔄(Ad(V ⊗ 1_F)) ∘ d_H`. -/
theorem ampSusp_naturality (d : MaxGradedTensor 𝒮 A →⋆ᵍ 𝔄 𝒦[B](F))
    (V : EvenIsometry ℂ H H') :
    (ampSusp H' d).comp (MaxGradedTensor.map (GradedHom.id 𝒮)
        (HilbTensor.isometryTensor A A V).embCompacts) =
      (AsymptoticAlgebra.map (HilbTensor.isometryTensor B F V).embCompacts).comp (ampSusp H d) :=
  hom_ext_susp H fun f k a => ampIncl_injective H' B F (by
    have m1 : MaxGradedTensor.map (GradedHom.id 𝒮) (HilbTensor.isometryTensor A A V).embCompacts
        (MaxGradedTensor.tmul f (ampJ H A (MaxGradedTensor.tmul k a))) =
        MaxGradedTensor.tmul f ((HilbTensor.isometryTensor A A V).embCompacts
          (ampJ H A (MaxGradedTensor.tmul k a))) :=
      MaxGradedTensor.map_tmul (GradedHom.id 𝒮) (HilbTensor.isometryTensor A A V).embCompacts f
        (ampJ H A (MaxGradedTensor.tmul k a))
    exact (congrArg (fun w => ampIncl H' B F (ampSusp H' d w)) m1).trans
      (ampSusp_naturality_apply d V f k a))

end Suspended

end IndexTheory.KTheory

end
