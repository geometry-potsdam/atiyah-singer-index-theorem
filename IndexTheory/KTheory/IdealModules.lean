/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.EssentialEmbedding
public import IndexTheory.KTheory.Functoriality
public import IndexTheory.KTheory.ShortExact

@[expose] public section

/-!
# Cycles whose pushforward vanishes come from the kernel

Vault: `statements/pushforward_along_surjections.md` (item 2),
`statements/ideal_valued_hilbert_modules.md`,
`proofs/half_exactness_of_spectral_k_theory_proof.md` (Step 4).

Let `π : A → B` be a graded ⋆-homomorphism with kernel `J = ker π`.

* `Cycle.pushforwardIso`: a model of the pushforward. If `j : E → G` satisfies
  `⟨j ξ, j η⟩ = ψ ⟨ξ, η⟩`, is even, the `j(ξ) b` span a dense subspace and `j` intertwines the
  operators of two cycles, then `ψ_*(E, φ) ≅ (G, φ_G)`.
* `nullSubmodule π E = N_π(E) = {e | e ⊗ b = 0 for all b}`, a closed graded submodule of `E`
  whose inner products lie in `J`.
* `IdealModule π E`: `N_π(E)` as a graded Hilbert `J`-module (`F_J` in the vault), and
  `IdealModule.compactsHom : 𝒦_A(N) → 𝒦_J(N_J)`.
* `exists_kernel_of_pushforward_op_eq_zero`: if `φ(f) ⊗ 1 = 0` for all `f`, the class of
  `(E, φ)` lies in the image of `K(J) → K(A)`.

Plain version only.
-/

open scoped RightActions CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules InteriorTensor MulOpposite

variable {A B : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- A model of the pushforward: if `j : E → G` satisfies `⟨j ξ, j η⟩ = ψ ⟨ξ, η⟩`, commutes with
the gradings, the `j(ξ) b` span a dense subspace of `G`, and `j` intertwines the operators of the
cycles `(E, φ)` and `(G, φ_G)`, then `ψ_*(E, φ) ≅ (G, φ_G)`, by `ξ ⊗ b ↦ j(ξ) b`. -/
def Cycle.pushforwardIso (ψ : A →⋆ᵍ B) (x : Cycle A) (y : Cycle B) (j : x.E →ₗ[ℂ] y.E)
    (hj : ∀ ξ η, ⟪j ξ, j η⟫_[B] = ψ ⟪ξ, η⟫_[A])
    (hγ : ∀ ξ, j (gradingOp A ξ) = gradingOp B (j ξ))
    (hdense : Dense (Submodule.span ℂ (Set.range fun p : x.E × B => j p.1 <• p.2) : Set y.E))
    (hop : ∀ f ξ, j (x.op f ξ) = y.op f (j ξ)) : (x.pushforward ψ).Iso y where
  U := InteriorTensor.pushUnitary (ψ := ψ) j hj hγ hdense
  conj f u := (InteriorTensor.pushUnitary_tensorOne j hj hγ hdense (x.op f) (y.op f)
    (hop f) u).symm

@[simp] lemma Cycle.pushforwardIso_tmul (ψ : A →⋆ᵍ B) (x : Cycle A) (y : Cycle B)
    (j : x.E →ₗ[ℂ] y.E) (hj : ∀ ξ η, ⟪j ξ, j η⟫_[B] = ψ ⟪ξ, η⟫_[A])
    (hγ : ∀ ξ, j (gradingOp A ξ) = gradingOp B (j ξ))
    (hdense : Dense (Submodule.span ℂ (Set.range fun p : x.E × B => j p.1 <• p.2) : Set y.E))
    (hop : ∀ f ξ, j (x.op f ξ) = y.op f (j ξ)) (ξ : x.E) (b : B) :
    (Cycle.pushforwardIso ψ x y j hj hγ hdense hop).U
      (InteriorTensor.tmul (leftMulHom.comp ψ) ξ b) = j ξ <• b :=
  InteriorTensor.pushUnitary_tmul j hj hγ hdense ξ b

/-! ### Simple tensors in `E ⊗_ψ B` -/

section Tensor

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

variable (ψ : A →⋆ᵍ B) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

/-- `⟨x ⊗ b, x' ⊗ b'⟩ = b⋆ ψ(⟨x, x'⟩) b'`. -/
lemma hinner_tmul_push (x x' : E) (b b' : B) :
    ⟪tmul (leftMulHom.comp ψ) x b, tmul (leftMulHom.comp ψ) x' b'⟫_[B] =
      star b * (ψ ⟪x, x'⟫_[A] * b') := by
  rw [hinner_tmul]; rfl

/-- The tensor product is balanced: `x a ⊗ b = x ⊗ ψ(a) b`. -/
lemma tmul_smul_op_left (x : E) (a : A) (b : B) :
    tmul (leftMulHom.comp ψ) (x <• a) b = tmul (leftMulHom.comp ψ) x (ψ a * b) :=
  hinner_ext_of_dense_span (A := B) (dense_span_tmul _) (by
    rintro _ ⟨⟨z, c⟩, rfl⟩
    rw [hinner_tmul_push, hinner_tmul_push, hinner_smul_op_right, map_mul, mul_assoc])

lemma norm_tmul_le (x : E) (b : B) : ‖tmul (leftMulHom.comp ψ) x b‖ ≤ ‖b‖ * ‖x‖ := by
  have h : ‖tmul (leftMulHom.comp ψ) x b‖ ^ 2 ≤ (‖b‖ * ‖x‖) ^ 2 :=
    calc ‖tmul (leftMulHom.comp ψ) x b‖ ^ 2 = ‖star b * (ψ ⟪x, x⟫_[A] * b)‖ := by
          rw [norm_sq_eq_norm_hinner (A := B), hinner_tmul_push]
      _ ≤ ‖star b‖ * (‖ψ ⟪x, x⟫_[A]‖ * ‖b‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖b‖ * (‖x‖ ^ 2 * ‖b‖) := by
          rw [norm_star, norm_sq_eq_norm_hinner (A := A)]
          gcongr
          exact ψ.norm_apply_le _
      _ = (‖b‖ * ‖x‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h

lemma continuous_tmul_left (b : B) :
    Continuous fun x : E => tmul (leftMulHom.comp ψ) x b :=
  AddMonoidHomClass.continuous_of_bound ((tmulₗ (leftMulHom.comp ψ) (E := E)).flip b) ‖b‖
    fun x => norm_tmul_le ψ x b

variable (E) in
/-- `N_ψ(E) = {e ∈ E | e ⊗ b = 0 for all b ∈ B}` (vault `pushforward_along_surjections`,
item 2), a closed graded submodule of `E`. -/
def nullSubmodule : HilbertSubmodule A E where
  toSubmodule :=
    { carrier := {e | ∀ b : B, tmul (leftMulHom.comp ψ) e b = 0}
      add_mem' := fun {e e'} he he' b => by rw [tmul_add_left, he, he', add_zero]
      zero_mem' := fun b => tmul_zero_left _ b
      smul_mem' := fun c e he b => by rw [tmul_smul_left, he, smul_zero] }
  isClosed := by
    have : {e : E | ∀ b : B, tmul (leftMulHom.comp ψ) e b = 0} =
        ⋂ b : B, {e : E | tmul (leftMulHom.comp ψ) e b = 0} := by
      ext e; simp only [Set.mem_iInter]; rfl
    change IsClosed {e : E | ∀ b : B, tmul (leftMulHom.comp ψ) e b = 0}
    rw [this]
    exact isClosed_iInter fun b => isClosed_eq (continuous_tmul_left ψ b) continuous_const
  smul_op_mem e he a b := by rw [tmul_smul_op_left]; exact he _
  gradingOp_mem e he b := by
    have h := gradingOp_tmul (leftMulHom.comp ψ) e (gradingOp B b)
    rw [he, map_zero, GradedHilbertModule.gradingOp_gradingOp] at h
    exact h.symm

lemma mem_nullSubmodule {e : E} :
    e ∈ (nullSubmodule ψ E).toSubmodule ↔ ∀ b : B, tmul (leftMulHom.comp ψ) e b = 0 := Iff.rfl

/-- The inner products with elements of `N_ψ(E)` lie in `ker ψ`. -/
lemma map_hinner_eq_zero {e : E} (he : e ∈ (nullSubmodule ψ E).toSubmodule) (e' : E) :
    ψ ⟪e', e⟫_[A] = 0 := by
  set c := ψ ⟪e', e⟫_[A]
  have h : star c * (c * star c) = 0 := by
    rw [← hinner_tmul_push ψ e' e c (star c), he, hinner_zero_right]
  have hd : (c * star c) * (c * star c) = 0 := by
    rw [mul_assoc, h, mul_zero]
  have hd0 : c * star c = 0 := by
    rw [← star_mul_self_eq_zero]
    simpa using hd
  exact mul_star_self_eq_zero.1 hd0

end Tensor

/-! ### `N_π(E)` as a Hilbert module over the kernel -/

section Ideal

variable (π : A →⋆ᵍ B) (E : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]

/-- `N_π(E)` regarded as a graded Hilbert module over `J = ker π` (`F_J` in vault
`ideal_valued_hilbert_modules`): the same space, with the action restricted to `J` and the
inner product regarded as `J`-valued. -/
def IdealModule : Type u := (nullSubmodule π E).toSubmodule

namespace IdealModule

variable {π E}

instance : NormedAddCommGroup (IdealModule π E) :=
  inferInstanceAs (NormedAddCommGroup (nullSubmodule π E).toSubmodule)
instance : NormedSpace ℂ (IdealModule π E) :=
  inferInstanceAs (NormedSpace ℂ (nullSubmodule π E).toSubmodule)
instance : CompleteSpace (IdealModule π E) :=
  inferInstanceAs (CompleteSpace (nullSubmodule π E).toSubmodule)

/-- The underlying element of `N_π(E)`. -/
def val (x : IdealModule π E) : (nullSubmodule π E).toSubmodule := x

/-- The inner product of `N_π(E)`, as an element of `ker π`. -/
def innerJ (x y : IdealModule π E) : Kernel π :=
  (GradedSubalgebra.equalizer π 0).of ⟪(x.val : E), (y.val : E)⟫_[A]
    (map_hinner_eq_zero π y.val.2 _)

instance : SMul (Kernel π)ᵐᵒᵖ (IdealModule π E) :=
  ⟨fun c x => (x.val <• Kernel.incl π c.unop : (nullSubmodule π E).toSubmodule)⟩

instance : Inner (Kernel π)ᵐᵒᵖ (IdealModule π E) := ⟨fun x y => op (innerJ x y)⟩

lemma inner_def (x y : IdealModule π E) : inner (Kernel π)ᵐᵒᵖ x y = op (innerJ x y) := rfl

lemma incl_innerJ (x y : IdealModule π E) :
    Kernel.incl π (innerJ x y) = ⟪x.val, y.val⟫_[A] := rfl

lemma incl_hinner (x y : IdealModule π E) :
    Kernel.incl π ⟪x, y⟫_[Kernel π] = ⟪x.val, y.val⟫_[A] := rfl

lemma val_smul_op (x : IdealModule π E) (c : Kernel π) :
    (x <• c).val = x.val <• Kernel.incl π c := rfl

private lemma hinner_self_nonneg' (x : (nullSubmodule π E).toSubmodule) : 0 ≤ ⟪x, x⟫_[A] :=
  (MulOpposite.op_nonneg (a := unop (inner Aᵐᵒᵖ x x))).mp CStarModule.inner_self_nonneg

/-- Vault `ideal_valued_hilbert_modules`, item 1: `N_π(E)` is a Hilbert `ker π`-module. -/
instance instCStarModule : CStarModule (Kernel π)ᵐᵒᵖ (IdealModule π E) where
  inner_add_right {x y z} := by
    rw [inner_def, inner_def, inner_def, ← op_add]
    congr 1
    exact GradedSubalgebra.incl_injective
      ((hinner_add_right x.val y.val z.val).trans
        (map_add (Kernel.incl π) (innerJ x y) (innerJ x z)).symm)
  inner_self_nonneg {x} := by
    rw [inner_def, MulOpposite.op_nonneg]
    refine (NonUnitalStarAlgHom.map_le_map_iff (Kernel.incl π)
      GradedSubalgebra.incl_injective).1 ?_
    rw [map_zero]
    exact hinner_self_nonneg' x.val
  inner_self {x} := by
    rw [inner_def, op_eq_zero_iff]
    constructor
    · intro h
      have h0 : ⟪x.val, x.val⟫_[A] = 0 := by
        rw [← incl_innerJ, h, map_zero]
      exact (CStarModule.inner_self (A := Aᵐᵒᵖ) (x := x.val)).mp
        (by rw [← op_hinner, h0, op_zero])
    · rintro rfl
      exact GradedSubalgebra.incl_injective
        ((hinner_zero_left (A := A) (0 : (nullSubmodule π E).toSubmodule)).trans
          (map_zero (Kernel.incl π)).symm)
  inner_op_smul_right {c x y} := by
    induction c using MulOpposite.rec' with | _ c => ?_
    change op (innerJ x (y <• c)) = op c * op (innerJ x y)
    rw [← op_mul]
    congr 1
    exact GradedSubalgebra.incl_injective
      ((hinner_smul_op_right x.val y.val (Kernel.incl π c)).trans
        (map_mul (Kernel.incl π) (innerJ x y) c).symm)
  inner_smul_right_complex {c x y} := by
    rw [inner_def, inner_def, ← op_smul]
    congr 1
    exact GradedSubalgebra.incl_injective
      ((hinner_smul_right x.val y.val c).trans
        (map_smul (Kernel.incl π) c (innerJ x y)).symm)
  star_inner x y := by
    rw [inner_def, inner_def, ← op_star]
    congr 1
    exact GradedSubalgebra.incl_injective
      ((map_star (Kernel.incl π) _).trans (star_hinner x.val y.val))
  norm_eq_sqrt_norm_inner_self x := by
    rw [inner_def, norm_op, ← GradedSubalgebra.norm_incl, incl_innerJ]
    exact norm_eq_sqrt_norm_hinner (A := A) x.val

/-- `N_π(E)` is a graded Hilbert `ker π`-module, with the grading operator of `E`. -/
instance instGradedHilbertModule : GradedHilbertModule (Kernel π) (IdealModule π E) where
  gradingOp := (gradingOp A :
    (nullSubmodule π E).toSubmodule →ₗ[ℂ] (nullSubmodule π E).toSubmodule)
  gradingOp_gradingOp x := GradedHilbertModule.gradingOp_gradingOp (A := A) x.val
  gradingOp_smul_op x c := by
    change gradingOp A (x.val <• Kernel.incl π c) = gradingOp A x.val <• Kernel.incl π (grading c)
    rw [GradedHilbertModule.gradingOp_smul_op, GradedHom.map_grading]
  hinner_gradingOp x y := GradedSubalgebra.incl_injective <| by
    change ⟪gradingOp A x.val, gradingOp A y.val⟫_[A] = Kernel.incl π (grading (innerJ x y))
    rw [GradedHilbertModule.hinner_gradingOp, GradedHom.map_grading, incl_innerJ]

/-! #### Operators -/

/-- Vault `ideal_valued_hilbert_modules`, item 2: an adjointable operator on the Hilbert
`A`-module `N_π(E)` is adjointable on the Hilbert `ker π`-module, with the same adjoint. -/
def opJ (T : 𝓛[A]((nullSubmodule π E).toSubmodule)) : 𝓛[Kernel π](IdealModule π E) :=
  ⟨fun x => T x, fun y => T.adjoint y, fun x y =>
    GradedSubalgebra.incl_injective (T.hinner_adjoint x y)⟩

@[simp] lemma opJ_apply (T : 𝓛[A]((nullSubmodule π E).toSubmodule)) (x : IdealModule π E) :
    opJ T x = T x := rfl

/-- `T ↦ T` as a linear map `𝓛_A(N) → 𝓛_J(N_J)`. -/
def opJₗ : 𝓛[A]((nullSubmodule π E).toSubmodule) →ₗ[ℂ] 𝓛[Kernel π](IdealModule π E) where
  toFun := opJ
  map_add' _ _ := Adjointable.ext fun _ => rfl
  map_smul' _ _ := Adjointable.ext fun _ => rfl

lemma norm_opJ (T : 𝓛[A]((nullSubmodule π E).toSubmodule)) : ‖opJ T‖ = ‖T‖ := by
  apply le_antisymm
  · change ‖(opJ T).toCLM‖ ≤ ‖T‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => T.norm_apply_le x
  · change ‖T.toCLM‖ ≤ ‖opJ T‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (opJ T).norm_apply_le x

lemma opJ_θ (x y : (nullSubmodule π E).toSubmodule) :
    opJ (θ A x y) = θ (Kernel π) (show IdealModule π E from x) (show IdealModule π E from y) :=
  Adjointable.ext fun _ => rfl

lemma opJ_mem_compacts {T : 𝓛[A]((nullSubmodule π E).toSubmodule)}
    (hT : T ∈ 𝒦[A]((nullSubmodule π E).toSubmodule)) :
    opJ T ∈ 𝒦[Kernel π](IdealModule π E) :=
  map_mem_of_mem_closure_span (p := compactOperators (Kernel π) (IdealModule π E)
      (IdealModule π E)) isClosed_compactOperators (opJₗ (π := π) (E := E))
    (AddMonoidHomClass.continuous_of_bound (opJₗ (π := π) (E := E)) 1 fun T => by
      rw [one_mul]; exact (norm_opJ T).le)
    (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      change opJ (θ A x y) ∈ _
      rw [opJ_θ]
      exact θ_mem_compactOperators _ _) hT

/-- Vault `ideal_valued_hilbert_modules`, item 2: `𝒦_A(N) → 𝒦_J(N_J)`, `T ↦ T`, a graded
⋆-homomorphism. -/
def compactsHom :
    𝒦[A]((nullSubmodule π E).toSubmodule) →⋆ᵍ 𝒦[Kernel π](IdealModule π E) where
  toFun T := ⟨opJ T, opJ_mem_compacts T.2⟩
  map_smul' _ _ := Subtype.ext (Adjointable.ext fun _ => rfl)
  map_zero' := Subtype.ext (Adjointable.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (Adjointable.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Adjointable.ext fun _ => rfl)
  map_star' _ := Subtype.ext (Adjointable.ext fun _ => rfl)
  map_grading' _ := Subtype.ext (Adjointable.ext fun _ => rfl)

end IdealModule

end Ideal

/-! ### Cycles with vanishing pushforward -/

/-- Vault `half_exactness_of_spectral_k_theory_proof`, Step 4 (`pushforward_along_surjections`,
item 2, and `ideal_valued_hilbert_modules`): a cycle `(E', φ')` over `A` with `φ'(f) ⊗ 1 = 0`
for all `f` comes from the ideal `ker π`: its restriction to `N_π(E')` is a cycle over
`ker π` whose pushforward along the inclusion is isomorphic to that restriction. -/
theorem exists_kernel_of_pushforward_op_eq_zero (π : A →⋆ᵍ B) (x' : Cycle A)
    (h : ∀ f, (x'.pushforward π).op f = 0) :
    ∃ w : K (Kernel π), K.map (Kernel.incl π) w = K.mk x' := by
  -- the ranges of the `φ'(f)` lie in `N_π(E')`
  have hN : ∀ f e, x'.op f e ∈ (nullSubmodule π x'.E).toSubmodule := fun f e b => by
    have := congrArg (fun T : 𝓛[B]((x'.pushforward π).E) => T (tmul (leftMulHom.comp π) e b))
      (h f)
    exact (tensorOne_tmul _ _ _ _).symm.trans this
  -- the restricted cycle `z`, and the cycle `w` over `ker π`
  set z := x'.restrict (nullSubmodule π x'.E) hN
  let w : Cycle (Kernel π) := ⟨GHilb.of (IdealModule π x'.E), IdealModule.compactsHom.comp z.φ⟩
  have i : (w.pushforward (Kernel.incl π)).Iso z :=
    Cycle.pushforwardIso (Kernel.incl π) w z
      (LinearMap.id : (nullSubmodule π x'.E).toSubmodule →ₗ[ℂ] _)
      (fun _ _ => rfl) (fun _ => rfl)
      (dense_span_smul_op_of_surjective fun x => ⟨x, rfl⟩) (fun _ _ => rfl)
  exact ⟨K.mk w, (K.mk_eq_mk.2 (.of_iso ⟨i⟩)).trans (K.mk_eq_mk.2 (x'.restrict_equiv _ hN))⟩

end IndexTheory.KTheory

end
