/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.KTheory.Functoriality
public import IndexTheory.KTheory.ShortExact
public import IndexTheory.KTheory.KernelLifting

@[expose] public section

/-!
# Half-exactness of spectral K-theory

Vault: `statements/half_exactness_of_spectral_k_theory.md`,
`statements/k_theory_of_contractible_algebras.md` (item 1).

* `K.half_exact`: for a short exact sequence `0 → J → A → B → 0` of graded C⋆-algebras,
  `K(J) → K(A) → K(B)` is exact at `K(A)`. Steps 0 and 1 of the vault proof (`π_* ∘ ι_* = 0`,
  reduction to the ideal `ker π`) are proved here; Steps 2–4 are
  `K.exists_kernel_of_map_eq_zero` (`KernelLifting.lean`), which is proved by lifting the chain
  of moves from `π_* x` to `0` one move at a time instead of passing through the vault's
  `standard_form_theorem`.
* `K.map_zero`: the zero homomorphism induces the zero map, because `E ⊗_0 B` is the zero
  module (`InteriorTensor.eq_zero_of_apply_eq_zero`).

Plain version only.
-/

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules

open scoped RightActions

variable {J A B : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-! ### The interior tensor product along a zero action -/

section ZeroAction

open TensorProduct InteriorTensor

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] [CompleteSpace F]
  [GradedHilbertModule B F]
variable (ι : A →⋆ᵍ 𝓛[B](F))

/-- If `A` acts by zero on `F`, the form `⟨x₁ ⊗ y₁, x₂ ⊗ y₂⟩ = ⟨y₁, ι(⟨x₁, x₂⟩) y₂⟩` vanishes. -/
lemma _root_.IndexTheory.HilbertModules.InteriorTensor.tinner_eq_zero_of_apply_eq_zero
    (hι : ∀ a, ι a = 0) (z w : E ⊗[ℂ] F) :
    tinner ι z w = 0 := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [tinner_add_left, hz, hz', add_zero]
  | tmul x₁ y₁ =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => rw [tinner_add_right, hw, hw', add_zero]
    | tmul x₂ y₂ => rw [tinner_tmul, hι]; simp

/-- If `A` acts by zero on `F`, then `E ⊗_ι F` is the zero module (vault
`k_theory_of_contractible_algebras_proof`, part 1). -/
lemma _root_.IndexTheory.HilbertModules.InteriorTensor.eq_zero_of_apply_eq_zero
    (hι : ∀ a, ι a = 0) (u : E ⊗_[ι] F) : u = 0 := by
  induction u using induction_on ι with
  | hP => exact isClosed_eq continuous_id continuous_const
  | h q =>
    induction q using Alg.induction_on with | h z => ?_
    rw [← norm_eq_zero, norm_eq_sqrt_norm_inner, inner_toCompl, Alg.inner_mk,
      tinner_eq_zero_of_apply_eq_zero ι hι]
    simp

end ZeroAction

/-! ### The kernel of a surjection -/

namespace ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B}

/-- The preimage under `ι` of an element of `ker π`. -/
def kernelPreimage (h : ShortExact ι π) (y : Kernel π) : J :=
  Classical.choose (h.exists_of_apply_eq_zero (a := Kernel.incl π y) y.2)

lemma apply_kernelPreimage (h : ShortExact ι π) (y : Kernel π) :
    ι (h.kernelPreimage y) = Kernel.incl π y :=
  Classical.choose_spec (h.exists_of_apply_eq_zero (a := Kernel.incl π y) y.2)

/-- The inverse `ι₀⁻¹ : ker π → J` of the bijection `ι₀ : J → ker π`, `x ↦ ι x`; a graded
⋆-homomorphism (vault `half_exactness_of_spectral_k_theory_proof`, Step 1). -/
def kernelLift (h : ShortExact ι π) : Kernel π →⋆ᵍ J where
  toFun := h.kernelPreimage
  map_smul' c y := h.injective <| by
    change ι (h.kernelPreimage (c • y)) = ι (c • h.kernelPreimage y)
    rw [map_smul, apply_kernelPreimage, apply_kernelPreimage, map_smul]
  map_zero' := h.injective <| by rw [apply_kernelPreimage, map_zero, map_zero]
  map_add' y z := h.injective <| by
    rw [map_add, apply_kernelPreimage, apply_kernelPreimage, apply_kernelPreimage, map_add]
  map_mul' y z := h.injective <| by
    rw [map_mul, apply_kernelPreimage, apply_kernelPreimage, apply_kernelPreimage, map_mul]
  map_star' y := h.injective <| by
    rw [map_star, apply_kernelPreimage, apply_kernelPreimage, map_star]
  map_grading' y := h.injective <| by
    rw [GradedHom.map_grading, apply_kernelPreimage, apply_kernelPreimage,
      GradedHom.map_grading]

/-- `ι ∘ ι₀⁻¹ = ι'`. -/
lemma comp_kernelLift (h : ShortExact ι π) : ι.comp h.kernelLift = Kernel.incl π :=
  GradedHom.ext h.apply_kernelPreimage

end ShortExact

/-- The operator homomorphism of the pushforward of a cycle along `0` is zero, because
`E ⊗_0 B = 0`. -/
lemma Cycle.pushforward_zero_φ (x : Cycle A) : (x.pushforward (0 : A →⋆ᵍ B)).φ = 0 := by
  have hsub : ∀ u : (x.pushforward (0 : A →⋆ᵍ B)).E, u = 0 :=
    InteriorTensor.eq_zero_of_apply_eq_zero _ (fun a => by
      change leftMulHom ((0 : A →⋆ᵍ B) a) = 0
      rw [GradedHom.zero_apply, map_zero])
  exact GradedHom.ext fun f => Subtype.ext (Adjointable.ext fun e => (hsub _).trans (hsub _).symm)

namespace K

/-- Vault `k_theory_of_contractible_algebras`, item 1: the zero homomorphism induces the zero
map `K(A) → K(B)`: the module `E ⊗_0 B` is zero, so `0_*[E, φ] = [E ⊗_0 B, 0] = 0`. -/
@[simp] theorem map_zero : map (0 : A →⋆ᵍ B) = 0 := by
  refine AddMonoidHom.ext fun a => ?_
  induction a using K.ind with | h x => ?_
  have hx : x.pushforward (0 : A →⋆ᵍ B) = Cycle.zeroOn (x.pushforward (0 : A →⋆ᵍ B)).E :=
    congrArg (Cycle.mk (x.pushforward (0 : A →⋆ᵍ B)).E) x.pushforward_zero_φ
  rw [map_mk, hx, mk_zeroOn]
  rfl

/-- Vault `half_exactness_of_spectral_k_theory`: for a short exact sequence
`0 → J --ι--> A --π--> B → 0` of graded C⋆-algebras, the sequence
`K(J) --ι_*--> K(A) --π_*--> K(B)` is exact at `K(A)`. -/
theorem half_exact {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} (h : ShortExact ι π) :
    Function.Exact (map ι) (map π) := fun x => by
  constructor
  · -- Step 1: reduction to the ideal `ker π`
    intro hx
    obtain ⟨y, rfl⟩ := exists_kernel_of_map_eq_zero π h.surjective x hx
    exact ⟨map h.kernelLift y, by rw [← map_comp_apply, h.comp_kernelLift]⟩
  · -- Step 0: `π_* ∘ ι_* = (π ∘ ι)_* = 0`
    rintro ⟨y, rfl⟩
    rw [← map_comp_apply, h.comp_eq_zero, map_zero]
    rfl

end K

end IndexTheory.KTheory

end
