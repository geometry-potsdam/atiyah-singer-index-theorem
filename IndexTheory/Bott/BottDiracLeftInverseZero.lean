/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracFamilyForm
public import IndexTheory.Bott.BottFamily
public import IndexTheory.Bott.DiracBottIdentity
public import IndexTheory.Bott.CliffordFamilies

@[expose] public section

/-!
# The left-inverse identity for `l = 0`

Vault: `statements/bott_dirac_left_inverse.md` with `l = 0` (plain/complex version): for a
`0`-family `Θ` on `H`, `∂_δ(β^k Θ) = [Θ]_0` in `K(A)`, i.e.
`cliffDiracClass (cliffBottFamily k Θ) = cliffFamilyClass0 Θ` (`cliffDiracClass_cliffBottFamily`).

## Proof

We do not follow the vault's route through the family formula; instead the Bott family is
identified with the family `Ψ^θ` of the Dirac–Bott identity (`bottFamily`,
`Bott/DiracBottIdentity.lean`) for the cycle `(H ⊗ A, θ)`, `θ = cliffFamilyHom0 H A Θ`:
with the even unitary `U = 𝗃_{H ⊗ A} ∘ (1 ⊗ P⁻¹) : Λ_k ⊗ (H ⊗ A) ≅ Λ_{k+0} ⊗ (H ⊗ A)`
(`li0Unitary`; `P = pointUnitary : Λ_0 ⊗ F ≅ F`, `𝗃 = cliffBottSumTensor`),
* `U δ_j U⁻¹ = δ_j` (`li0Unitary_conj_cliffTensor`, from `cliffBottSumTensor_conj_cliffTensor`
  with `y = 0`), so `U` carries the Clifford system `cliffSystemOf k A (H ⊗ A)` to
  `cliffSystemOf (k + 0) A (H ⊗ A)` (`li0_map_cliffSystemOf`);
* `U Ψ^θ(f)(x) U⁻¹ = (β^k Θ)(f)(x)` (`li0_conj_bottFamily`, from `cliffBottSumHom_conj`).
Then the unitary invariance of the Dirac class (`diracClass_conj`) and the Dirac–Bott identity
(`diracClass_bottFamily`) give `∂_δ(β^k Θ) = ∂_δ(Ψ^θ) = [H ⊗ A, θ] = [Θ]_0`.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra
open Analysis.Exterior (V stdVec splitL splitR)

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

section Generic

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F]

variable (A F) in
/-- The even unitary `U = 𝗃_F ∘ (1 ⊗ P⁻¹) : Λ_k ⊗ F ≅ Λ_{k+0} ⊗ F`, with
`P = pointUnitary : Λ_0 ⊗ F ≅ F` and `𝗃_F = cliffBottSumTensor`. -/
def li0Unitary (k : ℕ) : EvenUnitary A (ExtH k ⊗ᴴ[A] F) (ExtH (k + 0) ⊗ᴴ[A] F) :=
  (HilbTensor.moduleUnitary A (ExtH k) (pointUnitary A F).symm).trans (cliffBottSumTensor A F k 0)

/-- `U (ĉ(v) ⊗ 1) U⁻¹ = ĉ(v) ⊗ 1`. -/
theorem li0Unitary_conj_cliffTensor (k : ℕ) (v : V k) :
    (li0Unitary A F k).conj (cliffTensor A F k v) = cliffTensor A F (k + 0) v := by
  have h1 : (HilbTensor.moduleUnitary A (ExtH k) (pointUnitary A F).symm).conj
      (cliffTensor A F k v) = cliffTensor A (ExtH 0 ⊗ᴴ[A] F) k v :=
    cliffBottModuleUnitary_conj_tensorOne _ _
  have h2 := cliffBottSumTensor_conj_cliffTensor (A := A) (F := F) v (0 : V 0)
  have h0 : cliffTensor A (ExtH 0 ⊗ᴴ[A] F) k v + HilbTensor.oneTensor A (ExtH k) (ExtH 0 ⊗ᴴ[A] F)
      (cliffTensor A F 0 0) = cliffTensor A (ExtH 0 ⊗ᴴ[A] F) k v := by
    rw [cliffTensor_dim_zero, map_zero]
    exact add_zero _
  rw [h0] at h2
  rw [li0Unitary, EvenUnitary.conj_trans, h1]
  exact h2.trans (congrArg (cliffTensor A F (k + 0)) (cliffBott_appendVec_zero v 0))

/-- `U (b_x ⋆ (1 ⊗̂ P φ P⁻¹)) U⁻¹ = 𝗃_F (b_x ⋆ (1 ⊗̂ φ)) 𝗃_F⁻¹`. -/
theorem li0Unitary_conj_cliffBottSumHom (k : ℕ) (x : V k)
    (φ : 𝒮 →⋆ᵍ 𝓛[A](ExtH 0 ⊗ᴴ[A] F)) (f : 𝒮) :
    (li0Unitary A F k).conj (cliffBottSumHom x ((pointUnitary A F).conj.comp φ) f) =
      (cliffBottSumTensor A F k 0).conj (cliffBottSumHom x φ f) := by
  have h := DFunLike.congr_fun (cliffBottSumHom_conj (pointUnitary A F).symm x
    ((pointUnitary A F).conj.comp φ)) f
  have hφ : (pointUnitary A F).symm.conj.comp ((pointUnitary A F).conj.comp φ) = φ :=
    GradedHom.ext fun g => EvenUnitary.conj_symm_conj _ _
  rw [hφ] at h
  rw [li0Unitary, EvenUnitary.conj_trans]
  exact congrArg (cliffBottSumTensor A F k 0).conj h

end Generic

section Family

variable {H : GHilb ℂ}

/-- `U` carries the Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` of `Λ_k ⊗ (H ⊗ A)` to the one of
`Λ_{k+0} ⊗ (H ⊗ A)`. -/
theorem li0_map_cliffSystemOf (k : ℕ) :
    (cliffSystemOf k A (H ⊗ᴴ[A] A)).map (li0Unitary A (H ⊗ᴴ[A] A) k).conj
      (EvenUnitary.conj_one' _) = cliffSystemOf (k + 0) A (H ⊗ᴴ[A] A) :=
  CliffordSystem.ext_δ (funext fun j => by
    rw [CliffordSystem.map_δ, cliffSystemOf_δ, cliffSystemOf_δ, map_smul,
      li0Unitary_conj_cliffTensor])

/-- The family `Ψ^θ` of the Dirac–Bott identity for `θ = cliffFamilyHom0 H A Θ`, at `x`, is
`b_x ⋆ (1 ⊗̂ P Θ(·)(0) P⁻¹)`. -/
theorem li0_bottFamily_apply (k : ℕ) (Θ : CliffFamily H A 0) (f : 𝒮) (x : V k) :
    bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k (cliffFamilyHom0 H A Θ) f x =
      cliffBottSumHom x ((pointUnitary A (H ⊗ᴴ[A] A)).conj.comp (cliffBottFiber Θ 0)) f := by
  rw [bottFamily_apply]
  exact DFunLike.congr_fun (gradedSum_congr _ _
    (GradedHom.ext fun g => bottAlpha_apply_eq_cliffBottLeft g x)
    (GradedHom.ext fun g => congrArg (HilbTensor.oneTensor A (ExtH k) (H ⊗ᴴ[A] A))
      (coe_cliffFamilyHom0 Θ g))) f

/-- `U Ψ^θ(f)(x) U⁻¹ = (β^k Θ)(f)(x)`, `θ = cliffFamilyHom0 H A Θ`. -/
theorem li0_conj_bottFamily (k : ℕ) (Θ : CliffFamily H A 0) (f : 𝒮) (x : V (k + 0)) :
    (li0Unitary A (H ⊗ᴴ[A] A) k).conj
        (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k (cliffFamilyHom0 H A Θ) f x) =
      cliffNatForm (cliffBottFamily k Θ) f x := by
  rw [li0_bottFamily_apply, li0Unitary_conj_cliffBottSumHom]
  change _ = cliffBottValueAt k Θ (splitL x) (splitR x) f
  rw [splitL_zero, cliffBott_V_zero_eq (splitR x) 0]
  rfl

/-- `Ad(U) ∘ β^k(θ)` is the natural form of `β^k Θ`, for `θ = Θ(0)` and `U = li0Unitary`. -/
theorem li0_map_bottFamily (k : ℕ) (Θ : CliffFamily H A 0) :
    (C0.map (li0Unitary A (H ⊗ᴴ[A] A) k).conj).comp
        (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k (cliffFamilyHom0 H A Θ)) =
      cliffNatForm (cliffBottFamily k Θ) :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => li0_conj_bottFamily k Θ f x

/-- The conjugated Bott family commutes (graded) with the conjugated Clifford system. -/
theorem li0_bottFamily_mem_commutant (k : ℕ) (θ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) (f : 𝒮) (x : V k) :
    (C0.map (li0Unitary A (H ⊗ᴴ[A] A) k).conj).comp
        (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ) f x ∈
      ((cliffSystemOf k A (H ⊗ᴴ[A] A)).map (li0Unitary A (H ⊗ᴴ[A] A) k).conj
        (EvenUnitary.conj_one' _)).commutant :=
  (cliffSystemOf k A (H ⊗ᴴ[A] A)).map_mem_commutant (li0Unitary A (H ⊗ᴴ[A] A) k).conj _
    (bottFamily_mem_commutant (F' := GHilb.of (H ⊗ᴴ[A] A)) θ f x)

/-- The conjugated Bott family has compact values. -/
theorem li0_bottFamily_mem_compacts (k : ℕ) (θ : 𝒮 →⋆ᵍ 𝒦[A](H ⊗ᴴ[A] A)) (f : 𝒮) (x : V k) :
    (C0.map (li0Unitary A (H ⊗ᴴ[A] A) k).conj).comp
        (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ) f x ∈
      𝒦[A](ExtH (k + 0) ⊗ᴴ[A] (H ⊗ᴴ[A] A)) := by
  have h := ((li0Unitary A (H ⊗ᴴ[A] A) k).toIsometry.embCompacts
    ⟨_, bottFamily_mem_compacts (F' := GHilb.of (H ⊗ᴴ[A] A)) θ f x⟩).2
  rwa [EvenUnitary.embCompacts_toIsometry] at h

/-- **Left-inverse identity for `l = 0`** (vault `bott_dirac_left_inverse`, `l = 0`): for a
`0`-family `Θ` on `H`, `∂_δ(β^k Θ) = [Θ]_0` in `K(A)`. -/
theorem cliffDiracClass_cliffBottFamily (k : ℕ) (Θ : CliffFamily H A 0) :
    cliffDiracClass (cliffBottFamily k Θ) = cliffFamilyClass0 Θ := by
  let U := li0Unitary A (H ⊗ᴴ[A] A) k
  let θ := cliffFamilyHom0 H A Θ
  have hc' := li0_bottFamily_mem_commutant k θ
  have hK' := li0_bottFamily_mem_compacts k θ
  have e1 := diracClass_conj (cliffSystemOf k A (H ⊗ᴴ[A] A)) U
    (bottFamily (F' := GHilb.of (H ⊗ᴴ[A] A)) k θ)
    (bottFamily_mem_commutant (F' := GHilb.of (H ⊗ᴴ[A] A)) θ)
    (bottFamily_mem_compacts (F' := GHilb.of (H ⊗ᴴ[A] A)) θ) hc' hK'
  have e2 := diracClass_bottFamily (k := k) (F' := GHilb.of (H ⊗ᴴ[A] A)) θ
  exact (CliffordSystem.diracClass_congr₂ (li0_map_cliffSystemOf k).symm
    (li0_map_bottFamily k Θ).symm _ _ hc' hK').trans
    (e1.trans e2)

end Family

end IndexTheory.Bott
