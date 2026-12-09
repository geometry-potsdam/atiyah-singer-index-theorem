/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.DiracFamilyForm
public import IndexTheory.Bott.DiracMorphism
public import IndexTheory.Bott.DiracConstruction
public import IndexTheory.Bott.CliffordFamilies

@[expose] public section

/-!
# The family formula for the Dirac morphism

Vault: `statements/dirac_asymptotic_morphism.md` (second paragraph, the family formula), with the
proof `proofs/dirac_asymptotic_morphism_proof.md` ("Comparison on families"). Plain (complex)
version only. This completes Milestone 1.

## Main statements

* `diracKMap_cliffFamilyClass`: for an `n`-family `Ψ` on a separable graded Hilbert space `H`,
  `(d_{n,A})_*[Ψ]_n = ∂_δ(Ψ)` (`cliffDiracClass Ψ`, the Dirac class for `δ_j = (i ĉ(e_j)) ⊗ 1` on
  `Λ_n ⊗ (H ⊗ A)`).
* `cliffDiracClass_eq_alphaHat`: `∂_δ(Ψ) = [α̂(χ_t)]_0` for every lift `(χ_t)` in `K^G` of the
  asymptotic graded sum `σ^{Ψ^♮}` of the parametrized Dirac construction (`k = n`, `l = 0`,
  `Y = ℝ⁰`) and every `t`.
* `diracKMap_cliffFamilyClass_eq_alphaHat`: the vault's family formula
  `(d_{n,A})_*[Ψ]_n = [α̂(χ_t)]_0`.

## Proof

* The unitary `W : H ⊗ (L²(ℝⁿ) ⊗ (Λ_n ⊗ A)) → L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A))` of the vault is
  `dffU`: the flip moving the trivially graded `L²(ℝⁿ)` in front of `H`, followed by `1 ⊗ 𝗌` with
  the flip `𝗌` of `H` past `Λ_n` (the flip of the Clifford bridge `κ_H`). Under
  `ρ = Ad W ∘ (1 ⊗̂ ·)` (`dffRho`) the Dirac calculus of `δ` on `Λ_n ⊗ A` becomes that of `δ'`
  on `Λ_n ⊗ (H ⊗ A)`
  (`dffRho_diracCalc`), and `M_h` becomes `M_{τ ∘ h}` with `τ = Ad 𝗌 ∘ (1 ⊗̂ ·)` (`dffRho_mulHom`).
* The bridge on elementary compacts: `Θ_H(J(k ⊗̂ a))(x) = (1 ⊗̂ (k ⊗ 1)) τ(a(x))`
  (`dff_cliffBridge_ampJ`, from the fibre formula `dff_famInv_ampJ` and `dff_cliffKappa_ampJ`).
* The signs (vault: "the Koszul sign of the flip of `H` past `Λ_n` cancels the sign in `(d)_H`"):
  `d_H(f ⊗̂ J(k ⊗̂ a)) = k₀ ⊗̂ d(f ⊗̂ a) + k₁ ⊗̂ d(εf ⊗̂ a)` (`ampSusp_tmul_J`), and under `W` the
  Koszul rule `f(D_t)(1 ⊗ S) = (1 ⊗ S₀) f(D_t) + (1 ⊗ S₁)(εf)(D_t)` for `S = 1 ⊗̂ (k ⊗ 1)` in the
  graded commutant of `δ'` (`dff_diracCalc_mul_idT`, `dff_asymp_sign`) turns this into
  `[f(D'_t)] [M_{Θ_H(J(k ⊗̂ a))_t}]` (`dff_key_tmul`).
* `dff_suspCycleHom_eq` (generic): such a value formula on generators identifies
  `𝔄(Ad W) ∘ d_H ∘ (id ⊗̂ Φ) ∘ Δ` with the graded sum `σ^{ψ ∘ Φ}`; with
  `cayleyClass_eq_diracClass_of_unitary` this gives `diracKMap_cliffFamilyClass`.
* The `α̂` form: the coefficient change along `ev₀ : C₀(ℝ⁰, A) → A` and the even unitary
  `((Λ_n ⊗ H) ⊗ C₀(ℝ⁰, A)) ⊗_{ev₀} A ≅ Λ_n ⊗ (H ⊗ A)` (`dffEvU`) identify `∂_δ(Ψ)` with
  `(ev₀)_* ∂_{δ^♮}(Ψ^♮)` (`dff_cliffDiracClass_eq_map`, vault `dirac_class_properties`, items 1–2);
  the pushforward of the lift cycle is isomorphic to the cycle of `α̂(χ_t)` by `dffCycleU`
  (`dff_map_liftCycle`).

## Deviations

* `cliffDiracClass_eq_alphaHat` does not need `H` separable (only the amplification `d_H` does).
* The vault's `[α̂(χ_t)]_0` "for any lift" is formalized for every lift with values in `K^G`
  and every `t ∈ [1, ∞)` (project convention for lifts).
* The vault identifies the carriers via `α̂` "followed by the scalar identification `Λ_0 = ℂ`";
  here the comparison of `∂_δ(Ψ)` with `[α̂(χ_t)]_0` goes through the coefficient change along
  `ev₀` (`Y = ℝ⁰` is a point) and `pointUnitary`, which is the same identification.
* `famDatum (k := n) (l := 0) Ψ` uses the definitional equality `n + 0 = n`.
* Performance: equalities of homomorphisms out of `𝒮 ⊗̂ 𝒦_C(H ⊗ C)` stated for the concrete
  `C = 𝒞_n ⊗̂ A` do not elaborate (the module instances of `C` in `ampSusp` and in `MaxGradedTensor`
  types written here differ and their unification does not terminate in reasonable time), so the
  comparison is proved generically in `C` (`dff_suspCycleHom_eq`) and only instantiated.
-/

open scoped ZeroAtInfty RightActions ComplexOrder TensorProduct BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory KTheory.SpectralAlgebra HilbTensor
open Analysis.Exterior (V stdVec)

/-! ### Transport of Dirac operators along a homomorphism fixing `X ⊗ 1` -/

section GenericTransport

variable {k : ℕ}
variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {F F' : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F']
variable (ρ : 𝓛[C](L2F C F k) →⋆ᵍ 𝓛[C](L2F C F' k)) (τ : 𝓛[C](F) →⋆ᵍ 𝓛[C](F'))
  (hampl : ∀ X, ρ (ampl X) = ampl X) (hidT : ∀ T, ρ (idT T) = idT (τ T))

include hampl hidT in
/-- `ρ(M_h) = M_{τ ∘ h}` for a graded ⋆-homomorphism `ρ` with `ρ(X ⊗ 1) = X ⊗ 1` and
`ρ(1 ⊗ T) = 1 ⊗ τ(T)`. -/
theorem dff_transport_mulHom (h : C₀(Rk k, 𝓛[C](F))) :
    ρ (mulHom h) = mulHom (C0.map τ h) := by
  refine induction_elem (P := fun h => ρ (mulHom h) = mulHom (C0.map τ h))
    (isClosed_eq (ρ.continuous.comp (mulHom (C := C) (F := F) (k := k)).continuous)
      ((mulHom (C := C) (F := F') (k := k)).continuous.comp (C0.map τ).continuous))
    (by simp only [map_zero])
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smul, ha]) (fun φ T _ => ?_) h
  have e : C0.map τ (elem φ T) = elem φ (τ T) :=
    ZeroAtInftyContinuousMap.ext fun x => map_smul τ (φ x) T
  change ρ (mulHom (elem φ T)) = mulHom (C0.map τ (elem φ T))
  rw [e, mulHom_elem, mulHom_elem, map_mul, hampl, hidT]

include hampl hidT in
/-- `ρ(f(D^δ_t)) = f(D^{τδ}_t)`. -/
theorem dff_transport_diracCalc (hτ1 : τ 1 = 1) (δ : CliffordSystem k C F) {t : ℝ}
    (ht : 0 < t) (f : 𝒮) :
    ρ (δ.diracCalc t f) = (δ.map τ hτ1).diracCalc t f := by
  rw [δ.diracCalc_eq ht, (δ.map τ hτ1).diracCalc_eq ht, map_add, map_sum, hampl]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hampl, hidT]
  rfl

end GenericTransport

/-! ### The unitary `W : H ⊗ F_D ≅ L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A))` -/

section Unitary

variable (H : GHilb ℂ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Grading A] (n : ℕ)

/-- The carrier `Λ_n ⊗ (H ⊗ A)` of the Dirac class of an `n`-family on `H`. -/
abbrev dffF' : Type u := ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)

/-- The even unitary `W : H ⊗ (L²(ℝⁿ) ⊗ (Λ_n ⊗ A)) → L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A))` of the vault proof:
first move the (trivially graded) `L²`-factor in front, then flip `H` past `Λ_n`. -/
def dffU : EvenUnitary A (H ⊗ᴴ[A] diracModule n A) (L2F A (dffF' H A n) n) :=
  (flipUnitary A H (L2H n) (diracFiber n A)).trans (ampU n (flipUnitary A H (ExtH n) A))

/-- `τ(T) = 𝗌 (1 ⊗̂ T) 𝗌⁻¹` on `Λ_n ⊗ (H ⊗ A)`, for `T` on `Λ_n ⊗ A`. -/
def dffTau : 𝓛[A](diracFiber n A) →⋆ᵍ 𝓛[A](dffF' H A n) :=
  (flipUnitary A H (ExtH n) A).conj.comp (oneTensor A H (diracFiber n A))

/-- `ρ(T) = W (1 ⊗̂ T) W⁻¹` on `L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A))`, for `T` on `F_D`. -/
def dffRho : 𝓛[A](diracModule n A) →⋆ᵍ 𝓛[A](L2F A (dffF' H A n) n) :=
  (dffU H A n).conj.comp (oneTensor A H (diracModule n A))

variable {H A n}

lemma dffTau_apply (T : 𝓛[A](diracFiber n A)) :
    dffTau H A n T = (flipUnitary A H (ExtH n) A).conj (oneTensor A H (diracFiber n A) T) := rfl

lemma dffRho_apply (T : 𝓛[A](diracModule n A)) :
    dffRho H A n T = (dffU H A n).conj (oneTensor A H (diracModule n A) T) := rfl

lemma dffTau_one : dffTau H A n 1 = 1 := by
  rw [dffTau_apply, oneTensor_one, EvenUnitary.conj_one']

lemma dffRho_ampl (X : L2 n →L[ℂ] L2 n) :
    dffRho H A n (ampl X) = ampl X :=
  (EvenUnitary.conj_trans _ _ _).trans
    ((congrArg (ampU n (flipUnitary A H (ExtH n) A)).conj
      (flip_conj_oneTensor_tensorOne (H₁ := H) (F := diracFiber n A) A
        (ScalarHilb.toAdjointable _ X))).trans (ampU_conj_ampl _ X))

lemma dffRho_idT (T : 𝓛[A](diracFiber n A)) :
    dffRho H A n (idT T) = idT (dffTau H A n T) :=
  (EvenUnitary.conj_trans _ _ _).trans
    ((congrArg (ampU n (flipUnitary A H (ExtH n) A)).conj
      (flip_conj_oneTensor_oneTensor (H₁ := H) (H₂ := L2H n) A T)).trans (ampU_conj_idT _ _))

/-- `W (k ⊗ 1) W⁻¹ = 1 ⊗ (1 ⊗̂ (k ⊗ 1))`. -/
lemma dffU_conj_tensorOne (X : 𝓛[ℂ](H)) :
    (dffU H A n).conj (tensorOne A H (diracModule n A) X) =
      idT (oneTensor A (ExtH n) (H ⊗ᴴ[A] A) (tensorOne A H A X)) :=
  (EvenUnitary.conj_trans _ _ _).trans
    ((congrArg (ampU n (flipUnitary A H (ExtH n) A)).conj
      (flip_conj_tensorOne (H₂ := L2H n) (F := diracFiber n A) A X)).trans
      ((ampU_conj_idT _ _).trans
        (congrArg idT (flip_conj_tensorOne (H₂ := ExtH n) (F := A) A X))))

/-- The transported Clifford system is `δ_j = (i ĉ(e_j)) ⊗ 1` on `Λ_n ⊗ (H ⊗ A)`. -/
theorem dff_map_diracCliffSystem :
    (diracCliffSystem n A).map (dffTau H A n) dffTau_one = cliffSystemOf n A (H ⊗ᴴ[A] A) :=
  CliffordSystem.ext_δ (funext fun j => by
    rw [CliffordSystem.map_δ, diracCliffSystem_δ, cliffSystemOf_δ, map_smul, dffTau_apply,
      flip_conj_oneTensor_cliffTensor])

theorem dffRho_mulHom (h : C₀(Rk n, 𝓛[A](diracFiber n A))) :
    dffRho H A n (mulHom h) = mulHom (C0.map (dffTau H A n) h) :=
  dff_transport_mulHom _ _ dffRho_ampl dffRho_idT h

theorem dffRho_diracCalc {t : ℝ} (ht : 0 < t) (f : 𝒮) :
    dffRho H A n ((diracCliffSystem n A).diracCalc t f) =
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracCalc t f :=
  (dff_transport_diracCalc _ _ dffRho_ampl dffRho_idT dffTau_one _ ht f).trans
    (congrArg (fun δ : CliffordSystem n A (dffF' H A n) => δ.diracCalc t f)
      dff_map_diracCliffSystem)

end Unitary

/-! ### Auxiliary operator identities -/

section Aux

variable {k : ℕ}
variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]

/-- The Koszul rule `f(D_t) (1 ⊗ S) = (1 ⊗ S₀) f(D_t) + (1 ⊗ S₁) (εf)(D_t)` for `S` in the
graded commutant of `δ`. -/
theorem dff_diracCalc_mul_idT (δ : CliffordSystem k C F) {S : 𝓛[C](F)} (hS : S ∈ δ.commutant)
    (t : ℝ) (f : 𝒮) :
    δ.diracCalc t f * idT S = idT (Grading.evenPart S) * δ.diracCalc t f +
      idT (Grading.oddPart S) * δ.diracCalc t (grading f) := by
  have h := δ.mem_commutant_iff.1 hS
  have e0 := δ.idT_mul_diracCalc_of_commute (Grading.evenPart S) (fun j => (h j).1) t f
  have e1 := δ.idT_mul_diracCalc_of_anticommute (Grading.oddPart S) (fun j => (h j).2) t
    (grading f)
  rw [GradedHom.map_grading, Grading.grading_grading] at e1
  rw [e0, GradedHom.map_grading, e1, ← mul_add, ← idT_add, Grading.evenPart_add_oddPart]

/-- `(T h)_t = T h_t`. -/
lemma dff_dil_c0MulLeft (t : ℝ) (T : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F))) :
    dil t (c0MulLeft k T h) = c0MulLeft k T (dil t h) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [dil, dite_true]
    rfl
  · exact ZeroAtInftyContinuousMap.ext fun x => by
      rw [dil_apply ht, c0MulLeft_apply, c0MulLeft_apply, dil_apply ht]

/-- `(1 ⊗ T) M_{h_t} = M_{(T h)_t}`. -/
lemma dff_idT_mul_mulHom_dil (t : ℝ) (T : 𝓛[C](F)) (h : C₀(Rk k, 𝓛[C](F))) :
    idT T * mulHom (dil t h) = mulHom (dil t (c0MulLeft k T h)) :=
  (idT_mul_mulHom _ T).trans (congrArg mulHom (dff_dil_c0MulLeft t T h).symm)

end Aux

/-! ### The multiplication unitary on elementary operators -/

section MulUnitary

variable {A D : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul Aᵐᵒᵖ G] [CStarModule Aᵐᵒᵖ G]
  [CompleteSpace G] [GradedHilbertModule A G]
variable (ι : D →⋆ᵍ 𝓛[A](G))
variable (hι : Dense (Submodule.span ℂ (Set.range fun p : D × G => ι p.1 p.2) : Set G))
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `U ((1 ⊗̂ L_d) ⊗ 1) = (1 ⊗̂ ι(d)) U` for the multiplication unitary
`U : (K ⊗ D) ⊗_ι G ≅ K ⊗ G`. -/
lemma dff_nondegMulUnitary_oneTensor_leftMul (d : D) (z : (K ⊗ᴴ[D] D) ⊗_[ι] G) :
    nondegMulUnitary ι hι K
        (InteriorTensor.tensorOne ι (HilbTensor.oneTensor D K D (leftMul d)) z) =
      HilbTensor.oneTensor A K G (ι d) (nondegMulUnitary ι hι K z) :=
  InteriorTensor.eq_of_tmul_tmul_left (scalarHom D D) ι
    (f := fun z => nondegMulUnitary ι hι K
      (InteriorTensor.tensorOne ι (HilbTensor.oneTensor D K D (leftMul d)) z))
    (g := fun z => HilbTensor.oneTensor A K G (ι d) (nondegMulUnitary ι hι K z))
    ((EvenUnitary.continuous_coe _).comp (Adjointable.continuous _))
    ((Adjointable.continuous _).comp (EvenUnitary.continuous_coe _))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add])
    (fun ξ d' g => by
      change nondegMulUnitary ι hι K (InteriorTensor.tensorOne ι
          (HilbTensor.oneTensor D K D (leftMul d))
          (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d') g)) =
        HilbTensor.oneTensor A K G (ι d)
          (nondegMulUnitary ι hι K (InteriorTensor.tmul ι (HilbTensor.tmul D ξ d') g))
      have hg : grading (leftMul d) = leftMul (grading d) :=
        (leftMulHom.map_grading d).symm
      rw [InteriorTensor.tensorOne_tmul, HilbTensor.oneTensor_tmul',
        InteriorTensor.tmul_add_left, EvenUnitary.map_add, nondegMulUnitary_tmul_tmul,
        nondegMulUnitary_tmul_tmul, nondegMulUnitary_tmul_tmul, HilbTensor.oneTensor_tmul', hg,
        leftMul_apply, leftMul_apply, map_mul, map_mul, ← GradedHom.map_grading]
      rfl) z

end MulUnitary

/-! ### Fibres of elementary compact operators -/

lemma dff_grading_leftMul {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Grading B] (b : B) : grading (leftMul b) = leftMul (grading b) :=
  (leftMulHom.map_grading b).symm

section Fibre

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {D : Type u} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K] [TopologicalSpace.SeparableSpace K]

/-- `Y_K ((k ⊗ 1)(1 ⊗̂ L_a) z)(y) = (k ⊗ 1)(1 ⊗̂ L_{a(y)}) (Y_K z)(y)`. -/
theorem dff_stdUnitary_tensorOne_oneTensor (X : 𝓛[ℂ](K)) (a : C₀(Y, D)) (y : Y)
    (z : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) :
    C0.stdUnitary (Y := Y) (A := D) K ((tensorOne C₀(Y, D) K C₀(Y, D) X *
        oneTensor C₀(Y, D) K C₀(Y, D) (leftMul a)) z) y =
      (tensorOne D K D X * oneTensor D K D (leftMul (a y)))
        (C0.stdUnitary (Y := Y) (A := D) K z y) := by
  refine InteriorTensor.eq_of_tmul (scalarHom C₀(Y, D) C₀(Y, D))
    (f := fun z => C0.stdUnitary (Y := Y) (A := D) K ((tensorOne C₀(Y, D) K C₀(Y, D) X *
        oneTensor C₀(Y, D) K C₀(Y, D) (leftMul a)) z) y)
    (g := fun z => (tensorOne D K D X * oneTensor D K D (leftMul (a y)))
      (C0.stdUnitary (Y := Y) (A := D) K z y))
    ((continuous_C0_apply y).comp ((EvenUnitary.continuous_coe _).comp
      (Adjointable.continuous _)))
    ((Adjointable.continuous _).comp ((continuous_C0_apply y).comp
      (EvenUnitary.continuous_coe _)))
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add, _root_.add_apply])
    (fun u v => by simp only [Adjointable.map_add, EvenUnitary.map_add, _root_.add_apply])
    (fun ξ g => ?_) z
  change C0.stdUnitary (Y := Y) (A := D) K (tensorOne C₀(Y, D) K C₀(Y, D) X
      (oneTensor C₀(Y, D) K C₀(Y, D) (leftMul a) (tmul C₀(Y, D) ξ g))) y =
    tensorOne D K D X (oneTensor D K D (leftMul (a y))
      (C0.stdUnitary (Y := Y) (A := D) K (tmul C₀(Y, D) ξ g) y))
  rw [oneTensor_tmul', dff_grading_leftMul, Adjointable.map_add, tensorOne_tmul, tensorOne_tmul,
    EvenUnitary.map_add, _root_.add_apply, C0.stdUnitary_tmul_apply,
    C0.stdUnitary_tmul_apply, C0.stdUnitary_tmul_apply, oneTensor_tmul', dff_grading_leftMul,
    Adjointable.map_add, tensorOne_tmul, tensorOne_tmul, leftMul_apply, leftMul_apply,
    leftMul_apply, leftMul_apply]
  rfl

/-- The fibre of `J(k ⊗̂ a) = (k ⊗ 1)(1 ⊗̂ L_a)` on `K ⊗ C₀(Y, D)` at `y` is `J(k ⊗̂ a(y))`. -/
theorem dff_famInv_ampJ (k : 𝒦[ℂ](K)) (a : C₀(Y, D)) (y : Y) :
    C0.famInv ((C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts
        (ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a))) y =
      ampJ K D (MaxGradedTensor.tmul k (a y)) := by
  have key' : ∀ z : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D),
      ((C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts
        (ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a)) : 𝓛[C₀(Y, D)](C₀(Y, K ⊗ᴴ[D] D)))
          (C0.stdUnitary (Y := Y) (A := D) K z) y =
      (ampJ K D (MaxGradedTensor.tmul k (a y)) : 𝓛[D](K ⊗ᴴ[D] D))
        (C0.stdUnitary (Y := Y) (A := D) K z y) := by
    intro z
    have e1 := EvenIsometry.embCompacts_unitary_apply (C0.stdUnitary (Y := Y) (A := D) K)
      (ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a)) (C0.stdUnitary (Y := Y) (A := D) K z)
    refine (congrArg (fun w : C₀(Y, K ⊗ᴴ[D] D) => w y) e1).trans ?_
    refine (congrArg (fun w : K ⊗ᴴ[C₀(Y, D)] C₀(Y, D) => C0.stdUnitary (Y := Y) (A := D) K
      ((ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a) : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D))) w) y)
      ((C0.stdUnitary (Y := Y) (A := D) K).symm_apply_apply z)).trans ?_
    refine (congrArg (fun T : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)) =>
      C0.stdUnitary (Y := Y) (A := D) K (T z) y) (coe_ampJ_tmul K C₀(Y, D) k a)).trans ?_
    refine (dff_stdUnitary_tensorOne_oneTensor (k : 𝓛[ℂ](K)) a y z).trans ?_
    exact congrArg (fun T : 𝓛[D](K ⊗ᴴ[D] D) => T (C0.stdUnitary (Y := Y) (A := D) K z y))
      (coe_ampJ_tmul K D k (a y)).symm
  have key : ∀ s : C₀(Y, K ⊗ᴴ[D] D),
      ((C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts
        (ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a)) : 𝓛[C₀(Y, D)](C₀(Y, K ⊗ᴴ[D] D))) s y =
      (ampJ K D (MaxGradedTensor.tmul k (a y)) : 𝓛[D](K ⊗ᴴ[D] D)) (s y) := fun s => by
    have h := key' ((C0.stdUnitary (Y := Y) (A := D) K).symm s)
    exact (congrArg (fun w : C₀(Y, K ⊗ᴴ[D] D) =>
        ((C0.stdUnitary (Y := Y) (A := D) K).toIsometry.embCompacts
          (ampJ K C₀(Y, D) (MaxGradedTensor.tmul k a)) : 𝓛[C₀(Y, D)](C₀(Y, K ⊗ᴴ[D] D))) w y)
        ((C0.stdUnitary (Y := Y) (A := D) K).apply_symm_apply s)).symm.trans
      (h.trans (congrArg (fun w : C₀(Y, K ⊗ᴴ[D] D) =>
        (ampJ K D (MaxGradedTensor.tmul k (a y)) : 𝓛[D](K ⊗ᴴ[D] D)) (w y))
        ((C0.stdUnitary (Y := Y) (A := D) K).apply_symm_apply s)))
  exact famInv_apply_eq_of (E := K ⊗ᴴ[D] D) _ y _ key

end Fibre

/-! ### The Clifford bridge on elementary compact operators -/

section BridgeJ

variable {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H] {A : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] {n : ℕ}

/-- `κ_H(J(k ⊗̂ d)) = 𝗌 ((k ⊗ 1)(1 ⊗̂ ι(d))) 𝗌⁻¹ = (1 ⊗̂ (k ⊗ 1)) τ(ι(d))`. -/
theorem dff_cliffKappa_ampJ (k : 𝒦[ℂ](H)) (d : (cliffCoeff A n).Carrier) :
    (cliffCompacts H A n).incl (cliffKappa H A n
        (ampJ H (cliffCoeff A n).Carrier (MaxGradedTensor.tmul k d))) =
      oneTensor A (ExtH n) (H ⊗ᴴ[A] A) (tensorOne A H A (k : 𝓛[ℂ](H))) *
        dffTau H A n ((cliffCoeff A n).incl d) := by
  have hU1 : (cliffMulUnitary A n H).conj (InteriorTensor.tensorOne (cliffCoeff A n).incl
      (tensorOne (cliffCoeff A n).Carrier H (cliffCoeff A n).Carrier (k : 𝓛[ℂ](H)))) =
        tensorOne A H (ExtH n ⊗ᴴ[A] A) (k : 𝓛[ℂ](H)) :=
    (EvenUnitary.conj_eq_iff _).2 (nondegMulUnitary_tensorOne_tensorOne _ _ _)
  have hU2 : (cliffMulUnitary A n H).conj (InteriorTensor.tensorOne (cliffCoeff A n).incl
      (oneTensor (cliffCoeff A n).Carrier H (cliffCoeff A n).Carrier (leftMul d))) =
        oneTensor A H (ExtH n ⊗ᴴ[A] A) ((cliffCoeff A n).incl d) :=
    (EvenUnitary.conj_eq_iff _).2 (dff_nondegMulUnitary_oneTensor_leftMul _ _ d)
  have e0 : (ampJ H (cliffCoeff A n).Carrier (MaxGradedTensor.tmul k d) :
      𝓛[(cliffCoeff A n).Carrier](H ⊗ᴴ[(cliffCoeff A n).Carrier] (cliffCoeff A n).Carrier)) =
      tensorOne (cliffCoeff A n).Carrier H (cliffCoeff A n).Carrier (k : 𝓛[ℂ](H)) *
        oneTensor (cliffCoeff A n).Carrier H (cliffCoeff A n).Carrier (leftMul d) :=
    coe_ampJ_tmul H (cliffCoeff A n).Carrier k d
  refine (coe_cliffKappaK _).trans ?_
  refine (congrArg (fun X => (flipUnitary A H (ExtH n) A).conj ((cliffMulUnitary A n H).conj
    (InteriorTensor.tensorOneHom (cliffCoeff A n).incl X))) e0).trans ?_
  refine (congrArg (flipUnitary A H (ExtH n) A).conj
    ((congrArg (cliffMulUnitary A n H).conj (map_mul _ _ _)).trans (map_mul _ _ _))).trans ?_
  refine (congrArg (flipUnitary A H (ExtH n) A).conj (congrArg₂ (· * ·) hU1 hU2)).trans ?_
  exact (map_mul _ _ _).trans (congrArg (· * dffTau H A n ((cliffCoeff A n).incl d))
    (flip_conj_tensorOne (H₂ := ExtH n) (F := A) A (k : 𝓛[ℂ](H))))

/-- Vault `dirac_asymptotic_morphism_proof` ("signs"): the Clifford bridge of `J(k ⊗̂ a)` is
`x ↦ (1 ⊗̂ (k ⊗ 1)) τ(a(x))`. -/
theorem dff_cliffBridge_ampJ (k : 𝒦[ℂ](H)) (a : cliffCoeffAlg A n) (x : V n) :
    (cliffCompacts H A n).incl (cliffBridge H A n
        (ampJ H (cliffCoeffAlg A n) (MaxGradedTensor.tmul k a)) x) =
      oneTensor A (ExtH n) (H ⊗ᴴ[A] A) (tensorOne A H A (k : 𝓛[ℂ](H))) *
        dffTau H A n ((cliffCoeff A n).incl (a x)) :=
  (congrArg (fun S => (cliffCompacts H A n).incl (cliffKappa H A n S))
    (dff_famInv_ampJ k a x)).trans (dff_cliffKappa_ampJ k (a x))

end BridgeJ

/-! ### Identities in the asymptotic algebra -/

section AsympIdentities

variable {k : ℕ}
variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
variable {F F' : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F]
  [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F']
  [CStarModule Cᵐᵒᵖ F'] [CompleteSpace F'] [GradedHilbertModule C F']

/-- The cancellation of the Koszul sign of `d_H` (vault `dirac_asymptotic_morphism_proof`,
"signs"): `[1 ⊗ S₀] [f(D_t)] [M_{h_t}] + [1 ⊗ S₁] [(εf)(D_t)] [M_{h_t}] = [f(D_t)] [M_{(Sh)_t}]`
for `S` in the graded commutant of `δ`. -/
theorem dff_asymp_sign (δ : CliffordSystem k C F) {S : 𝓛[C](F)} (hS : S ∈ δ.commutant) (f : 𝒮)
    (h : C₀(Rk k, 𝓛[C](F))) :
    AsymptoticAlgebra.const _ (idT (Grading.evenPart S)) *
        (δ.diracAsymp f * mulAsymp h) +
      AsymptoticAlgebra.const _ (idT (Grading.oddPart S)) *
        (δ.diracAsymp (grading f) * mulAsymp h) =
      δ.diracAsymp f * mulAsymp (c0MulLeft k S h) := by
  simp only [asymp_const_eq_mk, CliffordSystem.diracAsymp_apply, mulAsymp_apply, ← map_mul,
    ← map_add]
  refine congrArg _ (BoundedContinuousFunction.ext fun t => ?_)
  change idT (Grading.evenPart S) * (δ.diracCalc t f * mulHom (dil t h)) +
      idT (Grading.oddPart S) * (δ.diracCalc t (grading f) * mulHom (dil t h)) =
    δ.diracCalc t f * mulHom (dil t (c0MulLeft k S h))
  rw [← dff_idT_mul_mulHom_dil, ← mul_assoc (δ.diracCalc t f), dff_diracCalc_mul_idT δ hS,
    add_mul, mul_assoc, mul_assoc]

/-- `𝔄(ρ)[f(D^δ_t)] = [f(D^{δ'}_t)]` for `ρ` transporting `f(D^δ_t)` to `f(D^{δ'}_t)`. -/
theorem dff_map_diracAsymp (ρ : 𝓛[C](L2F C F k) →⋆ᵍ 𝓛[C](L2F C F' k))
    (δ : CliffordSystem k C F) (δ' : CliffordSystem k C F')
    (hρ : ∀ {t : ℝ}, 0 < t → ∀ f, ρ (δ.diracCalc t f) = δ'.diracCalc t f) (f : 𝒮) :
    AsymptoticAlgebra.map ρ (δ.diracAsymp f) = δ'.diracAsymp f := by
  rw [CliffordSystem.diracAsymp_apply, CliffordSystem.diracAsymp_apply, AsymptoticAlgebra.map_mk]
  exact congrArg _ (BoundedContinuousFunction.ext fun t =>
    hρ (lt_of_lt_of_le one_pos t.2) f)

/-- `𝔄(ρ)[M_{h_t}] = [M_{(τ h)_t}]` for `ρ(M_h) = M_{τ ∘ h}`. -/
theorem dff_map_mulAsymp (ρ : 𝓛[C](L2F C F k) →⋆ᵍ 𝓛[C](L2F C F' k))
    (τ : 𝓛[C](F) →⋆ᵍ 𝓛[C](F')) (hρ : ∀ h, ρ (mulHom h) = mulHom (C0.map τ h))
    (h : C₀(Rk k, 𝓛[C](F))) :
    AsymptoticAlgebra.map ρ (mulAsymp h) = mulAsymp (C0.map τ h) := by
  rw [mulAsymp_apply, mulAsymp_apply, AsymptoticAlgebra.map_mk]
  exact congrArg _ (BoundedContinuousFunction.ext fun t =>
    (hρ _).trans (congrArg mulHom (C0_map_dil τ t h)))

end AsympIdentities

/-! ### Comparison of the unified formula with a graded sum -/

section Generic

variable {C B : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Grading C] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  {F : GHilb B} (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
  {E : Type*} [NonUnitalCStarAlgebra E] [Grading E]

/-- Generic comparison of the unified formula with a graded sum. -/
theorem dff_suspCycleHom_eq (d : SuspAsymptoticHom C 𝒦[B](F))
    (Γ : 𝔄 𝒦[B](H ⊗ᴴ[B] F) →⋆ᵍ E) (φ : 𝒮 →⋆ᵍ E) (ψ : 𝒦[C](H ⊗ᴴ[C] C) →⋆ᵍ E)
    (hc : GradedHom.GradedCommute φ ψ)
    (hval : ∀ (f : 𝒮) (k : 𝒦[ℂ](H)) (a : C),
      Γ (ampSusp H d (MaxGradedTensor.tmul f (ampJ H C (MaxGradedTensor.tmul k a)))) =
        φ f * ψ (ampJ H C (MaxGradedTensor.tmul k a)))
    (Φ : 𝒮 →⋆ᵍ 𝒦[C](H ⊗ᴴ[C] C)) :
    Γ.comp (suspCycleHom d H Φ) =
      (MaxGradedTensor.lift φ (ψ.comp Φ) (hc.comp (GradedHom.id 𝒮) Φ)).comp Δ := by
  have key : Γ.comp (ampSusp H d) = MaxGradedTensor.lift φ ψ hc :=
    hom_ext_susp H fun f k a => (hval f k a).trans (MaxGradedTensor.lift_tmul _ _ _ f _).symm
  refine GradedHom.ext fun f => ?_
  have e1 := suspCycleHom_apply d H Φ f
  have e2 := DFunLike.congr_fun key (MaxGradedTensor.map (GradedHom.id 𝒮) Φ (Δ f))
  have e3 := DFunLike.congr_fun (MaxGradedTensor.lift_comp_map φ ψ hc (GradedHom.id 𝒮) Φ) (Δ f)
  exact (congrArg Γ e1).trans (e2.trans e3)

end Generic

/-! ### The amplified Dirac morphism under `W` -/

section Key

variable {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H] {A : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] {n : ℕ}

variable (H A n) in
/-- `ψ = ι ∘ Θ_H : 𝒦_C(H ⊗ C) → C₀(ℝⁿ, 𝓛_A(Λ_n ⊗ (H ⊗ A)))`, `C = 𝒞_n ⊗̂ A`. -/
abbrev dffPsi : 𝒦[cliffCoeffAlg A n](H ⊗ᴴ[cliffCoeffAlg A n] cliffCoeffAlg A n) →⋆ᵍ
    C₀(Rk n, 𝓛[A](dffF' H A n)) :=
  (C0.map (cliffCompacts H A n).incl).comp (cliffBridge H A n)

lemma dffPsi_mem_commutant
    (T : 𝒦[cliffCoeffAlg A n](H ⊗ᴴ[cliffCoeffAlg A n] cliffCoeffAlg A n)) (x : Rk n) :
    dffPsi H A n T x ∈ (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant :=
  mem_commutant_of_mem_cliffCompacts (cliffBridge H A n T x).2

variable (H A n) in
/-- `k ↦ 1 ⊗̂ (k ⊗ 1)` on `Λ_n ⊗ (H ⊗ A)`. -/
abbrev dffK : 𝒦[ℂ](H) →⋆ᵍ 𝓛[A](dffF' H A n) :=
  (oneTensor A (ExtH n) (H ⊗ᴴ[A] A)).comp ((tensorOne A H A).comp (𝒦[ℂ](H)).incl)

lemma dffK_mem_commutant (k : 𝒦[ℂ](H)) :
    dffK H A n k ∈ (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant := fun j => by
  have h := (gradedCommute_tensorOne_oneTensor A (ExtH n) (H ⊗ᴴ[A] A)).odd_left
    (isOdd_cliffOp (stdVec j)) (tensorOne A H A (k : 𝓛[ℂ](H)))
  change oneTensor A (ExtH n) (H ⊗ᴴ[A] A) (tensorOne A H A (k : 𝓛[ℂ](H))) *
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).δ j =
    (cliffSystemOf n A (H ⊗ᴴ[A] A)).δ j *
      grading (oneTensor A (ExtH n) (H ⊗ᴴ[A] A) (tensorOne A H A (k : 𝓛[ℂ](H))))
  rw [cliffSystemOf_δ, mul_smul_comm, smul_mul_assoc, ← GradedHom.map_grading]
  exact congrArg (Complex.I • ·) h

/-- `𝔄(Ad W)[t ↦ k ⊗ 1] = [t ↦ 1 ⊗ (1 ⊗̂ (k ⊗ 1))]`. -/
lemma dff_map_ampLeft (k : 𝒦[ℂ](H)) :
    AsymptoticAlgebra.map (dffU H A n).conj
        (ampLeft H A (GHilb.of (A := A) (diracModule n A)) k) =
      AsymptoticAlgebra.const _ (idT (dffK H A n k)) :=
  (asymp_map_const _ _).trans
    (congrArg (AsymptoticAlgebra.const _) (dffU_conj_tensorOne (k : 𝓛[ℂ](H))))

/-- `𝔄(Ad W)[t ↦ 1 ⊗̂ R(t)] = 𝔄(ρ)[R]`. -/
lemma dff_map_ampRight (y : 𝔄 𝒦[A](GHilb.of (A := A) (diracModule n A))) :
    AsymptoticAlgebra.map (dffU H A n).conj
        (ampRight H A (GHilb.of (A := A) (diracModule n A)) y) =
      AsymptoticAlgebra.map (dffRho H A n)
        (AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl y) :=
  (AsymptoticAlgebra.map_map _ _ y).trans (AsymptoticAlgebra.map_map (dffRho H A n)
    (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl y).symm

/-- `𝔄(ρ)(d_{n,A}(f ⊗̂ a)) = [f(D'_t)] [M_{(τ a)_t}]` for the transported system `δ'`. -/
lemma dff_map_diracMorphism (f : 𝒮) (a : cliffCoeffAlg A n) :
    AsymptoticAlgebra.map (dffRho H A n)
        (AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl
          (diracMorphism n A (MaxGradedTensor.tmul f a))) =
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracAsymp f *
        mulAsymp (C0.map (dffTau H A n) (diracCoeffIncl n A a)) :=
  (congrArg (AsymptoticAlgebra.map (dffRho H A n)) (diracMorphism_tmul n A f a)).trans
    ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      (dff_map_diracAsymp _ _ _ (fun ht f => dffRho_diracCalc ht f) f)
      (dff_map_mulAsymp (dffRho H A n) (dffTau H A n) dffRho_mulHom _)))

/-- The fibrewise formula `(1 ⊗̂ (k ⊗ 1)) τ(a(x)) = ψ(J(k ⊗̂ a))(x)`. -/
lemma dff_c0MulLeft_eq (k : 𝒦[ℂ](H)) (a : cliffCoeffAlg A n) :
    c0MulLeft n (dffK H A n k) (C0.map (dffTau H A n) (diracCoeffIncl n A a)) =
      dffPsi H A n (ampJ H (cliffCoeffAlg A n) (MaxGradedTensor.tmul k a)) :=
  ZeroAtInftyContinuousMap.ext fun x => (dff_cliffBridge_ampJ k a x).symm

/-- The value of `𝔄(Ad W) ∘ d_H` on `f ⊗̂ J(k ⊗̂ a)`. -/
theorem dff_key_tmul (f : 𝒮) (k : 𝒦[ℂ](H)) (a : cliffCoeffAlg A n) :
    AsymptoticAlgebra.map ((dffU H A n).conj.comp
        (𝒦[A](H ⊗ᴴ[A] diracModule n A)).incl) (ampSusp H (diracMorphism n A)
          (MaxGradedTensor.tmul f (ampJ H (cliffCoeffAlg A n) (MaxGradedTensor.tmul k a)))) =
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracAsymp f *
        mulAsymp (dffPsi H A n (ampJ H (cliffCoeffAlg A n) (MaxGradedTensor.tmul k a))) := by
  have e2 := ampSusp_tmul_J H (diracMorphism n A) f k a
  have e3 : AsymptoticAlgebra.map (dffU H A n).conj
      (ampLeft H A (GHilb.of (A := A) (diracModule n A)) (Grading.evenPart k) *
          ampRight H A (GHilb.of (A := A) (diracModule n A))
            (diracMorphism n A (MaxGradedTensor.tmul f a)) +
        ampLeft H A (GHilb.of (A := A) (diracModule n A)) (Grading.oddPart k) *
          ampRight H A (GHilb.of (A := A) (diracModule n A))
            (diracMorphism n A (MaxGradedTensor.tmul (grading f) a))) =
      AsymptoticAlgebra.const _ (idT (Grading.evenPart (dffK H A n k))) *
          ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracAsymp f *
            mulAsymp (C0.map (dffTau H A n) (diracCoeffIncl n A a))) +
        AsymptoticAlgebra.const _ (idT (Grading.oddPart (dffK H A n k))) *
          ((cliffSystemOf n A (H ⊗ᴴ[A] A)).diracAsymp (grading f) *
            mulAsymp (C0.map (dffTau H A n) (diracCoeffIncl n A a))) :=
    (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((dff_map_ampLeft _).trans (congrArg (fun S : 𝓛[A](dffF' H A n) =>
          AsymptoticAlgebra.const 𝓛[A](L2F A (dffF' H A n) n) (idT (k := n) S))
          (gradedHom_map_evenPart (dffK H A n) k)))
        ((dff_map_ampRight _).trans (dff_map_diracMorphism f a))))
      ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((dff_map_ampLeft _).trans (congrArg (fun S : 𝓛[A](dffF' H A n) =>
          AsymptoticAlgebra.const 𝓛[A](L2F A (dffF' H A n) n) (idT (k := n) S))
          (gradedHom_map_oddPart (dffK H A n) k)))
        ((dff_map_ampRight _).trans (dff_map_diracMorphism (grading f) a)))))
  exact (AsymptoticAlgebra.map_map _ _ _).symm.trans ((congrArg _ e2).trans (e3.trans
    ((dff_asymp_sign _ (dffK_mem_commutant k) f _).trans
      (congrArg (fun h => (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracAsymp f * mulAsymp h)
        (dff_c0MulLeft_eq k a)))))

/-- Vault `dirac_asymptotic_morphism_proof` ("comparison on families"): under the even unitary
`W : H ⊗ F_D ≅ L²(ℝⁿ) ⊗ (Λ_n ⊗ (H ⊗ A))`, the unified-construction homomorphism
`d_H ∘ (id ⊗̂ Φ) ∘ Δ` of the Dirac morphism becomes the asymptotic graded sum `σ^{ψ ∘ Φ}`,
`ψ = ι ∘ Θ_H`. -/
theorem dff_map_suspCycleHom
    (Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A n](H ⊗ᴴ[cliffCoeffAlg A n] cliffCoeffAlg A n)) :
    (AsymptoticAlgebra.map ((dffU H A n).conj.comp
        (𝒦[A](GHilb.of (A := A) (H ⊗ᴴ[A] diracModule n A))).incl)).comp
        (suspCycleHom (diracMorphism n A) H Φ) =
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracSum ((dffPsi H A n).comp Φ)
        (fun f x => dffPsi_mem_commutant (Φ f) x) :=
  dff_suspCycleHom_eq H (diracMorphism n A) _ _
    ((mulAsymp (C := A) (F := dffF' H A n) (k := n)).comp (dffPsi H A n))
    ((cliffSystemOf n A (H ⊗ᴴ[A] A)).gradedCommute_diracAsymp_mulAsymp_comp _
      dffPsi_mem_commutant) (fun f k a => dff_key_tmul f k a) Φ

/-! ### The family formula -/

/-- **Vault `dirac_asymptotic_morphism`** (family formula, first form): for every `n`-family `Ψ`
on a separable graded Hilbert space `H`, `(d_{n,A})_*[Ψ]_n` is the Dirac class `∂_δ(Ψ)` of `Ψ`
for the Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` on `Λ_n ⊗ (H ⊗ A)`. -/
theorem diracKMap_cliffFamilyClass (Ψ : CliffFamily H A n) :
    diracKMap n A (cliffFamilyClass Ψ) = cliffDiracClass Ψ := by
  have hΨ : (dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ) = cliffNatForm Ψ :=
    GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x =>
      congrArg (fun g : C₀(V n, (cliffCompacts H A n).Carrier) =>
        (cliffCompacts H A n).incl (g x)) (cliffBridge_cliffBridgeInv (Ψ f))
  have hc : ∀ f x, (dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ) f x ∈
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).commutant := fun f x => dffPsi_mem_commutant _ x
  have hK : ∀ f x, (dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ) f x ∈
      𝒦[A](ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) := fun f x =>
    mem_compacts_of_mem_cliffCompacts (cliffBridge H A n _ x).2
  have e1 : diracKMap n A (cliffFamilyClass Ψ) =
      cayleyClass (GHilb.of (A := A) (H ⊗ᴴ[A] diracModule n A))
        (suspCycleHom (diracMorphism n A) H (cliffFamilyCycleHom H A n Ψ)) :=
    diracKMap_mk n A H _
  have e2 : cayleyClass (GHilb.of (A := A) (H ⊗ᴴ[A] diracModule n A))
        (suspCycleHom (diracMorphism n A) H (cliffFamilyCycleHom H A n Ψ)) =
      (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracClass
        ((dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ)) hc hK :=
    (cliffSystemOf n A (H ⊗ᴴ[A] A)).cayleyClass_eq_diracClass_of_unitary
      ((dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ)) hc hK
      (G := GHilb.of (A := A) (H ⊗ᴴ[A] diracModule n A)) (dffU H A n)
      (suspCycleHom (diracMorphism n A) H (cliffFamilyCycleHom H A n Ψ))
      (dff_map_suspCycleHom _)
  have e3 : (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracClass
        ((dffPsi H A n).comp (cliffFamilyCycleHom H A n Ψ)) hc hK = cliffDiracClass Ψ :=
    (cliffSystemOf n A (H ⊗ᴴ[A] A)).diracClass_congr _ hc hK hΨ _ _
  exact e1.trans (e2.trans e3)

end Key

/-! ### The family formula with `α̂` (`l = 0`) -/

/-- The Dirac class depends only on the Clifford system and on `Ψ`. -/
lemma dff_diracClass_congr {k : ℕ} {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Grading C] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule C F]
    {δ₁ δ₂ : CliffordSystem k C F} (hδ : δ₁ = δ₂) {Ψ₁ Ψ₂ : 𝒮 →⋆ᵍ C₀(Rk k, 𝓛[C](F))}
    (hΨ : Ψ₁ = Ψ₂) (hc₁ : ∀ f x, Ψ₁ f x ∈ δ₁.commutant) (hK₁ : ∀ f x, Ψ₁ f x ∈ 𝒦[C](F))
    (hc₂ : ∀ f x, Ψ₂ f x ∈ δ₂.commutant) (hK₂ : ∀ f x, Ψ₂ f x ∈ 𝒦[C](F)) :
    δ₁.diracClass Ψ₁ hc₁ hK₁ = δ₂.diracClass Ψ₂ hc₂ hK₂ := by
  subst hδ hΨ
  rfl

section EvalGeneric

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {D : Type u} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Grading D]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K] [CStarModule ℂᵐᵒᵖ K]
  [CompleteSpace K] [GradedHilbertModule ℂ K]

/-- `W_{y₀} ((X ⊗ 1) ⊗ 1) W_{y₀}⁻¹ = X ⊗ 1`. -/
lemma dff_stdEvalUnitary_conj_tensorOne (y₀ : Y) (X : 𝓛[ℂ](K)) :
    (C0.stdEvalUnitary D K y₀).conj (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev D y₀))
      (tensorOne C₀(Y, D) K C₀(Y, D) X)) = tensorOne D K D X :=
  (EvenUnitary.conj_eq_iff _).2 fun u => by
    rw [C0.stdEvalUnitary_apply, C0.stdEvalUnitary_apply,
      InteriorTensor.unitaryTensor_tensorOne _ _ _ _
        ((EvenUnitary.conj_eq_iff _).1 (stdUnitary_conj_tensorOne X)),
      C0.evalUnitary_tensorOne_mulOp]
    rfl

/-- `W_{y₀} (Π⁻¹(g) ⊗ 1) W_{y₀}⁻¹ = g(y₀)`. -/
lemma dff_stdEvalUnitary_conj_piFamInv (y₀ : Y) (g : C₀(Y, 𝒦[D](K ⊗ᴴ[D] D))) :
    (C0.stdEvalUnitary D K y₀).conj (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev D y₀))
      (piFamInv K g : 𝓛[C₀(Y, D)](K ⊗ᴴ[C₀(Y, D)] C₀(Y, D)))) = (g y₀ : 𝓛[D](K ⊗ᴴ[D] D)) :=
  (EvenUnitary.conj_eq_iff _).2 fun u => C0.stdEvalUnitary_tensorOne_of_conj K y₀
    ((congrArg (C0.stdUnitary (Y := Y) (A := D) K).conj
      (EvenUnitary.embCompacts_toIsometry _ _)).trans (evenUnitary_conj_symm_conj _ _)) u

end EvalGeneric

section AlphaHatZero

open Analysis.Exterior (appendVec)

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  {H : GHilb ℂ} {n : ℕ}

/-- `(x, y) ↦ x` for `y ∈ ℝ⁰`. -/
lemma dff_appendVec_zero (x : V n) (y : V 0) : (appendVec x y : V n) = x :=
  PiLp.ext fun i => Analysis.Exterior.appendVec_castAdd x y i

variable (H A n) in
/-- The even unitary `W₀ : ((Λ_n ⊗ H) ⊗ C₀(ℝ⁰, A)) ⊗_{ev₀} A → Λ_n ⊗ (H ⊗ A)`. -/
def dffEvU : EvenUnitary A ((dcE n 0 H ⊗ᴴ[C₀(V 0, A)] C₀(V 0, A)) ⊗_[leftMulHom.comp
    (C0.ev A (0 : V 0))] A) (ExtH n ⊗ᴴ[A] (H ⊗ᴴ[A] A)) :=
  (C0.stdEvalUnitary A (dcE n 0 H) (0 : V 0)).trans (dcAssoc n 0 A H)

/-- `W₀ (((c ⊗ 1) ⊗ 1) ⊗ 1) W₀⁻¹ = c ⊗ 1`. -/
lemma dffEvU_conj_dcRho (c : 𝓛[ℂ](ExtH n)) :
    (dffEvU A H n).conj (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A (0 : V 0)))
      (dcRho n 0 A H (V 0) c)) = tensorOne A (ExtH n) (H ⊗ᴴ[A] A) c :=
  (EvenUnitary.conj_trans _ _ _).trans ((congrArg (dcAssoc n 0 A H).conj
    (dff_stdEvalUnitary_conj_tensorOne (0 : V 0) (tensorOne ℂ (ExtH n) H c))).trans
    (assoc_conj_tensorOne_tensorOne A c))

/-- The transported Clifford system is `δ_j = (i ĉ(e_j)) ⊗ 1` on `Λ_n ⊗ (H ⊗ A)`. -/
theorem dff_coeff_map_diracSystem :
    ((diracSystem n 0 A H (V 0)).coeff (C0.ev A (0 : V 0))).map (dffEvU A H n).conj
      (EvenUnitary.conj_one' _) = cliffSystemOf n A (H ⊗ᴴ[A] A) :=
  CliffordSystem.ext_δ (funext fun j => by
    rw [cliffSystemOf_δ, cliffTensor, ← map_smul]
    exact dffEvU_conj_dcRho (Complex.I • cliffOp n (stdVec j)))

/-- The transported coefficient form is the natural form of `Ψ`. -/
theorem dff_coeff_coeffForm (Ψ : CliffFamily H A n) :
    (C0.map (dffEvU A H n).conj).comp ((C0.map (InteriorTensor.tensorOneHom
      (leftMulHom.comp (C0.ev A (0 : V 0))))).comp (coeffForm (famDatum (k := n) (l := 0) Ψ))) =
      cliffNatForm Ψ :=
  GradedHom.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
    refine (EvenUnitary.conj_trans _ _ _).trans ?_
    change (dcAssoc n 0 A H).conj ((C0.stdEvalUnitary A (dcE n 0 H) (0 : V 0)).conj
      (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A (0 : V 0)))
        (piFamInv (dcE n 0 H) (C0.map (coeffVal n 0 A H)
          (C0curry (famDatum (k := n) (l := 0) Ψ f) x)) :
          𝓛[C₀(V 0, A)](dcF n 0 A H (V 0))))) = _
    rw [dff_stdEvalUnitary_conj_piFamInv]
    change (dcAssoc n 0 A H).conj (coeffVal n 0 A H (Ψ f (appendVec x (0 : V 0))) :
      𝓛[A](dcE n 0 H ⊗ᴴ[A] A)) = _
    rw [coe_coeffVal, evenUnitary_conj_symm_conj]
    exact congrArg (fun v : V n => (cliffCompacts H A n).incl (Ψ f v))
      (dff_appendVec_zero x (0 : V 0))

/-- Coefficient change and unitary transport: `∂_δ(Ψ) = (ev₀)_* ∂_{δ^♮}(Ψ^♮)`. -/
theorem dff_cliffDiracClass_eq_map (Ψ : CliffFamily H A n) :
    cliffDiracClass Ψ = K.map (C0.ev A (0 : V 0))
      ((diracSystem n 0 A H (V 0)).diracClass (coeffForm (famDatum (k := n) (l := 0) Ψ))
        (coeffForm_mem_commutant _) (coeffForm_mem_compacts _)) := by
  have hc := coeffForm_mem_commutant (famDatum (k := n) (l := 0) Ψ)
  have hK := coeffForm_mem_compacts (famDatum (k := n) (l := 0) Ψ)
  have hc' := coeff_comp_mem_commutant (C0.ev A (0 : V 0)) (diracSystem n 0 A H (V 0)) hc
  have hK' := coeff_comp_mem_compacts (C0.ev A (0 : V 0)) hK
  have hc'' := conj_comp_mem_commutant
    ((diracSystem n 0 A H (V 0)).coeff (C0.ev A (0 : V 0))) (dffEvU A H n) hc'
  have hK'' := conj_comp_mem_compacts (dffEvU A H n) hK'
  have e1 := diracClass_coeff (C0.ev A (0 : V 0)) (diracSystem n 0 A H (V 0)) _ hc hK hc' hK'
  have e2 := diracClass_conj ((diracSystem n 0 A H (V 0)).coeff (C0.ev A (0 : V 0)))
    (dffEvU A H n) _ hc' hK' hc'' hK''
  exact (dff_diracClass_congr dff_coeff_map_diracSystem.symm (dff_coeff_coeffForm Ψ).symm
    _ _ hc'' hK'').trans (e2.trans e1)

variable (H A n) in
/-- The even unitary `(L²(ℝⁿ) ⊗ F) ⊗_{ev₀} A → H' ⊗ A` comparing the two cycles. -/
def dffCycleU : EvenUnitary A ((L2F C₀(V 0, A) (dcF n 0 A H (V 0)) n) ⊗_[leftMulHom.comp
    (C0.ev A (0 : V 0))] A) (dcH' n H ⊗ᴴ[A] A) :=
  (InteriorTensor.unitaryTensor (leftMulHom.comp (C0.ev A (0 : V 0)))
    (dcAssocL n 0 A H (V 0))).trans ((C0.stdEvalUnitary A (dcE' n 0 H) (0 : V 0)).trans
      ((dcV n 0 A H).trans (pointUnitary A (dcH' n H ⊗ᴴ[A] A))))

/-- The intertwining relation of `dffCycleU`. -/
theorem dffCycleU_conj (χ : 𝒮 →⋆ᵍ (dcKG n 0 A H (V 0)).Carrier) (f : 𝒮)
    (u : (L2F C₀(V 0, A) (dcF n 0 A H (V 0)) n) ⊗_[leftMulHom.comp (C0.ev A (0 : V 0))] A) :
    (cliffFamilyHom0 (dcH' n H) A (alphaHat χ) f : 𝓛[A](dcH' n H ⊗ᴴ[A] A))
        (dffCycleU A H n u) =
      dffCycleU A H n (InteriorTensor.tensorOne (leftMulHom.comp (C0.ev A (0 : V 0)))
        (dcKGToCompacts n 0 A H (V 0) (χ f) :
          𝓛[C₀(V 0, A)](L2F C₀(V 0, A) (dcF n 0 A H (V 0)) n)) u) := by
  have h1 : ∀ e, dcAssocL n 0 A H (V 0) ((dcKGToCompacts n 0 A H (V 0) (χ f) :
      𝓛[C₀(V 0, A)](L2F C₀(V 0, A) (dcF n 0 A H (V 0)) n)) e) =
      ((dcAssocL n 0 A H (V 0)).toIsometry.embCompacts (dcKGToCompacts n 0 A H (V 0) (χ f)) :
        𝓛[C₀(V 0, A)](dcE' n 0 H ⊗ᴴ[C₀(V 0, A)] C₀(V 0, A))) (dcAssocL n 0 A H (V 0) e) :=
    fun e => ((EvenIsometry.embCompacts_unitary_apply _ _ _).trans
      (congrArg (fun w => dcAssocL n 0 A H (V 0) ((dcKGToCompacts n 0 A H (V 0) (χ f) :
        𝓛[C₀(V 0, A)](L2F C₀(V 0, A) (dcF n 0 A H (V 0)) n)) w))
        ((dcAssocL n 0 A H (V 0)).symm_apply_apply e))).symm
  have h2 : (C0.stdUnitary (Y := V 0) (A := A) (dcE' n 0 H)).conj
      ((dcAssocL n 0 A H (V 0)).toIsometry.embCompacts (dcKGToCompacts n 0 A H (V 0) (χ f)) :
        𝓛[C₀(V 0, A)](dcE' n 0 H ⊗ᴴ[C₀(V 0, A)] C₀(V 0, A))) =
      (C0.famHom (piFam (dcE' n 0 H) ((dcAssocL n 0 A H (V 0)).toIsometry.embCompacts
        (dcKGToCompacts n 0 A H (V 0) (χ f)))) : 𝓛[C₀(V 0, A)](C₀(V 0, dcE' n 0 H ⊗ᴴ[A] A))) :=
    (EvenUnitary.embCompacts_toIsometry _ _).symm.trans
      (congrArg Subtype.val (C0.famHom_famInv _).symm)
  have h3 : (cliffFamilyHom0 (dcH' n H) A (alphaHat χ) f : 𝓛[A](dcH' n H ⊗ᴴ[A] A)) =
      ((dcV n 0 A H).trans (pointUnitary A (dcH' n H ⊗ᴴ[A] A))).conj
        (piFam (dcE' n 0 H) ((dcAssocL n 0 A H (V 0)).toIsometry.embCompacts
          (dcKGToCompacts n 0 A H (V 0) (χ f))) (0 : V 0) : 𝓛[A](dcE' n 0 H ⊗ᴴ[A] A)) :=
    (coe_cliffFamilyHom0 _ f).trans ((congrArg (pointUnitary A (dcH' n H ⊗ᴴ[A] A)).conj
      (incl_alphaHat_apply χ f (0 : V 0))).trans (EvenUnitary.conj_trans _ _ _).symm)
  have e1 := InteriorTensor.unitaryTensor_tensorOne (leftMulHom.comp (C0.ev A (0 : V 0)))
    (dcAssocL n 0 A H (V 0)) _ _ h1 u
  have e2 := C0.stdEvalUnitary_tensorOne_of_conj (dcE' n 0 H) (0 : V 0) h2
    (InteriorTensor.unitaryTensor (leftMulHom.comp (C0.ev A (0 : V 0)))
      (dcAssocL n 0 A H (V 0)) u)
  refine ((congrArg (fun T : 𝓛[A](dcH' n H ⊗ᴴ[A] A) => T (dffCycleU A H n u)) h3).trans
    (EvenUnitary.conj_apply_apply _ _ _)).trans ?_
  exact congrArg ((dcV n 0 A H).trans (pointUnitary A (dcH' n H ⊗ᴴ[A] A)))
    (e2.symm.trans (congrArg (C0.stdEvalUnitary A (dcE' n 0 H) (0 : V 0)) e1.symm))

/-- The cycle of a lift, pushed forward along `ev₀`, is the cycle of `α̂`. -/
theorem dff_map_liftCycle (χ : 𝒮 →⋆ᵍ (dcKG n 0 A H (V 0)).Carrier) :
    K.map (C0.ev A (0 : V 0))
      (K.mk ⟨L2FG C₀(V 0, A) (dcF n 0 A H (V 0)) n, (dcKGToCompacts n 0 A H (V 0)).comp χ⟩) =
      cliffFamilyClass0 (alphaHat χ) :=
  K.mk_eq_mk.2 (Cycle.Equiv.of_iso ⟨⟨dffCycleU A H n, fun f u => dffCycleU_conj χ f u⟩⟩)

/-- **Vault `dirac_asymptotic_morphism`** (family formula, `l = 0`). -/
theorem cliffDiracClass_eq_alphaHat (Ψ : CliffFamily H A n)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG n 0 A H (V 0)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG n 0 A H (V 0)).incl).comp χt)
      ((diracSystem n 0 A H (V 0)).diracSum (coeffForm (famDatum (k := n) (l := 0) Ψ))
        (coeffForm_mem_commutant _)))
    (t : Ray) :
    cliffDiracClass Ψ = cliffFamilyClass0 (alphaHat ((BoundedPath.eval t).comp χt)) := by
  have h' := (diracSystem n 0 A H (V 0)).isLift_compacts_of_compactCommutant _
    (coeffForm_mem_commutant (famDatum (k := n) (l := 0) Ψ)) h
  have e1 := (diracSystem n 0 A H (V 0)).diracClass_eq _ _ (coeffForm_mem_compacts _) h' t
  have e2 : (BoundedPath.eval t).comp ((BoundedPath.map
      (GradedSubalgebra.infIdealToIdeal _ _)).comp χt) =
      (dcKGToCompacts n 0 A H (V 0)).comp ((BoundedPath.eval t).comp χt) :=
    GradedHom.ext fun _ => Subtype.ext rfl
  have e3 : K.mk (liftCycle (L2FG C₀(V 0, A) (dcF n 0 A H (V 0)) n)
      ((BoundedPath.map (GradedSubalgebra.infIdealToIdeal _ _)).comp χt) t) =
      K.mk ⟨L2FG C₀(V 0, A) (dcF n 0 A H (V 0)) n,
        (dcKGToCompacts n 0 A H (V 0)).comp ((BoundedPath.eval t).comp χt)⟩ :=
    congrArg (fun φ => K.mk (⟨L2FG C₀(V 0, A) (dcF n 0 A H (V 0)) n, φ⟩ :
      KTheory.Cycle C₀(V 0, A))) e2
  exact (dff_cliffDiracClass_eq_map Ψ).trans ((congrArg (K.map (C0.ev A (0 : V 0)))
    (e1.trans e3)).trans (dff_map_liftCycle _))

end AlphaHatZero

/-! ### The family formula in the vault's shape -/

section FamilyFormula

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  {H : GHilb ℂ} [TopologicalSpace.SeparableSpace H] {n : ℕ}

/-- **Vault `dirac_asymptotic_morphism`** (family formula): for every `n`-family `Ψ` on a
separable graded Hilbert space `H`, `(d_{n,A})_*[Ψ]_n = [α̂(χ_t)]_0`, where `(χ_t)` is any lift
with values in `K^G` of the asymptotic graded sum `σ^{Ψ^♮}` of the parametrized Dirac construction
(`k = n`, `l = 0`, `Y = ℝ⁰`), at any time `t`. -/
theorem diracKMap_cliffFamilyClass_eq_alphaHat (Ψ : CliffFamily H A n)
    {χt : 𝒮 →⋆ᵍ (Ray →ᵇ (dcKG n 0 A H (V 0)).Carrier)}
    (h : IsLift ((BoundedPath.map (dcKG n 0 A H (V 0)).incl).comp χt)
      ((diracSystem n 0 A H (V 0)).diracSum (coeffForm (famDatum (k := n) (l := 0) Ψ))
        (coeffForm_mem_commutant _)))
    (t : Ray) :
    diracKMap n A (cliffFamilyClass Ψ) =
      cliffFamilyClass0 (alphaHat ((BoundedPath.eval t).comp χt)) :=
  (diracKMap_cliffFamilyClass Ψ).trans (cliffDiracClass_eq_alphaHat Ψ h t)

end FamilyFormula

end IndexTheory.Bott
