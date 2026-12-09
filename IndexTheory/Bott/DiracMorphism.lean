/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.ModuleDirac
public import IndexTheory.Bott.CliffordAlgebra
public import IndexTheory.Bott.CliffordCoefficients
public import IndexTheory.HilbertModules.FunctionModules

@[expose] public section

/-!
# The Dirac asymptotic morphism `d_{n,A} : 𝒮 ⊗̂ (𝒞_n ⊗̂ A) ⇢ 𝒦_A(L²(ℝⁿ) ⊗ Λ_n ⊗ A)`

Vault: `statements/dirac_asymptotic_morphism.md` (first paragraph: the morphism, its
characterization, uniqueness and the induced K-map), with the proof in
`proofs/dirac_asymptotic_morphism_proof.md` ("The morphism"). Plain (complex) version only.

## Model

* `ℝⁿ = EuclideanSpace ℝ (Fin n)` (`Rk n = V n`), `C = 𝒞_n ⊗̂ A = C₀(ℝⁿ, D_{n,A})` is
  `cliffCoeffAlg A n` of `Bott/CliffordCoefficients.lean` (pointwise grading `C0.instGrading`,
  pointwise order `C0.instPartialOrder` of `HilbertModules/FunctionModules.lean`).
* `F₀ = Λ_n ⊗ A` is `diracFiber n A = ExtH n ⊗ᴴ[A] A` (the module `G` of `cliffCoeff A n`), and
  `F_D = L²(ℝⁿ) ⊗ F₀` is `diracModule n A = L2F A (diracFiber n A) n`.
* The Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` on `F₀` is `diracCliffSystem n A`
  (`δ_j = diracCliff n A j = i • cliffTensor A A n (e_j)`).
* `ψ = C0.map (cliffCoeff A n).incl : C → C₀(ℝⁿ, 𝓛_A(F₀))` is `diracCoeffIncl n A`; its values lie
  in the graded commutant of `δ` (`mem_commutant_of_mem_cliffCoeff`; in fact
  `D_{n,A} = 𝓛_A(F₀)^δ ∩ 𝒦_A(F₀)`, `mem_cliffCoeff_iff_commutant`) and are compact.
* `d_{n,A} = diracMorphism n A : SuspAsymptoticHom C 𝒦[A](F_D)`, i.e. a graded ⋆-homomorphism
  `𝒮 ⊗̂_max C → 𝔄 𝒦_A(F_D)`, obtained from `CliffordSystem.exists_suspAsymptoticHom`.
* `(d_{n,A})_* = diracKMap n A = suspKMap (diracMorphism n A) : K(C) →+ K(A)`.

## Main statements

* `diracMorphism_spec`: `𝔄(incl) ∘ d_{n,A}` is the product map of `f ↦ [f(D_t)]`,
  `h ↦ [M_{h_t}]`.
* `diracMorphism_tmul`: `d(f ⊗̂ h) = [f(D_t)] [M_{h_t}]` in `𝔄 𝓛_A(F_D)` (through the injective
  inclusion `𝔄 𝒦_A(F_D) → 𝔄 𝓛_A(F_D)`), and `diracMorphism_tmul_eq_mk`: it is the class of the
  path `diracPath n A f h`, `t ↦ f(D_t) M_{h_t}` (`diracPath_apply`), with `h_t(x) = h(x/t)`
  (`dil_apply`).
* `diracMorphism_unique`, `existsUnique_diracMorphism`: uniqueness, from the general
  `maxGradedTensor_hom_ext` (graded ⋆-homomorphisms out of `A ⊗̂_max B` agreeing on elementary
  tensors are equal).
* `diracKMap_mk`: the unified-construction formula for `(d_{n,A})_*`.

The value formula `(d_{n,A})_*[Ψ]_n = [α̂(χ_t)]_0` on Clifford family classes (second paragraph of
the vault note) needs the Clifford family classes and is proved in a later file.

## Deviations

* `n = 0` is allowed (the vault assumes `n ≥ 1`); nothing in the construction needs `n ≥ 1`.
* The characterizing property is stated after composing with the (injective) inclusion
  `𝔄 𝒦_A(F_D) → 𝔄 𝓛_A(F_D)`, since the individual factors `f(D_t)`, `M_{h_t}` are not compact;
  `[t ↦ f(D_t) M_{h_t}]` is the class of the explicit path `diracPath`.
* `(d_{n,A})_*` lands directly in `K(A)`: `suspKMap` of a suspended asymptotic morphism into
  `𝒦_B(F)` produces `K(A) → K(B)` for any graded Hilbert `B`-module `F` (here `B = A`,
  `F = F_D`). No separability hypothesis on `F_D` is needed; the separability hypothesis in
  `diracKMap_mk` concerns the carrier `H` of the cycle, as in `suspKMap_mk`.
-/

open scoped ZeroAtInfty ComplexOrder BoundedContinuousFunction

noncomputable section

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory HilbTensor
open Analysis.Exterior (V stdVec)

universe u

/-! ### Generic uniqueness for maps out of `A ⊗̂_max B` -/

/-- Graded ⋆-homomorphisms out of `A ⊗̂_max B` that agree on elementary tensors are equal
(density of the algebraic tensor product, vault `maximal_graded_tensor_product`). -/
theorem maxGradedTensor_hom_ext {X Y E : Type*} [NonUnitalCStarAlgebra X] [Grading X]
    [NonUnitalCStarAlgebra Y] [Grading Y] [NonUnitalCStarAlgebra E] [Grading E]
    {F G : MaxGradedTensor X Y →⋆ᵍ E}
    (h : ∀ a b, F (MaxGradedTensor.tmul a b) = G (MaxGradedTensor.tmul a b)) : F = G :=
  GradedHom.ext fun z => DFunLike.congr_fun
    (MaxGradedTensor.lift_unique F.toNonUnitalStarAlgHom G.toNonUnitalStarAlgHom h) z

variable (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A]

/-- `F₀ = Λ_n ⊗ A` (vault `dirac_asymptotic_morphism`), the module of `D_{n,A}`. -/
abbrev diracFiber : Type u := ExtH n ⊗ᴴ[A] A

/-- `F_D = L²(ℝⁿ) ⊗ F₀` (vault `dirac_asymptotic_morphism`). -/
abbrev diracModule : Type u := L2F A (diracFiber n A) n

/-! ### The Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` -/

section Clifford

variable {n A} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
  [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F]

/-- `(ĉ(v) ⊗ 1)(ĉ(w) ⊗ 1) + (ĉ(w) ⊗ 1)(ĉ(v) ⊗ 1) = -2⟨v, w⟩` on `Λ_n ⊗ F`. -/
theorem cliffTensor_anticomm (v w : V n) :
    cliffTensor A F n v * cliffTensor A F n w + cliffTensor A F n w * cliffTensor A F n v =
      ((-2 * inner ℝ v w : ℝ) : ℂ) • 1 := by
  have e1 : cliffTensor A F n v * cliffTensor A F n w + cliffTensor A F n w * cliffTensor A F n v =
      tensorOne A (ExtH n) F (cliffOp n v * cliffOp n w + cliffOp n w * cliffOp n v) := by
    rw [map_add, map_mul, map_mul]
    rfl
  have e2 : cliffOp n v * cliffOp n w + cliffOp n w * cliffOp n v =
      ScalarHilb.toAdjointable (HilbGrading.exterior n)
        (Analysis.Exterior.cMinus n v * Analysis.Exterior.cMinus n w +
          Analysis.Exterior.cMinus n w * Analysis.Exterior.cMinus n v) := by
    rw [map_add, map_mul, map_mul]
    rfl
  rw [e1, e2, Analysis.Exterior.cMinus_anticomm, map_smul, map_one, map_smul,
    tensorOne_one_ext A F n]

end Clifford

/-- `δ_j = (i ĉ(e_j)) ⊗ 1` on `F₀ = Λ_n ⊗ A` (vault `dirac_asymptotic_morphism`). -/
def diracCliff (j : Fin n) : 𝓛[A](diracFiber n A) :=
  Complex.I • cliffTensor A A n (stdVec j)

/-- Vault `dirac_asymptotic_morphism`: the Clifford system `δ_j = (i ĉ(e_j)) ⊗ 1` on
`F₀ = Λ_n ⊗ A` (vault `module_dirac_operators`, item 2). -/
def diracCliffSystem : CliffordSystem n A (diracFiber n A) where
  δ := diracCliff n A
  isOdd j := by
    rw [IsOdd, diracCliff, map_smul, (isOdd_cliffTensor A A (stdVec j)).grading_eq, smul_neg]
  isSelfAdjoint j := by
    rw [IsSelfAdjoint, diracCliff, star_smul, star_cliffTensor, cliffTensor_neg, Complex.star_def,
      Complex.conj_I, neg_smul, smul_neg, neg_neg]
  anticomm i j := by
    rw [diracCliff, diracCliff, smul_mul_smul, smul_mul_smul, ← smul_add, cliffTensor_anticomm,
      Analysis.Exterior.real_inner_stdVec, smul_smul, Complex.I_mul_I]
    split_ifs <;> norm_num [two_smul, one_add_one_eq_two]

lemma diracCliffSystem_δ (j : Fin n) :
    (diracCliffSystem n A).δ j = Complex.I • cliffTensor A A n (stdVec j) := rfl

/-! ### `D_{n,A}` and the graded commutant of `δ` -/

variable {n A} in
/-- `T` graded-commutes with `δ_j = i ĉ(e_j) ⊗ 1` iff it graded-commutes with `ĉ(e_j) ⊗ 1`. -/
lemma mul_diracCliff_iff (T : 𝓛[A](diracFiber n A)) (j : Fin n) :
    T * diracCliff n A j = diracCliff n A j * grading T ↔
      T * cliffTensor A A n (stdVec j) = cliffTensor A A n (stdVec j) * grading T := by
  rw [diracCliff, mul_smul_comm, smul_mul_assoc]
  exact (smul_right_injective _ Complex.I_ne_zero).eq_iff

variable {n A} in
/-- `D_{n,A} = 𝓛_A(F₀)^δ ∩ 𝒦_A(F₀)`: the Clifford coefficient algebra is the algebra of compact
operators in the graded commutant of the Clifford system `δ`. -/
theorem mem_cliffCoeff_iff_commutant {T : 𝓛[A](diracFiber n A)} :
    T ∈ cliffCoeff A n ↔ T ∈ 𝒦[A](diracFiber n A) ∧ T ∈ (diracCliffSystem n A).commutant := by
  rw [mem_cliffCompactsGen_iff_basis, CliffordSystem.mem_commutant]
  exact and_congr Iff.rfl (forall_congr' fun j => (mul_diracCliff_iff T j).symm)

variable {n A} in
/-- The bridge `D_{n,A} ⊆ 𝓛_A(F₀)^δ`. -/
theorem mem_commutant_of_mem_cliffCoeff {T : 𝓛[A](diracFiber n A)} (hT : T ∈ cliffCoeff A n) :
    T ∈ (diracCliffSystem n A).commutant :=
  (mem_cliffCoeff_iff_commutant.1 hT).2

variable {n A} in
/-- Elements of `D_{n,A}` are compact. -/
theorem mem_compacts_of_mem_cliffCoeff {T : 𝓛[A](diracFiber n A)} (hT : T ∈ cliffCoeff A n) :
    T ∈ 𝒦[A](diracFiber n A) :=
  (mem_cliffCoeff_iff_commutant.1 hT).1

/-! ### The Dirac morphism -/

/-- The inclusion `ψ : C₀(ℝⁿ, D_{n,A}) → C₀(ℝⁿ, 𝓛_A(F₀))`. -/
abbrev diracCoeffIncl : cliffCoeffAlg A n →⋆ᵍ C₀(Rk n, 𝓛[A](diracFiber n A)) :=
  C0.map (cliffCoeff A n).incl

lemma diracCoeffIncl_apply (h : cliffCoeffAlg A n) (x : Rk n) :
    diracCoeffIncl n A h x = (cliffCoeff A n).incl (h x) := rfl

lemma diracCoeffIncl_mem_commutant (h : cliffCoeffAlg A n) (x : Rk n) :
    diracCoeffIncl n A h x ∈ (diracCliffSystem n A).commutant :=
  mem_commutant_of_mem_cliffCoeff (h x).2

lemma diracCoeffIncl_mem_compacts (h : cliffCoeffAlg A n) (x : Rk n) :
    diracCoeffIncl n A h x ∈ 𝒦[A](diracFiber n A) :=
  mem_compacts_of_mem_cliffCoeff (h x).2

/-- `[f(D_t)]` and `[M_{h_t}]` graded-commute in `𝔄 𝓛_A(F_D)` (vault `module_dirac_estimates`,
item 4). -/
theorem gradedCommute_dirac :
    GradedHom.GradedCommute (diracCliffSystem n A).diracAsymp
      ((mulAsymp (C := A) (F := diracFiber n A) (k := n)).comp (diracCoeffIncl n A)) :=
  (diracCliffSystem n A).gradedCommute_diracAsymp_mulAsymp_comp (diracCoeffIncl n A)
    (diracCoeffIncl_mem_commutant n A)

/-- Existence of the Dirac morphism (vault `dirac_asymptotic_morphism_proof`, "The morphism"):
a graded ⋆-homomorphism `𝒮 ⊗̂_max C → 𝔄 𝒦_A(F_D)` whose composite with the inclusion into
`𝔄 𝓛_A(F_D)` is the product map of `f ↦ [f(D_t)]` and `h ↦ [M_{h_t}]`. -/
theorem exists_diracMorphism :
    ∃ d : SuspAsymptoticHom (cliffCoeffAlg A n) 𝒦[A](GHilb.of (A := A) (diracModule n A)),
      (AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl).comp d =
        MaxGradedTensor.lift (diracCliffSystem n A).diracAsymp
          ((mulAsymp (C := A) (F := diracFiber n A) (k := n)).comp (diracCoeffIncl n A))
          (gradedCommute_dirac n A) :=
  (diracCliffSystem n A).exists_suspAsymptoticHom (diracCoeffIncl n A)
    (diracCoeffIncl_mem_commutant n A) (diracCoeffIncl_mem_compacts n A)

/-- **Vault `dirac_asymptotic_morphism`.** The Dirac asymptotic morphism
`d_{n,A} : 𝒮 ⊗̂_max (𝒞_n ⊗̂ A) → 𝔄 𝒦_A(L²(ℝⁿ) ⊗ (Λ_n ⊗ A))`, characterized by
`d_{n,A}(f ⊗̂ h) = [t ↦ f(D_t) M_{h_t}]` (`diracMorphism_tmul`, `diracMorphism_tmul_eq_mk`) and
unique with this property (`diracMorphism_unique`). -/
def diracMorphism :
    SuspAsymptoticHom (cliffCoeffAlg A n) 𝒦[A](GHilb.of (A := A) (diracModule n A)) :=
  (exists_diracMorphism n A).choose

/-- The defining property of `d_{n,A}`: its composite with the inclusion
`𝔄 𝒦_A(F_D) → 𝔄 𝓛_A(F_D)` is the product map of `f ↦ [f(D_t)]` and `h ↦ [M_{h_t}]`. -/
theorem diracMorphism_spec :
    (AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl).comp
        (diracMorphism n A) =
      MaxGradedTensor.lift (diracCliffSystem n A).diracAsymp
        ((mulAsymp (C := A) (F := diracFiber n A) (k := n)).comp (diracCoeffIncl n A))
        (gradedCommute_dirac n A) :=
  (exists_diracMorphism n A).choose_spec

/-- Vault `dirac_asymptotic_morphism`: `d_{n,A}(f ⊗̂ h) = [f(D_t)] [M_{h_t}]` in `𝔄 𝓛_A(F_D)`. -/
theorem diracMorphism_tmul (f : 𝒮) (h : cliffCoeffAlg A n) :
    AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl
        (diracMorphism n A (MaxGradedTensor.tmul f h)) =
      (diracCliffSystem n A).diracAsymp f *
        mulAsymp (C := A) (F := diracFiber n A) (k := n) (diracCoeffIncl n A h) :=
  (DFunLike.congr_fun (exists_diracMorphism n A).choose_spec (MaxGradedTensor.tmul f h)).trans
    (MaxGradedTensor.lift_tmul _ _ _ f h)

/-- The path `t ↦ f(D_t) M_{h_t}` on `T = [1, ∞)`, `h_t(x) = h(x/t)`. -/
def diracPath (f : 𝒮) (h : cliffCoeffAlg A n) : Ray →ᵇ 𝓛[A](diracModule n A) :=
  BoundedPath.ofHomFamily (fun t : Ray => (diracCliffSystem n A).diracCalc t)
      (diracCliffSystem n A).continuous_diracCalc_ray f *
    BoundedPath.ofHomFamily
      (fun t : Ray => (mulHom (C := A) (F := diracFiber n A) (k := n)).comp (dil t))
      continuous_mulHom_dil_ray (diracCoeffIncl n A h)

lemma diracPath_apply (f : 𝒮) (h : cliffCoeffAlg A n) (t : Ray) :
    diracPath n A f h t =
      (diracCliffSystem n A).diracCalc t f *
        mulHom (C := A) (F := diracFiber n A) (k := n) (dil t (diracCoeffIncl n A h)) :=
  rfl

/-- Vault `dirac_asymptotic_morphism`: `d_{n,A}(f ⊗̂ h) = [t ↦ f(D_t) M_{h_t}]`. -/
theorem diracMorphism_tmul_eq_mk (f : 𝒮) (h : cliffCoeffAlg A n) :
    AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl
        (diracMorphism n A (MaxGradedTensor.tmul f h)) =
      AsymptoticAlgebra.mk _ (diracPath n A f h) :=
  (diracMorphism_tmul n A f h).trans (map_mul (AsymptoticAlgebra.mk _) _ _).symm

/-- Vault `dirac_asymptotic_morphism`: uniqueness of `d_{n,A}`. Any suspended asymptotic morphism
`𝒮 ⊗̂ C ⇢ 𝒦_A(F_D)` with `d(f ⊗̂ h) = [f(D_t) M_{h_t}]` is `d_{n,A}`. -/
theorem diracMorphism_unique
    (d : SuspAsymptoticHom (cliffCoeffAlg A n) 𝒦[A](GHilb.of (A := A) (diracModule n A)))
    (hd : ∀ (f : 𝒮) (h : cliffCoeffAlg A n),
      AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl
          (d (MaxGradedTensor.tmul f h)) =
        (diracCliffSystem n A).diracAsymp f *
          mulAsymp (C := A) (F := diracFiber n A) (k := n) (diracCoeffIncl n A h)) :
    d = diracMorphism n A :=
  maxGradedTensor_hom_ext fun f h =>
    AsymptoticAlgebra.map_injective _ (ClosedStarIdeal.incl_injective _)
      ((hd f h).trans (diracMorphism_tmul n A f h).symm)

/-- Vault `dirac_asymptotic_morphism`: there is a unique graded ⋆-homomorphism
`d : 𝒮 ⊗̂_max C → 𝔄 𝒦_A(F_D)` with `d(f ⊗̂ h) = [t ↦ f(D_t) M_{h_t}]`. -/
theorem existsUnique_diracMorphism :
    ∃! d : SuspAsymptoticHom (cliffCoeffAlg A n) 𝒦[A](GHilb.of (A := A) (diracModule n A)),
      ∀ (f : 𝒮) (h : cliffCoeffAlg A n),
        AsymptoticAlgebra.map (𝒦[A](GHilb.of (A := A) (diracModule n A))).incl
            (d (MaxGradedTensor.tmul f h)) =
          AsymptoticAlgebra.mk _ (diracPath n A f h) :=
  ⟨diracMorphism n A, diracMorphism_tmul_eq_mk n A, fun d hd =>
    diracMorphism_unique n A d fun f h =>
      (hd f h).trans (diracMorphism_tmul_eq_mk n A f h ▸ diracMorphism_tmul n A f h)⟩

/-! ### The induced K-map -/

/-- **Vault `dirac_asymptotic_morphism`.** The homomorphism `(d_{n,A})_* : K(𝒞_n ⊗̂ A) → K(A)`
induced by the Dirac morphism (vault `asymptotic_morphism_induces_k_homomorphism`). -/
def diracKMap : K (cliffCoeffAlg A n) →+ K A := suspKMap (diracMorphism n A)

/-- The unified-construction formula `(d_{n,A})_*[H ⊗ C, Φ] = [H ⊗ F_D, d_H ∘ (id ⊗̂ Φ) ∘ Δ]_𝔄`
for every separable graded Hilbert space `H`. -/
theorem diracKMap_mk (H : GHilb ℂ) [TopologicalSpace.SeparableSpace H]
    (Φ : 𝒮 →⋆ᵍ 𝒦[cliffCoeffAlg A n](H ⊗ᴴ[cliffCoeffAlg A n] cliffCoeffAlg A n)) :
    diracKMap n A (K.mk ⟨GHilb.of (H ⊗ᴴ[cliffCoeffAlg A n] cliffCoeffAlg A n), Φ⟩) =
      cayleyClass (GHilb.of (H ⊗ᴴ[A] diracModule n A)) (suspCycleHom (diracMorphism n A) H Φ) :=
  suspKMap_mk (diracMorphism n A) H Φ

end IndexTheory.Bott

end
