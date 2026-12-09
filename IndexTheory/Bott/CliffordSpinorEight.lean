/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordSpinor
public import IndexTheory.KTheory.CornerStability
public import IndexTheory.KTheory.EuclideanSuspension

@[expose] public section

/-!
# The eight-dimensional spinor isomorphism `D_{8,B} ≅ 𝒦_B(Λ_4 ⊗ B)`

Vault: `statements/eight_clifford_coefficient_matrix.md` with its proof (plain version; the Real
version is in `Real/`). For every graded C⋆-algebra `B` we construct mutually inverse graded
⋆-homomorphisms `spinorHom8 B : D_{8,B} → 𝒦_B(S ⊗ B)` and `spinorInv8 B`, `S = Λ_4 = ExtH 4`.

## The spinor representation `Cliff(ℝ⁸) ≅ End(Λ_4)`

On `Λ_4` write `p_j = c₊(e_j)` (odd, self-adjoint, `p_j² = 1`) and `q_j = c₋(e_j) = ĉ(e_j)` (odd,
skew-adjoint, `q_j² = -1`), `j < 4`, and `Q = q_0 q_1 q_2 q_3` (even, self-adjoint, `Q² = 1`,
`Q q_j = -q_j Q`, `Q p_j = p_j Q`). The eight operators `p_j`, `Q q_j` (`spin8Gen`) are odd,
self-adjoint, real, square to `1` and anticommute, so `c(e_j) ↦ p_j`, `c(e_{4+j}) ↦ Q q_j` defines
a graded ⋆-homomorphism `cliffSpinor8 : Cliff_ℂ(ℝ⁸) = cliffAlg 8 → 𝓛_ℂ(Λ_4)`.

It is onto: its range contains `Q` (the product of the last four generators, up to sign), hence the
`q_j`, hence the vacuum projection `P = ∏_j (1 + p_j q_j)/2 = |e_∅⟩⟨e_∅|` and with the ordered
products `c_I` of the `p_j` all rank-one operators `c_I P c_J⋆ = |e_I⟩⟨e_J|` (vault: the matrix
units `ε_I P ε_J⋆`). Both sides have dimension `2⁸ = 16²`, so it is bijective.

## Main definitions

* `cspLiftF g` — the algebra map `Cliff_ℂ(ℂᵐ) → R` of a family of anticommuting symmetries.
* `spin8Gen`, `cliffSpinor8 : (cliffAlg 8).Carrier →⋆ᵍ 𝒦[ℂ](ExtH 4)` (bijective).
* `spinorHom8 B : D_{8,B} →⋆ᵍ CompactsAlg B (ExtH 4 ⊗ᴴ[B] B)` (bijective) and `spinorInv8 B`.
* The coefficient maps act entrywise: `(id ⊗ ψ)(1 ⊗̂ L_a) = 1 ⊗̂ L_{ψ(a)}`
  (`coeffCompacts_oneTensor_leftMul`, from `1 ⊗̂ θ_{b,c} = ∑_I θ_{e_I ⊗ ε^{|I|}b, e_I ⊗ ε^{|I|}c}`
  and density of the `b c`), hence `(id ⊗ ψ)((X ⊗ 1)(1 ⊗̂ L_a)) = (X ⊗ 1)(1 ⊗̂ L_{ψ(a)})`
  (`cliffCoeffHom_cliffComparison_tmul`), so `C_ψ ∘ Φ_A = Φ_{A'} ∘ (id ⊗̂ ψ)`
  (`cliffCoeffHom_comp_cliffComparison`).
* The corner element `corner8 A = κ_A = Φ_A⁻¹ ∘ η_A : A → D_{8,A}` of the vacuum `e_∅ ∈ Λ_4`,
  `κ_A(a) = (X₀ ⊗ 1)(1 ⊗̂ L_a)` (`corner8_eq`), natural (`cliffCoeffHom_comp_corner8`); and
  `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))` carries `C₀(Y, η_B)` to `η_{C₀(Y,B)}`
  (`C0compactsIso_hom_comp_cornerHom`).

## Deviations

* No matrix entries are used (vault `compact_matrices_in_a_homogeneous_basis` is not formalized):
  `D_{8,B} ≅ 𝒦_B(Λ_4 ⊗ B)` is the composite `cliffComparisonInv`, `cliffSpinor8 ⊗̂ id`, `ampJ`, and
  the vault's entrywise coefficient rule `C_ψ = Φ_{A'}⁻¹ M_S(ψ) Φ_A` is replaced by its
  consequences `cliffCoeffHom_comp_cliffComparison` and `cliffCoeffHom_comp_corner8` (the latter is
  what eightfold periodicity uses).
* Bijectivity of the spinor representation is proved via surjectivity (vacuum projection and
  rank-one operators `c_I P c_J⋆`, built from `c₊` products instead of the vault's creation products
  `ε_I`) and a dimension count, with `Cliff_ℂ(ℂ⁸)` from Mathlib's `CliffordAlgebra`.
-/

open scoped ComplexOrder RightActions ZeroAtInfty

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory
open Analysis.Exterior (V stdVec basisVec Λ)

/-! ### Sign-commutation in a ring -/

section SignComm

variable {R : Type*} [Ring R]

/-- `x a = s (a x)` for a sign `s = ±1`. -/
def SComm (s : ℤ) (x a : R) : Prop := x * a = s • (a * x)

lemma SComm.mul {s t : ℤ} {x a b : R} (ha : SComm s x a) (hb : SComm t x b) :
    SComm (s * t) x (a * b) := by
  unfold SComm at *
  rw [← mul_assoc, ha, smul_mul_assoc, mul_assoc, hb, mul_smul_comm, smul_smul, mul_assoc,
    mul_comm s t]

lemma SComm.of_anticomm {x a : R} (h : x * a = -(a * x)) : SComm (-1) x a := by
  rw [SComm, h, neg_one_zsmul]

lemma SComm.self (x : R) : SComm 1 x x := by rw [SComm, one_zsmul]

lemma SComm.eq_neg {x a : R} (h : SComm (-1) x a) : x * a = -(a * x) := by
  rw [h, neg_one_zsmul]

lemma SComm.eq {x a : R} (h : SComm 1 x a) : x * a = a * x := by rw [h, one_zsmul]

end SignComm

/-! ### The operator `Q = q₀ q₁ q₂ q₃` in an abstract ring -/

section AbstractQ

variable {R : Type*} [Ring R] (q : Fin 4 → R)

/-- `Q = q₀ q₁ q₂ q₃`. -/
def sp8Q : R := q 0 * q 1 * q 2 * q 3

variable {q} (hqq : ∀ i, q i * q i = -1) (hqa : ∀ i j, i ≠ j → q i * q j = -(q j * q i))
include hqq hqa

lemma sp8_scomm_q (j : Fin 4) : SComm (-1) (q j) (sp8Q q) := by
  have h : ∀ i, SComm (if i = j then 1 else -1) (q j) (q i) := fun i => by
    split_ifs with hij
    · subst hij; exact SComm.self _
    · exact SComm.of_anticomm (hqa j i (Ne.symm hij))
  have := (((h 0).mul (h 1)).mul (h 2)).mul (h 3)
  fin_cases j <;> simpa [sp8Q] using this

lemma sp8_q_mul_Q (j : Fin 4) : q j * sp8Q q = -(sp8Q q * q j) := (sp8_scomm_q hqq hqa j).eq_neg

omit hqq in
lemma sp8_swap {i j : Fin 4} (h : i ≠ j) (X : R) : q i * (q j * X) = -(q j * (q i * X)) := by
  rw [← mul_assoc, hqa i j h, neg_mul, mul_assoc]

omit hqa in
lemma sp8_sq (i : Fin 4) (X : R) : q i * (q i * X) = -X := by
  rw [← mul_assoc, hqq i, neg_one_mul]

lemma sp8_Q_mul_self : sp8Q q * sp8Q q = 1 := by
  have s10 := sp8_swap hqa (q := q) (i := 1) (j := 0) (by decide)
  have s20 := sp8_swap hqa (q := q) (i := 2) (j := 0) (by decide)
  have s21 := sp8_swap hqa (q := q) (i := 2) (j := 1) (by decide)
  have s30 := sp8_swap hqa (q := q) (i := 3) (j := 0) (by decide)
  have s31 := sp8_swap hqa (q := q) (i := 3) (j := 1) (by decide)
  have s32 := sp8_swap hqa (q := q) (i := 3) (j := 2) (by decide)
  have d0 := sp8_sq hqq (q := q) (i := 0)
  have d1 := sp8_sq hqq (q := q) (i := 1)
  have d2 := sp8_sq hqq (q := q) (i := 2)
  simp only [sp8Q, mul_assoc, s10, s20, s21, s30, s31, s32, d0, d1, d2, hqq, mul_neg,
    neg_neg]

omit hqq hqa in
/-- `p Q = Q p` for `p` anticommuting with all `q_i`. -/
lemma sp8_p_mul_Q {p : R} (hp : ∀ i, p * q i = -(q i * p)) : p * sp8Q q = sp8Q q * p := by
  have := ((((SComm.of_anticomm (hp 0)).mul (SComm.of_anticomm (hp 1))).mul
    (SComm.of_anticomm (hp 2))).mul (SComm.of_anticomm (hp 3)))
  rw [SComm] at this
  unfold sp8Q
  rw [this]; norm_num

omit hqa in
/-- `Q⋆ = Q` for skew-adjoint `q_i` (`Q⋆ Q = 1 = Q Q`). -/
lemma sp8_star_Q [StarRing R] (hqs : ∀ i, star (q i) = -q i) (hQ : sp8Q q * sp8Q q = 1) :
    star (sp8Q q) = sp8Q q := by
  have h : star (sp8Q q) * sp8Q q = 1 := by
    have d : ∀ i (X : R), star (q i) * (q i * X) = X := fun i X => by
      rw [hqs, ← mul_assoc, neg_mul, hqq, neg_neg, one_mul]
    have d' : ∀ i, star (q i) * q i = 1 := fun i => by rw [hqs, neg_mul, hqq, neg_neg]
    simp only [sp8Q, star_mul, mul_assoc, d, d']
  calc star (sp8Q q) = star (sp8Q q) * (sp8Q q * sp8Q q) := by rw [hQ, mul_one]
    _ = sp8Q q := by rw [← mul_assoc, h, one_mul]

end AbstractQ

/-! ### Clifford algebras on families of anticommuting symmetries -/

section FamilyLift

variable {m : ℕ}

variable (m) in
/-- The quadratic form `z ↦ ∑ zᵢ²` on `ℂᵐ`; `CliffordAlgebra (cspQF m)` is `Cliff_ℂ(ℂᵐ)`. -/
def cspQF : QuadraticForm ℂ (Fin m → ℂ) := QuadraticMap.weightedSumSquares ℂ fun _ => (1 : ℂ)

lemma cspQF_apply (z : Fin m → ℂ) : cspQF m z = ∑ i, z i * z i := by
  simp [cspQF, QuadraticMap.weightedSumSquares_apply]

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `z ↦ ∑ zᵢ gᵢ`. -/
def cspGenF (g : Fin m → R) : (Fin m → ℂ) →ₗ[ℂ] R :=
  ∑ i, (LinearMap.proj i).smulRight (g i)

lemma cspGenF_apply (g : Fin m → R) (z : Fin m → ℂ) : cspGenF g z = ∑ i, z i • g i := by
  simp [cspGenF]

/-- `(∑ zᵢ gᵢ)² = ∑ zᵢ²` for anticommuting symmetries `gᵢ`. -/
lemma cspGenF_mul_self (g : Fin m → R)
    (hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0) (z : Fin m → ℂ) :
    cspGenF g z * cspGenF g z = algebraMap ℂ R (cspQF m z) := by
  rw [cspGenF_apply, Finset.sum_mul_sum, cspQF_apply, Algebra.algebraMap_eq_smul_one,
    Finset.sum_smul]
  set S := ∑ i, ∑ j, z i • g i * z j • g j
  have h2 : S + S = ∑ i, (2 : ℂ) • ((z i * z i) • (1 : R)) := by
    have e : S = ∑ i, ∑ j, z j • g j * z i • g i := Finset.sum_comm
    conv_lhs => rhs; rw [e]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [smul_mul_smul_comm, mul_comm (z _) (z i)]
    simp_rw [← smul_add, hg]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl, smul_smul,
      show (2 : R) = (2 : ℂ) • (1 : R) by rw [two_smul, one_add_one_eq_two], smul_smul]
    congr 1
    ring
  have h2' : (2 : ℂ) • S = (2 : ℂ) • ∑ i, (z i * z i) • (1 : R) := by
    rw [two_smul, h2, Finset.smul_sum]
  exact smul_right_injective R (two_ne_zero (α := ℂ)) h2'

/-- The algebra map `Cliff_ℂ(ℂᵐ) → R`, `ι(e_i) ↦ gᵢ`, for anticommuting symmetries
`gᵢ gⱼ + gⱼ gᵢ = 2 δᵢⱼ` (Mathlib's universal property `CliffordAlgebra.lift`). -/
def cspLiftF (g : Fin m → R) (hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0) :
    CliffordAlgebra (cspQF m) →ₐ[ℂ] R :=
  CliffordAlgebra.lift (cspQF m) ⟨cspGenF g, cspGenF_mul_self g hg⟩

variable {g : Fin m → R} {hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0}

lemma cspLiftF_ι (z : Fin m → ℂ) :
    cspLiftF g hg (CliffordAlgebra.ι (cspQF m) z) = ∑ i, z i • g i :=
  (CliffordAlgebra.lift_ι_apply _ _ _).trans (cspGenF_apply g z)

lemma cspLiftF_ι_single (i : Fin m) :
    cspLiftF g hg (CliffordAlgebra.ι (cspQF m) (Pi.single i 1)) = g i := by
  rw [cspLiftF_ι, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]

variable (m) in
/-- The ordered product `ι(e_{i₁}) ⋯ ι(e_{i_p})` in `Cliff_ℂ(ℂᵐ)`. -/
def cspProdF (I : Finset (Fin m)) : CliffordAlgebra (cspQF m) :=
  ((I.sort (· ≤ ·)).map fun i => CliffordAlgebra.ι (cspQF m) (Pi.single i 1)).prod

lemma cspLiftF_cspProdF (I : Finset (Fin m)) :
    cspLiftF g hg (cspProdF m I) = ((I.sort (· ≤ ·)).map g).prod := by
  rw [cspProdF, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => cspLiftF_ι_single i

variable (m) in
lemma finrank_cspCliffF : Module.finrank ℂ (CliffordAlgebra (cspQF m)) = 2 ^ m := by
  have := Module.Finite.of_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
  rw [(CliffordAlgebra.equivExterior (cspQF m)).finrank_eq,
    Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra,
    Fintype.card_finset, Fintype.card_fin]

instance : FiniteDimensional ℂ (CliffordAlgebra (cspQF m)) := by
  have := Module.Finite.of_basis (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
  exact Module.Finite.equiv (CliffordAlgebra.equivExterior (cspQF m)).symm

end FamilyLift

/-! ### The Clifford generators `c(e_j)` on `Λ_m` -/

section CliffGens

variable {m : ℕ}

lemma sp8_cliffGen_anticomm (i j : Fin m) :
    cliffGen m (stdVec i) * cliffGen m (stdVec j) + cliffGen m (stdVec j) * cliffGen m (stdVec i) =
      if i = j then 2 else 0 := by
  rw [cliffGen_anticomm, Analysis.Exterior.real_inner_stdVec]
  split_ifs
  · rw [mul_one, show ((2 : ℝ) : ℂ) = 2 by norm_num, two_smul, one_add_one_eq_two]
  · simp

variable (m) in
/-- `Cliff_ℂ(ℂᵐ) → 𝓛_ℂ(Λ_m)`, `ι(e_j) ↦ c(e_j)`; it is an isomorphism onto `cliffAlg m`. -/
def cspLA : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH m) :=
  cspLiftF (fun j => cliffGen m (stdVec j)) sp8_cliffGen_anticomm

lemma cspLA_cspProdF (I : Finset (Fin m)) : cspLA m (cspProdF m I) = cliffProd m I :=
  cspLiftF_cspProdF I

lemma cspLA_ι_single (i : Fin m) :
    cspLA m (CliffordAlgebra.ι (cspQF m) (Pi.single i 1)) = cliffGen m (stdVec i) :=
  cspLiftF_ι_single i

lemma cspLA_mem (x : CliffordAlgebra (cspQF m)) : cspLA m x ∈ cliffAlg m := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact SMulMemClass.smul_mem (s := (cliffAlg m).toNonUnitalStarSubalgebra) _ one_mem_cliffAlg
  | ι z =>
    rw [cspLA, cspLiftF_ι]
    exact (cliffAlg m).toNonUnitalStarSubalgebra.sum_mem fun i _ =>
      SMulMemClass.smul_mem _ (cliffGen_mem_cliffAlg _)
  | mul x y hx hy => rw [map_mul]; exact (cliffAlg m).toNonUnitalStarSubalgebra.mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact (cliffAlg m).toNonUnitalStarSubalgebra.add_mem hx hy

lemma cspLA_injective : Function.Injective (cspLA m) :=
  csp_injective_of_linearIndependent (cspLA m).toLinearMap (cspProdF m)
    (by
      convert (linearIndependent_cliffProd (m := m)) using 1
      funext I
      exact cspLA_cspProdF I)
    (by rw [finrank_cspCliffF, Fintype.card_finset, Fintype.card_fin])

lemma exists_cspLA_eq {X : 𝓛[ℂ](ExtH m)} (hX : X ∈ cliffAlg m) : ∃ x, cspLA m x = X := by
  have h : Submodule.span ℂ (Set.range (cliffProd m)) ≤ LinearMap.range (cspLA m).toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨I, rfl⟩; exact ⟨cspProdF m I, cspLA_cspProdF I⟩)
  exact h (mem_cliffAlg_iff_mem_span.1 hX)

end CliffGens

/-! ### The eight spinor generators on `Λ_4` -/

section Gens

/-- `p_j = c₊(e_j)` on `Λ_4`. -/
abbrev sp8p (j : Fin 4) : 𝓛[ℂ](ExtH 4) := cliffGen 4 (stdVec j)

/-- `q_j = c₋(e_j) = ĉ(e_j)` on `Λ_4`. -/
abbrev sp8q (j : Fin 4) : 𝓛[ℂ](ExtH 4) := cliffOp 4 (stdVec j)

/-- `Q = q_0 q_1 q_2 q_3` on `Λ_4`. -/
abbrev sp8Qop : 𝓛[ℂ](ExtH 4) := sp8Q sp8q

lemma sp8q_mul_self (j : Fin 4) : sp8q j * sp8q j = -1 := (isCliffGen_cliffOp j).sq

lemma sp8q_anticomm {i j : Fin 4} (h : i ≠ j) : sp8q i * sp8q j = -(sp8q j * sp8q i) := by
  have := cliffOp_anticomm (stdVec i) (stdVec j)
  rw [Analysis.Exterior.real_inner_stdVec, ite_eq_right h] at this
  simp only [mul_zero, Complex.ofReal_zero, zero_smul] at this
  exact eq_neg_of_add_eq_zero_left this

lemma sp8p_mul_q (i j : Fin 4) : sp8p i * sp8q j = -(sp8q j * sp8p i) :=
  cliffGen_mul_cliffOp _ _

lemma sp8p_mul_self (j : Fin 4) : sp8p j * sp8p j = 1 := csp_cliffGen_stdVec_mul_self j

lemma sp8p_anticomm {i j : Fin 4} (h : i ≠ j) : sp8p i * sp8p j = -(sp8p j * sp8p i) := by
  have := sp8_cliffGen_anticomm i j
  rw [ite_eq_right h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma sp8Qop_mul_self : sp8Qop * sp8Qop = 1 :=
  sp8_Q_mul_self sp8q_mul_self fun _ _ h => sp8q_anticomm h

lemma sp8q_mul_Qop (j : Fin 4) : sp8q j * sp8Qop = -(sp8Qop * sp8q j) :=
  sp8_q_mul_Q sp8q_mul_self (fun _ _ h => sp8q_anticomm h) j

lemma sp8p_mul_Qop (j : Fin 4) : sp8p j * sp8Qop = sp8Qop * sp8p j :=
  sp8_p_mul_Q fun i => sp8p_mul_q j i

lemma star_sp8Qop : star sp8Qop = sp8Qop :=
  sp8_star_Q sp8q_mul_self (fun _ => star_cliffOp _) sp8Qop_mul_self

lemma isEven_sp8Qop : IsEven sp8Qop := by
  change grading (sp8q 0 * sp8q 1 * sp8q 2 * sp8q 3) = _
  rw [map_mul, map_mul, map_mul, isOdd_cliffOp, isOdd_cliffOp, isOdd_cliffOp, isOdd_cliffOp]
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

/-- `(Q q_a)(Q q_b) = -q_a q_b`. -/
lemma sp8_Qq_mul_Qq (a b : Fin 4) :
    sp8Qop * sp8q a * (sp8Qop * sp8q b) = -(sp8q a * sp8q b) := by
  rw [mul_assoc, ← mul_assoc (sp8q a), sp8q_mul_Qop, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
    sp8Qop_mul_self, one_mul]

/-- The eight spinor generators `p_0, …, p_3, Q q_0, …, Q q_3` on `Λ_4`. -/
def spin8Gen : Fin 8 → 𝓛[ℂ](ExtH 4) :=
  Fin.addCases (m := 4) (n := 4) sp8p fun j => sp8Qop * sp8q j

@[simp] lemma spin8Gen_castAdd (j : Fin 4) : spin8Gen (Fin.castAdd 4 j) = sp8p j :=
  Fin.addCases_left _

@[simp] lemma spin8Gen_natAdd (j : Fin 4) : spin8Gen (Fin.natAdd 4 j) = sp8Qop * sp8q j :=
  Fin.addCases_right _

lemma sp8_castAdd_ne_natAdd (a b : Fin 4) : Fin.castAdd 4 a ≠ Fin.natAdd 4 b := fun e => by
  have := congrArg Fin.val e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma spin8Gen_anticomm (i j : Fin 8) :
    spin8Gen i * spin8Gen j + spin8Gen j * spin8Gen i = if i = j then 2 else 0 := by
  refine Fin.addCases (m := 4) (n := 4) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := 4) (n := 4) (fun b => ?_) (fun b => ?_) j
  · simp only [spin8Gen_castAdd]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, sp8p_mul_self, one_add_one_eq_two]
    · rw [ite_eq_right (fun e => h (Fin.castAdd_inj.1 e)), sp8p_anticomm h, neg_add_cancel]
  · simp only [spin8Gen_castAdd, spin8Gen_natAdd]
    rw [ite_eq_right (sp8_castAdd_ne_natAdd a b), ← mul_assoc, sp8p_mul_Qop, mul_assoc,
      mul_assoc, sp8p_mul_q, mul_neg, neg_add_cancel]
  · simp only [spin8Gen_castAdd, spin8Gen_natAdd]
    rw [ite_eq_right (Ne.symm (sp8_castAdd_ne_natAdd b a)), ← mul_assoc, sp8p_mul_Qop, mul_assoc,
      mul_assoc, sp8p_mul_q, mul_neg, add_neg_cancel]
  · simp only [spin8Gen_natAdd, sp8_Qq_mul_Qq]
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, sp8q_mul_self, neg_neg, one_add_one_eq_two]
    · rw [ite_eq_right (fun e => h ((Fin.natAdd_inj 4).1 e)), sp8q_anticomm h, neg_neg,
        add_neg_cancel]

lemma star_spin8Gen (j : Fin 8) : star (spin8Gen j) = spin8Gen j := by
  refine Fin.addCases (m := 4) (n := 4) (fun a => ?_) (fun a => ?_) j
  · simp only [spin8Gen_castAdd]; exact star_cliffGen _
  · simp only [spin8Gen_natAdd]
    rw [star_mul, star_cliffOp, star_sp8Qop, neg_mul, sp8q_mul_Qop, neg_neg]

lemma isOdd_spin8Gen (j : Fin 8) : IsOdd (spin8Gen j) := by
  refine Fin.addCases (m := 4) (n := 4) (fun a => ?_) (fun a => ?_) j
  · simp only [spin8Gen_castAdd]; exact isOdd_cliffGen _
  · simp only [spin8Gen_natAdd]
    rw [IsOdd, map_mul, isEven_sp8Qop, isOdd_cliffOp, mul_neg]

end Gens

/-! ### The spinor representation `Cliff_ℂ(ℂ⁸) → 𝓛_ℂ(Λ_4)` is onto -/

section Onto

open Analysis.Exterior (epsB iotaB diag)

/-- `Cliff_ℂ(ℂ⁸) → 𝓛_ℂ(Λ_4)`, `ι(e_j) ↦ spin8Gen j`. -/
def cspS8 : CliffordAlgebra (cspQF 8) →ₐ[ℂ] 𝓛[ℂ](ExtH 4) :=
  cspLiftF spin8Gen spin8Gen_anticomm

lemma cspS8_ι_single (j : Fin 8) :
    cspS8 (CliffordAlgebra.ι (cspQF 8) (Pi.single j 1)) = spin8Gen j :=
  cspLiftF_ι_single j

lemma spin8Gen_mem (j : Fin 8) : spin8Gen j ∈ cspS8.range := ⟨_, cspS8_ι_single j⟩

lemma sp8p_mem (j : Fin 4) : sp8p j ∈ cspS8.range := by
  rw [← spin8Gen_castAdd]; exact spin8Gen_mem _

lemma sp8Qq_mem (j : Fin 4) : sp8Qop * sp8q j ∈ cspS8.range := by
  rw [← spin8Gen_natAdd]; exact spin8Gen_mem _

/-- `Q = (Q q_0)(Q q_1)(Q q_2)(Q q_3)`. -/
lemma sp8Qop_eq_prod : sp8Qop =
    sp8Qop * sp8q 0 * (sp8Qop * sp8q 1) * (sp8Qop * sp8q 2 * (sp8Qop * sp8q 3)) := by
  rw [sp8_Qq_mul_Qq, sp8_Qq_mul_Qq, neg_mul_neg]
  simp only [sp8Qop, sp8Q, mul_assoc]

lemma sp8Qop_mem : sp8Qop ∈ cspS8.range := by
  rw [sp8Qop_eq_prod]
  exact mul_mem (mul_mem (sp8Qq_mem 0) (sp8Qq_mem 1)) (mul_mem (sp8Qq_mem 2) (sp8Qq_mem 3))

lemma sp8q_mem (j : Fin 4) : sp8q j ∈ cspS8.range := by
  have : sp8q j = sp8Qop * (sp8Qop * sp8q j) := by rw [← mul_assoc, sp8Qop_mul_self, one_mul]
  rw [this]; exact mul_mem sp8Qop_mem (sp8Qq_mem j)

/-- The ⋆-isomorphism `(Λ_4 →L Λ_4) ≅ 𝓛_ℂ(Λ_4)`. -/
abbrev sp8T := ScalarHilb.toAdjointable (HilbGrading.exterior 4)

/-- `(1 + p_j q_j)/2 = 1 - ε_j ι_j = diag(e_K ↦ [j ∉ K])`. -/
lemma sp8_half_one_add_pq (j : Fin 4) :
    (1 / 2 : ℂ) • (1 + sp8p j * sp8q j) =
      sp8T (diag fun K => if j ∈ K then 0 else 1) := by
  have hp : sp8p j = sp8T (epsB j + iotaB j) := by
    change sp8T (Analysis.Exterior.cPlus 4 (stdVec j)) = _
    rw [Analysis.Exterior.cPlus, LinearMap.add_apply, Analysis.Exterior.eps_stdVec,
      Analysis.Exterior.iota_stdVec]
  have hq : sp8q j = sp8T (epsB j - iotaB j) := by
    change sp8T (Analysis.Exterior.cMinus 4 (stdVec j)) = _
    rw [Analysis.Exterior.cMinus, LinearMap.sub_apply, Analysis.Exterior.eps_stdVec,
      Analysis.Exterior.iota_stdVec]
  have hie : iotaB j * epsB j = 1 - epsB j * iotaB j := by
    rw [eq_sub_iff_add_eq, Analysis.Exterior.iotaB_epsB, ite_eq_left rfl]
  have hΛ : (1 / 2 : ℂ) • (1 + (epsB j + iotaB j) * (epsB j - iotaB j)) =
      (1 : Λ 4 →L[ℂ] Λ 4) - epsB j * iotaB j := by
    rw [add_mul, mul_sub, mul_sub, Analysis.Exterior.epsB_mul_self,
      Analysis.Exterior.iotaB_mul_self, hie]
    module
  have hd : (1 : Λ 4 →L[ℂ] Λ 4) - epsB j * iotaB j = diag fun K => if j ∈ K then 0 else 1 := by
    rw [Analysis.Exterior.epsB_mul_iotaB_self, ← Analysis.Exterior.diag_one]
    ext x K
    simp only [sub_apply, PiLp.sub_apply, Analysis.Exterior.diag_apply]
    split_ifs <;> ring
  rw [hp, hq, ← map_mul, ← map_one sp8T, ← map_add, ← map_smul, hΛ, hd]

/-- The vacuum projection `P = |e_∅⟩⟨e_∅|` on `Λ_4`. -/
def sp8Vac : 𝓛[ℂ](ExtH 4) := sp8T (diag fun K => if K = ∅ then 1 else 0)

lemma sp8Vac_eq_prod : sp8Vac = (1 / 2 : ℂ) • (1 + sp8p 0 * sp8q 0) *
    ((1 / 2 : ℂ) • (1 + sp8p 1 * sp8q 1)) * ((1 / 2 : ℂ) • (1 + sp8p 2 * sp8q 2)) *
      ((1 / 2 : ℂ) • (1 + sp8p 3 * sp8q 3)) := by
  rw [sp8_half_one_add_pq, sp8_half_one_add_pq, sp8_half_one_add_pq, sp8_half_one_add_pq,
    ← map_mul, ← map_mul, ← map_mul, Analysis.Exterior.diag_mul, Analysis.Exterior.diag_mul,
    Analysis.Exterior.diag_mul, sp8Vac]
  congr 2
  funext K
  rcases K.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  · rw [ite_eq_right (Finset.ne_empty_of_mem hj)]
    fin_cases j <;> simp_all

lemma sp8Vac_mem : sp8Vac ∈ cspS8.range := by
  have h : ∀ j, (1 / 2 : ℂ) • (1 + sp8p j * sp8q j) ∈ cspS8.range := fun j =>
    Subalgebra.smul_mem _ (add_mem (one_mem _) (mul_mem (sp8p_mem j) (sp8q_mem j))) _
  rw [sp8Vac_eq_prod]
  exact mul_mem (mul_mem (mul_mem (h 0) (h 1)) (h 2)) (h 3)

lemma sp8_extCoord_eq {m : ℕ} (x : ExtH m) (K : Finset (Fin m)) :
    extCoord m x K = (show Λ m from x) K := by
  rw [← inner_extBasis, Analysis.Exterior.apply_eq_inner]; rfl

lemma sp8Vac_apply (x : ExtH 4) : sp8Vac x = extCoord 4 x ∅ • extBasis 4 ∅ := by
  change (diag fun K => if K = ∅ then 1 else 0) (show Λ 4 from x) =
    extCoord 4 x ∅ • (Analysis.Exterior.basisVec ∅ : Λ 4)
  refine PiLp.ext fun K => ?_
  rw [Analysis.Exterior.diag_apply, PiLp.smul_apply, Analysis.Exterior.basisVec_apply, smul_eq_mul,
    sp8_extCoord_eq]
  split_ifs with h
  · subst h; ring
  · ring

lemma cliffProd_four_mem (I : Finset (Fin 4)) : cliffProd 4 I ∈ cspS8.range :=
  Subalgebra.list_prod_mem _ fun _ h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact sp8p_mem i

lemma sp8_star_list_prod_mem (l : List 𝓛[ℂ](ExtH 4)) (h : ∀ a ∈ l, star a ∈ cspS8.range) :
    star l.prod ∈ cspS8.range := by
  induction l with
  | nil => rw [List.prod_nil, star_one]; exact one_mem _
  | cons a l ih =>
    rw [List.prod_cons, star_mul]
    exact mul_mem (ih fun b hb => h b (List.mem_cons_of_mem a hb)) (h a List.mem_cons_self)

lemma star_cliffProd_four_mem (I : Finset (Fin 4)) : star (cliffProd 4 I) ∈ cspS8.range :=
  sp8_star_list_prod_mem _ fun _ h => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    rw [star_cliffGen]
    exact sp8p_mem i

/-- The rank-one operators `|e_I⟩⟨e_J| = c_I P c_J⋆`. -/
def sp8Unit (I J : Finset (Fin 4)) : 𝓛[ℂ](ExtH 4) := cliffProd 4 I * sp8Vac * star (cliffProd 4 J)

lemma sp8Unit_mem (I J : Finset (Fin 4)) : sp8Unit I J ∈ cspS8.range :=
  mul_mem (mul_mem (cliffProd_four_mem I) sp8Vac_mem) (star_cliffProd_four_mem J)

lemma sp8Unit_apply (I J : Finset (Fin 4)) (x : ExtH 4) :
    sp8Unit I J x = extCoord 4 x J • extBasis 4 I := by
  have hc : extCoord 4 (star (cliffProd 4 J) x) ∅ = extCoord 4 x J := by
    rw [← inner_extBasis, ← inner_extBasis, ← ScalarHilb.hinner_eq_inner,
      ← ScalarHilb.hinner_eq_inner, Adjointable.star_apply, ← Adjointable.hinner_adjoint,
      cliffProd_apply_vac]
  rw [sp8Unit, Adjointable.mul_apply, Adjointable.mul_apply, sp8Vac_apply, hc,
    Adjointable.map_smul, cliffProd_apply_vac]

/-- Every operator on `Λ_4` is a combination of the `|e_I⟩⟨e_J|`. -/
lemma sp8_eq_sum_unit (X : 𝓛[ℂ](ExtH 4)) :
    X = ∑ I, ∑ J, extCoord 4 (X (extBasis 4 J)) I • sp8Unit I J := by
  refine Adjointable.ext fun x => ?_
  simp only [adj_sum_apply, Adjointable.smul_apply, sp8Unit_apply, smul_smul]
  rw [Finset.sum_comm]
  have e : ∀ J, ∑ I, (extCoord 4 (X (extBasis 4 J)) I * extCoord 4 x J) • extBasis 4 I =
      extCoord 4 x J • X (extBasis 4 J) := fun J => by
    simp_rw [mul_comm _ (extCoord 4 x J), ← smul_smul]
    rw [← Finset.smul_sum, extH_eq_sum]
  simp only [e]
  conv_lhs => rw [← extH_eq_sum x]
  rw [adj_map_sum]
  simp only [Adjointable.map_smul]

lemma cspS8_surjective : Function.Surjective cspS8 := fun X => by
  have h : X ∈ cspS8.range := by
    rw [sp8_eq_sum_unit X]
    exact Subalgebra.sum_mem _ fun I _ => Subalgebra.sum_mem _ fun J _ =>
      Subalgebra.smul_mem _ (sp8Unit_mem I J) _
  exact h

lemma sp8_extCoord_extBasis (J K : Finset (Fin 4)) :
    extCoord 4 (extBasis 4 J) K = if K = J then 1 else 0 := by
  rw [sp8_extCoord_eq]; exact Analysis.Exterior.basisVec_apply J K

lemma linearIndependent_sp8Unit :
    LinearIndependent ℂ fun p : Finset (Fin 4) × Finset (Fin 4) => sp8Unit p.1 p.2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨I, K⟩
  have h := congrArg (fun T : 𝓛[ℂ](ExtH 4) => T (extBasis 4 K)) hg
  simp only [adj_sum_apply, Adjointable.smul_apply, sp8Unit_apply, sp8_extCoord_extBasis,
    Adjointable.zero_apply, Fintype.sum_prod_type, ite_smul, one_smul, zero_smul, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact Fintype.linearIndependent_iff.1 linearIndependent_extBasis _ h I

instance : FiniteDimensional ℂ 𝓛[ℂ](ExtH 4) :=
  Module.Finite.of_surjective cspS8.toLinearMap cspS8_surjective

lemma cspS8_injective : Function.Injective cspS8 := by
  have h1 := linearIndependent_sp8Unit.fintype_card_le_finrank
  have h2 := LinearMap.finrank_range_le cspS8.toLinearMap
  rw [LinearMap.range_eq_top.2 cspS8_surjective, finrank_top, finrank_cspCliffF] at h2
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at h1
  have heq : Module.finrank ℂ (CliffordAlgebra (cspQF 8)) = Module.finrank ℂ 𝓛[ℂ](ExtH 4) := by
    rw [finrank_cspCliffF]; omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := cspS8.toLinearMap)
    heq).2 cspS8_surjective

end Onto

/-! ### Adjoints and gradings -/

section StarGrading

variable {m n : ℕ}

lemma cspLiftF_star_ι {g : Fin m → 𝓛[ℂ](ExtH n)}
    {hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0} (hgs : ∀ i, star (g i) = g i)
    (z : Fin m → ℂ) :
    star (cspLiftF g hg (CliffordAlgebra.ι (cspQF m) z)) =
      cspLiftF g hg (CliffordAlgebra.ι (cspQF m) (star z)) := by
  rw [cspLiftF_ι, cspLiftF_ι, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, hgs]; rfl

lemma cspLiftF_grading_ι {g : Fin m → 𝓛[ℂ](ExtH n)}
    {hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0} (hgo : ∀ i, IsOdd (g i))
    (z : Fin m → ℂ) :
    grading (cspLiftF g hg (CliffordAlgebra.ι (cspQF m) z)) =
      cspLiftF g hg (CliffordAlgebra.ι (cspQF m) (-z)) := by
  rw [cspLiftF_ι, cspLiftF_ι, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hgo, Pi.neg_apply, smul_neg, neg_smul]

/-- Adjoints are compatible with two representations of `Cliff_ℂ(ℂᵐ)` by self-adjoint
generators. -/
lemma cspF_star_exists {k k' : ℕ} (L : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH k))
    (L' : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH k'))
    (hL : ∀ z, star (L (CliffordAlgebra.ι _ z)) = L (CliffordAlgebra.ι _ (star z)))
    (hL' : ∀ z, star (L' (CliffordAlgebra.ι _ z)) = L' (CliffordAlgebra.ι _ (star z)))
    (x : CliffordAlgebra (cspQF m)) : ∃ y, L y = star (L x) ∧ L' y = star (L' x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ (star r), ?_, ?_⟩ <;>
    · rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  | ι z => exact ⟨CliffordAlgebra.ι _ (star z), (hL z).symm, (hL' z).symm⟩
  | mul a b ha hb =>
    obtain ⟨ya, ha, ha'⟩ := ha
    obtain ⟨yb, hb, hb'⟩ := hb
    exact ⟨yb * ya, by rw [map_mul, hb, ha, map_mul, star_mul],
      by rw [map_mul, hb', ha', map_mul, star_mul]⟩
  | add a b ha hb =>
    obtain ⟨ya, ha, ha'⟩ := ha
    obtain ⟨yb, hb, hb'⟩ := hb
    exact ⟨ya + yb, by rw [map_add, ha, hb, map_add, star_add],
      by rw [map_add, ha', hb', map_add, star_add]⟩

/-- Gradings are compatible with two representations of `Cliff_ℂ(ℂᵐ)` by odd generators. -/
lemma cspF_grading_exists {k k' : ℕ} (L : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH k))
    (L' : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH k'))
    (hL : ∀ z, grading (L (CliffordAlgebra.ι _ z)) = L (CliffordAlgebra.ι _ (-z)))
    (hL' : ∀ z, grading (L' (CliffordAlgebra.ι _ z)) = L' (CliffordAlgebra.ι _ (-z)))
    (x : CliffordAlgebra (cspQF m)) : ∃ y, L y = grading (L x) ∧ L' y = grading (L' x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ r, ?_, ?_⟩ <;>
    · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, grading_one_extH]
  | ι z => exact ⟨CliffordAlgebra.ι _ (-z), (hL z).symm, (hL' z).symm⟩
  | mul a b ha hb =>
    obtain ⟨ya, ha, ha'⟩ := ha
    obtain ⟨yb, hb, hb'⟩ := hb
    exact ⟨ya * yb, by rw [map_mul, ha, hb, map_mul, map_mul],
      by rw [map_mul, ha', hb', map_mul, map_mul]⟩
  | add a b ha hb =>
    obtain ⟨ya, ha, ha'⟩ := ha
    obtain ⟨yb, hb, hb'⟩ := hb
    exact ⟨ya + yb, by rw [map_add, ha, hb, map_add, map_add],
      by rw [map_add, ha', hb', map_add, map_add]⟩

end StarGrading

/-! ### `Cliff_ℂ(ℂ⁸) ≅ cliffAlg 8` and the spinor isomorphism -/

section Spinor8

/-- `Cliff_ℂ(ℂ⁸) → cliffAlg 8`, the corestriction of `cspLA 8`. -/
def cspToCliff8 : CliffordAlgebra (cspQF 8) →ₗ[ℂ] (cliffAlg 8).Carrier where
  toFun x := (cliffAlg 8).of (cspLA 8 x) (cspLA_mem x)
  map_add' x y := GradedSubalgebra.ext (map_add (cspLA 8) x y)
  map_smul' c x := GradedSubalgebra.ext (map_smul (cspLA 8) c x)

/-- `Cliff_ℂ(ℂ⁸) ≅ cliffAlg 8` as vector spaces. -/
def cspEquiv8 : CliffordAlgebra (cspQF 8) ≃ₗ[ℂ] (cliffAlg 8).Carrier :=
  LinearEquiv.ofBijective cspToCliff8
    ⟨fun x y h => cspLA_injective (congrArg (cliffAlg 8).incl h), fun X => by
      obtain ⟨x, hx⟩ := exists_cspLA_eq X.2
      exact ⟨x, GradedSubalgebra.ext hx⟩⟩

lemma incl_cspEquiv8 (x : CliffordAlgebra (cspQF 8)) :
    (cliffAlg 8).incl (cspEquiv8 x) = cspLA 8 x := rfl

lemma cspEquiv8_mul (x y : CliffordAlgebra (cspQF 8)) :
    cspEquiv8 (x * y) = cspEquiv8 x * cspEquiv8 y :=
  GradedSubalgebra.ext (map_mul (cspLA 8) x y)

lemma sp8_star_exists (x : CliffordAlgebra (cspQF 8)) :
    ∃ y, cspLA 8 y = star (cspLA 8 x) ∧ cspS8 y = star (cspS8 x) :=
  cspF_star_exists (cspLA 8) cspS8 (cspLiftF_star_ι fun _ => star_cliffGen _)
    (cspLiftF_star_ι star_spin8Gen) x

lemma sp8_grading_exists (x : CliffordAlgebra (cspQF 8)) :
    ∃ y, cspLA 8 y = grading (cspLA 8 x) ∧ cspS8 y = grading (cspS8 x) :=
  cspF_grading_exists (cspLA 8) cspS8 (cspLiftF_grading_ι fun _ => isOdd_cliffGen _)
    (cspLiftF_grading_ι isOdd_spin8Gen) x

/-- The spinor representation `cliffAlg 8 → 𝓛_ℂ(Λ_4)` as a function. -/
def cliffSpinor8Fun (X : (cliffAlg 8).Carrier) : 𝓛[ℂ](ExtH 4) := cspS8 (cspEquiv8.symm X)

lemma cliffSpinor8Fun_cspEquiv8 (x : CliffordAlgebra (cspQF 8)) :
    cliffSpinor8Fun (cspEquiv8 x) = cspS8 x := by
  rw [cliffSpinor8Fun, LinearEquiv.symm_apply_apply]

/-- **The eight-dimensional spinor representation** `Cliff_ℂ(ℝ⁸) = cliffAlg 8 → 𝓛_ℂ(Λ_4)`,
`c(e_j) ↦ c₊(e_j)`, `c(e_{4+j}) ↦ Q c₋(e_j)`, a graded ⋆-homomorphism. -/
def cliffSpinor8L : (cliffAlg 8).Carrier →⋆ᵍ 𝓛[ℂ](ExtH 4) where
  toFun := cliffSpinor8Fun
  map_smul' c X := by simp only [cliffSpinor8Fun, map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [cliffSpinor8Fun, map_zero]
  map_add' X Y := by simp only [cliffSpinor8Fun, map_add]
  map_mul' X Y := by
    obtain ⟨x, rfl⟩ := cspEquiv8.surjective X
    obtain ⟨y, rfl⟩ := cspEquiv8.surjective Y
    rw [← cspEquiv8_mul, cliffSpinor8Fun_cspEquiv8, cliffSpinor8Fun_cspEquiv8,
      cliffSpinor8Fun_cspEquiv8, map_mul]
  map_star' X := by
    obtain ⟨x, rfl⟩ := cspEquiv8.surjective X
    obtain ⟨y, h2, h1⟩ := sp8_star_exists x
    have : star (cspEquiv8 x) = cspEquiv8 y := GradedSubalgebra.ext h2.symm
    rw [this, cliffSpinor8Fun_cspEquiv8, cliffSpinor8Fun_cspEquiv8, h1]
  map_grading' X := by
    obtain ⟨x, rfl⟩ := cspEquiv8.surjective X
    obtain ⟨y, h2, h1⟩ := sp8_grading_exists x
    have : grading (cspEquiv8 x) = cspEquiv8 y := GradedSubalgebra.ext h2.symm
    rw [this, cliffSpinor8Fun_cspEquiv8, cliffSpinor8Fun_cspEquiv8, h1]

lemma cliffSpinor8L_cspEquiv8 (x : CliffordAlgebra (cspQF 8)) :
    cliffSpinor8L (cspEquiv8 x) = cspS8 x :=
  cliffSpinor8Fun_cspEquiv8 x

lemma cliffSpinor8L_bijective : Function.Bijective cliffSpinor8L :=
  ⟨fun X Y h => cspEquiv8.symm.injective (cspS8_injective h), fun T => by
    obtain ⟨x, hx⟩ := cspS8_surjective T
    exact ⟨cspEquiv8 x, (cliffSpinor8L_cspEquiv8 x).trans hx⟩⟩

/-- The spinor representation on the generators: `c(e_j) ↦ spin8Gen j`. -/
theorem cliffSpinor8L_cliffGen (j : Fin 8) :
    cliffSpinor8L ((cliffAlg 8).of (cliffGen 8 (stdVec j)) (cliffGen_mem_cliffAlg _)) =
      spin8Gen j := by
  have : (cliffAlg 8).of (cliffGen 8 (stdVec j)) (cliffGen_mem_cliffAlg _) =
      cspEquiv8 (CliffordAlgebra.ι (cspQF 8) (Pi.single j 1)) :=
    GradedSubalgebra.ext (cspLA_ι_single j).symm
  rw [this, cliffSpinor8L_cspEquiv8, cspS8_ι_single]

/-- **The eight-dimensional spinor isomorphism** `Cliff_ℂ(ℝ⁸) ≅ 𝒦_ℂ(Λ_4)`. -/
def cliffSpinor8 : (cliffAlg 8).Carrier →⋆ᵍ 𝒦[ℂ](ExtH 4) :=
  ClosedStarIdeal.codRestrict 𝒦[ℂ](ExtH 4) cliffSpinor8L fun _ => mem_compacts_extH _

@[simp] lemma coe_cliffSpinor8 (X : (cliffAlg 8).Carrier) :
    ((cliffSpinor8 X : 𝒦[ℂ](ExtH 4)) : 𝓛[ℂ](ExtH 4)) = cliffSpinor8L X := rfl

theorem cliffSpinor8_bijective : Function.Bijective cliffSpinor8 :=
  ⟨fun X Y h => cliffSpinor8L_bijective.1 (congrArg Subtype.val h), fun k => by
    obtain ⟨X, hX⟩ := cliffSpinor8L_bijective.2 k.1
    exact ⟨X, Subtype.ext hX⟩⟩

/-- The inverse of the spinor isomorphism. -/
def cliffSpinor8Inv : 𝒦[ℂ](ExtH 4) →⋆ᵍ (cliffAlg 8).Carrier :=
  gradedHomInv cliffSpinor8 cliffSpinor8_bijective

lemma cliffSpinor8Inv_comp : cliffSpinor8Inv.comp cliffSpinor8 = GradedHom.id _ :=
  GradedHom.ext fun X => gradedHomInv_apply cliffSpinor8 cliffSpinor8_bijective X

lemma cliffSpinor8_comp_inv : cliffSpinor8.comp cliffSpinor8Inv = GradedHom.id _ :=
  GradedHom.ext fun k => apply_gradedHomInv cliffSpinor8 cliffSpinor8_bijective k

end Spinor8

/-! ### The spinor isomorphism with coefficients `D_{8,B} ≅ 𝒦_B(Λ_4 ⊗ B)` -/

section Coefficients

variable (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- `Cliff_8 ⊗̂ B → 𝒦_ℂ(Λ_4) ⊗̂ B`, the tensor product `cliffSpinor8 ⊗̂ id_B`. -/
def spinorTensor8 :
    MaxGradedTensor (cliffAlg 8).Carrier B →⋆ᵍ MaxGradedTensor 𝒦[ℂ](ExtH 4) B :=
  MaxGradedTensor.map cliffSpinor8 (GradedHom.id B)

/-- `𝒦_ℂ(Λ_4) ⊗̂ B → Cliff_8 ⊗̂ B`, the tensor product `cliffSpinor8Inv ⊗̂ id_B`. -/
def spinorTensor8Inv :
    MaxGradedTensor 𝒦[ℂ](ExtH 4) B →⋆ᵍ MaxGradedTensor (cliffAlg 8).Carrier B :=
  MaxGradedTensor.map cliffSpinor8Inv (GradedHom.id B)

lemma spinorTensor8_bijective : Function.Bijective (spinorTensor8 B) :=
  MaxGradedTensor.bijective_of_comp_eq_id _ _
    (csp_map_comp_eq_id cliffSpinor8 cliffSpinor8Inv cliffSpinor8Inv_comp)
    (csp_map_comp_eq_id cliffSpinor8Inv cliffSpinor8 cliffSpinor8_comp_inv)

/-- **The eight-dimensional spinor isomorphism with coefficients** `D_{8,B} → 𝒦_B(Λ_4 ⊗ B)`
(vault `eight_clifford_coefficient_matrix`, `Φ_B`): the composite
`D_{8,B} ≅ Cliff_8 ⊗̂ B ≅ 𝒦_ℂ(Λ_4) ⊗̂ B ≅ 𝒦_B(Λ_4 ⊗ B)` of `cliffComparisonInv`,
`cliffSpinor8 ⊗̂ id` and `ampJ`. -/
def spinorHom8 : (cliffCoeff B 8).Carrier →⋆ᵍ CompactsAlg B (ExtH 4 ⊗ᴴ[B] B) :=
  (CompactsAlg.of B (ExtH 4 ⊗ᴴ[B] B)).comp
    ((ampJ (ExtH 4) B).comp ((spinorTensor8 B).comp (cliffComparisonInv B 8)))

theorem spinorHom8_bijective : Function.Bijective (spinorHom8 B) :=
  (csp_compactsAlg_of_bijective B _).comp ((ampJ_bijective (ExtH 4) B).comp
    ((spinorTensor8_bijective B).comp (csp_cliffComparisonInv_bijective B 8)))

/-- The inverse spinor isomorphism `𝒦_B(Λ_4 ⊗ B) → D_{8,B}`. -/
def spinorInv8 : CompactsAlg B (ExtH 4 ⊗ᴴ[B] B) →⋆ᵍ (cliffCoeff B 8).Carrier :=
  gradedHomInv (spinorHom8 B) (spinorHom8_bijective B)

theorem spinorHom8_comp_spinorInv8 : (spinorHom8 B).comp (spinorInv8 B) = GradedHom.id _ :=
  GradedHom.ext fun k => apply_gradedHomInv (spinorHom8 B) (spinorHom8_bijective B) k

theorem spinorInv8_comp_spinorHom8 : (spinorInv8 B).comp (spinorHom8 B) = GradedHom.id _ :=
  GradedHom.ext fun T => gradedHomInv_apply (spinorHom8 B) (spinorHom8_bijective B) T

variable {B}

/-- Value of the spinor isomorphism on the elementary elements `(X ⊗ 1)(1 ⊗̂ L_b)` of `D_{8,B}`:
it is `(φ(X) ⊗ 1)(1 ⊗̂ L_b)` on `Λ_4 ⊗ B`, `φ = cliffSpinor8L`. -/
theorem spinorHom8_cliffComparison_tmul (X : (cliffAlg 8).Carrier) (b : B) :
    ((CompactsAlg.to B _ (spinorHom8 B (cliffComparison B 8 (CliffTensor.tmul X b))) :
        𝒦[B](ExtH 4 ⊗ᴴ[B] B)) : 𝓛[B](ExtH 4 ⊗ᴴ[B] B)) =
      HilbTensor.tensorOne B (ExtH 4) B (cliffSpinor8L X) *
        HilbTensor.oneTensor B (ExtH 4) B (leftMul b) := by
  have e : spinorHom8 B (cliffComparison B 8 (CliffTensor.tmul X b)) =
      CompactsAlg.of B _ (ampJ (ExtH 4) B (spinorTensor8 B (CliffTensor.tmul X b))) :=
    congrArg (fun w => CompactsAlg.of B _ (ampJ (ExtH 4) B (spinorTensor8 B w)))
      (DFunLike.congr_fun (cliffComparisonInv_comp (A := B) (m := 8)) _)
  refine (congrArg (fun w => ((CompactsAlg.to B _ w : 𝒦[B](ExtH 4 ⊗ᴴ[B] B)) :
    𝓛[B](ExtH 4 ⊗ᴴ[B] B))) e).trans ?_
  exact (congrArg (fun w => ((ampJ (ExtH 4) B w : 𝒦[B](ExtH 4 ⊗ᴴ[B] B)) :
      𝓛[B](ExtH 4 ⊗ᴴ[B] B)))
    (MaxGradedTensor.map_tmul cliffSpinor8 (GradedHom.id B) X b)).trans
    (coe_ampJ_tmul (ExtH 4) B (cliffSpinor8 X) b)

end Coefficients

/-! ### The coefficient maps act entrywise -/

section Entrywise

variable {m : ℕ}

lemma hinner_extBasis_extBasis (I J : Finset (Fin m)) :
    ⟪extBasis m I, extBasis m J⟫_[ℂ] = if I = J then 1 else 0 := by
  rw [ScalarHilb.hinner_eq_inner, inner_extBasis, sp8_extCoord_eq]
  exact Analysis.Exterior.basisVec_apply J I

lemma gradingOp_extBasis (I : Finset (Fin m)) :
    gradingOp (A := ℂ) (extBasis m I) = ((-1 : ℂ) ^ I.card) • extBasis m I := by
  change (HilbGrading.exterior m).toCLM (basisVec I) = _
  rw [exterior_toCLM, Analysis.Exterior.grading_basisVec]
  rfl

variable {A A' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']

/-- `ε^{|I|}` on `A`. -/
def extSign (I : Finset (Fin m)) (b : A) : A := if Even I.card then b else grading b

lemma oneTensor_tmul_extBasis (T : 𝓛[A](A)) (I : Finset (Fin m)) (x : A) :
    HilbTensor.oneTensor A (ExtH m) A T (HilbTensor.tmul A (extBasis m I) x) =
      HilbTensor.tmul A (extBasis m I) ((if Even I.card then T else grading T) x) := by
  split_ifs with h
  · exact HilbTensor.oneTensor_tmul_of_even A T
      (by rw [gradingOp_extBasis, h.neg_one_pow, one_smul]) x
  · exact HilbTensor.oneTensor_tmul_of_odd A T
      (by rw [gradingOp_extBasis, (Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_smul]) x

lemma tmul_sum_extBasis (ξ : ExtH m) (x : A) :
    HilbTensor.tmul A ξ x = ∑ J, extCoord m ξ J • HilbTensor.tmul A (extBasis m J) x := by
  conv_lhs => rw [← extH_eq_sum ξ]
  induction (Finset.univ : Finset (Finset (Fin m))) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, HilbTensor.tmul_zero_left]
  | insert J s hJ ih =>
    rw [Finset.sum_insert hJ, Finset.sum_insert hJ, HilbTensor.tmul_add_left,
      HilbTensor.tmul_smul_left, ih]

/-- `1 ⊗̂ θ_{b,c} = ∑_I θ_{e_I ⊗ ε^{|I|} b, e_I ⊗ ε^{|I|} c}` on `Λ_m ⊗ A`. -/
lemma oneTensor_θ_eq_sum (b c : A) :
    HilbTensor.oneTensor A (ExtH m) A (θ A b c) =
      ∑ I, θ A (HilbTensor.tmul A (extBasis m I) (extSign I b))
        (HilbTensor.tmul A (extBasis m I) (extSign I c)) := by
  refine HilbTensor.adjointable_ext_tmul A fun ξ x => ?_
  rw [tmul_sum_extBasis ξ x, adj_map_sum, adj_map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Adjointable.map_smul, Adjointable.map_smul, oneTensor_tmul_extBasis, adj_sum_apply,
    Finset.sum_eq_single J]
  · congr 1
    rw [θ_apply, HilbTensor.hinner_tmul_tmul, hinner_extBasis_extBasis, ite_eq_left rfl, one_smul,
      InteriorTensor.tmul_smul_op]
    congr 1
    unfold extSign
    split_ifs
    · rfl
    · rw [grading_θ]; rfl
  · intro I _ hIJ
    rw [θ_apply, HilbTensor.hinner_tmul_tmul, hinner_extBasis_extBasis, ite_eq_right hIJ,
      zero_smul, smul_op_zero_right]
  · intro h; exact absurd (Finset.mem_univ J) h

variable (m) in
lemma oneTensor_leftMul_mem_compacts (a : A) :
    HilbTensor.oneTensor A (ExtH m) A (leftMul a) ∈ 𝒦[A](ExtH m ⊗ᴴ[A] A) := by
  have h := (ampJ (ExtH m) A (MaxGradedTensor.tmul ⟨1, mem_compacts_extH 1⟩ a)).2
  have h1 : HilbTensor.tensorOne A (ExtH m) A 1 = 1 :=
    HilbTensor.adjointable_ext_tmul A fun ξ x => by
      rw [HilbTensor.tensorOne_tmul, Adjointable.one_apply, Adjointable.one_apply]
  rwa [coe_ampJ_tmul, show ((⟨1, mem_compacts_extH 1⟩ : 𝒦[ℂ](ExtH m)) : 𝓛[ℂ](ExtH m)) = 1 from rfl,
    h1, one_mul] at h

lemma leftMul_mul_eq_θ (a c : A) : leftMul (a * c) = θ A a (star c) :=
  Adjointable.ext fun y => by
    rw [θ_apply, hinner_self_def, star_star]
    change a * c * y = a * (c * y)
    rw [mul_assoc]

variable (ψ : A →⋆ᵍ A')

omit [PartialOrder A'] [StarOrderedRing A'] in
lemma map_extSign (I : Finset (Fin m)) (b : A) : ψ (extSign I b) = extSign I (ψ b) := by
  unfold extSign
  split_ifs
  · rfl
  · exact ψ.map_grading b

/-- **The coefficient map on `1 ⊗̂ L_a`**: `(id ⊗ ψ)(1 ⊗̂ L_a) = 1 ⊗̂ L_{ψ(a)}` on `Λ_m ⊗ A`
(vault `eight_clifford_coefficient_matrix_proof`: the coefficient map acts entrywise). -/
theorem coeffCompacts_oneTensor_leftMul (a : A) :
    (coeffCompacts ψ (ExtH m) ⟨_, oneTensor_leftMul_mem_compacts m a⟩ :
      𝓛[A'](ExtH m ⊗ᴴ[A'] A')) = HilbTensor.oneTensor A' (ExtH m) A' (leftMul (ψ a)) := by
  set S : Set A := {a | (coeffCompacts ψ (ExtH m) ⟨_, oneTensor_leftMul_mem_compacts m a⟩ :
    𝓛[A'](ExtH m ⊗ᴴ[A'] A')) = HilbTensor.oneTensor A' (ExtH m) A' (leftMul (ψ a))}
  have hcl : IsClosed S := by
    refine isClosed_eq (continuous_subtype_val.comp ((gradedHom_continuous _).comp
      (Continuous.subtype_mk ((gradedHom_continuous (HilbTensor.oneTensor A (ExtH m) A)).comp
        (gradedHom_continuous leftMulHom)) _))) ?_
    exact (gradedHom_continuous (HilbTensor.oneTensor A' (ExtH m) A')).comp
      ((gradedHom_continuous leftMulHom).comp (gradedHom_continuous ψ))
  have hmul : ∀ b c : A, b * c ∈ S := fun b c => by
    change (coeffCompacts ψ (ExtH m) ⟨_, oneTensor_leftMul_mem_compacts m (b * c)⟩ :
      𝓛[A'](ExtH m ⊗ᴴ[A'] A')) = _
    have hK : (⟨_, oneTensor_leftMul_mem_compacts m (b * c)⟩ : 𝒦[A](ExtH m ⊗ᴴ[A] A)) =
        ∑ I, ⟨θ A (HilbTensor.tmul A (extBasis m I) (extSign I b))
          (HilbTensor.tmul A (extBasis m I) (extSign I (star c))), θ_mem_compacts _ _⟩ :=
      Subtype.ext ((congrArg (HilbTensor.oneTensor A (ExtH m) A) (leftMul_mul_eq_θ b c)).trans
        ((oneTensor_θ_eq_sum b (star c)).trans (by simp)))
    rw [hK, map_sum, AddSubmonoidClass.coe_finsetSum, map_mul, leftMul_mul_eq_θ,
      oneTensor_θ_eq_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [coeffCompacts_θ, coeffMap_tmul, coeffMap_tmul, map_extSign, map_extSign, map_star]
  have hsub : Set.range (fun c : A => a <• c) ⊆ S := by
    rintro _ ⟨c, rfl⟩; exact hmul a c
  exact (closure_minimal hsub hcl) (mem_closure_range_smul_op (A := A) a)

/-- **The coefficient map on elementary elements**: `(id ⊗ ψ)((X ⊗ 1)(1 ⊗̂ L_a)) =
(X ⊗ 1)(1 ⊗̂ L_{ψ(a)})` in `D_{m,A'}`. -/
theorem cliffCoeffHom_cliffComparison_tmul (X : (cliffAlg m).Carrier) (a : A) :
    cliffCoeffHom ψ m (cliffComparison A m (CliffTensor.tmul X a)) =
      cliffComparison A' m (CliffTensor.tmul X (ψ a)) := by
  refine GradedSubalgebra.ext ?_
  rw [incl_cliffCoeffHom, incl_cliffComparison_tmul]
  have e : GradedSubalgebra.infIdealToIdeal (cliffCommutant A A m) 𝒦[A](ExtH m ⊗ᴴ[A] A)
      (cliffComparison A m (CliffTensor.tmul X a)) =
      ⟨HilbTensor.tensorOne A (ExtH m) A ((cliffAlg m).incl X) *
        HilbTensor.oneTensor A (ExtH m) A (leftMul a),
        ClosedStarIdeal.mul_mem_left _ (oneTensor_leftMul_mem_compacts m a)⟩ :=
    Subtype.ext (incl_cliffComparison_tmul X a)
  rw [e, coeffCompacts_tensorOne_mul ψ ⟨_, oneTensor_leftMul_mem_compacts m a⟩,
    coeffCompacts_oneTensor_leftMul]

/-- **Naturality of the Clifford comparison**: `C_ψ ∘ Φ_A = Φ_{A'} ∘ (id ⊗̂ ψ)`. -/
theorem cliffCoeffHom_comp_cliffComparison :
    (cliffCoeffHom ψ m).comp (cliffComparison A m) =
      (cliffComparison A' m).comp (CliffTensor.map m ψ) :=
  CliffTensor.hom_ext fun X a =>
    (cliffCoeffHom_cliffComparison_tmul ψ X a).trans
      (congrArg (cliffComparison A' m) (CliffTensor.map_tmul ψ X a)).symm

end Entrywise

/-! ### The corner element `κ_A : A → D_{8,A}` -/

section Corner8

/-- The vacuum `e_∅ ∈ Λ_4`. -/
def spinorVac8 : ↥(GHilb.of (A := ℂ) (ExtH 4)) := extBasis 4 ∅

lemma gradingOp_spinorVac8 : gradingOp (A := ℂ) spinorVac8 = spinorVac8 :=
  gradingOp_extBasis_empty

lemma norm_spinorVac8 : ‖spinorVac8‖ = 1 := by
  change ‖(Analysis.Exterior.basisVec ∅ : Analysis.Exterior.Λ 4)‖ = 1
  simp [Analysis.Exterior.basisVec]

/-- The element `X₀ = φ⁻¹(|e_∅⟩⟨e_∅|) ∈ Cliff(ℝ⁸)`. -/
def cliffVac8 : (cliffAlg 8).Carrier := cliffSpinor8Inv ⟨sp8Vac, mem_compacts_extH _⟩

lemma cliffSpinor8L_cliffVac8 : cliffSpinor8L cliffVac8 = sp8Vac :=
  (coe_cliffSpinor8 _).symm.trans
    (congrArg Subtype.val (DFunLike.congr_fun cliffSpinor8_comp_inv ⟨sp8Vac, mem_compacts_extH _⟩))

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]

/-- **The corner element** `κ_A : A → D_{8,A}`, `κ_A = Φ_A⁻¹ ∘ η_A` (the corner `η_A` of `e_∅`
followed by the inverse spinor isomorphism). -/
def corner8 : A →⋆ᵍ (cliffCoeff A 8).Carrier :=
  (spinorInv8 A).comp
    (cornerHom A (GHilb.of (A := ℂ) (ExtH 4)) spinorVac8 gradingOp_spinorVac8 norm_spinorVac8)

variable {A}

/-- The corner `η(a)` of `e_∅` is `(P ⊗ 1)(1 ⊗̂ L_a)`, `P = |e_∅⟩⟨e_∅|`. -/
lemma cornerHom_spinorVac8 (a : A) :
    ((CompactsAlg.to A _ (cornerHom A (GHilb.of (A := ℂ) (ExtH 4)) spinorVac8 gradingOp_spinorVac8
      norm_spinorVac8 a) : 𝒦[A](ExtH 4 ⊗ᴴ[A] A)) : 𝓛[A](ExtH 4 ⊗ᴴ[A] A)) =
      HilbTensor.tensorOne A (ExtH 4) A sp8Vac * HilbTensor.oneTensor A (ExtH 4) A (leftMul a) := by
  refine HilbTensor.adjointable_ext_tmul A fun ξ x => ?_
  rw [tmul_sum_extBasis ξ x, adj_map_sum, adj_map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Adjointable.map_smul, Adjointable.map_smul]
  congr 1
  refine (cornerHom_apply_tmul A (GHilb.of (A := ℂ) (ExtH 4)) spinorVac8 gradingOp_spinorVac8
    norm_spinorVac8 a (extBasis 4 J) x).trans ?_
  rw [Adjointable.mul_apply, oneTensor_tmul_extBasis, HilbTensor.tensorOne_tmul, sp8Vac_apply,
    sp8_extCoord_extBasis, show spinorVac8 = extBasis 4 ∅ from rfl, hinner_extBasis_extBasis]
  by_cases h : J = ∅
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), zero_smul, zero_smul, HilbTensor.tmul_zero_left]

/-- `κ_A(a) = (X₀ ⊗ 1)(1 ⊗̂ L_a)`. -/
theorem corner8_eq (a : A) : corner8 A a = cliffComparison A 8 (CliffTensor.tmul cliffVac8 a) := by
  refine (spinorHom8_bijective A).1 ?_
  have h1 : spinorHom8 A (corner8 A a) = cornerHom A (GHilb.of (A := ℂ) (ExtH 4)) spinorVac8
      gradingOp_spinorVac8 norm_spinorVac8 a :=
    DFunLike.congr_fun (spinorHom8_comp_spinorInv8 A) _
  rw [h1]
  refine Subtype.ext ?_
  change ((CompactsAlg.to A _ (cornerHom A (GHilb.of (A := ℂ) (ExtH 4)) spinorVac8
    gradingOp_spinorVac8 norm_spinorVac8 a) : 𝒦[A](ExtH 4 ⊗ᴴ[A] A)) : 𝓛[A](ExtH 4 ⊗ᴴ[A] A)) =
    ((CompactsAlg.to A _ (spinorHom8 A (cliffComparison A 8 (CliffTensor.tmul cliffVac8 a))) :
      𝒦[A](ExtH 4 ⊗ᴴ[A] A)) : 𝓛[A](ExtH 4 ⊗ᴴ[A] A))
  rw [cornerHom_spinorVac8, spinorHom8_cliffComparison_tmul, cliffSpinor8L_cliffVac8]

variable {A' : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A']

/-- **Naturality of the corner element**: `(id ⊗ ψ) ∘ κ_A = κ_{A'} ∘ ψ`. -/
theorem cliffCoeffHom_comp_corner8 (ψ : A →⋆ᵍ A') :
    (cliffCoeffHom ψ 8).comp (corner8 A) = (corner8 A').comp ψ :=
  GradedHom.ext fun a => by
    rw [GradedHom.comp_apply, GradedHom.comp_apply, corner8_eq, corner8_eq,
      cliffCoeffHom_cliffComparison_tmul]

end Corner8

/-! ### The corner commutes with `C₀(Y, ·)` -/

section CornerC0

variable (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (S : GHilb ℂ) (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B]

set_option maxHeartbeats 800000 in
-- the defeq checks through `homOfFamily` and `stdUnitary` are slow
-- (as in `C0.stdUnitary_conj_homOfFamily`)
/-- `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))` carries the pointwise corner `C₀(Y, η_B)`
to the corner `η_{C₀(Y, B)}`. -/
theorem C0compactsIso_hom_comp_cornerHom (e : S) (he : gradingOp (A := ℂ) e = e)
    (he1 : ‖e‖ = 1) :
    (C0compactsIso Y S B).hom.comp (C0.map (cornerHom B S e he he1)) =
      cornerHom C₀(Y, B) S e he he1 := by
  have key : C0.homOfFamily S ((C0.map (CompactsAlg.to B (S ⊗ᴴ[B] B))).comp
      (C0.map (cornerHom B S e he he1))) =
      (CompactsAlg.to C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B))).comp
        (cornerHom C₀(Y, B) S e he he1) := by
    refine C0.homOfFamily_unique S fun g => (EvenUnitary.conj_eq_iff _).2 fun x => ?_
    let U := C0.stdUnitary (Y := Y) (A := B) S
    let T : 𝓛[C₀(Y, B)](S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)) :=
      ((CompactsAlg.to C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)) (cornerHom C₀(Y, B) S e he he1 g) :
        𝒦[C₀(Y, B)](S ⊗ᴴ[C₀(Y, B)] C₀(Y, B))) : 𝓛[C₀(Y, B)](S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)))
    let M : 𝓛[C₀(Y, B)](C₀(Y, S ⊗ᴴ[B] B)) :=
      (C0.famHom ((C0.map (CompactsAlg.to B (S ⊗ᴴ[B] B))) (C0.map (cornerHom B S e he he1) g)) :
        𝓛[C₀(Y, B)](C₀(Y, S ⊗ᴴ[B] B)))
    have h := InteriorTensor.ext_of_tmul (scalarHom C₀(Y, B) C₀(Y, B))
      (U.toLinearMap.comp T.toLinearMap) (M.toLinearMap.comp U.toLinearMap)
      (by exact U.continuous_coe.comp (Adjointable.continuous T))
      (by exact (Adjointable.continuous M).comp U.continuous_coe) (fun s f => by
        refine ZeroAtInftyContinuousMap.ext fun y => ?_
        change U (T (HilbTensor.tmul C₀(Y, B) s f)) y =
          ((CompactsAlg.to B _ (cornerHom B S e he he1 (g y))) : 𝓛[B](S ⊗ᴴ[B] B))
            (U (HilbTensor.tmul C₀(Y, B) s f) y)
        rw [cornerHom_apply_tmul, C0.stdUnitary_tmul_apply, cornerHom_apply_tmul,
          EvenUnitary.map_smul, smul_apply,
          C0.stdUnitary_tmul_apply]
        rfl)
    exact congrArg (fun L : (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)) →ₗ[ℂ] C₀(Y, S ⊗ᴴ[B] B) => L x) h
  exact GradedHom.ext fun g => congrArg (CompactsAlg.of C₀(Y, B) _)
    (DFunLike.congr_fun key g)

end CornerC0

end IndexTheory.Bott
