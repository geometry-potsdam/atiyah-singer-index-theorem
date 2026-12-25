/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Bott.CliffordComparison
public import IndexTheory.KTheory.Amplification
public import IndexTheory.KTheory.CompactsAlgebra

@[expose] public section

/-!
# Representations of `Cliff_ℂ(ℝᵐ)` from anticommuting symmetries

The construction common to the spinor isomorphisms for `m = 2` (`Bott/CliffordSpinor.lean`) and
`m = 8` (`Bott/CliffordSpinorEight.lean`).

* `cspLiftF g`: the algebra map `Cliff_ℂ(ℂᵐ) → R`, `ι(e_j) ↦ g_j`, of a family of anticommuting
  symmetries `g_i g_j + g_j g_i = 2 δ_ij` (Mathlib's universal property `CliffordAlgebra.lift`).
* `cspEquivF m`: the isomorphism `Cliff_ℂ(ℂᵐ) ≅ cliffAlg m`, `ι(e_j) ↦ c(e_j)`.
* `cliffRep g`: for odd self-adjoint `g_j` on `Λ_n`, the graded ⋆-homomorphism
  `cliffAlg m → 𝓛_ℂ(Λ_n)`, `c(e_j) ↦ g_j` (`cliffRep_cliffGen`). It is compatible with adjoints
  and gradings by induction over the Clifford algebra, and bijective if `cspLiftF g` is
  (`cliffRep_bijective`); `cliffRepCompact g` is its corestriction to `𝒦_ℂ(Λ_n)`.
* `cliffRepHom φ B`: the graded ⋆-homomorphism `D_{m,B} → 𝒦_B(Λ_n ⊗ B)` given by
  `φ : cliffAlg m → 𝒦_ℂ(Λ_n)`, with its value on elementary elements
  (`cliffRepHom_cliffComparison_tmul`); it is bijective if `φ` is (`cliffRepHom_bijective`).
-/

open scoped ComplexOrder

noncomputable section

universe u

namespace IndexTheory.Bott

open HilbertModules KTheory
open Analysis.Exterior (V stdVec basisVec Λ)

/-- A linear map out of a finite-dimensional space mapping a family of `≥ dim` vectors to a
linearly independent family is injective. -/
lemma csp_injective_of_linearIndependent {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] {ι : Type*} [Fintype ι]
    (f : M →ₗ[ℂ] N) (v : ι → M) (hv : LinearIndependent ℂ (f ∘ v))
    (hM : Module.finrank ℂ M ≤ Fintype.card ι) : Function.Injective f := by
  have hli : LinearIndependent ℂ (fun i => (⟨f (v i), v i, rfl⟩ : LinearMap.range f)) :=
    LinearIndependent.of_comp (LinearMap.range f).subtype hv
  have hle := hli.fintype_card_le_finrank
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hker : Module.finrank ℂ (LinearMap.ker f) = 0 := by omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker)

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

lemma csp_cliffGen_stdVec_mul_self (j : Fin m) :
    cliffGen m (stdVec j) * cliffGen m (stdVec j) = 1 := by
  rw [cliffGen_mul_self]
  simp [Analysis.Exterior.stdVec, EuclideanSpace.single, PiLp.norm_single]

lemma csp_cliffGen_stdVec_anticomm (i j : Fin m) :
    cliffGen m (stdVec i) * cliffGen m (stdVec j) + cliffGen m (stdVec j) * cliffGen m (stdVec i) =
      if i = j then 2 else 0 := by
  rw [cliffGen_anticomm, Analysis.Exterior.real_inner_stdVec]
  split_ifs
  · rw [mul_one, show ((2 : ℝ) : ℂ) = 2 by norm_num, two_smul, one_add_one_eq_two]
  · simp

variable (m) in
/-- `Cliff_ℂ(ℂᵐ) → 𝓛_ℂ(Λ_m)`, `ι(e_j) ↦ c(e_j)`; it is an isomorphism onto `cliffAlg m`. -/
def cspLA : CliffordAlgebra (cspQF m) →ₐ[ℂ] 𝓛[ℂ](ExtH m) :=
  cspLiftF (fun j => cliffGen m (stdVec j)) csp_cliffGen_stdVec_anticomm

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

/-! ### Adjoints and gradings -/

section StarGrading

variable {m n : ℕ}

lemma cspLiftF_star_ι {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
    {g : Fin m → R} {hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0}
    (hgs : ∀ i, star (g i) = g i) (z : Fin m → ℂ) :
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

/-! ### The representation of `cliffAlg m` given by odd anticommuting symmetries -/

section Rep

variable {m n : ℕ}

variable (m) in
/-- `Cliff_ℂ(ℂᵐ) → cliffAlg m`, the corestriction of `cspLA m`. -/
def cspToCliffF : CliffordAlgebra (cspQF m) →ₗ[ℂ] (cliffAlg m).Carrier where
  toFun x := (cliffAlg m).of (cspLA m x) (cspLA_mem x)
  map_add' x y := GradedSubalgebra.ext (map_add (cspLA m) x y)
  map_smul' c x := GradedSubalgebra.ext (map_smul (cspLA m) c x)

variable (m) in
/-- `Cliff_ℂ(ℂᵐ) ≅ cliffAlg m` as vector spaces (the corestriction of the algebra map `cspLA m`). -/
def cspEquivF : CliffordAlgebra (cspQF m) ≃ₗ[ℂ] (cliffAlg m).Carrier :=
  LinearEquiv.ofBijective (cspToCliffF m)
    ⟨fun x y h => cspLA_injective (congrArg (cliffAlg m).incl h), fun X => by
      obtain ⟨x, hx⟩ := exists_cspLA_eq X.2
      exact ⟨x, GradedSubalgebra.ext hx⟩⟩

lemma incl_cspEquivF (x : CliffordAlgebra (cspQF m)) :
    (cliffAlg m).incl (cspEquivF m x) = cspLA m x := rfl

lemma cspEquivF_mul (x y : CliffordAlgebra (cspQF m)) :
    cspEquivF m (x * y) = cspEquivF m x * cspEquivF m y :=
  GradedSubalgebra.ext (map_mul (cspLA m) x y)

lemma cspEquivF_ι_single (i : Fin m) :
    cspEquivF m (CliffordAlgebra.ι (cspQF m) (Pi.single i 1)) =
      (cliffAlg m).of (cliffGen m (stdVec i)) (cliffGen_mem_cliffAlg _) :=
  GradedSubalgebra.ext (cspLA_ι_single i)

variable (g : Fin m → 𝓛[ℂ](ExtH n)) (hg : ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0)
  (hgs : ∀ i, star (g i) = g i) (hgo : ∀ i, IsOdd (g i))

/-- The representation of `Cliff_ℂ(ℝᵐ) = cliffAlg m` on `Λ_n` with `c(e_j) ↦ g_j`, for odd
self-adjoint operators `g_j` with `g_i g_j + g_j g_i = 2 δ_ij`; a graded ⋆-homomorphism. -/
def cliffRep : (cliffAlg m).Carrier →⋆ᵍ 𝓛[ℂ](ExtH n) where
  toFun X := cspLiftF g hg ((cspEquivF m).symm X)
  map_smul' c X := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_add' X Y := by simp only [map_add]
  map_mul' X Y := by
    obtain ⟨x, rfl⟩ := (cspEquivF m).surjective X
    obtain ⟨y, rfl⟩ := (cspEquivF m).surjective Y
    simp only [← cspEquivF_mul, LinearEquiv.symm_apply_apply, map_mul]
  map_star' X := by
    obtain ⟨x, rfl⟩ := (cspEquivF m).surjective X
    obtain ⟨y, h2, h1⟩ := cspF_star_exists (cspLA m) (cspLiftF g hg)
      (cspLiftF_star_ι fun _ => star_cliffGen _) (cspLiftF_star_ι hgs) x
    have : star (cspEquivF m x) = cspEquivF m y := GradedSubalgebra.ext h2.symm
    simp only [this, LinearEquiv.symm_apply_apply, h1]
  map_grading' X := by
    obtain ⟨x, rfl⟩ := (cspEquivF m).surjective X
    obtain ⟨y, h2, h1⟩ := cspF_grading_exists (cspLA m) (cspLiftF g hg)
      (cspLiftF_grading_ι fun _ => isOdd_cliffGen _) (cspLiftF_grading_ι hgo) x
    have : grading (cspEquivF m x) = cspEquivF m y := GradedSubalgebra.ext h2.symm
    simp only [this, LinearEquiv.symm_apply_apply, h1]

lemma cliffRep_cspEquivF (x : CliffordAlgebra (cspQF m)) :
    cliffRep g hg hgs hgo (cspEquivF m x) = cspLiftF g hg x :=
  congrArg (cspLiftF g hg) ((cspEquivF m).symm_apply_apply x)

/-- The representation on the generators: `c(e_j) ↦ g_j`. -/
theorem cliffRep_cliffGen (j : Fin m) :
    cliffRep g hg hgs hgo ((cliffAlg m).of (cliffGen m (stdVec j)) (cliffGen_mem_cliffAlg _)) =
      g j := by
  rw [← cspEquivF_ι_single, cliffRep_cspEquivF, cspLiftF_ι_single]

lemma cliffRep_bijective (h : Function.Bijective (cspLiftF g hg)) :
    Function.Bijective (cliffRep g hg hgs hgo) :=
  h.comp (cspEquivF m).symm.bijective

/-- The representation with values in the compact operators (`Λ_n` is finite-dimensional). -/
def cliffRepCompact : (cliffAlg m).Carrier →⋆ᵍ 𝒦[ℂ](ExtH n) :=
  ClosedStarIdeal.codRestrict 𝒦[ℂ](ExtH n) (cliffRep g hg hgs hgo) fun _ => mem_compacts_extH _

lemma cliffRepCompact_bijective (h : Function.Bijective (cspLiftF g hg)) :
    Function.Bijective (cliffRepCompact g hg hgs hgo) :=
  ⟨fun _ _ e => (cliffRep_bijective g hg hgs hgo h).1 (congrArg Subtype.val e), fun k => by
    obtain ⟨X, hX⟩ := (cliffRep_bijective g hg hgs hgo h).2 k.1
    exact ⟨X, Subtype.ext hX⟩⟩

end Rep

/-! ### Tensoring with a coefficient algebra: `D_{m,B} ≅ 𝒦_B(Λ_n ⊗ B)` -/

section Coefficients

/-- `(ψ ⊗̂ id) ∘ (φ ⊗̂ id) = id` if `ψ ∘ φ = id`. -/
lemma csp_map_comp_eq_id {A A' C : Type*} [NonUnitalCStarAlgebra A] [Grading A]
    [NonUnitalCStarAlgebra A'] [Grading A'] [NonUnitalCStarAlgebra C] [Grading C]
    (φ : A →⋆ᵍ A') (ψ : A' →⋆ᵍ A) (h : ψ.comp φ = GradedHom.id A) :
    (MaxGradedTensor.map ψ (GradedHom.id C)).comp (MaxGradedTensor.map φ (GradedHom.id C)) =
      GradedHom.id _ :=
  MaxGradedTensor.hom_ext fun a c => by
    rw [GradedHom.comp_apply, MaxGradedTensor.map_tmul, MaxGradedTensor.map_tmul]
    exact congrArg₂ MaxGradedTensor.tmul (DFunLike.congr_fun h a) rfl

variable {m n : ℕ} (φ : (cliffAlg m).Carrier →⋆ᵍ 𝒦[ℂ](ExtH n))
  (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]

/-- The homomorphism `D_{m,B} → 𝒦_B(Λ_n ⊗ B)` given by `φ : Cliff_m → 𝒦_ℂ(Λ_n)`: the composite
`D_{m,B} ≅ Cliff_m ⊗̂ B → 𝒦_ℂ(Λ_n) ⊗̂ B ≅ 𝒦_B(Λ_n ⊗ B)` of `cliffComparisonInv`, `φ ⊗̂ id` and the
amplification isomorphism `ampJ`. -/
def cliffRepHom : (cliffCoeff B m).Carrier →⋆ᵍ CompactsAlg B (ExtH n ⊗ᴴ[B] B) :=
  (CompactsAlg.of B (ExtH n ⊗ᴴ[B] B)).comp ((ampJ (ExtH n) B).comp
    ((MaxGradedTensor.map φ (GradedHom.id B)).comp (cliffComparisonInv B m)))

variable {φ} in
theorem cliffRepHom_bijective (hφ : Function.Bijective φ) :
    Function.Bijective (cliffRepHom φ B) := by
  have h1 : Function.Bijective (cliffComparisonInv B m) :=
    MaxGradedTensor.bijective_of_comp_eq_id _ _ cliffComparison_comp_inv cliffComparisonInv_comp
  have h2 : Function.Bijective (MaxGradedTensor.map φ (GradedHom.id B)) :=
    MaxGradedTensor.bijective_of_comp_eq_id _ _
      (csp_map_comp_eq_id φ (gradedHomInv φ hφ) (GradedHom.ext (gradedHomInv_apply φ hφ)))
      (csp_map_comp_eq_id (gradedHomInv φ hφ) φ (GradedHom.ext (apply_gradedHomInv φ hφ)))
  have h3 : Function.Bijective (CompactsAlg.of B (ExtH n ⊗ᴴ[B] B)) := Function.bijective_id
  exact h3.comp ((ampJ_bijective (ExtH n) B).comp (h2.comp h1))

variable {B}

lemma cliffRepHom_cliffComparison (z : CliffTensor B m) :
    cliffRepHom φ B (cliffComparison B m z) =
      CompactsAlg.of B _ (ampJ (ExtH n) B (MaxGradedTensor.map φ (GradedHom.id B) z)) :=
  congrArg (fun w => CompactsAlg.of B _ (ampJ (ExtH n) B
    (MaxGradedTensor.map φ (GradedHom.id B) w)))
    (DFunLike.congr_fun (cliffComparisonInv_comp (A := B) (m := m)) z)

/-- Value of `cliffRepHom` on the elementary elements `(X ⊗ 1)(1 ⊗̂ L_b)` of `D_{m,B}`
(`incl_cliffComparison_tmul`): it is `(φ(X) ⊗ 1)(1 ⊗̂ L_b)` on `Λ_n ⊗ B`. -/
theorem cliffRepHom_cliffComparison_tmul (X : (cliffAlg m).Carrier) (b : B) :
    ((CompactsAlg.to B _ (cliffRepHom φ B (cliffComparison B m (CliffTensor.tmul X b))) :
        𝒦[B](ExtH n ⊗ᴴ[B] B)) : 𝓛[B](ExtH n ⊗ᴴ[B] B)) =
      HilbTensor.tensorOne B (ExtH n) B (φ X) *
        HilbTensor.oneTensor B (ExtH n) B (leftMul b) :=
  (congrArg (fun w => ((CompactsAlg.to B _ w : 𝒦[B](ExtH n ⊗ᴴ[B] B)) :
      𝓛[B](ExtH n ⊗ᴴ[B] B))) (cliffRepHom_cliffComparison φ (CliffTensor.tmul X b))).trans
    ((congrArg (fun w => ((ampJ (ExtH n) B w : 𝒦[B](ExtH n ⊗ᴴ[B] B)) :
      𝓛[B](ExtH n ⊗ᴴ[B] B))) (MaxGradedTensor.map_tmul φ (GradedHom.id B) X b)).trans
      (coe_ampJ_tmul (ExtH n) B (φ X) b))

end Coefficients

end IndexTheory.Bott

end
