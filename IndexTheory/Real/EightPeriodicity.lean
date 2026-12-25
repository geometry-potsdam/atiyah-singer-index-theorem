/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.BottPeriodicity
public import IndexTheory.Real.CornerStability
public import IndexTheory.Bott.CliffordSpinorEight

@[expose] public section

/-!
# Eightfold Real Bott periodicity

Vault: `statements/real_bott_periodicity.md` with `proofs/real_bott_periodicity_proof.md`,
`statements/eight_clifford_coefficient_matrix.md` (Real version),
`statements/real_graded_finite_corner.md`.

For a Real graded C⋆-algebra `A` (identity involution on `ℝ⁸`) there is a natural isomorphism
`b_A : KR(C₀(ℝ⁸, A)) ≅ KR(A)` (`rbottEight`, `rbottEightEquiv`, naturality
`rbottEight_natural`).

## Construction

`b_A = α_A ∘ (C₀(κ_A))_*` where `κ_A = Φ_A⁻¹ ∘ η_A : A → D_{8,A}` (`corner8`) is the corner of the
vacuum `e_∅ ∈ Λ_4` followed by the inverse eight-dimensional spinor isomorphism and
`α_A = (d_{8,A})_* : KR(𝒞_8 ⊗̂ A) → KR(A)` (Real Bott periodicity in coordinates). All maps are
Real: the Clifford generators `c(e_j)` are real, so `Cliff(ℝ⁸)` is Real-invariant and the spinor
generators `c₊(e_j)`, `Q c₋(e_j)` are real (`isReal_cliffSpinor8`).

* Bijectivity: `C₀(κ_A) = C₀(Φ_A⁻¹) ∘ C₀(η_A)`, and `C₀(Y, 𝒦_A(S ⊗ A)) ≅ 𝒦_{C₀(Y,A)}(S ⊗ C₀(Y,A))`
  carries `C₀(η_A)` to the corner `η_{C₀(Y,A)}` (plain `C0compactsIso_hom_comp_cornerHom`), which
  is bijective on `KR` by Real corner stability.
* Naturality: `(id ⊗ ψ) ∘ κ_A = κ_{A'} ∘ ψ` (plain `cliffCoeffHom_comp_corner8`, through the
  entrywise action of the coefficient maps) and the naturality of `α`, obtained from the
  naturality of the Real Bott map `β` (`rcliffBottHom0_natural`) since `α = β⁻¹`.

## Deviations

* The vault composite `α_A ∘ (m_A⁻¹)_* ∘ (η_B)_*` (`B = C₀(ℝ⁸, A)`) is bracketed pointwise as
  `α_A ∘ C₀(κ_A)_*`; the two agree because `C₀(Y, 𝒦_A(S ⊗ A)) ≅ 𝒦_B(S ⊗ B)` carries `C₀(η_A)`
  to `η_B` (`C0compactsIso_hom_comp_cornerHom`), which is how bijectivity is proved. Naturality
  then needs only the single fibre identity `cliffCoeffHom_comp_corner8` instead of three
  coefficient squares.
* `KR(C₀(ℝ⁸, A))` is stated with the plain `ℝ⁸ = V 8`, whose involution is the identity.
-/

noncomputable section

open scoped ZeroAtInfty ComplexOrder

set_option linter.unusedSectionVars false

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V stdVec)

universe u

/-! ### `Cliff(ℝᵐ)` and `D_{m,A} ≅ Cliff(ℝᵐ) ⊗̂ A` are Real -/

section CliffAlg

variable {m : ℕ}

lemma realConj_cliffGen (v : V m) : realConj (cliffGen m v) = cliffGen m v :=
  Adjointable.ext fun x => by
    rw [realConj_adjointable_apply]
    change Exterior.conjΛ (Analysis.Exterior.cPlus m v (Exterior.conjΛ (show Analysis.Exterior.Λ m
      from x))) = Analysis.Exterior.cPlus m v (show Analysis.Exterior.Λ m from x)
    rw [Exterior.isRealOp_cPlus, Exterior.conjΛ_conjΛ]

instance realInvariant_cliffAlg : (cliffAlg m).RealInvariant :=
  ⟨fun {X} hX => by
    have hc : (cliffOpCommutant m).RealInvariant :=
      realInvariant_gradedCommutant _ _ fun _ ⟨v, hv⟩ => ⟨v, by rw [← hv, Bott.realConj_cliffOp]⟩
    exact mem_cliffAlg_iff_mem_cliffOpCommutant.2
      (hc.realConj_mem (mem_cliffAlg_iff_mem_cliffOpCommutant.1 hX))⟩

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

instance instRealStructureCliffTensor : RealStructure (CliffTensor A m) :=
  inferInstanceAs (RealStructure (MaxGradedTensor (cliffAlg m).Carrier A))

lemma isReal_cliffComparison : (cliffComparison A m).IsReal :=
  isReal_subalgebraLift _ (MaxGradedTensor.isReal_lift _
    ((isReal_tensorOne (B := A) (ExtH m) A).comp fun _ => rfl)
    ((isReal_oneTensor (B := A) (ExtH m) A).comp
      (GradedHom.IsReal.comp (fun _ => rfl) isReal_leftMulCompacts))) _

lemma isReal_cliffComparisonInv : (cliffComparisonInv A m).IsReal :=
  isReal_gradedHomInv _ (isReal_cliffComparison A)

end CliffAlg

/-! ### The eight-dimensional spinor isomorphism is Real -/

section Spinor

lemma realConj_spin8Gen (j : Fin 8) : realConj (spin8Gen j) = spin8Gen j := by
  refine Fin.addCases (m := 4) (n := 4) (fun a => ?_) (fun a => ?_) j
  · simp only [spin8Gen_castAdd]; exact realConj_cliffGen _
  · simp only [spin8Gen_natAdd, sp8Qop, sp8Q]
    simp only [realConj_mul, Bott.realConj_cliffOp]

lemma realConj_list_prod_extH {n : ℕ} (l : List 𝓛[ℂ](ExtH n)) (h : ∀ a ∈ l, realConj a = a) :
    realConj l.prod = l.prod := by
  induction l with
  | nil => exact realConj_one_adjointable
  | cons a l ih =>
    rw [List.prod_cons, realConj_mul, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

lemma cliffSpinor8L_cliffProdElt (I : Finset (Fin 8)) :
    cliffSpinor8L (cliffProdElt 8 I) = ((I.sort (· ≤ ·)).map spin8Gen).prod := by
  have e : cliffProdElt 8 I = cspEquivF 8 (cspProdF 8 I) :=
    GradedSubalgebra.ext (cspLA_cspProdF I).symm
  rw [e, cliffSpinor8L_cspEquivF, cspS8, cspLiftF_cspProdF]

lemma realConj_cliffProdElt (I : Finset (Fin 8)) :
    realConj (cliffProdElt 8 I) = cliffProdElt 8 I :=
  GradedSubalgebra.incl_injective <| by
    change realConj (cliffProd 8 I) = cliffProd 8 I
    refine realConj_list_prod_extH _ fun _ h => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact realConj_cliffGen _

theorem isReal_cliffSpinor8L : cliffSpinor8L.IsReal := fun X => by
  have hP : ∀ I, realConj (cliffSpinor8L (cliffProdElt 8 I)) = cliffSpinor8L (cliffProdElt 8 I) :=
    fun I => by
      rw [cliffSpinor8L_cliffProdElt]
      refine realConj_list_prod_extH _ fun _ h => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      exact realConj_spin8Gen i
  rw [cliffAlg_eq_sum X, realConj_sum, map_sum, map_sum, realConj_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [realConj_smul, map_smul, map_smul, realConj_smul, realConj_cliffProdElt, hP]

theorem isReal_cliffSpinor8 : cliffSpinor8.IsReal := fun X =>
  Subtype.ext (isReal_cliffSpinor8L X)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

lemma isReal_spinorHom8 : (spinorHom8 A).IsReal :=
  GradedHom.IsReal.comp isReal_compactsAlgOf ((isReal_ampJ (ExtH 4) A).comp
    ((MaxGradedTensor.isReal_map isReal_cliffSpinor8 GradedHom.isReal_id).comp
      (isReal_cliffComparisonInv A)))

lemma isReal_spinorInv8 : (spinorInv8 A).IsReal :=
  isReal_gradedHomInv _ (isReal_spinorHom8 A)

/-- `Φ_A : D_{8,A} → 𝒦_A(Λ_4 ⊗ A)`, as a Real homomorphism. -/
def rspinorHom8 : (cliffCoeff A 8).Carrier →⋆ᵍʳ CompactsAlg A (ExtH 4 ⊗ᴴ[A] A) :=
  ⟨spinorHom8 A, isReal_spinorHom8 A⟩

/-- `Φ_A⁻¹`, as a Real homomorphism. -/
def rspinorInv8 : CompactsAlg A (ExtH 4 ⊗ᴴ[A] A) →⋆ᵍʳ (cliffCoeff A 8).Carrier :=
  ⟨spinorInv8 A, isReal_spinorInv8 A⟩

end Spinor

/-! ### The corner element `κ_A` -/

section Corner

/-- `Λ_4` as a Real Hilbert space. -/
abbrev rS8 : RGHilb ℂ := ⟨GHilb.of (A := ℂ) (ExtH 4)⟩

lemma realOp_spinorVac8 : realOp (A := ℂ) (spinorVac8 : rS8) = spinorVac8 :=
  (Bott.realOp_extH _).trans (Exterior.conjΛ_basisVec _)

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

lemma isReal_corner8 : (corner8 A).IsReal :=
  (isReal_spinorInv8 A).comp
    (isReal_cornerHom A rS8 gradingOp_spinorVac8 norm_spinorVac8 realOp_spinorVac8)

/-- `κ_A : A → D_{8,A}`, as a Real homomorphism. -/
def rcorner8 : A →⋆ᵍʳ (cliffCoeff A 8).Carrier := ⟨corner8 A, isReal_corner8 A⟩

end Corner

/-! ### `C₀(Y, 𝒦_B(S ⊗ B)) ≅ 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))` is Real -/

section C0Compacts

variable (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  (S : RGHilb ℂ) (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B]

lemma isReal_C0compactsIso_hom : (C0compactsIso Y S.toGHilb B).hom.IsReal :=
  GradedHom.IsReal.comp isReal_compactsAlgOf
    ((isReal_embCompacts (isReal_stdUnitary (Y := Y) (A := B) S).symm.toIsometry).comp
      (isReal_famHom.comp (isReal_C0map isReal_compactsAlgTo)))

lemma isReal_C0compactsIso_inv : (C0compactsIso Y S.toGHilb B).inv.IsReal :=
  (isReal_C0map isReal_compactsAlgOf).comp (isReal_famInv.comp
    ((isReal_embCompacts (isReal_stdUnitary (Y := Y) (A := B) S).toIsometry).comp
      isReal_compactsAlgTo))

/-- `C₀(Y, 𝒦_B(S ⊗ B)) → 𝒦_{C₀(Y,B)}(S ⊗ C₀(Y, B))`, as a Real homomorphism. -/
def rC0compactsIsoHom : C₀(Y, CompactsAlg B (S ⊗ᴴ[B] B)) →⋆ᵍʳ
    CompactsAlg C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)) :=
  ⟨(C0compactsIso Y S.toGHilb B).hom, isReal_C0compactsIso_hom Y S B⟩

/-- The inverse of `rC0compactsIsoHom`. -/
def rC0compactsIsoInv : CompactsAlg C₀(Y, B) (S ⊗ᴴ[C₀(Y, B)] C₀(Y, B)) →⋆ᵍʳ
    C₀(Y, CompactsAlg B (S ⊗ᴴ[B] B)) :=
  ⟨(C0compactsIso Y S.toGHilb B).inv, isReal_C0compactsIso_inv Y S B⟩

lemma KR_map_C0compactsIso_hom_bijective : Function.Bijective (KR.map (rC0compactsIsoHom Y S B)) :=
  KR.map_bijective_of_inverse (rC0compactsIsoInv Y S B) (C0compactsIso Y S.toGHilb B).inv_comp_hom
    (C0compactsIso Y S.toGHilb B).hom_comp_inv

end C0Compacts

/-! ### The isomorphism `b_A : KR(C₀(ℝ⁸, A)) ≅ KR(A)` -/

section Eight

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]

omit [RealStructure A] in
/-- `C₀(η_A)_*` is bijective on `KR` (Real corner stability over `C₀(Y, A)`). -/
lemma KR_map_C0map_cornerHom_bijective [RealStructure A] (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] (S : RGHilb ℂ) {e : S} (he : gradingOp (A := ℂ) e = e)
    (he1 : ‖e‖ = 1) (her : realOp (A := ℂ) e = e) :
    Function.Bijective (KR.map (RGradedHom.C0map Y (rcornerHom A S he he1 her))) := by
  have hk : (KR.map (rC0compactsIsoHom Y S A)).comp
      (KR.map (RGradedHom.C0map Y (rcornerHom A S he he1 her))) =
      KR.map (rcornerHom C₀(Y, A) S he he1 her) :=
    (KR.map_comp _ _).symm.trans (KR.map_congr (C0compactsIso_hom_comp_cornerHom Y
      S.toGHilb A e he he1))
  have hb := KR_map_cornerHom_bijective C₀(Y, A) S he he1 her
  rw [← hk, AddMonoidHom.coe_comp] at hb
  exact (Function.Bijective.of_comp_iff' (KR_map_C0compactsIso_hom_bijective Y S A) _).1 hb

/-- `C₀(Φ_A⁻¹)_*` is bijective on `KR`. -/
lemma KR_map_C0map_spinorInv8_bijective :
    Function.Bijective (KR.map (RGradedHom.C0map (V 8) (rspinorInv8 A))) :=
  KR.map_bijective_of_inverse (RGradedHom.C0map (V 8) (rspinorHom8 A))
    ((C0.map_comp _ _).symm.trans
      ((congrArg C0.map (spinorHom8_comp_spinorInv8 A)).trans C0.map_id))
    ((C0.map_comp _ _).symm.trans
      ((congrArg C0.map (spinorInv8_comp_spinorHom8 A)).trans C0.map_id))

lemma KR_map_C0map_corner8_bijective :
    Function.Bijective (KR.map (RGradedHom.C0map (V 8) (rcorner8 A))) := by
  have hc : C0.map (Y := V 8) (corner8 A) = (C0.map (Y := V 8) (spinorInv8 A)).comp
      (C0.map (Y := V 8)
        (cornerHom A rS8.toGHilb spinorVac8 gradingOp_spinorVac8 norm_spinorVac8)) :=
    C0.map_comp _ _
  have e : KR.map (RGradedHom.C0map (V 8) (rcorner8 A)) =
      (KR.map (RGradedHom.C0map (V 8) (rspinorInv8 A))).comp (KR.map (RGradedHom.C0map (V 8)
        (rcornerHom A rS8 gradingOp_spinorVac8 norm_spinorVac8 realOp_spinorVac8))) :=
    (KR.map_congr hc).trans (KR.map_comp _ _)
  rw [e, AddMonoidHom.coe_comp]
  exact (KR_map_C0map_spinorInv8_bijective A).comp (KR_map_C0map_cornerHom_bijective A (V 8) rS8
    gradingOp_spinorVac8 norm_spinorVac8 realOp_spinorVac8)

lemma rdiracKMap_bijective (n : ℕ) : Function.Bijective (rdiracKMap n A) :=
  ⟨Function.LeftInverse.injective (rbott_periodicity_for_coordinate_spaces A n).2,
    Function.RightInverse.surjective (rbott_periodicity_for_coordinate_spaces A n).1⟩

/-- **The eightfold Real Bott map** `b_A = α_A ∘ C₀(κ_A)_* : KR(C₀(ℝ⁸, A)) → KR(A)`. -/
def rbottEight : KR C₀(V 8, A) →+ KR A :=
  (rdiracKMap 8 A).comp (KR.map (RGradedHom.C0map (V 8) (rcorner8 A)))

/-- Vault `real_bott_periodicity`: `b_A` is bijective. -/
theorem rbottEight_bijective : Function.Bijective (rbottEight A) :=
  (rdiracKMap_bijective A 8).comp (KR_map_C0map_corner8_bijective A)

/-- **Eightfold Real Bott periodicity** `KR(C₀(ℝ⁸, A)) ≅ KR(A)`. -/
def rbottEightEquiv : KR C₀(V 8, A) ≃+ KR A :=
  AddEquiv.ofBijective (rbottEight A) (rbottEight_bijective A)

@[simp] lemma rbottEightEquiv_apply (x : KR C₀(V 8, A)) :
    rbottEightEquiv A x = rbottEight A x := rfl

end Eight

/-! ### Naturality -/

section Twisted

variable {B B' : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B]
  [RealStructure B] [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
  [RealStructure B'] {ϑ : B →⋆ᵍ B'}
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule B F] [RealHilbertModule B F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul B'ᵐᵒᵖ F'] [CStarModule B'ᵐᵒᵖ F']
  [CompleteSpace F'] [GradedHilbertModule B' F'] [RealHilbertModule B' F']

lemma isReal_tensorLeft (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul ℂᵐᵒᵖ K]
    [CStarModule ℂᵐᵒᵖ K] [CompleteSpace K] [GradedHilbertModule ℂ K] [RealHilbertModule ℂ K]
    {τ : TwistedIsometry F F' ϑ} (hτ : τ.IsReal) : (τ.tensorLeft K).IsReal :=
  InteriorTensor.realOp_comm_of_tmul (scalarHom B F) (τ.tensorLeftMap K).toLinearMap
    (τ.tensorLeftMap K).continuous fun ξ x => by
      change τ.tensorLeftMap K (HilbTensor.tmul B _ _) =
        realOp (A := B') (τ.tensorLeftMap K (HilbTensor.tmul B ξ x))
      rw [TwistedIsometry.tensorLeftMap_tmul, TwistedIsometry.tensorLeftMap_tmul, hτ,
        realOp_hilbTensor_tmul]

end Twisted

section Natural

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A'] (ψ : A →⋆ᵍ A') [ψ.IsRealHom]

lemma isReal_cliffCompactsHom (H : RGHilb ℂ) (m : ℕ) :
    (cliffCompactsHom ψ H.toGHilb m).IsReal :=
  isReal_subalgebraLift _ (GradedHom.IsReal.comp (fun _ => rfl)
    ((isReal_twistedCompacts (isReal_tensorLeft (ExtH m) (isReal_coeffTwisted ψ H))).comp
      (isReal_infIdealToIdeal _ _))) _

lemma isReal_cliffFamilyHom {H : RGHilb ℂ} {m : ℕ} {Θ : CliffFamily H.toGHilb A m}
    (hΘ : Θ.IsReal) : (cliffFamilyHom ψ Θ).IsReal :=
  (isReal_C0map (isReal_cliffCompactsHom ψ H m)).comp hΘ

end Natural

section NaturalKR

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A'] (ψ : A →⋆ᵍʳ A')

theorem KR_map_rcliffFamilyClass_cliffFamilyHom {H : RGHilb ℂ} {n : ℕ}
    {Θ : CliffFamily H.toGHilb A n} (hΘ : Θ.IsReal) :
    KR.map (rcliffCoeffAlgHom ψ n) (rcliffFamilyClass H hΘ) =
      rcliffFamilyClass H (isReal_cliffFamilyHom ψ.toGradedHom hΘ) :=
  KR_map_rcliffFamilyClass (cliffCoeffHom ψ.toGradedHom n) (coeffTwisted ψ.toGradedHom (ExtH n))
    ((coeffTwisted ψ.toGradedHom H.toGHilb).tensorLeft (ExtH n)) (fun _ => rfl)
    (flip_coeffTwisted ψ.toGradedHom) (rcliffCoeffAlgHom ψ n) id (fun _ _ => rfl)
    (C0.map (cliffCompactsHom ψ.toGradedHom H.toGHilb n))
    (fun _ _ => rfl) hΘ _

theorem KR_map_rcliffFamilyClass0 {H : RGHilb ℂ} {Θ : CliffFamily H.toGHilb A 0}
    (hΘ : Θ.IsReal) :
    KR.map ψ (rcliffFamilyClass0 H hΘ) =
      rcliffFamilyClass0 H (isReal_cliffFamilyHom ψ.toGradedHom hΘ) :=
  (KR_map_mk_twisted (isReal_coeffTwisted ψ.toGradedHom H) (isReal_cliffFamilyHom0 hΘ)).trans
    (congrArg KR.mk (RCycle.mk_congr (coeffCompacts_comp_cliffFamilyHom0 ψ.toGradedHom Θ) _ _))

theorem rcliffBottHom0_natural_rcliffFamilyClass0 (n : ℕ) {H : RGHilb ℂ}
    [TopologicalSpace.SeparableSpace H] {Θ : CliffFamily H.toGHilb A 0} (hΘ : Θ.IsReal) :
    KR.map (rcliffCoeffAlgHom ψ n) (rcliffBottHom0 n A (rcliffFamilyClass0 H hΘ)) =
      rcliffBottHom0 n A' (KR.map ψ (rcliffFamilyClass0 H hΘ)) :=
  (congrArg (KR.map (rcliffCoeffAlgHom ψ n)) (rcliffBottHom0_rcliffFamilyClass0 (H := H) hΘ)).trans
    ((KR_map_rcliffFamilyClass_cliffFamilyHom ψ (isReal_cliffBottFamily n hΘ)).trans
      ((rcliffFamilyClass_congr (H := H) (cliffFamilyHom_cliffBottFamily (k := n) ψ.toGradedHom Θ)
        _ (isReal_cliffBottFamily n (isReal_cliffFamilyHom ψ.toGradedHom hΘ))).trans
        ((rcliffBottHom0_rcliffFamilyClass0 (H := H)
          (isReal_cliffFamilyHom ψ.toGradedHom hΘ)).symm.trans
          (congrArg (rcliffBottHom0 n A') (KR_map_rcliffFamilyClass0 ψ hΘ).symm))))

/-- Naturality of the Real Bott map: `(id ⊗ ψ)_* β^n_{0,A} = β^n_{0,A'} ψ_*`. -/
theorem rcliffBottHom0_natural (n : ℕ) :
    (KR.map (rcliffCoeffAlgHom ψ n)).comp (rcliffBottHom0 n A) =
      (rcliffBottHom0 n A').comp (KR.map ψ) := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Θ, hΘ, rfl⟩ := rcliffFamilyClass0_surjective A x
  exact rcliffBottHom0_natural_rcliffFamilyClass0 ψ n (H := RGHilb.of StdHilb) hΘ

/-- Naturality of the Real Dirac map: `ψ_* α^n_{0,A} = α^n_{0,A'} (id ⊗ ψ)_*`. -/
theorem rdiracKMap_natural (n : ℕ) (y : KR (cliffCoeffAlg A n)) :
    KR.map ψ (rdiracKMap n A y) = rdiracKMap n A' (KR.map (rcliffCoeffAlgHom ψ n) y) := by
  have hy : rcliffBottHom0 n A (rdiracKMap n A y) = y :=
    (rbott_periodicity_for_coordinate_spaces A n).2 y
  calc KR.map ψ (rdiracKMap n A y)
      = rdiracKMap n A' (rcliffBottHom0 n A' (KR.map ψ (rdiracKMap n A y))) :=
        ((rbott_periodicity_for_coordinate_spaces A' n).1 _).symm
    _ = rdiracKMap n A' (KR.map (rcliffCoeffAlgHom ψ n) (rcliffBottHom0 n A (rdiracKMap n A y))) :=
        congrArg (rdiracKMap n A') (DFunLike.congr_fun (rcliffBottHom0_natural ψ n) _).symm
    _ = rdiracKMap n A' (KR.map (rcliffCoeffAlgHom ψ n) y) := by rw [hy]

/-- **Naturality of `b_A`** (vault `real_bott_periodicity`): `b_{A'} ∘ (S_8 ψ)_* = ψ_* ∘ b_A`. -/
theorem rbottEight_natural :
    (rbottEight A').comp (KR.map (RGradedHom.C0map (V 8) ψ)) = (KR.map ψ).comp (rbottEight A) := by
  have hc : (C0.map (Y := V 8) (corner8 A')).comp (C0.map (Y := V 8) ψ.toGradedHom) =
      (cliffCoeffAlgHom ψ.toGradedHom 8).comp (C0.map (Y := V 8) (corner8 A)) :=
    (C0.map_comp _ _).symm.trans
      ((congrArg C0.map (cliffCoeffHom_comp_corner8 ψ.toGradedHom).symm).trans (C0.map_comp _ _))
  have hk : (KR.map (RGradedHom.C0map (V 8) (rcorner8 A'))).comp
      (KR.map (RGradedHom.C0map (V 8) ψ)) = (KR.map (rcliffCoeffAlgHom ψ 8)).comp
        (KR.map (RGradedHom.C0map (V 8) (rcorner8 A))) :=
    (KR.map_comp _ _).symm.trans ((KR.map_congr hc).trans (KR.map_comp _ _))
  refine AddMonoidHom.ext fun x => ?_
  exact (congrArg (rdiracKMap 8 A') (DFunLike.congr_fun hk x)).trans
    (rdiracKMap_natural ψ 8 _).symm

end NaturalKR

end IndexTheory.Real
