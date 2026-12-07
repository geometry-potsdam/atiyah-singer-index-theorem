/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Analysis.HarmonicOscillator
public import IndexTheory.HilbertModules.ScalarHilbert
public import IndexTheory.Bott.CliffordAlgebra
public import IndexTheory.KTheory.FunctionAlgebrasC0
public import IndexTheory.KTheory.AsymptoticMorphism
public import IndexTheory.KTheory.Concordances

/-!
# Collapse of the oscillator cycle

Vault: `proofs/dirac_bott_identity_proof.md`, end of Step 1 and Steps 2 ("collapse") and 3
("identification"), for `statements/dirac_bott_identity.md`, item 3. These are statements about
the harmonic oscillator `B` on `ℋ_k = L²(ℝᵏ, Λ_k)` and a cycle `(F', Θ)` over `C` only.

## Main definitions

* `Hk k`: `ℋ_k` as a graded Hilbert space (the carrier of `GHilb.L2Exterior k`).
* `oscHom k s : 𝒮 →⋆ᵍ 𝓛[ℂ](Hk k)`: for `s > 0` the functional calculus `g ↦ g(s⁻¹B)`
  (`oscHom_of_pos`, vault `oscillator_functional_calculus`); for `s ≤ 0` the projection homomorphism
  `g ↦ g(0) P₀` (`oscHom_of_nonpos`), which is the norm limit at `s = 0`.
* `alphaB k s = (X ↦ X ⊗ 1) ∘ oscHom k s` (`α^B_s`), `betaB Θ = (T ↦ 1 ⊗̂ T) ∘ Θ` (`β_B`), and their
  graded sum `etaL k Θ s = α^B_s ⋆ β_B : 𝒮 →⋆ᵍ 𝓛_C(ℋ_k ⊗ F')`; it takes values in
  `𝒦_C(ℋ_k ⊗ F')` (`etaL_mem_compacts`), giving `eta k Θ s : 𝒮 →⋆ᵍ 𝒦_C(ℋ_k ⊗ F')` and the cycle
  `oscCycle k Θ s = (ℋ_k ⊗ F', η_s)`.

## Main statements

* Step 2: `continuousOn_etaL` (`s ↦ η_s(f)` is norm-continuous on `[0, ∞)`), with
  `continuousOn_etaL_Ioi` and `tendsto_etaL_zero` (`η_s(f) → η_0(f)` as `s ↓ 0`);
  `etaL_zero` (`η_0(f) = (P₀ ⊗ 1)(1 ⊗̂ Θ(f))`, vault `graded_sum_with_a_projection`);
  `oscCycle_equiv_zero` (`(ℋ_k ⊗ F', η_s) ∼ (ℋ_k ⊗ F', η_0)`, vault
  `homotopy_gives_concordance`).
* Step 3: `gaussIsometry` (`x ↦ γ_k ⊗ x`, an even isometry `F' → ℋ_k ⊗ F'`),
  `eta_zero_eq_embCompacts` (`η_0 = j_* ∘ Θ`), and the main results
  `K_mk_oscCycle` / `K_mk_oscCycle_one`: `[ℋ_k ⊗ F', α^B_s ⋆ β_B] = [F', Θ]` for every `s ≥ 0`,
  in particular for `s = 1`.

## Deviations

* Step 3 is proved with `adjointable_isometry_invariance` (`K.mk_embCompacts`) applied to the even
  isometry `j : F' → ℋ_k ⊗ F'`, `x ↦ γ_k ⊗ x`, whose transport `j Θ(f) j⋆` is
  `(P₀ ⊗ 1)(1 ⊗̂ Θ(f)) = η_0(f)`, instead of the vault's decomposition
  `ℋ_k ⊗ F' = (γ_k ⊗ F') ⊕ (γ_k^⊥ ⊗ F')` followed by the isomorphism move of `cycle_equivalence`
  and `zero_summand_equivalence` (`K.mk_embCompacts` is itself proved from a rotation homotopy,
  zero summands and the flip isomorphism, `Cycle.EssEmb.equiv`).
* The carrier `ℋ_k` is written `Hk k := ScalarHilb (ℋ k) (hkGrading k)`, definitionally the carrier
  of `GHilb.L2Exterior k` (`L2Exterior_carrier`; the main statements elaborate verbatim with
  `GHilb.L2Exterior k`, see the `example`s at the end). Continuity statements are for the
  `𝓛`-valued `etaL k Θ s`; `eta k Θ s` is its corestriction to `𝒦_C(ℋ_k ⊗ F')`.
* The homotopy runs over `[0, s]` (reparametrized to `[0, 1]`) for every `s ≥ 0`, so all `η_s`,
  `s ≥ 0`, have the class `[F', Θ]`; the vault uses `s ∈ [0, 1]`.
* `oscHom k s` is defined for all real `s`, by `g ↦ g(0) P₀` for `s ≤ 0`; this is the vault's
  `η_0`-summand at `s = 0` and junk for `s < 0`.
* `k = 0` is allowed (the vault assumes `k ≥ 1`; nothing here uses it).
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ZeroAtInfty ComplexOrder RightActions InnerProductSpace

namespace IndexTheory.Bott

open IndexTheory.HilbertModules IndexTheory.KTheory IndexTheory.Analysis

universe u

/-! ### `ℋ_k` as a graded Hilbert space -/

/-- The grading of `ℋ_k = L²(ℝᵏ, Λ_k)`: the pointwise grading `γ_Λ`. -/
abbrev hkGrading (k : ℕ) : HilbGrading (Oscillator.ℋ k) :=
  HilbGrading.lp volume (HilbGrading.exterior k)

/-- `ℋ_k` as a graded Hilbert space (the carrier of `GHilb.L2Exterior k`). -/
abbrev Hk (k : ℕ) : Type := ScalarHilb (Oscillator.ℋ k) (hkGrading k)

/-- `Hk k` is the carrier of `GHilb.L2Exterior k`. -/
lemma L2Exterior_carrier (k : ℕ) : (GHilb.L2Exterior k : Type) = Hk k := rfl

/-- The grading operator of `Hk k` is `gradingH k` of `HarmonicOscillator.lean`. -/
lemma hkGrading_toCLM (k : ℕ) : (hkGrading k).toCLM = Oscillator.gradingH k := by
  rw [Oscillator.gradingH, ← exterior_toCLM]
  rfl

/-! ### The oscillator homomorphisms `g ↦ g(s⁻¹B)` -/

/-- The dilation `f ↦ f(·/s)`, `𝒮 → C₀(ℝ, ℂ)`, for `s ≠ 0`. -/
def dilS (s : ℝ) (hs : s ≠ 0) : 𝒮 →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) where
  toFun f := ZeroAtInftyContinuousMap.comp (show C₀(ℝ, ℂ) from f)
    (Homeomorph.mulRight₀ s⁻¹ (inv_ne_zero hs)).toCocompactMap
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- `dilS s f = f(·/s)`. -/
lemma dilS_apply (s : ℝ) (hs : s ≠ 0) (f : 𝒮) (t : ℝ) : dilS s hs f t = f (t / s) := by
  rw [div_eq_mul_inv]
  rfl

/-- `g ↦ g(s⁻¹B)` for `s ≠ 0`, as a graded ⋆-homomorphism `𝒮 → 𝓛(ℋ_k)`. -/
def oscPos (k : ℕ) (s : ℝ) (hs : s ≠ 0) : 𝒮 →⋆ᵍ 𝓛[ℂ](Hk k) where
  toNonUnitalStarAlgHom :=
    ((ScalarHilb.toAdjointable (hkGrading k)).toNonUnitalStarAlgHom.comp
      (Oscillator.oscCalc k)).comp (dilS s hs)
  map_grading' g := by
    change ScalarHilb.toAdjointable (hkGrading k) (Oscillator.oscCalc k (dilS s hs (grading g))) =
      grading (ScalarHilb.toAdjointable (hkGrading k) (Oscillator.oscCalc k (dilS s hs g)))
    rw [ScalarHilb.grading_toAdjointable, hkGrading_toCLM,
      Oscillator.gradingH_mul_oscCalc_mul_gradingH' (dilS s hs g) (dilS s hs (grading g))
        fun t => by rw [dilS_apply, dilS_apply, SpectralAlgebra.grading_apply, neg_div]]

/-- `P₀`, the projection onto `ℂ γ_k`, as an operator on `Hk k`. -/
def projZero (k : ℕ) : 𝓛[ℂ](Hk k) := ScalarHilb.toAdjointable (hkGrading k) (Oscillator.P k 0)

lemma star_projZero (k : ℕ) : star (projZero k) = projZero k := by
  rw [projZero, ← map_star, (Oscillator.isSelfAdjoint_P 0).star_eq]

lemma projZero_mul_self (k : ℕ) : projZero k * projZero k = projZero k := by
  rw [projZero, ← map_mul, Oscillator.P_mul_P]

lemma isEven_projZero (k : ℕ) : IsEven (projZero k) := by
  rw [IsEven, projZero, ScalarHilb.grading_toAdjointable, hkGrading_toCLM,
    Oscillator.gradingH_P_gradingH]

/-- The **oscillator homomorphism** `α^B_s(g) = g(s⁻¹B)` on `ℋ_k` for `s > 0`
(vault `oscillator_functional_calculus`), extended by `g ↦ g(0) P₀` for `s ≤ 0` (the norm limit
as `s ↓ 0`, vault `oscillator_functional_calculus_properties`, item 2). -/
def oscHom (k : ℕ) (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[ℂ](Hk k) :=
  if hs : 0 < s then oscPos k s hs.ne'
  else projHom (projZero k) (star_projZero k) (projZero_mul_self k) (isEven_projZero k)

/-- For `s > 0`, `oscHom k s g = g(s⁻¹B)`. -/
theorem oscHom_of_pos (k : ℕ) {s : ℝ} (hs : 0 < s) (g : 𝒮) :
    oscHom k s g =
      ScalarHilb.toAdjointable (hkGrading k)
        (Oscillator.oscCalcScaled k (show C₀(ℝ, ℂ) from g) s) := by
  simp only [oscHom, hs, ↓reduceDIte]
  rw [Oscillator.oscCalcScaled_eq _ (dilS s hs.ne' g) (dilS_apply s hs.ne' g)]
  rfl

/-- For `s ≤ 0`, `oscHom k s g = g(0) P₀`. -/
theorem oscHom_of_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) (g : 𝒮) :
    oscHom k s g = g 0 • projZero k := by
  simp only [oscHom, hs.not_gt, ↓reduceDIte]
  rfl

/-- Vault `oscillator_functional_calculus_properties`, item 1: the values are compact. -/
theorem oscHom_mem_compacts (k : ℕ) (s : ℝ) (g : 𝒮) : oscHom k s g ∈ 𝒦[ℂ](Hk k) := by
  rcases lt_or_ge 0 s with hs | hs
  · rw [oscHom_of_pos k hs, ScalarHilb.toAdjointable_mem_compacts_iff,
      Oscillator.oscCalcScaled_eq _ (dilS s hs.ne' g) (dilS_apply s hs.ne' g)]
    exact Oscillator.isCompactOperator_oscCalc _
  · rw [oscHom_of_nonpos k hs, projZero]
    exact (𝒦[ℂ](Hk k)).toNonUnitalStarSubalgebra.smul_mem (g 0)
      ((ScalarHilb.toAdjointable_mem_compacts_iff _).2 (Oscillator.isCompactOperator_P 0))

/-- Vault `oscillator_functional_calculus_properties`, item 2: `s ↦ g(s⁻¹B)` is norm-continuous on
`(0, ∞)` and tends to `g(0) P₀` as `s ↓ 0`; i.e. `s ↦ oscHom k s g` is continuous on `[0, ∞)`. -/
theorem continuousOn_oscHom (k : ℕ) (g : 𝒮) :
    ContinuousOn (fun s => oscHom k s g) (Set.Ici 0) := by
  have hT : Continuous (ScalarHilb.toAdjointable (hkGrading k) :
      (Oscillator.ℋ k →L[ℂ] Oscillator.ℋ k) → 𝓛[ℂ](Hk k)) :=
    ScalarHilb.isometry_toAdjointable.continuous
  have hIoi : ContinuousOn (fun s => oscHom k s g) (Set.Ioi 0) :=
    (hT.comp_continuousOn (Oscillator.continuousOn_oscCalc_scaled (n := k)
      (show C₀(ℝ, ℂ) from g))).congr fun s hs => oscHom_of_pos k hs g
  intro s hs
  rcases (Set.mem_Ici.1 hs).eq_or_lt with rfl | hs'
  · rw [← Set.insert_Ioi]
    refine continuousWithinAt_insert_self.2 ?_
    have h := (hT.tendsto _).comp (Oscillator.tendsto_oscCalc_scaled (n := k)
      (show C₀(ℝ, ℂ) from g))
    rw [map_smul] at h
    refine (h.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)).mono_right ?_
    · exact (oscHom_of_pos k hs g).symm
    · exact le_of_eq (congrArg 𝓝 (oscHom_of_nonpos k le_rfl g).symm)
  · exact (hIoi.continuousAt (Ioi_mem_nhds hs')).continuousWithinAt

/-! ### The graded sums `η_s = α^B_s ⋆ β_B` -/

section Eta

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  {F' : GHilb C}

variable (k : ℕ) (Θ : 𝒮 →⋆ᵍ 𝒦[C](F'))

/-- `α^B_s(g) = g(s⁻¹B) ⊗ 1` on `ℋ_k ⊗ F'`. -/
abbrev alphaB (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[C](Hk k ⊗ᴴ[C] F') :=
  (HilbTensor.tensorOne C (Hk k) F').comp (oscHom k s)

/-- `β_B(g) = 1 ⊗̂ Θ(g)` on `ℋ_k ⊗ F'`. -/
abbrev betaB : 𝒮 →⋆ᵍ 𝓛[C](Hk k ⊗ᴴ[C] F') :=
  (HilbTensor.oneTensor C (Hk k) F').comp ((𝒦[C](F')).incl.comp Θ)

/-- The images of `α^B_s` and `β_B` graded-commute (vault `hilbert_space_tensor_identities`,
item 3). -/
lemma gradedCommute_alphaB_betaB (s : ℝ) :
    GradedHom.GradedCommute (alphaB k s) (betaB k Θ) :=
  (HilbTensor.gradedCommute_tensorOne_oneTensor C (Hk k) F').comp _ _

/-- For `s > 0`, `α^B_s(g) = g(s⁻¹B) ⊗ 1`. -/
lemma alphaB_apply_of_pos {s : ℝ} (hs : 0 < s) (g : 𝒮) :
    alphaB k s g = HilbTensor.tensorOne C (Hk k) F' (ScalarHilb.toAdjointable (hkGrading k)
      (Oscillator.oscCalcScaled k (show C₀(ℝ, ℂ) from g) s)) := by
  rw [GradedHom.comp_apply, oscHom_of_pos k hs]

/-- `β_B(g) = 1 ⊗̂ Θ(g)`. -/
lemma betaB_apply (g : 𝒮) :
    betaB k Θ g = HilbTensor.oneTensor C (Hk k) F' (Θ g : 𝓛[C](F')) := rfl

/-- `η_s = α^B_s ⋆ β_B`, as a graded ⋆-homomorphism into `𝓛_C(ℋ_k ⊗ F')`. -/
def etaL (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[C](Hk k ⊗ᴴ[C] F') :=
  gradedSum (alphaB k s) (betaB k Θ) (gradedCommute_alphaB_betaB k Θ s)

/-- `η_s` has compact values (vault `graded_sum_properties`, item 5, and
`hilbert_space_tensor_identities`, item 3). -/
theorem etaL_mem_compacts (s : ℝ) (f : 𝒮) : etaL k Θ s f ∈ 𝒦[C](Hk k ⊗ᴴ[C] F') :=
  gradedSum_mem _ _ _ (𝒦[C](Hk k ⊗ᴴ[C] F')).toNonUnitalStarSubalgebra
    (ClosedStarIdeal.isClosed _)
    (fun a b => HilbTensor.tensorOne_mul_oneTensor_mem_compacts C (oscHom_mem_compacts k s a)
      (Θ b).2) f

/-- `η_s = α^B_s ⋆ β_B`, as a graded ⋆-homomorphism into `𝒦_C(ℋ_k ⊗ F')`. -/
def eta (s : ℝ) : 𝒮 →⋆ᵍ 𝒦[C](Hk k ⊗ᴴ[C] F') :=
  (𝒦[C](Hk k ⊗ᴴ[C] F')).codRestrict (etaL k Θ s) (etaL_mem_compacts k Θ s)

@[simp] lemma coe_eta_apply (s : ℝ) (f : 𝒮) :
    ((eta k Θ s f : 𝒦[C](Hk k ⊗ᴴ[C] F')) : 𝓛[C](Hk k ⊗ᴴ[C] F')) = etaL k Θ s f := rfl

/-- The cycle `(ℋ_k ⊗ F', α^B_s ⋆ β_B)` over `C`. -/
abbrev oscCycle (s : ℝ) : KTheory.Cycle C := ⟨GHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ s⟩

/-- Vault `dirac_bott_identity_proof`, Step 2: `s ↦ η_s(f)` is norm-continuous on `[0, ∞)`
(vault `graded_sum_properties`, item 6). -/
theorem continuousOn_etaL (f : 𝒮) : ContinuousOn (fun s => etaL k Θ s f) (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_gradedSum_family (fun s : Set.Ici (0 : ℝ) => alphaB k s) (fun _ => betaB k Θ)
    (fun s => gradedCommute_alphaB_betaB k Θ s)
    (fun a _ => ((InteriorTensor.continuous_tensorOneHom (scalarHom C F')).comp
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn_oscHom k a))).mul continuous_const) f

/-- Step 2: `s ↦ η_s(f)` is norm-continuous on `(0, ∞)`. -/
theorem continuousOn_etaL_Ioi (f : 𝒮) : ContinuousOn (fun s => etaL k Θ s f) (Set.Ioi 0) :=
  (continuousOn_etaL k Θ f).mono Set.Ioi_subset_Ici_self

/-- Step 2: `η_s(f) → η_0(f)` as `s ↓ 0`. -/
theorem tendsto_etaL_zero (f : 𝒮) :
    Tendsto (fun s => etaL k Θ s f) (𝓝[>] 0) (𝓝 (etaL k Θ 0 f)) :=
  ((continuousOn_etaL k Θ f) 0 (Set.mem_Ici.2 le_rfl)).mono Set.Ioi_subset_Ici_self

/-- Step 2 (vault `graded_sum_with_a_projection`): `η_0(f) = (P₀ ⊗ 1)(1 ⊗̂ Θ(f))`. -/
theorem etaL_zero (f : 𝒮) :
    etaL k Θ 0 f = HilbTensor.tensorOne C (Hk k) F' (projZero k) *
      HilbTensor.oneTensor C (Hk k) F' (Θ f : 𝓛[C](F')) := by
  set P := HilbTensor.tensorOne C (Hk k) F' (projZero k)
  have hPs : star P = P := by rw [← map_star, star_projZero]
  have hPP : P * P = P := by rw [← map_mul, projZero_mul_self]
  have hPe : IsEven P := (isEven_projZero k).map _
  have hψP : ∀ f, P * betaB k Θ f = betaB k Θ f * P := fun f =>
    ((HilbTensor.gradedCommute_tensorOne_oneTensor C (Hk k) F').even_left _ _
      (isEven_projZero k)).symm
  have hα : alphaB k 0 = projHom P hPs hPP hPe := GradedHom.ext fun g => by
    change HilbTensor.tensorOne C (Hk k) F' (oscHom k 0 g) = g 0 • P
    rw [oscHom_of_nonpos k le_rfl, map_smul]
  rw [etaL, gradedSum_congr _ (gradedCommute_projHom hPs hPP hPe hψP) hα rfl,
    gradedSum_projHom hPs hPP hPe hψP f]
  rfl

/-- The homotopy `r ↦ η_{r s}`, `r ∈ [0, 1]`, for `s ≥ 0`. -/
def etaFamily {s : ℝ} (hs : 0 ≤ s) : HomFamily 𝒮 C (Hk k ⊗ᴴ[C] F') where
  toFun r := eta k Θ ((r : ℝ) * s)
  continuous_apply f := (continuousOn_etaL k Θ f).comp_continuous
    (continuous_subtype_val.mul continuous_const) fun r => mul_nonneg r.2.1 hs

lemma etaFamily_toFun {s : ℝ} (hs : 0 ≤ s) (r : unitInterval) :
    (etaFamily k Θ hs).toFun r = eta k Θ ((r : ℝ) * s) := rfl

/-- Step 2 (vault `homotopy_gives_concordance`): `(ℋ_k ⊗ F', η_s) ∼ (ℋ_k ⊗ F', η_0)` for
`s ≥ 0`. -/
theorem oscCycle_equiv_zero {s : ℝ} (hs : 0 ≤ s) :
    KTheory.Cycle.Equiv (oscCycle k Θ s) (oscCycle k Θ 0) := by
  have h := KTheory.Cycle.Equiv.of_homFamily (H := GHilb.of (A := C) (Hk k ⊗ᴴ[C] F'))
    (etaFamily k Θ hs)
  simp only [etaFamily_toFun, Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, one_mul] at h
  exact h.symm

end Eta

/-! ### Step 3: identification of `η_0` -/

section Identification

/-- The normalized Gaussian `γ_k ∈ ℋ_k`. -/
abbrev gaussHk (k : ℕ) : Hk k := Oscillator.gaussH k

/-- `‖γ_k‖ = 1`. -/
lemma hinner_gaussHk (k : ℕ) : ⟪gaussHk k, gaussHk k⟫_[ℂ] = 1 := by
  rw [ScalarHilb.hinner_eq_inner]
  have h : ‖Oscillator.hermiteVecLp k (0, ∅)‖ = 1 := Oscillator.orthonormal_hermiteVecLp.1 _
  change inner ℂ (Oscillator.hermiteVecLp k (0, ∅)) (Oscillator.hermiteVecLp k (0, ∅)) = 1
  rw [inner_self_eq_norm_sq_to_K, h]
  simp

/-- `γ_k` is even. -/
lemma gradingOp_gaussHk (k : ℕ) : gradingOp (A := ℂ) (gaussHk k) = gaussHk k := by
  rw [ScalarHilb.gradingOp_eq]
  change (hkGrading k).toCLM (Oscillator.gaussH k) = Oscillator.gaussH k
  rw [hkGrading_toCLM, Oscillator.gaussH, Oscillator.gradingH_toLp]
  congr 1
  ext y
  rw [Oscillator.gradingS, Oscillator.constOp_apply, Oscillator.gaussVec,
    Oscillator.hermiteVec_apply, map_smul, Exterior.grading_basisVec]
  simp

/-- `P₀ = θ_{γ_k, γ_k}`. -/
lemma projZero_eq_θ (k : ℕ) : projZero k = θ ℂ (gaussHk k <• (1 : ℂ)) (gaussHk k) :=
  Adjointable.ext fun z => by
    rw [θ_apply, ScalarHilb.smul_op_def, ScalarHilb.smul_op_def, one_smul,
      ScalarHilb.hinner_eq_inner]
    exact Oscillator.P_zero_apply z

variable {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
  (k : ℕ) (F' : GHilb C)

/-- The even isometry `j : F' → ℋ_k ⊗ F'`, `x ↦ γ_k ⊗ x`. -/
def gaussIsometry : EvenIsometry C F' (Hk k ⊗ᴴ[C] F') where
  toLinearMap := InteriorTensor.tmulₗ (scalarHom C F') (gaussHk k)
  map_smul_op' e a := (InteriorTensor.tmul_smul_op _ _ _ _).symm
  hinner_map' e e' := by
    change ⟪InteriorTensor.tmul (scalarHom C F') (gaussHk k) e,
      InteriorTensor.tmul (scalarHom C F') (gaussHk k) e'⟫_[C] = ⟪e, e'⟫_[C]
    rw [InteriorTensor.hinner_tmul, hinner_gaussHk, scalarHom_apply_apply, one_smul]
  map_gradingOp' e := by
    change InteriorTensor.tmul (scalarHom C F') (gaussHk k) (gradingOp (A := C) e) =
      gradingOp (A := C) (InteriorTensor.tmul (scalarHom C F') (gaussHk k) e)
    rw [InteriorTensor.gradingOp_tmul, gradingOp_gaussHk]

lemma gaussIsometry_apply (e : F') :
    gaussIsometry k F' e = HilbTensor.tmul C (gaussHk k) e := rfl

/-- `(P₀ ⊗ 1)(γ_k ⊗ x) = γ_k ⊗ x`. -/
lemma tensorOne_projZero_gaussIsometry (e : F') :
    HilbTensor.tensorOne C (Hk k) F' (projZero k) (gaussIsometry k F' e) =
      gaussIsometry k F' e := by
  rw [gaussIsometry_apply, HilbTensor.tensorOne_tmul]
  congr 1
  exact Oscillator.P_eq_self Oscillator.gaussH_mem

/-- `(1 ⊗̂ T)(γ_k ⊗ x) = γ_k ⊗ T x` (`γ_k` is even). -/
lemma oneTensor_gaussIsometry (T : 𝓛[C](F')) (e : F') :
    HilbTensor.oneTensor C (Hk k) F' T (gaussIsometry k F' e) = gaussIsometry k F' (T e) :=
  HilbTensor.oneTensor_tmul_of_even C T (gradingOp_gaussHk k) e

/-- The range of `P₀ ⊗ 1` lies in `γ_k ⊗ F'`. -/
lemma tensorOne_projZero_mem_range (w : Hk k ⊗ᴴ[C] F') :
    HilbTensor.tensorOne C (Hk k) F' (projZero k) w ∈ Set.range (gaussIsometry k F') := by
  refine ⟨scalarHom C F' 1 ((InteriorTensor.creation (scalarHom C F') (gaussHk k)).adjoint w),
    ?_⟩
  rw [projZero_eq_θ]
  exact (congrArg (fun L : 𝓛[C](Hk k ⊗ᴴ[C] F') => L w)
    (InteriorTensor.tensorOne_θ_smul_op (scalarHom C F') (gaussHk k) (gaussHk k) 1)).symm

/-- `(P₀ ⊗ 1)(1 ⊗̂ T)` is the transport `j T j⋆` of `T` along `j : x ↦ γ_k ⊗ x`. -/
lemma isEmb_gaussIsometry (T : 𝓛[C](F')) :
    EvenIsometry.IsEmb (gaussIsometry k F') T
      (HilbTensor.tensorOne C (Hk k) F' (projZero k) * HilbTensor.oneTensor C (Hk k) F' T) := by
  have hstar : star (HilbTensor.tensorOne C (Hk k) F' (projZero k) *
      HilbTensor.oneTensor C (Hk k) F' T) =
      HilbTensor.oneTensor C (Hk k) F' (star T) *
        HilbTensor.tensorOne C (Hk k) F' (projZero k) := by
    rw [star_mul, ← map_star, ← map_star, star_projZero]
  refine ⟨fun e => ?_, fun e => ?_, fun y => ?_, fun y => ?_⟩
  · rw [Adjointable.mul_apply, oneTensor_gaussIsometry, tensorOne_projZero_gaussIsometry]
  · rw [← Adjointable.star_apply, hstar, Adjointable.mul_apply, tensorOne_projZero_gaussIsometry,
      oneTensor_gaussIsometry, Adjointable.star_apply]
  · exact tensorOne_projZero_mem_range k F' _
  · rw [← Adjointable.star_apply, hstar, Adjointable.mul_apply]
    obtain ⟨z, hz⟩ := tensorOne_projZero_mem_range k F' y
    rw [← hz, oneTensor_gaussIsometry]
    exact ⟨_, rfl⟩

variable {F'} (Θ : 𝒮 →⋆ᵍ 𝒦[C](F'))

/-- Step 3: `η_0 = j_* ∘ Θ`, i.e. `j Θ(f) j⋆ = (P₀ ⊗ 1)(1 ⊗̂ Θ(f)) = η_0(f)`. -/
theorem eta_zero_eq_embCompacts : eta k Θ 0 = (gaussIsometry k F').embCompacts.comp Θ :=
  GradedHom.ext fun f => Subtype.ext <| by
    change etaL k Θ 0 f = ((gaussIsometry k F').embCompacts (Θ f) : 𝓛[C](Hk k ⊗ᴴ[C] F'))
    rw [etaL_zero]
    exact (EvenIsometry.embCompacts_eq_of_isEmb (isEmb_gaussIsometry k F' _)).symm

/-- Step 3: `[ℋ_k ⊗ F', η_0] = [F', Θ]`. -/
theorem K_mk_oscCycle_zero : K.mk (oscCycle k Θ 0) = K.mk ⟨F', Θ⟩ := by
  change K.mk ⟨GHilb.of (A := C) (Hk k ⊗ᴴ[C] F'), eta k Θ 0⟩ = _
  rw [eta_zero_eq_embCompacts]
  exact K.mk_embCompacts (G' := GHilb.of (A := C) (Hk k ⊗ᴴ[C] F')) (gaussIsometry k F') Θ

/-- **Collapse** (vault `dirac_bott_identity_proof`, Steps 2–3): for every `s ≥ 0`,
`[ℋ_k ⊗ F', α^B_s ⋆ β_B] = [F', Θ]` in `K(C)`. -/
theorem K_mk_oscCycle {s : ℝ} (hs : 0 ≤ s) : K.mk (oscCycle k Θ s) = K.mk ⟨F', Θ⟩ :=
  (K.mk_eq_mk.2 (oscCycle_equiv_zero k Θ hs)).trans (K_mk_oscCycle_zero k Θ)

/-- **Collapse**, `s = 1` (vault `dirac_bott_identity_proof`, Steps 2–3):
`[ℋ_k ⊗ F', α^B_1 ⋆ β_B] = [F', Θ]` in `K(C)`. -/
theorem K_mk_oscCycle_one :
    K.mk (⟨GHilb.of (Hk k ⊗ᴴ[C] F'), eta k Θ 1⟩ : KTheory.Cycle C) = K.mk ⟨F', Θ⟩ :=
  K_mk_oscCycle k Θ zero_le_one

end Identification

/-! The statements apply verbatim with the carrier written `GHilb.L2Exterior k`. -/

example (k : ℕ) (s : ℝ) : 𝒮 →⋆ᵍ 𝓛[ℂ](GHilb.L2Exterior k) := oscHom k s

example {C : Type u} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C]
    (k : ℕ) {F' : GHilb C} (Θ : 𝒮 →⋆ᵍ 𝒦[C](F')) :
    K.mk (⟨GHilb.of (GHilb.L2Exterior k ⊗ᴴ[C] F'), eta k Θ 1⟩ : KTheory.Cycle C) =
      K.mk ⟨F', Θ⟩ :=
  K_mk_oscCycle_one k Θ

end IndexTheory.Bott
