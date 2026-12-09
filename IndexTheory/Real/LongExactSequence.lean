/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.KernelLifting
public import IndexTheory.KTheory.LongExactSequence

@[expose] public section

/-!
# The exact sequences of `KR`

Vault: `statements/mapping_cone_exactness.md`, `statements/mapping_cone_excision.md`,
`statements/mapping_cone_puppe_sequence.md`, `statements/long_exact_sequence_of_k_theory.md`
(Real versions).

The diagram chases are the plain ones (`KTheory/ExactChase.lean`), applied to `KR`; the inputs
are functoriality, homotopy invariance for Real homotopies, half-exactness (`KR.half_exact`),
`KR.map_zero` and `KR = 0` on Real-contractible algebras. What is proved here is the Realness
of the algebras and homomorphisms involved (mapping cones, mapping cylinders, the excision
maps) and of the two homotopies (`Cylinder.retractionHomotopy`, `MappingCone.puppeHomotopy`).

* `KR`-versions of `exact_map_p_map`, `exact_map_j_map_p`, `bijective_map_kernelInclusion`,
  `exact_map_suspension_map_j`.
* `HigherKR n A = KR(SⁿA)`, the connecting maps `RShortExact.δ` and the long exact sequence
  (`KR_exact₁`, `KR_exact₂`, `KR_exact₃`, `δ_naturality`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory Conj

universe u

variable {J A B J' A' B' : Type u}
  [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J] [Grading J] [RealStructure J]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B] [RealStructure B]
  [NonUnitalCStarAlgebra J'] [PartialOrder J'] [StarOrderedRing J'] [Grading J']
  [RealStructure J']
  [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A'] [Grading A']
  [RealStructure A']
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B'] [Grading B']
  [RealStructure B']

/-! ### Real mapping cones and cylinders -/

section Algebra

variable (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom]

instance realInvariant_mappingCone : (mappingConeSubalgebra ψ).RealInvariant :=
  realInvariant_equalizer _ _

instance isRealHom_mappingCone_p : (MappingCone.p ψ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_mappingCone_toCone : (MappingCone.toCone ψ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_mappingCone_j : (MappingCone.j ψ).IsRealHom :=
  ⟨fun _ => MappingCone.ext realConj_zero.symm rfl⟩

instance isRealHom_kernelInclusion (ι : J →⋆ᵍ A) [hι : ι.IsRealHom] (h : ψ.comp ι = 0) :
    (MappingCone.kernelInclusion ι ψ h).IsRealHom :=
  ⟨fun x => MappingCone.ext (hι.out x) (realConj_zero (A := Cone B)).symm⟩

instance isRealHom_mappingCone_map {ψ' : A' →⋆ᵍ B'} [ψ'.IsRealHom] (α : A →⋆ᵍ A')
    (β : B →⋆ᵍ B') [hα : α.IsRealHom] [hβ : β.IsRealHom] (h : β.comp ψ = ψ'.comp α) :
    (MappingCone.map α β h).IsRealHom :=
  ⟨fun _ => MappingCone.ext (hα.out _) ((isRealHom_coneMap β).out _)⟩

instance realInvariant_cylinder : (cylinderSubalgebra ψ).RealInvariant :=
  realInvariant_equalizer _ _

instance isRealHom_intervalConst : (IntervalAlgebra.const (B := B)).IsRealHom :=
  ⟨fun _ => rfl⟩

instance isRealHom_cylinder_r : (Cylinder.r ψ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_cylinder_q : (Cylinder.q ψ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_cylinder_i : (Cylinder.i ψ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_cylinder_c : (Cylinder.c ψ).IsRealHom :=
  ⟨fun a => Cylinder.ext rfl (ContinuousMap.ext fun _ => hψ.out a)⟩

lemma isReal_retractionHomotopy : (Cylinder.retractionHomotopy ψ).IsReal := fun _ _ => rfl

instance isRealHom_comapCone (γ : C(unitInterval, unitInterval)) (hγ : γ 1 = 0 ∨ γ 1 = 1) :
    (Suspension.comapCone (A := A) γ hγ).IsRealHom := ⟨fun _ => rfl⟩

instance isRealHom_flip : (Suspension.flip A).IsRealHom := ⟨fun _ => rfl⟩

lemma isReal_puppeHomotopy : (MappingCone.puppeHomotopy ψ).IsReal := fun _ _ =>
  MappingCone.ext (MappingCone.ext rfl (Cone.ext fun _ => hψ.out _)) rfl

end Algebra

section ShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [hι : ι.IsRealHom] [hπ : π.IsRealHom]

instance isRealHom_shortExact_kernelInclusion (h : ShortExact ι π) :
    h.kernelInclusion.IsRealHom :=
  isRealHom_kernelInclusion π ι h.comp_eq_zero

instance isRealHom_excisionSigma (h : ShortExact ι π) : h.excisionSigma.IsRealHom :=
  ⟨fun _ => rfl⟩

instance isRealHom_excisionK (h : ShortExact ι π) : h.excisionK.IsRealHom :=
  ⟨fun _ => MappingCone.ext rfl
    (Cone.ext fun _ => (isRealHom_shortExact_kernelInclusion h).out _)⟩

/-- `e : J → C_π`, as a Real homomorphism. -/
abbrev _root_.IndexTheory.KTheory.ShortExact.rkernelInclusion (h : ShortExact ι π) :
    J →⋆ᵍʳ MappingCone π :=
  .of h.kernelInclusion

end ShortExact

/-! ### Bundled Real homomorphisms of mapping cones and cylinders -/

section Bundled

variable (ψ : A →⋆ᵍʳ B)

/-- `p : C_ψ → A`, as a Real homomorphism. -/
abbrev MappingCone.rp : MappingCone ψ.toGradedHom →⋆ᵍʳ A := .of (MappingCone.p _)

/-- `j : SB → C_ψ`, as a Real homomorphism. -/
abbrev MappingCone.rj : Suspension B →⋆ᵍʳ MappingCone ψ.toGradedHom := .of (MappingCone.j _)

/-- `i : C_ψ → Z_ψ`, as a Real homomorphism. -/
abbrev Cylinder.ri : MappingCone ψ.toGradedHom →⋆ᵍʳ Cylinder ψ.toGradedHom := .of (Cylinder.i _)

/-- `q : Z_ψ → B`, as a Real homomorphism. -/
abbrev Cylinder.rq : Cylinder ψ.toGradedHom →⋆ᵍʳ B := .of (Cylinder.q _)

/-- `r : Z_ψ → A`, as a Real homomorphism. -/
abbrev Cylinder.rr : Cylinder ψ.toGradedHom →⋆ᵍʳ A := .of (Cylinder.r _)

/-- `c : A → Z_ψ`, as a Real homomorphism. -/
abbrev Cylinder.rc : A →⋆ᵍʳ Cylinder ψ.toGradedHom := .of (Cylinder.c _)

end Bundled

/-! ### The exact sequences of a mapping cone -/

namespace KR

lemma map_id_apply (x : KR A) : map (RGradedHom.id A) x = x := by rw [map_id]; rfl

/-- Half-exactness for Real `ι`, `π` given through `IsRealHom` instances. -/
theorem half_exact_of {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [ι.IsRealHom] [π.IsRealHom]
    (h : ShortExact ι π) : Function.Exact (map (.of ι)) (map (.of π)) :=
  half_exact (ι := .of ι) (π := .of π) h

/-- `KR(C_ψ) → KR(A) → KR(B)` is exact at `KR(A)`. -/
theorem exact_map_p_map (ψ : A →⋆ᵍʳ B) :
    Function.Exact (map (MappingCone.rp ψ)) (map ψ) :=
  Chase.exact_of_cylinder (map (MappingCone.rp ψ)) (map ψ) (map (Cylinder.ri ψ))
    (map (Cylinder.rq ψ)) (map (Cylinder.rr ψ)) (map (Cylinder.rc ψ))
    (fun z => by
      rw [← map_comp_apply, map_eq_of_realHomotopic (ψ₀ := (Cylinder.rc ψ).comp (Cylinder.rr ψ))
        (ψ₁ := RGradedHom.id _)
        ⟨Cylinder.retractionHomotopy ψ.toGradedHom, isReal_retractionHomotopy ψ.toGradedHom⟩,
        map_id_apply])
    (map_comp_map_of_comp_eq_id (Cylinder.r_comp_c ψ.toGradedHom))
    (fun z => map_comp_apply (Cylinder.rr ψ) (Cylinder.ri ψ) z)
    (fun y => map_comp_apply (Cylinder.rq ψ) (Cylinder.rc ψ) y)
    (half_exact_of (Cylinder.shortExact_i_q ψ.toGradedHom))

/-- `KR(SB) → KR(C_ψ) → KR(A)` is exact at `KR(C_ψ)`. -/
theorem exact_map_j_map_p (ψ : A →⋆ᵍʳ B) :
    Function.Exact (map (MappingCone.rj ψ)) (map (MappingCone.rp ψ)) :=
  half_exact_of (MappingCone.shortExact_j_p ψ.toGradedHom)

/-- Excision: `e_* : KR(J) → KR(C_π)` is bijective. -/
theorem bijective_map_kernelInclusion {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [ι.IsRealHom]
    [π.IsRealHom] (h : ShortExact ι π) : Function.Bijective (map h.rkernelInclusion) :=
  Chase.bijective_of_excision (map h.rkernelInclusion) (map (MappingCone.rp h.rkernelInclusion))
    (exact_map_p_map h.rkernelInclusion) (map (.of h.excisionSigma))
    (fun _ => eq_zero_of_realContractible Cone.realContractible.suspension _)
    (map (.of h.excisionK)) (half_exact_of h.shortExact_excision)
    (eq_zero_of_realContractible Cone.realContractible)
    (map (.of (MappingCone.toCone π))) (half_exact_of h.shortExact_kernelInclusion_toCone)
    (fun _ => eq_zero_of_realContractible Cone.realContractible _)

/-- `KR(SA) → KR(SB) → KR(C_ψ)` is exact at `KR(SB)`. -/
theorem exact_map_suspension_map_j (ψ : A →⋆ᵍʳ B) :
    Function.Exact (map (.of (Suspension.map ψ.toGradedHom))) (map (MappingCone.rj ψ)) :=
  Chase.exact_of_puppe (map (.of (Suspension.map ψ.toGradedHom))) (map (MappingCone.rj ψ))
    (map (MappingCone.shortExact_j_p ψ.toGradedHom).rkernelInclusion)
    (bijective_map_kernelInclusion (MappingCone.shortExact_j_p ψ.toGradedHom)).1
    (map (MappingCone.rj (MappingCone.rp ψ))) (map (MappingCone.rp (MappingCone.rp ψ)))
    (exact_map_j_map_p (MappingCone.rp ψ))
    (fun y => by rw [← map_comp_apply]; rfl)
    (map (.of (Suspension.flip A)))
    (fun w => by
      rw [map_eq_of_realHomotopic
          (ψ₁ := ((MappingCone.shortExact_j_p ψ.toGradedHom).rkernelInclusion.comp
            ((RGradedHom.of (Suspension.map ψ.toGradedHom)).comp
              (RGradedHom.of (Suspension.flip A)))))
          ⟨MappingCone.puppeHomotopy ψ.toGradedHom, isReal_puppeHomotopy ψ.toGradedHom⟩,
        map_comp_apply, map_comp_apply])
    (map_comp_map_of_comp_eq_id (Suspension.flip_comp_flip (A := A)))

end KR

/-! ### The connecting map and the long exact sequence -/

namespace RShortExact

variable {ι : J →⋆ᵍ A} {π : A →⋆ᵍ B} [ι.IsRealHom] [π.IsRealHom]
  {ι' : J' →⋆ᵍ A'} {π' : A' →⋆ᵍ B'} [ι'.IsRealHom] [π'.IsRealHom]

/-- `e_* : KR(J) ≃ KR(C_π)`. -/
def excisionEquiv (h : ShortExact ι π) : KR J ≃+ KR (MappingCone π) :=
  AddEquiv.ofBijective (KR.map h.rkernelInclusion) (KR.bijective_map_kernelInclusion h)

/-- The **connecting map** `∂ = (e_*)⁻¹ ∘ (j_π)_* : KR(SB) → KR(J)`. -/
def connecting (h : ShortExact ι π) : KR (Suspension B) →+ KR J :=
  (excisionEquiv h).symm.toAddMonoidHom.comp (KR.map (.of (MappingCone.j π)))

theorem exact_map_connecting (h : ShortExact ι π) :
    Function.Exact (KR.map (.of (Suspension.map π))) (connecting h) :=
  Chase.exact_comp_symm _ _ (excisionEquiv h) (KR.exact_map_suspension_map_j (.of π))

theorem exact_connecting_map (h : ShortExact ι π) :
    Function.Exact (connecting h) (KR.map (.of ι)) :=
  Chase.exact_symm_comp _ _ (excisionEquiv h) _ (KR.exact_map_j_map_p (.of π)) fun x => by
    change _ = KR.map (MappingCone.rp (.of π)) (KR.map h.rkernelInclusion x)
    rw [← KR.map_comp_apply]; rfl

theorem connecting_naturality (h : ShortExact ι π) (h' : ShortExact ι' π')
    (αJ : J →⋆ᵍ J') (αA : A →⋆ᵍ A') (αB : B →⋆ᵍ B') [αJ.IsRealHom] [αA.IsRealHom]
    [αB.IsRealHom] (hι : αA.comp ι = ι'.comp αJ) (hπ : αB.comp π = π'.comp αA) :
    (KR.map (.of αJ)).comp (connecting h) =
      (connecting h').comp (KR.map (.of (Suspension.map αB))) := by
  have he : (MappingCone.map αA αB hπ).comp h.kernelInclusion = h'.kernelInclusion.comp αJ :=
    MappingCone.map_comp_kernelInclusion αA αB hπ h.comp_eq_zero h'.comp_eq_zero αJ hι
  exact Chase.naturality_symm_comp _ _ _ _ _ (KR.map (.of (MappingCone.map αA αB hπ))) _
    (fun x => by
      change KR.map h'.rkernelInclusion (KR.map (.of αJ) x) =
        KR.map (.of (MappingCone.map αA αB hπ)) (KR.map h.rkernelInclusion x)
      rw [← KR.map_comp_apply, ← KR.map_comp_apply,
        KR.map_congr (ψ := (RGradedHom.of (MappingCone.map αA αB hπ)).comp h.rkernelInclusion)
          (ψ' := h'.rkernelInclusion.comp (.of αJ)) he])
    (fun y => by
      rw [← KR.map_comp_apply, ← KR.map_comp_apply,
        KR.map_congr (ψ := (RGradedHom.of (MappingCone.map αA αB hπ)).comp
            (.of (MappingCone.j π)))
          (ψ' := (RGradedHom.of (MappingCone.j π')).comp (.of (Suspension.map αB)))
          (MappingCone.map_comp_j αA αB hπ)])

end RShortExact

/-- The **`n`-th Real K-group** `KR_n(A) = KR(SⁿA)`. -/
abbrev HigherKR (n : ℕ) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Grading A] [RealStructure A] : Type (u + 1) :=
  KR (Suspension.iter A n)

/-- `ψ_* = (Sⁿψ)_* : KR_n(A) → KR_n(B)`. -/
def HigherKR.map (n : ℕ) (ψ : A →⋆ᵍʳ B) : HigherKR n A →+ HigherKR n B :=
  KR.map (.of (Suspension.iterMap ψ.toGradedHom n))

namespace RShortExact

variable {ι : J →⋆ᵍʳ A} {π : A →⋆ᵍʳ B} {ι' : J' →⋆ᵍʳ A'} {π' : A' →⋆ᵍʳ B'}

/-- The connecting map in degree `n`, `∂_n : KR_{n+1}(B) → KR_n(J)`. -/
def δ (h : ShortExact ι.toGradedHom π.toGradedHom) (n : ℕ) : HigherKR (n + 1) B →+ HigherKR n J :=
  connecting (h.iterSuspension n)

theorem KR_exact₁ (h : ShortExact ι.toGradedHom π.toGradedHom) (n : ℕ) :
    Function.Exact (δ h n) (HigherKR.map n ι) :=
  exact_connecting_map (h.iterSuspension n)

theorem KR_exact₂ (h : ShortExact ι.toGradedHom π.toGradedHom) (n : ℕ) :
    Function.Exact (HigherKR.map n ι) (HigherKR.map n π) :=
  KR.half_exact_of (h.iterSuspension n)

theorem KR_exact₃ (h : ShortExact ι.toGradedHom π.toGradedHom) (n : ℕ) :
    Function.Exact (HigherKR.map (n + 1) π) (δ h n) :=
  exact_map_connecting (h.iterSuspension n)

/-- **The long exact sequence of `KR`** (vault `long_exact_sequence_of_k_theory`, Real version):
for a short exact sequence `0 → J → A → B → 0` of Real graded C⋆-algebras (with Real maps), the
sequence `⋯ → KR_{n+1}(A) → KR_{n+1}(B) --∂_n--> KR_n(J) → KR_n(A) → KR_n(B) → ⋯` is exact at
every term except `KR_0(B)`. -/
theorem long_exact_sequence (h : ShortExact ι.toGradedHom π.toGradedHom) (n : ℕ) :
    Function.Exact (HigherKR.map (n + 1) π) (δ h n) ∧
      Function.Exact (δ h n) (HigherKR.map n ι) ∧
      Function.Exact (HigherKR.map n ι) (HigherKR.map n π) :=
  ⟨KR_exact₃ h n, KR_exact₁ h n, KR_exact₂ h n⟩

/-- Naturality of `∂_n`. -/
theorem δ_naturality (h : ShortExact ι.toGradedHom π.toGradedHom)
    (h' : ShortExact ι'.toGradedHom π'.toGradedHom) (αJ : J →⋆ᵍʳ J') (αA : A →⋆ᵍʳ A')
    (αB : B →⋆ᵍʳ B') (hι : αA.comp ι = ι'.comp αJ) (hπ : αB.comp π = π'.comp αA) (n : ℕ) :
    (HigherKR.map n αJ).comp (δ h n) = (δ h' n).comp (HigherKR.map (n + 1) αB) :=
  connecting_naturality (h.iterSuspension n) (h'.iterSuspension n)
    (Suspension.iterMap αJ.toGradedHom n) (Suspension.iterMap αA.toGradedHom n)
    (Suspension.iterMap αB.toGradedHom n)
    (by rw [← Suspension.iterMap_comp, ← Suspension.iterMap_comp]
        exact congrArg (Suspension.iterMap · n) (congrArg RGradedHom.toGradedHom hι))
    (by rw [← Suspension.iterMap_comp, ← Suspension.iterMap_comp]
        exact congrArg (Suspension.iterMap · n) (congrArg RGradedHom.toGradedHom hπ))

end RShortExact

end IndexTheory.Real
