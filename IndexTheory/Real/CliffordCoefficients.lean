/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.CliffordFamilies
public import IndexTheory.Real.Functoriality
public import IndexTheory.Bott.CliffordFamilyNaturality

@[expose] public section

/-!
# Real Clifford coefficient algebras and the orthogonal action on `KR`

Vault: `definitions/clifford_coefficient_homomorphisms.md`,
`statements/clifford_coefficient_homomorphisms_properties.md`,
`statements/clifford_orthogonal_action_properties.md` (Real versions).

* On `𝒞_m ⊗̂ A = C₀(ℝᵐ, D_{m,A})`: `ρ_g` (`cliffFunMap`, `cliffCoeffAlgRho`), `ε_A`
  (`cliffPointHom`) and `id ⊗ ψ` (`cliffCoeffAlgHom`) are Real.
* `KR_map_mk_twisted`: `ϑ_*[E, Φ] = [E', τ_* ∘ Φ]` for a Real twisted isometry `τ`.
* `KR_map_rcliffFamilyClass`: Real version of `K_map_cliffFamilyClass` (the hom-level identity is
  the plain one).
* `rcliffKRho g = (ρ_g)_*` on `KR(𝒞_m ⊗̂ A)` with `rcliffKRho_rcliffFamilyClass`.
-/

open scoped ZeroAtInfty ComplexOrder RightActions

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace IndexTheory.Real

open HilbertModules KTheory Conj IndexTheory.Bott
open Analysis.Exterior (V)

/-! ### Function-level maps -/

section FunctionLevel

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
  [CompleteSpace F] [GradedHilbertModule A F] [RealHilbertModule A F]
variable {n n' : ℕ} {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

lemma isReal_cliffRhoGen (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') : (cliffRhoGen A F h g).IsReal := by
  subst h; exact isReal_cliffRho g

lemma isReal_cliffFunMap (e : X' ≃ₜ X) (h : n = n') (g : V n ≃ₗᵢ[ℝ] V n') :
    (cliffFunMap A F e h g).IsReal :=
  (isReal_C0map (isReal_cliffRhoGen A F h g)).comp (isReal_C0pullbackHomeomorph e)

/-- `ρ_g` on `𝒞_m ⊗̂ A`, as a Real homomorphism. -/
def rcliffCoeffAlgRho {m : ℕ} (g : V m ≃ₗᵢ[ℝ] V m) :
    cliffCoeffAlg A m →⋆ᵍʳ cliffCoeffAlg A m :=
  ⟨cliffCoeffAlgRho A g, isReal_cliffFunMap A A _ rfl g⟩

lemma isReal_cliffPointHom : (cliffPointHom A).IsReal := isReal_C0const.comp (isReal_pointHom A)

/-- `ε_A : A → 𝒞_0 ⊗̂ A`, as a Real homomorphism. -/
def rcliffPointHom : A →⋆ᵍʳ cliffCoeffAlg A 0 := ⟨cliffPointHom A, isReal_cliffPointHom A⟩

variable {A} {A' : Type u} [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A'] (ψ : A →⋆ᵍ A') [ψ.IsRealHom]

lemma isReal_cliffCoeffFunHom (X : Type*) [TopologicalSpace X] (m : ℕ) :
    (cliffCoeffFunHom ψ X m).IsReal :=
  isReal_C0map (isReal_cliffCoeffHom ψ m)

/-- `id ⊗̂ ψ : 𝒞_m ⊗̂ A → 𝒞_m ⊗̂ A'` for a Real `ψ`, as a Real homomorphism. -/
def rcliffCoeffAlgHom (ψ : A →⋆ᵍʳ A') (m : ℕ) : cliffCoeffAlg A m →⋆ᵍʳ cliffCoeffAlg A' m :=
  ⟨cliffCoeffAlgHom ψ.toGradedHom m, isReal_cliffCoeffFunHom ψ.toGradedHom (V m) m⟩

end FunctionLevel

/-! ### Pushforwards along Real twisted maps -/

section Twisted

variable {B B' : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Grading B] [RealStructure B] [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [Grading B'] [RealStructure B']
variable {E E' : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E] [GradedHilbertModule B E] [RealHilbertModule B E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [CompleteSpace E'] [GradedHilbertModule B' E'] [RealHilbertModule B' E']

/-- Real version of `K_map_mk_twisted`: `ϑ_*[E, Φ] = [E', τ_* ∘ Φ]`. -/
theorem KR_map_mk_twisted {ϑ : B →⋆ᵍʳ B'} {τ : TwistedIsometry E E' ϑ.toGradedHom}
    (hτ : τ.IsReal) {Φ : 𝒮 →⋆ᵍ 𝒦[B](E)} (hΦ : Φ.IsReal) :
    KR.map ϑ (KR.mk ⟨RGHilb.of E, Φ, hΦ⟩) =
      KR.mk ⟨RGHilb.of E', τ.compacts.comp Φ, (isReal_twistedCompacts hτ).comp hΦ⟩ :=
  KR.mk_eq_mk.2 ((RCycle.EssEmb.refl _).equiv ⟨τ.push, isReal_twistedPush hτ, fun _ => rfl⟩)

end Twisted

/-! ### Classes of Real families under coefficient changes -/

section Naturality

variable {A A' : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Grading A] [RealStructure A] [NonUnitalCStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
  [Grading A'] [RealStructure A']
variable {H : RGHilb ℂ} {m : ℕ}

/-- Real version of `K_map_cliffFamilyClass`. -/
theorem KR_map_rcliffFamilyClass {ψ : A →⋆ᵍ A'}
    (φ : (cliffCoeff A m).Carrier →⋆ᵍ (cliffCoeff A' m).Carrier)
    (τ : TwistedIsometry (ExtH m ⊗ᴴ[A] A) (ExtH m ⊗ᴴ[A'] A') ψ)
    (τ₂ : TwistedIsometry (ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')) ψ)
    (hφ : ∀ d, (cliffCoeff A' m).incl (φ d) = (τ.compacts ⟨(cliffCoeff A m).incl d,
      cliffCoeff_incl_mem_compacts A m d⟩ : 𝓛[A'](ExtH m ⊗ᴴ[A'] A')))
    (hW : ∀ u, τ₂ (HilbTensor.flipUnitary A H (ExtH m) A u) =
      HilbTensor.flipUnitary A' H (ExtH m) A' (τ.tensorLeft H u))
    (ϑ : cliffCoeffAlg A m →⋆ᵍʳ cliffCoeffAlg A' m) (e : V m → V m)
    (hϑ : ∀ b y, ϑ b y = φ (b (e y)))
    (Fam : C₀(V m, (cliffCompacts H.toGHilb A m).Carrier) →⋆ᵍ
      C₀(V m, (cliffCompacts H.toGHilb A' m).Carrier))
    (hFam : ∀ f y, (cliffCompacts H.toGHilb A' m).incl (Fam f y) =
      (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
        𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (f (e y))) : 𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A'))))
    {Θ : CliffFamily H.toGHilb A m} (hΘ : Θ.IsReal) (hFΘ : (Fam.comp Θ).IsReal) :
    KR.map ϑ (rcliffFamilyClass H hΘ) = rcliffFamilyClass H hFΘ := by
  have key : ∀ f, coeffCompacts ϑ.toGradedHom H (cliffBridgeInv H.toGHilb A m (Θ f)) =
      cliffBridgeInv H.toGHilb A' m (Fam (Θ f)) := fun f =>
    (cliffBridge_bijective H.toGHilb A' m).1 (ZeroAtInftyContinuousMap.ext fun y =>
      GradedSubalgebra.ext
      ((cliffBridge_coeffCompacts φ τ τ₂ hφ hW ϑ.toGradedHom e hϑ _ y).trans
        ((congrArg (fun F : C₀(V m, (cliffCompacts H.toGHilb A m).Carrier) =>
          (τ₂.compacts (GradedSubalgebra.infIdealToIdeal (cliffCommutant A (H ⊗ᴴ[A] A) m)
            𝒦[A](ExtH m ⊗ᴴ[A] (H ⊗ᴴ[A] A)) (F (e y))) :
            𝓛[A'](ExtH m ⊗ᴴ[A'] (H ⊗ᴴ[A'] A')))) (cliffBridge_cliffBridgeInv (Θ f))).trans
          ((hFam (Θ f) y).symm.trans
            (congrArg (fun F : C₀(V m, (cliffCompacts H.toGHilb A' m).Carrier) =>
              (cliffCompacts H.toGHilb A' m).incl (F y))
              (cliffBridge_cliffBridgeInv (Fam (Θ f))).symm)))))
  exact (KR_map_mk_twisted (isReal_coeffTwisted ϑ.toGradedHom H)
    ((isReal_cliffBridgeInv H A m).comp hΘ)).trans
    (congrArg KR.mk (RCycle.mk_congr (GradedHom.ext key) _ _))

end Naturality

/-! ### The orthogonal action on `KR(𝒞_m ⊗̂ A)` -/

section Orthogonal

variable (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A] {m : ℕ}

/-- Real `R_g = (ρ_g)_*` on `KR(𝒞_m ⊗̂ A)`. -/
def rcliffKRho (g : V m ≃ₗᵢ[ℝ] V m) : KR (cliffCoeffAlg A m) →+ KR (cliffCoeffAlg A m) :=
  KR.map (rcliffCoeffAlgRho A g)

lemma forget_rcliffKRho (g : V m ≃ₗᵢ[ℝ] V m) (x : KR (cliffCoeffAlg A m)) :
    KR.forget (rcliffKRho A g x) = cliffKRho A g (KR.forget x) := by
  induction x using KR.ind with | h x => rfl

variable {A}

lemma isReal_cliffFamilyRho {H : RGHilb ℂ} (g : V m ≃ₗᵢ[ℝ] V m) {Θ : CliffFamily H.toGHilb A m}
    (hΘ : Θ.IsReal) : (cliffFamilyRho g Θ).IsReal :=
  (isReal_cliffFunMap A (H ⊗ᴴ[A] A) _ rfl g).comp hΘ

/-- Real version of `cliffKRho_cliffFamilyClass`: `R_g[Θ]_m = [ρ_g Θ]_m`. -/
theorem rcliffKRho_rcliffFamilyClass {H : RGHilb ℂ} (g : V m ≃ₗᵢ[ℝ] V m)
    {Θ : CliffFamily H.toGHilb A m} (hΘ : Θ.IsReal) :
    rcliffKRho A g (rcliffFamilyClass H hΘ) =
      rcliffFamilyClass H (isReal_cliffFamilyRho g hΘ) :=
  KR_map_rcliffFamilyClass (ψ := GradedHom.id A) (cliffCoeffRho g)
    (unitaryTwisted (extTensor A A g)) (unitaryTwisted (extTensor A (H ⊗ᴴ[A] A) g))
    (fun d => by rw [unitaryTwisted_compacts, EvenUnitary.embCompacts_toIsometry]; rfl)
    (flip_extTensor g) (rcliffCoeffAlgRho A g) g.symm (fun _ _ => rfl)
    (cliffRhoFun A (H ⊗ᴴ[A] A) g)
    (fun f y => (congrArg (cliffCompacts H.toGHilb A m).incl (cliffRhoFun_apply g f y)).trans
      ((incl_cliffRho g (f (g.symm y))).trans
        ((EvenUnitary.embCompacts_toIsometry (extTensor A (H ⊗ᴴ[A] A) g)
          (GradedSubalgebra.infIdealToIdeal _ _ (f (g.symm y)))).symm.trans
          (congrArg Subtype.val (DFunLike.congr_fun
            (unitaryTwisted_compacts (extTensor A (H ⊗ᴴ[A] A) g)) _).symm)))) hΘ _

end Orthogonal

end IndexTheory.Real
