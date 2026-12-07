/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.KGroup
public import IndexTheory.KTheory.Functoriality

@[expose] public section

/-!
# Functoriality and homotopy invariance of `KR`

Vault: `definitions/induced_map_on_k_theory.md`, `statements/pushforward_respects_equivalence.md`,
`statements/functoriality_and_homotopy_invariance.md` (Real versions).

* `KR.map ψ : KR A →+ KR B`, `ψ_*[E, φ] = [E ⊗_ψ B, φ ⊗ 1]`, for a Real `ψ : A →⋆ᵍʳ B`.
* `KR.map_comp`, `KR.map_id`, and `KR.map_eq_of_homotopic` for homotopies through Real
  homomorphisms; `KR.map_congr` along an equation of the underlying graded ⋆-homomorphisms, and
  `KR.map_comp_map_of_comp_eq_id`, `KR.map_bijective_of_inverse` for (one-sided) inverses.
* `KR.forgetHom_comp_map`: the forgetful map `KR → K` is natural.

The isomorphisms are the plain ones of `KTheory/Functoriality.lean`; their unitaries are Real by
`Real/InteriorTensorMaps.lean`. `RCycle.RIso.pushforwardCongr` replaces the plain `rw` along an
equation `ψ = ψ'` (which would have to rewrite the `ψ.IsRealHom` instance as well).
The cycle-level pushforward takes `[ψ.IsRealHom]`, since the Real structure of `E ⊗_ψ B` is an
instance; `KR.map` takes a bundled Real homomorphism (`A →⋆ᵍʳ B`), which provides it.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules KTheory

universe u

variable {A B C : Type u}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A] [RealStructure A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Grading B] [RealStructure B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [Grading C] [RealStructure C]

/-! ### Real homomorphisms between interval algebras and homotopies -/

/-- `ψ[0,1] : A[0,1] → B[0,1]` is Real for Real `ψ`. -/
lemma isReal_intervalMap {ψ : A →⋆ᵍ B} (hψ : ψ.IsReal) : (IntervalAlgebra.map ψ).IsReal :=
  fun f => ContinuousMap.ext fun t => hψ (f t)

instance isRealHom_intervalMap (ψ : A →⋆ᵍ B) [hψ : ψ.IsRealHom] :
    (IntervalAlgebra.map ψ).IsRealHom :=
  ⟨isReal_intervalMap hψ.out⟩

/-- The path `Ψ : A → B[0,1]` of a homotopy through Real homomorphisms is Real. -/
lemma isReal_toPath {ψ₀ ψ₁ : A →⋆ᵍ B} (h : GradedHom.Homotopy ψ₀ ψ₁)
    (hr : ∀ s, (h.toFun s).IsReal) : h.toPath.IsReal :=
  fun a => ContinuousMap.ext fun s => hr s a

/-! ### Real isomorphisms of pushforwards -/

namespace RCycle.RIso

/-- `U ⊗ 1` for a Real isomorphism `U`. -/
def pushforward (ψ : A →⋆ᵍ B) [ψ.IsRealHom] {x y : RCycle A} (i : x.RIso y) :
    (x.pushforward ψ).RIso (y.pushforward ψ) :=
  ⟨i.toIso.pushforward ψ, InteriorTensor.isReal_unitaryTensor _ i.isReal⟩

/-- `((E ⊗_ψ B) ⊗_χ C, (φ ⊗ 1) ⊗ 1) ≅ (E ⊗_{χψ} C, φ ⊗ 1)`. -/
def pushforwardComp (χ : B →⋆ᵍ C) (ψ : A →⋆ᵍ B) [χ.IsRealHom] [ψ.IsRealHom]
    (x : RCycle A) : ((x.pushforward ψ).pushforward χ).RIso (x.pushforward (χ.comp ψ)) :=
  ⟨Cycle.Iso.pushforwardComp χ ψ x.toCycle, isReal_compUnitary χ ψ⟩

/-- `(E ⊗_id A, φ ⊗ 1) ≅ (E, φ)`. -/
def pushforwardId (x : RCycle A) : (x.pushforward (GradedHom.id A)).RIso x :=
  ⟨Cycle.Iso.pushforwardId x.toCycle, isReal_idUnitary⟩

/-- Pushforwards along equal Real homomorphisms are Real-isomorphic (by the identity). -/
def pushforwardCongr {ψ ψ' : A →⋆ᵍ B} [ψ.IsRealHom] [ψ'.IsRealHom] (h : ψ = ψ')
    (x : RCycle A) : (x.pushforward ψ).RIso (x.pushforward ψ') := by
  subst h
  exact RIso.refl _

end RCycle.RIso

/-- Vault `pushforward_respects_equivalence` (Real version). -/
lemma RCycle.Equiv.pushforward (ψ : A →⋆ᵍ B) [ψ.IsRealHom] {x y : RCycle A}
    (h : RCycle.Equiv x y) : RCycle.Equiv (x.pushforward ψ) (y.pushforward ψ) := by
  induction h with
  | refl x => exact Equiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y h =>
    cases h with
    | iso i =>
      obtain ⟨i⟩ := i
      exact Equiv.of_iso (i.pushforward ψ)
    | concordance c =>
      have key : ∀ t : unitInterval,
          (RConcordance.endpoint (c.pushforward (IntervalAlgebra.map ψ)) t).RIso
            ((c.endpoint t).pushforward ψ) := fun t =>
        ((RIso.pushforwardComp (ev t) (IntervalAlgebra.map ψ) c).trans
          (RIso.pushforwardCongr (GradedHom.ext fun _ => rfl) c)).trans
          (RIso.pushforwardComp ψ (ev t) c).symm
      exact Equiv.of_concordance (c.pushforward (IntervalAlgebra.map ψ)) (key 0) (key 1)

/-! ### The induced map -/

namespace KR

/-- The **induced map** `ψ_* : KR(A) → KR(B)` of a Real `ψ`. -/
def map (ψ : A →⋆ᵍʳ B) : KR A →+ KR B :=
  AddMonoidHom.mk'
    (Quotient.lift (fun x => mk (x.pushforward ψ.toGradedHom)) fun _ _ h =>
      mk_eq_mk.2 (RCycle.Equiv.pushforward ψ.toGradedHom h))
    fun a b => by
      induction a using KR.ind with | h x => ?_
      induction b using KR.ind with | h y => ?_
      exact mk_eq_mk.2 (.of_iso (RCycle.RIso.pushforwardSum ψ.toGradedHom x y))

@[simp] lemma map_mk (ψ : A →⋆ᵍʳ B) (x : RCycle A) :
    map ψ (mk x) = mk (x.pushforward ψ.toGradedHom) := rfl

/-- Real homomorphisms with the same underlying graded ⋆-homomorphism induce the same map. -/
lemma map_congr {ψ ψ' : A →⋆ᵍʳ B} (h : ψ.toGradedHom = ψ'.toGradedHom) : map ψ = map ψ' := by
  rw [RGradedHom.toGradedHom_injective h]

/-- `(χ ∘ ψ)_* = χ_* ∘ ψ_*`. -/
lemma map_comp (χ : B →⋆ᵍʳ C) (ψ : A →⋆ᵍʳ B) : map (χ.comp ψ) = (map χ).comp (map ψ) :=
  AddMonoidHom.ext fun a => by
    induction a using KR.ind with | h x => ?_
    exact (mk_eq_mk.2 (.of_iso (RCycle.RIso.pushforwardComp χ.toGradedHom ψ.toGradedHom x))).symm

lemma map_comp_apply (χ : B →⋆ᵍʳ C) (ψ : A →⋆ᵍʳ B) (a : KR A) :
    map (χ.comp ψ) a = map χ (map ψ a) := by
  rw [map_comp]; rfl

/-- `(id_A)_* = id`. -/
@[simp] lemma map_id : map (RGradedHom.id A) = AddMonoidHom.id (KR A) :=
  AddMonoidHom.ext fun a => by
    induction a using KR.ind with | h x => ?_
    exact mk_eq_mk.2 (.of_iso (RCycle.RIso.pushforwardId x))

/-- If `χ ∘ ψ = id` on the underlying homomorphisms, then `χ_* ∘ ψ_* = id`. -/
lemma map_comp_map_of_comp_eq_id {χ : B →⋆ᵍʳ A} {ψ : A →⋆ᵍʳ B}
    (h : χ.toGradedHom.comp ψ.toGradedHom = GradedHom.id A) (a : KR A) : map χ (map ψ a) = a :=
  ((map_comp_apply χ ψ a).symm.trans (DFunLike.congr_fun (map_congr h) a)).trans
    (DFunLike.congr_fun map_id a)

/-- Real homomorphisms `ψ`, `χ` with `χ ∘ ψ = id` and `ψ ∘ χ = id` induce mutually inverse maps;
in particular `ψ_*` is bijective. -/
lemma map_bijective_of_inverse {ψ : A →⋆ᵍʳ B} (χ : B →⋆ᵍʳ A)
    (h₁ : χ.toGradedHom.comp ψ.toGradedHom = GradedHom.id A)
    (h₂ : ψ.toGradedHom.comp χ.toGradedHom = GradedHom.id B) : Function.Bijective (map ψ) :=
  ⟨Function.LeftInverse.injective (map_comp_map_of_comp_eq_id h₁),
    Function.RightInverse.surjective (map_comp_map_of_comp_eq_id h₂)⟩

/-- Homotopy invariance (Real version): Real homomorphisms connected by a homotopy through Real
homomorphisms induce the same map. -/
theorem map_eq_of_homotopic {ψ₀ ψ₁ : A →⋆ᵍʳ B}
    (h : GradedHom.Homotopy ψ₀.toGradedHom ψ₁.toGradedHom) (hr : ∀ s, (h.toFun s).IsReal) :
    map ψ₀ = map ψ₁ := by
  have : h.toPath.IsRealHom := ⟨isReal_toPath h hr⟩
  refine AddMonoidHom.ext fun a => ?_
  induction a using KR.ind with | h x => ?_
  have i : ∀ t, (RConcordance.endpoint (x.pushforward h.toPath) t).RIso
      (x.pushforward ((ev t).comp h.toPath)) :=
    fun t => RCycle.RIso.pushforwardComp (ev t) h.toPath x
  exact mk_eq_mk.2 (.of_concordance (x.pushforward h.toPath)
    ((i 0).trans (RCycle.RIso.pushforwardCongr (h.ev_comp_toPath 0 |>.trans h.source) x))
    ((i 1).trans (RCycle.RIso.pushforwardCongr (h.ev_comp_toPath 1 |>.trans h.target) x)))

/-- The forgetful map is natural: `forget ∘ ψ_* = ψ_* ∘ forget`. -/
lemma forgetHom_comp_map (ψ : A →⋆ᵍʳ B) :
    forgetHom.comp (map ψ) = (K.map ψ.toGradedHom).comp (forgetHom (A := A)) :=
  AddMonoidHom.ext fun a => by
    induction a using KR.ind with | h x => ?_
    rfl

end KR

end IndexTheory.Real
