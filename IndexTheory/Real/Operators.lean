/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.Real.HilbertModules
public import IndexTheory.Real.ClosedStarIdeal
public import IndexTheory.HilbertModules.Operators

@[expose] public section

/-!
# Real structures on adjointable and compact operators

Vault: `definitions/adjointable_and_compact_operators.md`,
`statements/grading_on_operator_algebras.md` (Real version).

For a Real graded Hilbert `A`-module `E`, `T ↦ τ_E T τ_E` is a Real structure on `𝓛(E)`: for
`T ∈ 𝓛(E)` the map `τ_E T τ_E` is adjointable with adjoint `τ_E T⋆ τ_E` (`realConjOp`), and
`T ↦ τ_E T τ_E` is a `ℂ`-linear graded ⋆-homomorphism `𝓛(E) → Conj 𝓛(E)`
(`adjointableConjHom`). It sends `θ_{x,y}` to `θ_{τx, τy}` (`realConj_θ`), hence preserves
`𝒦(E)`, which is therefore a Real graded C⋆-algebra (`RealStructure 𝒦[A](E)` by instance).
-/

open scoped RightActions

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.Real

open HilbertModules Conj

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Grading A]
  [RealStructure A]
variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
  [GradedHilbertModule A E] [RealHilbertModule A E]

variable (A E) in
/-- `τ_E T τ_E` for `T ∈ 𝓛(E)`; it is adjointable with adjoint `τ_E T⋆ τ_E`. -/
def realConjOp (T : 𝓛[A](E)) : 𝓛[A](E) :=
  ⟨fun x => realOp (A := A) (T (realOp (A := A) x)),
    fun y => realOp (A := A) (T.adjoint (realOp (A := A) y)), fun x y => by
      rw [hinner_realOp_left, Adjointable.hinner_adjoint, hinner_realOp_left, realConj_realConj]⟩

@[simp] lemma realConjOp_apply (T : 𝓛[A](E)) (x : E) :
    realConjOp A E T x = realOp (A := A) (T (realOp (A := A) x)) := rfl

variable (A E) in
/-- The Real structure `T ↦ τ_E T τ_E` of `𝓛(E)`, as a `ℂ`-linear map into the conjugate. -/
def adjointableConjHom : 𝓛[A](E) →⋆ᵍ Conj 𝓛[A](E) where
  toFun T := toConj (realConjOp A E T)
  map_smul' c T := by
    apply ofConj_injective; ext x
    simp [Adjointable.smul_apply]
  map_zero' := by apply ofConj_injective; ext x; simp
  map_add' S T := by apply ofConj_injective; ext x; simp [Adjointable.add_apply]
  map_mul' S T := by apply ofConj_injective; ext x; simp [Adjointable.mul_apply]
  map_star' T := rfl
  map_grading' T := by
    apply ofConj_injective; ext x
    simp [grading_adjointable_apply, RealHilbertModule.realOp_gradingOp]

/-- `𝓛(E)` is a Real graded C⋆-algebra (vault `adjointable_and_compact_operators`). -/
instance instRealStructureAdjointable : RealStructure 𝓛[A](E) :=
  RealStructure.ofHom (adjointableConjHom A E) (by
    ext T x
    change realOp (A := A) (realOp (A := A) (T (realOp (A := A) (realOp (A := A) x)))) = T x
    simp)

lemma realConj_adjointable_apply (T : 𝓛[A](E)) (x : E) :
    realConj T x = realOp (A := A) (T (realOp (A := A) x)) := rfl

/-- `τ θ_{x,y} τ = θ_{τx, τy}` (vault `grading_on_operator_algebras`). -/
lemma realConj_θ (x y : E) :
    realConj (θ A x y) = θ A (realOp (A := A) x) (realOp (A := A) y) := by
  ext z
  rw [realConj_adjointable_apply, θ_apply, θ_apply, RealHilbertModule.realOp_smul_op,
    hinner_realOp_left (A := A) y]

lemma realConj_mem_compacts {T : 𝓛[A](E)} (hT : T ∈ 𝒦[A](E)) : realConj T ∈ 𝒦[A](E) :=
  map_mem_of_mem_closure_span (s := Set.range fun p : E × E => θ A p.1 p.2)
    (p := Conj.submodule (compactOperators A E E))
    (isClosed_compactOperators.preimage continuous_ofConj)
    (RealStructure.conjHom (A := 𝓛[A](E))).toNonUnitalStarAlgHom continuous_conjHom
    (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      change realConj (θ A x y) ∈ compactOperators A E E
      rw [realConj_θ]
      exact θ_mem_compactOperators _ _)
    hT

/-- `𝒦(E)` is Real-invariant, hence a Real graded C⋆-algebra. -/
instance instRealInvariantCompacts : (𝒦[A](E)).RealInvariant := ⟨realConj_mem_compacts⟩

example : RealStructure 𝒦[A](E) := inferInstance

@[simp] lemma coe_realConj_compacts (T : 𝒦[A](E)) :
    ((realConj T : 𝒦[A](E)) : 𝓛[A](E)) = realConj (T : 𝓛[A](E)) := rfl

/-! Instance checks on concrete modules. -/

example : RealStructure 𝒦[A](A) := inferInstance

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F]
    [CStarModule Aᵐᵒᵖ F] [CompleteSpace F] [GradedHilbertModule A F] [RealHilbertModule A F] :
    RealStructure 𝒦[A](E ⊕[A] F) := inferInstance

/-- The opposite module (grading `-γ_E`, same `τ_E`): `𝒦(Eᵒᵖ)` is again Real. -/
example : True := by
  -- build the opposite Real structure before switching the grading instance
  let τop := RealHilbertModule.opposite A E
  let _ := GradedHilbertModule.opposite A E
  let _ : RealHilbertModule A E := τop
  have : RealStructure 𝒦[A](E) := inferInstance
  trivial

end IndexTheory.Real
