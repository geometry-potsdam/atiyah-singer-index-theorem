/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section

/-!
# IndexTheory.Basic

Scratch file for first experiments formalizing notes from the vault
(`../Higson-Index-Theory-Vault`). Split material into separate files under
`IndexTheory/` as it grows, and import them from `IndexTheory.lean`.
-/

namespace IndexTheory

/-- Sanity check: Mathlib's C⋆-algebra API is available. In a C⋆-algebra,
the norm of `a⋆ * a` is the square of the norm of `a`. -/
example {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] (a : A) :
    ‖star a * a‖ = ‖a‖ * ‖a‖ :=
  CStarRing.norm_star_mul_self

end IndexTheory
