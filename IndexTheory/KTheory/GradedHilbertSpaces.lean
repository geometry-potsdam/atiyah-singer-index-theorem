/-
Copyright (c) 2026 Rudolf Zeidler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rudolf Zeidler
-/
module

public import IndexTheory.HilbertModules.ScalarHilbert
public import IndexTheory.KTheory.Cycles

@[expose] public section

/-!
# Bundled graded Hilbert spaces

Vault: `definitions/graded_hilbert_module.md` (item 5: graded Hilbert spaces).

The complex Hilbert spaces of `HilbertModules/ScalarHilbert.lean` as bundled graded Hilbert
`ℂ`-modules, the carriers of cycles (`GHilb ℂ`).

* `GHilb.ofInner E γ : GHilb ℂ` (for `E : Type`).
* Examples: `GHilb.ofSign`, `GHilb.exterior`, `GHilb.L2 n` (`L²(ℝⁿ)`, trivially graded),
  `GHilb.L2Sign n s` (`L²(ℝⁿ, EuclideanSpace ℂ ι)` with the pointwise sign grading),
  `GHilb.L2Exterior n` (`L²(ℝⁿ, Λ_n)`), all separable.
-/

open scoped RightActions ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

namespace IndexTheory.KTheory

open IndexTheory.HilbertModules MeasureTheory

/-! ### Bundled graded Hilbert spaces -/

/-- A complex Hilbert space `E` with grading `γ` (trivial by default), bundled as a graded Hilbert
`ℂ`-module. -/
abbrev GHilb.ofInner (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (γ : HilbGrading E := HilbGrading.trivial E) : GHilb ℂ :=
  GHilb.of (ScalarHilb E γ)

/-- `EuclideanSpace ℂ ι` with the sign grading `γ e_i = s(i) e_i`. -/
abbrev GHilb.ofSign (ι : Type) [Fintype ι] (s : ι → ℤˣ) : GHilb ℂ :=
  GHilb.ofInner (EuclideanSpace ℂ ι) (HilbGrading.ofSign s)

/-- `Λ_n = EuclideanSpace ℂ (Finset (Fin n))` with `γ e_I = (-1)^{|I|} e_I`. -/
abbrev GHilb.exterior (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner (EuclideanSpace ℂ (Finset (Fin n))) (HilbGrading.exterior n)

/-- `L²(ℝⁿ) = Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin n)`, trivially graded. -/
abbrev GHilb.L2 (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- `L²(ℝⁿ, EuclideanSpace ℂ ι)` with the pointwise sign grading `(γ f)(x) = γ_s (f x)`. -/
abbrev GHilb.L2Sign (n : ℕ) {ι : Type} [Fintype ι] (s : ι → ℤˣ) : GHilb ℂ :=
  GHilb.ofInner (Lp (EuclideanSpace ℂ ι) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (HilbGrading.lp volume (HilbGrading.ofSign s))

/-- `ℋ_n = L²(ℝⁿ, Λ_n)` with the pointwise grading `γ_Λ`. -/
abbrev GHilb.L2Exterior (n : ℕ) : GHilb ℂ :=
  GHilb.ofInner
    (Lp (EuclideanSpace ℂ (Finset (Fin n))) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (HilbGrading.lp volume (HilbGrading.exterior n))

instance (ι : Type) [Fintype ι] (s : ι → ℤˣ) :
    TopologicalSpace.SeparableSpace (GHilb.ofSign ι s) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ ι))

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.exterior n) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Finset (Fin n))))

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.L2 n) :=
  HilbGrading.separableSpace_lp_two (F := ℂ) _

instance (n : ℕ) {ι : Type} [Fintype ι] (s : ι → ℤˣ) :
    TopologicalSpace.SeparableSpace (GHilb.L2Sign n s) :=
  HilbGrading.separableSpace_lp_two (F := EuclideanSpace ℂ ι) _

instance (n : ℕ) : TopologicalSpace.SeparableSpace (GHilb.L2Exterior n) :=
  HilbGrading.separableSpace_lp_two (F := EuclideanSpace ℂ (Finset (Fin n))) _

end IndexTheory.KTheory

end
