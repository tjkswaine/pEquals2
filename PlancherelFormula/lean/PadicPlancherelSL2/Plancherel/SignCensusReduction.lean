/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PadicPlancherelSL2.Plancherel.FullContinuousMeasure

/-!
# Reduction of `SignCensus` to the level-`K₁` fixed-vector dimensions

`Plancherel/FullContinuousMeasure.lean` reduces the level-`K₁` balance of the continuous Plancherel
identity to `SignCensus D`: the supplied `sgn` atom contributes trace `1` on the level-`K₁`
idempotent and every other supplied discrete-series atom contributes `0`.

Here we identify `SignCensus` with a pure statement about dimensions.  By Plancherel's fixed-vector
test (`SmoothRep.distributionCharacter_levelUnit`), the distribution character of any admissible
representation on the level-`Kₙ` idempotent equals the dimension of its `Kₙ`-fixed subspace.  Hence
`SignCensus D` holds iff the `sgn` atom has a one-dimensional `K₁`-fixed space and every other atom
has none (`signCensus_iff_fixedDims`).

These dimensions are properties of the *concrete* depth-zero / exceptional / depth-one
representations the family `D : Atoms ι` is meant to supply; they are not determined by the abstract
`Atoms` interface, and constructing those representations and computing the dimensions is the
remaining representation-theoretic content.  This file isolates exactly that content.
-/

noncomputable section

namespace PadicPlancherelSL2.G

open MeasureTheory SmoothRep

namespace FullSeries

variable {ι : Type}

/-- **Fixed-vector test for an extra atom.**  The distribution character of the atom `point D j` on
the level-`Kₙ` idempotent equals the dimension of its `Kₙ`-fixed subspace. -/
theorem point_character_levelUnit (D : Atoms ι) (j : Extra ι) (n : ℕ) :
    temperedCharacter 2 (point D j) (levelUnit 2 n) =
      (Module.finrank ℂ (fixedSubmodule 2 (D.rep j).val n) : ℂ) := by
  change SmoothRep.distributionCharacter 2 (D.rep j).1 (D.rep j).2.2 (levelUnit 2 n) = _
  rw [SmoothRep.distributionCharacter_levelUnit]

/-- `SignCensus D` is equivalent to the dimensional statement that the supplied `sgn` atom has a
one-dimensional level-`K₁` fixed space and every other supplied atom has a zero-dimensional one.
This is the irreducible representation-theoretic content of the level-`K₁` balance: it holds for the
intended depth-zero / exceptional / depth-one atoms but is not determined by the abstract `Atoms`
family. -/
theorem signCensus_iff_fixedDims (D : Atoms ι) :
    SignCensus D ↔
      Module.finrank ℂ (fixedSubmodule 2 (D.rep Extra.sgn).val 1) = 1 ∧
        ∀ j : Extra ι, j ≠ Extra.sgn →
          Module.finrank ℂ (fixedSubmodule 2 (D.rep j).val 1) = 0 := by
  constructor
  · rintro ⟨h1, h0⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have := h1; rw [point_character_levelUnit] at this; exact_mod_cast this
    · have := h0 j hj; rw [point_character_levelUnit] at this; exact_mod_cast this
  · rintro ⟨h1, h0⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [point_character_levelUnit, h1]; norm_num
    · rw [point_character_levelUnit, h0 j hj]; norm_num

/-- Forward builder: supplying the two dimensional facts discharges `SignCensus D`. -/
theorem signCensus_of_fixedDims (D : Atoms ι)
    (hsgn : Module.finrank ℂ (fixedSubmodule 2 (D.rep Extra.sgn).val 1) = 1)
    (hrest : ∀ j : Extra ι, j ≠ Extra.sgn →
      Module.finrank ℂ (fixedSubmodule 2 (D.rep j).val 1) = 0) :
    SignCensus D :=
  (signCensus_iff_fixedDims D).mpr ⟨hsgn, hrest⟩

end FullSeries

end PadicPlancherelSL2.G
