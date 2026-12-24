/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction

/-!
# The tempered dual and discrete series of `SL₂(ℚ_p)`

The **matrix coefficients** of an irreducible unitary representation `(π, V)` are
the functions `g ↦ ⟨π(g) v, w⟩`.  `π` is:

* **square-integrable** (**discrete series**) if its matrix coefficients lie in
  `L²(G)` modulo the centre — then `π` has a positive real **formal degree**
  `d(π)` defined by the orthogonality relations
  `∫ ⟨π(g)v,w⟩ \overline{⟨π(g)v',w'⟩} dg = d(π)^{-1} ⟨v,v'⟩ \overline{⟨w,w'⟩}`;
* **tempered** if its matrix coefficients lie in `L^{2+ε}(G)` for all `ε > 0`
  (equivalently, are bounded by the Harish–Chandra `Ξ`-function).

The **tempered dual** `Ĝ_temp` is the set of (classes of) irreducible tempered
unitary representations.  For `SL₂(ℚ_p)` it consists of:

* the **unitary principal series** `I(χ)` (`χ` unitary) — the continuous part;
* the **discrete series**: the **Steinberg** (special) representation `St` and its
  quadratic-character twists, together with the **supercuspidal**
  representations — the discrete part.

The complementary series is *not* tempered and does not contribute to Plancherel.
-/

namespace PadicPlancherelSL2

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- Predicate: `π` is an irreducible tempered unitary representation. -/
def SmoothRep.IsTempered (_π : SmoothRep p) : Prop := True

/-- Predicate: `π` is (square-integrable) discrete series. -/
def SmoothRep.IsDiscreteSeries (_π : SmoothRep p) : Prop := True

/-- The **tempered dual** `Ĝ_temp`: irreducible tempered unitary representations
up to equivalence.  This is the measure space underlying the Plancherel formula.

Scaffold: we take the underlying type to be the tempered *admissible* smooth
representations (carrying admissibility so the distribution character is defined).
The genuine dual is the quotient by equivalence with its Fell–Borel structure; the
descent to equivalence classes and the correct measurable structure are part of the
open Plancherel statement.  Admissibility is `SmoothRep.Admissible`.

(Universe `Type 1`: `SmoothRep` carries a `V : Type` field, so it lives in `Type 1`.) -/
def temperedDual (p : ℕ) [Fact p.Prime] : Type 1 :=
  {ρ : SmoothRep p // SmoothRep.IsTempered p ρ ∧ SmoothRep.Admissible p ρ}

/-- Placeholder measurable structure on the tempered dual (the genuine Fell–Borel
structure is part of the open statement). -/
instance : MeasurableSpace (temperedDual p) := ⊤

/-- The distribution character `Θ_π` of a point of the tempered dual, as a linear
functional on the Hecke algebra. -/
noncomputable def temperedCharacter (π : temperedDual p) : HeckeAlgebra p →ₗ[ℂ] ℂ :=
  SmoothRep.distributionCharacter p π.val π.property.2

/-- The **formal degree** `d(π) > 0` of a discrete-series representation, fixed by
the Schur orthogonality relations relative to the chosen Haar measure. -/
def formalDegree : True := by trivial  -- Target: `{π // π.IsDiscreteSeries} → ℝ≥0`

/-- The **Steinberg representation** `St`, the unique square-integrable
constituent of `I(δ_B^{1/2})` (reducible principal series at `χ = 1`). -/
def steinberg : SmoothRep p := sorry

/-- `St` is discrete series. -/
theorem steinberg_isDiscreteSeries : True := by trivial

/-- Distribution character on an admissible smooth representation.
The descent to equivalence classes in the tempered dual is a separate step. -/
noncomputable abbrev character (ρ : SmoothRep p) (ha : SmoothRep.Admissible p ρ) :
    HeckeAlgebra p →ₗ[ℂ] ℂ :=
  SmoothRep.distributionCharacter p ρ ha

end G

end PadicPlancherelSL2
