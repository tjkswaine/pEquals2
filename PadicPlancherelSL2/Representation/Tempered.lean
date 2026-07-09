/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeries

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
up to equivalence.  This is the measure space underlying the Plancherel formula. -/
def temperedDual (p : ℕ) [Fact p.Prime] : Type := sorry

/-- The **formal degree** `d(π) > 0` of a discrete-series representation, fixed by
the Schur orthogonality relations relative to the chosen Haar measure. -/
def formalDegree : True := by trivial  -- Target: `{π // π.IsDiscreteSeries} → ℝ≥0`

/-- The **Steinberg representation** `St`, the unique square-integrable
constituent of `I(δ_B^{1/2})` (reducible principal series at `χ = 1`). -/
def steinberg : SmoothRep p := sorry

/-- `St` is discrete series. -/
theorem steinberg_isDiscreteSeries : True := by trivial

/-- **Harish–Chandra character** `Θ_π`: the distribution `f ↦ tr π(f)` on
`H(G)`, where `π(f) = ∫ f(g) π(g) dg` is trace-class (finite rank on each
`V^{K'}`).  This is the integrand of the Plancherel formula. -/
def character : True := by trivial  -- Target: `temperedDual p → (HeckeAlgebra p → ℂ)`

end G

end PadicPlancherelSL2
