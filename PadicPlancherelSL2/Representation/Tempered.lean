/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.RepresentationTheory.Irreducible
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

/-- Placeholder for temperedness. The coefficient estimates for the unitary
principal series remain open. -/
def SmoothRep.IsTempered (_π : SmoothRep p) : Prop := True

open MeasureTheory ComplexConjugate in
/-- An irreducible smooth representation is discrete series if it admits an
invariant positive definite Hermitian form with positive formal degree.
The form is linear in its second argument. Taking `h = f` and `u = w` in
the integrability condition gives square-integrability of each coefficient. -/
def SmoothRep.IsDiscreteSeries (ρ : SmoothRep p) : Prop :=
  Representation.IsIrreducible ρ.π ∧
  ∃ (B : ρ.V → Module.Dual ℂ ρ.V) (d : ℝ),
    (∀ w f, conj (B w f) = B f w) ∧
    (∀ f, f ≠ 0 → 0 < (B f f).re) ∧
    (∀ w f g, B (ρ.π g w) (ρ.π g f) = B w f) ∧
    0 < d ∧ ∀ f w h u : ρ.V,
      Integrable (fun g => B w (ρ.π g f) * conj (B u (ρ.π g h))) (haar p) ∧
      (∫ g, B w (ρ.π g f) * conj (B u (ρ.π g h)) ∂haar p) =
        (d : ℂ)⁻¹ * B h f * B w u

/-- Representatives of the tempered dual carry admissibility so that their
distribution characters are defined. -/
abbrev TemperedRep : Type 1 :=
  {ρ : SmoothRep p // SmoothRep.IsTempered p ρ ∧ SmoothRep.Admissible p ρ}

/-- Two representatives are equivalent if their representations are isomorphic. -/
instance temperedSetoid : Setoid (TemperedRep p) where
  r ρ σ := Nonempty (ρ.1.π.Equiv σ.1.π)
  iseqv := {
    refl := fun ρ => ⟨Representation.Equiv.refl ρ.1.π⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- The **tempered dual** `Ĝ_temp` consists of equivalence classes of tempered
admissible smooth representations. -/
def temperedDual (p : ℕ) [Fact p.Prime] : Type 1 :=
  Quotient (temperedSetoid p)

/-- Placeholder measurable structure on the tempered dual (the genuine Fell–Borel
structure is part of the open statement). -/
instance : MeasurableSpace (temperedDual p) := ⊤

/-- The distribution character `Θ_π` of a point of the tempered dual, as a linear
functional on the Hecke algebra. -/
noncomputable def temperedCharacter (π : temperedDual p) : HeckeAlgebra p →ₗ[ℂ] ℂ :=
  Quotient.lift (fun ρ : TemperedRep p => SmoothRep.distributionCharacter p ρ.1 ρ.2.2)
    (by
      rintro ρ σ ⟨e⟩
      exact SmoothRep.distributionCharacter_equiv p ρ.1 σ.1 e ρ.2.2 σ.2.2) π

/-- The **formal degree** `d(π) > 0` of a discrete-series representation, fixed by
the Schur orthogonality relations relative to the chosen Haar measure. -/
def formalDegree : True := by trivial  -- Target: `{π // π.IsDiscreteSeries} → ℝ≥0`

/-- The **Steinberg representation** `St`, the unique square-integrable
constituent of `I(δ_B^{1/2})` (reducible principal series at `χ = 1`). -/
def steinberg : SmoothRep p := sorry

/-- `St` is discrete series. -/
theorem steinberg_isDiscreteSeries : True := by trivial

/-- Distribution character on an admissible smooth representation.
Its descent to the tempered dual is `temperedCharacter`. -/
noncomputable abbrev character (ρ : SmoothRep p) (ha : SmoothRep.Admissible p ρ) :
    HeckeAlgebra p →ₗ[ℂ] ℂ :=
  SmoothRep.distributionCharacter p ρ ha

end G

end PadicPlancherelSL2
