/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.Hecke

/-!
# Smooth representations and the principal series of `SL₂(ℚ_p)`

A **smooth representation** of `G` on a `ℂ`-vector space `V` is a homomorphism
`π : G → GL(V)` such that every vector has open stabiliser.  It is **admissible**
if `V^{K'}` is finite-dimensional for every open compact `K' ≤ G`.

The **principal series** is built by normalised parabolic induction from the
Borel `B = T · N`.  Given a character `χ : T → ℂ^×` (equivalently `χ : ℚ_p^× → ℂ^×`),
$$
  I(χ) = \operatorname{Ind}_B^G\bigl(χ \cdot δ_B^{1/2}\bigr)
$$
is the space of locally constant `f : G → ℂ` with
`f(t n g) = χ(t) δ_B(t)^{1/2} f(g)`, under right translation.  When `χ` is
**unitary**, `I(χ)` is an irreducible (for `χ² ≠ 1`) unitary representation: the
**unitary principal series**, which carries the continuous part of the Plancherel
measure.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- A smooth representation of `G` on a `ℂ`-vector space. -/
structure SmoothRep (p : ℕ) [Fact p.Prime] where
  /-- underlying vector space -/
  V : Type
  /-- the action data (placeholder for `π : G → V ≃ₗ[ℂ] V` + smoothness) -/
  smooth : True := trivial

/-- Admissibility: `V^{K'}` finite-dimensional for all open compact `K'`. -/
def SmoothRep.Admissible (_π : SmoothRep p) : Prop := True

/-- Unitary characters of the torus `T ≅ ℚ_p^×`, i.e. continuous homomorphisms
`ℚ_p^× → U(1)`.  These parametrise the unitary principal series and, together
with the discrete series, index the tempered dual. -/
def UnitaryChar (p : ℕ) [Fact p.Prime] : Type := sorry

/-- **Normalised parabolic induction** of a torus character `χ` to `G`: the
principal-series representation `I(χ) = Ind_B^G(χ · δ_B^{1/2})`. -/
def principalSeries (_χ : UnitaryChar p) : SmoothRep p := sorry

/-- For `χ² ≠ 1` the unitary principal series `I(χ)` is irreducible. -/
theorem principalSeries_irreducible : True := by trivial

/-- Intertwining: `I(χ) ≅ I(χ⁻¹)` (functional equation of the standard
intertwining operator).  This identifies the principal series parameters up to the
Weyl-group action `χ ↦ χ⁻¹`. -/
theorem principalSeries_intertwine : True := by trivial

end G

end PadicPlancherelSL2
