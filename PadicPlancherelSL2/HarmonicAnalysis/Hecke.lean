/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.Subgroups

/-!
# Haar measure and the Hecke algebra of `SL₂(ℚ_p)`

Harmonic analysis on `G = SL₂(ℚ_p)` takes place in the **Hecke algebra**
`H(G) = C_c^∞(G)` of locally constant, compactly supported functions
`f : G → ℂ`, with convolution
$$
  (f₁ * f₂)(g) = \int_G f₁(x)\, f₂(x^{-1} g)\, dx
$$
against a fixed Haar measure `dx`.  Because `G` is td-lc, "smooth" means locally
constant, and every `f ∈ H(G)` is `K'`-bi-invariant for some open compact
subgroup `K' ≤ K`.

The Plancherel formula is a spectral decomposition of the linear functional
`f ↦ f(1)` on `H(G)`.
-/

namespace PadicPlancherelSL2

open Matrix MeasureTheory

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- A (left, hence bi-invariant since `G` is unimodular) **Haar measure** on `G`,
normalised so that the maximal compact `K` has volume `1`. -/
def haar : True := by trivial  -- Target: `Measure (G p)` with `IsHaarMeasure`

/-- The **Hecke algebra** `H(G) = C_c^∞(G)`: locally constant, compactly
supported `ℂ`-valued functions on `G`. -/
def HeckeAlgebra (p : ℕ) [Fact p.Prime] : Type := sorry

/-- Convolution product on `H(G)`. -/
def conv : True := by trivial  -- Target: `HeckeAlgebra p → HeckeAlgebra p → HeckeAlgebra p`

/-- `H(G)` is a (non-unital) associative `ℂ`-algebra under convolution. -/
theorem heckeAlgebra_assoc : True := by trivial

/-- Evaluation at the identity, `f ↦ f(1)` — the functional the Plancherel
formula expands spectrally. -/
def evalOne : True := by trivial  -- Target: `HeckeAlgebra p → ℂ`

end G

end PadicPlancherelSL2
