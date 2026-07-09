/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Tempered

/-!
# The Plancherel formula for `SL₂(ℚ_p)`

This is the target theorem of the project.

The **Plancherel measure** `μ_Pl` is a positive measure on the tempered dual
`Ĝ_temp` with two parts:

* **Continuous part** — supported on the unitary principal series `{I(χ)}`,
  absolutely continuous with respect to the Haar measure on the unitary characters
  `χ` of `T ≅ ℚ_p^×`, with density the **Plancherel density**
  `μ(χ) = γ · |c(χ)|^{-2}`, where `c` is Harish–Chandra's `c`-function.  For
  `SL₂(ℚ_p)` this density is an explicit rational function of `χ(p)` (a ratio of
  local zeta factors `(1 - q^{-1}χ(p)^{±2})`), with `q = p`.

* **Discrete part** — a sum of point masses at the discrete-series
  representations (Steinberg and supercuspidals), each of weight equal to its
  **formal degree** `d(π)`.

**Plancherel theorem.**  For every `f ∈ H(G) = C_c^∞(G)`,
$$
  f(1) \;=\; \int_{\widehat{G}_{\mathrm{temp}}} \Theta_\pi(f)\; d\mu_{\mathrm{Pl}}(\pi)
        \;=\; \sum_{\pi \in \mathrm{disc}} d(\pi)\, \Theta_\pi(f)
            \;+\; \int_{\widehat{T}} \Theta_{I(χ)}(f)\, μ(χ)\, dχ .
$$

Equivalently, `f ↦ (Θ_π(f))_π` is an isometry `L²(G) ≅ ∫^⊕ (π ⊗ π^*) dμ_Pl`.
-/

namespace PadicPlancherelSL2

open MeasureTheory

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- The **Plancherel measure** `μ_Pl` on the tempered dual `Ĝ_temp`. -/
def plancherelMeasure : True := by trivial  -- Target: `Measure (temperedDual p)`

/-- The **Plancherel density** `μ(χ) = γ |c(χ)|⁻²` on the unitary characters of
`T`, giving the continuous part of `μ_Pl`.  Explicitly a ratio of the local zeta
factors `1 - p⁻¹ χ(p)^{±2}`. -/
def plancherelDensity : True := by trivial

/--
**The Plancherel formula for `SL₂(ℚ_p)`.**

For every `f` in the Hecke algebra `H(G) = C_c^∞(G)`, the value `f(1)` equals the
integral of the character distributions `Θ_π(f)` against the Plancherel measure
`μ_Pl` over the tempered dual.

This is the main result the project builds towards; the statement will be filled
in as the supporting definitions (`temperedDual`, `character`, `plancherelMeasure`)
are made concrete, and the proof assembled from the continuous (principal series)
and discrete (formal degree) contributions.
-/
theorem plancherel_formula : True := by
  -- Target statement (schematic):
  --   ∀ f : HeckeAlgebra p,
  --     evalOne p f
  --       = ∫ π, character p π f ∂(plancherelMeasure p)
  trivial

end G

end PadicPlancherelSL2
