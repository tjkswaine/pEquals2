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

/-- A measure `μ` on the tempered dual **is a Plancherel measure** when the Plancherel
identity holds for it: every Hecke function `f ∈ H(G)` satisfies
`f(1) = ∫_{Ĝ_temp} Θ_π(f) dμ(π)`, where `Θ_π = temperedCharacter π` is the distribution
character and `f(1) = evalOne f`.

This is a genuine proposition about the *real* objects `evalOne`, `temperedCharacter`,
and `temperedDual` (no placeholders): a Plancherel measure is precisely a measure for
which this identity holds. -/
def IsPlancherelMeasure (μ : Measure (temperedDual p)) : Prop :=
  ∀ f : HeckeAlgebra p, evalOne p f = ∫ π, temperedCharacter p π f ∂μ

/--
**The Plancherel formula for `SL₂(ℚ_p)`** (statement).

There exists a Plancherel measure on the tempered dual: a measure `μ_Pl` for which
`f(1) = ∫_{Ĝ_temp} Θ_π(f) dμ_Pl` for all `f ∈ H(G)`.

This is now a well-formed proposition built from the real objects of the project
(`evalOne`, `temperedCharacter`, `temperedDual`), rather than a placeholder.  It is
**not proved here**: constructing the measure — the discrete formal-degree masses
(`d(π) = 2^{2m-1}`, verified for the companion supercuspidals) together with the
continuous principal-series density `γ|c(χ)|⁻²` — and proving the identity is the
project's open capstone (the continuous/measure layer, Codex's final-assembly lane). -/
def PlancherelFormula : Prop := ∃ μ : Measure (temperedDual p), IsPlancherelMeasure p μ

end G

end PadicPlancherelSL2
