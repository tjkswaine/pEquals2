/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.PrincipalSeriesParameter
import PadicPlancherelSL2.Plancherel.Decomposition

/-!
# Reducing the continuous Plancherel identity to the explicit parameter integral (toward #1)

The whole Plancherel formula is reduced to `ContinuousPlancherelIdentity` (the continuous character
identity).  Here we make that remaining claim **concrete**: against the actual candidate measure
`continuousTemperedMeasure psParam` (the `|c(χ)|⁻²` density pushed along `θ ↦ I(χ_θ)`), the
abstract character integral `∫ Θ_π(f) dμ_cont` becomes the explicit angular integral
`∫₀^π Θ_{I(χ_θ)}(f) · m(θ) dθ`, by change of variables along the pushforward.

* `continuous_character_integral_eq_param` — the pushforward reduction (conditional on measurability
  of the parameter map, i.e. `#2 PrincipalSeriesCharMeasurable`/`AEMeasurable psParam`).
* `continuousPlancherelIdentity_param_iff` — hence `ContinuousPlancherelIdentity` for the concrete
  measure is equivalent to the explicit inversion `∫ Θ_{I(χ_θ)}(f) dμ_param = f(e) − Σ d(π)Θ_π(f)`.

This isolates the genuine remaining analytic content (the continuous inversion itself); it does NOT
prove it — that is the continuous Plancherel theorem.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory

variable {p : ℕ} [Fact p.Prime]

/-- The character on the tempered dual is (automatically) measurable for the `⊤` σ-algebra. -/
private theorem measurable_temperedCharacter_top (f : HeckeAlgebra 2) :
    Measurable (fun π : temperedDual 2 => temperedCharacter 2 π f) :=
  fun _ _ => MeasurableSpace.measurableSet_top

/-- **Pushforward reduction.**  The continuous character integral against the concrete candidate
measure equals the explicit angular integral of the principal-series character, provided the
parameter map `θ ↦ I(χ_θ)` is a.e.-measurable (the open `#2` input). -/
theorem continuous_character_integral_eq_param (f : HeckeAlgebra 2)
    (hmeas : AEMeasurable psParam (continuousParamMeasure plancherelDensity)) :
    (∫ π, temperedCharacter 2 π f ∂continuousTemperedMeasure psParam) =
      ∫ θ, temperedCharacter 2 (psParam θ) f ∂continuousParamMeasure plancherelDensity := by
  rw [continuousTemperedMeasure,
    integral_map hmeas (measurable_temperedCharacter_top f).aestronglyMeasurable]

/-- **Concrete form of the remaining continuous identity.**  Given measurability of the parameter
map, `ContinuousPlancherelIdentity` for the concrete candidate measure is exactly the explicit
angular inversion `∫ Θ_{I(χ_θ)}(f) dμ_param = f(e) − Σ_π d(π) Θ_π(f)` for every `f`.  The right-hand
identity is the continuous Plancherel theorem and remains open. -/
theorem continuousPlancherelIdentity_param_iff
    (hmeas : AEMeasurable psParam (continuousParamMeasure plancherelDensity)) :
    ContinuousPlancherelIdentity (continuousTemperedMeasure psParam) ↔
      ∀ f : HeckeAlgebra 2,
        (∫ θ, temperedCharacter 2 (psParam θ) f ∂continuousParamMeasure plancherelDensity) =
          evalOne 2 f - SLZ.Ordinary.companionDistribution f := by
  unfold ContinuousPlancherelIdentity
  exact forall_congr' fun f => by rw [continuous_character_integral_eq_param f hmeas]

end PadicPlancherelSL2.G
