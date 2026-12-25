/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.PlancherelMeasure
import PadicPlancherelSL2.Plancherel.PlancherelDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Continuous (principal-series) part of the Plancherel measure — parameter-space model

The continuous part of the Plancherel measure for `SL₂(ℚ₂)` is supported on the unitary principal
series `π(ω, θ)`, and on each component is `3·m(θ)·dθ/π` (regime A; §5 of the paper), where
`m(θ) = sin²θ / (5/4 − cos 2θ)` is the Harish–Chandra density.

This file builds the continuous measure on the **parameter space** `θ ∈ [0, π]` as a `withDensity`
of Lebesgue measure, generic in the density function (the explicit `m` lives in
`Plancherel/PlancherelDensity.lean`).  The two honest results are:

* `continuousParamMeasure_univ` — the total mass is the Lebesgue integral of the density on `[0,π]`;
* `continuousParamMeasure_univ_eq_one` — **normalization**: if the density integrates to `1` over
  `[0,π]` (the mass forced by the level-`K` identity), the component has total mass `1`.

What is **not** done here (the open continuous step): pushing this measure forward to the tempered
dual `temperedDual` — the map `θ ↦ π(ω, θ) ∈ temperedDual` requires admissibility of the principal
series, which is not yet proved — and identifying the density with the Harish–Chandra `|c(χ)|⁻²`.
The pushforward slot is `plancherelMeasure`'s `μ_cont` parameter.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory
open scoped ENNReal Real

/-- The continuous Plancherel measure on the principal-series parameter `θ ∈ [0, π]` (regime A):
`dμ = 3·density(θ)·dθ/π`, as a density against Lebesgue measure restricted to `[0, π]`.  Generic in
`density`; instantiate with `m(θ) = sin²θ/(5/4 − cos 2θ)`. -/
noncomputable def continuousParamMeasure (density : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 Real.pi)).withDensity
    (fun θ => ENNReal.ofReal (3 * density θ / Real.pi))

/-- The total mass of the continuous component is the Lebesgue integral of its density. -/
theorem continuousParamMeasure_univ (density : ℝ → ℝ) :
    continuousParamMeasure density Set.univ =
      ∫⁻ θ in Set.Icc 0 Real.pi, ENNReal.ofReal (3 * density θ / Real.pi) := by
  rw [continuousParamMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **Normalization of the continuous component.**  If the density is nonnegative and integrable on
`[0, π]` and integrates to `1` there — the mass forced by the level-`K` identity — then the
continuous component is a probability measure.  (The paper fixes the regime-A constant `3` so
that `∫₀^π 3·m(θ)·dθ/π = 1`.) -/
theorem continuousParamMeasure_univ_eq_one (density : ℝ → ℝ)
    (hint_able : IntegrableOn (fun θ => 3 * density θ / Real.pi) (Set.Icc 0 Real.pi))
    (hnn : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ 3 * density θ / Real.pi)
    (hint : ∫ θ in Set.Icc 0 Real.pi, 3 * density θ / Real.pi = 1) :
    continuousParamMeasure density Set.univ = 1 := by
  rw [continuousParamMeasure_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_able
      (ae_restrict_of_forall_mem measurableSet_Icc hnn),
    hint, ENNReal.ofReal_one]

/-- **The regime-A continuous component is a probability measure (unconditional).**  Instantiating
the normalization with the explicit Harish–Chandra density `m(θ) = sin²θ/(5/4 − cos 2θ)`
(`plancherelDensity`), whose integral over `[0,π]` is `1` by `integral_plancherelDensity`, the
unramified continuous component `3·m(θ)·dθ/π` has total mass exactly `1`. -/
theorem continuousParamMeasure_plancherelDensity_univ :
    continuousParamMeasure plancherelDensity Set.univ = 1 := by
  refine continuousParamMeasure_univ_eq_one plancherelDensity ?_ ?_ ?_
  · exact ((continuous_const.mul continuous_plancherelDensity).div_const _).integrableOn_Icc
  · exact fun θ _ =>
      div_nonneg (mul_nonneg (by norm_num) (plancherelDensity_nonneg θ)) Real.pi_pos.le
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_plancherelDensity

end PadicPlancherelSL2.G
