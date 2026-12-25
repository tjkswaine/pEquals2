/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.ContinuousMeasure

/-!
# Pushing the continuous measure onto the tempered dual

The continuous Plancherel measure is built on the parameter space `θ ∈ [0, π]`
(`continuousParamMeasure`); to become the continuous part `μ_cont` of the Plancherel measure it must
be transported onto the tempered dual along `θ ↦ π(ω, θ)`.  This file assembles that transport, with
the two genuine dependencies isolated as explicit hypotheses:

* `principalSeriesTempered` — a unitary principal series as a point of `temperedDual`, needing its
  admissibility (the input `h`, supplied by `principalSeries_admissible` once it lands);
* `continuousTemperedMeasure_univ` — the pushforward is a probability measure, given that the
  parametrizing embedding is measurable.

Design note: `temperedDual` currently carries the `⊤` σ-algebra, under which proving an embedding
`ℝ → temperedDual` measurable is itself nontrivial (every subset is measurable, so it is a strong
condition on preimages).  Making the `θ ↦ π(ω,θ)` embedding measurable may motivate equipping
`temperedDual` with a coarser, parametrization-adapted σ-algebra; that refinement is left open.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory

/-- A unitary principal series `I(χ)` as a point of the tempered dual, given its admissibility.
`IsTempered` holds trivially at the current predicate strength; admissibility is the hypothesis `h`
(discharged by `principalSeries_admissible`). -/
noncomputable def principalSeriesTempered (χ : UnitaryChar 2)
    (h : SmoothRep.Admissible 2 (principalSeries 2 χ)) : temperedDual 2 :=
  ⟨principalSeries 2 χ, trivial, h⟩

/-- The candidate continuous part of the Plancherel measure **on the tempered dual**: the
parameter-space continuous measure pushed forward along an embedding `emb : ℝ → temperedDual`
(the map `θ ↦ π(ω, θ)`). -/
noncomputable def continuousTemperedMeasure (emb : ℝ → temperedDual 2) : Measure (temperedDual 2) :=
  (continuousParamMeasure plancherelDensity).map emb

/-- The pushed-forward continuous measure is a probability measure, given that the parametrizing
embedding is measurable.  (Mass is preserved under a measurable pushforward, and the parameter-space
regime-A component already has mass `1` by `continuousParamMeasure_plancherelDensity_univ`.) -/
theorem continuousTemperedMeasure_univ (emb : ℝ → temperedDual 2) (hemb : Measurable emb) :
    continuousTemperedMeasure emb Set.univ = 1 := by
  rw [continuousTemperedMeasure, Measure.map_apply hemb MeasurableSet.univ, Set.preimage_univ,
    continuousParamMeasure_plancherelDensity_univ]

end PadicPlancherelSL2.G
