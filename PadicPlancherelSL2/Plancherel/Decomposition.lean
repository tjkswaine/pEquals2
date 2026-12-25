/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.Formula
import PadicPlancherelSL2.Plancherel.ContinuousPushforward

/-!
# Decomposition and exhaustion scaffolding for the Plancherel formula

This file separates the proposed measure decomposition from the assertion that the listed
families carry all Plancherel mass. Both the Plancherel formula and exhaustion remain open.

## Decomposition (support for the identity)

The proposed split is `μ_Pl = μ_disc + μ_cont`.  `isPlancherelMeasure_add_iff` shows the
Plancherel identity for a sum of measures is exactly the sum of the two contributions (given
integrability of the characters). The reduction `plancherelFormula_of_decomposition` requires
integrability and the identity for the sum of the two character integrals. The companion
measure and the parametrized pushforward provide candidates for these two contributions.

## Exhaustion

`IsSpectrallyExhaustive p S` says every Plancherel measure assigns zero mass outside `S` — the
measure-theoretic content of "the family `S` exhausts the tempered support". We prove support
for the constructed sum. The corresponding assertion for every Plancherel measure is isolated
as `TemperedExhaustion` for a supplied parametrization.
-/

namespace PadicPlancherelSL2

open MeasureTheory

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- **The Plancherel identity is additive over a measure decomposition.** If the tempered characters
are integrable against each of `μ₁` and `μ₂`, then `μ₁ + μ₂` is a Plancherel measure iff `f(e)` is
the sum of the two character integrals, for every Hecke function.  This is the backbone of the
`μ_Pl = μ_disc + μ_cont` split. -/
theorem isPlancherelMeasure_add_iff {μ₁ μ₂ : Measure (temperedDual p)}
    (h₁ : ∀ f : HeckeAlgebra p, Integrable (fun π => temperedCharacter p π f) μ₁)
    (h₂ : ∀ f : HeckeAlgebra p, Integrable (fun π => temperedCharacter p π f) μ₂) :
    IsPlancherelMeasure p (μ₁ + μ₂) ↔
      ∀ f : HeckeAlgebra p,
        evalOne p f = (∫ π, temperedCharacter p π f ∂μ₁) + ∫ π, temperedCharacter p π f ∂μ₂ := by
  unfold IsPlancherelMeasure
  refine forall_congr' fun f => ?_
  rw [integral_add_measure (h₁ f) (h₂ f)]

/-- **Reduction of the Plancherel formula to a discrete + continuous decomposition.** To prove the
Plancherel formula it suffices to produce a discrete measure `μ_disc` and a continuous measure
`μ_cont` (with the characters integrable against each) whose character integrals sum to `f(e)` for
every `f`.  The discrete half is carried out (the companion atomic Plancherel measure); the
continuous half is the open principal-series density. -/
theorem plancherelFormula_of_decomposition (μ_disc μ_cont : Measure (temperedDual p))
    (h₁ : ∀ f : HeckeAlgebra p, Integrable (fun π => temperedCharacter p π f) μ_disc)
    (h₂ : ∀ f : HeckeAlgebra p, Integrable (fun π => temperedCharacter p π f) μ_cont)
    (hsplit : ∀ f : HeckeAlgebra p, evalOne p f =
        (∫ π, temperedCharacter p π f ∂μ_disc) + ∫ π, temperedCharacter p π f ∂μ_cont) :
    PlancherelFormula p :=
  ⟨μ_disc + μ_cont, (isPlancherelMeasure_add_iff p h₁ h₂).2 hsplit⟩

/-- A family `S ⊆ Ĝ_temp` is **spectrally exhaustive** if every Plancherel measure assigns zero mass
to its complement — i.e. no tempered representation outside `S` carries Plancherel mass.  Proving
this for the listed `SL₂(ℚ₂)` families (discrete series + unitary principal series) is the open
spectral-exhaustion step of the capstone. -/
def IsSpectrallyExhaustive (S : Set (temperedDual p)) : Prop :=
  ∀ μ : Measure (temperedDual p), IsPlancherelMeasure p μ → μ Sᶜ = 0

/-- The whole tempered dual is exhaustive even without assuming a Plancherel measure exists. -/
theorem isSpectrallyExhaustive_univ : IsSpectrallyExhaustive p (Set.univ) := by
  intro μ _
  simp

section

variable {p} {S T : Set (temperedDual p)}

/-- Enlarging an exhaustive family preserves exhaustion. -/
theorem IsSpectrallyExhaustive.mono (hS : IsSpectrallyExhaustive p S) (hst : S ⊆ T) :
    IsSpectrallyExhaustive p T :=
  fun μ hμ => measure_mono_null (Set.compl_subset_compl.mpr hst) (hS μ hμ)

/-- A union is exhaustive if its left summand is exhaustive. -/
theorem IsSpectrallyExhaustive.union_left (hS : IsSpectrallyExhaustive p S) :
    IsSpectrallyExhaustive p (S ∪ T) :=
  hS.mono Set.subset_union_left

/-- A union is exhaustive if its right summand is exhaustive. -/
theorem IsSpectrallyExhaustive.union_right (hT : IsSpectrallyExhaustive p T) :
    IsSpectrallyExhaustive p (S ∪ T) :=
  hT.mono Set.subset_union_right

/-- Two exhaustive families still carry all Plancherel mass on their intersection. -/
theorem isSpectrallyExhaustive_inter_iff :
    IsSpectrallyExhaustive p (S ∩ T) ↔ IsSpectrallyExhaustive p S ∧ IsSpectrallyExhaustive p T := by
  refine ⟨fun h => ⟨h.mono Set.inter_subset_left, h.mono Set.inter_subset_right⟩, ?_⟩
  rintro ⟨hS, hT⟩ μ hμ
  rw [Set.compl_inter]
  exact measure_union_null (hS μ hμ) (hT μ hμ)

end

/-- An exhaustive family absorbs the full Plancherel integral: if `S` is exhaustive and `μ` is a
Plancherel measure, the identity `f(e) = ∫_{Ĝ_temp} Θ_π(f) dμ` may be computed over `S` alone. -/
theorem integral_eq_setIntegral_of_exhaustive {S : Set (temperedDual p)}
    (hS : IsSpectrallyExhaustive p S) {μ : Measure (temperedDual p)} (hμ : IsPlancherelMeasure p μ)
    (f : HeckeAlgebra p) :
    evalOne p f = ∫ π in S, temperedCharacter p π f ∂μ := by
  rw [hμ f]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  rw [ae_iff]
  apply measure_mono_null _ (hS μ hμ)
  intro x hx
  rw [Set.mem_setOf_eq] at hx
  simp only [Set.mem_compl_iff]
  by_contra hxS
  exact hx fun h => absurd hxS h

open SLZ.Ordinary

/-- The pushforward is carried by the image of the parameter interval. Mathlib's
`Measure.map` is zero if `emb` fails to be a.e. measurable, so this statement alone
does not establish that the pushforward has mass one. -/
theorem continuousTemperedMeasure_compl_image_Icc (emb : ℝ → temperedDual 2) :
    continuousTemperedMeasure emb (emb '' Set.Icc 0 Real.pi)ᶜ = 0 := by
  unfold continuousTemperedMeasure
  by_cases h : AEMeasurable emb (continuousParamMeasure plancherelDensity)
  · rw [← mem_ae_iff, mem_ae_map_iff h MeasurableSpace.measurableSet_top]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact Filter.mem_of_superset (ae_restrict_mem measurableSet_Icc)
      (Set.subset_preimage_image emb _)
  · simp [Measure.map_of_not_aemeasurable h]

/-- The candidate continuous measure gives zero mass outside the range of any supplied map. -/
theorem continuousTemperedMeasure_compl_range (emb : ℝ → temperedDual 2) :
    continuousTemperedMeasure emb (Set.range emb)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (Set.image_subset_range emb _))
    (continuousTemperedMeasure_compl_image_Icc emb)

/-- The candidate continuous measure has mass one exactly when the supplied map is
a.e. measurable for the parameter measure. This leaves measurability of the intended
principal-series parametrization open. -/
theorem continuousTemperedMeasure_univ_eq_one_iff (emb : ℝ → temperedDual 2) :
    continuousTemperedMeasure emb Set.univ = 1 ↔
      AEMeasurable emb (continuousParamMeasure plancherelDensity) := by
  unfold continuousTemperedMeasure
  constructor
  · intro h
    apply AEMeasurable.of_map_ne_zero
    intro hz
    simp [hz] at h
  · intro h
    rw [Measure.map_apply_of_aemeasurable h MeasurableSet.univ, Set.preimage_univ,
      continuousParamMeasure_plancherelDensity_univ]

/-- The constructed sum is carried by the union of the two families, even if they overlap.
This gives no Plancherel identity for the sum. -/
theorem plancherelMeasure_compl_union (emb : ℝ → temperedDual 2) :
    plancherelMeasure (continuousTemperedMeasure emb) (discreteSupport ∪ Set.range emb)ᶜ = 0 := by
  rw [plancherelMeasure, Measure.add_apply, Set.compl_union]
  exact add_eq_zero.mpr
    ⟨measure_mono_null Set.inter_subset_left discretePlancherelMeasure_compl_discreteSupport,
     measure_mono_null Set.inter_subset_right (continuousTemperedMeasure_compl_range emb)⟩

/-- For any family of unitary characters, the constructed sum gives zero mass outside
the companions and the full unitary principal-series range. -/
theorem plancherelMeasure_compl_union_principalSeries (χ : ℝ → UnitaryChar 2) :
    plancherelMeasure (continuousTemperedMeasure (principalSeriesTempered ∘ χ))
      (discreteSupport ∪ Set.range principalSeriesTempered)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr
    (Set.union_subset_union_right _ (Set.range_comp_subset_range χ principalSeriesTempered)))
    (plancherelMeasure_compl_union _)

/-- **Open exhaustion hypothesis** for the companion family and a supplied map `emb`.
For the intended application `emb` must parametrize the desired principal-series family.
This asserts a support condition on every Plancherel measure at 2. It neither asserts
existence nor identifies any such measure with the constructed sum. -/
def TemperedExhaustion (emb : ℝ → temperedDual 2) : Prop :=
  IsSpectrallyExhaustive 2 (discreteSupport ∪ Set.range emb)

/-- Assuming exhaustion, the character integral for any given Plancherel measure
can be restricted to the companion family and the supplied range. -/
theorem integral_eq_setIntegral_of_temperedExhaustion {emb : ℝ → temperedDual 2}
    (hexh : TemperedExhaustion emb) {μ : Measure (temperedDual 2)}
    (hμ : IsPlancherelMeasure 2 μ) (f : HeckeAlgebra 2) :
    evalOne 2 f = ∫ π in discreteSupport ∪ Set.range emb, temperedCharacter 2 π f ∂μ :=
  integral_eq_setIntegral_of_exhaustive 2 hexh hμ f

end G

end PadicPlancherelSL2
