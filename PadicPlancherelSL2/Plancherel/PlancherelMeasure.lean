/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PadicPlancherelSL2.Representation.CompanionAdmissibility
import PadicPlancherelSL2.Representation.Tempered
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# The companion contribution to the dyadic Plancherel measure

We count one atom per extension at each precision `m ≥ 2`. This construction
makes no claim that the family exhausts the discrete spectrum. The continuous
part is a parameter throughout.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

open MeasureTheory
open scoped ENNReal

/-- The concrete admissible subtype used by the Plancherel statement.
This checkout still leaves `G.temperedDual` unspecified. The protected name
keeps `open SLZ.Ordinary` from shadowing the eventual `G.temperedDual`. -/
protected abbrev temperedDual (p : ℕ) [Fact p.Prime] : Type 1 :=
  {ρ : G.SmoothRep p // G.SmoothRep.IsTempered p ρ ∧ G.SmoothRep.Admissible p ρ}

open Ordinary (temperedDual)

/-- The provisional measurable structure from the Plancherel statement. -/
instance instMeasurableSpaceTemperedDual (p : ℕ) [Fact p.Prime] :
    MeasurableSpace (temperedDual p) := ⊤

/-- The companion compact induction with its admissibility proof.
The current predicate `IsTempered` is definitionally true. -/
noncomputable def companionTempered (m : ℕ) (hm : 2 ≤ m) (χ : Extension m) :
    temperedDual 2 :=
  ⟨induced m χ, trivial, induced_admissible m (by omega) χ⟩

/-- Precision and extension indexing a single companion contribution. -/
abbrev CompanionIndex := Σ m : {m : ℕ // 2 ≤ m}, Extension m.val

/-- Each precision contributes only finitely many extensions. -/
instance instCountableCompanionIndex : Countable CompanionIndex := by
  haveI (m : {m : ℕ // 2 ≤ m}) : Finite (Extension m.val) :=
    Nat.finite_of_card_ne_zero (by rw [card_extension m.val m.property]; positivity)
  unfold CompanionIndex
  infer_instance

/-- Each companion contributes its formal degree `2^(2m-1)` as a Dirac mass.
Contributions at coincident points add with multiplicity. -/
noncomputable def discretePlancherelMeasure : Measure (temperedDual 2) :=
  Measure.sum fun i : CompanionIndex =>
    (2 : ℝ≥0∞) ^ (2 * i.1.val - 1) •
      Measure.dirac (companionTempered i.1.val i.1.property i.2)

/-- The mass of a set is the sum of the weights of all indices landing in it. -/
theorem discretePlancherelMeasure_apply (s : Set (temperedDual 2)) :
    discretePlancherelMeasure s =
      ∑' i : CompanionIndex, s.indicator (fun _ => (2 : ℝ≥0∞) ^ (2 * i.1.val - 1))
        (companionTempered i.1.val i.1.property i.2) := by
  rw [discretePlancherelMeasure, Measure.sum_apply_of_countable]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]
  simp only [Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]

/-- Add a supplied continuous part to the companion contribution.
The intended `μ_cont` comes from the unitary principal series with Harish-Chandra
density `γ |c(χ)|⁻²`. Its construction and support are open. This definition
accepts an arbitrary measure and asserts no Plancherel identity. -/
noncomputable def plancherelMeasure (μ_cont : Measure (temperedDual 2)) :
    Measure (temperedDual 2) :=
  discretePlancherelMeasure + μ_cont

end PadicPlancherelSL2.SLZ.Ordinary
