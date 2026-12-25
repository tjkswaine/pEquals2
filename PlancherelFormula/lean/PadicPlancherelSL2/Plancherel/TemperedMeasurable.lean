/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.Formula

/-!
# The character-generated σ-algebra on the tempered dual

The `temperedDual` currently carries the provisional `⊤` σ-algebra.  `⊤` makes the discrete Dirac
masses trivially measurable, but it is *too fine* for the continuous side: an embedding
`θ ↦ π(ω, θ) : ℝ → temperedDual` is almost never measurable into `⊤` (every subset is measurable,
so every preimage would have to be Borel).

The natural structure is the **character-generated σ-algebra** `temperedCharSA`: the coarsest
σ-algebra making every distribution-character evaluation `π ↦ Θ_π(f) = temperedCharacter π f`
measurable.  This is exactly the data the Plancherel integral `∫ π, Θ_π(f) ∂μ` sees.  On it,
measurability of a map into the tempered dual reduces to measurability of the pulled-back characters
(`measurable_temperedCharSA_iff`):

  `Measurable emb ↔ ∀ f, Measurable (fun a => Θ_{emb a}(f))`.

For the continuous pushforward this reduces embedding-measurability to the precise analytic
statement "`θ ↦ Θ_{I(χ_θ)}(f)` is measurable for each `f`" — the genuine remaining gap, which
needs the principal-series character as a function of the parameter.

Design notes (left open): adopting `temperedCharSA` as *the* instance would require re-establishing
measurability of the companion Dirac points used by `discretePlancherelMeasure` (measurable iff the
characters separate those points — which in turn wants `temperedDual` up to equivalence, not raw
representations).  So `temperedCharSA` is introduced as the intended structure with the reduction
proved, without yet replacing the `⊤` instance.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory MeasurableSpace

variable (p : ℕ) [Fact p.Prime]

/-- The **character-generated σ-algebra** on the tempered dual: the coarsest σ-algebra making every
distribution-character evaluation `π ↦ temperedCharacter π f` measurable. -/
@[reducible] noncomputable def temperedCharSA (p : ℕ) [Fact p.Prime] :
    MeasurableSpace (temperedDual p) :=
  ⨆ f : HeckeAlgebra p, MeasurableSpace.comap (fun π => temperedCharacter p π f) inferInstance

/-- **Measurability criterion for the character-generated σ-algebra.**  A map into the tempered dual
is measurable for `temperedCharSA` iff every character pulls back to a measurable function.
Applied to the continuous embedding `θ ↦ π(ω, θ)`, this reduces embedding-measurability to the
(open, analytic) statement that `θ ↦ Θ_{I(χ_θ)}(f)` is measurable for each `f`. -/
theorem measurable_temperedCharSA_iff {α : Type*} [mα : MeasurableSpace α]
    (emb : α → temperedDual p) :
    Measurable[mα, temperedCharSA p] emb ↔
      ∀ f : HeckeAlgebra p, Measurable (fun a => temperedCharacter p (emb a) f) := by
  rw [measurable_iff_comap_le]
  simp only [temperedCharSA, MeasurableSpace.comap_iSup, iSup_le_iff]
  refine forall_congr' fun f => ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  rfl

/-- The character evaluations are measurable for `temperedCharSA` (by construction). -/
theorem measurable_temperedCharacter (f : HeckeAlgebra p) :
    Measurable[temperedCharSA p] (fun π => temperedCharacter p π f) := by
  have h : MeasurableSpace.comap (fun π => temperedCharacter p π f) inferInstance ≤
      temperedCharSA p :=
    le_iSup (fun f => MeasurableSpace.comap (fun π => temperedCharacter p π f) inferInstance) f
  exact (comap_measurable _).mono h le_rfl

end PadicPlancherelSL2.G
