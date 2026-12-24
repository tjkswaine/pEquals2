/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.Formula

/-!
# Decomposition and exhaustion scaffolding for the Plancherel formula

This file develops the honest logical scaffolding supporting the two open analytic steps of the
Plancherel capstone: the **discrete + continuous decomposition** of the Plancherel measure (toward
the identity itself) and **spectral exhaustion** (that the listed tempered families account for the
whole tempered dual).  Nothing here proves the Plancherel formula; it provides the *reductions*
against the real objects `IsPlancherelMeasure`, `temperedCharacter`, and `evalOne`.

## Decomposition (support for the identity)

The Plancherel measure splits as `μ_Pl = μ_disc + μ_cont`.  `isPlancherelMeasure_add_iff` shows the
Plancherel identity for a sum of measures is exactly the sum of the two contributions (given
integrability of the characters), and `plancherelFormula_of_decomposition` packages this as:
*to prove the Plancherel formula it suffices to exhibit a discrete and a continuous measure whose
character integrals sum to `f(e)`.*  The discrete contribution is the part already carried out
(the companion atomic Plancherel measure); the continuous contribution is the open principal-series
density step.

## Exhaustion

`IsSpectrallyExhaustive S` says every Plancherel measure assigns zero mass outside `S` — the
measure-theoretic content of "the family `S` exhausts the tempered support".  Instantiating `S` with
the actual discrete + principal-series families and proving exhaustion is the open step.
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

/-- The whole tempered dual is trivially exhaustive (sanity check that the predicate is well-formed
and non-vacuous): its complement is empty, of measure zero. -/
theorem isSpectrallyExhaustive_univ : IsSpectrallyExhaustive p (Set.univ) := by
  intro μ _
  simp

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

end G

end PadicPlancherelSL2
