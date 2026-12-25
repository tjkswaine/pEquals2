/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.CompanionPlancherelMeasure
import PadicPlancherelSL2.Plancherel.PlancherelMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The companion character integral

The atomic measure uses only levels at least two. The character distribution sums over
all levels, with zero weights below two. We compare the indices before passing to the
tempered dual, so the calculation retains multiplicities even at coincident atoms.
This computes the companion contribution without asserting exhaustion or inversion.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

open G MeasureTheory

/-- Forget the level bound to index the same term in the distribution. -/
private def includeLevel : CompanionIndex ↪ companionIndex where
  toFun i := ⟨i.1.val, i.2⟩
  inj' := by
    rintro ⟨⟨m, hm⟩, χ⟩ ⟨⟨n, hn⟩, ψ⟩ h
    change (⟨m, χ⟩ : companionIndex) = ⟨n, ψ⟩ at h
    cases h
    rfl

private theorem companionTerm_includeLevel (f : HeckeAlgebra 2) (i : CompanionIndex) :
    companionTerm (includeLevel i) f =
      (2 : ℂ) ^ (2 * i.1.val - 1) * temperedCharacter 2
        (companionTempered i.1.val i.1.property i.2) f := by
  rcases i with ⟨⟨m, hm⟩, χ⟩
  change companionTerm ⟨m, χ⟩ f = _
  simp only [companionTerm, companionFormalDegree, companionCharacter, if_pos hm,
    dif_pos (one_le_two.trans hm)]
  rfl

/-- For every Hecke function the weighted character norms are summable, by the
finite precision cutoff for the companion distribution. -/
theorem integrable_temperedCharacter_discretePlancherelMeasure (f : HeckeAlgebra 2) :
    Integrable (fun π => temperedCharacter 2 π f) discretePlancherelMeasure := by
  unfold discretePlancherelMeasure
  refine integrable_sum_dirac (fun _ => by finiteness) ?_
  refine ((companionTerm_summable f).comp_injective includeLevel.injective).norm.congr fun i => ?_
  simp only [Function.comp_apply, companionTerm_includeLevel, norm_mul, norm_pow,
    Complex.norm_two, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Each companion atom contributes its formal degree times its tempered character. -/
theorem integral_discretePlancherelMeasure_eq_tsum (f : HeckeAlgebra 2) :
    (∫ π, temperedCharacter 2 π f ∂discretePlancherelMeasure) =
      ∑' i : CompanionIndex, (2 : ℂ) ^ (2 * i.1.val - 1) * temperedCharacter 2
        (companionTempered i.1.val i.1.property i.2) f := by
  rw [discretePlancherelMeasure, integral_sum_measure
    (integrable_temperedCharacter_discretePlancherelMeasure f)]
  refine tsum_congr fun i => ?_
  rw [integral_smul_measure, integral_dirac, Complex.real_smul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- The character integral of the companion measure is the existing companion distribution. -/
theorem integral_discretePlancherelMeasure_eq_companionDistribution (f : HeckeAlgebra 2) :
    (∫ π, temperedCharacter 2 π f ∂discretePlancherelMeasure) = companionDistribution f := by
  rw [integral_discretePlancherelMeasure_eq_tsum, companionDistribution_eq_tsum]
  refine (tsum_congr fun i => (companionTerm_includeLevel f i).symm).trans
    (includeLevel.injective.tsum_eq (f := fun π => companionTerm π f) ?_)
  intro π hπ
  have hm : 2 ≤ π.1 := by
    by_contra h
    exact (Function.mem_support.mp hπ) (companionTerm_of_lt h f)
  exact ⟨⟨⟨π.1, hm⟩, π.2⟩, rfl⟩

end PadicPlancherelSL2.SLZ.Ordinary
