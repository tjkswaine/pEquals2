/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Tempered

/-!
# Tempered matrix coefficients

`isTemperedCoeff_of_equiv` transports the invariant Hermitian form and the coefficient
bounds along an isomorphism of smooth representations. The interpolation lemma
`memLp_two_add_of_bound` supplies the integrability step for discrete series.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Coefficient formulation of the temperedness required by `TemperedRep`. -/
abbrev SmoothRep.IsTemperedCoeff (ρ : SmoothRep p) : Prop := SmoothRep.IsTempered p ρ

/-- Analytic temperedness is invariant under representation isomorphism, hence descends to
`temperedDual`.  The invariant form is transported along the equivalence. -/
theorem isTemperedCoeff_of_equiv {ρ σ : SmoothRep p} (e : ρ.π.Equiv σ.π)
    (h : ρ.IsTemperedCoeff) : σ.IsTemperedCoeff := by
  obtain ⟨B, hherm, hpos, hinv, hLp⟩ := h
  set s := e.symm.toLinearEquiv with hs
  have hcomm : ∀ (g : G p) (y : σ.V), s (σ.π g y) = ρ.π g (s y) := by
    intro g y
    simpa only [hs, ← Representation.Equiv.toLinearEquiv_apply] using
      e.symm.toIntertwiningMap.isIntertwining _ _ g y
  refine ⟨fun w => (B (s w)).comp s.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro w f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact hherm (s w) (s f)
  · intro f hf
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact hpos (s f) (fun he => hf (s.injective (by simpa using he)))
  · intro w f g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hcomm]
    exact hinv (s w) (s f) g
  · intro w f ε hε
    have key : (fun g => ((B (s w)).comp s.toLinearMap) (σ.π g f))
        = (fun g => B (s w) (ρ.π g (s f))) := by
      funext g
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hcomm]
    rw [key]
    exact hLp (s w) (s f) ε hε

open scoped ENNReal in
/-- Pointwise bound underlying the `L² ∩ L^∞ ⊆ L^{2+ε}` interpolation: if `x ≤ M < ⊤` and
`0 ≤ ε`, then `x^{2+ε} ≤ M^ε · x²`. -/
private theorem enorm_rpow_two_add_le {x M : ℝ≥0∞} {ε : ℝ} (hε : 0 ≤ ε) (hx : x ≤ M)
    (hM : M ≠ ⊤) : x ^ (2 + ε) ≤ M ^ ε * x ^ (2 : ℝ) := by
  have hxtop : x ≠ ⊤ := (lt_of_le_of_lt hx (lt_top_iff_ne_top.mpr hM)).ne
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    rw [ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  · rw [ENNReal.rpow_add 2 ε hx0 hxtop, mul_comm]
    gcongr

/-- **`L² ∩ L^∞ ⊆ L^{2+ε}` on an arbitrary measure.**  A bounded `L²` function lies in `L^{2+ε}`
for every `ε > 0`.  (Mathlib's exponent-monotonicity needs a finite measure; this bounded version
holds for the infinite Haar measure and is the interpolation step of the discrete-series
temperedness discharge.) -/
theorem memLp_two_add_of_bound {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {M : ℝ} (h2 : MemLp f 2 μ) (hb : ∀ x, ‖f x‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) : MemLp f (ENNReal.ofReal (2 + ε)) μ := by
  refine ⟨h2.1, ?_⟩
  have hp : (ENNReal.ofReal (2 + ε)).toReal = 2 + ε := ENNReal.toReal_ofReal (by linarith)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) (by simp), hp]
  calc ∫⁻ a, ‖f a‖ₑ ^ (2 + ε) ∂μ
      ≤ ∫⁻ a, (ENNReal.ofReal M) ^ ε * ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_mono fun a => enorm_rpow_two_add_le hε.le ?_ ENNReal.ofReal_ne_top
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb a)
    _ = (ENNReal.ofReal M) ^ ε * ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hε.le ENNReal.ofReal_ne_top)
    _ < ⊤ := by
        refine ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hε.le ENNReal.ofReal_ne_top) ?_
        have h := h2.2
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)] at h
        simpa using h

end PadicPlancherelSL2.G
