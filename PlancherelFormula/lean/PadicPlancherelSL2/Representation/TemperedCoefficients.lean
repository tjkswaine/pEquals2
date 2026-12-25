/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Tempered

/-!
# Analytic content for temperedness (toward replacing the `IsTempered` placeholder)

`SmoothRep.IsTempered` is currently the placeholder `True`.  This file gives temperedness a
**genuine analytic definition** and proves it descends to isomorphism classes.

A bare `SmoothRep` carries no inner product or dual, but the project already models matrix
coefficients through an *invariant positive Hermitian form* `B : V → V∗` (this is exactly how
`IsDiscreteSeries` is stated).  Using the same device, a representation is **tempered** when it
admits such a form whose matrix coefficients `g ↦ B w (π g f)` lie in `L^{2+ε}(G)` for every
`ε > 0` — the Harish-Chandra / Cowling–Haagerup–Howe criterion.  This correctly distinguishes
temperedness from the discrete series: discrete-series coefficients are `L²` (strictly inside
`L^{2+ε}`), while the unitary principal series are tempered but *not* `L²`.

`isTemperedCoeff_of_equiv` shows the predicate is invariant under `Representation.Equiv`, so it is
well defined on `temperedDual` and is a legitimate candidate to replace the `True` placeholder.

Honest scope / migration.  This supplies the real *definition*; it does **not** yet replace
`SmoothRep.IsTempered := True`, because the current atoms of `temperedDual`
(`companionTempered`, `principalSeriesTempered`, `psParam`) are built with `trivial`, and
flipping the definition would require discharging temperedness for all of them:

* the **discrete** family is reachable — `IsDiscreteSeries ⟹ IsTemperedCoeff` via Cauchy–Schwarz
  boundedness of the coefficient and an `L² ∩ L^∞ ⊆ L^{2+ε}` interpolation.  The interpolation
  step (absent from Mathlib for infinite measure) is **proved here** as `memLp_two_add_of_bound`;
  the remaining assembly (the abstract Cauchy–Schwarz bound on the coefficient and extraction of
  `L²`-membership from the discrete-series integrability identity) is the next step;
* the **principal series** is the genuinely open analytic case (its coefficients are `L^{2+ε}`
  but not `L²`; the bound needs the asymptotic/exponent analysis — the Jacquet–Casselman route).

So `IsTempered := True` is deliberately untouched; this module provides the definition it should
become, together with the compatibility (`isTemperedCoeff_of_equiv`) needed to install it.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- **Analytic temperedness.**  `ρ` is tempered when it admits an invariant positive Hermitian
form `B` whose matrix coefficients `g ↦ B w (π g f)` lie in `L^{2+ε}(G)` for every `ε > 0`. -/
def SmoothRep.IsTemperedCoeff (ρ : SmoothRep p) : Prop :=
  ∃ B : ρ.V → Module.Dual ℂ ρ.V,
    (∀ w f, conj (B w f) = B f w) ∧
    (∀ f, f ≠ 0 → 0 < (B f f).re) ∧
    (∀ w f (g : G p), B (ρ.π g w) (ρ.π g f) = B w f) ∧
    (∀ (w f : ρ.V) (ε : ℝ), 0 < ε →
      MemLp (fun g => B w (ρ.π g f)) (ENNReal.ofReal (2 + ε)) (haar p))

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
