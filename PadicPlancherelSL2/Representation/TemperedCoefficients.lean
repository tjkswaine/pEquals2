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
  boundedness of the coefficient and an `L² ∩ L^∞ ⊆ L^{2+ε}` interpolation (the interpolation
  lemma is not yet in Mathlib here, so this discharge is left as the next step);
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

end PadicPlancherelSL2.G
