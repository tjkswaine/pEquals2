/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.TemperedCoefficients
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction

/-!
# Discrete series are tempered

`IsDiscreteSeries ρ ⟹ IsTemperedCoeff ρ`: a square-integrable representation is tempered.

The invariant positive form `B` witnessing the discrete series is reused as the tempered form.
Its matrix coefficients `g ↦ B w (ρ.π g f)` are:

* **bounded**, by Cauchy–Schwarz for the positive Hermitian form `B` together with invariance
  (`‖B w (ρ.π g f)‖² ≤ (B w w).re · (B f f).re`, constant in `g`);
* **`L²`**, directly from the discrete-series integrability identity;
* **locally constant** (hence a.e.-strongly-measurable), by smoothness of `f`.

A bounded `L²` function lies in `L^{2+ε}` for every `ε > 0` (`memLp_two_add_of_bound`), which is
exactly the temperedness criterion `IsTemperedCoeff`.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Cauchy–Schwarz for an abstract positive Hermitian form `B` (built as a
`PreInnerProductSpace.Core`). -/
private theorem form_cauchySchwarz {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : V → Module.Dual ℂ V) (hconj : ∀ w f, conj (B w f) = B f w)
    (hpos : ∀ f, f ≠ 0 → 0 < (B f f).re) (w x : V) :
    ‖B w x‖ ^ 2 ≤ (B w w).re * (B x x).re := by
  letI c : PreInnerProductSpace.Core ℂ V :=
    { inner := fun w f => B w f
      conj_inner_symm := fun a b => hconj b a
      re_inner_nonneg := fun y => by
        rcases eq_or_ne y 0 with rfl | hy
        · simp [(B 0).map_zero]
        · exact (hpos y hy).le
      add_left := fun x y z => by
        rw [show B (x + y) z = conj (B z (x + y)) from (hconj _ _).symm, map_add,
          show B x z = conj (B z x) from (hconj _ _).symm,
          show B y z = conj (B z y) from (hconj _ _).symm, map_add]
      smul_left := fun x y r => by
        rw [show B (r • x) y = conj (B y (r • x)) from (hconj _ _).symm, map_smul, smul_eq_mul,
          map_mul, show B x y = conj (B y x) from (hconj _ _).symm] }
  have h : ‖B w x‖ * ‖B x w‖ ≤ (B w w).re * (B x x).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) w x
  have hs : ‖B x w‖ = ‖B w x‖ := by rw [← hconj w x, RCLike.norm_conj]
  rw [hs, ← pow_two] at h
  exact h

/-- **Discrete series are tempered.**  The discrete-series invariant form witnesses temperedness:
its matrix coefficients are bounded (Cauchy–Schwarz + invariance) and `L²`, hence `L^{2+ε}`. -/
theorem isTemperedCoeff_of_isDiscreteSeries (ρ : SmoothRep p)
    (h : ρ.IsDiscreteSeries) : ρ.IsTemperedCoeff := by
  obtain ⟨_, B, _, hconj, hpos, hinv, _, hrest⟩ := h
  refine ⟨B, hconj, hpos, hinv, ?_⟩
  have hnn : ∀ v : ρ.V, 0 ≤ (B v v).re := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [(B 0).map_zero]; simp
    · exact (hpos v hv).le
  intro w f ε hε
  set c : G p → ℂ := fun g => B w (ρ.π g f) with hc
  -- a.e.-strongly-measurable from local constancy
  have hmeas : AEStronglyMeasurable c (haar p) :=
    ((SmoothRep.orbit_locallyConstant p ρ f).comp (B w)).continuous.aestronglyMeasurable
  -- L²: from the discrete-series integrability identity (u = w, h = f)
  have hsq : Integrable (fun g => ‖c g‖ ^ 2) (haar p) :=
    (hrest f w f w).1.re.congr (by
      filter_upwards with g
      rw [RCLike.mul_conj]; norm_cast)
  have hL2 : MemLp c 2 (haar p) := (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
  -- boundedness via Cauchy–Schwarz and invariance
  have hbound : ∀ g, ‖c g‖ ≤ Real.sqrt ((B w w).re * (B f f).re) := by
    intro g
    have hcs : ‖c g‖ ^ 2 ≤ (B w w).re * (B f f).re :=
      calc ‖c g‖ ^ 2 ≤ (B w w).re * (B (ρ.π g f) (ρ.π g f)).re :=
            form_cauchySchwarz B hconj hpos w (ρ.π g f)
        _ = (B w w).re * (B f f).re := by rw [hinv f f g]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (hnn w) (hnn f))).mpr hcs
  exact memLp_two_add_of_bound hL2 hbound ε hε

end PadicPlancherelSL2.G
