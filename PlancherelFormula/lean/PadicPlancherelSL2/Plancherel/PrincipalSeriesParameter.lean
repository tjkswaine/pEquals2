/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.ContinuousPushforward
import PadicPlancherelSL2.Plancherel.TemperedMeasurable
import PadicPlancherelSL2.Representation.GindikinKarpelevich

/-!
# The unramified principal-series parameter map (a fragment of #3)

The continuous Plancherel measure lives on the angle `θ ∈ [0, π]`, and to become the continuous
part of the spectral measure it must be transported to the tempered dual along the actual
parameter map `θ ↦ I(χ_θ)`.  Earlier (`ContinuousPushforward`) this map was an *abstract* embedding
`emb : ℝ → temperedDual`.  Here we build the concrete map.

* `unramifiedChar θ : UnitaryChar 2` — the unramified unitary character `a ↦ exp(iθ·v₂(a))` of
  `ℚ₂ˣ` (continuous via `v₂(a) = −log₂‖a‖`).
* `unramifiedChar_isUnramified` / `parameter_unramifiedChar` — it is unramified, with torus
  parameter `χ_θ(2) = exp(iθ)`, so it lands in the regular regime where
  `GindikinKarpelevich.principalSeries_isIrreducible` gives irreducibility (for `θ ∉ πℤ`).
* `psParam θ := principalSeriesTempered (unramifiedChar θ)` — the concrete point of the tempered
  dual, and `continuousTemperedMeasure psParam` the concrete candidate continuous measure.
* `measurable_psParam_iff` reduces measurability of this map (for the character-generated
  σ-algebra) to the single analytic statement `PrincipalSeriesCharMeasurable`: that each
  `θ ↦ Θ_{I(χ_θ)}(f)` is measurable.  That statement is isolated as the explicit open input.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory Real

/-- The real-valued `2`-adic valuation on a unit equals `−log₂‖a‖`. -/
theorem valuation_eq_neg_logb (a : ℚ_[2]ˣ) :
    ((Padic.valuation (a : ℚ_[2])) : ℝ) = - Real.logb 2 ‖(a : ℚ_[2])‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation a.ne_zero, Nat.cast_ofNat,
    show ((2 : ℝ) ^ (-(a : ℚ_[2]).valuation)) =
      (2 : ℝ) ^ (((-(a : ℚ_[2]).valuation : ℤ)) : ℝ) from (Real.rpow_intCast _ _).symm,
    Real.logb_rpow (by norm_num) (by norm_num)]
  push_cast; ring

/-- `a ↦ (v₂(a) : ℝ)` is continuous on the units: it equals `−log₂‖a‖`. -/
theorem continuous_realValuation :
    Continuous (fun a : ℚ_[2]ˣ => (Padic.valuation (a : ℚ_[2]) : ℝ)) := by
  simp only [valuation_eq_neg_logb]
  exact (Real.continuousOn_logb.comp_continuous
    (continuous_norm.comp Units.continuous_val) fun a => by
      simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact norm_ne_zero_iff.mpr a.ne_zero).neg

/-- The **unramified unitary character** `χ_θ` of `ℚ₂ˣ` with torus parameter `exp(iθ)`:
`χ_θ(a) = exp(i θ · v₂(a))`, where `v₂` is the `2`-adic valuation. -/
noncomputable def unramifiedChar (θ : ℝ) : UnitaryChar 2 where
  toFun a := Circle.exp (θ * (Padic.valuation (a : ℚ_[2]) : ℝ))
  map_one' := by simp [Units.val_one, Padic.valuation_one]
  map_mul' a b := by
    simp only [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, Int.cast_add]
    rw [mul_add, Circle.exp_add]
  continuous_toFun :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_realValuation)

@[simp] theorem unramifiedChar_apply (θ : ℝ) (a : ℚ_[2]ˣ) :
    unramifiedChar θ a = Circle.exp (θ * (Padic.valuation (a : ℚ_[2]) : ℝ)) := rfl

/-- `χ_θ` is unramified: it is trivial on the units of the valuation ring (valuation `0`). -/
theorem unramifiedChar_isUnramified (θ : ℝ) :
    PrincipalSeries.IsUnramified (unramifiedChar θ) := by
  intro a ha
  have hv : Padic.valuation (a : ℚ_[2]) = 0 := by
    have h := valuation_eq_neg_logb a
    rw [ha, Real.logb_one, neg_zero] at h
    exact_mod_cast h
  simp [unramifiedChar_apply, hv]

/-- The torus parameter of `χ_θ` is `exp(iθ)` (value at the uniformizer `2`, `v₂(2) = 1`). -/
@[simp] theorem parameter_unramifiedChar (θ : ℝ) :
    PrincipalSeries.GindikinKarpelevich.parameter (unramifiedChar θ) = Circle.exp θ := by
  rw [PrincipalSeries.GindikinKarpelevich.parameter, unramifiedChar_apply]
  norm_num [Padic.valuation_p]

/-- The entire unramified unitary family, including the exceptional angles. -/
theorem unramifiedChar_isTemperedCoeff (θ : ℝ) :
    SmoothRep.IsTemperedCoeff (principalSeries 2 (unramifiedChar θ)) :=
  principalSeries_isTemperedCoeff _

/-- The **concrete principal-series parameter map** `θ ↦ I(χ_θ)` into the tempered dual. -/
noncomputable def psParam (θ : ℝ) : temperedDual 2 :=
  principalSeriesTempered (unramifiedChar θ)

/-- **The open analytic measurability input:** the principal-series character is a measurable
function of the parameter `θ`, for every Hecke test.  This is the genuine remaining analytic
step; it is not proved here. -/
def PrincipalSeriesCharMeasurable : Prop :=
  ∀ f : HeckeAlgebra 2, Measurable (fun θ : ℝ => temperedCharacter 2 (psParam θ) f)

/-- **Measurability of the concrete parameter map reduces to `PrincipalSeriesCharMeasurable`.**
For the character-generated σ-algebra, the map `θ ↦ I(χ_θ)` is measurable exactly when each
pulled-back character `θ ↦ Θ_{I(χ_θ)}(f)` is measurable.  This is the concrete instance of
`measurable_temperedCharSA_iff` at the actual unramified parameter family. -/
theorem measurable_psParam_iff :
    Measurable[inferInstance, temperedCharSA 2] psParam ↔ PrincipalSeriesCharMeasurable :=
  measurable_temperedCharSA_iff 2 psParam

end PadicPlancherelSL2.G
