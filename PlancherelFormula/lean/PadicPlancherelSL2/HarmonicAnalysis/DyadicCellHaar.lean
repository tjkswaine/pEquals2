/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.IntervalCases

/-!
# Additive Haar measure on the dyadic open cell

The intertwining integral and the principal-series coefficient estimates use the same
normalization and ball volumes on ℚ₂.
-/

noncomputable section

namespace PadicPlancherelSL2.G.PrincipalSeries.GindikinKarpelevich

open MeasureTheory MeasureTheory.Measure

scoped instance : MeasurableSpace ℚ_[2] := borel _
scoped instance : BorelSpace ℚ_[2] := ⟨rfl⟩

private def unitBall : TopologicalSpace.PositiveCompacts ℚ_[2] :=
  ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩⟩

/-- Additive Haar measure on the open cell coordinate, with ℤ₂ of mass one. -/
abbrev cellHaar : Measure ℚ_[2] := addHaarMeasure unitBall

/-- The ball of radius `2^n` in the open cell coordinate. -/
def D (n : ℤ) := Metric.closedBall (0 : ℚ_[2]) (2 ^ n)

lemma mem_D {x : ℚ_[2]} {n : ℤ} : x ∈ D n ↔ ‖x‖ ≤ 2 ^ n := by
  simp [D]

lemma nested (n : ℤ) : D n ⊆ D (n + 1) :=
  Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma shell_iff {n : ℤ} {x : ℚ_[2]} :
    x ∈ D (n + 1) \ D n ↔ ‖x‖ = 2 ^ (n + 1) := by
  have h := Padic.norm_le_pow_iff_norm_lt_pow_add_one x n
  norm_num at h
  rw [Set.mem_sdiff, mem_D, mem_D, h, not_lt, le_antisymm_iff]

private lemma unit_sub_one {y : ℚ_[2]} (hy : ‖y‖ = 1) : ‖y - 1‖ < 1 := by
  let a : ℤ_[2] := ⟨y, hy.le⟩
  have h := a.norm_sub_zmodRepr_lt_one
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h
  change ‖y - (a.zmodRepr : ℚ_[2])‖ < 1 at h
  have ha := a.zmodRepr_lt_p
  interval_cases a.zmodRepr <;> simp_all

-- Over ℚ₂ each shell is a single translate of the preceding ball.
lemma shell_volume (n : ℤ) : cellHaar.real (D (n + 1) \ D n) = cellHaar.real (D n) := by
  let t := (2 : ℚ_[2]) ^ (-(n + 1))
  have ht : ‖t‖ = 2 ^ (n + 1) := by
    simpa only [t, Nat.cast_ofNat, neg_neg] using Padic.norm_p_zpow (p := 2) (-(n + 1))
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [ht]; exact zpow_pos (by norm_num) _)
  have he : D (n + 1) \ D n = (fun x => x + -t) ⁻¹' D n := by
    ext x
    have h := Padic.norm_le_pow_iff_norm_lt_pow_add_one (x - t) n
    norm_num at h
    rw [shell_iff, Set.mem_preimage, mem_D, ← sub_eq_add_neg, h, ← ht]
    constructor
    · intro hx
      have hu := unit_sub_one (y := x / t) (by
        rw [norm_div, hx, div_self (norm_ne_zero_iff.mpr ht0)])
      rw [div_sub_one ht0, norm_div, div_lt_one (norm_pos_iff.mpr ht0)] at hu
      exact hu
    exact Padic.norm_eq_of_norm_sub_lt_right
  rw [he, measureReal_def, measure_preimage_add_right, measureReal_def]

lemma volume_D (n : ℤ) : cellHaar.real (D n) = 2 ^ n := by
  have step (m : ℤ) : cellHaar.real (D (m + 1)) = cellHaar.real (D m) * 2 := by
    have h := shell_volume m
    rw [measureReal_sdiff (nested m) measurableSet_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne] at h
    linarith
  induction n using Int.induction_on with
  | zero =>
    simp only [D, zpow_zero, measureReal_def]
    rw [show cellHaar (Metric.closedBall 0 1) = 1 from addHaarMeasure_self, ENNReal.toReal_one]
  | succ i ih => rw [step, ih, zpow_add₀ (by norm_num), zpow_one]
  | pred i ih =>
    have h := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub₀ (by norm_num), zpow_one]
    linarith

end PadicPlancherelSL2.G.PrincipalSeries.GindikinKarpelevich
