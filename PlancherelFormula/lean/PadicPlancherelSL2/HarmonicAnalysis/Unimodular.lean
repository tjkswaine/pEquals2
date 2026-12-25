/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.Hecke
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Unimodularity of SL₂ over the p-adic field
-/

namespace PadicPlancherelSL2.G
open MeasureTheory Matrix
open scoped NNReal
variable (p : ℕ) [Fact p.Prime]

private theorem trace_zero_char (δ : G p →* ℝ≥0) (g : G p)
    (h : g.val 0 0 + g.val 1 1 = 0) : δ g = 1 := by
  have ht : g.val 1 1 = -g.val 0 0 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hd := g.property
  rw [det_fin_two, ht] at hd
  have hs : g * g = -1 := by
    apply Subtype.ext
    change g.val * g.val = -(1 : Matrix (Fin 2) (Fin 2) ℚ_[p])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ht]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ δ g from zero_le) (show 4 ≠ (0 : ℕ) by decide)).mp
  rw [← map_pow, show (4 : ℕ) = 2 + 2 by decide, pow_add, sq, hs, neg_mul_neg, one_mul, map_one]

private theorem big_cell_char (δ : G p →* ℝ≥0) (g : G p) (hc : g.val 1 0 ≠ 0) :
    δ g = 1 := by
  let t := -(g.val 0 0 + g.val 1 1) / g.val 1 0
  let u : G p := SpecialLinearGroup.transvection zero_ne_one t
  have hu : δ u = 1 := by
    have hcmt (a b : G p) : δ (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, mul_right_comm (δ a) (δ b), ← map_mul,
        mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
    unfold u
    rw [← commutator_diag2_transvection (2 : ℚ_[p]) (by norm_num) (t / 3) t (by ring),
      commutatorElement_def, hcmt]
  have hz : (u * g).val 0 0 + (u * g).val 1 1 = 0 := by
    simp [u, SpecialLinearGroup.transvection_coe, mul_apply, Fin.sum_univ_two, single_apply, t]
    field_simp
    ring
  simpa only [map_mul, hu, one_mul] using trace_zero_char p δ _ hz

/-- The open Bruhat cell reduces to trace zero by one transvection. A Weyl
element takes every upper triangular matrix into that cell. -/
theorem positive_character_trivial (δ : G p →* ℝ≥0) (g : G p) : δ g = 1 := by
  by_cases h : g.val 1 0 = 0
  · let w : G p := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
    have hw : δ w = 1 := trace_zero_char p δ w (by simp [w])
    have ha : g.val 0 0 ≠ 0 := by
      intro hz
      have hd := g.property
      rw [det_fin_two, h, hz] at hd
      simp at hd
    have hc : (w * g).val 1 0 ≠ 0 := by simp [w, mul_apply, Fin.sum_univ_two, ha]
    simpa only [map_mul, hw, one_mul] using big_cell_char p δ _ hc
  · exact big_cell_char p δ g h

/-- The normalized left Haar measure is also right invariant. -/
instance haar_right : (haar p).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    letI := locallyCompact p
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change Measure.modularCharacter g • haar p = _
    rw [positive_character_trivial, one_smul]

end PadicPlancherelSL2.G
