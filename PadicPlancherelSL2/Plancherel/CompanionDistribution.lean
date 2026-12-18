/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionFixedLevels
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality

/-!
# The unramified companion contribution to the discrete distribution

Each precision m ≥ 2 contributes its degree-weighted sum over extensions.
For any test function the sum over m has finite support. No exhaustiveness
of this family in the discrete spectrum is asserted.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary
open G.SmoothRep


/-- A test fixed on the left by the level idempotent acts trivially above
the precision cutoff, even when the test has no invariance on the right. -/
theorem induced_action_vanish (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    {n : ℕ} {f : G.HeckeAlgebra 2} (hf : G.conv 2 (G.levelUnit 2 n) f = f)
    (hn : n < 2 * m) : heckeAction 2 (induced m χ) f = 0 := by
  have hz : heckeAction 2 (induced m χ) (G.levelUnit 2 n) = 0 := by
    apply LinearMap.range_eq_bot.mp
    rw [heckeAction_levelUnit_range, induced_fixed_eq_bot m hm χ n hn]
  calc
    _ = heckeAction 2 (induced m χ) (G.conv 2 (G.levelUnit 2 n) f) := by rw [hf]
    _ = 0 := by rw [heckeAction_conv, hz, zero_mul]

theorem induced_trace_vanish (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    {n : ℕ} {f : G.HeckeAlgebra 2} (hf : G.conv 2 (G.levelUnit 2 n) f = f)
    (hn : n < 2 * m) :
    distributionCharacter 2 (induced m χ) (induced_admissible m hm χ) f = 0 := by
  have h := induced_action_vanish m hm χ hf hn
  have ht : ActsAt 2 (induced m χ) f n := by
    intro v
    rw [h, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  have hz : fixedAction 2 (induced m χ) f n ht = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change heckeAction 2 (induced m χ) f v.val = 0
    rw [h, LinearMap.zero_apply]
  rw [distributionCharacter_eq _ _ _ _ _ ht, fixedTrace, hz, map_zero]

private noncomputable abbrev extensions (m : ℕ) (hm : 2 ≤ m) : Fintype (Extension m) := by
  letI : Finite (Extension m) :=
    Nat.finite_of_card_ne_zero (by rw [card_extension m hm]; positivity)
  exact Fintype.ofFinite _

/-- The contribution from this companion and precision, with weight
given by the smooth formal degree in induced_formalDegree. -/
noncomputable def precisionTerm (m : ℕ) : G.HeckeAlgebra 2 →ₗ[ℂ] ℂ :=
  if hm : 2 ≤ m then
    letI := extensions m hm
    ∑ χ : Extension m, ((2 : ℂ) ^ (2 * m - 1)) •
      distributionCharacter 2 (induced m χ) (induced_admissible m (by omega) χ)
  else 0

theorem precisionTerm_vanish (m : ℕ) {n : ℕ} {f : G.HeckeAlgebra 2}
    (hf : G.conv 2 (G.levelUnit 2 n) f = f) (hn : n < 2 * m) : precisionTerm m f = 0 := by
  unfold precisionTerm
  split
  · rename_i hm
    letI := extensions m hm
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro χ _
    rw [LinearMap.smul_apply, induced_trace_vanish m (by omega) χ hf hn, smul_zero]
  · rfl

theorem precisionTerm_levelUnit (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    precisionTerm m (G.levelUnit 2 n) =
      ((3 * 2 ^ (m - 1) * 2 ^ (2 * m - 1) * fixedCount m n : ℕ) : ℂ) := by
  letI := extensions m hm
  have hc : Fintype.card (Extension m) = 3 * 2 ^ (m - 1) := by
    rw [← Nat.card_eq_fintype_card, card_extension m hm]
  rw [precisionTerm, dif_pos hm, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul,
    induced_character_levelUnit_explicit m (by omega), Finset.sum_const,
    Finset.card_univ, hc, nsmul_eq_mul]
  push_cast
  ring

theorem precisionTerm_cutoff {n : ℕ} {f : G.HeckeAlgebra 2}
    (hf : G.conv 2 (G.levelUnit 2 n) f = f) (m : ℕ) (hm : m ∉ Finset.Icc 2 (n / 2)) :
    precisionTerm m f = 0 := by
  by_cases h : 2 ≤ m
  · rw [Finset.mem_Icc] at hm
    exact precisionTerm_vanish m hf (by omega)
  · rw [precisionTerm, dif_neg h, LinearMap.zero_apply]

theorem precisionTerm_summable (f : G.HeckeAlgebra 2) :
    Summable (fun m => precisionTerm m f) := by
  obtain ⟨n, hn, _⟩ := G.exists_levelUnit 2 f
  exact summable_of_ne_finset_zero (precisionTerm_cutoff hn)

/-- The degree-weighted character distribution for the fixed companion
over all m ≥ 2. Each test sees only finitely many terms. -/
noncomputable def companionDistribution : G.HeckeAlgebra 2 →ₗ[ℂ] ℂ where
  toFun f := ∑' m, precisionTerm m f
  map_add' f g := by
    simp only [map_add]
    exact (precisionTerm_summable f).tsum_add (precisionTerm_summable g)
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    rw [tsum_mul_left]

theorem companionDistribution_truncate {n : ℕ} {f : G.HeckeAlgebra 2}
    (hf : G.conv 2 (G.levelUnit 2 n) f = f) :
    companionDistribution f = ∑ m ∈ Finset.Icc 2 (n / 2), precisionTerm m f :=
  tsum_eq_sum (precisionTerm_cutoff hf)

/-- The complete contribution of the proven companion family on eₙ. -/
theorem companionDistribution_levelUnit (n : ℕ) :
    companionDistribution (G.levelUnit 2 n) =
      ((∑ m ∈ Finset.Icc 2 (n / 2),
        3 * 2 ^ (m - 1) * 2 ^ (2 * m - 1) * fixedCount m n : ℕ) : ℂ) := by
  have h : G.conv 2 (G.levelUnit 2 n) (G.levelUnit 2 n) = G.levelUnit 2 n :=
    (G.levelUnit_compat 2 (le_refl n)).1
  rw [companionDistribution_truncate h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m hm => precisionTerm_levelUnit m (Finset.mem_Icc.mp hm).1 n

theorem companionDistribution_small :
    companionDistribution (G.levelUnit 2 3) = 0 ∧
    companionDistribution (G.levelUnit 2 4) = 384 ∧
    companionDistribution (G.levelUnit 2 5) = 384 ∧
    companionDistribution (G.levelUnit 2 6) = 14976 ∧
    companionDistribution (G.levelUnit 2 7) = 14976 ∧
    companionDistribution (G.levelUnit 2 8) = 491136 := by
  simp only [companionDistribution_levelUnit]
  norm_num [show Finset.Icc 2 (1 : ℕ) = ∅ by decide,
    show Finset.Icc 2 (2 : ℕ) = {2} by decide,
    show Finset.Icc 2 (3 : ℕ) = {2, 3} by decide,
    show Finset.Icc 2 (4 : ℕ) = {2, 3, 4} by decide, fixedCount]

end PadicPlancherelSL2.SLZ.Ordinary
