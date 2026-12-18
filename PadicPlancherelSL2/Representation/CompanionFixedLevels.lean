/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionAdmissibility

/-!
# Congruence fixed vectors for the dyadic companion

The vector supported on Hₘ is fixed at level 2m and at all deeper
levels, since the extended character is trivial on K₂ₘ.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

theorem induced_fixed_nonzero (m : ℕ) (χ : Extension m) (n : ℕ) (hn : 2 * m ≤ n) :
    ∃ v : (induced m χ).V, v ≠ 0 ∧ v ∈ G.SmoothRep.fixedSubmodule 2 (induced m χ) n := by
  obtain ⟨v, hv, hact⟩ := induced_has_eigenvector m χ
  refine ⟨v, hv, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  let a : congruence 2 (2 * m) := ⟨k, congruence_antitone 2 hn hk⟩
  have h := hact (Subgroup.inclusion (deep_le_H m) a)
  rw [extension_trivial_deep m χ, Units.val_one, one_smul] at h
  exact h

theorem induced_fixed_finrank_pos (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n : ℕ) (hn : 2 * m ≤ n) :
    0 < Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) := by
  obtain ⟨v, hv, hfix⟩ := induced_fixed_nonzero m χ n hn
  let W := G.SmoothRep.fixedSubmodule 2 (induced m χ) n
  letI : Nontrivial W := ⟨⟨⟨v, hfix⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  letI : FiniteDimensional ℂ W := induced_admissible m hm χ n
  exact Module.finrank_pos


private theorem ev_zero_of_contraction (m n r : ℕ) (hm : 1 ≤ m) (hn : n ≤ 2*m-1+2*r)
    (χ : Extension m) (f : (datum m χ).V)
    (hf : ∀ b ∈ (congruence 2 n).map (toG 2), (datum m χ).ρ b f = f)
    (g : G 2) (v w : Fin 2 → ℤ_[2]) (hv : ∃ i, v i = 1)
    (hw : ∀ k, (2 : ℤ_[2]) ^ r ∣ w k)
    (he : ∀ k, (g⁻¹).val k 0 * v 0 + (g⁻¹).val k 1 * v 1 = (w k : ℚ_[2])) :
    (datum m χ).ev g f = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := last_detecting_shear m r hm g v w hv hw he
  have hb' : b ∈ (congruence 2 n).map (toG 2) :=
    Subgroup.map_mono (congruence_antitone 2 hn) hb
  by_contra hg
  let t := Subgroup.inclusion (congruence_le_H m) a
  have hleft := (datum m χ).ev_left t g f
  change (datum m χ).ev (toG 2 a.val * g) f =
    (χ.val t : ℂ) * (datum m χ).ev g f at hleft
  rw [hab, ← SmoothCharacter.ev_act, hf b hb'] at hleft
  apply ha
  change vertexTraceCharacter 2 m m le_rfl _ a = _
  rw [← extension_apply m χ a]
  apply Units.ext
  apply mul_right_cancel₀ hg
  exact hleft.symm.trans (one_mul _).symm


/-- No extension has congruence fixed vectors below level 2m. -/
theorem induced_fixed_eq_bot (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n : ℕ) (hn : n < 2*m) :
    G.SmoothRep.fixedSubmodule 2 (induced m χ) n = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change (f : (datum m χ).V) = 0
  apply (datum m χ).ext
  intro g
  change (datum m χ).ev g f = 0
  by_cases hg : g⁻¹ ∈ (toG 2).range
  · obtain ⟨k, hk⟩ := hg
    apply ev_zero_of_contraction m n 0 hm (by omega) χ f hf g
      (fun i => if i = 0 then 1 else 0) (fun i => k.val i 0) ⟨0, by simp⟩ (by simp)
    intro i
    rw [← hk]
    simp
    rfl
  · obtain ⟨v, w, hv, _, he⟩ := contracts_primitive g⁻¹ hg
    exact ev_zero_of_contraction m n 0 hm (by omega) χ f hf g v w hv (by simp) he

theorem induced_fixed_finrank_zero (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n : ℕ) (hn : n < 2*m) :
    Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) = 0 := by
  rw [induced_fixed_eq_bot m hm χ n hn]
  simp

theorem induced_fixed_finrank_pos_iff (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) (n : ℕ) :
    0 < Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) ↔ 2*m ≤ n := by
  refine ⟨fun h => le_of_not_gt fun hn => ?_, induced_fixed_finrank_pos m hm χ n⟩
  rw [induced_fixed_finrank_zero m hm χ n hn] at h
  exact (lt_irrefl _) h

/-- The support radius can increase only every other level. -/
theorem fixed_support_sharp (m n r : ℕ) (hm : 1 ≤ m) (hn : n ≤ 2*m + 2*r + 1)
    (χ : Extension m) (f : (datum m χ).V)
    (hf : ∀ b ∈ (congruence 2 n).map (toG 2), (datum m χ).ρ b f = f)
    (g : G 2) (hg : (datum m χ).ev g f ≠ 0) :
    ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ r := by
  intro a j
  by_contra! hr
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖g.val k j‖)
    Finset.univ_nonempty
  have hmax (k) := hi k (Finset.mem_univ _)
  have hb := hr.trans_le (hmax a)
  have hp : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hc := contracts_column g⁻¹ i j
  rw [inv_inv] at hc
  obtain ⟨v, w, hv, hw, he⟩ := hc (hp.trans hb.le) hmax
  apply hg
  apply ev_zero_of_contraction m n (r+1) hm (by omega) χ f hf g v w hv _ he
  intro k
  have hlt := (hw k).trans_lt (inv_lt_inv₀ (zero_lt_one.trans (hp.trans_lt hb)) (by positivity) |>.mpr hb)
  by_cases h : w k = 0
  · rw [h]; exact dvd_zero _
  rw [PadicInt.norm_eq_zpow_neg_valuation h, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg,
    zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hlt
  have hh : w k ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (r+1)} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_eq_zpow_neg_valuation h]
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using hh

end PadicPlancherelSL2.SLZ.Ordinary
