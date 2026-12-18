/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionAdmissibility
import PadicPlancherelSL2.GroupTheory.DyadicBox

/-!
# Congruence fixed vectors for the dyadic companion

Fixed vectors first occur at level 2m. A sharp support bound and
triangular representatives give the dimension at every level.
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


private theorem ev_zero_of_contraction (m n r : ℕ) (hm : 1 ≤ m) (hn : n ≤ 2 * m - 1 + 2 * r)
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
    (n : ℕ) (hn : n < 2 * m) :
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
    (n : ℕ) (hn : n < 2 * m) :
    Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) = 0 := by
  rw [induced_fixed_eq_bot m hm χ n hn]
  simp

theorem induced_fixed_finrank_pos_iff (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) (n : ℕ) :
    0 < Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) ↔ 2 * m ≤ n := by
  refine ⟨fun h => le_of_not_gt fun hn => ?_, induced_fixed_finrank_pos m hm χ n⟩
  rw [induced_fixed_finrank_zero m hm χ n hn] at h
  exact (lt_irrefl _) h

/-- The support radius can increase only every other level. -/
theorem fixed_support_sharp (m n r : ℕ) (hm : 1 ≤ m) (hn : n ≤ 2 * m + 2 * r + 1)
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
  have hlt := (hw k).trans_lt
    (inv_lt_inv₀ (zero_lt_one.trans (hp.trans_lt hb)) (by positivity) |>.mpr hb)
  by_cases h : w k = 0
  · rw [h]; exact dvd_zero _
  rw [PadicInt.norm_eq_zpow_neg_valuation h, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg,
    zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hlt
  have hh : w k ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (r+1)} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_eq_zpow_neg_valuation h]
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using hh

open DyadicBox

/-- The translate supported on Hₘg takes value one at g. -/
private noncomputable def atCoset (m : ℕ) (χ : Extension m) (g : G 2) : (datum m χ).V :=
  (datum m χ).ρ g⁻¹ (datum m χ).single

private theorem atCoset_fixed {m n r : ℕ} (χ : Extension m) (hn : 2 * m + 2 * r ≤ n)
    {g : G 2} (hg : InBox r g) :
    atCoset m χ g ∈ G.SmoothRep.fixedSubmodule 2 (induced m χ) n := by
  intro b hb
  let D := datum m χ
  have h := conjugate_mem hg hn hb
  obtain ⟨k, hk, he⟩ := h
  let a := Subgroup.inclusion (deep_le_H m) (⟨k, hk⟩ : congruence 2 (2 * m))
  have hχ : D.χ a = 1 := extension_trivial_deep m χ ⟨k, hk⟩
  have hact : D.ρ (toG 2 k) D.single = D.single := by
    have ha := D.act_single a
    rw [hχ, Units.val_one, one_smul] at ha
    exact ha
  change D.ρ b (D.ρ g⁻¹ D.single) = D.ρ g⁻¹ D.single
  have he' : b * g⁻¹ = g⁻¹ * toG 2 k := by rw [he, ← mul_assoc, inv_mul_cancel_left]
  rw [← Module.End.mul_apply, ← map_mul, he', map_mul, Module.End.mul_apply, hact]

private noncomputable def point (r : ℕ) {S : Set (SLZ 2)}
    (i : S × Label (2 * r)) : G 2 := toG 2 i.1.val * rep r i.2

private theorem point_covers {m r : ℕ} {S : Set (SLZ 2)}
    (hs : Subgroup.IsComplement (H m : Set (SLZ 2)) S)
    {g : G 2} (hg : InBox r g) :
    ∃ (a : H m) (i : S × Label (2 * r)), g = toG 2 a.val * point r i := by
  obtain ⟨s, k, hk⟩ := decompose hg
  obtain ⟨⟨a, b⟩, h⟩ := hs.2 k
  change a.val * b.val = k at h
  exact ⟨a, ⟨b, s⟩, by rw [hk, ← h, map_mul, mul_assoc]; rfl⟩

private theorem point_unique {m r : ℕ} {S : Set (SLZ 2)}
    (hs : Subgroup.IsComplement (H m : Set (SLZ 2)) S)
    (i j : S × Label (2 * r)) (he : point r i * (point r j)⁻¹ ∈ (H m).map (toG 2)) :
    i = j := by
  obtain ⟨a, ha, he⟩ := he
  have he' : toG 2 a * point r j = point r i := by rw [he, inv_mul_cancel_right]
  unfold point at he'
  rw [← mul_assoc, ← map_mul] at he'
  have ht : j.2 = i.2 := by
    apply rep_unique (i.1.val⁻¹ * (a * j.1.val))
    rw [map_mul, map_inv, mul_assoc, he', inv_mul_cancel_left]
  rw [ht] at he'
  have hk := toG_injective 2 (mul_right_cancel he')
  have hp : ((⟨a, ha⟩ : H m), j.1) = ((1 : H m), i.1) :=
    hs.1 (show a * j.1.val = (1 : SLZ 2) * i.1.val by rw [hk, one_mul])
  exact Prod.ext (congrArg Prod.snd hp.symm) ht.symm

/-- Each left Hₘ-orbit in the support box contributes one independent coordinate. -/
theorem induced_fixed_finrank_band (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n r : ℕ) (hlo : 2 * m + 2 * r ≤ n) (hhi : n ≤ 2 * m + 2 * r + 1) :
    Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) =
      2 ^ (2 * m - 1) * (2 ^ (2 * r + 1) - 1) := by
  classical
  obtain ⟨S, hs, _⟩ := (H m).exists_isComplement_right 1
  have hidx : (H m).index = 2 ^ (2 * m - 1) := ellipticTorus_preimage_index m hm
  haveI : (H m).FiniteIndex := ⟨by rw [hidx]; positivity⟩
  haveI : Finite S := hs.finite_right_iff.mpr inferInstance
  letI : Fintype S := Fintype.ofFinite S
  let I := S × Label (2 * r)
  let D := datum m χ
  let W := G.SmoothRep.fixedSubmodule 2 (induced m χ) n
  let E : W →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i : I => (D.ev (point r i)).comp W.subtype
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).mpr
    intro f hf
    apply Subtype.ext
    apply D.ext
    intro g
    let v : D.V := f.val
    change D.ev g v = 0
    by_contra hg
    have hfix : ∀ b ∈ (congruence 2 n).map (toG 2), D.ρ b v = v := f.property
    have hbox := fixed_support_sharp m n r hm hhi χ v hfix g hg
    obtain ⟨a, i, hgi⟩ := point_covers hs (r := r) hbox
    have hz : D.ev (point r i) v = 0 := congrFun hf i
    apply hg
    rw [hgi]
    exact (D.ev_left a _ _).trans (by rw [hz, mul_zero])
  have hsurj : Function.Surjective E := by
    let b (i : I) : W := ⟨atCoset m χ (point r i),
      atCoset_fixed χ hlo (integral_mul i.1.val (inBox_rep r i.2))⟩
    have hdiag (i : I) : E (b i) i = 1 := by
      change D.ev (point r i) (D.ρ (point r i)⁻¹ D.single) = 1
      rw [SmoothCharacter.ev_act, mul_inv_cancel, SmoothCharacter.ev_single_one]
    have hoff (i j : I) (hij : i ≠ j) : E (b j) i = 0 := by
      change D.ev (point r i) (D.ρ (point r j)⁻¹ D.single) = 0
      rw [SmoothCharacter.ev_act]
      exact D.ev_single_zero (fun h => hij (point_unique hs i j h))
    intro F
    refine ⟨∑ i : I, F i • b i, ?_⟩
    funext i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Pi.smul_apply, hdiag, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [map_smul, Pi.smul_apply, hoff i j hji.symm, smul_zero]
    · simp
  have hr := (LinearEquiv.ofBijective E ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_prod, hs.card_right,
    hidx, card_label] at hr
  exact hr

/-- Dimension of the companion fixed space, including the vanishing range. -/
def fixedCount (m n : ℕ) : ℕ :=
  if n < 2 * m then 0 else
    2 ^ (2 * m - 1) * (2 ^ (2 * ((n - 2 * m) / 2) + 1) - 1)

theorem induced_fixed_finrank (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) (n : ℕ) :
    Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) = fixedCount m n := by
  unfold fixedCount
  split
  · exact induced_fixed_finrank_zero m hm χ n ‹_›
  · exact induced_fixed_finrank_band m hm χ n _ (by omega) (by omega)

theorem induced_fixed_first (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) :
    Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) (2 * m)) =
      2 ^ (2 * m - 1) := by
  rw [induced_fixed_finrank m hm χ]
  simp [fixedCount]

theorem induced_character_levelUnit_explicit (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n : ℕ) :
    G.SmoothRep.distributionCharacter 2 (induced m χ) (induced_admissible m hm χ)
      (G.levelUnit 2 n) = (fixedCount m n : ℂ) := by
  rw [induced_character_levelUnit m hm χ n, induced_fixed_finrank m hm χ]

/-- The first nonzero fixed level distinguishes the precision of the induction. -/
theorem level_eq_of_induced_equiv {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {χ : Extension m} {θ : Extension k} (e : (induced m χ).π.Equiv (induced k θ).π) :
    m = k := by
  have h (n : ℕ) : 2 * m ≤ n ↔ 2 * k ≤ n := by
    rw [← induced_fixed_finrank_pos_iff m hm χ, ← induced_fixed_finrank_pos_iff k hk θ,
      (G.SmoothRep.fixedEquiv 2 (induced m χ) (induced k θ) e n).finrank_eq]
  have h₁ := (h (2 * m)).mp le_rfl
  have h₂ := (h (2 * k)).mpr le_rfl
  omega

end PadicPlancherelSL2.SLZ.Ordinary
