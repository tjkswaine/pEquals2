/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeries
import Mathlib.RepresentationTheory.Irreducible

/-!
# Weyl intertwining and irreducibility of the principal series

For distinct parameters, a nonzero intertwiner is injective exactly when
the source is irreducible (`irreducible_iff_injective`). To see the hard
direction, translate a vector with nonzero image and subtract a torus
multiple so that it vanishes at 1 while its image does not. On the open
Bruhat cell this gives a compactly supported function. Summing its finite
orbit under a large compact subgroup of N gives a nonzero multiple of a
ball indicator. Translations and dilations then generate the kernel of
evaluation at 1, and one more translate supplies the missing dimension.

For unramified χ we construct the normalized spherical vector. Given a
`WeylIntertwiner` with nonzero spherical scalar and χ ≠ χ⁻¹, we deduce
cyclicity, bijectivity and irreducibility. We neither construct the map
by integration nor prove analytic continuation or a c-function formula.
The self-inverse case is outside this criterion.
-/

noncomputable section

namespace PadicPlancherelSL2.G.PrincipalSeries

open Matrix Topology

variable {p : ℕ} [Fact p.Prime] {χ ψ : UnitaryChar p}

private abbrev V (χ : UnitaryChar p) := ↥(principalSeriesSpace p χ)

private abbrev ρ (χ : UnitaryChar p) : Representation ℂ (G p) (V χ) :=
  (principalSeries p χ).π

private def ev (x : G p) : V χ →ₗ[ℂ] ℂ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ev_act (x g : G p) (f : V χ) :
    ev x (ρ χ g f) = ev (x * g) f := rfl

private theorem ev_left (b : B p) (x : G p) (f : V χ) :
    ev (b.val * x) f = inducingChar p χ b * ev x f :=
  f.property.2 b x

private theorem ev_one (b : B p) (f : V χ) :
    ev 1 (ρ χ b.val f) = inducingChar p χ b * ev 1 f := by
  simpa only [ev_act, one_mul, mul_one] using ev_left b 1 f

private def upper (x : ℚ_[p]) : G p :=
  ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

private def lower (x : ℚ_[p]) : G p :=
  ⟨!![1, 0; x, 1], by simp [det_fin_two_of]⟩

private def cell (x : ℚ_[p]) : G p :=
  ⟨!![0, -1; 1, x], by simp [det_fin_two_of]⟩

private def tor (a : ℚ_[p]ˣ) : B p :=
  Subgroup.inclusion (T_le_B p) ((torusEquiv p).symm a)

private theorem upper_add (x y : ℚ_[p]) : upper (x + y) = upper x * upper y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem ev_upper (x : ℚ_[p]) (f : V χ) : ev 1 (ρ χ (upper x) f) = ev 1 f := by
  let b : B p := ⟨upper x, rfl⟩
  have hb : borelUnit p b = 1 := Units.ext rfl
  change ev 1 (ρ χ b.val f) = _
  rw [ev_one]
  simp [inducingChar, sqrt_modularCharacter, hb]

private theorem cell_upper (x y : ℚ_[p]) : cell x * upper y = cell (x + y) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cell, upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem cell_tor (x : ℚ_[p]) (a : ℚ_[p]ˣ) :
    cell x * (tor a).val = (tor a⁻¹).val * cell (x / (a : ℚ_[p]) ^ 2) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cell, tor, torusEquiv, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val]
  field_simp

private theorem upper_zero : upper (0 : ℚ_[p]) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private theorem lower_zero : lower (0 : ℚ_[p]) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

private theorem small_translations (f : V χ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℚ_[p], ‖y‖ < ε → ρ χ (upper y) f = f := by
  obtain ⟨n, hn⟩ := (principalSeries p χ).smooth f
  have hc : Continuous (upper (p := p)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have ht := hc.tendsto 0
  rw [upper_zero] at ht
  obtain ⟨ε, he, h⟩ := Metric.mem_nhds_iff.mp (ht (SLZ.congruence_mem_nhds p n))
  exact ⟨ε, he, fun y hy => hn _ (h (by simpa using hy))⟩

/-- The cell coordinate tends to the closed cell at infinity. -/
private theorem bounded_cell (f : V χ) (h : ev 1 f = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℚ_[p], ev (cell x) f ≠ 0 → ‖x‖ ≤ R := by
  have hc : Continuous (lower (p := p)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have ht := hc.tendsto 0
  rw [lower_zero] at ht
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp
    (ht ((f.property.1.isOpen_fiber 0).mem_nhds h))
  refine ⟨ε⁻¹, by positivity, fun x hx => ?_⟩
  by_contra! hl
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hl)
  have hz : ev (lower x⁻¹) f = 0 := hh (by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ he hl)
  have hb : cell x * (lower x⁻¹)⁻¹ ∈ B p := by
    change ((cell x).val * ((lower x⁻¹)⁻¹).val) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [cell, lower, Matrix.mul_apply, Fin.sum_univ_two, hx0]
  apply hx
  simpa only [inv_mul_cancel_right, hz, mul_zero] using
    ev_left ⟨_, hb⟩ (lower x⁻¹) f


private theorem cell_ext (f : V χ) (h : ev 1 f = 0)
    (hc : ∀ x : ℚ_[p], ev (cell x) f = 0) : f = 0 := by
  apply Subtype.ext
  funext g
  change ev g f = 0
  by_cases hg : g.val 1 0 = 0
  · simpa only [mul_one, h, mul_zero] using ev_left ⟨g, hg⟩ 1 f
  let x := g.val 1 1 / g.val 1 0
  have hb : g * (cell x)⁻¹ ∈ B p := by
    change (g.val * ((cell x)⁻¹).val) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [cell, Matrix.mul_apply, Fin.sum_univ_two, x, mul_div_cancel₀ _ hg]
  simpa only [inv_mul_cancel_right, hc, mul_zero] using ev_left ⟨_, hb⟩ (cell x) f

private theorem translate_eq (f : V χ) {ε : ℝ}
    (h : ∀ y : ℚ_[p], ‖y‖ < ε → ρ χ (upper y) f = f)
    {x y : ℚ_[p]} (hxy : ‖x - y‖ < ε) :
    ρ χ (upper x) f = ρ χ (upper y) f := by
  conv_lhs => rw [← add_sub_cancel y x]
  rw [upper_add, map_mul,
    Module.End.mul_apply, h _ hxy]

private theorem orbit_finset (f : V χ) (R : ℝ) :
    ∃ s : Finset (V χ), ∀ v, v ∈ s ↔ ∃ x : ℚ_[p], ‖x‖ ≤ R ∧ ρ χ (upper x) f = v := by
  classical
  obtain ⟨ε, he, ht⟩ := small_translations f
  obtain ⟨t, _, hfin, hcov⟩ := (isCompact_closedBall (0 : ℚ_[p]) R).finite_cover_balls he
  let S := (fun x : ℚ_[p] => ρ χ (upper x) f) '' {x | ‖x‖ ≤ R}
  have hs : S.Finite := by
    apply (hfin.image (fun x => ρ χ (upper x) f)).subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (by simpa using hx :
      x ∈ Metric.closedBall 0 R))
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact ⟨y, hy, (translate_eq f ht hxy).symm⟩
  exact ⟨hs.toFinset, fun _ => hs.mem_toFinset⟩

/-- A nonzero value under an N-invariant functional survives summation
over the finite orbit of a large compact additive subgroup. -/
private theorem exists_ball (W : Subrepresentation (ρ χ)) (L : V χ →ₗ[ℂ] ℂ)
    (hL : ∀ (y : ℚ_[p]) v, L (ρ χ (upper y) v) = L v)
    (f : V χ) (hf : f ∈ W.toSubmodule) (h : ev 1 f = 0) (hne : L f ≠ 0) :
    ∃ (R : ℝ) (u : V χ), 0 < R ∧ u ∈ W.toSubmodule ∧ ev 1 u = 0 ∧
      ev (cell 0) u ≠ 0 ∧ ∀ x : ℚ_[p], ev (cell x) u =
        if ‖x‖ ≤ R then ev (cell 0) u else 0 := by
  classical
  obtain ⟨R, hr, hb⟩ := bounded_cell f h
  obtain ⟨s, hs⟩ := orbit_finset f R
  let u := ∑ v ∈ s, v
  have hu : u ∈ W.toSubmodule := by
    apply W.toSubmodule.sum_mem
    intro v hv
    obtain ⟨x, _, rfl⟩ := (hs v).mp hv
    exact W.apply_mem_toSubmodule _ hf
  have h1 : ev 1 u = 0 := by
    unfold u
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨x, _, rfl⟩ := (hs v).mp hv
    rw [ev_upper, h]
  have hn : L u ≠ 0 := by
    have hs' : s.Nonempty := ⟨_, (hs _).mpr ⟨0, by simpa using hr.le, rfl⟩⟩
    have he : L u = ∑ _v ∈ s, L f := by
      unfold u
      rw [map_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨x, _, rfl⟩ := (hs v).mp hv
      exact hL x f
    rw [he, Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hs'.card_pos.ne') hne
  have hball (x : ℚ_[p]) : ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0 := by
    split
    next hx =>
      have perm (y : ℚ_[p]) (hy : ‖y‖ ≤ R) (v : V χ) (hv : v ∈ s) :
          ρ χ (upper y) v ∈ s := by
        obtain ⟨z, hz, rfl⟩ := (hs v).mp hv
        exact (hs _).mpr ⟨y + z, (Padic.nonarchimedean _ _).trans (max_le hy hz),
          by rw [upper_add, map_mul, Module.End.mul_apply]⟩
      have fix : ρ χ (upper x) u = u := by
        unfold u
        rw [map_sum]
        refine Finset.sum_bij' (fun v _ => ρ χ (upper x) v) (fun v _ => ρ χ (upper (-x)) v)
          (perm x hx) (perm (-x) (by rwa [norm_neg])) ?_ ?_ (fun _ _ => rfl)
        all_goals
          intro v _
          rw [← Module.End.mul_apply, ← map_mul, ← upper_add]
          simp [upper_zero]
      simpa only [ev_act, cell_upper, zero_add] using congrArg (ev (cell 0)) fix
    next hx =>
      unfold u
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro v hv
      obtain ⟨y, hy, rfl⟩ := (hs v).mp hv
      rw [ev_act, cell_upper]
      by_contra hn'
      apply hx
      simpa using (Padic.nonarchimedean (x + y) (-y)).trans
        (max_le (hb _ hn') (by rwa [norm_neg]))
  refine ⟨R, u, hr, hu, h1, ?_, hball⟩
  intro hz
  have hu0 := cell_ext u h1 fun x => by simp [hball x, hz]
  exact hn (by rw [hu0, map_zero])


private theorem same_ball {x y z : ℚ_[p]} {r : ℝ} (h : ‖x - y‖ ≤ r) :
    ‖x - z‖ ≤ r ↔ ‖y - z‖ ≤ r := by
  constructor
  · intro hx
    have hy : ‖y - x‖ ≤ r := by rwa [norm_sub_rev]
    simpa using (Padic.nonarchimedean (y - x) (x - z)).trans (max_le hy hx)
  · intro hy
    simpa using (Padic.nonarchimedean (x - y) (y - z)).trans (max_le h hy)

/-- Remove one ball at a time from a finite cover of the support. -/
private theorem mem_of_cover (W : Subrepresentation (ρ χ)) {r : ℝ}
    (bump : ∀ (z : ℚ_[p]) (c : ℂ), ∃ v ∈ W.toSubmodule, ev 1 v = 0 ∧
      ∀ x : ℚ_[p], ev (cell x) v = if ‖x - z‖ ≤ r then c else 0)
    (s : Set ℚ_[p]) (hs : s.Finite) (f : V χ) (h : ev 1 f = 0)
    (hl : ∀ x y : ℚ_[p], ‖x - y‖ ≤ r → ev (cell x) f = ev (cell y) f)
    (hc : ∀ x : ℚ_[p], ev (cell x) f ≠ 0 → ∃ z ∈ s, ‖x - z‖ ≤ r) :
    f ∈ W.toSubmodule := by
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty =>
    have hf := cell_ext f h fun x => by
      by_contra hx
      obtain ⟨_, hz, _⟩ := hc x hx
      exact hz
    rw [hf]
    exact W.toSubmodule.zero_mem
  | @insert z s _ _ ih =>
    obtain ⟨v, hv, h1, he⟩ := bump z (ev (cell z) f)
    have hsub : f - v ∈ W.toSubmodule := by
      apply ih _ (by rw [map_sub, h, h1, sub_zero])
      · intro x y hxy
        rw [map_sub, map_sub, hl _ _ hxy, he, he]
        simp only [same_ball hxy]
      · intro x hx
        rw [map_sub, he] at hx
        split at hx
        next hxz => exact (hx (sub_eq_zero.mpr (hl _ _ hxz))).elim
        next hxz =>
          rw [sub_zero] at hx
          obtain ⟨y, hy, hxy⟩ := hc x hx
          rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact (hxz hxy).elim
          exact ⟨_, hy, hxy⟩
    simpa using W.toSubmodule.add_mem hsub hv

private theorem mem_of_ball (W : Subrepresentation (ρ χ))
    {R : ℝ} {u : V χ} (hr : 0 < R) (hu : u ∈ W.toSubmodule) (h1 : ev 1 u = 0)
    (hne : ev (cell 0) u ≠ 0)
    (hb : ∀ x : ℚ_[p], ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0)
    (f : V χ) (h : ev 1 f = 0) : f ∈ W.toSubmodule := by
  obtain ⟨ε, he, ht⟩ := small_translations f
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt ℚ_[p] (Real.sqrt_pos.mpr (div_pos he hr))
  let t : ℚ_[p]ˣ := Units.mk0 a (norm_pos_iff.mp ha)
  let r := R * ‖a‖ ^ 2
  have hr' : 0 < r := by unfold r; positivity
  have hre : r < ε := by
    rw [show r = ‖a‖ ^ 2 * R by exact mul_comm _ _, ← lt_div_iff₀ hr]
    exact (Real.lt_sqrt ha.le).mp ha'
  obtain ⟨M, _, hm⟩ := bounded_cell f h
  obtain ⟨s, _, hs, hc⟩ := (isCompact_closedBall (0 : ℚ_[p]) M).finite_cover_balls hr'
  refine mem_of_cover W (r := r) ?_ s hs f h ?_ ?_
  · intro z c
    let d := inducingChar p χ (tor t⁻¹) * ev (cell 0) u
    have hd : d ≠ 0 := mul_ne_zero (Units.map (inducingChar p χ) (toUnits (tor t⁻¹))).ne_zero hne
    let v := ρ χ (upper (-z)) (ρ χ (tor t).val u)
    have hv : v ∈ W.toSubmodule := W.apply_mem_toSubmodule _ (W.apply_mem_toSubmodule _ hu)
    refine ⟨(c / d) • v, W.toSubmodule.smul_mem _ hv, ?_, fun x => ?_⟩
    · unfold v
      rw [map_smul, ev_upper, ev_one, h1, mul_zero, smul_zero]
    · unfold v
      rw [map_smul, smul_eq_mul, ev_act, cell_upper, ev_act, cell_tor, ev_left, hb,
        ← sub_eq_add_neg, norm_div, norm_pow]
      simp only [div_le_iff₀ (show 0 < ‖(t : ℚ_[p])‖ ^ 2 from pow_pos ha 2)]
      change c / d * (_ * (if ‖x - z‖ ≤ r then _ else _)) = _
      split
      · exact div_mul_cancel₀ _ hd
      · rw [mul_zero, mul_zero]
  · intro x y hxy
    have heq := congrArg (ev (cell 0)) (translate_eq f ht (hxy.trans_lt hre))
    simpa only [ev_act, cell_upper, zero_add] using heq
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (hc (by simpa using hm x hx :
      x ∈ Metric.closedBall 0 M))
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    exact ⟨_, hz, hzx.le⟩


private theorem exists_separating (h : χ ≠ ψ) :
    ∃ b : B p, inducingChar p χ b ≠ inducingChar p ψ b := by
  by_contra! he
  apply h
  ext a
  have ht := he (tor a)
  have hu : borelUnit p (tor a) = a := (torusEquiv p).apply_symm_apply _
  simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, sqrt_modularCharacter, hu] at ht
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)) ht

private theorem exists_eval_ne {f : V χ} (hf : f ≠ 0) : ∃ x, ev x f ≠ 0 := by
  by_contra! h
  exact hf (Subtype.ext (funext h))

/-- If the two characters differ, every subrepresentation on which an
intertwiner acts nontrivially is the whole source. This requires neither
an integral formula nor a spherical vector. -/
theorem eq_top_of_intertwiner (h : χ ≠ ψ)
    (A : (principalSeries p χ).π.IntertwiningMap (principalSeries p ψ).π)
    (W : Subrepresentation (principalSeries p χ).π)
    (f : principalSeriesSpace p χ) (hf : f ∈ W.toSubmodule) (ha : A f ≠ 0) :
    W = ⊤ := by
  obtain ⟨x, hx⟩ := exists_eval_ne (χ := ψ) ha
  let L : V χ →ₗ[ℂ] ℂ := (ev 1 (χ := ψ)).comp A.toLinearMap
  have hL (g : G p) (v : V χ) : L (ρ χ g v) = ev 1 (ρ ψ g (A v)) := by
    exact congrArg (ev 1) (A.isIntertwining _ _ g v)
  have hi (y : ℚ_[p]) (v : V χ) : L (ρ χ (upper y) v) = L v := by
    rw [hL, ev_upper]
    rfl
  let v := ρ χ x f
  have hv : v ∈ W.toSubmodule := W.apply_mem_toSubmodule _ hf
  have hv' : L v ≠ 0 := by
    unfold v
    rw [hL, ev_act, one_mul]
    exact hx
  obtain ⟨b, hb⟩ := exists_separating h
  let w := ρ χ b.val v - inducingChar p χ b • v
  have hw : w ∈ W.toSubmodule := W.toSubmodule.sub_mem
    (W.apply_mem_toSubmodule _ hv) (W.toSubmodule.smul_mem _ hv)
  have hw1 : ev 1 w = 0 := by
    unfold w
    rw [map_sub, ev_one, map_smul, smul_eq_mul, sub_self]
  have hwn : L w ≠ 0 := by
    unfold w
    rw [map_sub, hL, ev_one, map_smul, smul_eq_mul]
    change inducingChar p ψ b * L v - _ ≠ 0
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hb.symm) hv'
  obtain ⟨R, u, hr, hu, h1, hn, he⟩ := exists_ball W L hi w hw hw1 hwn
  obtain ⟨y, hy⟩ := exists_eval_ne (χ := χ) (show f ≠ 0 from
    fun hz => ha ((congrArg A hz).trans (map_zero A)))
  apply top_unique
  intro g _
  change V χ at g
  let z := (ev 1 g / ev y f) • ρ χ y f
  have hz : z ∈ W.toSubmodule := W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hf)
  have hg : ev 1 (g - z) = 0 := by
    unfold z
    rw [map_sub, map_smul, smul_eq_mul, ev_act, one_mul, div_mul_cancel₀ _ hy, sub_self]
  have hg' := mem_of_ball W hr hu h1 hn he _ hg
  change g ∈ W.toSubmodule
  exact (sub_add_cancel g z) ▸ W.toSubmodule.add_mem hg' hz

/-- For a nonzero intertwiner to a distinct parameter, injectivity is
equivalent to irreducibility of the source. The forward implication is
Schur's lemma. -/
theorem irreducible_iff_injective (h : χ ≠ ψ)
    (A : (principalSeries p χ).π.IntertwiningMap (principalSeries p ψ).π)
    (ha : A ≠ 0) :
    Representation.IsIrreducible (principalSeries p χ).π ↔ Function.Injective A := by
  constructor
  · intro hirr
    exact (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right ha
  intro hinj
  haveI : Nontrivial (Subrepresentation (ρ χ)) := by
    refine ⟨⊥, ⊤, fun he => ha ?_⟩
    apply DFunLike.ext
    intro f
    have hf : f ∈ (⊥ : Subrepresentation (ρ χ)) := by rw [he]; trivial
    change f = 0 at hf
    exact (congrArg A hf).trans (map_zero A)
  change Representation.IsIrreducible (ρ χ)
  constructor
  intro W
  by_cases hw : W = ⊥
  · exact Or.inl hw
  have hw' : W.toSubmodule ≠ ⊥ := fun he => hw (Subrepresentation.toSubmodule_injective he)
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw'
  exact Or.inr (eq_top_of_intertwiner h A W f hf fun hz =>
    hn (hinj (hz.trans (map_zero A).symm)))


/-- A unitary parameter is unramified when it is trivial on the units
of the valuation ring. -/
def IsUnramified (χ : UnitaryChar p) : Prop :=
  ∀ a : ℚ_[p]ˣ, ‖(a : ℚ_[p])‖ = 1 → χ a = 1

theorem IsUnramified.inv (hχ : IsUnramified χ) : IsUnramified χ⁻¹ := by
  intro a ha
  change (χ a)⁻¹ = 1
  rw [hχ a ha, inv_one]

private theorem inducing_on_K (hχ : IsUnramified χ) (b : B p) (hb : b.val ∈ K p) :
    inducingChar p χ b = 1 := by
  have hd (g : G p) (hg : g ∈ K p) : ‖g.val 0 0‖ ≤ 1 := by
    obtain ⟨k, rfl⟩ := hg
    exact (k.val 0 0).property
  have hu : ‖(borelUnit p b : ℚ_[p])‖ = 1 := by
    refine le_antisymm (hd _ hb) ?_
    have hi : ‖(borelUnit p b⁻¹ : ℚ_[p])‖ ≤ 1 := hd _ ((K p).inv_mem hb)
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
    exact (inv_le_one₀ (norm_pos_iff.mpr (borelUnit p b).ne_zero)).mp hi
  simp [inducingChar, sqrt_modularCharacter, hu, hχ _ hu]

private theorem exists_spherical (hχ : IsUnramified χ) :
    ∃ f : V χ, ∀ k ∈ K p, f.val k = 1 := by
  have dec (g : G p) : ∃ b : B p, ∃ k ∈ K p, g = b.val * k := by
    obtain ⟨b, hb, k, hk, he⟩ := iwasawa p g
    exact ⟨⟨b, hb⟩, k, hk, he⟩
  choose b k hk he using dec
  let F (g : G p) := inducingChar p χ (b g)
  have val (a : B p) (u : G p) (hu : u ∈ K p) : F (a.val * u) = inducingChar p χ a := by
    let g := a.val * u
    have hm : (a⁻¹ * b g).val ∈ K p := by
      have heq : (a⁻¹ * b g).val = u * (k g)⁻¹ := by
        change a.val⁻¹ * (b g).val = _
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he g]
        exact inv_mul_cancel_left _ _
      rw [heq]
      exact (K p).mul_mem hu ((K p).inv_mem (hk g))
    have hh := inducing_on_K hχ _ hm
    change inducingChar p χ (b g) = _
    calc
      _ = inducingChar p χ (a * (a⁻¹ * b g)) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, hh, mul_one]
  have hr (g u : G p) (hu : u ∈ K p) : F (g * u) = F g := by
    conv_lhs => rw [he g, mul_assoc]
    exact val _ _ ((K p).mul_mem (hk g) hu)
  refine ⟨⟨F, ?_, ?_⟩, fun u hu => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc : Continuous (fun y : G p => x⁻¹ * y) := continuous_const.mul continuous_id
    filter_upwards [(hc.tendsto x) ((isOpen_K p).mem_nhds
      (show x⁻¹ * x ∈ K p by rw [inv_mul_cancel]; exact (K p).one_mem))] with y hy
    simpa using hr x (x⁻¹ * y) hy
  · intro a g
    conv_lhs => rw [he g, ← mul_assoc]
    exact (val (a * b g) _ (hk g)).trans (map_mul _ _ _)
  · change F u = 1
    simpa using val 1 u hu

/-- The normalized K-fixed vector, constructed by Iwasawa decomposition. -/
def sphericalVector (hχ : IsUnramified χ) : principalSeriesSpace p χ :=
  (exists_spherical hχ).choose

theorem sphericalVector_on_K (hχ : IsUnramified χ) (k : G p) (hk : k ∈ K p) :
    (sphericalVector hχ).val k = 1 :=
  (exists_spherical hχ).choose_spec k hk

private theorem spherical_ne (hχ : IsUnramified χ) : sphericalVector hχ ≠ 0 := by
  intro hz
  have h := sphericalVector_on_K hχ 1 (K p).one_mem
  rw [hz] at h
  exact zero_ne_one h

/-- For an unramified regular parameter, a G-isomorphism to the
Weyl conjugate suffices. The spherical vector witnesses nontriviality. -/
theorem irreducible_of_equiv (hχ : IsUnramified χ) (hreg : χ ≠ χ⁻¹)
    (e : (principalSeries p χ).π.Equiv (principalSeries p χ⁻¹).π) :
    Representation.IsIrreducible (principalSeries p χ).π := by
  have hi : Function.Injective e.toIntertwiningMap := e.toLinearEquiv.injective
  have hn : e.toIntertwiningMap ≠ 0 := by
    intro hz
    apply spherical_ne hχ
    apply hi
    rw [hz]
    rfl
  exact (irreducible_iff_injective hreg _ hn).mpr hi

/-- An abstract Weyl intertwiner with prescribed spherical scalar c.
For the normalized operator take c = 1. For an unnormalized operator
one must supply the actual scalar and verify this identity. Existence
or identification with a continued integral is not asserted here. -/
structure WeylIntertwiner (hχ : IsUnramified χ) (c : ℂ) where
  /-- A complex-linear G-map from I(χ) to I(χ⁻¹). -/
  toIntertwiningMap : (principalSeries p χ).π.IntertwiningMap (principalSeries p χ⁻¹).π
  /-- Spherical normalization in the induced model. -/
  spherical : toIntertwiningMap (sphericalVector hχ) = c • sphericalVector hχ.inv


open ComplexConjugate

/-- Pointwise conjugation exchanges the two unitary parameters. -/
def conjugate (χ : UnitaryChar p) :
    ↥(principalSeriesSpace p χ⁻¹) →ₛₗ[starRingEnd ℂ] ↥(principalSeriesSpace p χ) where
  toFun f := ⟨fun g => conj (f.val g), f.property.1.comp (starRingEnd ℂ), by
    intro b x
    dsimp only
    rw [f.property.2 b x, map_mul]
    have he : conj (inducingChar p χ⁻¹ b) = inducingChar p χ b := by
      change conj (((χ (borelUnit p b))⁻¹ : Circle) * (Real.sqrt (modularCharacter p b) : ℂ)) =
        (χ (borelUnit p b) : ℂ) * (Real.sqrt (modularCharacter p b) : ℂ)
      rw [Circle.coe_inv_eq_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [he]⟩
  map_add' f g := Subtype.ext (funext fun x => map_add (starRingEnd ℂ) (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (funext fun x => map_mul (starRingEnd ℂ) c (f.val x))

private theorem conjugate_injective : Function.Injective (conjugate χ) := by
  intro f g h
  apply Subtype.ext
  funext x
  exact (starRingEnd ℂ).injective (congrArg (ev x) h)

private theorem conjugate_spherical (hχ : IsUnramified χ) :
    conjugate χ (sphericalVector hχ.inv) = sphericalVector hχ := by
  apply Subtype.ext
  funext g
  change ev g (conjugate χ (sphericalVector hχ.inv)) = ev g (sphericalVector hχ)
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa p g
  rw [ev_left ⟨b, hb⟩, ev_left ⟨b, hb⟩]
  change _ * conj ((sphericalVector hχ.inv).val k) = _ * (sphericalVector hχ).val k
  rw [sphericalVector_on_K _ k hk, sphericalVector_on_K _ k hk, map_one]

namespace WeylIntertwiner

variable {hχ : IsUnramified χ} {c : ℂ} (A : WeylIntertwiner hχ c)

private theorem image_ne (hc : c ≠ 0) :
    A.toIntertwiningMap (sphericalVector hχ) ≠ 0 :=
  A.spherical.symm ▸ smul_ne_zero hc (spherical_ne hχ.inv)

include A in
/-- A regular parameter and a nonvanishing spherical scalar force the
spherical vector to generate the full principal series. -/
theorem spherical_cyclic (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0)
    (W : Subrepresentation (principalSeries p χ).π)
    (hw : sphericalVector hχ ∈ W.toSubmodule) : W = ⊤ :=
  eq_top_of_intertwiner hreg A.toIntertwiningMap W _ hw (A.image_ne hc)

/-- At a regular parameter the prescribed nonzero spherical scalar
determines the intertwining map uniquely. -/
theorem unique (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0) (D : WeylIntertwiner hχ c) :
    A.toIntertwiningMap = D.toIntertwiningMap := by
  let F := A.toIntertwiningMap - D.toIntertwiningMap
  have hw : sphericalVector hχ ∈ (F.ker _ _).toSubmodule := by
    change A.toIntertwiningMap (sphericalVector hχ) -
      D.toIntertwiningMap (sphericalVector hχ) = 0
    exact sub_eq_zero.mpr (A.spherical.trans D.spherical.symm)
  apply DFunLike.ext
  intro f
  have hf : f ∈ F.ker _ _ := by rw [A.spherical_cyclic hreg hc _ hw]; trivial
  exact sub_eq_zero.mp (show A.toIntertwiningMap f - D.toIntertwiningMap f = 0 from hf)

/-- Conjugating the output of A gives an antilinear self-map of I(χ).
Its square acts by the squared absolute value of the spherical scalar.
This identity is derived from cyclicity, with no inverse assumed. -/
theorem conjugate_square (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0) (f : principalSeriesSpace p χ) :
    conjugate χ (A.toIntertwiningMap (conjugate χ (A.toIntertwiningMap f))) =
      (c * conj c) • f := by
  let T : V χ →ₛₗ[starRingEnd ℂ] V χ := (conjugate χ).comp
    (show V χ →ₗ[ℂ] V χ⁻¹ from A.toIntertwiningMap.toLinearMap)
  have ht (g : G p) (v : V χ) : T (ρ χ g v) = ρ χ g (T v) :=
    congrArg (conjugate χ) (A.toIntertwiningMap.isIntertwining _ _ g v)
  have hs : T (sphericalVector hχ) = conj c • sphericalVector hχ := by
    change conjugate χ (A.toIntertwiningMap (sphericalVector hχ)) = _
    rw [A.spherical, map_smulₛₗ, conjugate_spherical]
  let W : Subrepresentation (ρ χ) := {
    toSubmodule := LinearMap.ker ((T.comp T : V χ →ₗ[ℂ] V χ) - (c * conj c) • LinearMap.id)
    apply_mem_toSubmodule := by
      intro g v hv
      change T (T v) - (c * conj c) • v = 0 at hv
      change T (T (ρ χ g v)) - (c * conj c) • ρ χ g v = 0
      rw [ht, ht, sub_eq_zero.mp hv, map_smul, sub_self] }
  have hw : sphericalVector hχ ∈ W.toSubmodule := by
    change T (T (sphericalVector hχ)) - (c * conj c) • sphericalVector hχ = 0
    rw [hs, map_smulₛₗ, hs, Complex.conj_conj, smul_smul, sub_self]
  have hf : f ∈ W.toSubmodule := by rw [A.spherical_cyclic hreg hc W hw]; trivial
  exact sub_eq_zero.mp (show T (T f) - (c * conj c) • f = 0 from hf)


/-- Bijectivity follows from the conjugate-square identity. -/
theorem bijective (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0) :
    Function.Bijective A.toIntertwiningMap := by
  have hd : c * conj c ≠ 0 := mul_ne_zero hc (by simpa using hc)
  constructor
  · intro f g he
    change V χ at f g
    have hfg : (c * conj c) • f = (c * conj c) • g := by
      rw [← A.conjugate_square hreg hc f, ← A.conjugate_square hreg hc g, he]
    exact smul_right_injective _ hd hfg
  · intro g
    let f := (c * conj c)⁻¹ • conjugate χ g
    refine ⟨conjugate χ (A.toIntertwiningMap f), conjugate_injective (χ := χ) ?_⟩
    rw [A.conjugate_square hreg hc]
    exact smul_inv_smul₀ hd _

/-- The resulting G-equivariant isomorphism at a regular parameter. -/
def equiv (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0) :
    (principalSeries p χ).π.Equiv (principalSeries p χ⁻¹).π :=
  A.toIntertwiningMap.ofBijective (A.bijective hreg hc)

include A in
/-- Conditional irreducibility for the unramified unitary principal series.
The Weyl map with spherical normalization and the nonvanishing of its
scalar are inputs. Regularity excludes the self-inverse parameters. -/
theorem irreducible (hreg : χ ≠ χ⁻¹) (hc : c ≠ 0) :
    Representation.IsIrreducible (principalSeries p χ).π := by
  have ha : A.toIntertwiningMap ≠ 0 := by
    intro he
    exact A.image_ne hc (by rw [he]; rfl)
  exact (irreducible_iff_injective hreg A.toIntertwiningMap ha).mpr
    (A.bijective hreg hc).injective

end WeylIntertwiner

end PadicPlancherelSL2.G.PrincipalSeries

