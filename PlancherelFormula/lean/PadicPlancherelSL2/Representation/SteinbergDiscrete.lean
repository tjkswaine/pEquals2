/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PadicPlancherelSL2.Representation.Tempered
import PadicPlancherelSL2.Representation.PrincipalSeriesIntertwining
import PadicPlancherelSL2.HarmonicAnalysis.Unimodular

/-!
# Irreducibility and the discrete-series criterion for Steinberg

We adapt the finite-orbit and ball-generation arguments of
`PrincipalSeriesIntertwining` to the trivial inducing factor. Here we can
subtract constants. After a rescaling and translation the real part of a
nonconstant vector has minimum zero at the closed cell and is positive
somewhere. This prevents cancellation in the finite orbit sum.

We also construct an invariant positive Hermitian form by integrating
products of differences of boundary values. We use the height-one slice
to remove the noncompact part of the diagonal stabilizer of an ordered pair.
This compact support argument applies only to the form integrand.

The remaining hypothesis `SteinbergL2` asks for a nonzero vector with
square-integrable diagonal coefficient. Cyclicity and translation invariance
then give all mixed-product integrability. Admissibility lets us compare
invariant forms on a finite-dimensional fixed space. Applying this comparison
in each pair of variables gives Schur orthogonality and a positive degree.
-/

noncomputable section

namespace PadicPlancherelSL2.G

namespace Steinberg

open Matrix Topology

variable {p : ℕ} [Fact p.Prime]

private abbrev V (p : ℕ) [Fact p.Prime] := ↥(borelInductionSpace p 1)

private abbrev ρ (p : ℕ) [Fact p.Prime] : Representation ℂ (G p) (V p) :=
  (borelInduction p 1).π

private def ev (x : G p) : V p →ₗ[ℂ] ℂ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ev_act (x g : G p) (f : V p) :
    ev x (ρ p g f) = ev (x * g) f := rfl

private theorem ev_left (b : B p) (x : G p) (f : V p) :
    ev (b.val * x) f = ev x f := by
  simpa [ev] using f.property.2 b x

private theorem ev_one (b : B p) (f : V p) :
    ev 1 (ρ p b.val f) = ev 1 f := by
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

private theorem ev_upper (x : ℚ_[p]) (f : V p) : ev 1 (ρ p (upper x) f) = ev 1 f := by
  exact ev_one ⟨upper x, rfl⟩ f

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

private theorem small_translations (f : V p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℚ_[p], ‖y‖ < ε → ρ p (upper y) f = f := by
  obtain ⟨n, hn⟩ := (borelInduction p 1).smooth f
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
private theorem bounded_cell (f : V p) (h : ev 1 f = 0) :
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
  simpa only [inv_mul_cancel_right, hz] using
    ev_left ⟨_, hb⟩ (lower x⁻¹) f

private theorem closed_or_cell (g : G p) (f : V p) :
    ev g f = ev 1 f ∨ ∃ x : ℚ_[p], ev g f = ev (cell x) f := by
  by_cases hg : g.val 1 0 = 0
  · left
    simpa only [mul_one] using ev_left ⟨g, hg⟩ 1 f
  let x := g.val 1 1 / g.val 1 0
  have hb : g * (cell x)⁻¹ ∈ B p := by
    change (g.val * ((cell x)⁻¹).val) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [cell, Matrix.mul_apply, Fin.sum_univ_two, x, mul_div_cancel₀ _ hg]
  exact Or.inr ⟨x, by simpa only [inv_mul_cancel_right] using ev_left ⟨_, hb⟩ (cell x) f⟩

private theorem cell_ext (f : V p) (h : ev 1 f = 0)
    (hc : ∀ x : ℚ_[p], ev (cell x) f = 0) : f = 0 := by
  apply Subtype.ext
  funext g
  change ev g f = 0
  rcases closed_or_cell g f with he | ⟨x, he⟩
  · exact he.trans h
  · exact he.trans (hc x)

private theorem translate_eq (f : V p) {ε : ℝ}
    (h : ∀ y : ℚ_[p], ‖y‖ < ε → ρ p (upper y) f = f)
    {x y : ℚ_[p]} (hxy : ‖x - y‖ < ε) :
    ρ p (upper x) f = ρ p (upper y) f := by
  conv_lhs => rw [← add_sub_cancel y x]
  rw [upper_add, map_mul,
    Module.End.mul_apply, h _ hxy]

private theorem orbit_finset (f : V p) (R : ℝ) :
    ∃ s : Finset (V p), ∀ v, v ∈ s ↔ ∃ x : ℚ_[p], ‖x‖ ≤ R ∧ ρ p (upper x) f = v := by
  classical
  obtain ⟨ε, he, ht⟩ := small_translations f
  obtain ⟨t, _, hfin, hcov⟩ := (isCompact_closedBall (0 : ℚ_[p]) R).finite_cover_balls he
  let S := (fun x : ℚ_[p] => ρ p (upper x) f) '' {x | ‖x‖ ≤ R}
  have hs : S.Finite := by
    apply (hfin.image (fun x => ρ p (upper x) f)).subset
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (by simpa using hx :
      x ∈ Metric.closedBall 0 R))
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    exact ⟨y, hy, (translate_eq f ht hxy).symm⟩
  exact ⟨hs.toFinset, fun _ => hs.mem_toFinset⟩

/-- The orbit sum is nonzero because one summand is strictly positive
in real part at some point and all others are nonnegative there. -/
private theorem exists_ball (W : Subrepresentation (ρ p))
    (f : V p) (hf : f ∈ W.toSubmodule) (h : ev 1 f = 0)
    (hnn : ∀ g, 0 ≤ (ev g f).re) (hpos : ∃ g, 0 < (ev g f).re) :
    ∃ (R : ℝ) (u : V p), 0 < R ∧ u ∈ W.toSubmodule ∧ ev 1 u = 0 ∧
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
  have hn : u ≠ 0 := by
    obtain ⟨g, hg⟩ := hpos
    have hp : 0 < (ev g u).re := by
      unfold u
      rw [map_sum, Complex.re_sum]
      apply Finset.sum_pos'
      · intro v hv
        obtain ⟨x, _, rfl⟩ := (hs v).mp hv
        exact hnn (g * upper x)
      · exact ⟨f, (hs f).mpr ⟨0, by simpa using hr.le, by simp [upper_zero]⟩, hg⟩
    intro hz
    simp [hz] at hp
  have hball (x : ℚ_[p]) : ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0 := by
    split
    next hx =>
      have perm (y : ℚ_[p]) (hy : ‖y‖ ≤ R) (v : V p) (hv : v ∈ s) :
          ρ p (upper y) v ∈ s := by
        obtain ⟨z, hz, rfl⟩ := (hs v).mp hv
        exact (hs _).mpr ⟨y + z, (Padic.nonarchimedean _ _).trans (max_le hy hz),
          by rw [upper_add, map_mul, Module.End.mul_apply]⟩
      have fix : ρ p (upper x) u = u := by
        unfold u
        rw [map_sum]
        refine Finset.sum_bij' (fun v _ => ρ p (upper x) v) (fun v _ => ρ p (upper (-x)) v)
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
  exact hn hu0

private theorem same_ball {x y z : ℚ_[p]} {r : ℝ} (h : ‖x - y‖ ≤ r) :
    ‖x - z‖ ≤ r ↔ ‖y - z‖ ≤ r := by
  constructor
  · intro hx
    have hy : ‖y - x‖ ≤ r := by rwa [norm_sub_rev]
    simpa using (Padic.nonarchimedean (y - x) (x - z)).trans (max_le hy hx)
  · intro hy
    simpa using (Padic.nonarchimedean (x - y) (y - z)).trans (max_le h hy)

/-- Remove one ball at a time from a finite cover of the support. -/
private theorem mem_of_cover (W : Subrepresentation (ρ p)) {r : ℝ}
    (bump : ∀ (z : ℚ_[p]) (c : ℂ), ∃ v ∈ W.toSubmodule, ev 1 v = 0 ∧
      ∀ x : ℚ_[p], ev (cell x) v = if ‖x - z‖ ≤ r then c else 0)
    (s : Set ℚ_[p]) (hs : s.Finite) (f : V p) (h : ev 1 f = 0)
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

private theorem mem_of_ball (W : Subrepresentation (ρ p))
    {R : ℝ} {u : V p} (hr : 0 < R) (hu : u ∈ W.toSubmodule) (h1 : ev 1 u = 0)
    (hne : ev (cell 0) u ≠ 0)
    (hb : ∀ x : ℚ_[p], ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0)
    (f : V p) (h : ev 1 f = 0) : f ∈ W.toSubmodule := by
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
    let d := ev (cell 0) u
    let v := ρ p (upper (-z)) (ρ p (tor t).val u)
    have hv : v ∈ W.toSubmodule := W.apply_mem_toSubmodule _ (W.apply_mem_toSubmodule _ hu)
    refine ⟨(c / d) • v, W.toSubmodule.smul_mem _ hv, ?_, fun x => ?_⟩
    · unfold v
      rw [map_smul, ev_upper, ev_one, h1, smul_zero]
    · unfold v
      rw [map_smul, smul_eq_mul, ev_act, cell_upper, ev_act, cell_tor, ev_left, hb,
        ← sub_eq_add_neg, norm_div, norm_pow]
      simp only [div_le_iff₀ (show 0 < ‖(t : ℚ_[p])‖ ^ 2 from pow_pos ha 2)]
      change c / d * (if ‖x - z‖ ≤ r then _ else _) = _
      split
      · exact div_mul_cancel₀ _ hne
      · rw [mul_zero]
  · intro x y hxy
    have heq := congrArg (ev (cell 0)) (translate_eq f ht (hxy.trans_lt hre))
    simpa only [ev_act, cell_upper, zero_add] using heq
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (hc (by simpa using hm x hx :
      x ∈ Metric.closedBall 0 M))
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    exact ⟨_, hz, hzx.le⟩

private def constVec (c : ℂ) : V p :=
  ⟨fun _ => c, IsLocallyConstant.const c, by simp⟩

private theorem exists_min (f : V p) : ∃ k, ∀ g, (ev k f).re ≤ (ev g f).re := by
  have hc : Continuous (fun g => (ev g f).re) :=
    (f.property.1.comp Complex.re).continuous
  obtain ⟨k, _, hk⟩ := (isCompact_K p).exists_isMinOn ⟨1, (K p).one_mem⟩ hc.continuousOn
  refine ⟨k, fun g => ?_⟩
  obtain ⟨b, hb, x, hx, rfl⟩ := iwasawa p g
  rw [ev_left ⟨b, hb⟩]
  exact hk hx

/-- Normalize two distinct values to differ by one, move a minimum of
the real part to the closed cell, then subtract the value there. -/
private theorem normalize (W : Subrepresentation (ρ p))
    (hc : ∀ c, constVec c ∈ W.toSubmodule)
    (f : V p) (hf : f ∈ W.toSubmodule) (hn : f ∉ steinbergConstants p) :
    ∃ v ∈ W.toSubmodule, ev 1 v = 0 ∧ (∀ g, 0 ≤ (ev g v).re) ∧ ∃ g, 0 < (ev g v).re := by
  change ¬ ∀ x y, ev x f = ev y f at hn
  push Not at hn
  obtain ⟨x, y, hxy⟩ := hn
  let u := (ev x f - ev y f)⁻¹ • f
  have hu : ev x u - ev y u = 1 := by
    unfold u
    rw [map_smul, map_smul, ← smul_sub, smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hxy)]
  obtain ⟨k, hk⟩ := exists_min u
  let v := ρ p k u - constVec (ev k u)
  have hv (g : G p) : ev g v = ev (g * k) u - ev k u := rfl
  refine ⟨v, W.toSubmodule.sub_mem
    (W.apply_mem_toSubmodule _ (W.toSubmodule.smul_mem _ hf)) (hc _), ?_, ?_, ?_⟩
  · rw [hv, one_mul, sub_self]
  · intro g
    rw [hv, Complex.sub_re]
    exact sub_nonneg.mpr (hk _)
  · refine ⟨x * k⁻¹, ?_⟩
    rw [hv, inv_mul_cancel_right, Complex.sub_re]
    have he := congrArg Complex.re hu
    rw [Complex.sub_re, Complex.one_re] at he
    linarith [hk y]

private theorem eq_top (W : Subrepresentation (ρ p)) (hc : ∀ c, constVec c ∈ W.toSubmodule)
    (f : V p) (hf : f ∈ W.toSubmodule) (hn : f ∉ steinbergConstants p) : W = ⊤ := by
  obtain ⟨v, hv, h1, hnn, hp⟩ := normalize W hc f hf hn
  obtain ⟨R, u, hr, hu, hz, hne, hb⟩ := exists_ball W v hv h1 hnn hp
  apply top_unique
  intro w _
  have hw := mem_of_ball W hr hu hz hne hb (w - constVec (ev 1 w)) (sub_self _)
  change w ∈ W.toSubmodule
  simpa using W.toSubmodule.add_mem hw (hc (ev 1 w))

private def preimage (W : Subrepresentation (steinberg p).π) : Subrepresentation (ρ p) where
  toSubmodule := W.toSubmodule.comap (steinbergConstants p).mkQ
  apply_mem_toSubmodule g _ hf := W.apply_mem_toSubmodule g hf

end Steinberg

variable (p : ℕ) [Fact p.Prime]

open Steinberg in
/-- The special quotient of unnormalised induction of the trivial character
of the Borel of SL₂(ℚ_p) is irreducible. -/
theorem steinberg_irreducible : Representation.IsIrreducible (steinberg p).π := by
  haveI : Nontrivial (Subrepresentation (steinberg p).π) := by
    obtain ⟨g, v, hv⟩ := steinberg_action_nontrivial p
    refine ⟨⊥, ⊤, fun he => hv ?_⟩
    have h : v ∈ (⊥ : Subrepresentation (steinberg p).π) := by rw [he]; trivial
    change v = 0 at h
    rw [h, map_zero]
  constructor
  intro W
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  have hw' : W.toSubmodule ≠ ⊥ := fun he => hw (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw'
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
  have ht : preimage W = ⊤ := by
    apply Steinberg.eq_top _ _ f hv
    · exact fun h => hn ((Submodule.Quotient.mk_eq_zero _).mpr h)
    · intro c
      have hz : (steinbergConstants p).mkQ (constVec c) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (fun _ _ => rfl)
      change (steinbergConstants p).mkQ (constVec c) ∈ W.toSubmodule
      rw [hz]
      exact W.toSubmodule.zero_mem
  apply top_unique
  intro w _
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) w
  change u ∈ preimage W
  rw [ht]
  trivial

open MeasureTheory
open scoped ComplexConjugate

/-- Hermitian symmetry, strict positivity and invariance for a form
linear in the second variable on the Steinberg quotient. -/
def SteinbergInvariantForm (H : (steinberg p).V → Module.Dual ℂ (steinberg p).V) : Prop :=
  (∀ w f, conj (H w f) = H f w) ∧
  (∀ f, f ≠ 0 → 0 < (H f f).re) ∧
  (∀ w f g, H ((steinberg p).π g w) ((steinberg p).π g f) = H w f)

/-- Integrability of all mixed coefficient products and Schur orthogonality
at a positive formal degree for the specified form and the project's Haar measure. -/
def SteinbergFormalDegree (H : (steinberg p).V → Module.Dual ℂ (steinberg p).V) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ f w h u : (steinberg p).V,
    Integrable (fun g => H w ((steinberg p).π g f) * conj (H u ((steinberg p).π g h)))
      (haar p) ∧
    (∫ g, H w ((steinberg p).π g f) * conj (H u ((steinberg p).π g h)) ∂haar p) =
      (d : ℂ)⁻¹ * H h f * H w u

/-- The two analytic inputs must concern the same form. -/
theorem steinberg_isDiscreteSeries_of_form
    (H : (steinberg p).V → Module.Dual ℂ (steinberg p).V)
    (hH : SteinbergInvariantForm p H) (hd : SteinbergFormalDegree p H) :
    SmoothRep.IsDiscreteSeries p (steinberg p) := by
  obtain ⟨d, hd, h⟩ := hd
  exact ⟨steinberg_irreducible p, H, d, hH.1, hH.2.1, hH.2.2, hd, h⟩

namespace Steinberg
open PrincipalSeries Matrix Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

/- The height-one slice of the Iwasawa decomposition represents the
diagonal torus orbits up to the compact diagonal units. -/

private theorem unram : IsUnramified (1 : UnitaryChar p) := fun _ _ => rfl

private def height (g : G p) := ((sphericalVector unram).val g).re

private theorem height_lc : IsLocallyConstant (height (p := p)) :=
  (sphericalVector unram).property.1.comp Complex.re

private theorem height_left (b : B p) (g : G p) :
    height (b.val * g) = ‖(borelUnit p b : ℚ_[p])‖ * height g := by
  unfold height
  rw [(sphericalVector unram).property.2 b g]
  simp [inducingChar, sqrt_modularCharacter]

private theorem height_K {k : G p} (hk : k ∈ K p) : height k = 1 := by
  simp [height, sphericalVector_on_K unram k hk]

private theorem height_upper (x : ℚ_[p]) (k : G p) :
    height (upper x * k) = height k := by
  have h := height_left (⟨upper x, rfl⟩ : B p) k
  change height (upper x * k) = ‖(1 : ℚ_[p])‖ * height k at h
  simpa using h

private theorem decomp (g : G p) :
    ∃ (a : ℚ_[p]ˣ) (x : ℚ_[p]) (k : G p), k ∈ K p ∧
      g = (tor a).val * (upper x * k) ∧ height g = ‖(a : ℚ_[p])‖ := by
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa p g
  obtain ⟨t, ht, n, hn, rfl⟩ := (mem_B_iff_mul p b).mp hb
  let a := torusEquiv p ⟨t, ht⟩
  have he : (tor a).val = t :=
    congrArg Subtype.val ((torusEquiv p).symm_apply_apply ⟨t, ht⟩)
  let x := (unipotentEquiv p ⟨n, hn⟩).toAdd
  have hx : upper x = n :=
    congrArg Subtype.val ((unipotentEquiv p).symm_apply_apply ⟨n, hn⟩)
  refine ⟨a, x, k, hk, by rw [he, hx, mul_assoc], ?_⟩
  rw [← he, ← hx, mul_assoc, height_left, height_upper, height_K hk, mul_one]
  rfl

private theorem tor_mem_K (a : ℚ_[p]ˣ) (ha : ‖(a : ℚ_[p])‖ = 1) :
    (tor a).val ∈ K p := by
  let u : ℤ_[p] := ⟨a, ha.le⟩
  let v : ℤ_[p] := ⟨↑a⁻¹, by simp [Units.val_inv_eq_inv_val, ha]⟩
  have huv : u * v = 1 := by
    apply PadicInt.ext
    change (a : ℚ_[p]) * (↑a⁻¹ : ℚ_[p]) = 1
    simp
  refine ⟨⟨!![u, 0; 0, v], by simp [det_fin_two_of, huv]⟩, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private abbrev St (p : ℕ) [Fact p.Prime] := (steinberg p).V

/-- Evaluation at the two points of an ordered pair, modulo constants. -/
private def diff (g : G p) : Module.Dual ℂ (St p) :=
  (steinbergConstants p).liftQ (ev (cell 0 * g) - ev g)
    (by
      intro f hf
      change ev (cell 0 * g) f - ev g f = 0
      exact sub_eq_zero.mpr (hf _ _))

private theorem diff_mk (g : G p) (f : V p) :
    diff g ((steinbergConstants p).mkQ f) = ev (cell 0 * g) f - ev g f := rfl

private theorem diff_act (g a : G p) (f : St p) :
    diff g ((steinberg p).π a f) = diff (g * a) f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) f
  change ev ((cell 0 * g) * a) f - ev (g * a) f = ev (cell 0 * (g * a)) f - ev (g * a) f
  rw [mul_assoc]

private theorem diff_tor (a : ℚ_[p]ˣ) (g : G p) (f : St p) :
    diff ((tor a).val * g) f = diff g f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) f
  change ev (cell 0 * ((tor a).val * g)) f - ev ((tor a).val * g) f = _
  rw [← mul_assoc, cell_tor, zero_div, mul_assoc, ev_left, ev_left]
  rfl

private theorem diff_lc (f : St p) : IsLocallyConstant (fun g => diff g f) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) f
  have hc : Continuous (fun g : G p => cell 0 * g) := continuous_const.mul continuous_id
  exact (f.property.1.comp_continuous hc).sub f.property.1

private def cut (g : G p) : Module.Dual ℂ (St p) :=
  if height g = 1 then diff g else 0

private theorem cut_lc (f : St p) : IsLocallyConstant (fun g => cut g f) := by
  have h := (height_lc.prodMk (diff_lc f)).comp
    (fun z : ℝ × ℂ => if z.1 = 1 then z.2 else 0)
  have he : (fun g => cut g f) = fun g => if height g = 1 then diff g f else 0 := by
    funext g
    by_cases hg : height g = 1 <;> simp [cut, hg]
  rw [he]
  exact h

/-- The open-cell support bound is uniform over K, since the K-orbit is finite. -/
private theorem uniform_bound (f : St p) :
    ∃ R : ℝ, ∀ k ∈ K p, ∀ x : ℚ_[p], diff (upper x * k) f ≠ 0 → ‖x‖ ≤ R := by
  have hb (v : St p) : ∃ R : ℝ, ∀ x : ℚ_[p], diff (upper x) v ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
    obtain ⟨R, _, h⟩ := bounded_cell (u - constVec (ev 1 u)) (sub_self _)
    refine ⟨R, fun x hx => h x ?_⟩
    change ev (cell 0 * upper x) u - ev (upper x) u ≠ 0 at hx
    have he : ev (upper x) u = ev 1 u := by
      simpa only [ev_act, one_mul] using ev_upper x u
    rw [cell_upper, zero_add, he] at hx
    exact hx
  choose R hR using hb
  letI : CompactSpace (K p : Set (G p)) := isCompact_iff_compactSpace.mp (isCompact_K p)
  have hfin := (((SmoothRep.orbit_locallyConstant p (steinberg p) f).comp R).comp_continuous
    (continuous_subtype_val (p := fun k => k ∈ K p))).range_finite
  obtain ⟨M, hm⟩ := hfin.bddAbove
  refine ⟨M, fun k hk x hx => (hR ((steinberg p).π k f) x ?_).trans ?_⟩
  · rwa [diff_act]
  · exact hm ⟨⟨k, hk⟩, rfl⟩

private theorem cut_compact (f : St p) : HasCompactSupport (fun g => cut g f) := by
  obtain ⟨R, hR⟩ := uniform_bound f
  have hu : Continuous (upper (p := p)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_K p).mul (((isCompact_closedBall (0 : ℚ_[p]) R).image hu).mul (isCompact_K p)))
  intro g hg
  change cut g f ≠ 0 at hg
  have hh : height g = 1 := by
    by_contra hn
    simp [cut, hn] at hg
  rw [cut, if_pos hh] at hg
  obtain ⟨a, x, k, hk, rfl, ha⟩ := decomp g
  rw [diff_tor] at hg
  exact ⟨_, tor_mem_K a (ha.symm.trans hh), _, ⟨_, ⟨x, by simpa using hR k hk x hg, rfl⟩,
    k, hk, rfl⟩, rfl⟩

private theorem cut_nonzero (f : St p) (hf : f ≠ 0) : ∃ g, cut g f ≠ 0 := by
  by_contra! hz
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) f
  have he (g : G p) : ev g u = ev 1 u := by
    rcases closed_or_cell g u with h | ⟨x, h⟩
    · exact h
    have hx := hz (upper x)
    have ht : height (upper x) = 1 := by
      simpa only [mul_one, height_K (K p).one_mem] using height_upper x 1
    rw [cut, if_pos ht] at hx
    change ev (cell 0 * upper x) u - ev (upper x) u = 0 at hx
    rw [cell_upper, zero_add] at hx
    exact h.trans ((sub_eq_zero.mp hx).trans (by
      simpa only [ev_act, one_mul] using ev_upper x u))
  exact hf ((Submodule.Quotient.mk_eq_zero _).mpr fun x y => (he x).trans (he y).symm)

private def integrand (w f : St p) (g : G p) := cut g f * conj (cut g w)

private theorem integrand_cont (w f : St p) : Continuous (integrand w f) :=
  (cut_lc f).continuous.mul (cut_lc w).continuous.star

private theorem integrand_compact (w f : St p) : HasCompactSupport (integrand w f) :=
  (cut_compact f).mul_right (f' := fun g => conj (cut g w))

/-- Pair boundary differences on the height-one slice using Haar measure.
This choice fixes the scale of the invariant form. -/
def pair (w : (steinberg p).V) : Module.Dual ℂ (steinberg p).V where
  toFun f := ∫ g, integrand w f g ∂haar p
  map_add' f h := by
    simp only [integrand, map_add, add_mul]
    exact integral_add
      ((integrand_cont w f).integrable_of_hasCompactSupport (integrand_compact w f))
      ((integrand_cont w h).integrable_of_hasCompactSupport (integrand_compact w h))
  map_smul' c f := by
    simp only [integrand, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [integral_const_mul]

private theorem pair_conj (w f : St p) : conj (pair w f) = pair f w := by
  change conj (∫ g, integrand w f g ∂haar p) = ∫ g, integrand f w g ∂haar p
  rw [← integral_conj]
  simp only [integrand, map_mul, starRingEnd_self_apply, mul_comm (conj _)]

private theorem pair_pos (f : St p) (hf : f ≠ 0) : 0 < (pair f f).re := by
  obtain ⟨a, ha⟩ := cut_nonzero f hf
  have hc : Continuous (fun x => ‖cut x f‖ ^ 2) := (cut_lc f).continuous.norm.pow 2
  have hs : HasCompactSupport (fun x => ‖cut x f‖ ^ 2) := by
    apply HasCompactSupport.intro (cut_compact f).isCompact
    intro x hx
    have hz : cut x f = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    simp [hz]
  have hi := integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (μ := haar p) hs)
    (fun _ => sq_nonneg _) (x := a) (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  change 0 < (∫ g, integrand f f g ∂haar p).re
  simpa only [integrand, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
    Complex.ofReal_re] using hi

/-- Split a compactly supported integral into finitely many fibres of a
locally constant function. -/
private theorem split_integral (F : G p → ℂ) (hc : Continuous F) (hs : HasCompactSupport F)
    (L : G p → ℝ) (hl : IsLocallyConstant L) :
    ∃ s : Finset ℝ, ∀ t : Finset ℝ, s ⊆ t →
      (∫ g, F g ∂haar p) = ∑ r ∈ t, ∫ g, (if L g = r then F g else 0) ∂haar p := by
  classical
  letI : CompactSpace (tsupport F) := isCompact_iff_compactSpace.mp hs.isCompact
  let s := (hl.comp_continuous (continuous_subtype_val (p := fun g => g ∈ tsupport F))).range_finite
  refine ⟨s.toFinset, fun t ht => ?_⟩
  have hi (r : ℝ) : Integrable (fun g => if L g = r then F g else 0) (haar p) := by
    exact (hc.integrable_of_hasCompactSupport hs).indicator (hl.isOpen_fiber r).measurableSet
  rw [← integral_finsetSum t (f := fun r g => if L g = r then F g else 0) (fun r _ => hi r)]
  apply integral_congr_ae
  filter_upwards with g
  by_cases hg : F g = 0
  · simp [hg]
  have hm : L g ∈ t := ht (s.mem_toFinset.mpr ⟨⟨g, subset_tsupport _ hg⟩, rfl⟩)
  simp [hm]

private theorem height_tor (a : ℚ_[p]ˣ) (g : G p) :
    height ((tor a).val * g) = ‖(a : ℚ_[p])‖ * height g :=
  height_left (tor a) g

/-- On the fibre of height r after right translation, left multiplication
by a diagonal element of height r⁻¹ restores height one. -/
private theorem fibre_eq (w f : St p) (a : G p) (r : ℝ) :
    (∫ g, (if height (g * a) = r then
        integrand ((steinberg p).π a w) ((steinberg p).π a f) g else 0) ∂haar p) =
    ∫ g, (if (height (g * a⁻¹))⁻¹ = r then integrand w f g else 0) ∂haar p := by
  by_cases hr : ∃ u : ℚ_[p]ˣ, ‖(u : ℚ_[p])‖ = r
  · obtain ⟨u, rfl⟩ := hr
    let t := (tor u⁻¹).val
    let F (g : G p) := if (height (g * a⁻¹))⁻¹ = ‖(u : ℚ_[p])‖ then integrand w f g else 0
    have he : (∫ g, F (t * (g * a)) ∂haar p) = ∫ g, F g ∂haar p :=
      (integral_mul_right_eq_self (fun g => F (t * g)) a).trans (integral_mul_left_eq_self F t)
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards with g
    have hu : ‖(u : ℚ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
    have h1 : (height (t * (g * a) * a⁻¹))⁻¹ = ‖(u : ℚ_[p])‖ ↔ height g = 1 := by
      rw [mul_assoc, mul_inv_cancel_right]
      unfold t
      rw [height_tor, Units.val_inv_eq_inv_val, norm_inv, inv_eq_iff_eq_inv]
      exact (mul_eq_left₀ (inv_ne_zero hu))
    have h2 : height (t * (g * a)) = 1 ↔ height (g * a) = ‖(u : ℚ_[p])‖ := by
      unfold t
      rw [height_tor, Units.val_inv_eq_inv_val, norm_inv, inv_mul_eq_one₀ hu]
      exact eq_comm
    unfold F integrand cut
    simp only [h1, h2]
    by_cases hg : height g = 1 <;> by_cases ha : height (g * a) = ‖(u : ℚ_[p])‖ <;>
      simp [hg, ha, diff_act, t, diff_tor]
  · have h1 (g : G p) : height g ≠ r := by
      obtain ⟨u, _, _, _, _, h⟩ := decomp g
      exact fun he => hr ⟨u, h.symm.trans he⟩
    have h2 (g : G p) : (height g)⁻¹ ≠ r := by
      obtain ⟨u, _, _, _, _, h⟩ := decomp g
      exact fun he => hr ⟨u⁻¹, by rwa [Units.val_inv_eq_inv_val, norm_inv, ← h]⟩
    simp [h1, h2]

private theorem pair_act (w f : St p) (a : G p) :
    pair ((steinberg p).π a w) ((steinberg p).π a f) = pair w f := by
  let W := (steinberg p).π a w
  let V' := (steinberg p).π a f
  obtain ⟨s, hs⟩ := split_integral _ (integrand_cont W V') (integrand_compact W V')
    (fun g => height (g * a)) (height_lc.comp_continuous (continuous_id.mul continuous_const))
  obtain ⟨t, ht⟩ := split_integral _ (integrand_cont w f) (integrand_compact w f)
    (fun g => (height (g * a⁻¹))⁻¹)
    ((height_lc.comp_continuous (continuous_id.mul continuous_const)).comp Inv.inv)
  exact (hs (s ∪ t) Finset.subset_union_left).trans
    ((Finset.sum_congr rfl (fun r _ => fibre_eq w f a r)).trans
      (ht (s ∪ t) Finset.subset_union_right).symm)

end Steinberg

/-- The boundary-difference form on Steinberg is positive definite,
Hermitian and invariant under the full group. -/
theorem steinberg_invariantForm : SteinbergInvariantForm p Steinberg.pair :=
  ⟨Steinberg.pair_conj, Steinberg.pair_pos, Steinberg.pair_act⟩

/-- The remaining input is integrability and the positive formal-degree
identity for the boundary-difference form. -/
theorem steinberg_isDiscreteSeries_of_formalDegree
    (hd : SteinbergFormalDegree p Steinberg.pair) :
    SmoothRep.IsDiscreteSeries p (steinberg p) :=
  steinberg_isDiscreteSeries_of_form p _ (steinberg_invariantForm p) hd

open SmoothRep in
/-- The fixed spaces of the quotient are images of the corresponding fixed
spaces upstairs, by averaging with the level idempotent. -/
theorem steinberg_admissible : SmoothRep.Admissible p (steinberg p) := by
  intro n
  let I := borelInduction p 1
  let U := fixedSubmodule p I n
  haveI : (SLZ.congruence p n).FiniteIndex := Subgroup.finiteIndex_ker (SLZ.reduceMod p n)
  let E : U →ₗ[ℂ] ((SLZ p ⧸ SLZ.congruence p n) → ℂ) :=
    { toFun := fun f q => (f.val : borelInductionSpace p 1).val (SLZ.toG p q.out)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℂ U := by
    apply FiniteDimensional.of_injective E
    apply (injective_iff_map_eq_zero E).mpr
    intro f hf
    let v : borelInductionSpace p 1 := f.val
    have hK (k : SLZ p) : v.val (SLZ.toG p k) = 0 := by
      have hz : v.val (SLZ.toG p (k : SLZ p ⧸ SLZ.congruence p n).out) = 0 := congrFun hf k
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (SLZ.congruence p n) k
      have hfix : I.π (SLZ.toG p u.val) v = v := f.property _ ⟨u.val, u.property, rfl⟩
      rw [hu, map_mul] at hz
      exact (congrArg (Steinberg.ev (SLZ.toG p k)) hfix).symm.trans hz
    apply Subtype.ext
    change v = 0
    apply Subtype.ext
    funext g
    obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa p g
    exact (Steinberg.ev_left ⟨b, hb⟩ _ v).trans (hK k)
  let q : I.V →ₗ[ℂ] (steinberg p).V := (steinbergConstants p).mkQ
  have he : fixedSubmodule p (steinberg p) n = U.map q := by
    apply le_antisymm
    · rw [← heckeAction_levelUnit_range]
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
      refine ⟨heckeAction p I (levelUnit p n) u, ?_, ?_⟩
      · rw [show U = _ from (heckeAction_levelUnit_range p I n).symm]
        exact ⟨_, rfl⟩
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      rw [map_sub, ← LinearMap.comp_apply, heckeAction_pair, heckeAction_pair]
      exact sub_self _
    · rintro _ ⟨v, hv, rfl⟩ g hg
      exact congrArg q (hv g hg)
  rw [he]
  infer_instance

/-- One nonzero vector whose diagonal coefficient lies in L². No degree
or mixed-product identity is assumed. -/
def SteinbergL2 (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ v : (steinberg p).V, v ≠ 0 ∧
    MemLp (fun g => Steinberg.pair v ((steinberg p).π g v)) 2 (haar p)

namespace Steinberg
open SmoothRep
variable {p : ℕ} [Fact p.Prime]

private abbrev act (g : G p) := (steinberg p).π g

private theorem cyclic (v : St p) (hv : v ≠ 0) (P : St p → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hg : ∀ g x, P x → P (act g x)) (h : P v) : ∀ x, P x := by
  let W : Subrepresentation (steinberg p).π :=
    ⟨{ carrier := {x | P x}, add_mem' := fun {_ _} => ha _ _, zero_mem' := hz,
       smul_mem' := fun c {_} => hs c _ }, fun g {_} => hg g _⟩
  haveI := steinberg_irreducible p
  have ht : W = ⊤ := by
    apply (eq_bot_or_eq_top W).resolve_left
    intro he
    have hw : v ∈ W := h
    rw [he] at hw
    exact hv hw
  intro x
  change x ∈ W
  rw [ht]
  trivial

private theorem pair_add (x y z : St p) : pair (x + y) z = pair x z + pair y z := by
  rw [← pair_conj, map_add, map_add, pair_conj, pair_conj]

private theorem pair_smul (c : ℂ) (x y : St p) : pair (c • x) y = conj c * pair x y := by
  rw [← pair_conj, map_smul, smul_eq_mul, map_mul, pair_conj]

private theorem pair_move (a : G p) (x y : St p) : pair (act a x) y = pair x (act a⁻¹ y) := by
  conv_rhs => rw [← pair_act _ _ a]
  simp only [act, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

private def mc (x y : St p) := fun g : G p => pair x (act g y)

private theorem all_L2 (h : SteinbergL2 p) (x y : St p) : MemLp (mc x y) 2 (haar p) := by
  obtain ⟨v, hv, h⟩ := h
  refine cyclic v hv (fun u => MemLp (fun g => pair x (act g u)) 2 (haar p)) ?_ ?_ ?_ ?_ ?_ y
  · simp
  · intro a b ha hb
    simpa only [Pi.add_def, map_add] using ha.add hb
  · intro c a ha
    simpa only [map_smul, smul_eq_mul] using ha.const_mul c
  · intro g a ha
    simpa only [Function.comp_def, act, map_mul, Module.End.mul_apply] using
      ha.comp_measurePreserving (measurePreserving_mul_right (haar p) g)
  refine cyclic v hv (fun u => MemLp (fun g => pair u (act g v)) 2 (haar p)) ?_ ?_ ?_ ?_ h x
  · have he (z : St p) : pair (0 : St p) z = 0 := by rw [← pair_conj, map_zero, map_zero]
    simp [he]
  · intro a b ha hb
    simpa only [Pi.add_def, pair_add] using ha.add hb
  · intro c a ha
    simpa only [pair_smul] using ha.const_mul (conj c)
  · intro g a ha
    simp only [pair_move]
    simpa only [Function.comp_def, act, map_mul, Module.End.mul_apply] using
      ha.comp_measurePreserving (measurePreserving_mul_left (haar p) g⁻¹)

/-- An invariant sesquilinear form is scalar on Steinberg. Compare the
two forms on one nonzero finite-dimensional fixed space, then average
the second argument and use cyclicity in the first. -/
private theorem scalar (A : St p → Module.Dual ℂ (St p))
    (add : ∀ x y z, A (x + y) z = A x z + A y z)
    (smul : ∀ (c : ℂ) x y, A (c • x) y = conj c * A x y)
    (inv : ∀ g x y, A (act g x) (act g y) = A x y) :
    ∃ c : ℂ, ∀ x y, A x y = c * pair x y := by
  obtain ⟨g, v, hv⟩ := steinberg_action_nontrivial p
  obtain ⟨n, hn⟩ := (steinberg p).smooth v
  let U := fixedSubmodule p (steinberg p) n
  haveI : Nontrivial U := ⟨⟨v, hn⟩, 0, fun he => hv (by
    have hz : v = 0 := congrArg Subtype.val he
    rw [hz, map_zero])⟩
  haveI : FiniteDimensional ℂ U := steinberg_admissible p n
  let b := Module.finBasis ℂ U
  let M : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun x i => pair (b i).val x.val
      map_add' := by intros; ext1; exact map_add _ _ _
      map_smul' := by intros; ext1; exact map_smul _ _ _ }
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    have he : (pair x.val).comp U.subtype = 0 := by
      apply b.ext
      intro i
      change pair x.val (b i).val = 0
      rw [← pair_conj, show pair (b i).val x.val = 0 from congrFun hx i, map_zero]
    by_contra h
    have hz : pair x.val x.val = 0 := DFunLike.congr_fun he x
    exact (pair_pos x.val (fun he => h (Subtype.ext he))).ne' (congrArg Complex.re hz)
  have hs : Function.Surjective M := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M) ?_).mp hi
    rw [Module.finrank_pi, Fintype.card_fin]
  let e := LinearEquiv.ofBijective M ⟨hi, hs⟩
  let N : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun x i => conj (A x.val (b i).val)
      map_add' := by
        intro x y
        ext1 i
        simp [add]
      map_smul' := by
        intro c x
        ext1 i
        simp [smul] }
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp N)
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  have he : N x = r • M x := by
    have h := congrArg e hx.apply_eq_smul
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, map_smul] at h
    exact h
  have hfix : (A x.val).comp U.subtype = conj r • (pair x.val).comp U.subtype := by
    apply b.ext
    intro i
    have h : conj (A x.val (b i).val) = r * pair (b i).val x.val := congrFun he i
    change A x.val (b i).val = conj r * pair x.val (b i).val
    simpa only [starRingEnd_self_apply, map_mul, pair_conj] using congrArg conj h
  have move (a : G p) (y z : St p) : A (act a y) z = A y (act a⁻¹ z) := by
    conv_rhs => rw [← inv a]
    simp only [act, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have avg (l : Module.Dual ℂ (St p))
      (hl : ∀ a ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ y, l (act a y) = l y)
      (y : St p) : l (heckeAction p (steinberg p) (levelUnit p n) y) = l y := by
    rw [heckeAction_pair]
    calc
      _ = ∫ a, (levelUnit p n).val a * l y ∂haar p := by
        apply integral_congr_ae
        filter_upwards with a
        by_cases ha : a ∈ (SLZ.congruence p n).map (SLZ.toG p)
        · rw [hl a ha]
        · rw [levelUnit, averagingIdempotent_apply, Set.indicator_of_notMem ha, zero_mul, zero_mul]
      _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]
  refine ⟨conj r, cyclic x.val (fun h => hx.2 (Subtype.ext h))
    (fun u => ∀ y, A u y = conj r * pair u y) ?_ ?_ ?_ ?_ ?_⟩
  · intro y
    have h0 := smul 0 0 y
    have hp := pair_smul 0 0 y
    simp only [zero_smul, map_zero, zero_mul] at h0 hp
    rw [h0, hp, mul_zero]
  · intro u v hu hv y
    rw [add, pair_add, hu, hv, mul_add]
  · intro c u hu y
    rw [smul, pair_smul, hu, mul_left_comm]
  · intro a u hu y
    rw [move, pair_move, hu]
  · intro y
    have hy : heckeAction p (steinberg p) (levelUnit p n) y ∈ U := by
      rw [show U = _ from (heckeAction_levelUnit_range p (steinberg p) n).symm]
      exact ⟨_, rfl⟩
    have hA := avg (A x.val) (fun a ha z => by
      simpa only [act, x.property a ha] using inv a x.val z) y
    have hB := avg (pair x.val) (fun a ha z => by
      simpa only [act, x.property a ha] using pair_act x.val z a) y
    rw [← hA, ← hB]
    exact DFunLike.congr_fun hfix ⟨_, hy⟩

private theorem mixed_int (h : SteinbergL2 p) (w u x y : St p) :
    Integrable (fun g => pair w (act g y) * conj (pair u (act g x))) (haar p) :=
  (all_L2 h w y).integrable_mul (all_L2 h u x).star

private def mixed (w u x y : St p) :=
  ∫ g, pair w (act g y) * conj (pair u (act g x)) ∂haar p

private theorem scalar_right (h : SteinbergL2 p) (w u : St p) :
    ∃ c : ℂ, ∀ x y, mixed w u x y = c * pair x y := by
  let A (x : St p) : Module.Dual ℂ (St p) :=
    { toFun := mixed w u x
      map_add' := by
        intro y z
        simp only [mixed, map_add, add_mul]
        exact integral_add (mixed_int h w u x y) (mixed_int h w u x z)
      map_smul' := by
        intro c y
        simp only [mixed, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [integral_const_mul] }
  apply scalar A
  · intro x y z
    change mixed w u (x + y) z = mixed w u x z + mixed w u y z
    simp only [mixed, map_add, mul_add]
    exact integral_add (mixed_int h w u x z) (mixed_int h w u y z)
  · intro c x y
    change mixed w u (c • x) y = conj c * mixed w u x y
    simp only [mixed, map_smul, smul_eq_mul, map_mul]
    simp_rw [mul_left_comm _ (conj c), integral_const_mul]
  · intro a x y
    change mixed w u (act a x) (act a y) = mixed w u x y
    simpa only [mixed, act, map_mul, Module.End.mul_apply] using
      integral_mul_right_eq_self (μ := haar p)
        (fun g => pair w (act g y) * conj (pair u (act g x))) a

private theorem scalar_left (h : SteinbergL2 p) (x y : St p) :
    ∃ c : ℂ, ∀ w u, mixed w u x y = c * pair w u := by
  let A (w : St p) : Module.Dual ℂ (St p) :=
    { toFun := fun u => mixed w u x y
      map_add' := by
        intro u v
        simp only [mixed, pair_add, map_add, mul_add]
        exact integral_add (mixed_int h w u x y) (mixed_int h w v x y)
      map_smul' := by
        intro c u
        simp only [mixed, pair_smul, map_mul, starRingEnd_self_apply, smul_eq_mul,
          RingHom.id_apply]
        simp_rw [mul_left_comm _ c, integral_const_mul] }
  apply scalar A
  · intro u v w
    change mixed (u + v) w x y = mixed u w x y + mixed v w x y
    simp only [mixed, pair_add, add_mul]
    exact integral_add (mixed_int h u w x y) (mixed_int h v w x y)
  · intro c w u
    change mixed (c • w) u x y = conj c * mixed w u x y
    simp only [mixed, pair_smul, mul_assoc]
    rw [integral_const_mul]
  · intro a w u
    change mixed (act a w) (act a u) x y = mixed w u x y
    simp only [mixed, pair_move]
    simpa only [act, map_mul, Module.End.mul_apply] using
      integral_mul_left_eq_self (μ := haar p)
        (fun g => pair w (act g y) * conj (pair u (act g x))) a⁻¹

end Steinberg

open Steinberg in
/-- Square-integrability of one diagonal coefficient suffices for all
mixed products and the full positive formal-degree identity. -/
theorem steinberg_formalDegree_of_L2 (h : SteinbergL2 p) :
    SteinbergFormalDegree p Steinberg.pair := by
  let v := h.choose
  have hv : v ≠ 0 := h.choose_spec.1
  let b := (pair v v).re
  let m := ∫ g, ‖mc v v g‖ ^ 2 ∂haar p
  have hb : 0 < b := pair_pos v hv
  have he : (b : ℂ) = pair v v := Complex.conj_eq_iff_re.mp (pair_conj _ _)
  have hb' : pair v v ≠ 0 := he ▸ Complex.ofReal_ne_zero.mpr hb.ne'
  have hm : 0 < m := by
    have hc : Continuous (mc v v) :=
      ((SmoothRep.orbit_locallyConstant p (steinberg p) v).comp (pair v)).continuous
    have hi : Integrable (fun g => ‖mc v v g‖ ^ 2) (haar p) :=
      MemLp.integrable_norm_pow (p := 2) (by simpa using all_L2 h v v) (by decide)
    refine integral_pos_of_integrable_nonneg_nonzero (hc.norm.pow 2) hi
      (fun _ => sq_nonneg _) (x := 1) ?_
    simp [mc, act, hb']
  have hm' : (m : ℂ) = mixed v v v v := by
    simp only [mixed, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
    rfl
  refine ⟨b ^ 2 / m, by positivity, fun f w x u => ⟨mixed_int h w u x f, ?_⟩⟩
  change mixed w u x f = _ * pair x f * pair w u
  obtain ⟨c, hc⟩ := scalar_right h w u
  obtain ⟨d, hd⟩ := scalar_left h v v
  have hcd := (hc v v).symm.trans (hd w u)
  rw [hc, Complex.ofReal_div, Complex.ofReal_pow, he, hm', hd, inv_div]
  field_simp
  linear_combination pair x f * hcd

/-- Steinberg is discrete series provided one nonzero vector has a
square-integrable diagonal coefficient in the boundary-difference form. -/
theorem steinberg_isDiscreteSeries_of_L2 (h : SteinbergL2 p) :
    SmoothRep.IsDiscreteSeries p (steinberg p) :=
  steinberg_isDiscreteSeries_of_formalDegree p (steinberg_formalDegree_of_L2 p h)

end PadicPlancherelSL2.G
