/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.TemperedCoefficients
import PadicPlancherelSL2.Plancherel.PrincipalSeriesParameter
import PadicPlancherelSL2.HarmonicAnalysis.Unimodular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Temperedness of the unitary principal series over ℚ₂

`principalSeries_isTemperedCoeff` proves analytic temperedness for every
unitary inducing character. Its specialization `unramifiedChar_isTemperedCoeff`
has no restriction on the angle.

* On the Iwasawa fibre of height |a|, `unfold_fibre` writes Haar integration
  in the coordinates t(a) n(x) k. In the translated compact pairing the
  admissible x form a ball of measure |a|⁻². This cancels the |a|² from
  the product of the two inducing factors, giving `pair_invariant`.
* Compactness on K bounds each coefficient by a multiple of `xi`, the
  K-average of the positive height. On the shell of entrywise radius 2ⁿ,
  lower unipotent averaging gives `xi_shell`, a bound of 2(2n+1) / 2ⁿ.
* The same Iwasawa coordinates give `volume_box`, an upper bound of
  (2n+1) 2²ⁿ for the volume. In the (2+ε)-moment only a polynomial
  times 2^(-nε) remains, giving `xi_memLp`.

In a migration to `IsTemperedCoeff`, the general theorem supplies the
temperedness field of `principalSeriesTempered`. Its proof up to that
theorem can be placed below the parameter and pushforward modules in the
import graph, leaving the angle specialization downstream.
-/

noncomputable section

namespace PadicPlancherelSL2.G.PrincipalSeries

open MeasureTheory Matrix ComplexConjugate GindikinKarpelevich
open scoped ENNReal

namespace Tempered

open MeasureTheory.Measure

/-! ## Additive volumes and Iwasawa coordinates -/

-- The ball computation in GindikinKarpelevich is private. We need all
-- integral radii, including negative powers, for the Jacobian below.
private def D (n : ℤ) := Metric.closedBall (0 : ℚ_[2]) (2 ^ n)

private lemma mem_D {x : ℚ_[2]} {n : ℤ} : x ∈ D n ↔ ‖x‖ ≤ 2 ^ n := by
  simp [D]

private lemma nested (n : ℤ) : D n ⊆ D (n + 1) :=
  Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ (by norm_num) (by omega))

private lemma shell_iff {n : ℤ} {x : ℚ_[2]} :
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
private lemma shell_volume (n : ℤ) : cellHaar.real (D (n + 1) \ D n) = cellHaar.real (D n) := by
  let t := (2 : ℚ_[2]) ^ (-(n + 1))
  have ht : ‖t‖ = 2 ^ (n + 1) := by
    simpa only [t, Nat.cast_ofNat, neg_neg] using Padic.norm_p_zpow (p := 2) (-(n + 1))
  have ht0 : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ (by positivity : (0 : ℝ) < 2 ^ (n + 1)))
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

private lemma volume (n : ℤ) : cellHaar.real (D n) = 2 ^ n := by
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

private def upper (x : ℚ_[2]) : G 2 :=
  ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

private lemma upper_cont : Continuous upper := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

private lemma upper_add (x y : ℚ_[2]) : upper (x + y) = upper x * upper y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, mul_apply, Fin.sum_univ_two, add_comm]

private lemma upper_neg (x : ℚ_[2]) : upper (-x) = (upper x)⁻¹ := by
  apply Subtype.ext
  rw [SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private lemma upper_K (x : ℚ_[2]) : upper x ∈ K 2 ↔ ‖x‖ ≤ 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have h : ‖(upper x).val 0 1‖ ≤ 1 := by rw [← hk]; exact (k.val 0 1).property
    exact h
  · intro h
    refine ⟨⟨!![1, (⟨x, h⟩ : ℤ_[2]); 0, 1], by simp [det_fin_two_of]⟩, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private def tor (a : ℚ_[2]ˣ) : B 2 :=
  Subgroup.inclusion (T_le_B 2) ((torusEquiv 2).symm a)

private lemma commute (a : ℚ_[2]ˣ) (x : ℚ_[2]) :
    (tor a).val * upper x = upper ((a : ℚ_[2]) ^ 2 * x) * (tor a).val := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tor, torusEquiv, upper, mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]
  field_simp

private lemma unram : IsUnramified (1 : UnitaryChar 2) := fun _ _ => rfl

/-- Positive Iwasawa height, normalized to one on K. -/
def height (g : G 2) := ‖(sphericalVector unram).val g‖

private lemma height_lc : IsLocallyConstant height :=
  (sphericalVector unram).property.1.comp norm

private lemma inducing_norm (χ : UnitaryChar 2) (b : B 2) :
    ‖inducingChar 2 χ b‖ = ‖(borelUnit 2 b : ℚ_[2])‖ := by
  simp [inducingChar, sqrt_modularCharacter]

private lemma height_left (b : B 2) (g : G 2) :
    height (b.val * g) = ‖(borelUnit 2 b : ℚ_[2])‖ * height g := by
  unfold height
  rw [(sphericalVector unram).property.2 b g, norm_mul, inducing_norm]

private lemma height_K {k : G 2} (hk : k ∈ K 2) : height k = 1 := by
  simp [height, sphericalVector_on_K unram k hk]

private lemma height_upper (x : ℚ_[2]) (g : G 2) : height (upper x * g) = height g := by
  have h := height_left (⟨upper x, rfl⟩ : B 2) g
  change height (upper x * g) = ‖(1 : ℚ_[2])‖ * height g at h
  simpa using h

private lemma height_tor (a : ℚ_[2]ˣ) (g : G 2) :
    height ((tor a).val * g) = ‖(a : ℚ_[2])‖ * height g := height_left (tor a) g

private lemma decomp (g : G 2) (hg : height g = 1) :
    ∃ y : ℚ_[2], ∃ k ∈ K 2, g = upper y * k := by
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 g
  rw [height_left ⟨b, hb⟩, height_K hk, mul_one] at hg
  let a := borelUnit 2 ⟨b, hb⟩
  have ha : ‖(a : ℚ_[2])‖ = 1 := hg
  have ht : (tor a).val ∈ K 2 := by
    let u : ℤ_[2] := ⟨a, ha.le⟩
    let v : ℤ_[2] := ⟨↑a⁻¹, by simp [Units.val_inv_eq_inv_val, ha]⟩
    have huv : u * v = 1 := by
      apply PadicInt.ext
      change (a : ℚ_[2]) * (↑a⁻¹ : ℚ_[2]) = 1
      simp
    refine ⟨⟨!![u, 0; 0, v], by simp [det_fin_two_of, huv]⟩, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let n : B 2 := ⟨b, hb⟩ * (tor a)⁻¹
  have hn : n.val ∈ N 2 := by
    change n ∈ (N 2).subgroupOf (B 2)
    rw [N_eq_ker, MonoidHom.mem_ker]
    unfold n
    rw [map_mul, map_inv]
    exact mul_inv_cancel a
  have he : upper (n.val.val 0 1) = n.val :=
    congrArg Subtype.val ((unipotentEquiv 2).symm_apply_apply ⟨_, hn⟩)
  refine ⟨n.val.val 0 1, _, (K 2).mul_mem ht hk, ?_⟩
  rw [he]
  change b * k = b * (tor a).val⁻¹ * ((tor a).val * k)
  group

open scoped Classical
private abbrev C := (K 2 : Set (G 2))

private lemma clopen_K : IsClopen C := ⟨(isCompact_K 2).isClosed, isOpen_K 2⟩

private def cut (g : G 2) : ℂ := C.indicator 1 g

private lemma cut_cont : Continuous cut := clopen_K.continuous_indicator continuous_const

private lemma cut_compact : HasCompactSupport cut :=
  HasCompactSupport.intro (isCompact_K 2) fun _ h => Set.indicator_of_notMem h _

private lemma cut_apply (g : G 2) : cut g = if g ∈ C then 1 else 0 := by
  classical
  exact Set.indicator_apply _ _ _

/-- The volume in x for which t(a)n(x)g lies in K. -/
private lemma upper_mass (a : ℚ_[2]ˣ) (g : G 2) :
    (∫ x, cut ((tor a).val * (upper x * g)) ∂cellHaar) =
      if height ((tor a).val * g) = 1 then ((‖(a : ℚ_[2])‖ : ℂ) ^ 2)⁻¹ else 0 := by
  have hcomm (x : ℚ_[2]) : (tor a).val * (upper x * g) =
      upper ((a : ℚ_[2]) ^ 2 * x) * ((tor a).val * g) := by rw [← mul_assoc, commute, mul_assoc]
  simp_rw [hcomm]
  split_ifs with hg
  · obtain ⟨y, k, hk, he⟩ := decomp _ hg
    let d := (a : ℚ_[2]) ^ 2
    have hd : d ≠ 0 := pow_ne_zero _ a.ne_zero
    let m := d.valuation
    have hm : ‖d‖ = (2 : ℝ) ^ (-m) := by
      simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation hd
    have heq (x : ℚ_[2]) :
        cut (upper (d * x) * ((tor a).val * g)) =
          (D m).indicator (fun _ => (1 : ℂ)) (x + y / d) := by
      rw [he, ← mul_assoc, ← upper_add, cut_apply, Set.indicator_apply]
      have hi : upper (d * x + y) * k ∈ C ↔ x + y / d ∈ D m := by
        change upper (d * x + y) * k ∈ K 2 ↔ _
        rw [(K 2).mul_mem_cancel_right hk, upper_K, mem_D,
          show d * x + y = d * (x + y / d) by rw [mul_add, mul_div_cancel₀ _ hd],
          norm_mul, hm, _root_.zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]
      simp only [hi]
    change (∫ x, cut (upper (d * x) * ((tor a).val * g)) ∂cellHaar) = _
    simp_rw [heq]
    rw [integral_add_right_eq_self,
      integral_indicator_const _ (show MeasurableSet (D m) from measurableSet_closedBall),
      volume, Complex.real_smul, mul_one]
    rw [_root_.zpow_neg] at hm
    have hd' : (2 : ℝ) ^ m = (‖(a : ℚ_[2])‖ ^ 2)⁻¹ := by
      rw [← norm_pow, hm, inv_inv]
    rw [hd', Complex.ofReal_inv, Complex.ofReal_pow]
  · have hz (x : ℚ_[2]) : cut (upper ((a : ℚ_[2]) ^ 2 * x) * ((tor a).val * g)) = 0 := by
      apply Set.indicator_of_notMem
      intro h
      exact hg ((height_upper _ _).symm.trans (height_K h))
    simp [hz]

private lemma mass_one (g : G 2) :
    (∫ x, cut (upper (-x) * g) ∂cellHaar) = if height g = 1 then 1 else 0 := by
  rw [integral_neg_eq_self (fun x => cut (upper x * g))]
  have ht : (tor 1).val = 1 := by simp [tor]
  simpa only [ht, one_mul, Units.val_one, norm_one, Complex.ofReal_one, one_pow, inv_one]
    using upper_mass 1 g

private lemma entry_cont (i j : Fin 2) : Continuous (fun g : G 2 => g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- A compact support check for the two orders of integration. -/
private lemma swap (A F : G 2 → ℂ) (ha : Continuous A) (hf : Continuous F)
    (sa : HasCompactSupport A) (sf : HasCompactSupport F)
    (u : ℚ_[2] → G 2) (v : G 2 → ℚ_[2]) (hu : Continuous u) (hv : Continuous v)
    (hvu : Function.LeftInverse v u) :
    (∫ g, A g * (∫ x, F (u x * g) ∂cellHaar) ∂haar 2) =
      ∫ x, ∫ g, A g * F (u x * g) ∂haar 2 ∂cellHaar := by
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  have hc : Continuous (fun z : G 2 × ℚ_[2] => A z.1 * F (u z.2 * z.1)) :=
    (ha.comp continuous_fst).mul (hf.comp ((hu.comp continuous_snd).mul continuous_fst))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((sa.isCompact.prod sf.isCompact).image
    (show Continuous (fun z : G 2 × G 2 => (z.1, v (z.2 * z.1⁻¹))) by fun_prop))
  rintro ⟨g, x⟩ h
  by_contra hn
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
  exact h ⟨(g, u x * g), ⟨subset_tsupport A h₁, subset_tsupport F h₂⟩, by
    simp only [mul_inv_cancel_right, hvu x]⟩

/-- Unfold a single height fibre. For fixed g the translates of K by t(a)n(x)
containing g have x-volume one on this fibre and zero elsewhere. -/
private lemma unfold_fibre (F : G 2 → ℂ) (hf : Continuous F) (sf : HasCompactSupport F)
    (a : ℚ_[2]ˣ) :
    (∫ g, (if height g = ‖(a : ℚ_[2])‖ then F g else 0) ∂haar 2) =
    ∫ k, cut k * (∫ x, F ((tor a).val * (upper x * k)) ∂cellHaar) ∂haar 2 := by
  let t := (tor a).val
  have hinv (g : G 2) : height (t⁻¹ * g) = 1 ↔ height g = ‖(a : ℚ_[2])‖ := by
    have h := height_tor a (t⁻¹ * g)
    rw [show (tor a).val = t by rfl, mul_inv_cancel_left] at h
    rw [h, mul_eq_left₀ (norm_ne_zero_iff.mpr a.ne_zero)]
  have he (g : G 2) : (if height g = ‖(a : ℚ_[2])‖ then F g else 0) =
      F g * ∫ x, cut ((upper (-x) * t⁻¹) * g) ∂cellHaar := by
    simp_rw [mul_assoc, mass_one, hinv]
    split <;> simp
  change _ = ∫ k, cut k * (∫ x, F (t * (upper x * k)) ∂cellHaar) ∂haar 2
  simp_rw [he, ← mul_assoc t (upper _)]
  rw [swap F cut hf cut_cont sf cut_compact (fun x => upper (-x) * t⁻¹)
    (fun g => -(g * t).val 0 1) ((upper_cont.comp continuous_neg).mul continuous_const)
    ((entry_cont 0 1).comp (continuous_id.mul continuous_const)).neg
    (by intro x; simp [upper])]
  rw [swap cut F cut_cont hf cut_compact sf (fun x => t * upper x)
    (fun g => (t⁻¹ * g).val 0 1) (continuous_const.mul upper_cont)
    ((entry_cont 0 1).comp (continuous_const.mul continuous_id))
    (by intro x; simp [upper])]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_mul_left_eq_self (fun g => F g * cut (upper (-x) * t⁻¹ * g)) (t * upper x)]
  simp only [upper_neg, mul_assoc, inv_mul_cancel_left, mul_comm (cut _)]

/-! ## The compact pairing -/

private lemma height_range (g : G 2) : ∃ a : ℚ_[2]ˣ, height g = ‖(a : ℚ_[2])‖ := by
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 g
  exact ⟨borelUnit 2 ⟨b, hb⟩, by rw [height_left ⟨b, hb⟩, height_K hk, mul_one]⟩

/-- The normalized induced model over ℚ₂. -/
abbrev V (χ : UnitaryChar 2) := ↥(principalSeriesSpace 2 χ)
/-- Right translation on the normalized induced model. -/
abbrev act (χ : UnitaryChar 2) : Representation ℂ (G 2) (V χ) :=
  (principalSeries 2 χ).π

variable {χ : UnitaryChar 2}

private def prod (w f : V χ) (g : G 2) := f.val g * conj (w.val g)

private lemma prod_cont (w f : V χ) : Continuous (prod w f) :=
  f.property.1.continuous.mul w.property.1.continuous.star

private lemma prod_left (w f : V χ) (a : ℚ_[2]ˣ) (x : ℚ_[2]) (g : G 2) :
    prod w f ((tor a).val * (upper x * g)) = (‖(a : ℚ_[2])‖ : ℂ) ^ 2 * prod w f g := by
  let b : B 2 := tor a * ⟨upper x, rfl⟩
  have hb : (borelUnit 2 b : ℚ_[2]) = a := by
    unfold b
    rw [map_mul, Units.val_mul]
    exact mul_one _
  unfold prod
  rw [← mul_assoc, show (tor a).val * upper x = b.val by rfl, f.property.2 b, w.property.2 b,
    map_mul (starRingEnd ℂ), mul_mul_mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, inducing_norm, hb, Complex.ofReal_pow]

private lemma prod_integrable (w f : V χ) : IntegrableOn (prod w f) C (haar 2) :=
  (prod_cont w f).continuousOn.integrableOn_compact (isCompact_K 2)

/-- The compact-model pairing with Haar mass one on K. -/
def pair (w : V χ) : Module.Dual ℂ (V χ) where
  toFun f := ∫ g in C, prod w f g ∂haar 2
  map_add' f h := by
    change (∫ g in C, (f.val g + h.val g) * conj (w.val g) ∂haar 2) = _
    simp_rw [add_mul]
    exact integral_add (prod_integrable w f) (prod_integrable w h)
  map_smul' c f := by
    change (∫ g in C, c * f.val g * conj (w.val g) ∂haar 2) =
      c * ∫ g in C, f.val g * conj (w.val g) ∂haar 2
    simp_rw [mul_assoc, integral_const_mul]

/-- Hermitian symmetry of the compact pairing. -/
theorem pair_conj (w f : V χ) : conj (pair w f) = pair f w := by
  change conj (∫ g in C, prod w f g ∂haar 2) = ∫ g in C, prod f w g ∂haar 2
  rw [← integral_conj]
  simp only [prod, map_mul, starRingEnd_self_apply, mul_comm (conj _)]

/-- Strict positivity follows from Iwasawa and full support of Haar measure. -/
theorem pair_pos (f : V χ) (hf : f ≠ 0) : 0 < (pair f f).re := by
  obtain ⟨k, hk, hn⟩ : ∃ k ∈ C, f.val k ≠ 0 := by
    by_contra! h
    apply hf
    apply Subtype.ext
    funext g
    obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 g
    rw [f.property.2 ⟨b, hb⟩, h _ hk, mul_zero]
    rfl
  let F (g : G 2) := ‖f.val g‖ ^ 2
  have hc : Continuous (C.indicator F) :=
    clopen_K.continuous_indicator (f.property.1.continuous.norm.pow 2)
  have hs : HasCompactSupport (C.indicator F) :=
    HasCompactSupport.intro (isCompact_K 2) fun _ h => Set.indicator_of_notMem h _
  have h := integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (μ := haar 2) hs)
    (fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) (x := k)
    (by rw [Set.indicator_of_mem hk]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  rw [integral_indicator clopen_K.1.measurableSet] at h
  change 0 < (∫ g in C, prod f f g ∂haar 2).re
  simpa only [prod, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
    Complex.ofReal_re] using h

private def translated (w f : V χ) (s g : G 2) := cut (g * s⁻¹) * prod w f g

private lemma translated_cont (w f : V χ) (s : G 2) : Continuous (translated w f s) :=
  (cut_cont.comp (continuous_id.mul continuous_const)).mul (prod_cont w f)

private lemma translated_compact (w f : V χ) (s : G 2) : HasCompactSupport (translated w f s) := by
  apply HasCompactSupport.intro
    ((isCompact_K 2).image (show Continuous (fun g => g * s) by fun_prop))
  intro g hg
  have hn : g * s⁻¹ ∉ C := fun h => hg ⟨_, h, inv_mul_cancel_right _ _⟩
  simp [translated, cut_apply, hn]

private lemma pair_translate (w f : V χ) (s : G 2) :
    pair (act χ s w) (act χ s f) = ∫ g, translated w f s g ∂haar 2 := by
  rw [← integral_mul_right_eq_self _ s]
  change (∫ g in C, prod w f (g * s) ∂haar 2) = _
  rw [← integral_indicator clopen_K.1.measurableSet]
  apply integral_congr_ae
  filter_upwards with g
  simp [translated, cut_apply, Set.indicator_apply]

/-- The squared inducing factor cancels the volume of the unipotent fibre. -/
private lemma fibre_eq (w f : V χ) (s : G 2) (r : ℝ) :
    (∫ g, (if height g = r then translated w f s g else 0) ∂haar 2) =
    ∫ k, (if (height (k * s⁻¹))⁻¹ = r then translated w f 1 k else 0) ∂haar 2 := by
  by_cases hr : ∃ a : ℚ_[2]ˣ, ‖(a : ℚ_[2])‖ = r
  · obtain ⟨a, rfl⟩ := hr
    rw [unfold_fibre _ (translated_cont w f s) (translated_compact w f s) a]
    apply integral_congr_ae
    filter_upwards with k
    have ha := norm_ne_zero_iff.mpr a.ne_zero
    have he : height ((tor a).val * (k * s⁻¹)) = 1 ↔
        (height (k * s⁻¹))⁻¹ = ‖(a : ℚ_[2])‖ := by
      rw [height_tor, mul_eq_one_iff_inv_eq₀ ha, inv_eq_iff_eq_inv, eq_comm]
    simp only [translated, prod_left, mul_assoc, integral_mul_const, upper_mass, he,
      inv_one, mul_one]
    split
    · have h : (‖(a : ℚ_[2])‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      field_simp
    · simp
  · have h₁ (g : G 2) : height g ≠ r := by
      obtain ⟨a, h⟩ := height_range g
      exact fun he => hr ⟨a, h.symm.trans he⟩
    have h₂ (g : G 2) : (height g)⁻¹ ≠ r := by
      obtain ⟨a, h⟩ := height_range g
      exact fun he => hr ⟨a⁻¹, by rw [Units.val_inv_eq_inv_val, norm_inv, ← h, he]⟩
    simp [h₁, h₂]

/-- Split a compactly supported integral into finitely many fibres of a
locally constant function. -/
private theorem split_integral (F : G 2 → ℂ) (hc : Continuous F) (hs : HasCompactSupport F)
    (L : G 2 → ℝ) (hl : IsLocallyConstant L) :
    ∃ s : Finset ℝ, ∀ t : Finset ℝ, s ⊆ t →
      (∫ g, F g ∂haar 2) = ∑ r ∈ t, ∫ g, (if L g = r then F g else 0) ∂haar 2 := by
  classical
  letI : CompactSpace (tsupport F) := isCompact_iff_compactSpace.mp hs.isCompact
  let s := (hl.comp_continuous (continuous_subtype_val (p := fun g => g ∈ tsupport F))).range_finite
  refine ⟨s.toFinset, fun t ht => ?_⟩
  have hi (r : ℝ) : Integrable (fun g => if L g = r then F g else 0) (haar 2) := by
    exact (hc.integrable_of_hasCompactSupport hs).indicator (hl.isOpen_fiber r).measurableSet
  rw [← integral_finsetSum t (f := fun r g => if L g = r then F g else 0) (fun r _ => hi r)]
  apply integral_congr_ae
  filter_upwards with g
  by_cases hg : F g = 0
  · simp [hg]
  have hm : L g ∈ t := ht (s.mem_toFinset.mpr ⟨⟨g, subset_tsupport _ hg⟩, rfl⟩)
  simp [hm]

/-- Simultaneous right translation preserves the compact pairing. -/
theorem pair_invariant (w f : V χ) (s : G 2) :
    pair (act χ s w) (act χ s f) = pair w f := by
  obtain ⟨u, hu⟩ := split_integral _ (translated_cont w f s) (translated_compact w f s)
    height height_lc
  obtain ⟨v, hv⟩ := split_integral _ (translated_cont w f 1) (translated_compact w f 1)
    (fun k => (height (k * s⁻¹))⁻¹)
    ((height_lc.comp_continuous (continuous_id.mul continuous_const)).comp Inv.inv)
  have h := pair_translate w f 1
  rw [map_one, Module.End.one_apply, Module.End.one_apply] at h
  rw [pair_translate, h, hu (u ∪ v) Finset.subset_union_left, hv (u ∪ v) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun r _ => fibre_eq w f s r

/-- Harish-Chandra's Ξ function, the spherical majorant at trivial parameter. -/
def xi (g : G 2) : ℝ := ∫ k in C, height (k * g) ∂haar 2

private lemma ht_integrable (g : G 2) :
    IntegrableOn (fun k => height (k * g)) C (haar 2) :=
  (height_lc.continuous.comp (continuous_id.mul continuous_const)).continuousOn.integrableOn_compact
    (isCompact_K 2)

private lemma bound (f : V χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g, ‖f.val g‖ ≤ M * height g := by
  obtain ⟨M, h⟩ := (isCompact_K 2).exists_bound_of_continuousOn f.property.1.continuous.continuousOn
  refine ⟨M, (norm_nonneg _).trans (h _ (K 2).one_mem), fun g => ?_⟩
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 g
  rw [f.property.2 ⟨b, hb⟩, norm_mul, inducing_norm, height_left ⟨b, hb⟩, height_K hk,
    mul_one, mul_comm M]
  exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)

/-- Domination is uniform in the character once the two compact norms are fixed. -/
theorem coefficient_bound (w f : V χ) :
    ∃ M : ℝ, ∀ g, ‖pair w (act χ g f)‖ ≤ M * xi g := by
  obtain ⟨A, ha, hw⟩ := bound w
  obtain ⟨B, _, hf⟩ := bound f
  refine ⟨B * A, fun g => ?_⟩
  unfold xi
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm (prod w (act χ g f))).trans
    (integral_mono_ae (prod_integrable w (act χ g f)).norm
      ((ht_integrable g).const_mul _) ?_)
  filter_upwards [ae_restrict_mem clopen_K.1.measurableSet] with k hk
  change ‖f.val (k * g) * conj (w.val k)‖ ≤ B * A * height (k * g)
  have h := hw k
  rw [height_K hk, mul_one] at h
  rw [norm_mul, RCLike.norm_conj, mul_right_comm B]
  exact mul_le_mul (hf _) h (norm_nonneg _) ((norm_nonneg _).trans (hf _))

private lemma xi_nonneg (g : G 2) : 0 ≤ xi g := integral_nonneg fun _ => norm_nonneg _

private lemma xi_cont : Continuous xi := by
  let v := sphericalVector unram
  let L (w : V 1) := ∫ k in C, ‖w.val k‖ ∂haar 2
  exact ((SmoothRep.orbit_locallyConstant 2 (principalSeries 2 1) v).comp L).continuous

/-! ## Dyadic balls in the group

The entrywise balls are bi-K-invariant. On a fixed height fibre the
upper unipotent coordinate describes a single additive ball. -/

/-- Entrywise closed ball of radius 2ⁿ in SL₂(ℚ₂). -/
def box (n : ℤ) : Set (G 2) := {g | ∀ i j, ‖g.val i j‖ ≤ 2 ^ n}

private lemma box_clopen (n : ℤ) : IsClopen (box n) := by
  have h : box n = ⋂ i, ⋂ j, (fun g : G 2 => g.val i j) ⁻¹' D n := by
    ext g
    simp [box, mem_D]
  rw [h]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall 0 (by positivity : (2 : ℝ) ^ n ≠ 0)).preimage
      (entry_cont i j)

private lemma box_compact (n : ℤ) : IsCompact (box n) := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℚ_[2]) := {A | ∀ i j, A i j ∈ D n}
  have hs : IsCompact S :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have he : box n = (fun g : G 2 => g.val) ⁻¹' S := by
    ext
    simp [box, S, mem_D]
  rw [he]
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hs

private lemma entry_K {k : G 2} (hk : k ∈ K 2) (i j : Fin 2) : ‖k.val i j‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ := hk
  exact (k.val i j).property

private lemma entry_mul (g k : G 2) (i j : Fin 2) :
    (g * k).val i j = g.val i 0 * k.val 0 j + g.val i 1 * k.val 1 j := by
  change (g.val * k.val) i j = _
  rw [mul_apply, Fin.sum_univ_two]

private lemma box_left {n : ℤ} {g k : G 2} (hk : k ∈ K 2) (hg : g ∈ box n) :
    k * g ∈ box n := by
  intro i j
  rw [entry_mul]
  apply (Padic.nonarchimedean _ _).trans
  simp only [max_le_iff, norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (entry_K hk _ _)).trans (hg _ _),
    (mul_le_of_le_one_left (norm_nonneg _) (entry_K hk _ _)).trans (hg _ _)⟩

private lemma box_right {n : ℤ} {g k : G 2} (hk : k ∈ K 2) :
    g * k ∈ box n ↔ g ∈ box n := by
  have aux {a b : G 2} (ha : a ∈ box n) (hb : b ∈ K 2) : a * b ∈ box n := by
    intro i j
    rw [entry_mul]
    apply (Padic.nonarchimedean _ _).trans
    simp only [max_le_iff, norm_mul]
    exact ⟨(mul_le_of_le_one_right (norm_nonneg _) (entry_K hb _ _)).trans (ha _ _),
      (mul_le_of_le_one_right (norm_nonneg _) (entry_K hb _ _)).trans (ha _ _)⟩
  exact ⟨fun h => by simpa using aux h ((K 2).inv_mem hk), fun h => aux h hk⟩

private lemma power_unit (m : ℤ) : ∃ a : ℚ_[2]ˣ, ‖(a : ℚ_[2])‖ = 2 ^ m := by
  refine ⟨Units.mk0 ((2 : ℚ_[2]) ^ (-m)) (by exact zpow_ne_zero _ (by norm_num)), ?_⟩
  simpa only [Units.val_mk0, Nat.cast_ofNat, neg_neg] using Padic.norm_p_zpow (p := 2) (-m)

private lemma coordinates {g : G 2} {a : ℚ_[2]ˣ} (h : height g = ‖(a : ℚ_[2])‖) :
    ∃ x : ℚ_[2], ∃ k ∈ K 2, g = (tor a).val * (upper x * k) := by
  have he : height ((tor a).val⁻¹ * g) = 1 := by
    apply (mul_eq_left₀ (norm_ne_zero_iff.mpr a.ne_zero)).mp
    rw [← height_tor, mul_inv_cancel_left, h]
  obtain ⟨x, k, hk, hx⟩ := decomp _ he
  exact ⟨x, k, hk, by rw [← hx, mul_inv_cancel_left]⟩

private lemma box_coord (n m : ℤ) {a : ℚ_[2]ˣ} (ha : ‖(a : ℚ_[2])‖ = 2 ^ m)
    (x : ℚ_[2]) {k : G 2} (hk : k ∈ K 2) :
    (tor a).val * (upper x * k) ∈ box n ↔ -n ≤ m ∧ m ≤ n ∧ x ∈ D (n - m) := by
  rw [← mul_assoc, box_right hk]
  have h₁ : ‖(a : ℚ_[2])‖ * ‖x‖ ≤ 2 ^ n ↔ x ∈ D (n - m) := by
    rw [ha, mem_D, zpow_sub₀ (by norm_num), le_div_iff₀ (by positivity), mul_comm]
  have h₂ : ‖(↑a⁻¹ : ℚ_[2])‖ ≤ 2 ^ n ↔ -n ≤ m := by
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, ← _root_.zpow_neg,
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).le_iff_le]
    omega
  have h₃ : ‖(a : ℚ_[2])‖ ≤ 2 ^ n ↔ m ≤ n := by
    rw [ha, (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).le_iff_le]
  simp only [box, Set.mem_setOf_eq, Fin.forall_fin_two]
  rw [Units.val_inv_eq_inv_val, norm_inv] at h₂
  have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
  simp [entry_mul, tor, torusEquiv, upper, norm_mul, hp, h₁, h₂, h₃, and_comm, and_left_comm]

private lemma levels {n : ℤ} {g : G 2} (hg : g ∈ box n) :
    ∃ m ∈ Finset.Icc (-n) n, height g = 2 ^ m := by
  obtain ⟨a, ha⟩ := height_range g
  obtain ⟨x, k, hk, he⟩ := coordinates ha
  let m := -(a : ℚ_[2]).valuation
  have hm : ‖(a : ℚ_[2])‖ = 2 ^ m := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation a.ne_zero
  rw [he, box_coord n m hm x hk] at hg
  exact ⟨m, Finset.mem_Icc.mpr ⟨hg.1, hg.2.1⟩, ha.trans hm⟩

private lemma bottom {g : G 2} {m : ℤ} (h : height g = 2 ^ m) (j : Fin 2) :
    ‖g.val 1 j‖ ≤ (2 : ℝ) ^ (-m) := by
  obtain ⟨a, ha⟩ := power_unit m
  obtain ⟨x, k, hk, rfl⟩ := coordinates (h.trans ha.symm)
  have he : ((tor a).val * (upper x * k)).val 1 j = (↑a⁻¹ : ℚ_[2]) * k.val 1 j := by
    simp [entry_mul, tor, torusEquiv, upper]
  rw [he, norm_mul, Units.val_inv_eq_inv_val, norm_inv, ha, _root_.zpow_neg]
  exact mul_le_of_le_one_right (by positivity) (entry_K hk _ _)

private lemma volume_level {n m : ℤ} (hm : m ∈ Finset.Icc (-n) n) :
    (haar 2).real (box n ∩ {g | height g = 2 ^ m}) = 2 ^ (n - m) := by
  obtain ⟨a, ha⟩ := power_unit m
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  let F := (box n).indicator (fun _ => (1 : ℂ))
  have hc : Continuous F := (box_clopen n).continuous_indicator continuous_const
  have hs : HasCompactSupport F :=
    HasCompactSupport.intro (box_compact n) fun _ h => Set.indicator_of_notMem h _
  have he := unfold_fibre F hc hs a
  rw [ha] at he
  have hi (g : G 2) : (if height g = 2 ^ m then F g else 0) =
      (box n ∩ {g | height g = 2 ^ m}).indicator (fun _ => (1 : ℂ)) g := by
    by_cases h : height g = 2 ^ m <;> simp [F, Set.indicator_apply, h]
  have hj (k : G 2) :
      cut k * (∫ x, F ((tor a).val * (upper x * k)) ∂cellHaar) =
      C.indicator (fun _ => Complex.ofReal ((2 : ℝ) ^ (n - m))) k := by
    by_cases hk : k ∈ C
    · have hh (x : ℚ_[2]) : F ((tor a).val * (upper x * k)) =
          (D (n - m)).indicator (fun _ => (1 : ℂ)) x := by
        simp only [F, Set.indicator_apply, box_coord n m ha _ hk, hl, hu, true_and]
      simp_rw [hh]
      rw [integral_indicator_const _ (show MeasurableSet (D (n - m)) from measurableSet_closedBall),
        volume, Complex.real_smul, mul_one, Set.indicator_of_mem hk, cut_apply, if_pos hk, one_mul]
    · simp [cut_apply, hk]
  simp_rw [hi, hj] at he
  rw [integral_indicator_const _ ((box_clopen n).1.measurableSet.inter
      (height_lc.isOpen_fiber _).measurableSet),
    integral_indicator_const _ clopen_K.1.measurableSet, Complex.real_smul, mul_one,
    measureReal_def (haar 2) C, haar_K, ENNReal.toReal_one, one_smul] at he
  exact_mod_cast he

private lemma count_levels (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n).card : ℝ) = 2 * n + 1 := by
  rw [Int.card_Icc, show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega]
  push_cast
  rfl

/-- Summing the unipotent volumes over the possible heights bounds the ball volume. -/
theorem volume_box (n : ℕ) :
    (haar 2).real (box n) ≤ (2 * n + 1 : ℝ) * (2 ^ n) ^ 2 := by
  let s := Finset.Icc (-(n : ℤ)) n
  let T (m : ℤ) := box n ∩ {g | height g = 2 ^ m}
  have he : box n = ⋃ m ∈ s, T m := by
    ext g
    constructor
    · intro h
      obtain ⟨m, hm, he⟩ := levels h
      exact Set.mem_iUnion₂.mpr ⟨m, hm, h, he⟩
    · intro h
      obtain ⟨m, _, hm⟩ := Set.mem_iUnion₂.mp h
      exact hm.1
  rw [he]
  refine (measureReal_biUnion_finset_le s T).trans ?_
  calc
    _ ≤ ∑ _m ∈ s, ((2 : ℝ) ^ n) ^ 2 := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [show (haar 2).real (T m) = _ from volume_level hm, ← pow_mul, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by
        have := (Finset.mem_Icc.mp hm).1
        omega)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, count_levels]

/-! ## Spherical decay by averaging over lower unipotents -/

private def lower (x : ℚ_[2]) : G 2 :=
  ⟨!![1, 0; x, 1], by simp [det_fin_two_of]⟩

private lemma lower_cont : Continuous lower := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

private lemma lower_K {x : ℚ_[2]} (hx : x ∈ D 0) : lower x ∈ K 2 := by
  have h : ‖x‖ ≤ 1 := by simpa [mem_D] using hx
  refine ⟨⟨!![1, 0; (⟨x, h⟩ : ℤ_[2]), 1], by simp [det_fin_two_of]⟩, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma large_left {n : ℤ} {g k : G 2} (hk : k ∈ K 2) (hg : g ∉ box n) :
    k * g ∉ box n := fun h => hg (by simpa using box_left ((K 2).inv_mem hk) h)

private def slice (g : G 2) (m : ℤ) := {x : ℚ_[2] | height (lower x * g) = 2 ^ m}

private lemma slice_meas (g : G 2) (m : ℤ) : MeasurableSet (slice g m) :=
  ((height_lc.comp_continuous (lower_cont.mul continuous_const)).isOpen_fiber _).measurableSet

/-- When the bottom row is small the top row has a large entry. Two
shears giving small bottom rows must be close in the additive coordinate. -/
private lemma slice_bound {n : ℤ} {g : G 2} (hg : g ∉ box n) (m : ℤ) :
    cellHaar.real (D 0 ∩ slice g m) ≤ 2 ^ (-m - n) := by
  by_cases h : -m ≤ n
  · rcases (D 0 ∩ slice g m).eq_empty_or_nonempty with he | ⟨y, hy, hy'⟩
    · rw [he, measureReal_empty]
      positivity
    have htop : ∃ j, (2 : ℝ) ^ n < ‖g.val 0 j‖ := by
      by_contra! hn
      apply large_left (lower_K hy) hg
      intro i j
      fin_cases i
      · simpa [entry_mul, lower] using hn j
      · exact (bottom hy' j).trans (zpow_le_zpow_right₀ (by norm_num) h)
    obtain ⟨j, hj⟩ := htop
    let S := (fun x => x + -y) ⁻¹' D (-m - n)
    have hsub : D 0 ∩ slice g m ⊆ S := by
      rintro x ⟨_, hx⟩
      have hdiff : (x - y) * g.val 0 j =
          (lower x * g).val 1 j + -(lower y * g).val 1 j := by
        simp [entry_mul, lower]
        ring
      change x + -y ∈ D (-m - n)
      rw [mem_D, ← sub_eq_add_neg, zpow_sub₀ (by norm_num), le_div_iff₀ (by positivity)]
      apply (mul_le_mul_of_nonneg_left hj.le (norm_nonneg _)).trans
      rw [← norm_mul, hdiff]
      exact (Padic.nonarchimedean _ _).trans (max_le (bottom hx j) (by
        rw [norm_neg]
        exact bottom hy' j))
    have hs : cellHaar S = cellHaar (D (-m - n)) := measure_preimage_add_right _ _ _
    refine (measureReal_mono hsub (by
      rw [hs]
      exact (isCompact_closedBall _ _).measure_lt_top.ne)).trans ?_
    rw [measureReal_def, hs, ← measureReal_def, volume]
  · refine (measureReal_mono Set.inter_subset_left
      (μ := cellHaar) (s₂ := D 0) (isCompact_closedBall _ _).measure_lt_top.ne).trans ?_
    rw [volume]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma shear_bound {n : ℕ} {g : G 2} (hg : g ∈ box n) (hl : g ∉ box (n - 1 : ℤ)) :
    (∫ x in D 0, height (lower x * g) ∂cellHaar) ≤ (2 * n + 1 : ℝ) * (2 : ℝ) ^ (1 - n : ℤ) := by
  let s := Finset.Icc (-(n : ℤ)) n
  let F (m : ℤ) := (slice g m).indicator (fun _ => (2 : ℝ) ^ m)
  have hi (m : ℤ) : IntegrableOn (F m) (D 0) cellHaar :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).indicator (slice_meas g m)
  calc
    _ = ∫ x in D 0, ∑ m ∈ s, F m x ∂cellHaar := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      obtain ⟨m, hm, he⟩ := levels (box_left (lower_K hx) hg)
      change height (lower x * g) = ∑ i ∈ s, F i x
      change m ∈ s at hm
      rw [Finset.sum_eq_single_of_mem m hm]
      · exact he.trans (Set.indicator_of_mem (show x ∈ slice g m from he)
          (fun _ => (2 : ℝ) ^ m)).symm
      · intro i _ hne
        apply Set.indicator_of_notMem
        intro h
        exact hne ((zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
          ((show height (lower x * g) = 2 ^ i from h).symm.trans he))
    _ = ∑ m ∈ s, ∫ x in D 0, F m x ∂cellHaar :=
      integral_finsetSum s (fun m _ => hi m)
    _ ≤ ∑ _m ∈ s, (2 : ℝ) ^ (1 - n : ℤ) := by
      refine Finset.sum_le_sum fun m _ => ?_
      unfold F
      rw [setIntegral_indicator (slice_meas g m), setIntegral_const, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (slice_bound hl m)
        (by positivity : (0 : ℝ) ≤ 2 ^ m)).trans ?_
      rw [← zpow_add₀ (by norm_num), show -m - ((n : ℤ) - 1) + m = 1 - n by omega]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, count_levels]

private lemma xi_shift {u : G 2} (hu : u ∈ K 2) (g : G 2) :
    (∫ k in C, height (u * (k * g)) ∂haar 2) = xi g := by
  unfold xi
  rw [← integral_indicator clopen_K.1.measurableSet, ← integral_indicator clopen_K.1.measurableSet]
  refine Eq.trans ?_ (integral_mul_left_eq_self _ u)
  apply integral_congr_ae
  filter_upwards with k
  have h : u * k ∈ C ↔ k ∈ C := (K 2).mul_mem_cancel_left hu
  simp only [Set.indicator_apply, h, mul_assoc]

/-- The dyadic shell between consecutive entrywise balls. -/
def shell (n : ℕ) := box n \ box (n - 1 : ℤ)

/-- Each of the 2n + 1 possible heights contributes at most 2 / 2^n
on the shell with largest entry of absolute value 2^n. -/
theorem xi_shell {n : ℕ} {g : G 2} (hg : g ∈ shell n) :
    xi g ≤ (2 * n + 1 : ℝ) * (2 / 2 ^ n) := by
  let F (x : ℚ_[2]) (k : G 2) := height (lower x * (k * g))
  have hi : Integrable (Function.uncurry F)
      ((cellHaar.restrict (D 0)).prod ((haar 2).restrict C)) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry F) :=
      height_lc.continuous.comp ((lower_cont.comp continuous_fst).mul
        (continuous_snd.mul continuous_const))
    exact hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod (isCompact_K 2))
  calc
    xi g = ∫ x in D 0, xi g ∂cellHaar := by rw [setIntegral_const, volume, zpow_zero, one_smul]
    _ = ∫ x in D 0, ∫ k in C, F x k ∂haar 2 ∂cellHaar :=
      setIntegral_congr_fun measurableSet_closedBall fun _ hx => (xi_shift (lower_K hx) g).symm
    _ = ∫ k in C, ∫ x in D 0, F x k ∂cellHaar ∂haar 2 := integral_integral_swap hi
    _ ≤ ∫ _k in C, (2 * n + 1 : ℝ) * (2 : ℝ) ^ (1 - n : ℤ) ∂haar 2 := by
      refine setIntegral_mono_on hi.integral_prod_right
        (integrableOn_const (isCompact_K 2).measure_lt_top.ne) clopen_K.1.measurableSet ?_
      exact fun k hk => shear_bound (box_left hk hg.1) (large_left hk hg.2)
    _ = _ := by
      rw [setIntegral_const, measureReal_def, haar_K, ENNReal.toReal_one, one_smul,
        zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]

private lemma cover : ⋃ n, shell n = Set.univ := by
  apply Set.iUnion_eq_univ_iff.mpr
  intro g
  have h : ∃ n : ℕ, g ∈ box n := by
    let R := Finset.univ.sup' Finset.univ_nonempty
      (fun ij : Fin 2 × Fin 2 => ‖g.val ij.1 ij.2‖)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun i j => ?_⟩
    rw [zpow_natCast]
    exact (Finset.le_sup' (f := fun ij : Fin 2 × Fin 2 => ‖g.val ij.1 ij.2‖)
      (Finset.mem_univ (i, j))).trans hn.le
  refine ⟨Nat.find h, Nat.find_spec h, fun hm => ?_⟩
  obtain ⟨m, hmem, _⟩ := levels hm
  have hle := Finset.mem_Icc.mp hmem
  have he : ((↑(Nat.find h - 1) : ℤ)) = (Nat.find h : ℤ) - 1 := by omega
  rw [← he] at hm
  have := Nat.find_min' h hm
  omega

/-! ## Summation over shells -/

private def majorant (ε : ℝ) (n : ℕ) :=
  ((2 * n + 1 : ℝ) * (2 / 2 ^ n)) ^ (2 + ε) * ((2 * n + 1 : ℝ) * (2 ^ n) ^ 2)

private lemma majorant_eq (ε : ℝ) (n : ℕ) :
    majorant ε n = (((2 * n + 1 : ℝ) * 2) ^ (2 + ε) * (2 * n + 1)) *
      ((2 : ℝ) ^ (-ε)) ^ n := by
  let b : ℝ := 2 * n + 1
  have hp : 0 < b := by unfold b; positivity
  have he : ((2 : ℝ) ^ n) ^ (2 + ε) = ((2 : ℝ) ^ n) ^ 2 * (2 ^ ε) ^ n := by
    rw [Real.rpow_add (by positivity), Real.rpow_two, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]
  change (b * (2 / 2 ^ n)) ^ (2 + ε) * (b * (2 ^ n) ^ 2) =
    ((b * 2) ^ (2 + ε) * b) * ((2 : ℝ) ^ (-ε)) ^ n
  rw [← mul_div_assoc, Real.div_rpow (by positivity) (by positivity), he,
    Real.rpow_neg (by norm_num), inv_pow]
  field_simp

private lemma poly_bound (n d : ℕ) (ε : ℝ) (hd : 2 + ε + 1 < (d : ℝ)) :
    ((2 * n + 1 : ℝ) * 2) ^ (2 + ε) * (2 * n + 1) ≤ 4 ^ d * (↑(n + 1) : ℝ) ^ d := by
  let b : ℝ := 2 * n + 1
  have hb : 1 ≤ b := by unfold b; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 < b := by linarith
  calc
    (b * 2) ^ (2 + ε) * b ≤ (b * 2) ^ (2 + ε + 1) := by
      rw [Real.rpow_add (by positivity) (2 + ε) 1, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (b * 2) ^ d := by
      rw [← Real.rpow_natCast (b * 2) d]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hd.le
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      unfold b
      linarith

private lemma shifted_sum (r : ℝ) (hr : 0 < r) (hr' : ‖r‖ < 1) (d : ℕ) :
    Summable (fun n : ℕ => (4 ^ d * (↑(n + 1) : ℝ) ^ d) * r ^ n) := by
  have hs : Summable (fun n : ℕ => (↑(n + 1) : ℝ) ^ d * r ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ d * r ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one d hr')
  apply (hs.mul_left ((4 : ℝ) ^ d / r)).congr
  intro n
  rw [pow_succ r]
  field_simp

private lemma majorant_summable (ε : ℝ) (hε : 0 < ε) : Summable (majorant ε) := by
  let r := (2 : ℝ) ^ (-ε)
  have hr : 0 < r := by unfold r; positivity
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨d, hd⟩ := exists_nat_gt (2 + ε + 1)
  refine Summable.of_nonneg_of_le (fun n => by unfold majorant; positivity) ?_
    (shifted_sum r hr hr' d)
  intro n
  rw [majorant_eq]
  exact mul_le_mul_of_nonneg_right (poly_bound n d ε hd) (pow_nonneg hr.le _)

private lemma shell_integral (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    (∫⁻ g in shell n, ‖xi g‖ₑ ^ (2 + ε) ∂haar 2) ≤ ENNReal.ofReal (majorant ε n) := by
  let M := (2 * n + 1 : ℝ) * (2 / 2 ^ n)
  have hM : 0 ≤ M := by unfold M; positivity
  have hsub : shell n ⊆ box n := Set.sdiff_subset
  calc
    _ ≤ ∫⁻ _g in shell n, ENNReal.ofReal M ^ (2 + ε) ∂haar 2 := by
      apply setLIntegral_mono measurable_const
      intro g hg
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (xi_nonneg _)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (xi_shell hg)) (by positivity)
    _ ≤ ENNReal.ofReal (M ^ (2 + ε)) * haar 2 (box n) := by
      rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
      exact mul_le_mul_right (measure_mono hsub) _
    _ ≤ _ := by
      rw [← ofReal_measureReal (μ := haar 2) (box_compact n).measure_lt_top.ne,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (volume_box n) (by positivity))

/-- The spherical majorant belongs to every finite L^q with q > 2. -/
theorem xi_memLp (ε : ℝ) (hε : 0 < ε) :
    MemLp xi (ENNReal.ofReal (2 + ε)) (haar 2) := by
  refine ⟨xi_cont.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) (by simp),
    ENNReal.toReal_ofReal (by positivity)]
  calc
    _ = ∫⁻ g in ⋃ n, shell n, ‖xi g‖ₑ ^ (2 + ε) ∂haar 2 := by rw [cover, Measure.restrict_univ]
    _ ≤ ∑' n, ∫⁻ g in shell n, ‖xi g‖ₑ ^ (2 + ε) ∂haar 2 := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (majorant ε n) := ENNReal.tsum_le_tsum (shell_integral ε hε)
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold majorant; positivity)
        (majorant_summable ε hε)]
      exact ENNReal.ofReal_lt_top

/-- Every smooth matrix coefficient has the required integrability. -/
theorem coefficient_memLp (w f : V χ) (ε : ℝ) (hε : 0 < ε) :
    MemLp (fun g => pair w (act χ g f)) (ENNReal.ofReal (2 + ε)) (haar 2) := by
  obtain ⟨M, h⟩ := coefficient_bound w f
  refine (xi_memLp ε hε).of_le_mul (c := M)
    (((SmoothRep.orbit_locallyConstant 2 (principalSeries 2 χ) f).comp
      (pair w)).continuous.aestronglyMeasurable) ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_nonneg (xi_nonneg _)]
  exact h g

end Tempered
end PadicPlancherelSL2.G.PrincipalSeries

namespace PadicPlancherelSL2.G

open PrincipalSeries.Tempered

/-- Normalized induction from any unitary character of ℚ₂ˣ is tempered. -/
theorem principalSeries_isTemperedCoeff (χ : UnitaryChar 2) :
    SmoothRep.IsTemperedCoeff (principalSeries 2 χ) :=
  ⟨pair, pair_conj, pair_pos, pair_invariant, coefficient_memLp⟩

/-- The entire unramified unitary family, including the exceptional angles. -/
theorem unramifiedChar_isTemperedCoeff (θ : ℝ) :
    SmoothRep.IsTemperedCoeff (principalSeries 2 (unramifiedChar θ)) :=
  principalSeries_isTemperedCoeff _

end PadicPlancherelSL2.G
