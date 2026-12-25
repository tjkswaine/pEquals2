import PadicPlancherelSL2.Representation.PrincipalSeriesIntertwining
import PadicPlancherelSL2.Plancherel.PlancherelDensity
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Group.Integral

/-!
# The rank-one Gindikin–Karpelevich calculation over ℚ₂

We use additive Haar measure of mass one on ℤ₂. The variable in the shell
series is `u = χ(2)` because the inducing character reads the first diagonal
entry of the Borel factor. Thus the angle convention of `cFunction` requires
`u = exp(θ I)⁻²`. Taking `χ(2) = exp(θ I)` instead gives angle `-θ/2`.

For unitary characters the shell series does not converge. We use the
constant term of the truncated integral, removing the geometric tail.
For any vector, the tail with a damping factor t per shell sums to a
rational function for ‖t‖ < 1. Evaluating this expression at t = 1 gives
the regularized map for u ≠ 1. We do not construct a holomorphic family
of representations or prove analytic continuation in the inducing character.
-/

noncomputable section

namespace PadicPlancherelSL2.G.PrincipalSeries.GindikinKarpelevich

open Matrix Filter Topology MeasureTheory MeasureTheory.Measure

/-- The rational sum of the unit ball and the outer shells at residue size two. -/
def ratio (u : ℂ) : ℂ := (1 - u / 2) / (1 - u)

/-- The ordinary geometric series in its domain of convergence. -/
theorem hasSum_shells {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => u ^ (n + 1) / 2) (ratio u - 1) := by
  have h : 1 - u ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, norm_one] at hu
    exact lt_irrefl _ hu)
  convert! ((hasSum_geometric_of_norm_lt_one hu).mul_right u).div_const 2 using 1
  unfold ratio
  field_simp
  ring

theorem ratio_eq_cFunction (θ : ℝ) :
    ratio (Complex.exp (θ * Complex.I) ^ (-2 : ℤ)) = cFunction θ := rfl

scoped instance : MeasurableSpace ℚ_[2] := borel _
scoped instance : BorelSpace ℚ_[2] := ⟨rfl⟩

private def unitBall : TopologicalSpace.PositiveCompacts ℚ_[2] :=
  ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩⟩

/-- Additive Haar measure on the open cell coordinate, with ℤ₂ of mass one. -/
abbrev cellHaar : Measure ℚ_[2] := addHaarMeasure unitBall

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

private lemma large (r : ℝ) : ∀ᶠ n : ℤ in atTop, r < (2 : ℝ) ^ n := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (k : ℤ)] with n hn
  exact hk.trans_le (by simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)

private lemma shift (m : ℤ) : Tendsto (fun n : ℤ => n + m) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b - m)).mono fun _ h => by omega

private lemma translate_integral (F : ℚ_[2] → ℂ) (hc : Continuous F)
    (y : ℚ_[2]) (n : ℤ) (hy : ‖y‖ ≤ 2 ^ n) :
    (∫ x in D n, F (x + y) ∂cellHaar) = ∫ x in D n, F x ∂cellHaar := by
  have he : (fun x => x + y) ⁻¹' D n = D n := by
    ext x
    rw [Set.mem_preimage, mem_D, mem_D]
    refine ⟨fun h => ?_, fun h => (Padic.nonarchimedean _ _).trans (max_le h hy)⟩
    simpa using (Padic.nonarchimedean (x + y) (-y)).trans (max_le h (by rwa [norm_neg]))
  have h := setIntegral_map (μ := cellHaar) (s := D n) (g := fun x => x + y)
    measurableSet_closedBall hc.aestronglyMeasurable (by fun_prop)
  rw [map_add_right_eq_self, he] at h
  exact h.symm

private lemma scale_integral (F : ℚ_[2] → ℂ) (hc : Continuous F)
    (a : ℚ_[2]) (d : ℤ) (ha : ‖a‖ = 2 ^ d) (n : ℤ) :
    (∫ x in D n, F (x / a) ∂cellHaar) = (‖a‖ : ℂ) * ∫ x in D (n - d), F x ∂cellHaar := by
  have hp : 0 < ‖a‖ := ha.symm ▸ (by positivity : (0 : ℝ) < 2 ^ d)
  have h0 := norm_pos_iff.mp hp
  let e : ℚ_[2] ≃ₜ+ ℚ_[2] :=
    { toFun := fun x => x / a
      invFun := fun x => x * a
      left_inv := fun x => div_mul_cancel₀ x h0
      right_inv := fun x => mul_div_cancel_right₀ x h0
      map_add' := fun x y => add_div x y a
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have pre (i : ℤ) : e ⁻¹' D i = D (i + d) := by
    ext x
    rw [Set.mem_preimage, mem_D, mem_D]
    change ‖x / a‖ ≤ _ ↔ _
    rw [norm_div, div_le_iff₀ hp, ha, zpow_add₀ (by norm_num)]
  have me : Measurable e := e.continuous.measurable
  have mi : Measurable e.symm := e.symm.continuous.measurable
  have hm : cellHaar.map e = addEquivAddHaarChar e.symm • cellHaar := by
    have h := addEquivAddHaarChar_smul_map (cellHaar.map e) e.symm
    rw [Measure.map_map mi me] at h
    simpa using h.symm
  have he : (addEquivAddHaarChar e.symm : ℝ) = ‖a‖ := by
    have h := congrArg (fun ν : Measure ℚ_[2] => ν.real (D 0)) hm
    rw [measureReal_nnreal_smul_apply, volume, zpow_zero, mul_one, measureReal_def,
      Measure.map_apply me (show MeasurableSet (D 0) from measurableSet_closedBall), pre, zero_add,
      ← measureReal_def, volume] at h
    exact h.symm.trans ha.symm
  have h := setIntegral_map (μ := cellHaar) (s := D (n - d)) (g := e)
    measurableSet_closedBall hc.aestronglyMeasurable e.continuous.aemeasurable
  rw [pre, sub_add_cancel, hm, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul, he] at h
  exact h.symm

variable {χ : UnitaryChar 2}

private abbrev V (χ : UnitaryChar 2) := ↥(principalSeriesSpace 2 χ)
private abbrev act (χ : UnitaryChar 2) : Representation ℂ (G 2) (V χ) :=
  (principalSeries 2 χ).π

/-- The inducing character on the coroot evaluated at the uniformizer 2. -/
def parameter (χ : UnitaryChar 2) : ℂ := χ (Units.mk0 2 (by norm_num))

private lemma char_value (hχ : IsUnramified χ) (a : ℚ_[2]ˣ) (m : ℤ)
    (ha : ‖(a : ℚ_[2])‖ = (2 : ℝ) ^ (-m)) : (χ a : ℂ) = parameter χ ^ m := by
  let t : ℚ_[2]ˣ := Units.mk0 2 (by norm_num)
  have ht : ‖((t ^ m : ℚ_[2]ˣ) : ℚ_[2])‖ = (2 : ℝ) ^ (-m) := by
    rw [Units.val_zpow_eq_zpow_val]
    change ‖(2 : ℚ_[2]) ^ m‖ = _
    simpa only [Nat.cast_ofNat] using Padic.norm_p_zpow (p := 2) m
  have h := hχ (a / t ^ m) (by
    rw [Units.val_div_eq_div_val, norm_div, ha, ht, div_self (by positivity)])
  rw [map_div, div_eq_one, map_zpow] at h
  rw [h, Circle.coe_zpow]
  rfl

/-- The open Bruhat cell representative w n(x), with bottom row (1,x). -/
def wn (x : ℚ_[2]) : G 2 :=
  ⟨!![0, -1; 1, x], by simp [det_fin_two_of]⟩

private def low (x : ℚ_[2]) : G 2 :=
  ⟨!![1, 0; x, 1], by simp [det_fin_two_of]⟩

private lemma continuous_cell (f : V χ) : Continuous (fun x => f.val (wn x)) := by
  apply f.property.1.continuous.comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

private lemma cell_value (hχ : IsUnramified χ) (f : V χ) {m : ℤ} {x : ℚ_[2]}
    (hx : ‖x‖ = 2 ^ m) :
    f.val (wn x) = parameter χ ^ m * ((2 : ℂ) ^ m)⁻¹ * f.val (low x⁻¹) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ (by positivity : (0 : ℝ) < 2 ^ m))
  let b : B 2 := ⟨⟨!![x⁻¹, -1; 0, x], by simp [det_fin_two_of, hx0]⟩, rfl⟩
  have he : wn x = b.val * low x⁻¹ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, wn, low, Matrix.mul_apply, Fin.sum_univ_two, hx0]
  have hb : ‖(borelUnit 2 b : ℚ_[2])‖ = (2 ^ m : ℝ)⁻¹ := by
    change ‖x⁻¹‖ = _
    rw [norm_inv, hx]
  rw [he, f.property.2]
  simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, sqrt_modularCharacter,
    char_value hχ (borelUnit 2 b) m (by rw [hb, _root_.zpow_neg]), hb, Complex.ofReal_inv,
    Complex.ofReal_zpow, Complex.ofReal_ofNat]

/-- The integral of `f(w n(x))` on the closed ball of radius `2^n`, with
additive Haar measure normalized by the unit ball. Translate f on the right
to compute the truncation at any group element. -/
def truncation (n : ℤ) : ↥(principalSeriesSpace 2 χ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x in D n, f.val (wn x) ∂cellHaar
  map_add' f g := integral_add
    (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (continuous_cell f).continuousOn)
    (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (continuous_cell g).continuousOn)
  map_smul' c f := integral_const_mul c (fun x => f.val (wn x))

private lemma shell (hχ : IsUnramified χ) (f : V χ) (n : ℤ)
    (hf : ∀ x : ℚ_[2], ‖x‖ = 2 ^ (n + 1) → f.val (low x⁻¹) = f.val 1) :
    truncation (n + 1) f - truncation n f = parameter χ ^ (n + 1) / 2 * f.val 1 := by
  have hi : IntegrableOn (fun x => f.val (wn x)) (D (n + 1)) cellHaar :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (continuous_cell f).continuousOn
  change (∫ x in D (n + 1), f.val (wn x) ∂cellHaar) - (∫ x in D n, f.val (wn x) ∂cellHaar) = _
  rw [← setIntegral_sdiff (show MeasurableSet (D n) from measurableSet_closedBall) hi (nested n)]
  let c := parameter χ ^ (n + 1) * ((2 : ℂ) ^ (n + 1))⁻¹ * f.val 1
  have he : Set.EqOn (fun x => f.val (wn x)) (fun _ => c) (D (n + 1) \ D n) := by
    intro x hx
    change f.val (wn x) = c
    rw [cell_value hχ f (shell_iff.mp hx), hf x (shell_iff.mp hx)]
  have hs : MeasurableSet (D (n + 1) \ D n) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  rw [setIntegral_congr_fun hs he,
    setIntegral_const, shell_volume, volume, Complex.real_smul, Complex.ofReal_zpow,
    Complex.ofReal_ofNat]
  unfold c
  rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]
  field_simp

/-- Exact contribution of each outer shell for the normalized spherical vector. -/
theorem spherical_shell (hχ : IsUnramified χ) (n : ℤ) (hn : 0 ≤ n) :
    truncation (n + 1) (sphericalVector hχ) - truncation n (sphericalVector hχ) =
      parameter χ ^ (n + 1) / 2 := by
  rw [shell hχ, sphericalVector_on_K _ 1 (K 2).one_mem, mul_one]
  intro x hx
  have hi : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv, hx]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by omega))
  let z : ℤ_[2] := ⟨x⁻¹, hi⟩
  have hk : low x⁻¹ ∈ K 2 := by
    refine ⟨⟨!![1, 0; z, 1], by simp [det_fin_two_of]⟩, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SLZ.toG, low, z]
  rw [sphericalVector_on_K _ _ hk, sphericalVector_on_K _ 1 (K 2).one_mem]

private lemma unit_integral (hχ : IsUnramified χ) :
    truncation 0 (sphericalVector hχ) = 1 := by
  have he : Set.EqOn (fun x => (sphericalVector hχ).val (wn x)) (fun _ => 1) (D 0) := by
    intro x hx
    apply sphericalVector_on_K
    let z : ℤ_[2] := ⟨x, by simpa using mem_D.mp hx⟩
    refine ⟨⟨!![0, -1; 1, z], by simp [det_fin_two_of]⟩, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SLZ.toG, wn, z]
  change (∫ x in D 0, (sphericalVector hχ).val (wn x) ∂cellHaar) = 1
  rw [setIntegral_congr_fun (show MeasurableSet (D 0) from measurableSet_closedBall) he,
    setIntegral_const, volume, zpow_zero, one_smul]

private lemma eventual_shell (hχ : IsUnramified χ) (f : V χ) :
    ∀ᶠ n : ℤ in atTop, truncation (n + 1) f - truncation n f =
      parameter χ ^ (n + 1) / 2 * f.val 1 := by
  have hc : Continuous low := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have he : low 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low]
  obtain ⟨ε, hp, hf⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0)
    ((f.property.1.isOpen_fiber (f.val 1)).mem_nhds (congrArg f.val he)))
  filter_upwards [(shift 1).eventually (large ε⁻¹)] with n hn
  apply shell hχ
  intro x hx
  apply hf
  rw [Metric.mem_ball, dist_zero_right, norm_inv, hx]
  exact inv_lt_of_inv_lt₀ hp hn

-- The combination T(n+1) - u T(n) kills the u^n term.
private def corrected (n : ℤ) : V χ →ₗ[ℂ] ℂ :=
  (1 - parameter χ)⁻¹ • (truncation (n + 1) - parameter χ • truncation n)

private lemma corrected_apply (f : V χ) (n : ℤ) :
    corrected n f = (1 - parameter χ)⁻¹ *
      (truncation (n + 1) f - parameter χ * truncation n f) := rfl

private lemma stable (hχ : IsUnramified χ) (f : V χ) :
    ∃ z : ℂ, ∀ᶠ n : ℤ in atTop, corrected n f = z := by
  have step : ∀ᶠ n : ℤ in atTop, corrected (n + 1) f = corrected n f := by
    filter_upwards [eventual_shell hχ f, (shift 1).eventually (eventual_shell hχ f)] with n hn hs
    have hu : parameter χ ≠ 0 := Circle.coe_ne_zero _
    rw [zpow_add₀ hu (n + 1), zpow_one] at hs
    rw [corrected_apply, corrected_apply]
    congr 1
    linear_combination hs - parameter χ * hn
  obtain ⟨k, hk⟩ := eventually_atTop.mp step
  refine ⟨corrected k f, eventually_atTop.mpr ⟨k, fun n hn => ?_⟩⟩
  induction n, hn using Int.leInduction with
  | base => rfl
  | succ n hn ih => exact (hk n hn).trans ih

private def functional (hχ : IsUnramified χ) : V χ →ₗ[ℂ] ℂ where
  toFun f := (stable hχ f).choose
  map_add' f g := by
    obtain ⟨n, ha, hf, hg⟩ := ((stable hχ (f + g)).choose_spec.and
      ((stable hχ f).choose_spec.and (stable hχ g).choose_spec)).exists
    rw [← ha, ← hf, ← hg, map_add]
  map_smul' c f := by
    obtain ⟨n, ha, hf⟩ := ((stable hχ (c • f)).choose_spec.and (stable hχ f).choose_spec).exists
    rw [← ha, ← hf, map_smul]
    rfl

private lemma functional_spec (hχ : IsUnramified χ) (f : V χ) :
    ∀ᶠ n : ℤ in atTop, corrected n f = functional hχ f :=
  (stable hχ f).choose_spec

/-- Finite geometric identity for the actual spherical integrals. It holds
even at the pole since no division by 1 - u is involved. -/
theorem spherical_truncation (hχ : IsUnramified χ) (n : ℤ) (hn : 0 ≤ n) :
    (1 - parameter χ) * truncation n (sphericalVector hχ) =
      1 - parameter χ / 2 - parameter χ ^ (n + 1) / 2 := by
  induction n, hn using Int.leInduction with
  | base =>
    rw [unit_integral, zero_add, zpow_one]
    ring
  | succ n hn ih =>
    rw [zpow_add₀ (show parameter χ ≠ 0 from Circle.coe_ne_zero _) (n + 1), zpow_one]
    linear_combination ih + (1 - parameter χ) * spherical_shell hχ n hn

private lemma spherical_value (hχ : IsUnramified χ) :
    functional hχ (sphericalVector hχ) = ratio (parameter χ) := by
  let f := sphericalVector hχ
  have h (n : ℤ) (hn : 0 ≤ n) :
      truncation (n + 1) f - parameter χ * truncation n f = 1 - parameter χ / 2 := by
    unfold f
    linear_combination spherical_truncation hχ n hn + spherical_shell hχ n hn
  obtain ⟨n, he, hn⟩ := ((functional_spec hχ f).and (eventually_ge_atTop 0)).exists
  rw [← he, corrected_apply, h n hn, ratio, div_eq_inv_mul _ (1 - parameter χ)]

private def diagonal (a : ℚ_[2]ˣ) : B 2 :=
  Subgroup.inclusion (T_le_B 2) ((torusEquiv 2).symm a)

private lemma cell_borel (b : B 2) (x : ℚ_[2]) :
    let a := borelUnit 2 b
    wn x * b.val = (diagonal a⁻¹).val *
      wn (x / (a : ℚ_[2]) ^ 2 + b.val.val 0 1 / (a : ℚ_[2])) := by
  intro a
  have ha : b.val.val 0 0 = (a : ℚ_[2]) := rfl
  have hd : b.val.val 1 1 = (a : ℚ_[2])⁻¹ := Units.val_inv_eq_inv_val a
  have hz : b.val.val 1 0 = 0 := b.property
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wn, diagonal, torusEquiv, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hz,
      Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma truncation_borel (b : B 2) (f : V χ) :
    ∃ d : ℤ, ∀ᶠ n : ℤ in atTop,
      truncation n (act χ b.val f) = inducingChar 2 χ⁻¹ b * truncation (n + d) f := by
  let a := borelUnit 2 b
  let r := (a : ℚ_[2]) ^ 2
  let y := b.val.val 0 1 / (a : ℚ_[2])
  let d := r.valuation
  have hr : ‖r‖ = 2 ^ (-d) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation
      (show r ≠ 0 from pow_ne_zero _ a.ne_zero)
  refine ⟨d, ?_⟩
  filter_upwards [(shift d).eventually (large ‖y‖)] with n hn
  have hc := (continuous_cell f).comp (continuous_id.add (continuous_const (y := y)))
  have hs := scale_integral (fun x => f.val (wn (x + y))) hc r (-d) hr n
  rw [sub_neg_eq_add, translate_integral _ (continuous_cell f) y _ hn.le] at hs
  have he (x : ℚ_[2]) : (act χ b.val f).val (wn x) =
      inducingChar 2 χ (diagonal a⁻¹) * f.val (wn (x / r + y)) := by
    change f.val (wn x * b.val) = _
    rw [cell_borel]
    exact f.property.2 _ _
  have hm : inducingChar 2 χ (diagonal a⁻¹) * (‖r‖ : ℂ) = inducingChar 2 χ⁻¹ b := by
    have hd : borelUnit 2 (diagonal a⁻¹) = a⁻¹ := (torusEquiv 2).apply_symm_apply _
    simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, sqrt_modularCharacter, hd,
      map_inv, Units.val_inv_eq_inv_val, norm_inv, Complex.ofReal_inv, r, norm_pow,
      Complex.ofReal_pow]
    change (↑((χ a)⁻¹) : ℂ) * (‖(a : ℚ_[2])‖ : ℂ)⁻¹ * _ =
      (↑((χ a)⁻¹) : ℂ) * (‖(a : ℚ_[2])‖ : ℂ)
    have h0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero)
    field_simp
  change (∫ x in D n, (act χ b.val f).val (wn x) ∂cellHaar) = _
  simp_rw [he]
  rw [integral_const_mul, hs, ← mul_assoc, hm]
  rfl

private lemma functional_borel (hχ : IsUnramified χ) (b : B 2) (f : V χ) :
    functional hχ (act χ b.val f) = inducingChar 2 χ⁻¹ b * functional hχ f := by
  obtain ⟨d, hd⟩ := truncation_borel b f
  obtain ⟨n, he, hf, h0, h1⟩ := ((functional_spec hχ (act χ b.val f)).and
    (((shift d).eventually (functional_spec hχ f)).and (hd.and ((shift 1).eventually hd)))).exists
  rw [← he, ← hf, corrected_apply, corrected_apply, h0, h1,
    show n + 1 + d = n + d + 1 by omega]
  ring

/-- The regularized Weyl integral away from the pole. Its value at g is the
eventually constant corrected truncation of the right translate by g.
No spherical normalization is imposed in this construction. -/
def regularizedMap (hχ : IsUnramified χ) (_hu : parameter χ ≠ 1) :
    (principalSeries 2 χ).π.IntertwiningMap (principalSeries 2 χ⁻¹).π where
  toFun f := ⟨fun g => functional hχ (act χ g f), by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨n, hn⟩ := (principalSeries 2 χ).smooth f
    have hc : Continuous (fun y : G 2 => x⁻¹ * y) := continuous_const.mul continuous_id
    have ht := hc.tendsto x
    rw [inv_mul_cancel] at ht
    filter_upwards [ht (SLZ.congruence_mem_nhds 2 n)] with y hy
    have he : act χ (x⁻¹ * y) f = f := hn _ hy
    have he' := congrArg (act χ x) he
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at he'
    exact congrArg (functional hχ) he', by
    intro b g
    dsimp only
    rw [map_mul, Module.End.mul_apply, functional_borel]⟩
  map_add' f g := Subtype.ext (funext fun x => by
    exact map_add ((functional hχ).comp (act χ x)) f g)
  map_smul' c f := Subtype.ext (funext fun x => by
    exact map_smul ((functional hχ).comp (act χ x)) c f)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change functional hχ (act χ x (act χ g f)) = functional hχ (act χ (x * g) f)
    rw [map_mul, Module.End.mul_apply]

/-- Characterization by actual ball integrals, valid on every vector at every g. -/
theorem regularizedMap_spec (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (f : principalSeriesSpace 2 χ) (g : G 2) :
    let T := fun n => truncation n ((principalSeries 2 χ).π g f)
    ∀ᶠ n : ℤ in atTop, (T (n + 1) - parameter χ * T n) / (1 - parameter χ) =
      (regularizedMap hχ hu f : principalSeriesSpace 2 χ⁻¹).val g := by
  intro T
  filter_upwards [functional_spec hχ (act χ g f)] with n hn
  rw [div_eq_inv_mul]
  exact hn

/-- Beyond a sufficiently large ball, multiplying the j-th subsequent shell
by t^j gives a convergent series with an explicit rational sum. -/
theorem hasSum_damped_tail (hχ : IsUnramified χ) (f : principalSeriesSpace 2 χ)
    (g : G 2) :
    let T := fun n => truncation n ((principalSeries 2 χ).π g f)
    ∀ᶠ n : ℤ in atTop, ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun k : ℕ => t ^ (k + 1) * (T (n + k + 1) - T (n + k)))
        (parameter χ ^ n * (ratio (t * parameter χ) - 1) * f.val g) := by
  intro T
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventual_shell hχ (act χ g f))
  filter_upwards [eventually_ge_atTop m] with n hn
  intro t ht
  have h : ‖t * parameter χ‖ < 1 := by
    rw [norm_mul, parameter, Circle.norm_coe, mul_one]
    exact ht
  convert! ((hasSum_shells h).mul_left (parameter χ ^ n)).mul_right (f.val g) using 1
  funext k
  have he : (act χ g f).val 1 = f.val g := congrArg f.val (one_mul g)
  have hs := hm (n + k) (by omega)
  rw [he, add_assoc n, zpow_add₀ (show parameter χ ≠ 0 from Circle.coe_ne_zero _) n,
    ← Int.natCast_add_one, zpow_natCast] at hs
  change t ^ (k + 1) * (truncation (n + k + 1) (act χ g f) -
    truncation (n + k) (act χ g f)) = _
  rw [add_assoc n, ← Int.natCast_add_one, hs, mul_pow]
  ring

/-- For u ≠ 1 the corrected integral equals a ball integral plus the
rational tail of `hasSum_damped_tail` evaluated at t = 1. -/
theorem regularizedMap_tail (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (f : principalSeriesSpace 2 χ) (g : G 2) :
    ∀ᶠ n : ℤ in atTop, (regularizedMap hχ hu f : principalSeriesSpace 2 χ⁻¹).val g =
      truncation n ((principalSeries 2 χ).π g f) +
        parameter χ ^ n * (ratio (parameter χ) - 1) * f.val g := by
  filter_upwards [regularizedMap_spec hχ hu f g, eventual_shell hχ (act χ g f)] with n he hs
  have hg : (act χ g f).val 1 = f.val g := congrArg f.val (one_mul g)
  rw [hg, zpow_add₀ (show parameter χ ≠ 0 from Circle.coe_ne_zero _), zpow_one] at hs
  rw [← he, ratio]
  change (truncation (n + 1) (act χ g f) - parameter χ * truncation n (act χ g f)) /
    (1 - parameter χ) = truncation n (act χ g f) + _
  rw [sub_eq_iff_eq_add.mp hs]
  have hd := sub_ne_zero.mpr hu.symm
  field_simp
  ring

private lemma spherical_fixed (hχ : IsUnramified χ) (k : G 2) (hk : k ∈ K 2) :
    act χ k (sphericalVector hχ) = sphericalVector hχ := by
  apply Subtype.ext
  funext x
  change (sphericalVector hχ).val (x * k) = _
  obtain ⟨b, hb, u, hu, rfl⟩ := iwasawa 2 x
  rw [mul_assoc, (sphericalVector hχ).property.2 ⟨b, hb⟩, (sphericalVector hχ).property.2 ⟨b, hb⟩,
    sphericalVector_on_K hχ _ ((K 2).mul_mem hu hk), sphericalVector_on_K hχ _ hu]

/-- Gindikin–Karpelevich for the regularized map in the induced model. -/
theorem regularizedMap_spherical (hχ : IsUnramified χ) (hu : parameter χ ≠ 1) :
    regularizedMap hχ hu (sphericalVector hχ) =
      ratio (parameter χ) • sphericalVector hχ.inv := by
  apply Subtype.ext
  funext x
  change functional hχ (act χ x (sphericalVector hχ)) =
    ratio (parameter χ) * (sphericalVector hχ.inv).val x
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 x
  rw [map_mul, Module.End.mul_apply, spherical_fixed hχ _ hk, functional_borel hχ ⟨b, hb⟩,
    spherical_value, (sphericalVector hχ.inv).property.2 ⟨b, hb⟩,
    sphericalVector_on_K _ _ hk, mul_one, mul_comm]

/-- The unnormalized regularized intertwiner, with its computed scalar. -/
def weylIntertwiner (hχ : IsUnramified χ) (hu : parameter χ ≠ 1) :
    WeylIntertwiner hχ (ratio (parameter χ)) :=
  ⟨regularizedMap hχ hu, regularizedMap_spherical hχ hu⟩

/-- Matching the shell parameter to the variable used by `cFunction`. -/
theorem regularizedMap_spherical_cFunction (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (θ : ℝ) (hθ : parameter χ = Complex.exp (θ * Complex.I) ^ (-2 : ℤ)) :
    regularizedMap hχ hu (sphericalVector hχ) = cFunction θ • sphericalVector hχ.inv := by
  rw [regularizedMap_spherical, hθ, ratio_eq_cFunction]

/-- The bundled operator with the angle-indexed spherical scalar. -/
def weylIntertwinerAt (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (θ : ℝ) (hθ : parameter χ = Complex.exp (θ * Complex.I) ^ (-2 : ℤ)) :
    WeylIntertwiner hχ (cFunction θ) :=
  ⟨regularizedMap hχ hu, regularizedMap_spherical_cFunction hχ hu θ hθ⟩

/-- A unitary parameter cannot cancel the numerator. -/
theorem ratio_parameter_ne_zero (hu : parameter χ ≠ 1) : ratio (parameter χ) ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hu.symm)
  intro he
  have h := congrArg norm he
  rw [norm_one, norm_div, parameter, Circle.norm_coe, Complex.norm_ofNat] at h
  norm_num at h

/-- The parameter match is also necessary, including when Lean evaluates
the rational expression at a zero denominator by totalized division. -/
theorem ratio_parameter_eq_cFunction_iff (hu : parameter χ ≠ 1) (θ : ℝ) :
    ratio (parameter χ) = cFunction θ ↔ parameter χ = Complex.exp (θ * Complex.I) ^ (-2 : ℤ) := by
  rw [← ratio_eq_cFunction]
  refine ⟨fun h => ?_, congrArg ratio⟩
  let v := Complex.exp (θ * Complex.I) ^ (-2 : ℤ)
  have hv : 1 - v ≠ 0 := by
    intro he
    apply ratio_parameter_ne_zero hu
    exact h.trans (show ratio v = 0 by rw [ratio, he, div_zero])
  have he := (div_eq_div_iff (sub_ne_zero.mpr hu.symm) hv).mp h
  change parameter χ = v
  linear_combination 2 * he

/-- An abstract Weyl map can be rescaled. For a bundle representing the
regularized integral, this identifies its prescribed scalar exactly. -/
theorem scalar_eq_cFunction_iff {hχ : IsUnramified χ} {c : ℂ} (A : WeylIntertwiner hχ c)
    (hu : parameter χ ≠ 1) (hA : A.toIntertwiningMap = regularizedMap hχ hu) (θ : ℝ) :
    c = cFunction θ ↔ parameter χ = Complex.exp (θ * Complex.I) ^ (-2 : ℤ) := by
  have he := A.spherical
  rw [hA, regularizedMap_spherical] at he
  have h := congrArg (fun f : principalSeriesSpace 2 χ⁻¹ => f.val 1) he
  change ratio (parameter χ) * (sphericalVector hχ.inv).val 1 =
    c * (sphericalVector hχ.inv).val 1 at h
  rw [sphericalVector_on_K _ _ (K 2).one_mem, mul_one, mul_one] at h
  rw [← h, ratio_parameter_eq_cFunction_iff hu]

/-- In the convention χ(2) = exp(iθ), the argument of `cFunction` is -θ/2. -/
theorem regularizedMap_spherical_of_angle (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (θ : ℝ) (hθ : parameter χ = Complex.exp (θ * Complex.I)) :
    regularizedMap hχ hu (sphericalVector hχ) = cFunction (-θ / 2) • sphericalVector hχ.inv := by
  apply regularizedMap_spherical_cFunction
  rw [hθ, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma tendsto_truncation (f : V χ)
    (hi : Integrable (fun x => f.val (wn x)) cellHaar) :
    Tendsto (fun n => truncation n f) atTop (𝓝 (∫ x, f.val (wn x) ∂cellHaar)) := by
  have hu : (⋃ n, D n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := (large ‖x‖).exists
    exact ⟨n, mem_D.mpr hn.le⟩
  have hm : Monotone D := fun _ _ h =>
    Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ (by norm_num) h)
  have h := tendsto_setIntegral_of_monotone (s := D) (fun _ => measurableSet_closedBall) hm
    (hi.integrableOn (s := ⋃ n, D n))
  rw [hu, setIntegral_univ] at h
  exact h

/-- When the ordinary integral at g exists, regularization gives that integral. -/
theorem regularizedMap_eq_integral (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (f : principalSeriesSpace 2 χ) (g : G 2)
    (hi : Integrable (fun x => f.val (wn x * g)) cellHaar) :
    (regularizedMap hχ hu f : principalSeriesSpace 2 χ⁻¹).val g =
      ∫ x, f.val (wn x * g) ∂cellHaar := by
  have ht := tendsto_truncation (act χ g f) hi
  have h := ((ht.comp (shift 1)).sub (ht.const_mul (parameter χ))).div_const (1 - parameter χ)
  have he := tendsto_nhds_unique (h.congr' (regularizedMap_spec hχ hu f g)) tendsto_const_nhds
  rw [← he, ← one_sub_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu.symm)]
  rfl

/-- In the unitary model every spherical shell has modulus 1/2.
Even the uncorrected ball truncations fail to converge. -/
theorem spherical_not_tendsto (hχ : IsUnramified χ) (z : ℂ) :
    ¬ Tendsto (fun n => truncation n (sphericalVector hχ)) atTop (𝓝 z) := by
  intro ht
  have h := ((ht.comp (shift 1)).sub ht).norm
  have he : ∀ᶠ n : ℤ in atTop, ‖truncation (n + 1) (sphericalVector hχ) -
      truncation n (sphericalVector hχ)‖ = (1 : ℝ) / 2 := by
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [spherical_shell hχ n hn, norm_div, norm_zpow, parameter, Circle.norm_coe,
      _root_.one_zpow, Complex.norm_ofNat]
  have hab := tendsto_nhds_unique (h.congr' he) tendsto_const_nhds
  norm_num at hab

/-- In particular the full spherical integrand at the identity is not Bochner integrable. -/
theorem spherical_not_integrable (hχ : IsUnramified χ) :
    ¬ Integrable (fun x => (sphericalVector hχ).val (wn x)) cellHaar :=
  fun hi => spherical_not_tendsto hχ _ (tendsto_truncation _ hi)

/-- **Unconditional irreducibility of the unramified regular principal series.**  The
regularized Weyl intertwiner `weylIntertwiner` is a genuine (constructed, not hypothesized)
nonzero `G`-intertwiner `I(χ) → I(χ⁻¹)` with spherical scalar `ratio (parameter χ) ≠ 0`, so the
conditional criterion `WeylIntertwiner.irreducible` applies with no remaining hypothesis.  This
discharges the `WeylIntertwiner` input of `PrincipalSeriesIntertwining` for the regular
unramified parameters (`parameter χ ≠ 1`, `χ ≠ χ⁻¹`). -/
theorem principalSeries_isIrreducible (hχ : IsUnramified χ) (hu : parameter χ ≠ 1)
    (hreg : χ ≠ χ⁻¹) :
    Representation.IsIrreducible (principalSeries 2 χ).π :=
  (weylIntertwiner hχ hu).irreducible hreg (ratio_parameter_ne_zero hu)

end PadicPlancherelSL2.G.PrincipalSeries.GindikinKarpelevich
