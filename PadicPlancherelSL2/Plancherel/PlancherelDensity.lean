import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The continuous Plancherel density for SL₂(ℚ₂)

The base density is a function of the angle θ. On the unramified component
the density with respect to dθ on [0, π] is `3 * plancherelDensity θ / π`.
-/

namespace PadicPlancherelSL2

open Real

/-- The base Harish-Chandra μ-density at residue cardinality two. -/
noncomputable def plancherelDensity (θ : ℝ) : ℝ :=
  sin θ ^ 2 / (5 / 4 - cos (2 * θ))

theorem denom_lower_bound (θ : ℝ) : 1 / 4 ≤ 5 / 4 - cos (2 * θ) := by
  linarith [cos_le_one (2 * θ)]

theorem denom_pos (θ : ℝ) : 0 < 5 / 4 - cos (2 * θ) :=
  lt_of_lt_of_le (by norm_num) (denom_lower_bound θ)

theorem plancherelDensity_nonneg (θ : ℝ) : 0 ≤ plancherelDensity θ :=
  div_nonneg (sq_nonneg _) (denom_pos θ).le

theorem plancherelDensity_eq_zero_iff (θ : ℝ) :
    plancherelDensity θ = 0 ↔ sin θ = 0 := by
  simp [plancherelDensity, div_eq_zero_iff, (denom_pos θ).ne']

theorem plancherelDensity_eq_zero_iff_int_mul_pi (θ : ℝ) :
    plancherelDensity θ = 0 ↔ ∃ n : ℤ, (n : ℝ) * π = θ :=
  (plancherelDensity_eq_zero_iff θ).trans Real.sin_eq_zero_iff

@[simp] theorem plancherelDensity_zero : plancherelDensity 0 = 0 :=
  (plancherelDensity_eq_zero_iff 0).mpr sin_zero

@[simp] theorem plancherelDensity_pi : plancherelDensity π = 0 :=
  (plancherelDensity_eq_zero_iff π).mpr sin_pi

theorem four_mul_plancherelDensity (θ : ℝ) :
    4 * plancherelDensity θ = 4 * sin θ ^ 2 / (5 / 4 - cos (2 * θ)) :=
  (mul_div_assoc _ _ _).symm

theorem plancherelDensity_numerator (θ : ℝ) :
    4 * sin θ ^ 2 = ‖1 - Complex.exp (↑(2 * θ : ℝ) * Complex.I)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.exp_ofReal_mul_I_re, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I,
    cos_two_mul_eq_one_sub]
  ring

theorem plancherelDensity_denominator (θ : ℝ) :
    5 / 4 - cos (2 * θ) = ‖1 - Complex.exp (↑(2 * θ : ℝ) * Complex.I) / 2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re,
    Complex.div_ofNat_re, Complex.exp_ofReal_mul_I_re, ← Complex.sq_norm, norm_div,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
  ring

/-- The Macdonald / Gindikin–Karpelevich `c`-function for the unramified principal series of
`SL₂` over a field with residue cardinality `q = 2`, written in the spectral parameter
`z = e^{iθ}` (so `z = χ(ϖ)`, the value of the inducing unitary torus character at a
uniformizer). This is the explicit rational expression `c = (1 - q⁻¹ z⁻²)/(1 - z⁻²)` with
`q = 2`.

Honest scope: this is the *explicit formula* for the c-function. Identifying it with the
ratio defining the standard intertwining operator `A(χ) : I(χ) → I(wχ)` of `principalSeries`
(the Gindikin–Karpelevich computation) is the open analytic input — see
`Representation.PrincipalSeriesIntertwining` — and is NOT established here. -/
noncomputable def cFunction (θ : ℝ) : ℂ :=
  (1 - Complex.exp (θ * Complex.I) ^ (-2 : ℤ) / 2) /
    (1 - Complex.exp (θ * Complex.I) ^ (-2 : ℤ))

/-- The density in Harish-Chandra `c`-function form: `4·m(θ) = ‖c(θ)‖⁻²`. At `z² = 1`
the equality uses Lean's convention that division by zero gives zero. -/
theorem four_mul_plancherelDensity_eq_inv_norm_cFunction_sq (θ : ℝ) :
    4 * plancherelDensity θ = (‖cFunction θ‖ ^ 2)⁻¹ := by
  have hz : Complex.exp (θ * Complex.I) ^ (-2 : ℤ) =
      Complex.exp (↑(2 * -θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [cFunction, four_mul_plancherelDensity, hz, norm_div, div_pow, inv_div,
    ← plancherelDensity_numerator, ← plancherelDensity_denominator]
  simp [mul_neg]

/-- The continuous Plancherel density is the normalized inverse squared modulus of the
c-function: `m(θ) = (4‖c(θ)‖²)⁻¹`. This is the `|c(χ)|⁻²` shape of the Harish-Chandra
density; the identification of `cFunction` with the intertwining-operator c-function is the
open input documented on `cFunction`. -/
theorem plancherelDensity_eq_inv_cFunction (θ : ℝ) :
    plancherelDensity θ = (4 * ‖cFunction θ‖ ^ 2)⁻¹ := by
  have h := four_mul_plancherelDensity_eq_inv_norm_cFunction_sq θ
  rw [mul_inv]
  linarith

theorem continuous_plancherelDensity : Continuous plancherelDensity := by
  unfold plancherelDensity
  exact (continuous_sin.pow 2).div (by fun_prop) fun θ => (denom_pos θ).ne'

-- The argument of arctan has denominator at least one, so the primitive
-- works on the whole real line, including the midpoint of [0, π].
private theorem hasDerivAt_plancherelDensity_primitive (θ : ℝ) :
    HasDerivAt (fun x => x - arctan (sin (2 * x) / (2 - cos (2 * x))) / 2)
      (3 * plancherelDensity θ) θ := by
  have h : 0 < 2 - cos (2 * θ) := by linarith [cos_le_one (2 * θ)]
  have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
    simpa using (hasDerivAt_id' θ).const_mul 2
  have ha := (hd.sin.fun_div (hd.cos.const_sub 2) h.ne').arctan
  convert! (hasDerivAt_id' θ).sub (ha.div_const 2) using 1
  unfold plancherelDensity
  rw [← mul_div_assoc, div_eq_iff (denom_pos θ).ne']
  field_simp
  rw [Real.sin_sq (2 * θ), cos_two_mul_eq_one_sub]
  ring

/-- The unramified component has total mass one. -/
theorem integral_plancherelDensity :
    (∫ θ in (0 : ℝ)..π, 3 * plancherelDensity θ / π) = 1 := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_plancherelDensity_primitive θ)
      ((continuous_const.mul continuous_plancherelDensity).intervalIntegrable _ _)]
  simp [Real.sin_two_pi, Real.pi_ne_zero]

end PadicPlancherelSL2
