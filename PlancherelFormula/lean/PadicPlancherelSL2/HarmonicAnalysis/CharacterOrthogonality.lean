/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PadicPlancherelSL2.HarmonicAnalysis.Unimodular
import PadicPlancherelSL2.Representation.CompanionAdmissibility

/-!
# Matrix coefficient orthogonality for compact induction from a character

Convolution by an induced vector is an endomorphism of the right
translation representation. The intertwining hypothesis determines it
on the generating vector supported on the inducing subgroup.
-/

namespace PadicPlancherelSL2.SLZ
open MeasureTheory
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

namespace SmoothCharacter

variable (D : SmoothCharacter p)

/-- Each vector in the compact induction is a test function on G. -/
noncomputable def asTest : D.V →ₗ[ℂ] G.HeckeAlgebra p where
  toFun f := ⟨fun x => D.ev x f, ((mem_indModule_iff p D.J D.data f.val).mp f.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Volume of the inducing subgroup in the normalization vol(K) = 1. -/
noncomputable def volume : ℂ := (G.haar p).real (D.J.map (toG p))

theorem volume_index [D.J.FiniteIndex] : D.volume = (D.J.index : ℂ)⁻¹ := by
  rw [volume, measureReal_def, G.haar_map_eq_inv_index p D.J D.le]
  simp

/-- Left convolution preserves the covariance law defining the induced space. -/
private theorem conv_mem (f h : D.V) :
    (G.conv p (D.asTest f) (D.asTest h)).val ∈ indModule p D.J D.data := by
  let c := G.conv p (D.asTest f) (D.asTest h)
  refine (mem_indModule_iff p D.J D.data _).mpr
    ⟨?_, c.locallyConstant p, c.compactSupport p⟩
  intro a x
  let t := toG p a.val
  change (∫ y, D.ev y f * D.ev (y⁻¹ * (t * x)) h ∂G.haar p) =
    (D.χ a : ℂ) * ∫ y, D.ev y f * D.ev (y⁻¹ * x) h ∂G.haar p
  rw [← integral_mul_left_eq_self (fun y => D.ev y f * D.ev (y⁻¹ * (t * x)) h) t,
    ← integral_const_mul]
  simp only [t, ev_left, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private noncomputable def convolve (f : D.V) : Module.End ℂ D.V where
  toFun h := ⟨_, D.conv_mem f h⟩
  map_add' h k := Subtype.ext (congrArg (fun t : G.HeckeAlgebra p => t.val)
    (show G.convolution p (D.asTest f) (D.asTest (h + k)) =
      G.convolution p (D.asTest f) (D.asTest h) + G.convolution p (D.asTest f) (D.asTest k)
      by rw [map_add, map_add]))
  map_smul' a h := Subtype.ext (congrArg (fun t : G.HeckeAlgebra p => t.val)
    (show G.convolution p (D.asTest f) (D.asTest (a • h)) =
      a • G.convolution p (D.asTest f) (D.asTest h) by rw [map_smul, map_smul]))

private theorem ev_convolve (f h : D.V) (x : G p) :
    D.ev x (D.convolve f h) = ∫ y, D.ev y f * D.ev (y⁻¹ * x) h ∂G.haar p := rfl

private theorem convolve_act (f h : D.V) (g : G p) :
    D.convolve f (D.ρ g h) = D.ρ g (D.convolve f h) := by
  apply D.ext
  intro x
  simp only [ev_act, ev_convolve, mul_assoc]

private theorem convolve_single_one (f : D.V) :
    D.ev 1 (D.convolve f D.single) = D.volume * D.ev 1 f := by
  let U := D.J.map (toG p)
  have ho : IsOpen (U : Set (G p)) := isOpen_map_of_congruence_le p D.le
  rw [ev_convolve]
  calc
    _ = ∫ y, (U : Set (G p)).indicator (fun _ => D.ev 1 f) y ∂G.haar p := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
        obtain ⟨a, ha, rfl⟩ := hy
        let j : D.J := ⟨a, ha⟩
        have h₁ : D.ev (toG p a) f = (D.χ j : ℂ) * D.ev 1 f := by
          simpa using D.ev_left j 1 f
        have h₂ : D.ev ((toG p a)⁻¹ * 1) D.single = (D.χ j⁻¹ : ℂ) := by
          rw [← map_inv]
          exact (D.ev_left j⁻¹ 1 D.single).trans (by rw [ev_single_one, mul_one])
        rw [h₁, h₂]
        rw [mul_right_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, one_mul]
      · rw [Set.indicator_of_notMem hy, mul_one, D.ev_single_zero (by
          exact fun hi => hy (by simpa using U.inv_mem hi)), mul_zero]
    _ = _ := by rw [integral_indicator ho.measurableSet, setIntegral_const, Complex.real_smul]; rfl

/-- Only elements of the inducing subgroup intertwine this character. -/
def SelfIntertwining : Prop :=
  ∀ g : G p, Intertwines D.χ D.χ g → g ∈ D.J.map (toG p)

/-- The value on the supported line determines the convolution endomorphism. -/
private theorem convolve_eq (hi : D.SelfIntertwining) (f h : D.V) :
    D.convolve f h = (D.volume * D.ev 1 f) • h := by
  let c := D.volume * D.ev 1 f
  let W : Subrepresentation D.ρ := {
    toSubmodule := LinearMap.ker (D.convolve f - c • LinearMap.id)
    apply_mem_toSubmodule := by
      intro g v hv
      change D.convolve f v - c • v = 0 at hv
      change D.convolve f (D.ρ g v) - c • D.ρ g v = 0
      rw [convolve_act, sub_eq_zero.mp hv, map_smul, sub_self] }
  have hs : D.single ∈ W.toSubmodule := by
    change D.convolve f D.single - c • D.single = 0
    apply sub_eq_zero.mpr
    have he : ∀ b : D.J, D.ρ (toG p b.val) (D.convolve f D.single) =
        (D.χ b : ℂ) • D.convolve f D.single := by
      intro b
      rw [← convolve_act, act_single, map_smul]
    have hline := D.eq_smul_single (f := D.convolve f D.single)
      (fun x hx => hi x (D.intertwines_of_ev_ne_zero (E := D) he hx))
    rw [convolve_single_one] at hline
    exact hline
  have hv : h ∈ W.toSubmodule := by rw [D.eq_top_of_single_mem W hs]; trivial
  exact sub_eq_zero.mp (show D.convolve f h - c • h = 0 from hv)

/-- Schur orthogonality in the function model, with the two coefficients
evaluated at x and y. The second factor uses the inverse action. -/
theorem eval_orthogonality (hi : D.SelfIntertwining) (f h : D.V) (x y : G p) :
    (∫ g, D.ev x (D.ρ g f) * D.ev y (D.ρ g⁻¹ h) ∂G.haar p) =
      D.volume * D.ev y f * D.ev x h := by
  simp only [ev_act]
  rw [← integral_mul_right_eq_self
    (fun g => D.ev (x * g) f * D.ev (y * g⁻¹) h) y]
  simp only [mul_inv_rev, mul_inv_cancel, one_mul, ← mul_assoc]
  rw [← integral_mul_left_eq_self
    (fun g => D.ev (x * g * y) f * D.ev g⁻¹ h) x⁻¹]
  simp only [mul_inv_cancel_left, mul_inv_rev, inv_inv]
  change D.ev x (D.convolve (D.ρ y f) h) = _
  rw [convolve_eq D hi, map_smul, smul_eq_mul, ev_act, one_mul]

theorem unit_character (a : D.J) : ‖(D.χ a : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  let b := reduceMod p D.level a.val
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite b).exists_pow_eq_one
  have h : (a ^ n).val ∈ congruence p D.level := by
    change reduceMod p D.level (a.val ^ n) = 1
    rw [map_pow]
    exact he
  have hh : D.χ (a ^ n) = 1 := D.trivial ⟨_, h⟩
  rw [map_pow] at hh
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hh⟩

theorem volume_pos : 0 < (G.haar p).real (D.J.map (toG p)) := by
  obtain ⟨hc, ho⟩ := IndData.compact_open p D.data
  exact ENNReal.toReal_pos (ho.measure_pos (G.haar p) ⟨1, Subgroup.one_mem _⟩).ne'
    hc.measure_lt_top.ne

theorem volume_ne_zero : D.volume ≠ 0 := Complex.ofReal_ne_zero.mpr D.volume_pos.ne'

private theorem pair_integrable (w f : D.V) :
    Integrable (fun x => D.ev x f * conj (D.ev x w)) (G.haar p) := by
  have hf : Continuous (fun x => D.ev x f) := ((D.asTest f).locallyConstant p).continuous
  have hw : Continuous (fun x => D.ev x w) := ((D.asTest w).locallyConstant p).continuous
  have hc : HasCompactSupport (fun x => D.ev x f) := (D.asTest f).compactSupport p
  exact (hf.mul hw.star).integrable_of_hasCompactSupport
    (hc.mul_right (f' := fun x => conj (D.ev x w)))

/-- The invariant Hermitian form, linear in the last argument. -/
noncomputable def pair (w : D.V) : Module.Dual ℂ D.V where
  toFun f := D.volume⁻¹ * ∫ x, D.ev x f * conj (D.ev x w) ∂G.haar p
  map_add' f h := by
    simp only [map_add, add_mul]
    rw [integral_add (D.pair_integrable w f) (D.pair_integrable w h), mul_add]
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [integral_const_mul, mul_left_comm]

theorem pair_apply (w f : D.V) : D.pair w f =
    D.volume⁻¹ * ∫ x, D.ev x f * conj (D.ev x w) ∂G.haar p := rfl

theorem pair_conj (w f : D.V) : conj (D.pair w f) = D.pair f w := by
  rw [pair_apply, map_mul, ← integral_conj, pair_apply]
  simp only [volume, map_inv₀, Complex.conj_ofReal, map_mul, starRingEnd_self_apply,
    mul_comm (conj _)]

theorem pair_act (w f : D.V) (a : G p) :
    D.pair (D.ρ a w) (D.ρ a f) = D.pair w f := by
  simp only [pair_apply, ev_act]
  rw [integral_mul_right_eq_self (fun x => D.ev x f * conj (D.ev x w)) a]

theorem pair_single (f : D.V) : D.pair D.single f = D.ev 1 f := by
  let U := D.J.map (toG p)
  have ho : IsOpen (U : Set (G p)) := isOpen_map_of_congruence_le p D.le
  rw [pair_apply]
  have he : (fun x => D.ev x f * conj (D.ev x D.single)) =
      (U : Set (G p)).indicator (fun _ => D.ev 1 f) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      obtain ⟨a, ha, rfl⟩ := hx
      let j : D.J := ⟨a, ha⟩
      have h (v : D.V) : D.ev (toG p a) v = (D.χ j : ℂ) * D.ev 1 v := by
        simpa using D.ev_left j 1 v
      rw [h, h, ev_single_one, mul_one, mul_right_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, D.unit_character, one_pow, Complex.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hx, D.ev_single_zero hx, map_zero, mul_zero]
  rw [he, integral_indicator ho.measurableSet, setIntegral_const, Complex.real_smul]
  exact inv_mul_cancel_left₀ D.volume_ne_zero _

theorem pair_pos (f : D.V) (hf : f ≠ 0) : 0 < (D.pair f f).re := by
  obtain ⟨a, ha⟩ : ∃ a, D.ev a f ≠ 0 := by
    by_contra! h
    exact hf (D.ext (fun x => by rw [h, map_zero]))
  have hcont : Continuous (fun x => D.ev x f) := ((D.asTest f).locallyConstant p).continuous
  have hcomp : HasCompactSupport (fun x => D.ev x f) := (D.asTest f).compactSupport p
  have hc : Continuous (fun x => ‖D.ev x f‖ ^ 2) := hcont.norm.pow 2
  have hs : HasCompactSupport (fun x => ‖D.ev x f‖ ^ 2) := by
    apply HasCompactSupport.intro hcomp.isCompact
    intro x hx
    have hz : D.ev x f = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    simp [hz]
  have hi := integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (μ := G.haar p) hs)
    (fun _ => sq_nonneg _) (x := a) (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  simp only [pair_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
    volume, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr D.volume_pos) hi

theorem pair_translate (a : G p) (v : D.V) :
    D.pair (D.ρ a D.single) v = D.ev a⁻¹ v := by
  have h := D.pair_act D.single (D.ρ a⁻¹ v) a
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    pair_single, ev_act, one_mul] at h
  exact h

/-- A property closed under linear combinations can be checked on evaluations. -/
private theorem pair_induction (P : Module.Dual ℂ D.V → Prop)
    (he : ∀ x, P (D.ev x)) (hz : P 0)
    (ha : ∀ l k, P l → P k → P (l + k)) (hs : ∀ c : ℂ, ∀ l, P l → P (c • l))
    (w : D.V) : P (D.pair w) := by
  have hadd (u v : D.V) : D.pair (u + v) = D.pair u + D.pair v := by
    ext f
    rw [LinearMap.add_apply, ← D.pair_conj, ← D.pair_conj f u, ← D.pair_conj f v,
      map_add, map_add]
  have hsmul (c : ℂ) (u : D.V) : D.pair (c • u) = conj c • D.pair u := by
    ext f
    rw [LinearMap.smul_apply, ← D.pair_conj, ← D.pair_conj f u, map_smul,
      smul_eq_mul, map_mul, smul_eq_mul]
  let W : Subrepresentation D.ρ := {
    toSubmodule := {
      carrier := {v | ∀ a, P (D.pair (D.ρ a v))}
      zero_mem' := by
        intro a
        have h0 : D.pair 0 = 0 := by ext f; rw [← D.pair_conj, map_zero, map_zero]; rfl
        rw [map_zero, h0]
        exact hz
      add_mem' := by
        intro u v hu hv a
        rw [map_add, hadd]
        exact ha _ _ (hu a) (hv a)
      smul_mem' := by
        intro c v hv a
        rw [map_smul, hsmul]
        exact hs _ _ (hv a) }
    apply_mem_toSubmodule := by
      intro b v hv a
      rw [← Module.End.mul_apply, ← map_mul]
      exact hv _ }
  have hsingle : D.single ∈ W.toSubmodule := by
    intro a
    have h : D.pair (D.ρ a D.single) = D.ev a⁻¹ := LinearMap.ext (D.pair_translate a)
    rw [h]
    exact he _
  have hw : w ∈ W.toSubmodule := by rw [D.eq_top_of_single_mem W hsingle]; trivial
  have h : P (D.pair (D.ρ 1 w)) := hw 1
  rwa [map_one, Module.End.one_apply] at h

private def Schur (f h : D.V) (l k : Module.Dual ℂ D.V) : Prop :=
  Integrable (fun g => l (D.ρ g f) * k (D.ρ g⁻¹ h)) (G.haar p) ∧
  (∫ g, l (D.ρ g f) * k (D.ρ g⁻¹ h) ∂G.haar p) = D.volume * k f * l h

private theorem schur_eval (hi : D.SelfIntertwining) (f h : D.V) (x y : G p) :
    D.Schur f h (D.ev x) (D.ev y) := by
  refine ⟨?_, D.eval_orthogonality hi f h x y⟩
  simp only [ev_act]
  have hf : Continuous (fun t => D.ev t f) := ((D.asTest f).locallyConstant p).continuous
  have hh : Continuous (fun t => D.ev t h) := ((D.asTest h).locallyConstant p).continuous
  have hc : HasCompactSupport (fun t => D.ev t f) := (D.asTest f).compactSupport p
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.comp (continuous_const.mul continuous_id)).mul
      (hh.comp (continuous_const.mul continuous_inv))
  · exact (hc.comp_homeomorph (Homeomorph.mulLeft x)).mul_right
      (f' := fun g => D.ev (y * g⁻¹) h)

private theorem schur_pair (hi : D.SelfIntertwining) (f h w u : D.V) :
    D.Schur f h (D.pair w) (D.pair u) := by
  refine D.pair_induction (fun l => D.Schur f h l (D.pair u)) ?_ ?_ ?_ ?_ w
  · intro x
    refine D.pair_induction (D.Schur f h (D.ev x)) (D.schur_eval hi f h x) ?_ ?_ ?_ u
    · simp [Schur]
    · intro l k hl hk
      simp only [Schur, LinearMap.add_apply, mul_add, add_mul, integral_add hl.1 hk.1,
        hl.2, hk.2]
      exact ⟨hl.1.add hk.1, True.intro⟩
    · intro c l hl
      simp only [Schur, LinearMap.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ c, integral_const_mul, hl.2, mul_assoc]
      exact ⟨hl.1.const_mul c, True.intro⟩
  · simp [Schur]
  · intro l k hl hk
    simp only [Schur, LinearMap.add_apply, add_mul, mul_add, integral_add hl.1 hk.1,
      hl.2, hk.2]
    exact ⟨hl.1.add hk.1, True.intro⟩
  · intro c l hl
    simp only [Schur, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc c, integral_const_mul, hl.2]
    exact ⟨hl.1.const_mul c, mul_left_comm _ _ _⟩

theorem pair_conj_act (u h : D.V) (g : G p) :
    conj (D.pair u (D.ρ g h)) = D.pair h (D.ρ g⁻¹ u) := by
  have ht := D.pair_act h (D.ρ g⁻¹ u) g
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at ht
  rw [pair_conj, ht]

/-- Schur orthogonality for all four vectors in the smooth compact induction. -/
theorem coefficient_orthogonality (hi : D.SelfIntertwining) (f w h u : D.V) :
    (∫ g, D.pair w (D.ρ g f) * conj (D.pair u (D.ρ g h)) ∂G.haar p) =
      D.volume * D.pair h f * D.pair w u := by
  simp_rw [D.pair_conj_act]
  exact (D.schur_pair hi f u w h).2

/-- Formal degree in the smooth model with its invariant positive form.
The orthogonality relation includes absolute integrability. -/
def HasFormalDegree (d : ℝ) : Prop :=
  0 < d ∧ ∀ f w h u : D.V,
    Integrable (fun g => D.pair w (D.ρ g f) * conj (D.pair u (D.ρ g h))) (G.haar p) ∧
    (∫ g, D.pair w (D.ρ g f) * conj (D.pair u (D.ρ g h)) ∂G.haar p) =
      (d : ℂ)⁻¹ * D.pair h f * D.pair w u

theorem formalDegree_index [D.J.FiniteIndex] (hi : D.SelfIntertwining) :
    D.HasFormalDegree D.J.index := by
  refine ⟨by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := D.J)),
    fun f w h u => ⟨?_, ?_⟩⟩
  · simp_rw [D.pair_conj_act]
    exact (D.schur_pair hi f u w h).1
  · rw [D.coefficient_orthogonality hi, D.volume_index, Complex.ofReal_natCast]

end SmoothCharacter

namespace Ordinary

/-- For every extension at m ≥ 2, the irreducible admissible companion
induction has degree 2^(2m−1) with vol(K) = 1. -/
theorem induced_formalDegree (m : ℕ) (hm : 2 ≤ m) (χ : Extension m) :
    (datum m χ).HasFormalDegree ((2 : ℝ) ^ (2 * m - 1)) := by
  have hidx : (datum m χ).J.index = 2 ^ (2 * m - 1) :=
    ellipticTorus_preimage_index m (by omega)
  haveI : (datum m χ).J.FiniteIndex := ⟨by rw [hidx]; positivity⟩
  have hi : (datum m χ).SelfIntertwining :=
    fun _ h => intertwiner_mem hm (noOuterIntertwining m (by omega)) (χ := χ) (θ := χ) h
  have h := (datum m χ).formalDegree_index hi
  rw [hidx, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Ordinary

end PadicPlancherelSL2.SLZ
