/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PadicPlancherelSL2.Plancherel.ContinuousInversion
import PadicPlancherelSL2.Representation.SteinbergDiscrete
import PadicPlancherelSL2.Representation.SteinbergL2Proof
import Mathlib.GroupTheory.DoubleCoset

/-!
# Principal series at all conductors and the remaining inversion problem

The companion distribution accounts for only part of the discrete spectrum.
Keep the other atoms separate from the three angular regimes. All transports
to the project's power-set measurable space require explicit measurability.
-/

noncomputable section

namespace PadicPlancherelSL2.G

open MeasureTheory SmoothRep PrincipalSeries SLZ.Ordinary
open scoped ENNReal

namespace FullSeries

private abbrev U (n : ℕ) := (SLZ.congruence 2 n).map (SLZ.toG 2)
private abbrev X (n : ℕ) := DoubleCoset.Quotient (B 2 : Set (G 2)) (U n)
private abbrev proj (n : ℕ) := DoubleCoset.mk (B 2) (U n)

private theorem normal_level {n : ℕ} {k u : G 2} (hk : k ∈ K 2) (hu : u ∈ U n) :
    k * u * k⁻¹ ∈ U n := by
  obtain ⟨a, rfl⟩ := hk
  obtain ⟨b, hb, rfl⟩ := hu
  exact ⟨_, ((SLZ.reduceMod 2 n).normal_ker).conj_mem b hb a, by simp⟩

private theorem exists_rep (n : ℕ) (x : X n) :
    ∃ k : G 2, k ∈ K 2 ∧ proj n k = x := by
  obtain ⟨b, hb, k, hk, he⟩ := iwasawa 2 x.out
  refine ⟨k, hk, Eq.trans ?_ (Quotient.out_eq x)⟩
  exact (DoubleCoset.eq _ _ k x.out).mpr ⟨b, hb, 1, (U n).one_mem, by rw [mul_one, he]⟩

private abbrev V (μ : B 2 →* ℂ) (n : ℕ) := fixedSubmodule 2 (borelInduction 2 μ) n

private def valAt {μ : B 2 →* ℂ} {n : ℕ} (v : V μ n) : G 2 → ℂ :=
  (v.val : borelInductionSpace 2 μ).val

private theorem value {μ : B 2 →* ℂ} {n : ℕ} (v : V μ n)
    (a : B 2) (k u : G 2) (hu : u ∈ U n) :
    valAt v (a.val * k * u) = μ a * valAt v k := by
  have hr : valAt v (a.val * k * u) = valAt v (a.val * k) :=
    congrArg (fun w : borelInductionSpace 2 μ => w.val (a.val * k)) (v.property u hu)
  exact hr.trans ((v.val : borelInductionSpace 2 μ).property.2 a k)

/-- Evaluation on integral representatives is bijective when the inducing
factor kills the stabilizer. Normality in K makes the test uniform. -/
private theorem model (μ : B 2 →* ℂ) (n : ℕ)
    (h : ∀ a : B 2, a.val ∈ U n → μ a = 1) :
    Nonempty (V μ n ≃ₗ[ℂ] (X n → ℂ)) := by
  choose r hr hq using exists_rep n
  have dec (g : G 2) : ∃ a : B 2, ∃ u ∈ U n, g = a.val * r (proj n g) * u := by
    obtain ⟨a, ha, u, hu, he⟩ := (DoubleCoset.eq _ _ _ _).mp (hq (proj n g))
    exact ⟨⟨a, ha⟩, u, hu, he⟩
  choose a u hu he using dec
  let E : V μ n →ₗ[ℂ] (X n → ℂ) :=
    { toFun := fun v x => valAt v (r x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective E ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero E).mpr
    intro v hv
    apply Subtype.ext
    change (v.val : borelInductionSpace 2 μ) = 0
    apply Subtype.ext
    funext g
    change valAt v g = 0
    have hz : valAt v (r (proj n g)) = 0 := congrFun hv _
    rw [he g, value v _ _ _ (hu g), hz, mul_zero]
  intro w
  let F (g : G 2) := μ (a g) * w (proj n g)
  have formula (b : B 2) (x : X n) (t : G 2) (ht : t ∈ U n) :
      F (b.val * r x * t) = μ b * w x := by
    let g := b.val * r x * t
    have hg : proj n g = x := by
      rw [← hq x]
      symm
      exact (DoubleCoset.eq _ _ _ _).mpr ⟨_, b.property, t, ht, rfl⟩
    have hd := he g
    rw [hg] at hd
    have ht' : (b⁻¹ * a g).val ∈ U n := by
      have heq : b.val⁻¹ * (a g).val = r x * (t * (u g)⁻¹) * (r x)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← mul_assoc (r x), eq_mul_inv_iff_mul_eq,
          mul_assoc b.val⁻¹, mul_assoc b.val⁻¹, ← hd]
        change b.val⁻¹ * (b.val * r x * t) = _
        rw [mul_assoc, inv_mul_cancel_left]
      rw [Subgroup.coe_mul, Subgroup.coe_inv, heq]
      exact normal_level (hr x) ((U n).mul_mem ht ((U n).inv_mem (hu g)))
    have hm : μ (a g) = μ b := by
      calc
        _ = μ (b * (b⁻¹ * a g)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, h _ ht', mul_one]
    change μ (a g) * w (proj n g) = _
    rw [hm, hg]
  have right (g t : G 2) (ht : t ∈ U n) : F (g * t) = F g := by
    conv_lhs => rw [he g, mul_assoc, formula _ _ _ ((U n).mul_mem (hu g) ht)]
  have hF : F ∈ borelInductionSpace 2 μ := by
    refine ⟨?_, fun b g => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hc : Continuous (fun y : G 2 => x⁻¹ * y) := continuous_const.mul continuous_id
      have ht := hc.tendsto x
      simp only [inv_mul_cancel] at ht
      filter_upwards [ht (SLZ.congruence_mem_nhds 2 n)] with y hy
      simpa using right x (x⁻¹ * y) hy
    · conv_lhs => rw [he g, ← mul_assoc, ← mul_assoc]
      change F ((b * a g).val * _ * _) = _
      rw [formula _ _ _ (hu g), map_mul, mul_assoc]
  let v : borelInductionSpace 2 μ := ⟨F, hF⟩
  have hv : v ∈ V μ n := fun t ht => Subtype.ext (funext fun g => right g t ht)
  refine ⟨⟨v, hv⟩, ?_⟩
  funext x
  change F (r x) = w x
  simpa using formula 1 x 1 (U n).one_mem

/-- Number of points of the finite projective line (one at level zero). -/
def lineSize (n : ℕ) := if n = 0 then 1 else 3 * 2 ^ (n - 1)

private theorem unramified_model (n : ℕ) :
    Nonempty (V (inducingChar 2 (unramifiedChar 0)) n ≃ₗ[ℂ] (X n → ℂ)) :=
  model _ n fun b hb => inducingChar_eq_one_of_mem_K (unramifiedChar_isUnramified 0) b
    (by obtain ⟨k, _, hk⟩ := hb; exact ⟨k, hk⟩)

private theorem rank_of_trivial (μ : B 2 →* ℂ) (n : ℕ)
    (h : ∀ a : B 2, a.val ∈ U n → μ a = 1) :
    Module.finrank ℂ (V μ n) = lineSize n := by
  obtain ⟨e⟩ := model μ n h
  obtain ⟨d⟩ := unramified_model n
  exact ((e.trans d.symm).trans (compactEquiv (unramifiedChar_isUnramified 0) n)).finrank_eq.trans
    (finrank_compactModel_two n)

private theorem rank_of_nontrivial (μ : B 2 →* ℂ) (n : ℕ)
    (h : ¬ ∀ a : B 2, a.val ∈ U n → μ a = 1) :
    Module.finrank ℂ (V μ n) = 0 := by
  push Not at h
  obtain ⟨a, ha, hne⟩ := h
  have hz (v : V μ n) : v = 0 := by
    apply Subtype.ext
    change (v.val : borelInductionSpace 2 μ) = 0
    apply Subtype.ext
    funext g
    change valAt v g = 0
    obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa 2 g
    have hr := value v 1 k _ (normal_level ((K 2).inv_mem hk) ha)
    have hl := value v a k 1 (U n).one_mem
    simp only [Subgroup.coe_one, one_mul, inv_inv, ← mul_assoc, mul_inv_cancel, map_one] at hr
    rw [mul_one, hr] at hl
    have hv : valAt v k = 0 := (mul_eq_zero.mp (show (μ a - 1) * valAt v k = 0 by
      rw [sub_mul, one_mul, ← hl, sub_self])).resolve_left (sub_ne_zero.mpr hne)
    simpa only [mul_one, hv, mul_zero] using value v ⟨b, hb⟩ k 1 (U n).one_mem
  letI : Subsingleton (V μ n) := ⟨fun v w => (hz v).trans (hz w).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- Steinberg, using the project's admissible quotient model. -/
def stPoint : temperedDual 2 :=
  Quotient.mk (temperedSetoid 2)
    ⟨steinberg 2,
      isTemperedCoeff_of_isDiscreteSeries _ (steinberg_isDiscreteSeries_of_L2 2 (steinberg_L2 2)),
      steinberg_admissible 2⟩

/-- Averaging lifts fixed classes through the Steinberg quotient.
The kernel on fixed vectors consists of exactly the constants. -/
theorem steinberg_levelUnit (n : ℕ) :
    temperedCharacter 2 stPoint (levelUnit 2 n) + 1 = (lineSize n : ℂ) := by
  let I := borelInduction 2 1
  let q : I.V →ₗ[ℂ] (steinberg 2).V := (steinbergConstants 2).mkQ
  let L := q.comp (V 1 n).subtype
  have hr : LinearMap.range L = fixedSubmodule 2 (steinberg 2) n := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩ g hg
      exact congrArg q (v.property g hg)
    · rw [← heckeAction_levelUnit_range]
      rintro _ ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants 2) v
      have hu : heckeAction 2 I (levelUnit 2 n) u ∈ fixedSubmodule 2 I n := by
        rw [← heckeAction_levelUnit_range]
        exact ⟨_, rfl⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      change q (heckeAction 2 I (levelUnit 2 n) u) = _
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro l
      rw [map_sub, ← LinearMap.comp_apply, heckeAction_pair, heckeAction_pair]
      exact sub_self _
  let E : LinearMap.ker L →ₗ[ℂ] ℂ :=
    { toFun := fun v => valAt v.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : Function.Bijective E := by
    constructor
    · apply (injective_iff_map_eq_zero E).mpr
      intro v hv
      have hc : v.val.val ∈ steinbergConstants 2 :=
        (Submodule.Quotient.mk_eq_zero _).mp v.property
      apply Subtype.ext
      apply Subtype.ext
      change (v.val.val : borelInductionSpace 2 1) = 0
      exact Subtype.ext (funext fun x => (hc x 1).trans hv)
    · intro c
      let w : borelInductionSpace 2 1 := ⟨fun _ => c, IsLocallyConstant.const c, by simp⟩
      let v : V 1 n := ⟨w, fun _ _ => rfl⟩
      have hv : v ∈ LinearMap.ker L :=
        (Submodule.Quotient.mk_eq_zero (steinbergConstants 2)).mpr (show w ∈ _ from
          fun _ _ => rfl)
      exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨e⟩ := model 1 n (fun _ _ => rfl)
  obtain ⟨d⟩ := unramified_model n
  haveI : FiniteDimensional ℂ (V (inducingChar 2 (unramifiedChar 0)) n) :=
    principalSeries_admissible 2 _ n
  haveI : FiniteDimensional ℂ (V 1 n) := (d.trans e.symm).finiteDimensional
  have he := L.finrank_range_add_finrank_ker
  rw [hr, (LinearEquiv.ofBijective E hk).finrank_eq, Module.finrank_self,
    rank_of_trivial 1 n (fun _ _ => rfl)] at he
  change distributionCharacter 2 (steinberg 2) (steinberg_admissible 2) _ + 1 = _
  rw [distributionCharacter_levelUnit]
  exact_mod_cast he

/-- Conductor dividing 2^n, tested on the diagonal of B ∩ K_n. -/
def AtLevel (ω : UnitaryChar 2) (n : ℕ) : Prop :=
  ∀ b : B 2, b.val ∈ (SLZ.congruence 2 n).map (SLZ.toG 2) → ω (borelUnit 2 b) = 1

/-- Twist the normalized extension of a unit character by the valuation phase. -/
def twist (ω : UnitaryChar 2) (θ : ℝ) : temperedDual 2 :=
  principalSeriesTempered (ω * unramifiedChar θ)

open Classical in
/-- In particular the dimension has no angular dependence, even in regime C. -/
theorem twist_levelUnit (ω : UnitaryChar 2) (θ : ℝ) (n : ℕ) :
    temperedCharacter 2 (twist ω θ) (levelUnit 2 n) =
      if AtLevel ω n then (lineSize n : ℂ) else 0 := by
  let μ := inducingChar 2 (ω * unramifiedChar θ)
  have hμ (b : B 2) (hb : b.val ∈ U n) : μ b = (ω (borelUnit 2 b) : ℂ) := by
    obtain ⟨k, _, hk⟩ := hb
    have h := inducingChar_eq_one_of_mem_K (unramifiedChar_isUnramified θ) b ⟨k, hk⟩
    change (ω (borelUnit 2 b) * unramifiedChar θ (borelUnit 2 b) : Circle).val *
      (Real.sqrt (modularCharacter 2 b) : ℂ) = _
    rw [Circle.coe_mul, mul_assoc, show (unramifiedChar θ (borelUnit 2 b) : ℂ) *
      (Real.sqrt (modularCharacter 2 b) : ℂ) = 1 from h, mul_one]
  rw [show temperedCharacter 2 (twist ω θ) (levelUnit 2 n) =
    (Module.finrank ℂ (V μ n) : ℂ) from principalSeries_character_levelUnit _ _]
  split
  · rename_i h
    rw [rank_of_trivial μ n (fun b hb => by rw [hμ b hb, h b hb, Circle.coe_one])]
  · rename_i h
    rw [rank_of_nontrivial μ n (fun he => h (fun b hb =>
      Subtype.ext ((hμ b hb).symm.trans (he b hb)))), Nat.cast_zero]

/-- Extensions of finite-order unit characters with the uniformizer value fixed. -/
abbrev UnitType := {ω : UnitaryChar 2 // ω (Units.mk0 2 (by norm_num)) = 1 ∧ IsOfFinOrder ω}

/-- Nonquadratic on the compact torus. -/
abbrev Nonquadratic := {ω : UnitType // ∃ b : B 2, b.val ∈ K 2 ∧
  (ω.val (borelUnit 2 b)) ^ 2 ≠ 1}

/-- Identify exactly a character and its inverse. -/
def inversion : Setoid Nonquadratic where
  r a b := a.val.val = b.val.val ∨ a.val.val = b.val.val⁻¹
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro a b (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, inv_inv])
    trans := by
      rintro a b c (h | h) (k | k) <;> simp [h, k]
  }

abbrev InversionClass := Quotient inversion

/-- A choice of orientation of each full circle. -/
def representative (i : InversionClass) : UnitaryChar 2 := i.out.val.val

/-- Input specifying an actual quadratic character by conductor exponent and parity. -/
structure Quadratic (d : ℕ) (sign : Circle) where
  char : UnitType
  square : char.val ^ 2 = 1
  parity : char.val (-1) = sign
  conductor : ∀ n, AtLevel char.val n ↔ d ≤ n

/-- Uncomputed character data and positive density constants. -/
structure Parameters where
  negFour : Quadratic 2 (-1)
  eight : Quadratic 3 1
  negEight : Quadratic 3 (-1)
  cNegFour : {c : ℝ // 0 < c}
  cEight : {c : ℝ // 0 < c}
  cNegEight : {c : ℝ // 0 < c}
  cFlat : InversionClass → {c : ℝ // 0 < c}

open Matrix in
/-- The unit group modulo eight has exponent two. Thus no nonquadratic
component occurs in any of the first four tests (levels zero through three). -/
theorem flat_excluded (i : InversionClass) {n : ℕ} (hn : n ≤ 3) :
    ¬ AtLevel (representative i) n := by
  intro h
  obtain ⟨b, ⟨k, hk⟩, hne⟩ := i.out.property
  have hz : k.val 1 0 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    change (SLZ.toG 2 k).val 1 0 = 0
    rw [hk]
    exact b.property
  have hd : k.val 0 0 * k.val 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hz, mul_zero, sub_zero] using k.property
  let a : SLZ 2 := ⟨!![k.val 0 0 ^ 2, 0; 0, k.val 1 1 ^ 2], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← mul_pow, hd, one_pow]⟩
  have ha : a ∈ SLZ.congruence 2 3 := by
    have hs : ∀ x y : ZMod (2 ^ 3), x * y = 1 → x ^ 2 = 1 ∧ y ^ 2 = 1 := by decide
    have hm := congrArg (PadicInt.toZModPow 3) hd
    rw [map_mul, map_one] at hm
    obtain ⟨h₁, h₂⟩ := hs _ _ hm
    rw [SLZ.congruence, MonoidHom.mem_ker, SLZ.reduceMod_eq_one_iff]
    intro r s
    fin_cases r <;> fin_cases s <;> simp [a, h₁, h₂]
  let t : B 2 := ⟨SLZ.toG 2 a, PadicInt.coe_zero⟩
  have ht : borelUnit 2 t = borelUnit 2 b ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change ((k.val 0 0 ^ 2 : ℤ_[2]) : ℚ_[2]) = b.val.val 0 0 ^ 2
    rw [← hk, PadicInt.coe_pow]
    rfl
  have he := h t ⟨a, SLZ.congruence_antitone 2 hn ha, rfl⟩
  rw [ht, map_pow] at he
  exact hne he

/-- The regime-B factor c/3 rescales the mass-one regime-A measure. -/
def quadraticLaw (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (c / 3) • continuousParamMeasure plancherelDensity

/-- One full circle per inversion class with the paper's 4π denominator. -/
def flatLaw (c : ℝ) : Measure ℝ :=
  ENNReal.ofReal (c / (4 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi))

theorem quadraticLaw_mass (c : ℝ) :
    quadraticLaw c Set.univ = ENNReal.ofReal (c / 3) := by
  simp [quadraticLaw, continuousParamMeasure_plancherelDensity_univ]

theorem flatLaw_mass {c : ℝ} (hc : 0 < c) :
    flatLaw c Set.univ = ENNReal.ofReal (c / 2) := by
  have hp := Real.pi_pos
  rw [flatLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  norm_num

variable (P : Parameters)

/-- Parameters and measures for the three quadratic summands and the orbit sum. -/
def quadraticPart {d : ℕ} {s : Circle} (ω : Quadratic d s) (c : ℝ) :
    Measure (temperedDual 2) := (quadraticLaw c).map (twist ω.char.val)

def flatPart (i : InversionClass) : Measure (temperedDual 2) :=
  (flatLaw (P.cFlat i).val).map (twist (representative i))

/-- A + B + C. The remaining discrete series are added separately. -/
def fullContinuousMeasure : Measure (temperedDual 2) :=
  continuousTemperedMeasure psParam +
    quadraticPart P.negFour P.cNegFour.val +
    quadraticPart P.eight P.cEight.val +
    quadraticPart P.negEight P.cNegEight.val +
    Measure.sum (flatPart P)

/-- Explicitly required for transport to the current power-set σ-algebra. -/
structure Transport : Prop where
  unr : AEMeasurable psParam (continuousParamMeasure plancherelDensity)
  negFour : AEMeasurable (twist P.negFour.char.val) (quadraticLaw P.cNegFour.val)
  eight : AEMeasurable (twist P.eight.char.val) (quadraticLaw P.cEight.val)
  negEight : AEMeasurable (twist P.negEight.char.val) (quadraticLaw P.cNegEight.val)
  flat : ∀ i, AEMeasurable (twist (representative i)) (flatLaw (P.cFlat i).val)

abbrev traceAt (f : HeckeAlgebra 2) (π : temperedDual 2) := temperedCharacter 2 π f

/-- Angular side of the formula, prior to any pushforward. -/
def angles (f : HeckeAlgebra 2) : ℂ :=
  angularDistribution f +
    (∫ θ, traceAt f (twist P.negFour.char.val θ) ∂quadraticLaw P.cNegFour.val) +
    (∫ θ, traceAt f (twist P.eight.char.val θ) ∂quadraticLaw P.cEight.val) +
    (∫ θ, traceAt f (twist P.negEight.char.val θ) ∂quadraticLaw P.cNegEight.val) +
    ∑' i, ∫ θ, traceAt f (twist (representative i) θ) ∂flatLaw (P.cFlat i).val

theorem integral_fullContinuousMeasure (hm : Transport P) (f : HeckeAlgebra 2)
    (hi : Integrable (traceAt f) (fullContinuousMeasure P)) :
    (∫ π, temperedCharacter 2 π f ∂fullContinuousMeasure P) = angles P f := by
  have h (f : HeckeAlgebra 2) : Measurable (traceAt f) :=
    fun _ _ => MeasurableSpace.measurableSet_top
  have hf {μ : Measure (temperedDual 2)} : AEStronglyMeasurable (traceAt f) μ :=
    (h f).aestronglyMeasurable
  unfold fullContinuousMeasure at hi ⊢
  obtain ⟨hB, hC⟩ := integrable_add_measure.mp hi
  obtain ⟨h₂, hn⟩ := integrable_add_measure.mp hB
  obtain ⟨h₁, he⟩ := integrable_add_measure.mp h₂
  obtain ⟨ha, hd⟩ := integrable_add_measure.mp h₁
  change (∫ π, traceAt f π ∂_) = _
  rw [integral_add_measure hB hC, integral_add_measure h₂ hn, integral_add_measure h₁ he,
    integral_add_measure ha hd, integral_sum_measure hC]
  unfold continuousTemperedMeasure quadraticPart flatPart angles
  rw [integral_map hm.unr hf, integral_map hm.negFour hf, integral_map hm.eight hf,
    integral_map hm.negEight hf]
  exact congrArg (_ + ·) (tsum_congr fun i => integral_map (hm.flat i) hf)

open Classical in
/-- Mass of the regime-C components visible at a given level, in complex scalars. -/
def visibleFlat (n : ℕ) : ℂ :=
  ∑' i, if AtLevel (representative i) n then ((P.cFlat i).val : ℂ) / 2 else 0

theorem visibleFlat_small {n : ℕ} (hn : n ≤ 3) : visibleFlat P n = 0 := by
  simp [visibleFlat, fun i => flat_excluded i hn]

/-- The angular evaluation uses the parameter laws alone. -/
theorem angles_levelUnit (n : ℕ) :
    angles P (levelUnit 2 n) = (lineSize n : ℂ) *
      (1 + (if 2 ≤ n then (P.cNegFour.val : ℂ) / 3 else 0) +
        (if 3 ≤ n then (P.cEight.val : ℂ) / 3 else 0) +
        (if 3 ≤ n then (P.cNegEight.val : ℂ) / 3 else 0) + visibleFlat P n) := by
  classical
  have hb {d : ℕ} {s : Circle} (ω : Quadratic d s) (c : {r : ℝ // 0 < r}) :
      (∫ θ, traceAt (levelUnit 2 n) (twist ω.char.val θ) ∂quadraticLaw c.val) =
        (lineSize n : ℂ) * (if d ≤ n then (c.val : ℂ) / 3 else 0) := by
    have hc := c.property
    simp only [traceAt, twist_levelUnit, ω.conductor, integral_const, measureReal_def,
      quadraticLaw_mass, ENNReal.toReal_ofReal (show 0 ≤ c.val / 3 by positivity),
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
    split <;> ring
  have hc (i : InversionClass) :
      (∫ θ, traceAt (levelUnit 2 n) (twist (representative i) θ) ∂flatLaw (P.cFlat i).val) =
        (lineSize n : ℂ) * (if AtLevel (representative i) n then
          ((P.cFlat i).val : ℂ) / 2 else 0) := by
    have hp := (P.cFlat i).property
    simp only [traceAt, twist_levelUnit, integral_const, measureReal_def,
      flatLaw_mass hp, ENNReal.toReal_ofReal (show 0 ≤ (P.cFlat i).val / 2 by positivity),
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
    split <;> ring
  unfold angles visibleFlat
  rw [angularDistribution_levelUnit, hb P.negFour P.cNegFour, hb P.eight P.cEight,
    hb P.negEight P.cNegEight, tsum_congr hc, tsum_mul_left]
  simp only [lineSize, mul_add, mul_one]

/-- Indices for the additional atoms. The tail indexes the remaining ordinary
series after removing the already counted companions. -/
inductive Extra (ι : Type)
  | sgn
  | twin
  | piOne (j : Fin 4)
  | piTwo (j : Fin 2)
  | excThree
  | excFive
  | excSeven (j : Fin 2)
  | ordinary (j : ι)

variable {ι : Type}

/-- Supplied discrete-series representatives. Identifying the packets,
checking multiplicities and proving the proposed degrees remain external. -/
structure Atoms (ι : Type) where
  rep : Extra ι → TemperedRep 2
  discrete : ∀ j, SmoothRep.IsDiscreteSeries 2 (rep j).val
  degree : ι → {d : ℝ // 0 < d}

variable (D : Atoms ι)

def point (j : Extra ι) : temperedDual 2 := Quotient.mk (temperedSetoid 2) (D.rep j)

def weight : Extra ι → ℝ
  | .sgn | .twin | .piTwo _ => 1
  | .piOne _ => 3 / 4
  | .excThree => 3
  | .excFive => 6
  | .excSeven _ => 12
  | .ordinary j => (D.degree j).val

theorem weight_pos (j : Extra ι) : 0 < weight D j := by
  cases j <;> norm_num [weight]
  exact (D.degree _).property

def extraMeasure : Measure (temperedDual 2) :=
  Measure.sum fun j => ENNReal.ofReal (weight D j) • Measure.dirac (point D j)

/-- Weighted discrete series. In the coset criterion, integrability guarantees
summability of this sum and the angular sum (see `summable_series`). -/
def extraTrace (f : HeckeAlgebra 2) : ℂ :=
  ∑' j, (weight D j : ℂ) * temperedCharacter 2 (point D j) f

theorem integral_extraMeasure (f : HeckeAlgebra 2) (hi : Integrable (traceAt f) (extraMeasure D)) :
    (∫ π, traceAt f π ∂extraMeasure D) = extraTrace D f := by
  unfold extraMeasure at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun j => ?_
  rw [integral_smul_measure, integral_dirac, Complex.real_smul,
    ENNReal.toReal_ofReal (weight_pos D j).le]

/-- Everything beyond the companion part, including the missing discrete series. -/
def remainderMeasure : Measure (temperedDual 2) :=
  Measure.dirac stPoint + extraMeasure D + fullContinuousMeasure P

/-- The two infinite series in the angular formulation really converge
on integrable tests. No enumeration of the inversion classes is needed. -/
theorem summable_series (hm : Transport P) (f : HeckeAlgebra 2)
    (hi : Integrable (traceAt f) (remainderMeasure P D)) :
    Summable (fun j => (weight D j : ℂ) * temperedCharacter 2 (point D j) f) ∧
    Summable (fun i => ∫ θ, traceAt f (twist (representative i) θ) ∂flatLaw (P.cFlat i).val) := by
  obtain ⟨hd, hc⟩ := integrable_add_measure.mp hi
  have he := (integrable_add_measure.mp hd).2
  have hf := (integrable_add_measure.mp hc).2
  constructor
  · refine (hasSum_integral_measure he).summable.congr fun j => ?_
    rw [integral_smul_measure, integral_dirac, Complex.real_smul,
      ENNReal.toReal_ofReal (weight_pos D j).le]
  · refine (hasSum_integral_measure hf).summable.congr fun i => ?_
    have ht : Measurable (traceAt f) := fun _ _ => MeasurableSpace.measurableSet_top
    exact integral_map (hm.flat i) ht.aestronglyMeasurable

/-- The full formula written on a single Hecke test. -/
def Balance (f : HeckeAlgebra 2) : Prop :=
  temperedCharacter 2 stPoint f + extraTrace D f + angles P f =
    evalOne 2 f - companionDistribution f

/-- Integrability is an independent requirement on every translate. -/
def CosetIntegrable : Prop :=
  ∀ n g, Integrable (traceAt (leftTranslateTest 2 g (levelUnit 2 n))) (remainderMeasure P D)

/-- The residual inversion problem on translates, including the discrete corrections. -/
def CosetInversion : Prop :=
  ∀ n g, Balance P D (leftTranslateTest 2 g (levelUnit 2 n))

theorem continuousPlancherelIdentity_iff_fullCosets (hm : Transport P) :
    ContinuousPlancherelIdentity (remainderMeasure P D) ↔
      CosetIntegrable P D ∧ CosetInversion P D := by
  have eq (f : HeckeAlgebra 2) (hi : Integrable (traceAt f) (remainderMeasure P D)) :
      (∫ π, traceAt f π ∂remainderMeasure P D) =
        temperedCharacter 2 stPoint f + extraTrace D f + angles P f := by
    unfold remainderMeasure at hi ⊢
    obtain ⟨hd, hc⟩ := integrable_add_measure.mp hi
    obtain ⟨hs, he⟩ := integrable_add_measure.mp hd
    rw [integral_add_measure hd hc, integral_add_measure hs he, integral_dirac,
      integral_extraMeasure D f he, ← integral_fullContinuousMeasure P hm f hc]
  rw [continuousPlancherelIdentity_iff_inversionOnCosets]
  constructor
  · intro h
    refine ⟨fun n g => (h n g).1, fun n g => ?_⟩
    exact (eq _ (h n g).1).symm.trans (h n g).2
  · rintro ⟨hi, hv⟩ n g
    exact ⟨hi n g, (eq _ (hi n g)).trans (hv n g)⟩

/-- Conditional capstone for the actual sum with the companion measure. -/
theorem plancherelFormula_of_fullCosets (hm : Transport P)
    (hi : CosetIntegrable P D) (hv : CosetInversion P D) : PlancherelFormula 2 :=
  plancherelFormula_of_continuousPlancherelIdentity
    ((continuousPlancherelIdentity_iff_fullCosets P D hm).mpr ⟨hi, hv⟩)

/-- With the companions restored this is equivalent to the project's full
identity. Nonzero evaluation forces integrability, even though Lean totalizes
the Bochner integral. -/
theorem isPlancherelMeasure_iff_fullCosets (hm : Transport P) :
    IsPlancherelMeasure 2 (plancherelMeasure (remainderMeasure P D)) ↔
      CosetIntegrable P D ∧ CosetInversion P D := by
  rw [← continuousPlancherelIdentity_iff_fullCosets P D hm]
  let μ := plancherelMeasure (remainderMeasure P D)
  constructor
  · intro h f
    have nz (v : HeckeAlgebra 2) (hv : evalOne 2 v ≠ 0) : Integrable (traceAt v) μ :=
      Integrable.of_integral_ne_zero ((h v).symm.trans_ne hv)
    have hi : Integrable (traceAt f) μ := by
      by_cases hf : evalOne 2 f = 0
      · let u := levelUnit 2 0
        have hu : evalOne 2 u = 1 := evalOne_levelUnit_zero 2
        have hfu := nz (f + u) (by rw [map_add, hf, hu]; norm_num)
        simpa only [traceAt, Pi.sub_def, map_add, add_sub_cancel_right] using
          hfu.sub (nz u (by rw [hu]; norm_num))
      exact nz f hf
    obtain ⟨hd, hr⟩ := integrable_add_measure.mp hi
    have he := h f
    unfold plancherelMeasure at he
    rw [integral_add_measure hd hr] at he
    unfold traceAt at he
    rw [integral_discretePlancherelMeasure_eq_companionDistribution] at he
    rw [he, add_sub_cancel_left]
  · intro h
    refine (isPlancherelMeasure_add_iff 2
      integrable_temperedCharacter_discretePlancherelMeasure h.integrable).mpr fun f => ?_
    rw [integral_discretePlancherelMeasure_eq_companionDistribution, h f, add_sub_cancel]

/-- The three continuous regimes still leave a deficit of three at K₁. -/
theorem angles_K1 : angles P (levelUnit 2 1) = 3 := by
  norm_num [angles_levelUnit, lineSize, visibleFlat_small P (show 1 ≤ 3 by decide)]

theorem steinberg_K1 : temperedCharacter 2 stPoint (levelUnit 2 1) = 2 := by
  have h := steinberg_levelUnit 1
  norm_num [lineSize] at h
  linear_combination h

/-- One unit remains after including Steinberg. -/
theorem balance_K1_iff :
    Balance P D (levelUnit 2 1) ↔ extraTrace D (levelUnit 2 1) = 1 := by
  obtain ⟨_, hc, he⟩ := angularInversion_levelUnit_one_obstruction
  rw [Balance, angles_K1, steinberg_K1, hc, he]
  constructor <;> intro h <;> linear_combination h

/-- The precise missing discrete fixed-vector calculation. -/
def SignCensus : Prop :=
  temperedCharacter 2 (point D .sgn) (levelUnit 2 1) = 1 ∧
  ∀ j, j ≠ .sgn → temperedCharacter 2 (point D j) (levelUnit 2 1) = 0

/-- The single sign atom completes 3 + 2 + 1 = 6 under the stated census. -/
theorem balance_K1_of_sign (h : SignCensus D) : Balance P D (levelUnit 2 1) := by
  rw [balance_K1_iff, extraTrace, tsum_eq_single Extra.sgn]
  · rw [h.1, weight, Complex.ofReal_one, mul_one]
  · intro j hj
    rw [h.2 j hj, mul_zero]

/-- The analogous level-two constraint before a central-character split. -/
theorem balance_K2_iff :
    Balance P D (levelUnit 2 2) ↔
      extraTrace D (levelUnit 2 2) + 2 * (P.cNegFour.val : ℂ) = 37 := by
  have hs := steinberg_levelUnit 2
  norm_num [Balance, angles_levelUnit, lineSize, visibleFlat_small P (show 2 ≤ 3 by decide),
    evalOne_levelUnit 2 2 (by decide), companionDistribution_levelUnit,
    show Finset.Icc 2 (1 : ℕ) = ∅ by decide] at hs ⊢
  constructor
  · intro h
    linear_combination h - hs
  · intro h
    linear_combination h + hs

/-- Sum of the regime-B density constants, before division by three. -/
def quadraticTotal : ℂ := P.cNegFour.val + P.cEight.val + P.cNegEight.val

/-- K₃ has index 384. Regime A and Steinberg use 12 + 11. -/
theorem balance_K3_iff :
    Balance P D (levelUnit 2 3) ↔
      extraTrace D (levelUnit 2 3) + 4 * quadraticTotal P = 361 := by
  have hs := steinberg_levelUnit 3
  norm_num [Balance, angles_levelUnit, lineSize, visibleFlat_small P (show 3 ≤ 3 by decide),
    evalOne_levelUnit 2 3 (by decide), companionDistribution_small.1, quadraticTotal] at hs ⊢
  constructor
  · intro h
    linear_combination h - hs
  · intro h
    linear_combination h + hs

/-- K₄ has index 3072. The companions use 384, A uses 24 and Steinberg 23.
Only the visible nonquadratic classes enter the flat term. -/
theorem balance_K4_iff :
    Balance P D (levelUnit 2 4) ↔
      extraTrace D (levelUnit 2 4) + 8 * quadraticTotal P + 24 * visibleFlat P 4 = 2641 := by
  have hs := steinberg_levelUnit 4
  norm_num [Balance, angles_levelUnit, lineSize, evalOne_levelUnit 2 4 (by decide),
    companionDistribution_small.2.1, quadraticTotal] at hs ⊢
  constructor
  · intro h
    linear_combination h - hs
  · intro h
    linear_combination h + hs

/-- Necessary consistency check independent of all three quadratic constants.
Eliminating their sum between K₃ and K₄ leaves just the extra atoms and
the flat components of conductor sixteen. -/
theorem K4_check (hm : Transport P)
    (h : IsPlancherelMeasure 2 (plancherelMeasure (remainderMeasure P D))) :
    extraTrace D (levelUnit 2 4) + 24 * visibleFlat P 4 =
      1919 + 2 * extraTrace D (levelUnit 2 3) := by
  have hv := ((isPlancherelMeasure_iff_fullCosets P D hm).mp h).2
  have hu (n : ℕ) : Balance P D (levelUnit 2 n) := by
    have he : leftTranslateTest 2 1 (levelUnit 2 n) = levelUnit 2 n :=
      Subtype.ext (funext fun x => by simp [leftTranslateTest])
    exact he ▸ hv n 1
  have h₃ := (balance_K3_iff P D).mp (hu 3)
  have h₄ := (balance_K4_iff P D).mp (hu 4)
  linear_combination h₄ - 2 * h₃

/-- Arithmetic only. The paper's provisional even and odd entries are inputs
to these equations, with no assertion that either census holds. -/
theorem paper_K3_budgets (μ₄ μ₈ μNegEight Eplus Eminus twinDim : ℝ) :
    (192 = 12 + 11 + 12 * μ₈ + 10 + 15 + Eplus ↔ 12 * μ₈ + Eplus = 144) ∧
    (192 = 12 * μ₄ + 12 * μNegEight + 36 + 15 / 4 + (2 * 2 + 2 * twinDim) + 144 + Eminus ↔
      12 * μ₄ + 12 * μNegEight + Eminus + 2 * twinDim = 17 / 4) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- Adding B and C without correcting the discrete spectrum still fails.
This statement does not assume transport. A failed pushforward has zero
integral and no ramified twist can contribute at level one. -/
theorem not_continuousPlancherelIdentity_fullContinuousMeasure :
    ¬ ContinuousPlancherelIdentity (fullContinuousMeasure P) := by
  intro h
  let f := levelUnit 2 1
  have hz (ω : UnitaryChar 2) (μ : Measure ℝ) (hω : ¬ AtLevel ω 1) :
      (∫ π, traceAt f π ∂μ.map (twist ω)) = 0 := by
    by_cases hm : AEMeasurable (twist ω) μ
    · have hc : Measurable (traceAt f) := fun _ _ => MeasurableSpace.measurableSet_top
      rw [integral_map hm hc.aestronglyMeasurable]
      simp [f, traceAt, twist_levelUnit, hω]
    · rw [Measure.map_of_not_aemeasurable hm, integral_zero_measure]
  have hi : Integrable (traceAt f) (fullContinuousMeasure P) := h.integrable f
  have he : (∫ π, traceAt f π ∂fullContinuousMeasure P) = 6 := by
    obtain ⟨_, hc, hev⟩ := angularInversion_levelUnit_one_obstruction
    exact (h f).trans (by unfold f; rw [hev, hc, sub_zero])
  unfold fullContinuousMeasure at hi he
  obtain ⟨hB, hC⟩ := integrable_add_measure.mp hi
  obtain ⟨h₂, hn⟩ := integrable_add_measure.mp hB
  obtain ⟨h₁, he'⟩ := integrable_add_measure.mp h₂
  obtain ⟨ha, hd⟩ := integrable_add_measure.mp h₁
  rw [integral_add_measure hB hC, integral_add_measure h₂ hn, integral_add_measure h₁ he',
    integral_add_measure ha hd, integral_sum_measure hC] at he
  have hf (i : InversionClass) : (∫ π, traceAt f π ∂flatPart P i) = 0 :=
    hz _ _ (flat_excluded i (by decide))
  unfold quadraticPart at he
  rw [hz _ _ (mt (P.negFour.conductor 1).mp (by decide)),
    hz _ _ (mt (P.eight.conductor 1).mp (by decide)),
    hz _ _ (mt (P.negEight.conductor 1).mp (by decide))] at he
  simp only [hf, tsum_zero, add_zero] at he
  by_cases hm : AEMeasurable psParam (continuousParamMeasure plancherelDensity)
  · have hu : (∫ π, traceAt f π ∂continuousTemperedMeasure psParam) = 3 :=
      (continuous_character_integral_eq_param f hm).trans
        angularInversion_levelUnit_one_obstruction.1
    norm_num [hu] at he
  · norm_num [continuousTemperedMeasure, Measure.map_of_not_aemeasurable hm] at he

end FullSeries

end PadicPlancherelSL2.G

