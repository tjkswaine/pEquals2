/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PadicPlancherelSL2.Plancherel.ContinuousIdentity
import PadicPlancherelSL2.Plancherel.PrincipalSeriesCharMeasurability
import PadicPlancherelSL2.HarmonicAnalysis.HeckeModuleDictionary

/-!
# Testing angular inversion on congruence cosets

Translates of the level units span the Hecke algebra. This gives a criterion for
the unramified angular integral to represent any prescribed linear distribution.
For evaluation minus the companion distribution the angular test holds on
the level units exactly at level zero. At level one the integral is 3 and
the required remainder is 6. This rules out the specified pushforward.

`ContinuousInversionOnCosets` gives a separate necessary and sufficient
condition for a supplied measure to account for the entire remainder.
Constructing such a measure remains open here.
-/

noncomputable section

namespace PadicPlancherelSL2.G

open MeasureTheory SmoothRep PrincipalSeries SLZ.Ordinary

/-- Left translates of normalized congruence indicators span algebraically.
Only finitely many cosets meet the compact support at a level fixing the test. -/
theorem span_leftTranslateTest_levelUnit (p : ℕ) [Fact p.Prime] :
    Submodule.span ℂ {f : HeckeAlgebra p | ∃ n g,
      f = leftTranslateTest p g (levelUnit p n)} = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro f
  obtain ⟨n, hn⟩ := exists_biinvariant p f
  let U := (SLZ.congruence p n).map (SLZ.toG p)
  let q : G p → G p ⧸ U := QuotientGroup.mk
  have ho : IsOpen (U : Set (G p)) := SLZ.isOpen_map_of_congruence_le p (n := n) le_rfl
  have hc : IsCompact (U : Set (G p)) := SLZ.isCompact_map_of_congruence_le p (n := n) le_rfl
  letI : DiscreteTopology (G p ⧸ U) := QuotientGroup.discreteTopology_iff.mpr ho
  have hs : (q '' tsupport f.val).Finite :=
    ((f.compactSupport p).isCompact.image (show Continuous q from
      QuotientGroup.continuous_mk)).finite_of_discrete
  have hvol : 0 < (haar p).real U :=
    ENNReal.toReal_pos (ho.measure_pos (haar p) ⟨1, U.one_mem⟩).ne' hc.measure_lt_top.ne
  let term (a : G p ⧸ U) :=
    (f.val a.out * ((haar p).real U : ℂ)) • leftTranslateTest p a.out (levelUnit p n)
  have he (a : G p ⧸ U) (x : G p) :
      (term a).val x = if a = q x then f.val x else 0 := by
    have hq : q a.out = a := Quotient.out_eq a
    have hu : a.out⁻¹ * x ∈ U ↔ a = q x := by
      rw [← QuotientGroup.eq, show (a.out : G p ⧸ U) = a from hq]
    change f.val a.out * ((haar p).real U : ℂ) * (levelUnit p n).val (a.out⁻¹ * x) = _
    rw [levelUnit, averagingIdempotent_apply]
    split
    · rename_i h
      have hx := (hn _ (hu.mpr h) a.out).2
      rw [mul_inv_cancel_left] at hx
      rw [Set.indicator_of_mem (hu.mpr h), mul_assoc, mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr hvol.ne'), mul_one, hx]
    · rename_i h
      rw [Set.indicator_of_notMem (mt hu.mp h), mul_zero]
  have hsum : (∑ a ∈ hs.toFinset, term a) = f := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext x
    simp only [Finset.sum_apply, he, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
    split
    · rfl
    · rename_i h
      symm
      by_contra hne
      exact h ⟨x, subset_tsupport _ hne, rfl⟩
  rw [← hsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨n, a.out, rfl⟩)

/-- What a candidate for the entire remainder after subtracting the companions
must supply on each coset. Integrability is included because the totalized
Bochner integral can vanish on a nonintegrable function. -/
def ContinuousInversionOnCosets (μ : Measure (temperedDual 2)) : Prop :=
  ∀ (n : ℕ) (g : G 2),
    let f := leftTranslateTest 2 g (levelUnit 2 n)
    Integrable (fun π => temperedCharacter 2 π f) μ ∧
    (∫ π, temperedCharacter 2 π f ∂μ) = evalOne 2 f - companionDistribution f

/-- Exact criterion for any supplied remainder measure. Both integrability and
the character identity extend from the same spanning tests. -/
theorem continuousPlancherelIdentity_iff_inversionOnCosets (μ : Measure (temperedDual 2)) :
    ContinuousPlancherelIdentity μ ↔ ContinuousInversionOnCosets μ := by
  refine ⟨fun h n g => ⟨h.integrable _, h _⟩, fun h f => ?_⟩
  let D := evalOne 2 - companionDistribution
  have hf : f ∈ Submodule.span ℂ {v : HeckeAlgebra 2 | ∃ n g,
      v = leftTranslateTest 2 g (levelUnit 2 n)} := by
    rw [span_leftTranslateTest_levelUnit]
    exact Submodule.mem_top
  suffices Integrable (fun π => temperedCharacter 2 π f) μ ∧
      (∫ π, temperedCharacter 2 π f ∂μ) = D f from this.2
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, g, rfl⟩ := hx
    exact h n g
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact ⟨hx.1.add hy.1, by rw [integral_add hx.1 hy.1, hx.2, hy.2]⟩
  | smul c x _ hx =>
    simp only [map_smul]
    exact ⟨hx.1.smul c, by rw [integral_smul, hx.2]⟩

/-- Continuity on the compact interval suffices since the parameter measure
is finite and supported there. -/
theorem integrable_temperedCharacter_psParam (f : HeckeAlgebra 2) :
    Integrable (fun θ => temperedCharacter 2 (psParam θ) f)
      (continuousParamMeasure plancherelDensity) := by
  let μ := continuousParamMeasure plancherelDensity
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ Set.univ = 1 from continuousParamMeasure_plancherelDensity_univ]
    exact ENNReal.one_lt_top⟩
  have hs : ∀ᵐ θ ∂μ, θ ∈ Set.Icc 0 Real.pi :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hi := ContinuousOn.integrableOn_compact (μ := μ) (K := Set.Icc 0 Real.pi)
    isCompact_Icc (continuous_temperedCharacter_psParam f).continuousOn
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

/-- The unramified angular character integral as a linear functional. -/
def angularDistribution : HeckeAlgebra 2 →ₗ[ℂ] ℂ where
  toFun f := ∫ θ, temperedCharacter 2 (psParam θ) f ∂continuousParamMeasure plancherelDensity
  map_add' f g := by
    simp only [map_add]
    exact integral_add (integrable_temperedCharacter_psParam f)
      (integrable_temperedCharacter_psParam g)
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    exact integral_smul c _

/-- The angular inversion tests for a prescribed distribution, one per
congruence coset. The choice of distribution matters even on the units. -/
def AngularInversionOnCosets (D : HeckeAlgebra 2 →ₗ[ℂ] ℂ) : Prop :=
  ∀ (n : ℕ) (g : G 2),
    (∫ θ, temperedCharacter 2 (psParam θ) (leftTranslateTest 2 g (levelUnit 2 n))
      ∂continuousParamMeasure plancherelDensity) = D (leftTranslateTest 2 g (levelUnit 2 n))

/-- Exact reduction to the coset tests, with no topological density assumption. -/
theorem angularDistribution_eq_iff (D : HeckeAlgebra 2 →ₗ[ℂ] ℂ) :
    angularDistribution = D ↔ AngularInversionOnCosets D := by
  constructor
  · intro h n g
    exact DFunLike.congr_fun h _
  · intro h
    apply LinearMap.ext_on (span_leftTranslateTest_levelUnit 2)
    rintro _ ⟨n, g, rfl⟩
    exact h n g

/-- The current pushforward uses the full power-set σ-algebra. Its a.e.
measurability hypothesis is separate from character measurability. -/
theorem continuousPlancherelIdentity_iff_cosets
    (hmeas : AEMeasurable psParam (continuousParamMeasure plancherelDensity)) :
    ContinuousPlancherelIdentity (continuousTemperedMeasure psParam) ↔
      AngularInversionOnCosets (evalOne 2 - companionDistribution) := by
  rw [continuousPlancherelIdentity_param_iff hmeas, ← angularDistribution_eq_iff]
  exact ⟨fun h => LinearMap.ext h, fun h f => DFunLike.congr_fun h f⟩

namespace PrincipalSeries

open Matrix

/-- Image of the integral upper triangular subgroup modulo the level. -/
private def reducedBorel (n : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) (ZMod (2 ^ n))) :=
  ((B 2).comap (SLZ.toG 2)).map (SLZ.reduceMod 2 n)

/-- Inversion changes left invariance into constancy on the cosets of
the reduced Borel. Pullback gives all the functions in the compact model. -/
private theorem finrank_compactModel_index (n : ℕ) :
    Module.finrank ℂ (compactModel 2 n) = (reducedBorel n).index := by
  let Q := SLZ 2 ⧸ SLZ.congruence 2 n
  let X := SpecialLinearGroup (Fin 2) (ZMod (2 ^ n)) ⧸ reducedBorel n
  let e := QuotientGroup.quotientKerEquivOfSurjective (SLZ.reduceMod 2 n)
    (SLZ.reduceMod_surjective 2 n)
  let q : Q → X := fun a => QuotientGroup.mk (e a)⁻¹
  have hq : Function.Surjective q :=
    QuotientGroup.mk_surjective.comp (inv_surjective.comp e.surjective)
  have he (k l : SLZ 2) : q k = q l ↔
      ∃ b : SLZ 2, SLZ.toG 2 b ∈ B 2 ∧ SLZ.reduceMod 2 n (b * l) = SLZ.reduceMod 2 n k := by
    change (QuotientGroup.mk (SLZ.reduceMod 2 n k)⁻¹ : X) =
      QuotientGroup.mk (SLZ.reduceMod 2 n l)⁻¹ ↔ _
    rw [QuotientGroup.eq, inv_inv]
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨b, hb, by rw [map_mul, h, inv_mul_cancel_right]⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨b, hb, by rw [← h, map_mul, mul_inv_cancel_right]⟩
  let pull : (X → ℂ) →ₗ[ℂ] compactModel 2 n :=
    { toFun := fun F => ⟨F ∘ q, by
        intro b k l h
        apply congrArg F
        symm
        apply (he l k).mpr
        refine ⟨l * k⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
        rw [map_mul, map_inv, ← h, mul_inv_cancel_right]
        exact b.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp : Function.Bijective pull := by
    constructor
    · intro F H h
      funext x
      obtain ⟨a, rfl⟩ := hq x
      exact congrFun (congrArg Subtype.val h) a
    · intro w
      obtain ⟨s, hs⟩ := hq.hasRightInverse
      refine ⟨w.val ∘ s, Subtype.ext (funext fun a => ?_)⟩
      change w.val (s (q a)) = w.val a
      have hw (x y : Q) (h : q x = q y) : w.val x = w.val y := by
        obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
        obtain ⟨b, hb, hbl⟩ := (he k l).mp h
        have hk : ((b * l : SLZ 2) : Q) = k := e.injective hbl
        rw [← hk]
        exact (w.property ⟨_, hb⟩ l (b * l) (map_mul (SLZ.toG 2) b l).symm).symm
      exact hw _ _ (hs _)
  letI : Fintype X := Fintype.ofFinite _
  rw [← (LinearEquiv.ofBijective pull hp).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- A triangular matrix is determined by a diagonal unit and the upper-right
entry. Both coordinates lift independently to the valuation ring. -/
private theorem card_reducedBorel (n : ℕ) (hn : 0 < n) :
    Nat.card (reducedBorel n) = 2 ^ (n - 1) * 2 ^ n := by
  let R := ZMod (2 ^ n)
  haveI : Nontrivial (ZMod (2 ^ n)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne').ne'
  haveI : IsLocalHom (PadicInt.toZModPow (p := 2) n) :=
    IsLocalHom.of_surjective _ (SLZ.toZModPow_surjective 2 n)
  have hz (g : reducedBorel n) : g.val.val 1 0 = 0 := by
    obtain ⟨k, hk, h⟩ := g.property
    have h0 : (k.val 1 0 : ℚ_[2]) = 0 := hk
    rw [← h, SLZ.reduceMod_coe_apply, PadicInt.coe_eq_zero.mp h0, map_zero]
  have hd (g : reducedBorel n) : g.val.val 0 0 * g.val.val 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hz g, mul_zero, sub_zero] using g.val.property
  let coord : reducedBorel n → Rˣ × R := fun g =>
    (⟨g.val.val 0 0, g.val.val 1 1, hd g, (mul_comm _ _).trans (hd g)⟩, g.val.val 0 1)
  have hc : Function.Bijective coord := by
    constructor
    · intro g h e
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact congrArg (fun x : Rˣ × R => x.1.val) e
      · exact congrArg Prod.snd e
      · exact (hz g).trans (hz h).symm
      · exact congrArg (fun x : Rˣ × R => x.1⁻¹.val) e
    · rintro ⟨u, b⟩
      obtain ⟨a, ha⟩ := SLZ.toZModPow_surjective 2 n u.val
      obtain ⟨c, hc⟩ := SLZ.toZModPow_surjective 2 n b
      obtain ⟨v, hv⟩ := isUnit_of_map_unit (PadicInt.toZModPow n) a
        (by rw [ha]; exact u.isUnit)
      let k : SLZ 2 := ⟨!![v.val, c; 0, (↑v⁻¹ : ℤ_[2])], by
        rw [Matrix.det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩
      have hk : SLZ.toG 2 k ∈ B 2 := PadicInt.coe_zero
      refine ⟨⟨SLZ.reduceMod 2 n k, k, hk, rfl⟩, Prod.ext (Units.ext ?_) hc⟩
      exact (congrArg (PadicInt.toZModPow n) hv).trans ha
  rw [Nat.card_congr (Equiv.ofBijective coord hc), Nat.card_prod]
  unfold R
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    ZMod.card, Nat.totient_prime_pow Nat.prime_two hn, show 2 - 1 = 1 by decide, mul_one]

/-- The compact model has one coordinate per point of the projective line
over ℤ/2ⁿ for positive levels, and one coordinate at level zero. -/
theorem finrank_compactModel_two (n : ℕ) :
    Module.finrank ℂ (compactModel 2 n) = if n = 0 then 1 else 3 * 2 ^ (n - 1) := by
  rw [finrank_compactModel_index]
  have h := (reducedBorel n).index_mul_card
  rw [← SLZ.congruence_index_eq_card] at h
  split
  · rename_i hn
    subst n
    rw [SLZ.congruence_zero, Subgroup.index_top] at h
    exact Nat.dvd_one.mp ⟨_, h.symm⟩
  · rename_i hn
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    rw [card_reducedBorel n hp, SLZ.congruence_index 2 n hp] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (n - 1) * 2 ^ n by positivity)
    rw [h, show 3 * (n - 1) = (n - 1) * 3 by omega, pow_mul,
      show 2 ^ n = 2 ^ (n - 1) * 2 from by rw [← pow_succ, Nat.sub_add_cancel hp]]
    norm_num
    ring

end PrincipalSeries

/-- The principal-series trace of the averaging projection is independent of the angle. -/
theorem temperedCharacter_psParam_levelUnit (θ : ℝ) (n : ℕ) :
    temperedCharacter 2 (psParam θ) (levelUnit 2 n) =
      ((if n = 0 then 1 else 3 * 2 ^ (n - 1) : ℕ) : ℂ) := by
  exact (principalSeries_character_levelUnit (unramifiedChar θ) n).trans
    (congrArg Nat.cast ((compactEquiv (unramifiedChar_isUnramified θ) n).finrank_eq.trans
      (finrank_compactModel_two n)))

/-- The component has mass one, so the angular integral is exactly the fixed dimension. -/
theorem angularDistribution_levelUnit (n : ℕ) :
    angularDistribution (levelUnit 2 n) =
      ((if n = 0 then 1 else 3 * 2 ^ (n - 1) : ℕ) : ℂ) := by
  change (∫ θ, temperedCharacter 2 (psParam θ) (levelUnit 2 n)
    ∂continuousParamMeasure plancherelDensity) = _
  simp only [temperedCharacter_psParam_levelUnit, integral_const, measureReal_def,
    continuousParamMeasure_plancherelDensity_univ, ENNReal.toReal_one, one_smul]

/-- A purely numerical test, with the companion contribution a finite sum of integers. -/
theorem angularInversion_levelUnit_iff (n : ℕ) :
    angularDistribution (levelUnit 2 n) =
      evalOne 2 (levelUnit 2 n) - companionDistribution (levelUnit 2 n) ↔
    (if n = 0 then 1 else 3 * 2 ^ (n - 1)) +
      (∑ m ∈ Finset.Icc 2 (n / 2), 3 * 2 ^ (m - 1) * 2 ^ (2 * m - 1) * fixedCount m n) =
        (if n = 0 then 1 else 2 ^ (3 * (n - 1)) * 6 : ℕ) := by
  have hev : evalOne 2 (levelUnit 2 n) =
      ((if n = 0 then 1 else 2 ^ (3 * (n - 1)) * 6 : ℕ) : ℂ) := by
    split
    · subst n
      simp
    · rename_i hn
      exact evalOne_levelUnit 2 n (Nat.pos_of_ne_zero hn)
  rw [angularDistribution_levelUnit, hev, companionDistribution_levelUnit, eq_sub_iff_add_eq,
    ← Nat.cast_add, Nat.cast_inj]

/-- The proposed angular identity holds on the level unit exactly at level zero.
From level nine on, the precision-two companion term is 128 modulo 256,
whereas all the other terms, including both dimensions, vanish modulo 256. -/
theorem angularInversion_levelUnit_iff_zero (n : ℕ) :
    angularDistribution (levelUnit 2 n) =
      evalOne 2 (levelUnit 2 n) - companionDistribution (levelUnit 2 n) ↔ n = 0 := by
  rw [angularInversion_levelUnit_iff]
  by_cases hn : n ≤ 8
  · interval_cases n <;> decide
  have hn0 : n ≠ 0 := by omega
  rw [if_neg hn0, if_neg hn0, iff_false_intro hn0, iff_false]
  let term (m : ℕ) := 3 * 2 ^ (m - 1) * 2 ^ (2 * m - 1) * fixedCount m n
  let s := Finset.Icc 2 (n / 2)
  have h2 : 2 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hrest : 256 ∣ ∑ m ∈ s.erase 2, term m := by
    apply Finset.dvd_sum
    intro m hm
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
    have h := (Finset.mem_Icc.mp hm).1
    unfold term fixedCount
    split
    · simp
    · rw [← mul_assoc, mul_assoc 3, mul_assoc 3, ← pow_add, ← pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow 2 (show 8 ≤ _ by omega)) _) _
  have hleft : 256 ∣ 2 ^ (n - 1) := pow_dvd_pow 2 (show 8 ≤ n - 1 by omega)
  have hright : 256 ∣ 2 ^ (3 * (n - 1)) := pow_dvd_pow 2 (show 8 ≤ 3 * (n - 1) by omega)
  have hfirst : term 2 % 256 = 128 := by
    unfold term fixedCount
    rw [if_neg (by omega)]
    have he : 2 ∣ 2 ^ (2 * ((n - 4) / 2) + 1) := dvd_pow_self _ (by omega)
    have hp : 0 < 2 ^ (2 * ((n - 4) / 2) + 1) := by positivity
    norm_num
    omega
  rw [← Finset.add_sum_erase s term h2]
  omega

/-- The maximal-compact unit passes the proposed inversion test. -/
theorem angularInversion_levelUnit_zero :
    angularDistribution (levelUnit 2 0) =
      evalOne 2 (levelUnit 2 0) - companionDistribution (levelUnit 2 0) := by
  exact (angularInversion_levelUnit_iff_zero 0).mpr rfl

/-- At level one the unramified family contributes three, the companions zero,
and the normalized indicator takes value six at the identity. -/
theorem angularInversion_levelUnit_one_obstruction :
    angularDistribution (levelUnit 2 1) = 3 ∧
    companionDistribution (levelUnit 2 1) = 0 ∧ evalOne 2 (levelUnit 2 1) = 6 := by
  norm_num [angularDistribution_levelUnit, companionDistribution_levelUnit,
    evalOne_levelUnit 2 1 (by decide), show Finset.Icc 2 (0 : ℕ) = ∅ by decide]

/-- The proposed angular identity fails on the first positive level. -/
theorem not_angularInversionOnCosets :
    ¬ AngularInversionOnCosets (evalOne 2 - companionDistribution) := by
  intro h
  have he := DFunLike.congr_fun ((angularDistribution_eq_iff _).mpr h) (levelUnit 2 1)
  obtain ⟨ha, hc, heval⟩ := angularInversion_levelUnit_one_obstruction
  norm_num [ha, hc, heval] at he

/-- With the current definitions, the unramified pushforward cannot account
for the full remainder. If the map fails to be a.e. measurable, its pushforward
is zero, which also fails the level-one test. -/
theorem not_continuousPlancherelIdentity_psParam :
    ¬ ContinuousPlancherelIdentity (continuousTemperedMeasure psParam) := by
  intro h
  by_cases hm : AEMeasurable psParam (continuousParamMeasure plancherelDensity)
  · exact not_angularInversionOnCosets ((continuousPlancherelIdentity_iff_cosets hm).mp h)
  · have he := h (levelUnit 2 1)
    obtain ⟨_, hc, heval⟩ := angularInversion_levelUnit_one_obstruction
    norm_num [continuousTemperedMeasure, Measure.map_of_not_aemeasurable hm, hc, heval] at he

end PadicPlancherelSL2.G
