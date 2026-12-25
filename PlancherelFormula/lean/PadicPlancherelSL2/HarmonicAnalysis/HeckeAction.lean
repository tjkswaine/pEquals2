/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeries
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# The integrated Hecke action on a smooth representation

A smooth vector has finite orbit on a compact set. Integrate by summing
over those orbit values, then characterize the result by algebraic duality.
This construction requires no norm or completeness on the representation.
-/

namespace PadicPlancherelSL2.G.SmoothRep

open MeasureTheory Set
open scoped Pointwise
variable (p : ℕ) [Fact p.Prime] (ρ : SmoothRep p)

open Filter Topology in
theorem orbit_locallyConstant (v : ρ.V) :
    IsLocallyConstant (fun x => ρ.π x v) := by
  obtain ⟨n, hn⟩ := ρ.smooth v
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : Tendsto (fun z => x⁻¹ * z) (𝓝 x) (𝓝 1) := by
    simpa using (show Continuous (fun z => x⁻¹ * z) by fun_prop).tendsto x
  filter_upwards [ht (SLZ.congruence_mem_nhds p n)] with z hz
  have he := congrArg (ρ.π x) (hn (x⁻¹ * z) hz)
  change (ρ.π x * ρ.π (x⁻¹ * z)) v = _ at he
  rwa [← map_mul, mul_inv_cancel_left] at he

theorem integrable_coefficient (f : HeckeAlgebra p) (v : ρ.V) (l : ρ.V → ℂ) :
    Integrable (fun x => f.val x * l (ρ.π x v)) (haar p) := by
  have hc := (f.locallyConstant p).continuous.mul
    (((orbit_locallyConstant p ρ v).comp l).continuous)
  exact hc.integrable_of_hasCompactSupport
    ((f.compactSupport p).mul_right (f' := fun x => l (ρ.π x v)))

private theorem exists_integrated (f : HeckeAlgebra p) (v : ρ.V) :
    ∃ w : ρ.V, ∀ l : Module.Dual ℂ ρ.V,
      l w = ∫ x, f.val x * l (ρ.π x v) ∂haar p := by
  classical
  letI : CompactSpace (tsupport f.val) := isCompact_iff_compactSpace.mp
    (f.compactSupport p).isCompact
  let s := ((orbit_locallyConstant p ρ v).comp_continuous
    (continuous_subtype_val (p := fun x => x ∈ tsupport f.val))).range_finite.toFinset
  let a (w : ρ.V) (x : G p) := f.val x * (if ρ.π x v = w then (1 : ℂ) else 0)
  have ha (w : ρ.V) : Integrable (a w) (haar p) :=
    integrable_coefficient p ρ f v (fun u => if u = w then 1 else 0)
  refine ⟨∑ w ∈ s, (∫ x, a w x ∂haar p) • w, fun l => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, ← integral_mul_const]
  rw [← integral_finsetSum s (f := fun w x => a w x * l w)
    (fun w _ => (ha w).mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f.val x = 0
  · simp [a, hx]
  have hm : ρ.π x v ∈ s :=
    (Set.Finite.mem_toFinset _).mpr ⟨⟨x, subset_tsupport _ hx⟩, rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp [a]
  · intro w _ hw
    simp [a, Ne.symm hw]

private theorem dual_ext {v w : ρ.V} (h : ∀ l : Module.Dual ℂ ρ.V, l v = l w) : v = w := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l => by rw [map_sub, h l, sub_self]

private theorem integrated_spec (f : HeckeAlgebra p) (v : ρ.V) (l : Module.Dual ℂ ρ.V) :
    l (exists_integrated p ρ f v).choose = ∫ x, f.val x * l (ρ.π x v) ∂haar p :=
  (exists_integrated p ρ f v).choose_spec l

/-- Integration of a test function against a smooth representation. -/
noncomputable def heckeAction : HeckeAlgebra p →ₗ[ℂ] Module.End ℂ ρ.V := by
  refine LinearMap.mk₂ ℂ (fun f v => (exists_integrated p ρ f v).choose) ?_ ?_ ?_ ?_
  · intro f g v
    apply dual_ext p ρ
    intro l
    rw [integrated_spec p ρ (f + g) v l]
    simp only [map_add, integrated_spec,
      Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (integrable_coefficient p ρ f v l) (integrable_coefficient p ρ g v l)
  · intro c f v
    apply dual_ext p ρ
    intro l
    rw [integrated_spec p ρ (c • f) v l]
    simp only [map_smul, integrated_spec,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
  · intro f v w
    apply dual_ext p ρ
    intro l
    rw [integrated_spec p ρ f (v + w) l]
    simp only [map_add, integrated_spec, mul_add]
    exact integral_add (integrable_coefficient p ρ f v l) (integrable_coefficient p ρ f w l)
  · intro c f v
    apply dual_ext p ρ
    intro l
    rw [integrated_spec p ρ f (c • v) l]
    simp only [map_smul, integrated_spec, smul_eq_mul]
    simp_rw [mul_left_comm _ c, integral_const_mul]

theorem heckeAction_pair (f : HeckeAlgebra p) (v : ρ.V) (l : Module.Dual ℂ ρ.V) :
    l (heckeAction p ρ f v) = ∫ x, f.val x * l (ρ.π x v) ∂haar p :=
  (exists_integrated p ρ f v).choose_spec l

private theorem integrable_triple (f g : HeckeAlgebra p) (v : ρ.V) (l : Module.Dual ℂ ρ.V) :
    Integrable (Function.uncurry (fun y z : G p =>
      f.val z * g.val (z⁻¹ * y) * l (ρ.π y v))) ((haar p).prod (haar p)) := by
  have hf := (f.locallyConstant p).continuous
  have hg := (g.locallyConstant p).continuous
  have hh := ((orbit_locallyConstant p ρ v).comp l).continuous
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((hf.comp continuous_snd).mul
      (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hh.comp continuous_fst)
  have hcf := (f.compactSupport p).isCompact
  apply HasCompactSupport.of_support_subset_isCompact
    ((hcf.mul (g.compactSupport p).isCompact).prod hcf)
  rintro ⟨y, z⟩ hn
  change f.val z * g.val (z⁻¹ * y) * l (ρ.π y v) ≠ 0 at hn
  obtain ⟨hz, hy⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1
  exact ⟨Set.mem_mul.mpr ⟨z, subset_tsupport _ hz, z⁻¹ * y, subset_tsupport _ hy,
    mul_inv_cancel_left _ _⟩, subset_tsupport _ hz⟩


/-- Convolution is sent to composition, with the same order of factors. -/
theorem heckeAction_conv (f g : HeckeAlgebra p) :
    heckeAction p ρ (conv p f g) = heckeAction p ρ f * heckeAction p ρ g := by
  apply LinearMap.ext
  intro v
  apply dual_ext p ρ
  intro l
  rw [Module.End.mul_apply, heckeAction_pair, heckeAction_pair]
  simp_rw [conv_apply, ← integral_mul_const]
  rw [integral_integral_swap (integrable_triple p ρ f g v l)]
  apply integral_congr_ae
  filter_upwards with z
  change _ = f.val z * (l.comp (ρ.π z)) (heckeAction p ρ g v)
  rw [heckeAction_pair, ← integral_const_mul, ← integral_mul_left_eq_self
    (fun y => f.val z * g.val (z⁻¹ * y) * l (ρ.π y v)) z]
  simp only [inv_mul_cancel_left, map_mul, Module.End.mul_apply, LinearMap.comp_apply, mul_assoc]

/-- An invariant test sends every vector into the corresponding fixed space. -/
theorem heckeAction_mem_fixed (f : HeckeAlgebra p) (n : ℕ)
    (hf : ∀ u ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ x, f.val (u * x) = f.val x)
    (v : ρ.V) : heckeAction p ρ f v ∈ fixedSubmodule p ρ n := by
  intro u hu
  apply dual_ext p ρ
  intro l
  change (l.comp (ρ.π u)) (heckeAction p ρ f v) = _
  rw [heckeAction_pair, heckeAction_pair, ← integral_mul_left_eq_self
    (fun x => f.val x * l (ρ.π x v)) u]
  simp only [hf u hu, map_mul, Module.End.mul_apply, LinearMap.comp_apply]

theorem heckeAction_levelUnit_fixed (n : ℕ) (v : ρ.V) (hv : v ∈ fixedSubmodule p ρ n) :
    heckeAction p ρ (levelUnit p n) v = v := by
  apply dual_ext p ρ
  intro l
  rw [heckeAction_pair]
  calc
    _ = ∫ x, (levelUnit p n).val x * l v ∂haar p := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ (SLZ.congruence p n).map (SLZ.toG p)
      · rw [hv x hx]
      · have hz : (levelUnit p n).val x = 0 := by
          rw [levelUnit, averagingIdempotent_apply, indicator_of_notMem hx]
        rw [hz, zero_mul, zero_mul]
    _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]

theorem heckeAction_levelUnit_range (n : ℕ) :
    LinearMap.range (heckeAction p ρ (levelUnit p n)) = fixedSubmodule p ρ n := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact heckeAction_mem_fixed p ρ _ n (averagingIdempotent_left_invariant p _ _ _) v
  · exact fun v hv => ⟨v, heckeAction_levelUnit_fixed p ρ n v hv⟩

/-- The image of the operator lies in the level-n fixed space. -/
def ActsAt (f : HeckeAlgebra p) (n : ℕ) : Prop :=
  ∀ v, heckeAction p ρ f v ∈ fixedSubmodule p ρ n

theorem exists_actsAt (f : HeckeAlgebra p) : ∃ n, ActsAt p ρ f n := by
  obtain ⟨n, hn⟩ := exists_biinvariant p f
  exact ⟨n, heckeAction_mem_fixed p ρ f n (fun u hu x => (hn u hu x).1)⟩

theorem fixed_mono {m n : ℕ} (h : m ≤ n) :
    fixedSubmodule p ρ m ≤ fixedSubmodule p ρ n :=
  fun _ hv u hu => hv u (Subgroup.map_mono (SLZ.congruence_antitone (p := p) h) hu)

theorem ActsAt.mono {f : HeckeAlgebra p} {m n : ℕ} (hf : ActsAt p ρ f m) (h : m ≤ n) :
    ActsAt p ρ f n :=
  fun v => fixed_mono p ρ h (hf v)

theorem finiteRank_heckeAction (ha : Admissible p ρ) (f : HeckeAlgebra p) :
    FiniteDimensional ℂ (LinearMap.range (heckeAction p ρ f)) := by
  obtain ⟨n, hn⟩ := exists_actsAt p ρ f
  letI := ha n
  exact Submodule.finiteDimensional_of_le (show LinearMap.range (heckeAction p ρ f) ≤
    fixedSubmodule p ρ n by rintro _ ⟨v, rfl⟩; exact hn v)

/-- Restrict the integrated operator to a fixed space containing its image. -/
noncomputable def fixedAction (f : HeckeAlgebra p) (n : ℕ) (hf : ActsAt p ρ f n) :
    Module.End ℂ (fixedSubmodule p ρ n) :=
  ((heckeAction p ρ f).codRestrict _ hf).comp (fixedSubmodule p ρ n).subtype

noncomputable def fixedTrace (f : HeckeAlgebra p) (n : ℕ) (hf : ActsAt p ρ f n) : ℂ :=
  LinearMap.trace ℂ _ (fixedAction p ρ f n hf)

/-- The trace at any two eligible levels agrees by cyclicity of finite-dimensional trace. -/
theorem fixedTrace_eq (ha : Admissible p ρ) (f : HeckeAlgebra p)
    (m n : ℕ) (hm : ActsAt p ρ f m) (hn : ActsAt p ρ f n) :
    fixedTrace p ρ f m hm = fixedTrace p ρ f n hn := by
  wlog h : m ≤ n generalizing m n
  · exact (this n m hn hm (le_of_not_ge h)).symm
  letI := ha m
  letI := ha n
  let i := Submodule.inclusion (fixed_mono p ρ h)
  let j := ((heckeAction p ρ f).codRestrict _ hm).comp (fixedSubmodule p ρ n).subtype
  exact LinearMap.trace_comp_comm' i j

/-- Character value on a test function, computed at any eligible level. -/
noncomputable def traceValue (_ha : Admissible p ρ) (f : HeckeAlgebra p) : ℂ :=
  fixedTrace p ρ f _ (exists_actsAt p ρ f).choose_spec

theorem traceValue_eq (ha : Admissible p ρ) (f : HeckeAlgebra p)
    (n : ℕ) (hf : ActsAt p ρ f n) :
    traceValue p ρ ha f = fixedTrace p ρ f n hf :=
  fixedTrace_eq p ρ ha f _ n _ hf

/-- The distribution character of an admissible smooth representation. -/
noncomputable def distributionCharacter (ha : Admissible p ρ) : HeckeAlgebra p →ₗ[ℂ] ℂ where
  toFun := traceValue p ρ ha
  map_add' := by
    intro f g
    obtain ⟨m, hm⟩ := exists_actsAt p ρ f
    obtain ⟨n, hn⟩ := exists_actsAt p ρ g
    have hf := ActsAt.mono p ρ hm (le_max_left m n)
    have hg := ActsAt.mono p ρ hn (le_max_right m n)
    have hfg : ActsAt p ρ (f + g) (max m n) := by
      intro v
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ (hf v) (hg v)
    rw [traceValue_eq p ρ ha _ _ hfg, traceValue_eq p ρ ha _ _ hf,
      traceValue_eq p ρ ha _ _ hg]
    have he : fixedAction p ρ (f + g) _ hfg =
        fixedAction p ρ f _ hf + fixedAction p ρ g _ hg := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change heckeAction p ρ (f + g) v.val = heckeAction p ρ f v.val + heckeAction p ρ g v.val
      rw [map_add, LinearMap.add_apply]
    unfold fixedTrace
    rw [he, map_add]
  map_smul' := by
    intro c f
    obtain ⟨n, hf⟩ := exists_actsAt p ρ f
    have hcf : ActsAt p ρ (c • f) n := by
      intro v
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (hf v)
    rw [traceValue_eq p ρ ha _ _ hcf, traceValue_eq p ρ ha _ _ hf]
    have he : fixedAction p ρ (c • f) _ hcf = c • fixedAction p ρ f _ hf := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change heckeAction p ρ (c • f) v.val = c • heckeAction p ρ f v.val
      rw [map_smul, LinearMap.smul_apply]
    unfold fixedTrace
    rw [he, map_smul]
    rfl

theorem distributionCharacter_eq (ha : Admissible p ρ) (f : HeckeAlgebra p)
    (n : ℕ) (hf : ActsAt p ρ f n) :
    distributionCharacter p ρ ha f = fixedTrace p ρ f n hf :=
  traceValue_eq p ρ ha f n hf

/-- Plancherel's fixed-vector test on the representation side. -/
theorem distributionCharacter_levelUnit (ha : Admissible p ρ) (n : ℕ) :
    distributionCharacter p ρ ha (levelUnit p n) =
      (Module.finrank ℂ (fixedSubmodule p ρ n) : ℂ) := by
  letI := ha n
  have hf : ActsAt p ρ (levelUnit p n) n :=
    heckeAction_mem_fixed p ρ _ n (averagingIdempotent_left_invariant p _ _ _)
  have he : fixedAction p ρ (levelUnit p n) n hf = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (heckeAction_levelUnit_fixed p ρ n v.val v.property)
  rw [distributionCharacter_eq p ρ ha _ _ hf, fixedTrace, he, LinearMap.trace_id]

section Equivalence

variable (σ : SmoothRep p) (e : ρ.π.Equiv σ.π)

include e in
theorem heckeAction_equiv (f : HeckeAlgebra p) (v : ρ.V) :
    e.toLinearEquiv (heckeAction p ρ f v) = heckeAction p σ f (e.toLinearEquiv v) := by
  apply dual_ext p σ
  intro l
  change (l.comp e.toLinearEquiv.toLinearMap) (heckeAction p ρ f v) = _
  rw [heckeAction_pair, heckeAction_pair]
  apply integral_congr_ae
  filter_upwards with x
  have he : e.toLinearEquiv (ρ.π x v) = σ.π x (e.toLinearEquiv v) :=
    e.toIntertwiningMap.isIntertwining _ _ x v
  exact congrArg (fun w => f.val x * l w) he

/-- Equivalent representations have equivalent fixed spaces at each level. -/
noncomputable def fixedEquiv (e : ρ.π.Equiv σ.π) (n : ℕ) :
    fixedSubmodule p ρ n ≃ₗ[ℂ] fixedSubmodule p σ n := by
  apply e.toLinearEquiv.ofSubmodules
  ext w
  obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
  have hv : e.toLinearEquiv v ∈ (fixedSubmodule p ρ n).map e.toLinearEquiv.toLinearMap ↔
      v ∈ fixedSubmodule p ρ n := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact e.toLinearEquiv.injective he ▸ hz
    · exact fun h => ⟨v, h, rfl⟩
  rw [hv]
  have he (x : G p) : e.toLinearEquiv (ρ.π x v) = σ.π x (e.toLinearEquiv v) :=
    e.toIntertwiningMap.isIntertwining _ _ x v
  constructor
  · intro hv x hx
    rw [← he, hv x hx]
  · intro hv x hx
    exact e.toLinearEquiv.injective ((he x).trans (hv x hx))

include e in
theorem distributionCharacter_equiv (ha : Admissible p ρ) (hb : Admissible p σ) :
    distributionCharacter p ρ ha = distributionCharacter p σ hb := by
  apply LinearMap.ext
  intro f
  obtain ⟨n, hn⟩ := exists_biinvariant p f
  have hρ : ActsAt p ρ f n := heckeAction_mem_fixed p ρ f n (fun u hu x => (hn u hu x).1)
  have hσ : ActsAt p σ f n := heckeAction_mem_fixed p σ f n (fun u hu x => (hn u hu x).1)
  rw [distributionCharacter_eq p ρ ha _ n hρ, distributionCharacter_eq p σ hb _ n hσ]
  let E := fixedEquiv p ρ σ e n
  have he : E.conj (fixedAction p ρ f n hρ) = fixedAction p σ f n hσ := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := E.surjective w
    change E (fixedAction p ρ f n hρ (E.symm (E v))) = _
    rw [E.symm_apply_apply]
    exact Subtype.ext (heckeAction_equiv p ρ σ e f v.val)
  unfold fixedTrace
  rw [← he, LinearMap.trace_conj']

end Equivalence

end PadicPlancherelSL2.G.SmoothRep
