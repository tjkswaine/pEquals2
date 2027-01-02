/-
Portions copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted in part from PrincipalSeriesIntertwining and ExhaustionInputs.
-/
import PadicPlancherelSL2.Plancherel.ExhaustionInputs
import PadicPlancherelSL2.HarmonicAnalysis.CompanionCstar
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Plancherel atoms and proper unitary constituents

Test the inversion identity on convolution squares. A positive atom controls a
matrix coefficient against every Hecke test in the Haar L² norm. Compact open
cutoffs then give the diagonal L² criterion of `ExhaustionInputs`.

To pass from singletons to the proper locus, split each embedding using
admissibility and unitarity. Its projection gives a Borel functional independent
of evaluation at one. Comparing finite translation sums on the open Bruhat cell
forces the character to be self-inverse. There are only countably many such
characters and only countably many irreducible classes in each induction.
No concentration assumption is needed for this nullity statement.
-/

noncomputable section
namespace PadicPlancherelSL2.G

open MeasureTheory Representation ComplexConjugate Filter Topology SmoothRep
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {μ : Measure (temperedDual p)}

/-- Adding the level-zero unit handles tests with zero evaluation, for which
the value of the Bochner integral alone would not imply integrability. -/
theorem IsPlancherelMeasure.integrable_character (hμ : IsPlancherelMeasure p μ)
    (f : HeckeAlgebra p) : Integrable (fun π => temperedCharacter p π f) μ := by
  have aux (g : HeckeAlgebra p) (hg : evalOne p g ≠ 0) :
      Integrable (fun π => temperedCharacter p π g) μ := by
    by_contra hi
    exact hg ((hμ g).trans (integral_undef hi))
  by_cases hf : evalOne p f = 0
  · simpa [Pi.sub_def] using (aux (f + levelUnit p 0) (by simp [hf])).sub
      (aux (levelUnit p 0) (by simp))
  exact aux f hf

namespace PlancherelAtom

variable {ρ : SmoothRep p}

private structure Form (ρ : SmoothRep p) where
  H : ρ.V → Module.Dual ℂ ρ.V
  herm : ∀ w v, conj (H w v) = H v w
  pos : ∀ v, v ≠ 0 → 0 < (H v v).re
  inv : ∀ w v g, H (ρ.π g w) (ρ.π g v) = H w v

@[implicit_reducible] private def Form.core (D : Form ρ) : InnerProductSpace.Core ℂ ρ.V where
  inner := fun w v => D.H w v
  conj_inner_symm x y := D.herm y x
  re_inner_nonneg x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    exact (D.pos x hx).le
  add_left x y z := by rw [← D.herm, map_add, map_add, D.herm, D.herm]
  smul_left x y c := by rw [← D.herm, map_smul, smul_eq_mul, map_mul, D.herm]
  definite x hx := by
    by_contra hn
    exact (D.pos x hn).ne' (congrArg Complex.re hx)

open HeckeAlgebra

private def square (f : HeckeAlgebra p) := conv p (involution f) f

private lemma Form.diagonal (D : Form ρ) (f : HeckeAlgebra p) (v : ρ.V) :
    D.H v (heckeAction p ρ (square f) v) =
      D.H (heckeAction p ρ f v) (heckeAction p ρ f v) := by
  letI := haar_inv_invariant p
  rw [square, heckeAction_conv, Module.End.mul_apply]
  let w := heckeAction p ρ f v
  change D.H v (heckeAction p ρ (involution f) w) = D.H (heckeAction p ρ f v) w
  rw [← D.herm w, heckeAction_pair, heckeAction_pair, ← integral_conj,
    ← integral_inv_eq_self (fun g => (involution f).val g * D.H v (ρ.π g w)) (haar p)]
  apply integral_congr_ae
  filter_upwards with g
  rw [involution_apply, inv_inv, map_mul, D.herm, ← D.inv v _ g,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- In a sufficiently deep fixed space the trace of the square is a sum
of squared norms. Extend the specified unit vector to an orthonormal basis
to retain its summand. -/
private lemma Form.trace (D : Form ρ) (ha : Admissible p ρ) (f : HeckeAlgebra p) :
    let t := (distributionCharacter p ρ ha (square f)).re
    0 ≤ t ∧ ∀ v, (D.H v v).re = 1 → ‖D.H v (heckeAction p ρ f v)‖ ^ 2 ≤ t := by
  letI := D.core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore D.core.toCore
  obtain ⟨m, hm⟩ := exists_actsAt p ρ (square f)
  have ht (n : ℕ) (hn : m ≤ n) {ι : Type} [Fintype ι]
      (b : OrthonormalBasis ι ℂ (fixedSubmodule p ρ n)) :
      (distributionCharacter p ρ ha (square f)).re =
        ∑ i, ‖heckeAction p ρ f (b i).val‖ ^ 2 := by
    rw [distributionCharacter_eq p ρ ha _ n (hm.mono p ρ hn), fixedTrace,
      LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (D.H (b i).val (heckeAction p ρ (square f) (b i).val)).re = _
    rw [D.diagonal]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (heckeAction p ρ f (b i).val)).symm
  dsimp only
  constructor
  · letI := ha m
    rw [ht m le_rfl (stdOrthonormalBasis ℂ _)]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  intro v hv
  obtain ⟨k, hk⟩ := ρ.smooth v
  let n := max m k
  letI := ha n
  let u : fixedSubmodule p ρ n := ⟨v, fixed_mono p ρ (le_max_right _ _) hk⟩
  have hv' : ‖v‖ = 1 := by
    have he : ‖v‖ ^ 2 = 1 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).trans hv
    nlinarith [norm_nonneg v]
  have hu : Orthonormal ℂ ((↑) : ↥({u} : Set (fixedSubmodule p ρ n)) → fixedSubmodule p ρ n) := by
    refine ⟨?_, fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
    rintro ⟨x, hx⟩
    obtain rfl : x = u := hx
    exact hv'
  obtain ⟨s, b, hs, hb⟩ := hu.exists_orthonormalBasis_extension
  let i : ↥s := ⟨u, hs (Set.mem_singleton u)⟩
  rw [ht n (le_max_left _ _) b]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ‖heckeAction p ρ f (b j).val‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [hb]
  have h := norm_inner_le_norm (𝕜 := ℂ) v (heckeAction p ρ f v)
  rw [hv', one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma nonneg (π : temperedDual p) (f : HeckeAlgebra p) :
    0 ≤ (temperedCharacter p π (square f)).re := by
  induction π using Quotient.inductionOn with
  | _ σ =>
    obtain ⟨H, h, hp, hi, _⟩ := σ.property.1
    exact (Form.trace (ρ := σ.val) ⟨H, h, hp, hi⟩ σ.property.2 f).1

private lemma eval_square (f : HeckeAlgebra p) :
    (evalOne p (square f)).re = ∫ g, ‖f.val g‖ ^ 2 ∂haar p := by
  letI := haar_inv_invariant p
  change ((conv p (involution f) f).val 1).re = _
  rw [conv_apply, ← integral_inv_eq_self _ (haar p)]
  simp only [involution_apply, inv_inv, mul_one, Complex.conj_mul',
    ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]

private lemma estimate (hμ : IsPlancherelMeasure p μ) (π : temperedDual p)
    {c : ENNReal} (hc : c ≤ μ {π}) (f : HeckeAlgebra p) :
    c.toReal * (temperedCharacter p π (square f)).re ≤ ∫ g, ‖f.val g‖ ^ 2 ∂haar p := by
  letI : MeasurableSingletonClass (temperedDual p) := ⟨fun _ => trivial⟩
  have hle : c • Measure.dirac π ≤ μ := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h : π ∈ s
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      exact hc.trans (measure_mono (Set.singleton_subset_iff.mpr h))
    simp [h]
  have hi := hμ.integrable_character (square f)
  have h := integral_mono_measure hle (f := fun x => RCLike.re (temperedCharacter p x (square f)))
    (ae_of_all _ fun x => nonneg x f) hi.re
  rw [integral_smul_measure, integral_dirac, integral_re hi, ← hμ] at h
  rw [← eval_square]
  exact h

private lemma cutoff {F : G p → ℂ} (hF : IsLocallyConstant F)
    {s : Set (G p)} (hc : IsCompact s) (ho : IsOpen s) :
    ∃ f : HeckeAlgebra p, (∫ g, f.val g * F g ∂haar p) =
      ((∫ g in s, ‖F g‖ ^ 2 ∂haar p : ℝ) : ℂ) ∧
      (∫ g, ‖f.val g‖ ^ 2 ∂haar p) = ∫ g in s, ‖F g‖ ^ 2 ∂haar p := by
  let a := s.indicator (fun g => conj (F g))
  have hl : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq] at hF ⊢
    intro x
    by_cases h : x ∈ s
    · filter_upwards [ho.mem_nhds h, hF x] with y hy he
      simp [a, hy, h, he]
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
    simp [a, h, show y ∉ s from hy]
  have hs : HasCompactSupport a :=
    HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset
  refine ⟨⟨a, hl, hs⟩, ?_, ?_⟩
  · rw [← integral_indicator ho.measurableSet, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ s <;> simp [a, h, Complex.conj_mul']
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ s <;> simp [a, h]

private lemma Form.memLp (D : Form ρ) (ha : Admissible p ρ) (ht : IsTempered p ρ)
    (hμ : IsPlancherelMeasure p μ)
    (hm : μ {Quotient.mk (temperedSetoid p) ⟨ρ, ht, ha⟩} ≠ 0)
    (v : ρ.V) (hv : (D.H v v).re = 1) :
    MemLp (fun g => D.H v (ρ.π g v)) 2 (haar p) := by
  let π := Quotient.mk (temperedSetoid p) (⟨ρ, ht, ha⟩ : TemperedRep p)
  -- A finite positive submass suffices, even if the singleton has infinite mass.
  let c := min 1 (μ {π})
  have hc : 0 < c.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_min zero_lt_one (pos_of_ne_zero hm))) (lt_of_le_of_lt (min_le_left _ _)
      ENNReal.one_lt_top).ne
  let F (g : G p) := D.H v (ρ.π g v)
  have hF : IsLocallyConstant F := (orbit_locallyConstant p ρ v).comp (D.H v)
  letI := locallyCompact p
  let C := CompactExhaustion.choice (G p)
  let S (n : ℕ) := C n * (K p : Set (G p))
  have hs (n) : IsCompact (S n) := (C.isCompact n).mul (isCompact_K p)
  have ho (n) : IsOpen (S n) := (isOpen_K p).mul_left
  have hcov : AECover (haar p) atTop S := by
    refine ⟨?_, fun n => (ho n).measurableSet⟩
    filter_upwards with g
    obtain ⟨m, hm'⟩ := C.exists_mem g
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨g, C.subset hn hm', 1, (K p).one_mem, mul_one _⟩
  apply (memLp_two_iff_integrable_sq_norm hF.continuous.aestronglyMeasurable).mpr
  apply hcov.integrable_of_integral_bounded_of_nonneg_ae c.toReal⁻¹
    (fun n => (hF.continuous.norm.pow 2).continuousOn.integrableOn_compact (hs n))
    (ae_of_all _ fun _ => sq_nonneg _)
  filter_upwards with n
  obtain ⟨f, hf, he⟩ := cutoff hF (hs n) (ho n)
  have h := (mul_le_mul_of_nonneg_left ((D.trace ha f).2 v hv) hc.le).trans
    (estimate hμ π (c := c) (min_le_right _ _) f)
  rw [heckeAction_pair, hf, Complex.norm_real, Real.norm_eq_abs, sq_abs, he] at h
  -- The conjugate cutoff gives c * a² ≤ a for the truncated squared norm a.
  let a := ∫ g in S n, ‖F g‖ ^ 2 ∂haar p
  change a ≤ c.toReal⁻¹
  by_cases ha' : 0 < a
  · rw [← one_div, le_div_iff₀ hc]
    change c.toReal * a ^ 2 ≤ a at h
    exact le_of_mul_le_mul_right (by nlinarith) ha'
  exact (le_of_not_gt ha').trans (by positivity)

end PlancherelAtom

open PlancherelAtom in
/-- An irreducible representative of any positive singleton is discrete series. -/
theorem IsPlancherelMeasure.isDiscreteSeries_of_atom (hμ : IsPlancherelMeasure p μ)
    (σ : TemperedRep p) (hirr : IsIrreducible σ.val.π)
    (hm : μ {Quotient.mk (temperedSetoid p) σ} ≠ 0) :
    IsDiscreteSeries p σ.val := by
  obtain ⟨H, hh, hp, hi, _⟩ := σ.property.1
  let D : Form σ.val := ⟨H, hh, hp, hi⟩
  letI := D.core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore D.core.toCore
  have htop : (⊤ : Submodule ℂ σ.val.V) ≠ ⊥ := fun h =>
    (top_ne_bot : (⊤ : Subrepresentation σ.val.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨w, _, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  let v := (‖w‖⁻¹ : ℂ) • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hw
  refine isDiscreteSeries_of_diagonal_memLp hirr σ.property.2 H hh hp hi
    ⟨v, norm_ne_zero_iff.mp (hv ▸ one_ne_zero), D.memLp σ.property.2 σ.property.1 hμ hm v ?_⟩
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm.trans (by rw [hv, one_pow])

/-- No countable set of non-discrete irreducibles carries Plancherel mass. -/
theorem IsPlancherelMeasure.measure_zero_of_countable_nonDiscrete
    {ν : Measure (temperedDual 2)} (hν : IsPlancherelMeasure 2 ν)
    {s : Set (temperedDual 2)} (hs : s.Countable)
    (hi : s ⊆ irreducibleTemperedClasses) (hd : Disjoint s discreteSeriesClasses) :
    ν s = 0 := by
  rw [← Set.biUnion_of_singleton s]
  apply (measure_biUnion_null_iff hs).mpr
  intro π hπ
  obtain ⟨σ, rfl, hirr⟩ := hi hπ
  by_contra hm
  exact Set.disjoint_left.mp hd hπ ⟨σ, rfl, hν.isDiscreteSeries_of_atom σ hirr hm⟩

theorem IsPlancherelMeasure.properUnitary_singleton_null
    {ν : Measure (temperedDual 2)} (hν : IsPlancherelMeasure 2 ν)
    {π : temperedDual 2} (hπ : π ∈ properUnitaryConstituentClasses) : ν {π} = 0 := by
  obtain ⟨σ, rfl, hirr, χ, _, A, hi, _⟩ := hπ
  by_contra hm
  exact not_unitaryJacquetQuotient_of_isDiscreteSeries σ.property.2
    (hν.isDiscreteSeries_of_atom σ hirr hm) χ ((principalSeries_embedding_iff hirr χ).mp ⟨A, hi⟩)

namespace PlancherelAtom

variable {ρ σ : SmoothRep p}

/-- Riesz representation for a smooth functional. Only its restriction to
a finite-dimensional fixed space needs a Hilbert space argument. -/
private lemma Form.represent (D : Form ρ) (ha : Admissible p ρ)
    (l : Module.Dual ℂ ρ.V) (n : ℕ)
    (hl : ∀ g ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ v, l (ρ.π g v) = l v) :
    ∃ w, ∀ v, D.H w v = l v := by
  letI := D.core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore D.core.toCore
  let U := fixedSubmodule p ρ n
  letI : FiniteDimensional ℂ U := ha n
  let L := (l.comp U.subtype).toContinuousLinearMap
  let w := (InnerProductSpace.toDual ℂ U).symm L
  have he (v : U) : D.H w.val v.val = l v.val :=
    InnerProductSpace.toDual_symm_apply (x := v) (y := L)
  have avg (k : Module.Dual ℂ ρ.V)
      (hk : ∀ g ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ v, k (ρ.π g v) = k v)
      (v : ρ.V) : k (heckeAction p ρ (levelUnit p n) v) = k v := by
    rw [heckeAction_pair]
    calc
      _ = ∫ g, (levelUnit p n).val g * k v ∂haar p := by
        apply integral_congr_ae
        filter_upwards with g
        by_cases hg : g ∈ (SLZ.congruence p n).map (SLZ.toG p)
        · rw [hk g hg]
        rw [levelUnit, averagingIdempotent_apply, Set.indicator_of_notMem hg, zero_mul, zero_mul]
      _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]
  have hw (g) (hg : g ∈ (SLZ.congruence p n).map (SLZ.toG p)) (v) :
      D.H w.val (ρ.π g v) = D.H w.val v := by
    simpa only [w.property g hg] using D.inv w.val v g
  refine ⟨w.val, fun v => ?_⟩
  rw [← avg _ hw v, ← avg _ hl v]
  exact he ⟨_, by unfold U; rw [← heckeAction_levelUnit_range]; exact ⟨v, rfl⟩⟩

/-- Orthogonal projection splits an embedding into a unitary smooth representation. -/
theorem exists_retraction (ha : Admissible p ρ) (ht : IsTempered p σ)
    (A : ρ.π.IntertwiningMap σ.π) (hi : Function.Injective A) :
    ∃ P : σ.π.IntertwiningMap ρ.π, ∀ x, P (A x) = x := by
  obtain ⟨H, hh, hp, hg, _⟩ := ht
  let D : Form ρ := {
    H := fun x => (H (A x)).comp A.toLinearMap
    herm := fun x y => hh _ _
    pos := fun x hx => hp _ (fun h => hx (hi (h.trans (map_zero A).symm)))
    inv := by
      intro x y g
      change H (A (ρ.π g x)) (A (ρ.π g y)) = H (A x) (A y)
      rw [A.isIntertwining _ _ g, A.isIntertwining _ _ g, hg] }
  have hex (z : σ.V) : ∃ w, ∀ x, H (A x) (A w) = H (A x) z := by
    obtain ⟨n, hn⟩ := σ.smooth z
    obtain ⟨w, hw⟩ := D.represent ha ((H z).comp A.toLinearMap) n (by
      intro g h x
      change H z (A (ρ.π g x)) = H z (A x)
      rw [A.isIntertwining _ _ g]
      simpa only [hn g h] using hg z (A x) g)
    refine ⟨w, fun x => ?_⟩
    rw [← hh, ← hh z, show H (A w) (A x) = H z (A x) from hw x]
  choose P hP using hex
  have ext {v w : ρ.V} (h : ∀ x, H (A x) (A v) = H (A x) (A w)) : v = w := by
    apply hi
    apply sub_eq_zero.mp
    by_contra hn
    have he := h (v - w)
    rw [map_sub] at he
    exact (hp _ hn).ne' (by rw [map_sub, he, sub_self]; rfl)
  let L : σ.V →ₗ[ℂ] ρ.V := {
    toFun := P
    map_add' := by intros; apply ext; intro x; rw [hP, map_add A, map_add, map_add, hP, hP]
    map_smul' := by
      intro c z
      change P (c • z) = c • P z
      apply ext
      intro x
      rw [hP, map_smul A, map_smul, map_smul, hP] }
  refine ⟨L.intertwiningMap_of_isIntertwiningMap (ρ := σ.π) (σ := ρ.π) ?_,
    fun x => ext (hP (A x))⟩
  intro g z
  change P (σ.π g z) = ρ.π g (P z)
  apply ext
  intro x
  rw [hP, A.isIntertwining _ _ g, ← hg _ _ g⁻¹, ← hg (A x) (σ.π g _) g⁻¹,
    ← A.isIntertwining _ _ g⁻¹, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, Module.End.one_apply, hP]

private lemma nonzero_of_irreducible (hirr : IsIrreducible ρ.π) : ∃ v : ρ.V, v ≠ 0 := by
  have htop : (⊤ : Submodule ℂ ρ.V) ≠ ⊥ := fun h =>
    (top_ne_bot : (⊤ : Subrepresentation ρ.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  exact ⟨v, hv⟩

/-- An admissible unitary target contains at most countably many inequivalent
irreducibles. At each level the retractions separate the chosen vectors. -/
theorem countable_embedded_classes (ha : Admissible p σ) (ht : IsTempered p σ) :
    Set.Countable {π : temperedDual p | ∃ τ : TemperedRep p,
      Quotient.mk (temperedSetoid p) τ = π ∧ IsIrreducible τ.val.π ∧
        ∃ A : τ.val.π.IntertwiningMap σ.π, Function.Injective A} := by
  classical
  let S (n : ℕ) := {π : temperedDual p | ∃ τ : TemperedRep p,
    Quotient.mk (temperedSetoid p) τ = π ∧ IsIrreducible τ.val.π ∧
      ∃ (A : τ.val.π.IntertwiningMap σ.π) (v : τ.val.V),
        Function.Injective A ∧ v ≠ 0 ∧ A v ∈ fixedSubmodule p σ n}
  have hfin (n : ℕ) : (S n).Finite := by
    letI := ha n
    have aux (i : S n) : ∃ τ : TemperedRep p,
        Quotient.mk (temperedSetoid p) τ = i.val ∧ IsIrreducible τ.val.π ∧
          ∃ (A : τ.val.π.IntertwiningMap σ.π) (v : τ.val.V),
            Function.Injective A ∧ v ≠ 0 ∧ A v ∈ fixedSubmodule p σ n := i.property
    choose τ he hirr A v hi hv hfix using aux
    let w (i : S n) : fixedSubmodule p σ n := ⟨A i (v i), hfix i⟩
    have hw : LinearIndependent ℂ w := by
      apply linearIndependent_iff'.mpr
      intro s c h i hi'
      obtain ⟨P, hP⟩ := exists_retraction (τ i).property.2 ht (A i) (hi i)
      let L := P.toLinearMap.comp (fixedSubmodule p σ n).subtype
      have h' := congrArg L h
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi'] at h'
      · rw [map_smul, show L (w i) = v i from hP _] at h'
        exact (smul_eq_zero.mp h').resolve_right (hv i)
      intro j _ hji
      haveI := hirr j
      haveI := hirr i
      have hz : P.comp (A j) = 0 := by
        apply (IsIrreducible.bijective_or_eq_zero _).resolve_left
        intro hb
        apply hji
        apply Subtype.ext
        rw [← he, ← he]
        exact Quotient.sound ⟨(P.comp (A j)).ofBijective hb⟩
      rw [map_smul, show L (w j) = 0 from DFunLike.congr_fun hz (v j), smul_zero]
    exact hw.finite
  refine (Set.countable_iUnion (fun n => (hfin n).countable)).mono ?_
  rintro _ ⟨τ, rfl, hirr, A, hi⟩
  obtain ⟨v, hv⟩ := nonzero_of_irreducible hirr
  obtain ⟨n, hn⟩ := σ.smooth (A v)
  exact Set.mem_iUnion.mpr ⟨n, τ, rfl, hirr, A, v, hi, hv, hn⟩

end PlancherelAtom

namespace PrincipalSeries

open TopologicalSpace

/-- Self-inverse characters are determined by one sign and a clopen subset
of the compact unit sphere. No enumeration of square classes is needed. -/
theorem countable_selfInverse (p : ℕ) [Fact p.Prime] :
    Set.Countable {χ : UnitaryChar p | χ = χ⁻¹} := by
  classical
  let X := ↥(Metric.sphere (0 : ℚ_[p]) 1)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  let t := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hn (x : X) : x.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero)
  let u (x : X) := Units.mk0 x.val (hn x)
  have hu : Continuous u :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.inv₀ hn⟩
  let S := {χ : UnitaryChar p | χ = χ⁻¹}
  have sign (χ : S) (a : ℚ_[p]ˣ) : χ.val a = 1 ∨ χ.val a = -1 := by
    have h : χ.val a = (χ.val a)⁻¹ := DFunLike.congr_fun χ.property a
    have he : (χ.val a : ℂ) ^ 2 = 1 := by
      rw [← Circle.coe_pow, sq, mul_eq_one_iff_eq_inv.mpr h, Circle.coe_one]
    exact (sq_eq_one_iff.mp he).imp (fun h => Circle.ext h) (fun h => Circle.ext h)
  let C (χ : S) : Clopens X := ⟨{x | χ.val (u x) = 1}, by
    have hc := χ.val.continuous.comp hu
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    have he : {x | χ.val (u x) = 1} = {x | χ.val (u x) ≠ -1} := by
      ext x
      have hn' : (1 : Circle) ≠ -1 := by
        intro h
        have : (1 : ℂ) = -1 := congrArg Subtype.val h
        norm_num at this
      rcases sign χ (u x) with h | h <;> simp [h, hn', Ne.symm hn']
    rw [he]
    exact isOpen_ne_fun hc continuous_const⟩
  let code (χ : S) := (decide (χ.val t = 1), C χ)
  have hi : Function.Injective code := by
    intro χ ψ h
    have eq (a : ℚ_[p]ˣ) (he : χ.val a = 1 ↔ ψ.val a = 1) : χ.val a = ψ.val a := by
      by_cases hx : χ.val a = 1
      · exact hx.trans (he.mp hx).symm
      exact ((sign χ a).resolve_left hx).trans
        ((sign ψ a).resolve_left (mt he.mpr hx)).symm
    have ht : χ.val t = ψ.val t := eq _ (by simpa [code] using congrArg Prod.fst h)
    apply Subtype.ext
    ext a
    let m := (a : ℚ_[p]).valuation
    have he : ‖(a : ℚ_[p])‖ = (p : ℝ) ^ (-m) := Padic.norm_eq_zpow_neg_valuation a.ne_zero
    have ht' : ‖((t ^ m : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-m) := by
      rw [Units.val_zpow_eq_zpow_val]
      exact Padic.norm_p_zpow m
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    let x : X := ⟨((a / t ^ m : ℚ_[p]ˣ) : ℚ_[p]), mem_sphere_zero_iff_norm.mpr (by
      rw [Units.val_div_eq_div_val, norm_div, he, ht', div_self (by positivity)])⟩
    have hx : χ.val (u x) = ψ.val (u x) :=
      eq _ (show x ∈ C χ ↔ x ∈ C ψ from by rw [show C χ = C ψ from congrArg Prod.snd h])
    rw [show u x = a / t ^ m from Units.ext rfl, map_div, map_div, map_zpow, map_zpow,
      ht, div_left_inj] at hx
    rw [hx]
  exact hi.countable

namespace OpenCell

open Matrix

/- The coordinate formulas and boundedness argument follow the private lemmas
of `PrincipalSeriesIntertwining`. Here we need the actual orbit sum, its
cardinality and its value under the functional, also for a dilated vector. -/
variable {χ : UnitaryChar p}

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

private theorem orbit_finset (f : V χ) (R : ℝ) :
    ∃ s : Finset (V χ), ∀ v, v ∈ s ↔ ∃ x : ℚ_[p], ‖x‖ ≤ R ∧ ρ χ (upper x) f = v := by
  classical
  have hc : Continuous (upper (p := p)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  let B := Metric.closedBall (0 : ℚ_[p]) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf := ((orbit_locallyConstant p (principalSeries p χ) f).comp_continuous
    (hc.comp (continuous_subtype_val (p := fun x => x ∈ B)))).range_finite
  refine ⟨hf.toFinset, fun v => ?_⟩
  refine (show v ∈ hf.toFinset ↔ ∃ x : B, ρ χ (upper x.val) f = v from
    hf.mem_toFinset).trans ?_
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, by simpa only [B, Metric.mem_closedBall, dist_zero_right] using x.property, rfl⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨⟨x, by simpa [B] using hx⟩, rfl⟩

private theorem ball_sum (L : V χ →ₗ[ℂ] ℂ)
    (hL : ∀ (y : ℚ_[p]) v, L (ρ χ (upper y) v) = L v)
    (f : V χ) (h : ev 1 f = 0) {R : ℝ} (hr : 0 < R)
    (hb : ∀ x : ℚ_[p], ev (cell x) f ≠ 0 → ‖x‖ ≤ R) :
    ∃ s : Finset (V χ), s.Nonempty ∧
      (∀ v ∈ s, ∃ x : ℚ_[p], ρ χ (upper x) f = v) ∧
      L (∑ v ∈ s, v) = s.card * L f ∧ ev 1 (∑ v ∈ s, v) = 0 ∧
      ∀ x : ℚ_[p], ev (cell x) (∑ v ∈ s, v) =
        if ‖x‖ ≤ R then ev (cell 0) (∑ v ∈ s, v) else 0 := by
  classical
  obtain ⟨s, hs⟩ := orbit_finset f R
  let u := ∑ v ∈ s, v
  refine ⟨s, ⟨_, (hs _).mpr ⟨0, by simpa using hr.le, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, hx⟩ := (hs v).mp hv
    exact ⟨x, hx⟩
  · rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨x, _, rfl⟩ := (hs v).mp hv
    exact hL x f
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨x, _, rfl⟩ := (hs v).mp hv
    rw [ev_upper, h]
  intro x
  change ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0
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

/-- Compare a ball section with the sum of translates of a contracted ball.
The integer k counts translates containing the origin. -/
private theorem dilation (L : V χ →ₗ[ℂ] ℂ)
    (hL : ∀ (y : ℚ_[p]) v, L (ρ χ (upper y) v) = L v)
    (ht : ∀ (b : B p) v, L (ρ χ b.val v) = inducingChar p χ b * L v)
    {R : ℝ} (hr : 0 < R) (u : V χ) (hu : ev 1 u = 0) (hn : L u ≠ 0)
    (hb : ∀ x : ℚ_[p], ev (cell x) u = if ‖x‖ ≤ R then ev (cell 0) u else 0)
    (a : ℚ_[p]ˣ) (ha : ‖(a : ℚ_[p])‖ ≤ 1) :
    ∃ m k : ℕ, 0 < m ∧
      (m : ℂ) * inducingChar p χ (tor a) = k * inducingChar p χ (tor a⁻¹) := by
  classical
  let f := ρ χ (tor a).val u
  let d := inducingChar p χ (tor a⁻¹)
  have hf : ev 1 f = 0 := by unfold f; rw [ev_one, hu, mul_zero]
  have he (x : ℚ_[p]) :
      ev (cell x) f = d * (if ‖x / (a : ℚ_[p]) ^ 2‖ ≤ R then ev (cell 0) u else 0) := by
    unfold f
    rw [ev_act, cell_tor, ev_left, hb]
  have hs (x : ℚ_[p]) (hx : ev (cell x) f ≠ 0) : ‖x‖ ≤ R := by
    rw [he] at hx
    split at hx
    next h =>
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr a.ne_zero) 2)] at h
      exact h.trans (mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _) ha))
    simp at hx
  obtain ⟨s, hne, horb, hl, h1, hball⟩ := ball_sum L hL f hf hr hs
  let t := s.filter (fun v => ev (cell 0) v ≠ 0)
  let c := (t.card : ℂ) * d
  have h0 : ev (cell 0) (∑ v ∈ s, v) = c * ev (cell 0) u := by
    rw [map_sum, ← Finset.sum_filter_of_ne (p := fun v => ev (cell 0) v ≠ 0)
      (fun v _ h => h)]
    unfold c
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hv, hnv⟩ := Finset.mem_filter.mp hv
    obtain ⟨x, rfl⟩ := horb v hv
    rw [ev_act, cell_upper, zero_add, he] at hnv ⊢
    split at hnv
    next hx => rw [if_pos hx]
    simp at hnv
  have heq : (∑ v ∈ s, v) = c • u := by
    apply sub_eq_zero.mp
    apply cell_ext
    · rw [map_sub, map_smul, h1, hu, smul_zero, sub_self]
    intro x
    rw [map_sub, map_smul, smul_eq_mul, hball, h0, hb x]
    split <;> simp
  refine ⟨s.card, t.card, hne.card_pos, mul_right_cancel₀ hn ?_⟩
  rw [heq, map_smul, smul_eq_mul, show f = ρ χ (tor a).val u from rfl, ht,
    ← mul_assoc] at hl
  exact hl.symm

/-- On the open cell, the torus acts through the inverse parameter up
to positive factors. Taking norms cancels these factors in the dilation
identity, leaving equality of the two unitary character values. -/
private theorem selfInverse_of_functional (L : V χ →ₗ[ℂ] ℂ)
    (hL : ∀ (y : ℚ_[p]) v, L (ρ χ (upper y) v) = L v)
    (ht : ∀ (b : B p) v, L (ρ χ b.val v) = inducingChar p χ b * L v)
    (f : V χ) (h : ev 1 f = 0) (hn : L f ≠ 0) : χ = χ⁻¹ := by
  obtain ⟨R, hr, hb⟩ := bounded_cell f h
  obtain ⟨s, hs, _, hl, h1, hball⟩ := ball_sum L hL f h hr hb
  have hn' : L (∑ v ∈ s, v) ≠ 0 := by
    rw [hl]
    exact mul_ne_zero (by exact_mod_cast hs.card_pos.ne') hn
  have aux (a : ℚ_[p]ˣ) (ha : ‖(a : ℚ_[p])‖ ≤ 1) : χ a = χ a⁻¹ := by
    obtain ⟨m, k, hm, he⟩ := dilation L hL ht hr _ h1 hn' hball a ha
    have hu (b : ℚ_[p]ˣ) : borelUnit p (tor b) = b := (torusEquiv p).apply_symm_apply _
    simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, sqrt_modularCharacter, hu] at he
    rw [mul_left_comm, mul_left_comm (k : ℂ)] at he
    have he' := congrArg Norm.norm he
    simp only [norm_mul, Circle.norm_coe, one_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_norm] at he'
    have e : (m : ℂ) * (‖(a : ℚ_[p])‖ : ℂ) = k * (‖(↑a⁻¹ : ℚ_[p])‖ : ℂ) := by
      exact_mod_cast he'
    rw [← e] at he
    apply Circle.ext
    exact mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast hm.ne')
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero))) he
  apply DFunLike.ext
  intro a
  change χ a = (χ a)⁻¹
  rw [← map_inv]
  rcases le_total ‖(a : ℚ_[p])‖ 1 with ha | ha
  · exact aux a ha
  simpa only [inv_inv] using (aux a⁻¹ (by
    rw [Units.val_inv_eq_inv_val, norm_inv]; exact inv_le_one_of_one_le₀ ha)).symm

/-- A nontrivial equivariant projection gives a second Borel functional
which does not vanish on the kernel of evaluation at the identity. -/
private theorem selfInverse_of_projection (E : (ρ χ).IntertwiningMap (ρ χ))
    (w z : V χ) (hw : w ≠ 0) (hz : z ≠ 0) (hew : E w = w) (hez : E z = 0) :
    χ = χ⁻¹ := by
  let L := (ev 1 (χ := χ)).comp E.toLinearMap
  have he (g : G p) (v : V χ) : L (ρ χ g v) = ev 1 (ρ χ g (E v)) :=
    congrArg (ev 1) (E.isIntertwining _ _ g v)
  have aux (v : V χ) (hv : v ≠ 0) : ∃ g, ev g v ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext h))
  obtain ⟨x, hx⟩ := aux w hw
  obtain ⟨y, hy⟩ := aux z hz
  apply selfInverse_of_functional L (fun b v => by rw [he, ev_upper]; rfl)
    (fun b v => by rw [he, ev_one]; rfl) (ρ χ x w - (ev x w / ev y z) • ρ χ y z)
  · rw [map_sub, map_smul, smul_eq_mul, ev_act, ev_act, one_mul, one_mul,
      div_mul_cancel₀ _ hy, sub_self]
  rw [map_sub, map_smul, he, he, hew, hez, map_zero, map_zero, smul_zero, sub_zero,
    ev_act, one_mul]
  exact hx

end OpenCell

open OpenCell PlancherelAtom in
/-- A proper nonzero admissible subrepresentation forces a self-inverse
parameter. The target's temperedness is used to split the inclusion. -/
theorem selfInverse_of_proper_embedding {χ : UnitaryChar 2} {σ : SmoothRep 2}
    (ha : Admissible 2 σ) (A : σ.π.IntertwiningMap (principalSeries 2 χ).π)
    (hi : Function.Injective A) (hn : ¬ Function.Surjective A) (v : σ.V) (hv : v ≠ 0) :
    χ = χ⁻¹ := by
  obtain ⟨P, hP⟩ := exists_retraction ha (principalSeries_isTemperedCoeff χ) A hi
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨y, hy⟩ := hn
  refine selfInverse_of_projection (A.comp P) (A v) (y - A (P y))
    (fun h => hv (hi (h.trans (map_zero A).symm)))
    (fun h => hy (P y) (sub_eq_zero.mp h).symm) ?_ ?_
  · exact congrArg A (hP v)
  change A (P (y - A (P y))) = 0
  rw [map_sub, hP, sub_self, map_zero]

end PrincipalSeries

/-- Countably many parameters suffice, each with only countably many
irreducible subrepresentations up to equivalence. -/
theorem properUnitaryConstituentClasses_countable :
    properUnitaryConstituentClasses.Countable := by
  refine (Set.Countable.biUnion (PrincipalSeries.countable_selfInverse 2)
    (fun χ _ => PlancherelAtom.countable_embedded_classes (principalSeries_admissible 2 χ)
      (principalSeries_isTemperedCoeff χ))).mono ?_
  rintro _ ⟨σ, rfl, hirr, χ, _, A, hi, hn⟩
  obtain ⟨v, hv⟩ := PlancherelAtom.nonzero_of_irreducible hirr
  exact Set.mem_iUnion₂.mpr ⟨χ, PrincipalSeries.selfInverse_of_proper_embedding
    σ.property.2 A hi hn v hv, σ, rfl, hirr, A, hi⟩

/-- The proper unitary constituents have Plancherel mass zero. -/
theorem properUnitaryConstituentsNull : ProperUnitaryConstituentsNull := by
  intro ν hν
  rw [← Set.biUnion_of_singleton properUnitaryConstituentClasses]
  exact (measure_biUnion_null_iff properUnitaryConstituentClasses_countable).mpr
    fun _ hπ => hν.properUnitary_singleton_null hπ

theorem exceptionalBorelClassesNull : ExceptionalBorelClassesNull :=
  exceptionalBorelClassesNull_iff.mpr properUnitaryConstituentsNull

/-- Every set of irreducible classes outside both the discrete series and
the full unitary principal series is null. No measurability premise is needed. -/
theorem IsPlancherelMeasure.measure_zero_of_irreducible_disjoint_temperedSupport
    {ν : Measure (temperedDual 2)} (hν : IsPlancherelMeasure 2 ν)
    {s : Set (temperedDual 2)} (hi : s ⊆ irreducibleTemperedClasses)
    (hd : Disjoint s temperedSupport) : ν s = 0 := by
  apply measure_mono_null _ (properUnitaryConstituentsNull ν hν)
  rw [← irreducibleTemperedClasses_diff_eq_properUnitary]
  exact fun _ hx => ⟨hi hx, Set.disjoint_left.mp hd hx⟩

/-- Concentration for this particular measure suffices for exhaustion. -/
theorem IsPlancherelMeasure.measure_compl_temperedSupport_eq_zero
    {ν : Measure (temperedDual 2)} (hν : IsPlancherelMeasure 2 ν)
    (hc : ν irreducibleTemperedClassesᶜ = 0) : ν temperedSupportᶜ = 0 :=
  (measure_compl_temperedSupport_eq_zero_iff ν hc).mpr (properUnitaryConstituentsNull ν hν)

end PadicPlancherelSL2.G
