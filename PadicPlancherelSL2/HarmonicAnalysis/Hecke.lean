/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.CongruenceTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Haar measure and the Hecke algebra of `SL₂(ℚ_p)`

Harmonic analysis on `G = SL₂(ℚ_p)` takes place in the **Hecke algebra**
`H(G) = C_c^∞(G)` of locally constant, compactly supported functions
`f : G → ℂ`, with convolution
$
  (f₁ * f₂)(g) = \int_G f₁(x)\, f₂(x^{-1} g)\, dx
$
against a fixed Haar measure `dx`.  Because `G` is td-lc, "smooth" means locally
constant, and every `f ∈ H(G)` is `K'`-bi-invariant for some open compact
subgroup `K' ≤ K`.

The Plancherel formula is a spectral decomposition of the linear functional
`f ↦ f(1)` on `H(G)`.
-/

namespace PadicPlancherelSL2
open MeasureTheory Set TopologicalSpace
open scoped Pointwise ENNReal
variable (p : ℕ) [Fact p.Prime]
namespace G

noncomputable instance measurableSpace : MeasurableSpace (G p) := borel (G p)
instance borelSpace : BorelSpace (G p) := ⟨rfl⟩

theorem isCompact_K : IsCompact (K p : Set (G p)) := by
  rw [K, MonoidHom.range_eq_map]
  exact SLZ.isCompact_map_of_congruence_le p (n := 0) le_top

theorem isOpen_K : IsOpen (K p : Set (G p)) := by
  rw [K, MonoidHom.range_eq_map]
  exact SLZ.isOpen_map_of_congruence_le p (n := 0) le_top

/-- The compact open set used to normalize Haar measure. -/
noncomputable def maximalCompact : PositiveCompacts (G p) :=
  ⟨⟨K p, isCompact_K p⟩, by
    change (interior (K p : Set (G p))).Nonempty
    rw [(isOpen_K p).interior_eq]
    exact ⟨1, (K p).one_mem⟩⟩

/-- Left Haar measure normalized by vol(K) = 1. -/
noncomputable def haar : Measure (G p) := Measure.haarMeasure (maximalCompact p)

instance haar_isHaarMeasure : (haar p).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

@[simp] theorem haar_K : haar p (K p : Set (G p)) = 1 :=
  Measure.haarMeasure_self (K₀ := maximalCompact p)

/-- A finite-index open subgroup of K has reciprocal-index volume in G. -/
theorem haar_map_eq_inv_index (J : Subgroup (SLZ p)) [J.FiniteIndex]
    {n : ℕ} (hJ : SLZ.congruence p n ≤ J) :
    haar p (J.map (SLZ.toG p) : Set (G p)) = (J.index : ℝ≥0∞)⁻¹ := by
  obtain ⟨s, hs, _⟩ := J.exists_isComplement_left 1
  haveI : Finite s := hs.finite_left_iff.mpr inferInstance
  let U := (J.map (SLZ.toG p) : Set (G p))
  have hu : MeasurableSet U := (SLZ.isOpen_map_of_congruence_le p hJ).measurableSet
  have hd : Pairwise (fun a b : s => Disjoint (SLZ.toG p a.val • U) (SLZ.toG p b.val • U)) := by
    intro a b hab
    dsimp only [U]
    rw [Subgroup.coe_map, ← Set.image_smul_distrib, ← Set.image_smul_distrib]
    exact Set.disjoint_image_of_injective (SLZ.toG_injective p)
      (hs.pairwiseDisjoint_smul a.property b.property (Subtype.val_injective.ne hab))
  have he : (⋃ a : s, SLZ.toG p a.val • U) = (K p : Set (G p)) := by
    simp only [U, Subgroup.coe_map, ← Set.image_smul_distrib, ← Set.image_iUnion]
    rw [Set.iUnion_subtype, Set.iUnion_smul_set]
    change SLZ.toG p '' (s * (J : Set (SLZ p))) = _
    rw [hs.mul_eq, Set.image_univ]
    rfl
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  calc
    (J.index : ℝ≥0∞) * haar p U = ∑' a : s, haar p (SLZ.toG p a.val • U) := by
      simp [measure_smul, hs.encard_left]
    _ = haar p (K p : Set (G p)) := by
      rw [← measure_iUnion hd (fun a => hu.const_smul (SLZ.toG p a.val)), he]
    _ = 1 := haar_K p

instance secondCountable : SecondCountableTopology (G p) := by
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

instance haar_sFinite : SFinite (haar p) := by
  letI := locallyCompact p
  infer_instance

/-- Complex test functions with compact support. -/
noncomputable def testFunctions : Submodule ℂ (G p → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := by
    rintro f g ⟨hf, hfc⟩ ⟨hg, hgc⟩
    exact ⟨hf.add hg, hfc.add hgc⟩
  smul_mem' := by
    rintro c f ⟨hf, hfc⟩
    exact ⟨hf.comp (fun z : ℂ => c * z), HasCompactSupport.smul_left (f := fun _ => c) hfc⟩

/-- The space of test functions equipped below with convolution. -/
abbrev HeckeAlgebra := ↥(testFunctions p)

/-- Evaluation at the identity. -/
noncomputable def evalOne : HeckeAlgebra p →ₗ[ℂ] ℂ where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Filter Topology in
/-- Every test function is bi-invariant under a sufficiently deep congruence subgroup. -/
theorem exists_biinvariant (f : HeckeAlgebra p) :
    ∃ n : ℕ, ∀ u ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ x : G p,
      f.val (u * x) = f.val x ∧ f.val (x * u) = f.val x := by
  have hf : IsLocallyConstant f.val ∧ HasCompactSupport f.val := f.property
  let S : Set (G p × G p) := {z | f.val (z.2 * z.1) = f.val z.1 ∧
    f.val (z.1 * z.2) = f.val z.1}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have he := (IsLocallyConstant.iff_eventually_eq f.val).mp hf.1
    have hl : Continuous (fun w : G p × G p => w.2 * w.1) := by fun_prop
    have hr : Continuous (fun w : G p × G p => w.1 * w.2) := by fun_prop
    filter_upwards [(hl.tendsto z).eventually (he _), (hr.tendsto z).eventually (he _),
      (continuous_fst.tendsto z).eventually (he _)] with w h₁ h₂ h₃
    exact ⟨h₁.trans (hz.1.trans h₃.symm), h₂.trans (hz.2.trans h₃.symm)⟩
  have hs : tsupport f.val ×ˢ ({1} : Set (G p)) ⊆ S := by
    rintro ⟨x, u⟩ ⟨_, hu⟩
    change u = 1 at hu
    simp [S, hu]
  obtain ⟨U, V, _, hv, hx, hv1, hUV⟩ :=
    generalized_tube_lemma hf.2.isCompact isCompact_singleton ho hs
  obtain ⟨n, _, hn⟩ := (SLZ.congruence_basis p).mem_iff.mp
    (hv.mem_nhds (hv1 (Set.mem_singleton _)))
  have htest (x : G p) (h : f.val x ≠ 0) (u : G p)
      (hu : u ∈ (SLZ.congruence p n).map (SLZ.toG p)) : (x,u) ∈ S :=
    hUV ⟨hx (subset_tsupport _ h), hn hu⟩
  refine ⟨n, fun u hu x => ?_⟩
  by_cases h : f.val x = 0
  · constructor
    · by_contra h'
      rw [h] at h'
      exact h' (by simpa [h] using (htest _ h' _ (Subgroup.inv_mem _ hu)).1.symm)
    · by_contra h'
      rw [h] at h'
      exact h' (by simpa [h] using (htest _ h' _ (Subgroup.inv_mem _ hu)).2.symm)
  · exact htest _ h _ hu

theorem HeckeAlgebra.locallyConstant (f : HeckeAlgebra p) : IsLocallyConstant f.val :=
  (show IsLocallyConstant f.val ∧ HasCompactSupport f.val from f.property).1

theorem HeckeAlgebra.compactSupport (f : HeckeAlgebra p) : HasCompactSupport f.val :=
  (show IsLocallyConstant f.val ∧ HasCompactSupport f.val from f.property).2

/-- Convolution uses the normalized left Haar measure. -/
noncomputable def convolutionFun (f g : HeckeAlgebra p) (x : G p) : ℂ :=
  ∫ y, f.val y * g.val (y⁻¹ * x) ∂haar p

theorem convolutionFun_integrable (f g : HeckeAlgebra p) (x : G p) :
    Integrable (fun y => f.val y * g.val (y⁻¹ * x)) (haar p) := by
  have hf := (f.locallyConstant p).continuous
  have hg := (g.locallyConstant p).continuous
  have hc : Continuous (fun y : G p => f.val y * g.val (y⁻¹ * x)) :=
    hf.mul (hg.comp (continuous_inv.mul continuous_const))
  apply hc.integrable_of_hasCompactSupport
  exact (f.compactSupport p).mul_right (f' := fun y => g.val (y⁻¹ * x))

open Filter Topology in
theorem convolutionFun_locallyConstant (f g : HeckeAlgebra p) :
    IsLocallyConstant (convolutionFun p f g) := by
  obtain ⟨n, hn⟩ := exists_biinvariant p g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : Tendsto (fun z => x⁻¹ * z) (𝓝 x) (𝓝 1) := by
    simpa using (show Continuous (fun z => x⁻¹ * z) by fun_prop).tendsto x
  filter_upwards [ht (SLZ.congruence_mem_nhds p n)] with z hz
  unfold convolutionFun
  apply integral_congr_ae
  filter_upwards with y
  have he := (hn (x⁻¹ * z) hz (y⁻¹ * x)).2
  rw [← mul_assoc, mul_inv_cancel_right] at he
  rw [he]

theorem convolutionFun_compactSupport (f g : HeckeAlgebra p) :
    HasCompactSupport (convolutionFun p f g) := by
  apply HasCompactSupport.intro ((f.compactSupport p).isCompact.mul (g.compactSupport p).isCompact)
  intro x hx
  have hz (y : G p) : f.val y * g.val (y⁻¹ * x) = 0 := by
    by_contra h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
    exact hx (Set.mem_mul.mpr ⟨y, subset_tsupport _ h₁, y⁻¹ * x, subset_tsupport _ h₂,
      mul_inv_cancel_left _ _⟩)
  simp [convolutionFun, hz]

/-- Convolution as an operation on test functions. -/
noncomputable def conv (f g : HeckeAlgebra p) : HeckeAlgebra p :=
  ⟨convolutionFun p f g, convolutionFun_locallyConstant p f g, convolutionFun_compactSupport p f g⟩

theorem conv_apply (f g : HeckeAlgebra p) (x : G p) :
    (conv p f g).val x = ∫ y, f.val y * g.val (y⁻¹ * x) ∂haar p := rfl

private theorem integrable_triple (f g h : HeckeAlgebra p) (x : G p) :
    Integrable (Function.uncurry (fun y z : G p =>
      f.val z * g.val (z⁻¹ * y) * h.val (y⁻¹ * x))) ((haar p).prod (haar p)) := by
  have hf := (f.locallyConstant p).continuous
  have hg := (g.locallyConstant p).continuous
  have hh := (h.locallyConstant p).continuous
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((hf.comp continuous_snd).mul
      (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hh.comp (continuous_fst.inv.mul continuous_const))
  have hcf := (f.compactSupport p).isCompact
  apply HasCompactSupport.of_support_subset_isCompact
    ((hcf.mul (g.compactSupport p).isCompact).prod hcf)
  rintro ⟨y, z⟩ hn
  change f.val z * g.val (z⁻¹ * y) * h.val (y⁻¹ * x) ≠ 0 at hn
  obtain ⟨hz, hy⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1
  exact ⟨Set.mem_mul.mpr ⟨z, subset_tsupport _ hz, z⁻¹ * y, subset_tsupport _ hy,
    mul_inv_cancel_left _ _⟩, subset_tsupport _ hz⟩

/-- Associativity follows by Fubini and the left translation y = z w. -/
theorem heckeAlgebra_assoc (f g h : HeckeAlgebra p) :
    conv p (conv p f g) h = conv p f (conv p g h) := by
  apply Subtype.ext
  funext x
  simp only [conv_apply]
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (integrable_triple p f g h x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_const_mul, ← integral_mul_left_eq_self
    (fun y => f.val z * g.val (z⁻¹ * y) * h.val (y⁻¹ * x)) z]
  simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

/-- Complex bilinear multiplication on the test-function space. -/
noncomputable def convolution :
    HeckeAlgebra p →ₗ[ℂ] HeckeAlgebra p →ₗ[ℂ] HeckeAlgebra p := by
  refine LinearMap.mk₂ ℂ (conv p) ?_ ?_ ?_ ?_
  · intro f g h
    apply Subtype.ext
    funext x
    simp only [conv_apply, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (convolutionFun_integrable p f h x) (convolutionFun_integrable p g h x)
  · intro c f g
    apply Subtype.ext
    funext x
    simp only [conv_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
  · intro f g h
    apply Subtype.ext
    funext x
    simp only [conv_apply, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (convolutionFun_integrable p f g x) (convolutionFun_integrable p f h x)
  · intro c f g
    apply Subtype.ext
    funext x
    simp only [conv_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ c, integral_const_mul]

theorem convolution_apply (f g : HeckeAlgebra p) :
    convolution p f g = conv p f g := rfl

end G

end PadicPlancherelSL2
