/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Hilbert completion of a smooth compact induction

The invariant Hermitian form `SmoothCharacter.pair` is positive definite
(`pair_pos`), conjugate-symmetric (`pair_conj`), and linear in its second argument
(`pair` lands in the dual).  Hence it is a genuine inner product on the smooth
induction space `D.V`, packaged here as an `InnerProductSpace.Core`.

With `open scoped PairNorm`, the completion of `D.V` carries the strongly continuous
unitary representation `D.completionRep`. Under `D.SelfIntertwining`, the matrix
coefficients of all completed vectors belong to Haar L²
(`completion_coefficient_memLp`). Schur orthogonality gives the norm identity
`norm_completion_coefficient` needed to pass from smooth vectors to the completion.

## Relation to the left regular representation

Mathlib's `Representation.leftRegular` acts on finitely supported functions.
Here the left translations on Haar L² are `MeasureTheory.Lp.compMeasurePreservingₗᵢ`
applied to `MeasureTheory.measurePreserving_mul_left` at the inverse group element.
We construct a complex linear isometry `regularEmbedding` with closed range and prove
`regularEmbedding_intertwines` and the pointwise `completion_coefficient_eq_regular`.

A general bridge to weak containment would say that for a locally compact second
countable group with left Haar measure and a strongly continuous unitary representation
π on a complex Hilbert space, square-integrability of every coefficient implies weak
containment in the left regular representation λ. For this example it would suffice
to have the criterion that an isometry T satisfying Tπ(a) = λ(a)T for every a yields
the integrated operator bound ‖π(f)‖ ≤ ‖λ(f)‖ for every compactly supported continuous
f. We do not formalize integrated operators, weak containment or reduced group
C\*-algebra factorization here.
-/

namespace PadicPlancherelSL2.SLZ

open MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime] (D : SmoothCharacter p)

/-- The invariant positive form `pair` as an inner-product-space core on the smooth
induction space `D.V` (conjugate-linear in the first argument, linear in the second). -/
@[implicit_reducible] noncomputable def innerCore : InnerProductSpace.Core ℂ D.V where
  inner w f := D.pair w f
  conj_inner_symm x y := D.pair_conj y x
  re_inner_nonneg x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [(D.pair 0).map_zero]; simp
    · exact (D.pair_pos x hx).le
  add_left x y z := by
    rw [← D.pair_conj, (D.pair z).map_add, map_add, D.pair_conj, D.pair_conj]
  smul_left x y r := by
    rw [← D.pair_conj, map_smul, smul_eq_mul, map_mul, D.pair_conj]
  definite x hx := by
    by_contra hne
    have hp := D.pair_pos x hne
    rw [hx] at hp
    simp at hp

/-- The norm on `D.V` induced by the positive-definite form `pair`. -/
@[implicit_reducible] noncomputable def pairNormedAddCommGroup : NormedAddCommGroup D.V :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ D.V _ _ _ (innerCore D)

/-- **Completion, brick 1.** Positivity of `pair` makes the induced seminorm a genuine
norm, so the canonical map from the smooth induction `D.V` into its Hilbert-space
completion is injective — no vectors are collapsed. -/
theorem coe_injective :
    letI := pairNormedAddCommGroup D
    Function.Injective ((↑) : D.V → UniformSpace.Completion D.V) := by
  letI := pairNormedAddCommGroup D
  exact UniformSpace.Completion.coe_injective D.V

namespace SmoothCharacter

open UniformSpace

scoped[PairNorm] attribute [instance] PadicPlancherelSL2.SLZ.pairNormedAddCommGroup
open scoped PairNorm

/-- The pre-Hilbert structure inducing the pair norm on the smooth induction. -/
@[implicit_reducible] noncomputable def pairInnerProductSpace : InnerProductSpace ℂ D.V :=
  InnerProductSpace.ofCore (innerCore D).toCore

scoped[PairNorm] attribute [instance] PadicPlancherelSL2.SLZ.SmoothCharacter.pairInnerProductSpace

/-- Right translation preserves the pair norm by invariance of the inner product. -/
noncomputable def pairIsometry (g : G p) : D.V →ₗᵢ[ℂ] D.V :=
  LinearMap.isometryOfInner (D.ρ g) (fun w f => D.pair_act w f g)

theorem norm_act (g : G p) (f : D.V) : ‖D.ρ g f‖ = ‖f‖ :=
  (D.pairIsometry g).norm_map f

/-- The linear isometry on the Hilbert completion induced by right translation. -/
noncomputable def completionIsometry (g : G p) : Completion D.V →ₗᵢ[ℂ] Completion D.V where
  toLinearMap := (D.pairIsometry g).toContinuousLinearMap.completion.toLinearMap
  norm_map' := (D.pairIsometry g).isometry.completion_map.norm_map_of_map_zero
    (map_zero (D.pairIsometry g).toContinuousLinearMap.completion)

@[simp] theorem completionIsometry_coe (g : G p) (f : D.V) :
    D.completionIsometry g f = (↑(D.ρ g f) : Completion D.V) :=
  ContinuousLinearMap.completion_apply_coe (D.pairIsometry g).toContinuousLinearMap f

-- Check the group laws on the dense subspace of smooth vectors.
private noncomputable def completionAction :
    G p →* (Completion D.V →ₗᵢ[ℂ] Completion D.V) where
  toFun := D.completionIsometry
  map_one' := by
    apply DFunLike.coe_injective
    refine Completion.ext (D.completionIsometry 1).continuous continuous_id fun f => ?_
    rw [completionIsometry_coe, map_one, Module.End.one_apply]
    rfl
  map_mul' g h := by
    apply DFunLike.coe_injective
    refine Completion.ext (D.completionIsometry (g * h)).continuous
      ((D.completionIsometry g).continuous.comp (D.completionIsometry h).continuous) fun f => ?_
    change D.completionIsometry (g * h) f = D.completionIsometry g (D.completionIsometry h f)
    rw [completionIsometry_coe, completionIsometry_coe, completionIsometry_coe, map_mul,
      Module.End.mul_apply]

/-- The unitary representation on the Hilbert completion. Translation by `g⁻¹` supplies
a preimage of each vector under translation by `g`. -/
noncomputable def completionRep :
    G p →* (Completion D.V ≃ₗᵢ[ℂ] Completion D.V) where
  toFun g := LinearIsometryEquiv.ofSurjective (D.completionAction g) fun x =>
    ⟨D.completionAction g⁻¹ x, by
      change (D.completionAction g * D.completionAction g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl⟩
  map_one' := LinearIsometryEquiv.ext fun x =>
    DFunLike.congr_fun (map_one D.completionAction) x
  map_mul' g h := LinearIsometryEquiv.ext fun x =>
    DFunLike.congr_fun (map_mul D.completionAction g h) x

/-- The canonical embedding intertwines the smooth and completed representations. -/
@[simp] theorem completionRep_coe (g : G p) (f : D.V) :
    D.completionRep g f = (↑(D.ρ g f) : Completion D.V) :=
  D.completionIsometry_coe g f

theorem completionRep_inner (g : G p) (x y : Completion D.V) :
    inner ℂ (D.completionRep g x) (D.completionRep g y) = inner ℂ x y :=
  (D.completionRep g).inner_map_map x y

/-- Strong continuity follows by approximating a vector by one with locally constant orbit.
Isometry makes the approximation error uniform in the group element. -/
theorem continuous_completionRep (x : Completion D.V) :
    Continuous (fun g => D.completionRep g x) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  obtain ⟨f, hf⟩ := Completion.denseRange_coe.exists_dist_lt x (half_pos hε)
  have hl : IsLocallyConstant (fun a => D.ρ a f) :=
    G.SmoothRep.orbit_locallyConstant p (compactInduction p D.J D.data) f
  filter_upwards [hl.eventually_eq g] with a ha
  have he : D.completionRep a f = D.completionRep g f := by
    rw [completionRep_coe, completionRep_coe, ha]
  refine (dist_triangle _ (D.completionRep a f) _).trans_lt ?_
  rw [(D.completionRep a).isometry.dist_eq, he, (D.completionRep g).isometry.dist_eq,
    dist_comm (f : Completion D.V)]
  exact (add_lt_add hf hf).trans_eq (add_halves ε)

/-- The diagonal case of Schur orthogonality gives integrability of the squared
norm of each smooth matrix coefficient. -/
theorem integrable_norm_sq_coefficient (hi : D.SelfIntertwining) (w f : D.V) :
    Integrable (fun g => ‖D.pair w (D.ρ g f)‖ ^ 2) (G.haar p) := by
  haveI : (congruence p D.level).FiniteIndex := Subgroup.finiteIndex_ker (reduceMod p D.level)
  haveI : D.J.FiniteIndex := Subgroup.finiteIndex_of_le D.le
  simpa only [norm_mul, Complex.norm_conj, sq] using
    ((D.formalDegree_index hi).2 f w f w).1.norm

/-- Each matrix coefficient of two smooth vectors is square-integrable for Haar measure. -/
theorem coefficient_memLp (hi : D.SelfIntertwining) (w f : D.V) :
    MemLp (fun g => D.pair w (D.ρ g f)) 2 (G.haar p) := by
  have hl : IsLocallyConstant (fun g => D.ρ g f) :=
    G.SmoothRep.orbit_locallyConstant p (compactInduction p D.J D.data) f
  exact (memLp_two_iff_integrable_sq_norm (hl.comp (D.pair w)).continuous.aestronglyMeasurable).mpr
    (D.integrable_norm_sq_coefficient hi w f)

open Filter Topology

-- Extend one argument at a time. The norm identity controls differences in L².
-- Pointwise continuity identifies the L² limit via an a.e. convergent subsequence.
private theorem extend_L2 {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    (μ : Measure α) (F : Completion E → α → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hcont : ∀ g, Continuous fun x => F x g)
    (hsub : ∀ (a b : E) g, F (↑(a - b)) g = F a g - F b g)
    (hs : ∀ a : E, ∃ t : Lp ℂ 2 μ, t =ᵐ[μ] F a ∧ ‖t‖ = c * ‖a‖)
    (x : Completion E) : ∃ t : Lp ℂ 2 μ, t =ᵐ[μ] F x ∧ ‖t‖ = c * ‖x‖ := by
  choose T hT hnorm using hs
  have hu : UniformContinuous T := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨c, hc⟩) fun a b => ?_).uniformContinuous
    have he : T a - T b = T (a - b) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (T a) (T b), hT a, hT b, hT (a - b)] with g hg ha hb hab
      rw [hg, Pi.sub_apply, ha, hb, hab, hsub]
    rw [dist_eq_norm_sub, dist_eq_norm_sub, he, hnorm]
    exact le_rfl
  have ht : Continuous (Completion.extension T) := Completion.continuous_extension
  refine ⟨Completion.extension T x, ?_, ?_⟩
  · obtain ⟨u, hu', hlim⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe x)
    choose a ha using hu'
    have hseq : Tendsto (fun n => T (a n)) atTop (𝓝 (Completion.extension T x)) := by
      refine (ht.continuousAt.tendsto.comp hlim).congr' (Eventually.of_forall fun n => ?_)
      rw [Function.comp_apply, ← ha n, Completion.extension_coe hu]
    obtain ⟨s, hs', hsubseq⟩ := (tendstoInMeasure_of_tendsto_Lp hseq).exists_seq_tendsto_ae
    filter_upwards [hsubseq, ae_all_iff.mpr fun n => hT (a n)] with g hg he
    apply tendsto_nhds_unique hg
    refine ((hcont g).continuousAt.tendsto.comp (hlim.comp hs'.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, ← ha, he]
  · refine Completion.induction_on x (isClosed_eq ht.norm (continuous_const.mul continuous_norm))
      fun a => ?_
    rw [Completion.extension_coe hu, hnorm, Completion.norm_coe]

private theorem smooth_L2 (hi : D.SelfIntertwining) (w f : D.V) :
    ∃ t : Lp ℂ 2 (G.haar p), t =ᵐ[G.haar p] (fun g => D.pair w (D.ρ g f)) ∧
      ‖t‖ = Real.sqrt D.volume.re * ‖w‖ * ‖f‖ := by
  let t := (D.coefficient_memLp hi w f).toLp _
  have ht : t =ᵐ[G.haar p] (fun g => D.pair w (D.ρ g f)) :=
    (D.coefficient_memLp hi w f).coeFn_toLp
  refine ⟨t, ht, ?_⟩
  have he : inner ℂ t t = D.volume * inner ℂ f f * inner ℂ w w := by
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (D.coefficient_orthogonality hi f w f w)
    filter_upwards [ht] with g hg
    rw [RCLike.inner_apply, hg]
  have hv : 0 ≤ D.volume.re := D.volume_pos.le
  simp only [inner_self_eq_norm_sq_to_K] at he
  have hsq : ‖t‖ ^ 2 = D.volume.re * ‖f‖ ^ 2 * ‖w‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [volume, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_pow]
    exact he
  rw [← Real.sqrt_sq (norm_nonneg t), hsq, Real.sqrt_mul (mul_nonneg hv (sq_nonneg _)),
    Real.sqrt_mul hv, Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg w), mul_right_comm]

private theorem completion_L2 (hi : D.SelfIntertwining) (x y : Completion D.V) :
    ∃ t : Lp ℂ 2 (G.haar p), t =ᵐ[G.haar p] (fun g => inner ℂ x (D.completionRep g y)) ∧
      ‖t‖ = Real.sqrt D.volume.re * ‖x‖ * ‖y‖ := by
  refine extend_L2 (G.haar p) (fun z g => inner ℂ x (D.completionRep g z))
    (Real.sqrt D.volume.re * ‖x‖) (by positivity)
    (fun g => continuous_const.inner (D.completionRep g).continuous) ?_ ?_ y
  · intro a b g
    rw [Completion.coe_sub, map_sub, inner_sub_right]
  intro f
  rw [mul_right_comm]
  refine extend_L2 (G.haar p) (fun z g => inner ℂ z (D.completionRep g f))
    (Real.sqrt D.volume.re * ‖f‖) (by positivity)
    (fun g => continuous_id.inner continuous_const) ?_ ?_ x
  · intro a b g
    rw [Completion.coe_sub, inner_sub_left]
  intro w
  simp only [completionRep_coe, Completion.inner_coe]
  rw [mul_right_comm]
  exact D.smooth_L2 hi w f

/-- Every matrix coefficient of the completed unitary representation is square-integrable. -/
theorem completion_coefficient_memLp (hi : D.SelfIntertwining) (x y : Completion D.V) :
    MemLp (fun g => inner ℂ x (D.completionRep g y)) 2 (G.haar p) := by
  obtain ⟨t, ht, -⟩ := D.completion_L2 hi x y
  exact (Lp.memLp t).ae_eq ht

/-- The exact L² norm, with the Haar normalization used in Schur orthogonality. -/
theorem norm_completion_coefficient (hi : D.SelfIntertwining) (x y : Completion D.V) :
    ‖(D.completion_coefficient_memLp hi x y).toLp _‖ =
      Real.sqrt D.volume.re * ‖x‖ * ‖y‖ := by
  obtain ⟨t, ht, hn⟩ := D.completion_L2 hi x y
  have he : (D.completion_coefficient_memLp hi x y).toLp _ = t :=
    Lp.ext ((D.completion_coefficient_memLp hi x y).coeFn_toLp.trans ht.symm)
  rw [he, hn]

-- Conjugating makes the moving vector the linear argument and gives left translation.
private noncomputable def normalizedCoeff (hi : D.SelfIntertwining) (x : Completion D.V) :
    Lp ℂ 2 (G.haar p) :=
  (Real.sqrt D.volume.re : ℂ)⁻¹ • (D.completion_coefficient_memLp hi x D.single).star.toLp _

private theorem normalizedCoeff_ae (hi : D.SelfIntertwining) (x : Completion D.V) :
    D.normalizedCoeff hi x =ᵐ[G.haar p] fun g =>
      (Real.sqrt D.volume.re : ℂ)⁻¹ * inner ℂ (D.completionRep g D.single) x := by
  have h := (D.completion_coefficient_memLp hi x D.single).star
  refine (Lp.coeFn_smul _ (h.toLp _)).trans ?_
  filter_upwards [h.coeFn_toLp] with g hg
  rw [Pi.smul_apply, hg, smul_eq_mul]
  exact congrArg _ (inner_conj_symm (D.completionRep g D.single) x)

private theorem norm_normalizedCoeff (hi : D.SelfIntertwining) (x : Completion D.V) :
    ‖D.normalizedCoeff hi x‖ = ‖x‖ := by
  have hs : ‖(D.single : Completion D.V)‖ = 1 := by
    rw [Completion.norm_coe, ← Real.sqrt_sq (norm_nonneg D.single),
      @norm_sq_eq_re_inner ℂ]
    change Real.sqrt (D.pair D.single D.single).re = 1
    rw [pair_single, ev_single_one, Complex.one_re, Real.sqrt_one]
  have hn := D.norm_completion_coefficient hi x D.single
  rw [Lp.norm_toLp, hs, mul_one] at hn
  have hv : 0 < D.volume.re := D.volume_pos
  rw [normalizedCoeff, norm_smul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Lp.norm_toLp, eLpNorm_star, hn, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hv).ne']

/-- The normalized coefficient at the unit vector `single` embeds the completion
isometrically in Haar L². -/
noncomputable def regularEmbedding (hi : D.SelfIntertwining) :
    Completion D.V →ₗᵢ[ℂ] Lp ℂ 2 (G.haar p) where
  toFun := D.normalizedCoeff hi
  map_add' x y := by
    apply Lp.ext
    refine (D.normalizedCoeff_ae hi (x + y)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [D.normalizedCoeff_ae hi x, D.normalizedCoeff_ae hi y] with g hx hy
    rw [Pi.add_apply, hx, hy, inner_add_right, mul_add]
  map_smul' c x := by
    apply Lp.ext
    refine (D.normalizedCoeff_ae hi (c • x)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    filter_upwards [D.normalizedCoeff_ae hi x] with g hx
    rw [Pi.smul_apply, hx, smul_eq_mul, inner_smul_right, mul_left_comm]
  norm_map' := D.norm_normalizedCoeff hi

/-- A continuous representative for the embedded vector. -/
theorem regularEmbedding_ae (hi : D.SelfIntertwining) (x : Completion D.V) :
    D.regularEmbedding hi x =ᵐ[G.haar p] fun g =>
      (Real.sqrt D.volume.re : ℂ)⁻¹ * inner ℂ (D.completionRep g D.single) x :=
  D.normalizedCoeff_ae hi x

/-- The range is closed because the source of the isometry is complete. -/
theorem isClosed_range_regularEmbedding (hi : D.SelfIntertwining) :
    IsClosed (Set.range (D.regularEmbedding hi)) :=
  (D.regularEmbedding hi).isometry.isClosedEmbedding.isClosed_range

/-- Left translation by `a` on Haar L² is pullback along `g ↦ a⁻¹ * g`.
The normalized coefficient map intertwines this operator with `completionRep a`. -/
theorem regularEmbedding_intertwines (hi : D.SelfIntertwining) (a : G p)
    (x : Completion D.V) :
    D.regularEmbedding hi (D.completionRep a x) =
      Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left (G.haar p) a⁻¹)
        (D.regularEmbedding hi x) := by
  have hm := measurePreserving_mul_left (G.haar p) a⁻¹
  apply Lp.ext
  refine (D.regularEmbedding_ae hi (D.completionRep a x)).trans ?_
  refine EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving (D.regularEmbedding hi x) hm).trans
    (hm.quasiMeasurePreserving.ae_eq (D.regularEmbedding_ae hi x))).symm
  refine Eventually.of_forall fun g => ?_
  have he : D.completionRep a (D.completionRep (a⁻¹ * g) D.single) =
      D.completionRep g D.single := by
    change (D.completionRep a * D.completionRep (a⁻¹ * g)) D.single = _
    rw [← map_mul, mul_inv_cancel_left]
  dsimp only [Function.comp_apply]
  rw [← he, completionRep_inner]

/-- Each completed coefficient agrees pointwise with the coefficient of the two
embedded vectors under left translation. -/
theorem completion_coefficient_eq_regular (hi : D.SelfIntertwining) (x y : Completion D.V)
    (a : G p) :
    inner ℂ x (D.completionRep a y) =
      inner ℂ (D.regularEmbedding hi x)
        (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left (G.haar p) a⁻¹)
          (D.regularEmbedding hi y)) := by
  rw [← D.regularEmbedding_intertwines, (D.regularEmbedding hi).inner_map_map]

end SmoothCharacter

end PadicPlancherelSL2.SLZ
