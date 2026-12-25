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

/-!
## Brick 5. Integrated operators and the reduced norm bound

We now prove the operator estimate described in the introduction. Strong continuity
allows us to integrate each orbit against a Haar L¹ function. This avoids any need
for norm continuity of the representation as a map into bounded operators.

The resulting maps are continuous and complex linear in both the L¹ input and the
vector. The comparison below is at the level of operator norms. Compatibility with
convolution and involution remains to be proved before extending these maps to
the reduced group C*-algebra.
-/

namespace PadicPlancherelSL2.SLZ.SmoothCharacter

open MeasureTheory UniformSpace
open scoped PairNorm

variable {p : ℕ} [Fact p.Prime]

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (U : G p → E →ₗᵢ[ℂ] E) (hU : ∀ y, Continuous fun g => U g y)

include hU in
private theorem integrable_weightedOrbit (f : Lp ℂ 1 (G.haar p)) (y : E) :
    Integrable (fun g => f g • U g y) (G.haar p) :=
  (L1.integrable_coeFn f).smul_bdd ‖y‖ (hU y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ((U g).norm_map y).le)

variable [NormedSpace ℝ E]

private theorem norm_integral_weightedOrbit_le (f : Lp ℂ 1 (G.haar p)) (y : E) :
    ‖∫ g, f g • U g y ∂G.haar p‖ ≤ ‖f‖ * ‖y‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const, L1.norm_eq_integral_norm]

variable [SMulCommClass ℝ ℂ E]

/-- Integrate a strongly continuous family of linear isometries one vector at a time. -/
private noncomputable def integratedIsometries :
    Lp ℂ 1 (G.haar p) →L[ℂ] E →L[ℂ] E := by
  have hint := integrable_weightedOrbit U hU
  refine (LinearMap.mk₂ ℂ (fun (f : Lp ℂ 1 (G.haar p)) (y : E) =>
    ∫ g, f g • U g y ∂G.haar p) ?_ ?_ ?_ ?_).mkContinuous₂ 1 ?_
  · intro f h y
    rw [← integral_add (hint f y) (hint h y)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f h] with g hg
    rw [hg, Pi.add_apply, add_smul]
  · intro c f y
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with g hg
    rw [hg, Pi.smul_apply, smul_assoc]
  · intro f x y
    simp only [map_add, smul_add, integral_add (hint f x) (hint f y)]
  · intro c f y
    simp only [map_smul, smul_comm _ c, integral_smul]
  · intro f y
    rw [one_mul]
    exact norm_integral_weightedOrbit_le U f y

private theorem norm_integratedIsometries_le (f : Lp ℂ 1 (G.haar p)) :
    ‖integratedIsometries U hU f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_integral_weightedOrbit_le U f)

end Integration

/-- Left translation on Haar L² by pullback along `x ↦ g⁻¹ * x`. -/
noncomputable def leftTranslation (g : G p) :
    Lp ℂ 2 (G.haar p) →ₗᵢ[ℂ] Lp ℂ 2 (G.haar p) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left (G.haar p) g⁻¹)

/-- Strong continuity of the left translations used by `regularEmbedding_intertwines`. -/
theorem continuous_leftTranslation (y : Lp ℂ 2 (G.haar p)) :
    Continuous fun g : G p => leftTranslation g y := by
  letI := G.locallyCompact p
  let m : C(G p × G p, G p) := ⟨fun z => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩
  exact (continuous_const (y := y)).compMeasurePreservingLp m.curry.continuous
    (fun a => measurePreserving_mul_left (G.haar p) a⁻¹) (by simp)

/-- Integrated left translation on Haar L². -/
noncomputable def integratedRegular :
    Lp ℂ 1 (G.haar p) →L[ℂ] Lp ℂ 2 (G.haar p) →L[ℂ] Lp ℂ 2 (G.haar p) :=
  integratedIsometries leftTranslation continuous_leftTranslation

variable (D : SmoothCharacter p)

/-- The integrated action of the completed compact induction. -/
noncomputable def integratedRep :
    Lp ℂ 1 (G.haar p) →L[ℂ] Completion D.V →L[ℂ] Completion D.V :=
  integratedIsometries (fun g => (D.completionRep g).toLinearIsometry) D.continuous_completionRep

variable (f : Lp ℂ 1 (G.haar p))

theorem integratedRegular_apply (y : Lp ℂ 2 (G.haar p)) :
    integratedRegular f y = ∫ g, f g • leftTranslation g y ∂G.haar p :=
  rfl

theorem integratedRep_apply (y : Completion D.V) :
    D.integratedRep f y = ∫ g, f g • D.completionRep g y ∂G.haar p :=
  rfl

theorem norm_integratedRegular_le : ‖integratedRegular f‖ ≤ ‖f‖ :=
  norm_integratedIsometries_le leftTranslation continuous_leftTranslation f

theorem norm_integratedRep_le : ‖D.integratedRep f‖ ≤ ‖f‖ :=
  norm_integratedIsometries_le (fun g => (D.completionRep g).toLinearIsometry)
    D.continuous_completionRep f

theorem integrable_smul_leftTranslation (y : Lp ℂ 2 (G.haar p)) :
    Integrable (fun g => f g • leftTranslation g y) (G.haar p) :=
  integrable_weightedOrbit leftTranslation continuous_leftTranslation f y

theorem integrable_smul_completionRep (y : Completion D.V) :
    Integrable (fun g => f g • D.completionRep g y) (G.haar p) :=
  integrable_weightedOrbit (fun g => (D.completionRep g).toLinearIsometry)
    D.continuous_completionRep f y

/-- The weak integral of the completed coefficient against the L¹ input. -/
noncomputable def integratedCoefficient (x y : Completion D.V) : ℂ :=
  ∫ g, f g • inner ℂ x (D.completionRep g y) ∂G.haar p

theorem integrable_smul_completion_coefficient (x y : Completion D.V) :
    Integrable (fun g => f g • inner ℂ x (D.completionRep g y)) (G.haar p) := by
  simpa only [inner_smul_right, smul_eq_mul] using
    (D.integrable_smul_completionRep f y).const_inner (𝕜 := ℂ) x

/-- Pairing the vector integral with a fixed vector recovers the weak integral. -/
theorem inner_integratedRep (x y : Completion D.V) :
    inner ℂ x (D.integratedRep f y) = D.integratedCoefficient f x y := by
  rw [integratedRep_apply, ← integral_inner (D.integrable_smul_completionRep f y)]
  simp only [inner_smul_right, smul_eq_mul, integratedCoefficient]

/-- The isometric embedding intertwines the integrated operators. -/
theorem regularEmbedding_integratedRep (hi : D.SelfIntertwining) (f : Lp ℂ 1 (G.haar p))
    (y : Completion D.V) :
    D.regularEmbedding hi (D.integratedRep f y) =
      integratedRegular f (D.regularEmbedding hi y) := by
  rw [integratedRep_apply, integratedRegular_apply, ← LinearIsometry.integral_comp_comm]
  simp only [map_smul, D.regularEmbedding_intertwines hi, leftTranslation]

/-- The weak integral is a coefficient of integrated left translation on Haar L². -/
theorem integratedCoefficient_eq_regular (hi : D.SelfIntertwining) (f : Lp ℂ 1 (G.haar p))
    (x y : Completion D.V) :
    D.integratedCoefficient f x y =
      inner ℂ (D.regularEmbedding hi x) (integratedRegular f (D.regularEmbedding hi y)) := by
  rw [← inner_integratedRep, ← D.regularEmbedding_integratedRep, LinearIsometry.inner_map_map]

/-- The reduced norm bound for all Haar L¹ inputs follows by restriction to the
isometric copy of the completed representation inside Haar L². -/
theorem norm_integratedRep_le_regular (hi : D.SelfIntertwining) (f : Lp ℂ 1 (G.haar p)) :
    ‖D.integratedRep f‖ ≤ ‖integratedRegular f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [← (D.regularEmbedding hi).norm_map (D.integratedRep f y),
    D.regularEmbedding_integratedRep hi f, ← (D.regularEmbedding hi).norm_map y]
  exact (integratedRegular f).le_opNorm _

end PadicPlancherelSL2.SLZ.SmoothCharacter

/-!
## Brick 6. Convolution and involution on test functions

We use the existing Hecke product `G.conv`. Its kernel is supported on a compact
subset of the product group, so Fubini applies to the vector integrals themselves.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory ComplexConjugate

/-- Inversion preserves Haar measure. Right invariance gives left invariance of
the image measure, and the subgroup K is fixed by inversion. -/
theorem haar_inv_invariant (p : ℕ) [Fact p.Prime] : (haar p).IsInvInvariant := by
  letI := locallyCompact p
  constructor
  have hK : (haar p).inv (maximalCompact p) = 1 := by
    change (haar p).inv (K p : Set (G p)) = 1
    rw [Measure.inv_apply, inv_coe_set, haar_K]
  rw [Measure.haarMeasure_unique (haar p).inv (maximalCompact p), hK, one_smul]
  rfl

namespace HeckeAlgebra

variable {p : ℕ} [Fact p.Prime]

private theorem memL1 (f : HeckeAlgebra p) : MemLp f.val 1 (haar p) :=
  (f.locallyConstant p).continuous.memLp_of_hasCompactSupport (f.compactSupport p)

/-- Send a test function to its Haar L¹ class. -/
noncomputable def toL1 : HeckeAlgebra p →ₗ[ℂ] Lp ℂ 1 (haar p) where
  toFun f := (memL1 f).toLp _
  map_add' f h := MemLp.toLp_add (memL1 f) (memL1 h)
  map_smul' c f := MemLp.toLp_const_smul c (memL1 f)

theorem toL1_ae (f : HeckeAlgebra p) : toL1 f =ᵐ[haar p] f.val :=
  (memL1 f).coeFn_toLp

/-- The unimodular Hecke involution. -/
noncomputable def involution : HeckeAlgebra p →ₗ⋆[ℂ] HeckeAlgebra p where
  toFun f := ⟨fun g => conj (f.val g⁻¹),
    ((f.locallyConstant p).comp_continuous continuous_inv).comp conj,
    ((f.compactSupport p).comp_homeomorph (Homeomorph.inv _)).comp_left (map_zero conj)⟩
  map_add' f h := Subtype.ext (funext fun g => map_add conj (f.val g⁻¹) (h.val g⁻¹))
  map_smul' c f := Subtype.ext (funext fun g => map_mul conj c (f.val g⁻¹))

theorem involution_apply (f : HeckeAlgebra p) (g : G p) :
    (involution f).val g = conj (f.val g⁻¹) := rfl

theorem involution_involutive : Function.Involutive (involution (p := p)) := by
  intro f
  apply Subtype.ext
  funext g
  simp only [involution_apply, inv_inv, starRingEnd_self_apply]

/-- Involution reverses the Hecke product. -/
theorem involution_conv (f h : HeckeAlgebra p) :
    involution (conv p f h) = conv p (involution h) (involution f) := by
  apply Subtype.ext
  funext x
  rw [involution_apply, conv_apply, ← integral_conj, conv_apply,
    ← integral_mul_left_eq_self
      (fun y => (involution h).val y * (involution f).val (y⁻¹ * x)) x]
  simp only [involution_apply, mul_inv_rev, inv_mul_cancel_left, inv_inv, map_mul, mul_comm]

end HeckeAlgebra

end PadicPlancherelSL2.G

namespace PadicPlancherelSL2.SLZ.SmoothCharacter

open MeasureTheory UniformSpace ComplexConjugate G.HeckeAlgebra
open scoped PairNorm Pointwise

variable {p : ℕ} [Fact p.Prime]

private theorem leftTranslation_mul (a b : G p) (y : Lp ℂ 2 (G.haar p)) :
    leftTranslation (a * b) y = leftTranslation a (leftTranslation b y) := by
  apply Lp.ext
  have ha := measurePreserving_mul_left (G.haar p) a⁻¹
  have hb := measurePreserving_mul_left (G.haar p) b⁻¹
  refine (Lp.coeFn_compMeasurePreserving y
    (measurePreserving_mul_left (G.haar p) (a * b)⁻¹)).trans ?_
  refine Filter.EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving (leftTranslation b y)
    ha).trans (ha.quasiMeasurePreserving.ae_eq (Lp.coeFn_compMeasurePreserving y hb))).symm
  exact Filter.Eventually.of_forall fun g => by simp [mul_assoc]

private theorem leftTranslation_one (y : Lp ℂ 2 (G.haar p)) :
    leftTranslation 1 y = y := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving y
    (measurePreserving_mul_left (G.haar p) (1 : G p)⁻¹)).trans ?_
  exact Filter.Eventually.of_forall fun g => by simp

section Compatibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : G p → E →ₗᵢ[ℂ] E) (hU : ∀ y, Continuous fun g => U g y)
  (hmul : ∀ a b y, U (a * b) y = U a (U b y))

include hU in
private theorem integrable_conv_orbit (f h : G.HeckeAlgebra p) (y : E) :
    Integrable (Function.uncurry (fun x g : G p =>
      (f.val g * h.val (g⁻¹ * x)) • U x y)) ((G.haar p).prod (G.haar p)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((f.locallyConstant p).continuous.comp continuous_snd).mul
      ((h.locallyConstant p).continuous.comp (continuous_snd.inv.mul continuous_fst))).smul
      ((hU y).comp continuous_fst)
  have hf := (f.compactSupport p).isCompact
  apply HasCompactSupport.of_support_subset_isCompact
    ((hf.mul (h.compactSupport p).isCompact).prod hf)
  rintro ⟨x, g⟩ hn
  change (f.val g * h.val (g⁻¹ * x)) • U x y ≠ 0 at hn
  have hne : f.val g * h.val (g⁻¹ * x) ≠ 0 := fun he => hn (by rw [he, zero_smul])
  obtain ⟨hg, hx⟩ := mul_ne_zero_iff.mp hne
  exact ⟨Set.mem_mul.mpr ⟨g, subset_tsupport _ hg, g⁻¹ * x, subset_tsupport _ hx,
    mul_inv_cancel_left _ _⟩, subset_tsupport _ hg⟩

variable [NormedSpace ℝ E] [SMulCommClass ℝ ℂ E]

private theorem integratedIsometries_test_apply (f : G.HeckeAlgebra p) (y : E) :
    integratedIsometries U hU (toL1 f) y = ∫ g, f.val g • U g y ∂G.haar p := by
  apply integral_congr_ae
  filter_upwards [toL1_ae f] with g hg
  rw [hg]

variable [CompleteSpace E]

include hmul in
private theorem integratedIsometries_conv (f h : G.HeckeAlgebra p) :
    integratedIsometries U hU (toL1 (G.conv p f h)) =
      (integratedIsometries U hU (toL1 f)).comp (integratedIsometries U hU (toL1 h)) := by
  apply ContinuousLinearMap.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply, integratedIsometries_test_apply, G.conv_apply]
  simp_rw [← integral_smul_const]
  rw [integral_integral_swap (integrable_conv_orbit U hU f h y)]
  apply integral_congr_ae
  filter_upwards with g
  rw [← integral_mul_left_eq_self (fun x => (f.val g * h.val (g⁻¹ * x)) • U x y) g,
    ← LinearIsometry.integral_comp_comm, ← integral_smul]
  simp only [inv_mul_cancel_left, hmul, map_smul, mul_smul]

include hmul in
private theorem integratedIsometries_involution (hone : ∀ y, U 1 y = y)
    (f : G.HeckeAlgebra p) :
    integratedIsometries U hU (toL1 (involution f)) =
      ContinuousLinearMap.adjoint (integratedIsometries U hU (toL1 f)) := by
  letI := G.haar_inv_invariant p
  have hint (k : G.HeckeAlgebra p) (z : E) :
      Integrable (fun g => k.val g • U g z) (G.haar p) :=
    ((k.locallyConstant p).continuous.smul (hU z)).integrable_of_hasCompactSupport
      ((k.compactSupport p).smul_right (f' := fun g => U g z))
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [integratedIsometries_test_apply, integratedIsometries_test_apply,
    ← inner_conj_symm, ← integral_inner (hint (involution f) x), ← integral_conj,
    ← integral_inner (hint f y), ← integral_inv_eq_self
      (fun g => inner ℂ x (f.val g • U g y)) (G.haar p)]
  apply integral_congr_ae
  filter_upwards with g
  rw [inner_conj_symm, inner_smul_left, involution_apply, starRingEnd_self_apply,
    inner_smul_right]
  have he : U g (U g⁻¹ y) = y := by rw [← hmul, mul_inv_cancel, hone]
  rw [← (U g).inner_map_map x (U g⁻¹ y), he]

end Compatibility

variable (D : SmoothCharacter p) (f h : G.HeckeAlgebra p)

/-- Integrated left translation takes Hecke convolution to operator composition. -/
theorem integratedRegular_conv :
    integratedRegular (toL1 (G.conv p f h)) =
      (integratedRegular (toL1 f)).comp (integratedRegular (toL1 h)) :=
  integratedIsometries_conv leftTranslation continuous_leftTranslation leftTranslation_mul f h

/-- The integrated compact induction takes Hecke convolution to operator composition. -/
theorem integratedRep_conv :
    D.integratedRep (toL1 (G.conv p f h)) =
      (D.integratedRep (toL1 f)).comp (D.integratedRep (toL1 h)) :=
  integratedIsometries_conv (fun g => (D.completionRep g).toLinearIsometry)
    D.continuous_completionRep (fun a b y => by rw [map_mul]; rfl) f h

/-- The Hecke involution acts by the Hilbert space adjoint on Haar L². -/
theorem integratedRegular_involution :
    integratedRegular (toL1 (involution f)) =
      ContinuousLinearMap.adjoint (integratedRegular (toL1 f)) :=
  integratedIsometries_involution leftTranslation continuous_leftTranslation
    leftTranslation_mul leftTranslation_one f

/-- The Hecke involution acts by the Hilbert space adjoint on the completion. -/
theorem integratedRep_involution :
    D.integratedRep (toL1 (involution f)) =
      ContinuousLinearMap.adjoint (D.integratedRep (toL1 f)) :=
  integratedIsometries_involution (fun g => (D.completionRep g).toLinearIsometry)
    D.continuous_completionRep (fun a b y => by rw [map_mul]; rfl)
    (fun y => by rw [map_one]; rfl) f

end PadicPlancherelSL2.SLZ.SmoothCharacter

/-!
Composing the linear map `G.HeckeAlgebra.toL1` with either integrated action now
gives a *-homomorphism on test functions, with multiplication `G.conv` and star
`G.HeckeAlgebra.involution`. For `hi : D.SelfIntertwining`, the estimate
`D.norm_integratedRep_le_regular hi` bounds this action by the reduced norm.
Thus it descends to the regular image and extends by continuity to its norm closure.
The construction of that extension and the identification of the closure with
the reduced group C*-algebra (including the required density) remain unformalized.
-/
