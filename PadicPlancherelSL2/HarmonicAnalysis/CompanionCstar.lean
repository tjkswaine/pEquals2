/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearMap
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
coefficients of smooth vectors belong to L² for Haar measure (`coefficient_memLp`).
Factoring this representation through the
reduced group C\*-algebra would require a further reduced-norm or weak-containment proof.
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

end SmoothCharacter

end PadicPlancherelSL2.SLZ
