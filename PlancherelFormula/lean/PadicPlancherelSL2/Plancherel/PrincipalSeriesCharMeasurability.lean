/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.PrincipalSeriesParameter
import PadicPlancherelSL2.Representation.PrincipalSeriesCharacter
import PadicPlancherelSL2.Representation.PrincipalSeriesKModel

/-!
# Continuity of the unramified principal-series character

Restriction identifies the level-`n` fixed space with the left-`(B ∩ K)`-invariant
functions on `K/Kₙ`. For a fixed function in this model, evaluation of its extension
at any group element varies continuously with the angle and has constant norm.
This gives domination for the integrated action. Its trace is a finite sum of
continuous matrix coefficients in a single basis for all angles.
-/

noncomputable section

namespace PadicPlancherelSL2.G

open MeasureTheory SmoothRep

namespace PrincipalSeries

variable {p : ℕ} [Fact p.Prime] {χ : UnitaryChar p} {n : ℕ}

/-- Functions on `K/Kₙ` invariant under left translation by `B ∩ K`.
We express the relation on lifts to `SL₂(ℤ_p)` using their images in `G`. -/
def compactModel (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Submodule ℂ ((SLZ p ⧸ SLZ.congruence p n) → ℂ) where
  carrier := {w | ∀ (b : B p) (k l : SLZ p),
    b.val * SLZ.toG p k = SLZ.toG p l → w k = w l}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun hv hw b k l h => congrArg₂ (· + ·) (hv b k l h) (hw b k l h)
  smul_mem' := fun c _ hv b k l h => congrArg (c • ·) (hv b k l h)

/-- Evaluation on any lift of a coset gives the same value. -/
theorem psFixedEval_mk (v : fixedSubmodule p (principalSeries p χ) n) (k : SLZ p) :
    psFixedEval χ n v k = (v.val : principalSeriesSpace p χ).val (SLZ.toG p k) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (SLZ.congruence p n) k
  have hfix : (principalSeries p χ).π (SLZ.toG p u.val) v.val = v.val :=
    v.property _ ⟨u.val, u.property, rfl⟩
  change (v.val : principalSeriesSpace p χ).val
    (SLZ.toG p (k : SLZ p ⧸ SLZ.congruence p n).out) = _
  rw [hu, map_mul, ← principalSeries_apply, hfix]

/-- Restriction of a fixed vector for an unramified character lands in the compact model. -/
theorem psFixedEval_mem (hχ : IsUnramified χ)
    (v : fixedSubmodule p (principalSeries p χ) n) :
    psFixedEval χ n v ∈ compactModel p n := by
  intro b k l h
  have hb : b.val ∈ K p := by
    rw [eq_mul_inv_iff_mul_eq.mpr h]
    exact (K p).mul_mem ⟨l, rfl⟩ ((K p).inv_mem ⟨k, rfl⟩)
  rw [psFixedEval_mk, psFixedEval_mk, ← h,
    principalSeries_fixed_leftInvariant_of_mem_K hχ _ b hb]

/-- Every compact-model function extends by the inducing character. The formula
is independent of the decomposition because the two compact factors differ
by left multiplication by an element of `B ∩ K`. -/
theorem exists_extension (hχ : IsUnramified χ) (w : compactModel p n) :
    ∃ v : fixedSubmodule p (principalSeries p χ) n, psFixedEval χ n v = w.val := by
  have dec (g : G p) : ∃ b : B p, ∃ k : SLZ p, g = b.val * SLZ.toG p k := by
    obtain ⟨b, hb, _, ⟨k, rfl⟩, h⟩ := iwasawa p g
    exact ⟨⟨b, hb⟩, k, h⟩
  choose b k he using dec
  let F (g : G p) := inducingChar p χ (b g) * w.val (k g)
  have val (a : B p) (u : SLZ p) :
      F (a.val * SLZ.toG p u) = inducingChar p χ a * w.val u := by
    let g := a.val * SLZ.toG p u
    have h : (a⁻¹ * b g).val * SLZ.toG p (k g) = SLZ.toG p u := by
      change a.val⁻¹ * (b g).val * _ = _
      rw [mul_assoc, ← he g]
      exact inv_mul_cancel_left _ _
    have hm : (a⁻¹ * b g).val ∈ K p := by
      rw [eq_mul_inv_iff_mul_eq.mpr h]
      exact (K p).mul_mem ⟨u, rfl⟩ ((K p).inv_mem ⟨k g, rfl⟩)
    have ha : inducingChar p χ (b g) = inducingChar p χ a := by
      calc
        _ = inducingChar p χ (a * (a⁻¹ * b g)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, inducingChar_eq_one_of_mem_K hχ _ hm, mul_one]
    exact congrArg₂ (· * ·) ha (w.property _ _ _ h)
  have hr (g u : G p) (hu : u ∈ (SLZ.congruence p n).map (SLZ.toG p)) :
      F (g * u) = F g := by
    obtain ⟨t, ht, rfl⟩ := hu
    conv_lhs => rw [he g, mul_assoc, ← map_mul, val]
    have hq : ((k g * t : SLZ p) : SLZ p ⧸ SLZ.congruence p n) = k g :=
      QuotientGroup.mk_mul_of_mem _ ht
    rw [hq]
  have hF : F ∈ principalSeriesSpace p χ := by
    refine ⟨?_, fun a g => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hc : Continuous (fun y : G p => x⁻¹ * y) := continuous_const.mul continuous_id
      have ht := hc.tendsto x
      simp only [inv_mul_cancel] at ht
      filter_upwards [ht (SLZ.congruence_mem_nhds p n)] with y hy
      simpa using hr x (x⁻¹ * y) hy
    · conv_lhs => rw [he g, ← mul_assoc]
      change F ((a * b g).val * SLZ.toG p (k g)) = _
      rw [val, map_mul, mul_assoc]
  let v : principalSeriesSpace p χ := ⟨F, hF⟩
  have hv : v ∈ fixedSubmodule p (principalSeries p χ) n :=
    fun u hu => Subtype.ext (funext fun g => hr g u hu)
  refine ⟨⟨v, hv⟩, ?_⟩
  funext q
  induction q using Quotient.inductionOn with
  | _ u =>
    rw [psFixedEval_mk]
    simpa using val 1 u

/-- Restriction to `K` identifies the fixed space with the compact model. -/
def compactEquiv (hχ : IsUnramified χ) (n : ℕ) :
    fixedSubmodule p (principalSeries p χ) n ≃ₗ[ℂ] compactModel p n :=
  LinearEquiv.ofBijective ((psFixedEval χ n).codRestrict _ (psFixedEval_mem hχ)) <| by
    constructor
    · exact fun _ _ h => psFixedEval_injective χ n (congrArg Subtype.val h)
    · intro w
      obtain ⟨v, hv⟩ := exists_extension hχ w
      exact ⟨v, Subtype.ext hv⟩

/-- The inverse restriction map evaluated on any Iwasawa decomposition. -/
theorem compactEquiv_symm_apply (hχ : IsUnramified χ) (w : compactModel p n)
    (b : B p) (k : SLZ p) :
    (((compactEquiv hχ n).symm w).val : principalSeriesSpace p χ).val
      (b.val * SLZ.toG p k) = inducingChar p χ b * w.val k := by
  let v := (compactEquiv hχ n).symm w
  have hv : psFixedEval χ n v = w.val :=
    congrArg Subtype.val ((compactEquiv hχ n).apply_symm_apply w)
  have he := ((mem_principalSeriesSpace_iff p χ _).mp
    (v.val : principalSeriesSpace p χ).property).2
  rw [he b, ← psFixedEval_mk, hv]

/-- Extension of one compact-model vector throughout the unramified family. -/
def extendAt (w : compactModel 2 n) (θ : ℝ) : principalSeriesSpace 2 (unramifiedChar θ) :=
  ((compactEquiv (unramifiedChar_isUnramified θ) n).symm w).val

/-- At `b k` the entire angle dependence is the phase with frequency `v₂(b₁₁)`. -/
theorem extendAt_mul (w : compactModel 2 n) (θ : ℝ) (b : B 2) (k : SLZ 2) :
    (extendAt w θ).val (b.val * SLZ.toG 2 k) =
      (Circle.exp (θ * (Padic.valuation (borelUnit 2 b : ℚ_[2]) : ℝ)) : ℂ) *
        (Real.sqrt (modularCharacter 2 b) : ℂ) * w.val k :=
  compactEquiv_symm_apply (unramifiedChar_isUnramified θ) w b k

/-- The extension is continuous in the angle at each fixed group element. -/
theorem continuous_extendAt (w : compactModel 2 n) (g : G 2) :
    Continuous (fun θ => (extendAt w θ).val g) := by
  obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa 2 g
  simp only [extendAt_mul w _ ⟨b, hb⟩]
  exact ((continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_id.mul continuous_const))).mul
      continuous_const).mul continuous_const

/-- Unitarity makes the pointwise norm independent of the angle. -/
theorem norm_extendAt (w : compactModel 2 n) (θ : ℝ) (g : G 2) :
    ‖(extendAt w θ).val g‖ = ‖(extendAt w 0).val g‖ := by
  obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa 2 g
  simp only [extendAt_mul w _ ⟨b, hb⟩, norm_mul, Circle.norm_coe]

/-- Point evaluation as a linear functional on the induced representation. -/
def evalAt (χ : UnitaryChar p) (y : G p) :
    Module.Dual ℂ (principalSeries p χ).V where
  toFun v := (v : principalSeriesSpace p χ).val y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Each evaluation of the integrated action is continuous in the parameter.
The norm of the integrand for angle zero dominates the whole family. -/
theorem continuous_heckeAction_eval (f : HeckeAlgebra 2) (w : compactModel 2 n) (y : G 2) :
    Continuous (fun θ => evalAt (unramifiedChar θ) y
      (heckeAction 2 (principalSeries 2 (unramifiedChar θ)) f (extendAt w θ))) := by
  let F (θ : ℝ) (x : G 2) := f.val x * (extendAt w θ).val (y * x)
  have hi (θ : ℝ) : Integrable (F θ) (haar 2) :=
    integrable_coefficient 2 (principalSeries 2 (unramifiedChar θ)) f
      (extendAt w θ) (evalAt (unramifiedChar θ) y)
  simp only [heckeAction_pair]
  change Continuous (fun θ => ∫ x, F θ x ∂haar 2)
  refine continuous_of_dominated (fun θ => (hi θ).aestronglyMeasurable) ?_ (hi 0).norm ?_
  · intro θ
    filter_upwards with x
    change ‖F θ x‖ ≤ ‖F 0 x‖
    simp only [F, norm_mul, norm_extendAt w θ, le_refl]
  · filter_upwards with x
    exact continuous_const.mul (continuous_extendAt w (y * x))

/-- The level-`n` Hecke operator in the common compact model. -/
def compactAction (f : HeckeAlgebra 2) (n : ℕ)
    (hf : ∀ θ, ActsAt 2 (principalSeries 2 (unramifiedChar θ)) f n) (θ : ℝ) :
    Module.End ℂ (compactModel 2 n) :=
  (compactEquiv (unramifiedChar_isUnramified θ) n).conj
    (fixedAction 2 (principalSeries 2 (unramifiedChar θ)) f n (hf θ))

/-- The transported Hecke action on each fixed compact-model vector is continuous. -/
theorem continuous_compactAction (f : HeckeAlgebra 2)
    (hf : ∀ θ, ActsAt 2 (principalSeries 2 (unramifiedChar θ)) f n)
    (w : compactModel 2 n) :
    Continuous (fun θ => compactAction f n hf θ w) := by
  have hc : Continuous (fun θ => (compactAction f n hf θ w).val) :=
    continuous_pi fun q => continuous_heckeAction_eval f w (SLZ.toG 2 q.out)
  exact hc.subtype_mk _

/-- Transport preserves the trace computing the distribution character. -/
theorem trace_compactAction (f : HeckeAlgebra 2)
    (hf : ∀ θ, ActsAt 2 (principalSeries 2 (unramifiedChar θ)) f n) (θ : ℝ) :
    LinearMap.trace ℂ _ (compactAction f n hf θ) = temperedCharacter 2 (psParam θ) f := by
  rw [compactAction, LinearMap.trace_conj']
  exact (distributionCharacter_eq 2 (principalSeries 2 (unramifiedChar θ))
    (principalSeries_admissible 2 (unramifiedChar θ)) f n (hf θ)).symm

end PrincipalSeries

open PrincipalSeries

/-- For each Hecke test, the unramified principal-series character is continuous
on the whole real parameter line, including the singular parameters. -/
theorem continuous_temperedCharacter_psParam (f : HeckeAlgebra 2) :
    Continuous (fun θ : ℝ => temperedCharacter 2 (psParam θ) f) := by
  obtain ⟨n, hn⟩ := exists_biinvariant 2 f
  have hf (θ : ℝ) : ActsAt 2 (principalSeries 2 (unramifiedChar θ)) f n :=
    heckeAction_mem_fixed 2 _ f n (fun u hu x => (hn u hu x).1)
  haveI : (SLZ.congruence 2 n).FiniteIndex := Subgroup.finiteIndex_ker (SLZ.reduceMod 2 n)
  haveI : Finite (SLZ 2 ⧸ SLZ.congruence 2 n) := Subgroup.finite_quotient_of_finiteIndex
  let e := Module.finBasis ℂ (compactModel 2 n)
  simp only [← trace_compactAction f hf, LinearMap.trace_eq_matrix_trace ℂ e,
    Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  exact continuous_finsetSum _ fun i _ =>
    (e.coord i).continuous_of_finiteDimensional.comp (continuous_compactAction f hf (e i))

/-- Measurability of every Hecke test along the unramified principal series. -/
theorem principalSeriesCharMeasurable : PrincipalSeriesCharMeasurable :=
  fun f => (continuous_temperedCharacter_psParam f).measurable

/-- The unramified parameter map is measurable for the character-generated σ-algebra. -/
theorem measurable_psParam : Measurable[inferInstance, temperedCharSA 2] psParam :=
  measurable_psParam_iff.mpr principalSeriesCharMeasurable

end PadicPlancherelSL2.G
