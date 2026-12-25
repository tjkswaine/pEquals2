/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionIrreducibility
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction

/-!
# Admissibility of the dyadic companion inductions

At a fixed congruence level a nonzero value is possible only on a bounded
set of matrices. Finitely many left translates of the level subgroup
cover this compact set, so finitely many evaluations separate fixed vectors.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary
open scoped Matrix.Norms.Elementwise

/-- Uniform entry bound for the support of the entire level-n fixed space. -/
theorem fixed_support_bound (m n : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (f : (datum m χ).V)
    (hf : ∀ b ∈ (congruence 2 n).map (toG 2), (datum m χ).ρ b f = f)
    (g : G 2) (hg : (datum m χ).ev g f ≠ 0) :
    ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ n := by
  intro r j
  by_contra! hr
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖g.val k j‖)
    Finset.univ_nonempty
  have hmax (k) := hi k (Finset.mem_univ _)
  have hb := hr.trans_le (hmax r)
  have hp : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hc := contracts_column g⁻¹ i j
  rw [inv_inv] at hc
  obtain ⟨v, w, hv, hw, he⟩ := hc (hp.trans hb.le) hmax
  have hd (k) : (2 : ℤ_[2]) ^ n ∣ w k := by
    have h := (hw k).trans (inv_anti₀ (by positivity) hb.le)
    have h' : w k ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ n} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp (by simpa using h)
    simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using h'
  obtain ⟨a, ha, b, hb, hab⟩ := detecting_shear m n hm g v w hv hd he
  let t := Subgroup.inclusion (congruence_le_H m) a
  have hleft := (datum m χ).ev_left t g f
  change (datum m χ).ev (toG 2 a.val * g) f =
    (χ.val t : ℂ) * (datum m χ).ev g f at hleft
  rw [hab, ← SmoothCharacter.ev_act, hf b hb] at hleft
  apply ha
  change vertexTraceCharacter 2 m m le_rfl _ a = _
  rw [← extension_apply m χ a]
  apply Units.ext
  apply mul_right_cancel₀ hg
  exact hleft.symm.trans (one_mul _).symm

private theorem compact_box (n : ℕ) :
    IsCompact {g : G 2 | ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ n} := by
  let S := {A : Matrix (Fin 2) (Fin 2) ℚ_[2] |
    ∀ i j, A i j ∈ Metric.closedBall 0 ((2 : ℝ) ^ n)}
  have hc : IsCompact S := by
    change IsCompact {A : Fin 2 → Fin 2 → ℚ_[2] |
      ∀ i j, A i j ∈ Metric.closedBall 0 ((2 : ℝ) ^ n)}
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_closedBall _ _
  have he : Topology.IsClosedEmbedding (fun g : G 2 => g.val) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val
  have ht := he.isCompact_preimage hc
  simpa only [Set.preimage, S, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right] using ht

/-- Every extension of the companion character at positive precision
has admissible compact induction. Irreducibility is not needed here. -/
theorem induced_admissible (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) :
    G.SmoothRep.Admissible 2 (induced m χ) := by
  intro n
  let U := (congruence 2 n).map (toG 2)
  have ho : IsOpen (U : Set (G 2)) := isOpen_map_of_congruence_le 2 (n := n) le_rfl
  let B (x : G 2) := {g : G 2 | x⁻¹ * g ∈ U}
  have hB (x : G 2) : IsOpen (B x) :=
    ho.preimage (show Continuous (fun g : G 2 => x⁻¹ * g) by fun_prop)
  obtain ⟨s, hs⟩ := (compact_box n).elim_finite_subcover B hB
    (fun g _ => Set.mem_iUnion.mpr ⟨g, by change g⁻¹ * g ∈ U; rw [inv_mul_cancel]; exact U.one_mem⟩)
  let V := G.SmoothRep.fixedSubmodule 2 (induced m χ) n
  let E : V →ₗ[ℂ] (↥s → ℂ) :=
    LinearMap.pi fun x : ↥s => ((datum m χ).ev x.val).comp V.subtype
  apply FiniteDimensional.of_injective E
  apply (injective_iff_map_eq_zero E).mpr
  intro f hf
  apply Subtype.ext
  apply (datum m χ).ext
  intro g
  let v : (datum m χ).V := f.val
  change (datum m χ).ev g v = 0
  by_contra hg
  have hfix : ∀ b ∈ U, (datum m χ).ρ b v = v := f.property
  have hbox := fixed_support_bound m n hm χ v hfix g hg
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hbox)
  obtain ⟨hxs, hxg⟩ := Set.mem_iUnion.mp hx
  have hz : (datum m χ).ev x v = 0 := congrFun hf ⟨x, hxs⟩
  have h := congrArg ((datum m χ).ev x) (hfix (x⁻¹ * g) hxg)
  rw [SmoothCharacter.ev_act, mul_inv_cancel_left, hz] at h
  exact hg h

/-- The level test for the actual compact inductions, with admissibility discharged. -/
theorem induced_character_levelUnit (m : ℕ) (hm : 1 ≤ m) (χ : Extension m) (n : ℕ) :
    G.SmoothRep.distributionCharacter 2 (induced m χ) (induced_admissible m hm χ)
      (G.levelUnit 2 n) =
    (Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) : ℂ) :=
  G.SmoothRep.distributionCharacter_levelUnit 2 (induced m χ) (induced_admissible m hm χ) n

end PadicPlancherelSL2.SLZ.Ordinary
