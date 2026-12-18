/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.Filtrations

/-!
# The congruence subgroups in the topology of SL₂(ℚ_p)

In the entrywise sup norm, the image of Kₙ is the intersection of SL₂(ℚ_p)
with the closed ball of radius p⁻ⁿ about the identity. These balls give a
neighbourhood basis compatible with the filtration used in smooth representations.
-/

open Matrix Topology Filter
open scoped Matrix.Norms.Elementwise

variable (p : ℕ) [Fact p.Prime]

namespace PadicPlancherelSL2.SLZ

/-- The entrywise inclusion of integral matrices is faithful. -/
theorem toG_injective : Function.Injective (toG p) := by
  intro a b h
  apply Subtype.ext
  ext i j
  apply PadicInt.ext
  exact congrArg (fun g : G p => g.1 i j) h

private theorem congruence_iff_norm (n : ℕ) (k : SLZ p) :
    k ∈ congruence p n ↔ ‖(toG p k).1 - 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [mem_congruence_iff', Matrix.norm_le_iff (by positivity)]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def, _root_.zpow_neg, _root_.zpow_natCast, _root_.inv_pow, Matrix.sub_apply,
    PadicInt.coe_sub, Matrix.sub_apply]
  simp only [Matrix.one_apply, apply_ite (fun x : ℤ_[p] => (x : ℚ_[p])),
    PadicInt.coe_one, PadicInt.coe_zero]
  rfl

/-- A rational matrix within p⁻ⁿ of the identity is automatically integral. -/
theorem mem_map_congruence_iff (n : ℕ) (g : G p) :
    g ∈ (congruence p n).map (toG p) ↔ ‖g.1 - 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (congruence_iff_norm p n k).mp hk
  intro hg
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out (p := p.Prime)).one_lt
  have hb : ‖g.1 - 1‖ ≤ 1 :=
    hg.trans (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp).le)
  have hint : ∀ i j, ‖g.1 i j‖ ≤ 1 := by
    intro i j
    have h := (Matrix.norm_le_iff zero_le_one).mp hb i j
    rw [Matrix.sub_apply] at h
    set a := (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
    have ha : ‖a‖ ≤ 1 := by simp [a, Matrix.one_apply]; split <;> simp
    simpa only [sub_add_cancel] using
      (Padic.nonarchimedean (g.1 i j - a) a).trans (max_le h ha)
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of fun i j => ⟨g.1 i j, hint i j⟩
  have hdet : A.det = 1 := by
    apply PadicInt.ext
    change PadicInt.Coe.ringHom A.det = PadicInt.Coe.ringHom 1
    rw [RingHom.map_det, map_one]
    exact g.2
  let k : SLZ p := ⟨A, hdet⟩
  exact ⟨k, (congruence_iff_norm p n k).mpr hg, rfl⟩

/-- The images of Kₙ form a neighbourhood basis at the identity of G. -/
theorem congruence_basis :
    (𝓝 (1 : G p)).HasBasis (fun _ : ℕ => True)
      (fun n => (↑((congruence p n).map (toG p)) : Set (G p))) := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out (p := p.Prime)).one_lt
  have hb := Metric.nhds_basis_closedBall_pow
    (x := (1 : G p).1) (show 0 < (p : ℝ)⁻¹ by positivity) (inv_lt_one_of_one_lt₀ hp)
  have heq : 𝓝 (1 : G p) = comap (fun g : G p => g.1) (𝓝 (1 : G p).1) :=
    SpecialLinearGroup.isClosedEmbedding_val.isInducing.nhds_eq_comap (1 : G p)
  rw [heq]
  refine (hb.comap (fun g : G p => g.1)).congr (fun _ => Iff.rfl) ?_
  intro n _
  ext g
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, SetLike.mem_coe,
    mem_map_congruence_iff]
  rfl

/-- Every congruence subgroup contains a neighbourhood of the identity. -/
theorem congruence_mem_nhds (n : ℕ) :
    (↑((congruence p n).map (toG p)) : Set (G p)) ∈ 𝓝 (1 : G p) :=
  (congruence_basis p).mem_of_mem trivial

/-- For each fixed conjugator, a sufficiently deep level conjugates into Kₙ. -/
theorem exists_congruence_conj (g : G p) (n : ℕ) :
    ∃ m, ∀ k ∈ (congruence p m).map (toG p), g * k * g⁻¹ ∈ (congruence p n).map (toG p) := by
  have h : Tendsto (fun k => g * k * g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (show Continuous (fun k => g * k * g⁻¹) by fun_prop).tendsto 1
  obtain ⟨m, _, hm⟩ := (congruence_basis p).mem_iff.mp (h (congruence_mem_nhds p n))
  exact ⟨m, fun _ hk => hm hk⟩

/-- An integral subgroup containing Kₙ is open in G. -/
theorem isOpen_map_of_congruence_le {J : Subgroup (SLZ p)} {n : ℕ} (h : congruence p n ≤ J) :
    IsOpen (↑(J.map (toG p)) : Set (G p)) :=
  Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (congruence_mem_nhds p n)
    (show (congruence p n).map (toG p) ≤ J.map (toG p) from Subgroup.map_mono h))

/-- Such a subgroup is closed in the compact image of SL₂(ℤ_p). -/
theorem isCompact_map_of_congruence_le {J : Subgroup (SLZ p)} {n : ℕ} (h : congruence p n ≤ J) :
    IsCompact (↑(J.map (toG p)) : Set (G p)) := by
  letI : CompactSpace (SLZ p) := by
    letI : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
      inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
    exact SpecialLinearGroup.isClosedEmbedding_val.compactSpace
  have hc : Continuous (toG p) :=
    Continuous.specialLinearGroup_map
      (show Continuous (PadicInt.Coe.ringHom (p := p)) from continuous_subtype_val)
  exact (isCompact_range hc).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_map_of_congruence_le p h))
    (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)

end PadicPlancherelSL2.SLZ
