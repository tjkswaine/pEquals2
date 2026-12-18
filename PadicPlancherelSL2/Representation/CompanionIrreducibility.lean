/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.OrdinaryIntertwining

/-!
# Irreducibility of the dyadic companion inductions

We exclude all nonintegral intertwiners using a primitive vector that
the given element sends into twice the standard lattice.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

private theorem large_column (g : G 2) (hg : g ∉ (toG 2).range) :
    ∃ i j, 1 < ‖g.val i j‖ ∧ ∀ k, ‖g.val k j‖ ≤ ‖g.val i j‖ := by
  have ho : ∃ i j, 1 < ‖g.val i j‖ := by
    by_contra! h
    let A : Matrix (Fin 2) (Fin 2) ℤ_[2] := Matrix.of fun i j => ⟨g.val i j, h i j⟩
    have hd : A.det = 1 := by
      apply PadicInt.ext
      change PadicInt.Coe.ringHom A.det = PadicInt.Coe.ringHom 1
      rw [RingHom.map_det, map_one]
      exact g.property
    exact hg ⟨⟨A, hd⟩, rfl⟩
  obtain ⟨a, j, ha⟩ := ho
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖g.val k j‖)
    Finset.univ_nonempty
  exact ⟨i, j, ha.trans_le (hi a (Finset.mem_univ _)), fun k => hi k (Finset.mem_univ _)⟩

/-- Normalizing a column gives a primitive integral vector and a bound on
its image that retains the size of the original column. -/
theorem contracts_column (g : G 2) (i j : Fin 2)
    (hi : 1 ≤ ‖(g⁻¹).val i j‖)
    (hmax : ∀ k, ‖(g⁻¹).val k j‖ ≤ ‖(g⁻¹).val i j‖) :
    ∃ v w : Fin 2 → ℤ_[2], (∃ r, v r = 1) ∧ (∀ k, ‖w k‖ ≤ ‖(g⁻¹).val i j‖⁻¹) ∧
      ∀ k, g.val k 0 * v 0 + g.val k 1 * v 1 = (w k : ℚ_[2]) := by
  let a := (g⁻¹).val i j
  have hp : 0 < ‖a‖ := zero_lt_one.trans_le hi
  have hn : a ≠ 0 := norm_pos_iff.mp hp
  have ht : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi
  let z : ℤ_[2] := ⟨a⁻¹, ht⟩
  have hv (k : Fin 2) : ‖(g⁻¹).val k j / a‖ ≤ 1 := by
    rw [norm_div, div_le_one hp]
    exact hmax k
  let v : Fin 2 → ℤ_[2] := fun k => ⟨(g⁻¹).val k j / a, hv k⟩
  let w : Fin 2 → ℤ_[2] := fun k => if k = j then z else 0
  refine ⟨v, w, ⟨i, PadicInt.ext (div_self hn)⟩, ?_, ?_⟩
  · intro k
    simp only [w]
    split
    · exact le_of_eq (PadicInt.norm_def.trans (norm_inv a))
    · simp
  · intro k
    have hm : (g.val * (g⁻¹).val) k j = (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) k j := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hm
    change g.val k 0 * ((g⁻¹).val 0 j / a) + g.val k 1 * ((g⁻¹).val 1 j / a) = _
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hm, Matrix.one_apply]
    by_cases h : k = j <;> simp [w, h, z, one_div]

/-- Scale a nonintegral column of g⁻¹ by its largest entry. The resulting
integral vector has a coordinate equal to 1 but g sends it into 2ℤ₂². -/
theorem contracts_primitive (g : G 2) (hg : g ∉ (toG 2).range) :
    ∃ v w : Fin 2 → ℤ_[2], (∃ i, v i = 1) ∧ (∀ i, 2 ∣ w i) ∧
      ∀ i, g.val i 0 * v 0 + g.val i 1 * v 1 = (w i : ℚ_[2]) := by
  obtain ⟨i, j, hi, hmax⟩ := large_column g⁻¹ (fun h => hg
    (by simpa using (toG 2).range.inv_mem h))
  obtain ⟨v, w, hv, hw, he⟩ := contracts_column g i j hi.le hmax
  exact ⟨v, w, hv, fun k => (PadicInt.norm_lt_one_iff_dvd _).mp
    ((hw k).trans_lt (inv_lt_one_of_one_lt₀ hi)), he⟩

private noncomputable def direction {R : Type*} [CommRing R] (x y : R) :
    Matrix (Fin 2) (Fin 2) R := !![-x * y, x * x; -y * y, x * y]

private noncomputable def shear (m : ℕ) (v : Fin 2 → ℤ_[2]) : congruence 2 m := by
  let u : SLZ 2 := ⟨1 + (2 : ℤ_[2]) ^ m • direction (v 0) (v 1), by
    simp [Matrix.det_fin_two, direction]
    ring⟩
  refine ⟨u, (mem_congruence_iff' 2 m u).mpr ?_⟩
  intro i j
  change (2 : ℤ_[2]) ^ m ∣ ((1 + (2 : ℤ_[2]) ^ m • direction (v 0) (v 1)) - 1) i j
  rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

private theorem shear_val (m : ℕ) (v : Fin 2 → ℤ_[2]) :
    (toG 2 (shear m v).val).val = 1 + (2 : ℚ_[2]) ^ m •
      direction (v 0 : ℚ_[2]) (v 1 : ℚ_[2]) := by
  change PadicInt.Coe.ringHom.mapMatrix
    (1 + (2 : ℤ_[2]) ^ m • direction (v 0) (v 1)) = _
  rw [map_add, map_one]
  have htwo : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, direction, htwo]

private theorem shear_relation (m : ℕ) (g : G 2) (v w : Fin 2 → ℤ_[2])
    (h : ∀ i, g.val i 0 * v 0 + g.val i 1 * v 1 = (w i : ℚ_[2])) :
    toG 2 (shear m w).val * g = g * toG 2 (shear m v).val := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    shear_val, shear_val, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  congr 2
  rw [← h 0, ← h 1]
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  let x : ℚ_[2] := v 0
  let y : ℚ_[2] := v 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [direction, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(g.val 0 0 * x + g.val 0 1 * y) * y * hd
  · linear_combination (g.val 0 0 * x + g.val 0 1 * y) * x * hd
  · linear_combination -(g.val 1 0 * x + g.val 1 1 * y) * y * hd
  · linear_combination (g.val 1 0 * x + g.val 1 1 * y) * x * hd

private def normForm {R : Type*} [CommRing R] (x y : R) : R := x * x - x * y + y * y

private theorem shear_character (m : ℕ) (v : Fin 2 → ℤ_[2]) :
    (baseChar m (shear m v) : ℂ) =
      ZMod.stdAddChar (PadicInt.toZModPow m (normForm (v 0) (v 1))) := by
  rw [baseChar, vertexTraceCharacter_apply,
    dividedCongruenceSymbol_of_eq 2 m m le_rfl (shear m v) (direction (v 0) (v 1)) rfl]
  congr 1
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [ellipticCompanion, RingHom.mapMatrix_apply, direction, normForm]
  ring

private theorem parity_obstruction (v w : Fin 2 → ℤ_[2]) (hv : ∃ i, v i = 1)
    (hw : ∀ i, 2 ∣ w i) :
    ¬ (2 : ℤ_[2]) ∣ normForm (w 0) (w 1) - normForm (v 0) (v 1) := by
  let r := PadicInt.toZModPow (p := 2) 1
  have hzero (x : ℤ_[2]) : r x = 0 ↔ 2 ∣ x := by
    simpa using toZModPow_eq_zero_iff 2 1 x
  have htest : ∀ x y : ZMod (2 ^ 1), x = 1 ∨ y = 1 → normForm x y ≠ 0 := by decide
  have hne : normForm (r (v 0)) (r (v 1)) ≠ 0 := by
    apply htest
    obtain ⟨i, hi⟩ := hv
    fin_cases i
    · exact Or.inl ((congrArg r hi).trans (map_one _))
    · exact Or.inr ((congrArg r hi).trans (map_one _))
  intro hd
  have h := (hzero _).mpr hd
  simp only [map_sub, normForm, map_add, map_mul, (hzero _).mpr (hw 0), (hzero _).mpr (hw 1),
    zero_mul, sub_zero, add_zero, zero_sub, neg_eq_zero] at h
  exact hne h

/-- Every nonintegral element contracts a primitive vector. The associated
shear detects the failure of intertwining already modulo two. -/
theorem noOuterIntertwining (m : ℕ) (hm : 1 ≤ m) : NoOuterIntertwining m := by
  intro g hg
  by_contra hn
  obtain ⟨v, w, hv, hw, he⟩ := contracts_primitive g hn
  have hc := hg _ _ (shear_relation m g v w he)
  rw [← Units.val_inj, shear_character, shear_character,
    (ZMod.injective_stdAddChar (N := 2 ^ m)).eq_iff, ← sub_eq_zero,
    ← map_sub, toZModPow_eq_zero_iff] at hc
  exact parity_obstruction v w hv hw ((show (2 : ℤ_[2]) ∣ 2 ^ m by
    simpa using pow_dvd_pow (2 : ℤ_[2]) hm).trans hc)

/-- Each companion extension at precision m ≥ 2 induces irreducibly. -/
theorem induced_irreducible (m : ℕ) (hm : 2 ≤ m) (χ : Extension m) :
    Representation.IsIrreducible (induced m χ).π :=
  induced_irreducible_of_noOuter hm (noOuterIntertwining m (by omega)) χ

/-- For a fixed companion and level the extension determines the equivalence class
injectively. -/
theorem induced_equiv_iff (m : ℕ) (hm : 2 ≤ m) (χ θ : Extension m) :
    Nonempty ((induced m χ).π.Equiv (induced m θ).π) ↔ χ = θ := by
  constructor
  · rintro ⟨e⟩
    exact extension_eq_of_equiv hm (noOuterIntertwining m (by omega)) e
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩


/-- A primitive vector contracted into the level-n lattice gives a
nontrivial character value on the left and a level-n element on the right. -/
theorem detecting_shear (m n : ℕ) (hm : 1 ≤ m) (g : G 2)
    (v w : Fin 2 → ℤ_[2]) (hv : ∃ i, v i = 1) (hw : ∀ k, (2 : ℤ_[2]) ^ n ∣ w k)
    (he : ∀ k, (g⁻¹).val k 0 * v 0 + (g⁻¹).val k 1 * v 1 = (w k : ℚ_[2])) :
    ∃ a : congruence 2 m, baseChar m a ≠ 1 ∧
      ∃ b ∈ (congruence 2 n).map (toG 2), toG 2 a.val * g = g * b := by
  refine ⟨shear m v, ?_, toG 2 (shear m w).val, ?_, ?_⟩
  · intro hc
    have hz : baseChar m (shear m (fun _ => 0)) = 1 := by
      rw [← Units.val_inj, shear_character]
      simp [normForm]
    have hh := hz.trans hc.symm
    rw [← Units.val_inj, shear_character, shear_character,
      (ZMod.injective_stdAddChar (N := 2 ^ m)).eq_iff, ← sub_eq_zero,
      ← map_sub, toZModPow_eq_zero_iff] at hh
    exact parity_obstruction v _ hv (fun _ => dvd_zero _) ((show (2 : ℤ_[2]) ∣ 2 ^ m by
      simpa using pow_dvd_pow (2 : ℤ_[2]) hm).trans hh)
  · refine ⟨(shear m w).val, (mem_congruence_iff' 2 n _).mpr ?_, rfl⟩
    intro i j
    change (2 : ℤ_[2]) ^ n ∣ ((1 + (2 : ℤ_[2]) ^ m • direction (w 0) (w 1)) - 1) i j
    rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    apply dvd_mul_of_dvd_right
    fin_cases i <;> fin_cases j <;>
      exact dvd_mul_of_dvd_right (hw _) _
  · have h := shear_relation m g⁻¹ v w he
    have h' := congrArg (fun x => g * x * g) h
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel_right] using h'.symm


/-- A shear at depth 2m−1 still detects every primitive direction. If the
image column is divisible by 2^r the conjugate gains two factors of 2^r. -/
theorem last_detecting_shear (m r : ℕ) (hm : 1 ≤ m) (g : G 2)
    (v w : Fin 2 → ℤ_[2]) (hv : ∃ i, v i = 1) (hw : ∀ k, (2 : ℤ_[2]) ^ r ∣ w k)
    (he : ∀ k, (g⁻¹).val k 0 * v 0 + (g⁻¹).val k 1 * v 1 = (w k : ℚ_[2])) :
    ∃ a : congruence 2 m, baseChar m a ≠ 1 ∧
      ∃ b ∈ (congruence 2 (2 * m - 1 + 2 * r)).map (toG 2),
        toG 2 a.val * g = g * b := by
  let d := m - 1
  let a := Subgroup.inclusion (congruence_antitone 2 (Nat.le_add_right m d)) (shear (m+d) v)
  refine ⟨a, ?_, toG 2 (shear (m+d) w).val, ?_, ?_⟩
  · have ha : a.val.val = 1 + ((2 : ℕ) : ℤ_[2]) ^ m •
        ((2 : ℤ_[2]) ^ d • direction (v 0) (v 1)) := by
      change 1 + (2 : ℤ_[2]) ^ (m + d) • direction (v 0) (v 1) = _
      rw [pow_add, mul_smul, Nat.cast_ofNat]
    have hc : (baseChar m a : ℂ) = ZMod.stdAddChar
        (PadicInt.toZModPow m ((2 : ℤ_[2]) ^ d * normForm (v 0) (v 1))) := by
      rw [baseChar, vertexTraceCharacter_apply, dividedCongruenceSymbol_of_eq 2 m m le_rfl a _ ha]
      congr 1
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [ellipticCompanion, RingHom.mapMatrix_apply, direction, normForm]
      ring
    intro h
    have hz : PadicInt.toZModPow m ((2 : ℤ_[2]) ^ d * normForm (v 0) (v 1)) = 0 := by
      apply ZMod.injective_stdAddChar (N := 2 ^ m)
      rw [← hc, h]
      simp
    have hd := (toZModPow_eq_zero_iff 2 m _).mp hz
    have hp : (2 : ℤ_[2]) ^ m = 2 ^ d * 2 := by
      rw [← pow_succ, show d + 1 = m by unfold d; omega]
    rw [Nat.cast_ofNat, hp] at hd
    have hn := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ_[2]) ^ d ≠ 0)).mp hd
    apply parity_obstruction v (fun _ => 0) hv (fun _ => dvd_zero _)
    rw [show normForm (0 : ℤ_[2]) 0 = 0 by simp [normForm], zero_sub, dvd_neg]
    exact hn
  · refine ⟨(shear (m+d) w).val, (mem_congruence_iff' 2 _ _).mpr ?_, rfl⟩
    intro i j
    change (2 : ℤ_[2]) ^ (2*m-1+2*r) ∣
      ((1 + (2 : ℤ_[2]) ^ (m+d) • direction (w 0) (w 1)) - 1) i j
    rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul,
      show 2*m-1+2*r = m+d+(r+r) by unfold d; omega, pow_add _ (m+d), pow_add _ r]
    apply mul_dvd_mul dvd_rfl
    fin_cases i <;> fin_cases j
    · exact mul_dvd_mul (dvd_neg.mpr (hw 0)) (hw 1)
    · exact mul_dvd_mul (hw 0) (hw 0)
    · exact mul_dvd_mul (dvd_neg.mpr (hw 1)) (hw 1)
    · exact mul_dvd_mul (hw 0) (hw 1)
  · have h := shear_relation (m+d) g⁻¹ v w he
    have h' := congrArg (fun x => g * x * g) h
    change toG 2 (shear (m+d) v).val * g = _
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel_right] using h'.symm

end PadicPlancherelSL2.SLZ.Ordinary
