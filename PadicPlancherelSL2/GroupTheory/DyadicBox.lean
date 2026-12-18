/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.CongruenceTopology

/-!
# Integral representatives for bounded dyadic matrices

After multiplying the entries by 2^r the determinant is 2^(2r).
Integral determinant-one row operations give triangular representatives
whose lower-right entry determines the modulus for the upper-right entry.
-/

namespace PadicPlancherelSL2.SLZ.DyadicBox

open Matrix
local notation "MZ" => Matrix (Fin 2) (Fin 2) ℤ_[2]
local notation "MQ" => Matrix (Fin 2) (Fin 2) ℚ_[2]

/-- Bottom diagonal exponent and the reduced upper-right entry. -/
abbrev Label (N : ℕ) := Σ i : Fin (N+1), ZMod (2 ^ i.val)

private noncomputable def liftDigit (i : ℕ) (a : ZMod (2 ^ i)) : ℤ_[2] :=
  (toZModPow_surjective 2 i a).choose

private theorem liftDigit_spec (i : ℕ) (a : ZMod (2 ^ i)) :
    PadicInt.toZModPow i (liftDigit i a) = a :=
  (toZModPow_surjective 2 i a).choose_spec

private noncomputable def tri {N : ℕ} (s : Label N) : MZ :=
  !![2 ^ (N - s.1.val), liftDigit s.1.val s.2; 0, 2 ^ s.1.val]

private theorem tri_det {N : ℕ} (s : Label N) : (tri s).det = 2 ^ N := by
  simp only [det_fin_two, tri, of_apply, cons_val_zero, cons_val_one, mul_zero,
    sub_zero, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ s.1.isLt)]

private theorem two_not_unit : ¬ IsUnit (2 : ℤ_[2]) := by
  have h := PadicInt.norm_p (p := 2)
  norm_num at h
  rw [PadicInt.isUnit_iff, h]
  norm_num

private theorem unit_of_odd (x : ℤ_[2]) (h : ¬ (2 : ℤ_[2]) ∣ x) : IsUnit x := by
  rw [PadicInt.isUnit_iff]
  by_contra hn
  exact h ((PadicInt.norm_lt_one_iff_dvd _).mp (lt_of_le_of_ne (PadicInt.norm_le_one _) hn))

private theorem primitive_column {N : ℕ} (A : MZ) (hd : A.det = 2 ^ N) :
    ∃ j ≤ N, ∃ x y : ℤ_[2], A 0 0 = 2 ^ j * x ∧ A 1 0 = 2 ^ j * y ∧ IsCoprime x y := by
  classical
  let P (j : ℕ) := (2 : ℤ_[2]) ^ j ∣ A 0 0 ∧ (2 : ℤ_[2]) ^ j ∣ A 1 0
  let j := Nat.findGreatest P N
  have hj : j ≤ N := Nat.findGreatest_le _
  have hp : P j := Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P])
  obtain ⟨x, hx⟩ := hp.1
  obtain ⟨y, hy⟩ := hp.2
  refine ⟨j, hj, x, y, hx, hy, ?_⟩
  by_cases h : (2 : ℤ_[2]) ∣ x
  · have hn : ¬ (2 : ℤ_[2]) ∣ y := by
      intro h'
      have hs : P (j+1) := by
        unfold P
        rw [hx, hy, pow_succ]
        exact ⟨mul_dvd_mul dvd_rfl h, mul_dvd_mul dvd_rfl h'⟩
      have hdv : (2 : ℤ_[2]) ^ (j+1) ∣ 2 ^ N := by
        rw [← hd, det_fin_two]
        exact dvd_sub (dvd_mul_of_dvd_left hs.1 _) (dvd_mul_of_dvd_right hs.2 _)
      have hle := (pow_dvd_pow_iff (by norm_num) two_not_unit).mp hdv
      exact (Nat.not_succ_le_self j) (Nat.le_findGreatest hle hs)
    obtain ⟨b, hb⟩ := (unit_of_odd y hn).exists_left_inv
    exact ⟨0, b, by rw [zero_mul, zero_add, hb]⟩
  · obtain ⟨a, ha⟩ := (unit_of_odd x h).exists_left_inv
    exact ⟨a, 0, by rw [zero_mul, add_zero, ha]⟩

private theorem triangularize {N : ℕ} (A : MZ) (hd : A.det = 2 ^ N) :
    ∃ (s : Label N) (k : SLZ 2), A = k.val * tri s := by
  obtain ⟨j, hj, x, y, hx, hy, a, b, hab⟩ := primitive_column A hd
  let k : SLZ 2 := ⟨!![a, b; -y, x], by
    simp [det_fin_two]; linear_combination hab⟩
  let i : Fin (N+1) := ⟨N-j, by omega⟩
  let z := a * A 0 1 + b * A 1 1
  have hb : x * A 1 1 - A 0 1 * y = 2 ^ i.val := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ^ j ≠ 0)
    rw [← pow_add, show j + i.val = N by simp [i, Nat.add_sub_of_le hj]]
    rw [det_fin_two, hx, hy] at hd
    linear_combination hd
  let s : Label N := ⟨i, PadicInt.toZModPow i.val z⟩
  obtain ⟨t, ht⟩ := (toZModPow_eq_zero_iff 2 i.val (z - liftDigit i.val s.2)).mp
    (by rw [map_sub, liftDigit_spec]; exact sub_self _)
  rw [Nat.cast_ofNat] at ht
  let u : SLZ 2 := ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩
  have he : k.val * A = u.val * tri s := by
    have hj' : N - i.val = j := Nat.sub_sub_self hj
    ext l q
    fin_cases l <;> fin_cases q <;>
      simp [k, u, tri, s, hj', Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    · linear_combination 2 ^ j * hab
    · dsimp [z, s] at ht
      linear_combination ht
    · ring
    · linear_combination hb
  refine ⟨s, k⁻¹ * u, ?_⟩
  have hi : (k⁻¹).val * k.val = 1 :=
    congrArg (fun z : SLZ 2 => z.val) (inv_mul_cancel k)
  change A = (k⁻¹).val * u.val * tri s
  rw [mul_assoc, ← he, ← mul_assoc, hi, one_mul]

private theorem unique_label {N : ℕ} (s t : Label N) (k : SLZ 2)
    (he : k.val * tri s = tri t) : s = t := by
  obtain ⟨i, a⟩ := s
  obtain ⟨j, b⟩ := t
  have h00 := congrArg (fun A : MZ => A 0 0) he
  have h11 := congrArg (fun A : MZ => A 1 1) he
  have h01 := congrArg (fun A : MZ => A 0 1) he
  simp only [tri, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one, mul_zero, add_zero] at h00 h11 h01
  have hk : k.val 1 0 = 0 := by
    exact (mul_eq_zero.mp (show k.val 1 0 * 2 ^ (N - i.val) = 0 by
      simpa [tri, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : MZ => A 1 0) he)).resolve_right (by norm_num)
  rw [hk, zero_mul, zero_add] at h11
  have hd := pow_dvd_pow_iff (a := (2 : ℤ_[2])) (by norm_num) two_not_unit
    (n := i.val) (m := j.val)
  have hle : i.val ≤ j.val := hd.mp ⟨_, (mul_comm _ _).trans h11 |>.symm⟩
  have hge : N - i.val ≤ N - j.val :=
    (pow_dvd_pow_iff (by norm_num) two_not_unit).mp ⟨_, ((mul_comm _ _).trans h00).symm⟩
  obtain rfl : i = j := Fin.ext (by omega)
  have hu : k.val 0 0 = 1 := mul_right_cancel₀
    (by norm_num : (2 : ℤ_[2]) ^ (N - i.val) ≠ 0) (h00.trans (one_mul _).symm)
  rw [hu, one_mul] at h01
  have hdiv : (2 : ℤ_[2]) ^ i.val ∣ liftDigit i.val b - liftDigit i.val a :=
    ⟨k.val 0 1, by rw [← h01, add_sub_cancel_left, mul_comm]⟩
  have h := (toZModPow_eq_zero_iff 2 i.val _).mpr (by simpa using hdiv)
  rw [map_sub, liftDigit_spec, liftDigit_spec, sub_eq_zero] at h
  rw [h]

theorem card_label (N : ℕ) : Nat.card (Label N) = 2 ^ (N+1) - 1 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, ZMod.card]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
  have h := geom_sum_mul_add 1 (N+1) (R := ℕ)
  norm_num at h
  omega

/-- The entrywise ball of radius 2^r in the determinant-one group. -/
def InBox (r : ℕ) (g : G 2) : Prop := ∀ i j, ‖g.val i j‖ ≤ (2 : ℝ) ^ r

private noncomputable abbrev embed : MZ →+* MQ :=
  (PadicInt.Coe.ringHom (p := 2)).mapMatrix

private theorem embed_inj : Function.Injective embed := by
  intro A B h
  ext i j
  exact PadicInt.ext (congrArg (fun C : MQ => C i j) h)

private theorem norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private theorem scaled_iff (r : ℕ) (g : G 2) :
    InBox r g ↔ ∃ A : MZ, embed A = (2 : ℚ_[2]) ^ r • g.val := by
  have h (i j) : ‖((2 : ℚ_[2]) ^ r • g.val) i j‖ ≤ 1 ↔ ‖g.val i j‖ ≤ (2 : ℝ) ^ r := by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_two, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
  constructor
  · intro hg
    exact ⟨Matrix.of (fun i j => ⟨_, (h i j).mpr (hg i j)⟩), rfl⟩
  · rintro ⟨A, ha⟩ i j
    rw [← h, ← ha]
    exact (A i j).property

private theorem scaled_det {r : ℕ} (g : G 2) (A : MZ)
    (h : embed A = (2 : ℚ_[2]) ^ r • g.val) : A.det = 2 ^ (2 * r) := by
  apply PadicInt.ext
  change PadicInt.Coe.ringHom A.det = PadicInt.Coe.ringHom (2 ^ (2 * r))
  rw [RingHom.map_det, map_pow, map_ofNat]
  change (embed A).det = _
  rw [h, Matrix.det_smul, Fintype.card_fin, g.property, mul_one, ← pow_mul, Nat.mul_comm]

/-- Triangular representatives for the left K-action. -/
noncomputable def rep (r : ℕ) (s : Label (2 * r)) : G 2 :=
  ⟨((2 : ℚ_[2]) ^ r)⁻¹ • embed (tri s), by
    have ht : (embed (tri s)).det = (2 : ℚ_[2]) ^ (2 * r) := by
      unfold embed
      rw [← RingHom.map_det, tri_det, map_pow, map_ofNat]
    rw [Matrix.det_smul, Fintype.card_fin, ht, inv_pow, ← pow_mul, Nat.mul_comm r,
      inv_mul_cancel₀ (by norm_num)]⟩

private theorem scaled_rep (r : ℕ) (s : Label (2 * r)) :
    (2 : ℚ_[2]) ^ r • (rep r s).val = embed (tri s) :=
  smul_inv_smul₀ (by norm_num : (2 : ℚ_[2]) ^ r ≠ 0) _

theorem inBox_rep (r : ℕ) (s : Label (2 * r)) : InBox r (rep r s) :=
  (scaled_iff r _).mpr ⟨_, (scaled_rep r s).symm⟩

theorem decompose {r : ℕ} {g : G 2} (hg : InBox r g) :
    ∃ (s : Label (2 * r)) (k : SLZ 2), g = toG 2 k * rep r s := by
  obtain ⟨A, ha⟩ := (scaled_iff r g).mp hg
  obtain ⟨s, k, hk⟩ := triangularize A (scaled_det g A ha)
  refine ⟨s, k, Subtype.ext ?_⟩
  change g.val = embed k.val * (rep r s).val
  apply smul_right_injective MQ (by norm_num : (2 : ℚ_[2]) ^ r ≠ 0)
  dsimp only
  rw [← ha, hk, map_mul, ← mul_smul_comm, scaled_rep]

theorem rep_unique {r : ℕ} {s t : Label (2 * r)} (k : SLZ 2)
    (he : toG 2 k * rep r s = rep r t) : s = t := by
  apply unique_label s t k
  apply embed_inj
  rw [map_mul, ← scaled_rep, ← scaled_rep, mul_smul_comm]
  exact congrArg (fun g : G 2 => (2 : ℚ_[2]) ^ r • g.val) he

open scoped Matrix.Norms.Elementwise

private theorem product_bound {A B : MQ} {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) :
    ∀ i j, ‖(A * B) i j‖ ≤ a * b := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Padic.nonarchimedean _ _).trans
  rw [norm_mul, norm_mul]
  exact max_le (mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha 0 0)))
    (mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha 0 0)))

theorem integral_mul {r : ℕ} {g : G 2} (k : SLZ 2) (hg : InBox r g) :
    InBox r (toG 2 k * g) := by
  have hk : ∀ i j, ‖(toG 2 k).val i j‖ ≤ 1 := fun i j => (k.val i j).property
  have h := product_bound hk hg
  rw [one_mul] at h
  exact h

theorem inverse {r : ℕ} {g : G 2} (hg : InBox r g) : InBox r g⁻¹ := by
  intro i j
  change ‖g.val.adjugate i j‖ ≤ _
  rw [Matrix.adjugate_fin_two]
  unfold InBox at hg
  fin_cases i <;> fin_cases j <;> simp [hg]

/-- Conjugation by a matrix in the box costs at most 2r congruence levels. -/
theorem conjugate_mem {r n d : ℕ} {g u : G 2} (hg : InBox r g) (hn : d + 2 * r ≤ n)
    (hu : u ∈ (congruence 2 n).map (toG 2)) :
    g * u * g⁻¹ ∈ (congruence 2 d).map (toG 2) := by
  have hu' : u ∈ (congruence 2 (d+2 * r)).map (toG 2) :=
    Subgroup.map_mono (congruence_antitone 2 hn) hu
  have hb := (mem_map_congruence_iff 2 _ _).mp hu'
  rw [Matrix.norm_le_iff (by positivity), Nat.cast_ofNat] at hb
  have hh := product_bound (product_bound hg hb) (inverse hg)
  have hr : (2 : ℝ) ^ r * (2⁻¹) ^ (d + 2 * r) * 2 ^ r = (2⁻¹ : ℝ) ^ d := by
    rw [two_mul, pow_add, pow_add, inv_pow (2 : ℝ) r]
    field_simp
  rw [hr] at hh
  rw [mem_map_congruence_iff, Matrix.norm_le_iff (by positivity), Nat.cast_ofNat]
  have he : (g * u * g⁻¹).val - 1 = g.val * (u.val - 1) * (g⁻¹).val := by
    have hi : g.val * (g⁻¹).val = 1 :=
      congrArg (fun z : G 2 => z.val) (mul_inv_cancel g)
    rw [mul_sub, mul_one, sub_mul, hi]
    rfl
  rw [he]
  exact hh

end PadicPlancherelSL2.SLZ.DyadicBox
