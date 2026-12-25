/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CharacterStabilizers

/-!
# Dyadic edge trace characters

Pairing with the edge lattice costs one digit on the upper-right entry
of the conjugacy difference. We compute the resulting conditions and
specialize them to the companion matrix of a ramified quadratic extension.
-/

namespace PadicPlancherelSL2.SLZ

open Matrix

private theorem two_pow_dvd {n : ℕ} (hn : 1 ≤ n) : (2 : ℤ_[2]) ∣ 2 ^ n := by
  simpa using pow_dvd_pow (2 : ℤ_[2]) hn

private theorem unit_of_even_sub_one {a : ℤ_[2]} (ha : 2 ∣ a - 1) : IsUnit a := by
  by_contra h
  have hd : (2 : ℤ_[2]) ∣ a := by
    simpa using (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hne : ¬ IsUnit (2 : ℤ_[2]) := PadicInt.not_isUnit_iff.mpr
    ((PadicInt.norm_lt_one_iff_dvd _).mpr (by simp))
  exact hne (isUnit_of_dvd_one (by simpa using dvd_sub hd ha))

private theorem edge_entries (n : ℕ) (hn : 1 ≤ n) (x : SLZ 2) :
    x ∈ sphereJr 2 n ↔ (∀ i, (2 : ℤ_[2]) ^ n ∣ x.val i i - 1) ∧
      (2 : ℤ_[2]) ^ n ∣ x.val 0 1 ∧ (2 : ℤ_[2]) ^ (n + 1) ∣ x.val 1 0 := by
  change ((∀ i, (2 : ℤ_[2]) ^ (n - sphereExp 2 + 1) ∣ (x.val i i - 1)) ∧
    (2 : ℤ_[2]) ^ (n - sphereExp 2 + sphereExp 2) ∣ x.val 0 1 ∧
    (2 : ℤ_[2]) ^ (n - sphereExp 2 + sphereExp 2 + 1) ∣ x.val 1 0) ↔ _
  simp only [sphereExp, if_true, show n - 1 + 1 = n by omega]

private theorem edge_trace_test (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ 2 * n)
    (D : Matrix (Fin 2) (Fin 2) ℤ_[2]) (x : SLZ 2) (hx : x ∈ sphereJr 2 n) :
    (2 : ℤ_[2]) ^ m ∣ (D * (x.val - 1)).trace ↔
      (2 : ℤ_[2]) ^ m ∣ (D 0 0 - D 1 1) * (x.val 0 0 - 1) +
        D 1 0 * x.val 0 1 + D 0 1 * x.val 1 0 := by
  obtain ⟨hd, hu, hl⟩ := (edge_entries n hn x).mp hx
  have hk : x ∈ congruence 2 n := by
    refine (mem_congruence_iff 2 n x).mpr ⟨hd, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu
    · exact (pow_dvd_pow _ (Nat.le_succ n)).trans hl
    · exact (hij rfl).elim
  have ht : (2 : ℤ_[2]) ^ m ∣ x.val 0 0 + x.val 1 1 - 2 :=
    (pow_dvd_pow _ hm).trans (congruence_trace_dvd 2 n x hk)
  conv_rhs => rw [← dvd_add_left (dvd_mul_of_dvd_right ht (D 1 1))]
  apply iff_of_eq
  congr 1
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

private theorem edge_trace_dual (n r : ℕ) (hn : 1 ≤ n) (hm : n + (r + 1) ≤ 2 * n)
    (D : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    (∀ x : sphereJr 2 n, (2 : ℤ_[2]) ^ (n + (r + 1)) ∣ (D * (x.val.val - 1)).trace) ↔
      (2 : ℤ_[2]) ^ (r + 1) ∣ D 1 0 ∧ (2 : ℤ_[2]) ^ r ∣ D 0 1 ∧
      (2 : ℤ_[2]) ^ (r + 1) ∣ D 0 0 - D 1 1 := by
  have hu : IsUnit (1 + (2 : ℤ_[2]) ^ n) :=
    unit_of_even_sub_one (by simpa using two_pow_dvd hn)
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have hy' : (2 : ℤ_[2]) ^ n ∣ y - 1 := by
    refine ⟨-y, ?_⟩
    linear_combination hy
  have hpow : (2 : ℤ_[2]) ^ (n + (r + 1)) = 2 ^ r * 2 ^ (n + 1) := by
    rw [← pow_add, show n + (r + 1) = r + (n + 1) by omega]
  constructor
  · intro h
    have test (x : SLZ 2) (hx : x ∈ sphereJr 2 n) :=
      (edge_trace_test n _ hn hm D x hx).mp (h ⟨x, hx⟩)
    have cancel (a : ℤ_[2]) :
        2 ^ (n + (r + 1)) ∣ a * 2 ^ n ↔ 2 ^ (r + 1) ∣ a := by
      rw [pow_add, mul_comm a, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2 : ℤ_[2]) ≠ 0))]
    refine ⟨(cancel _).mp ?_, ?_, (cancel _).mp ?_⟩
    · let x : SLZ 2 := ⟨!![1, 2 ^ n; 0, 1], by simp [Matrix.det_fin_two_of]⟩
      have hx : x ∈ sphereJr 2 n := by
        rw [edge_entries n hn]
        exact ⟨fun i => by fin_cases i <;> simp [x], dvd_rfl, dvd_zero _⟩
      simpa [x] using test x hx
    · let x : SLZ 2 := ⟨!![1, 0; 2 ^ (n + 1), 1], by simp [Matrix.det_fin_two_of]⟩
      have hx : x ∈ sphereJr 2 n := by
        rw [edge_entries n hn]
        exact ⟨fun i => by fin_cases i <;> simp [x], dvd_zero _, dvd_rfl⟩
      rw [← mul_dvd_mul_iff_right (pow_ne_zero (n + 1) (by norm_num : (2 : ℤ_[2]) ≠ 0)), ← hpow]
      simpa [x] using test x hx
    · let x : SLZ 2 := ⟨!![1 + 2 ^ n, 0; 0, y], by simpa [Matrix.det_fin_two_of] using hy⟩
      have hx : x ∈ sphereJr 2 n := by
        rw [edge_entries n hn]
        refine ⟨?_, dvd_zero _, dvd_zero _⟩
        intro i
        fin_cases i
        · simp [x]
        · exact hy'
      simpa [x] using test x hx
  · rintro ⟨hu', hl, hd⟩ x
    rw [edge_trace_test n _ hn hm D _ x.property]
    obtain ⟨hx, hb, hc⟩ := (edge_entries n hn _).mp x.property
    apply dvd_add
    · rw [pow_add, mul_comm]
      exact dvd_add (mul_dvd_mul hd (hx 0)) (mul_dvd_mul hu' hb)
    · rw [hpow]
      exact mul_dvd_mul hl hc

/-- At precision n + r + 1, three divisibilities characterize the stabilizer.
The parameter is given by an arbitrary integral lift of the finite matrix. -/
theorem edgeTrace_stabilizer_iff_entries (n r : ℕ)
    (hm : n + (r + 1) ≤ 2 * (n - sphereExp 2))
    (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (g : SLZ 2) :
    stabilizesCharacter 2 (edgeTraceCharacter 2 n (n + (r + 1)) hm
      ((PadicInt.toZModPow _).mapMatrix B)) g ↔
    let D := (g⁻¹).val * B * g.val - B
    (2 : ℤ_[2]) ∣ g.val 1 0 ∧
    (2 : ℤ_[2]) ^ (r + 1) ∣ D 1 0 ∧ (2 : ℤ_[2]) ^ r ∣ D 0 1 ∧
    (2 : ℤ_[2]) ^ (r + 1) ∣ D 0 0 - D 1 1 := by
  have hn : 1 ≤ n := by omega
  have hm' : n + (r + 1) ≤ 2 * n := by omega
  rw [edgeTrace_stabilizer_iff, sphereJr_normalizer_iff n hn, reduceMod_coe_apply,
    toZModPow_eq_zero_iff, pow_one]
  dsimp only
  rw [← edge_trace_dual n r hn hm']
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  let f := PadicInt.toZModPow (p := 2) (n + (r + 1))
  refine Iff.trans ?_ (toZModPow_eq_zero_iff 2 (n + (r + 1)) _)
  rw [AddMonoidHom.map_trace]
  change _ ↔ (f.mapMatrix (((g⁻¹).val * B * g.val - B) * (x.val.val - 1))).trace = 0
  rw [map_mul, map_sub, map_mul, map_mul, map_sub, map_one]
  rfl

open Polynomial in
/-- A norm equation correct to s+1 digits can be made exact while keeping
s digits of the odd coordinate and the whole other coordinate. -/
private theorem lift_square (s : ℕ) (hs : 2 ≤ s) (d z : ℤ_[2]) (hd : IsUnit d)
    (he : (2 : ℤ_[2]) ^ (s + 1) ∣ d ^ 2 - z) :
    ∃ x : ℤ_[2], x ^ 2 = z ∧ (2 : ℤ_[2]) ^ s ∣ x - d := by
  obtain ⟨e, he⟩ := he
  obtain ⟨v, hv⟩ := hd.exists_right_inv
  let q : ℤ_[2] := 2 ^ (s - 1)
  have hq : 2 ∣ q := two_pow_dvd (by omega : 1 ≤ s - 1)
  let F : Polynomial ℤ_[2] := C e + C d * X + C q * X ^ 2
  have hf (w : ℤ_[2]) : F.aeval w = e + d * w + q * w ^ 2 := by simp [F]
  have hder (w : ℤ_[2]) : F.derivative.aeval w = d + q * (2 * w) := by
    simp [F, derivative_mul, derivative_pow]
  let a := -e * v
  have hda : e + d * a = 0 := by
    dsimp [a]
    linear_combination -e * hv
  have hu : IsUnit (d + q * (2 * a)) := by
    by_contra h
    have h' := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have heven : (2 : ℤ_[2]) ∣ d :=
      (dvd_add_left (dvd_mul_of_dvd_left hq _)).mp (by simpa using h')
    exact PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr
      (by simpa using heven)) hd
  have hsmall : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hder, PadicInt.isUnit_iff.mp hu, one_pow, hf, hda, zero_add,
      PadicInt.norm_lt_one_iff_dvd]
    simpa using dvd_mul_of_dvd_left hq (a ^ 2)
  obtain ⟨w, hw, _⟩ := hensels_lemma hsmall
  rw [hf] at hw
  refine ⟨d + 2 ^ s * w, ?_, ⟨w, by ring⟩⟩
  have hsq : (2 : ℤ_[2]) ^ (s + 1) * q = (2 ^ s) ^ 2 := by
    dsimp [q]
    rw [← pow_add, ← pow_mul, show s + 1 + (s - 1) = s * 2 by omega]
  rw [pow_succ] at he hsq
  linear_combination he + (2 ^ s * 2) * hw - w ^ 2 * hsq

/-- The quadratic companion with square δ times the identity. -/
noncomputable def quadraticCompanion (δ : ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  !![0, 1; δ, 0]

/-- The integral centralizer. For δ of valuation one this is a ramified
norm-one torus. -/
noncomputable def quadraticCentralizer (δ : ℤ_[2]) : Subgroup (SLZ 2) where
  carrier := {t | quadraticCompanion δ * t.val = t.val * quadraticCompanion δ}
  one_mem' := by simp
  mul_mem' := by
    intro t u ht hu
    change quadraticCompanion δ * t.val = t.val * quadraticCompanion δ at ht
    change quadraticCompanion δ * u.val = u.val * quadraticCompanion δ at hu
    change quadraticCompanion δ * (t * u).val = (t * u).val * quadraticCompanion δ
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ht, mul_assoc, hu, mul_assoc]
  inv_mem' := by
    intro t ht
    change quadraticCompanion δ * t.val = t.val * quadraticCompanion δ at ht
    change quadraticCompanion δ * (t⁻¹).val = (t⁻¹).val * quadraticCompanion δ
    have h := congrArg (fun A => (t⁻¹).val * A * (t⁻¹).val) ht.symm
    rw [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, mul_assoc, mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      mul_one] at h
    exact h

theorem mem_quadraticCentralizer_iff (δ : ℤ_[2]) (t : SLZ 2) :
    t ∈ quadraticCentralizer δ ↔ ∃ x y : ℤ_[2], t.val = !![x, y; δ * y, x] := by
  change quadraticCompanion δ * t.val = t.val * quadraticCompanion δ ↔ _
  constructor
  · intro h
    have hc := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ_[2] => A 0 0) h
    have hd := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ_[2] => A 0 1) h
    simp [quadraticCompanion, Matrix.mul_apply, Fin.sum_univ_two] at hc hd
    refine ⟨t.val 0 0, t.val 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hd, mul_comm]
  · rintro ⟨x, y, he⟩
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadraticCompanion, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem companion_difference (δ : ℤ_[2]) (g : SLZ 2) :
    let a := g.val 0 0
    let b := g.val 0 1
    let c := g.val 1 0
    let d := g.val 1 1
    (g⁻¹).val * quadraticCompanion δ * g.val - quadraticCompanion δ =
      !![d * c - δ * a * b, d ^ 2 - δ * b ^ 2 - 1;
         δ * a ^ 2 - c ^ 2 - δ, -(d * c - δ * a * b)] := by
  dsimp only
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.eta_fin_two g.val, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticCompanion] <;> ring

private theorem approx_quadratic (s : ℕ) (hs : 2 ≤ s) (δ a b c d : ℤ_[2])
    (hdet : a * d - b * c = 1) (hc : 2 ∣ c)
    (h1 : 2 ^ (s + 1) ∣ d ^ 2 - δ * b ^ 2 - 1)
    (h2 : 2 ^ (s + 1 + 1) ∣ (d * c - δ * a * b) - -(d * c - δ * a * b)) :
    ∃ x : ℤ_[2], x ^ 2 = 1 + δ * b ^ 2 ∧
      2 ^ s ∣ x - a ∧ 2 ^ s ∣ x - d ∧ 2 ^ (s + 1) ∣ δ * b - c := by
  have hd : IsUnit d := by
    apply isUnit_of_mul_isUnit_right (x := a)
    apply unit_of_even_sub_one
    rw [show a * d - 1 = b * c by linear_combination hdet]
    exact dvd_mul_of_dvd_right hc b
  have he : 2 ^ (s + 1) ∣ d * c - δ * a * b := by
    rw [pow_succ, sub_neg_eq_add, ← mul_two,
      mul_dvd_mul_iff_right (by norm_num : (2 : ℤ_[2]) ≠ 0)] at h2
    exact h2
  have hcb : 2 ^ (s + 1) ∣ c - δ * b := by
    have h := dvd_sub (dvd_mul_of_dvd_right he d) (dvd_mul_of_dvd_right h1 c)
    convert h using 1
    linear_combination δ * b * hdet
  have had : 2 ^ (s + 1) ∣ d - a := by
    apply hd.dvd_mul_left.mp
    have h := dvd_sub h1 (dvd_mul_of_dvd_right hcb b)
    convert h using 1
    linear_combination -hdet
  obtain ⟨x, hx, hx'⟩ := lift_square s hs d (1 + δ * b ^ 2)
    hd (by rw [show d ^ 2 - (1 + δ * b ^ 2) = d ^ 2 - δ * b ^ 2 - 1 by ring]; exact h1)
  have hp := pow_dvd_pow (2 : ℤ_[2]) (Nat.le_succ s)
  refine ⟨x, hx, ?_, hx', ?_⟩
  · simpa using dvd_add hx' (hp.trans had)
  · simpa using dvd_neg.mpr hcb

private theorem quadratic_factor (s : ℕ) (hs : 2 ≤ s) (δ : ℤ_[2]) (hδ : 2 ∣ δ)
    (g : SLZ 2) (hc : (2 : ℤ_[2]) ∣ g.val 1 0)
    (h1 : (2 : ℤ_[2]) ^ (s + 1) ∣ g.val 1 1 ^ 2 - δ * g.val 0 1 ^ 2 - 1)
    (h2 : (2 : ℤ_[2]) ^ (s + 1 + 1) ∣ (g.val 1 1 * g.val 1 0 - δ * g.val 0 0 * g.val 0 1) -
      -(g.val 1 1 * g.val 1 0 - δ * g.val 0 0 * g.val 0 1)) :
    ∃ t ∈ quadraticCentralizer δ, ∃ k ∈ sphereJr 2 s, g = t * k := by
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨x, hx, ha, hd, hb⟩ := approx_quadratic s hs δ _ _ _ _ hdet hc h1 h2
  let b := g.val 0 1
  let t : SLZ 2 := ⟨!![x, b; δ * b, x], by
    rw [Matrix.det_fin_two_of]
    dsimp only [b]
    linear_combination hx⟩
  have ht : t ∈ quadraticCentralizer δ := (mem_quadraticCentralizer_iff δ t).mpr ⟨x, b, rfl⟩
  refine ⟨t, ht, t⁻¹ * g, ?_, by simp⟩
  have he : reduceMod 2 s t = reduceMod 2 s g := by
    ext i j
    rw [reduceMod_coe_apply, reduceMod_coe_apply, ← sub_eq_zero, ← map_sub,
      toZModPow_eq_zero_iff]
    fin_cases i <;> fin_cases j
    · exact ha
    · exact (show (2 : ℤ_[2]) ^ s ∣ b - b by simp)
    · exact (pow_dvd_pow _ (Nat.le_succ s)).trans hb
    · exact hd
  have hk : t⁻¹ * g ∈ congruence 2 s := by
    change reduceMod 2 s (t⁻¹ * g) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  obtain ⟨hdiag, hoff⟩ := (mem_congruence_iff 2 s _).mp hk
  refine (edge_entries s (by omega) _).mpr ⟨hdiag, hoff 0 1 (by decide), ?_⟩
  have hmul : (2 : ℤ_[2]) ^ (s + 1) ∣ δ * b * (x - g.val 0 0) := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left hδ _) ha
  have h := dvd_sub hmul (dvd_mul_of_dvd_right hb x)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change (2 : ℤ_[2]) ^ (s + 1) ∣ -(δ * b) * g.val 0 0 + x * g.val 1 0
  change (2 : ℤ_[2]) ^ (s + 1) ∣ δ * b * (x - g.val 0 0) - x * (δ * b - g.val 1 0) at h
  convert h using 1
  ring

private theorem sq_sub_one_dvd (s : ℕ) (hs : 1 ≤ s) {a : ℤ_[2]} (h : 2 ^ s ∣ a - 1) :
    2 ^ (s + 1) ∣ a ^ 2 - 1 := by
  have ha : 2 ∣ a + 1 := by
    rw [show a + 1 = a - 1 + 2 by ring]
    exact dvd_add ((two_pow_dvd hs).trans h) dvd_rfl
  rw [pow_succ, show a ^ 2 - 1 = (a - 1) * (a + 1) by ring]
  exact mul_dvd_mul h ha

private theorem edge_fixes_companion (s : ℕ) (hs : 1 ≤ s) (δ : ℤ_[2]) (hδ : 2 ∣ δ)
    (k : SLZ 2) (hk : k ∈ sphereJr 2 s) :
    let D := (k⁻¹).val * quadraticCompanion δ * k.val - quadraticCompanion δ
    (2 : ℤ_[2]) ^ (s + 1 + 1) ∣ D 1 0 ∧ (2 : ℤ_[2]) ^ (s + 1) ∣ D 0 1 ∧
    (2 : ℤ_[2]) ^ (s + 1 + 1) ∣ D 0 0 - D 1 1 := by
  obtain ⟨hd, hb, hc⟩ := (edge_entries s hs k).mp hk
  dsimp only
  rw [companion_difference]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hm := mul_dvd_mul hδ (sq_sub_one_dvd s hs (hd 0))
    have hl := mul_dvd_mul hc hc
    rw [← pow_succ'] at hm
    rw [← pow_add] at hl
    have h := dvd_sub hm
      ((pow_dvd_pow (2 : ℤ_[2]) (show s + 1 + 1 ≤ s + 1 + (s + 1) by omega)).trans hl)
    convert h using 1
    ring
  · have hb' := mul_dvd_mul hb hb
    rw [← pow_add] at hb'
    have h := dvd_sub (sq_sub_one_dvd s hs (hd 1))
      (dvd_mul_of_dvd_right ((pow_dvd_pow (2 : ℤ_[2]) (show s + 1 ≤ s + s by omega)).trans hb') δ)
    convert h using 1
    ring
  · have h := mul_dvd_mul (dvd_mul_of_dvd_left hδ (k.val 0 0)) hb
    rw [← pow_succ'] at h
    rw [pow_succ, sub_neg_eq_add, ← mul_two]
    exact mul_dvd_mul (dvd_sub (dvd_mul_of_dvd_right hc _) h) dvd_rfl

private theorem centralizer_left (δ : ℤ_[2]) (t k : SLZ 2) (ht : t ∈ quadraticCentralizer δ) :
    ((t * k)⁻¹).val * quadraticCompanion δ * (t * k).val =
      (k⁻¹).val * quadraticCompanion δ * k.val := by
  change quadraticCompanion δ * t.val = t.val * quadraticCompanion δ at ht
  rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    mul_assoc _ (quadraticCompanion δ), ← mul_assoc (quadraticCompanion δ), ht,
    ← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul]
  simp

/-- For an even quadratic parameter, at excess precision s+2 with s ≥ 2,
the stabilizer is the integral centralizer times the depth-s edge group. -/
theorem quadraticEdge_stabilizer_iff_torus_mul_sphereJr
    (n s : ℕ) (hs : 2 ≤ s) (hm : n + (s + 2) ≤ 2 * (n - sphereExp 2))
    (δ : ℤ_[2]) (hδ : 2 ∣ δ) (g : SLZ 2) :
    stabilizesCharacter 2 (edgeTraceCharacter 2 n (n + (s + 2)) hm
      ((PadicInt.toZModPow _).mapMatrix (quadraticCompanion δ))) g ↔
    ∃ t ∈ quadraticCentralizer δ, ∃ k ∈ sphereJr 2 s, g = t * k := by
  rw [edgeTrace_stabilizer_iff_entries n (s + 1)]
  dsimp only
  constructor
  · rw [companion_difference]
    rintro ⟨hc, _, h1, h2⟩
    exact quadratic_factor s hs δ hδ g hc h1 h2
  · rintro ⟨t, ht, k, hk, rfl⟩
    rw [centralizer_left δ t k ht]
    refine ⟨?_, edge_fixes_companion s (by omega) δ hδ k hk⟩
    obtain ⟨x, y, he⟩ := (mem_quadraticCentralizer_iff δ t).mp ht
    have hc := ((edge_entries s (by omega) k).mp hk).2.2
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, he]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hδ y) _)
      (dvd_mul_of_dvd_right ((two_pow_dvd (by omega : 1 ≤ s + 1)).trans hc) _)

private theorem parity_two (z : ℤ_[2]) : 2 ∣ z ∨ 2 ∣ z - 1 := by
  have h : ∀ a : ZMod (2 ^ 1), a = 0 ∨ a - 1 = 0 := by decide
  have ht := h (PadicInt.toZModPow 1 z)
  rw [← map_one (PadicInt.toZModPow (p := 2) 1), ← map_sub, toZModPow_eq_zero_iff,
    toZModPow_eq_zero_iff, pow_one] at ht
  exact ht

private theorem iwahori_diag (g : SLZ 2) (hc : (2 : ℤ_[2]) ∣ g.val 1 0) :
    (2 : ℤ_[2]) ∣ g.val 0 0 - 1 ∧ (2 : ℤ_[2]) ∣ g.val 1 1 - 1 := by
  have he := g.property
  rw [Matrix.det_fin_two] at he
  have h : ¬ (2 : ℤ_[2]) ∣ g.val 0 0 * g.val 1 1 := by
    intro hd
    have hone : (2 : ℤ_[2]) ∣ 1 := he ▸ dvd_sub hd (dvd_mul_of_dvd_right hc (g.val 0 1))
    exact PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr
      (by simp)) (isUnit_of_dvd_one hone)
  exact ⟨(parity_two _).resolve_left (fun ha => h (dvd_mul_of_dvd_left ha _)),
    (parity_two _).resolve_left (fun hd => h (dvd_mul_of_dvd_right hd _))⟩

/-- The second excess digit still leaves the entire Iwahori for even δ. -/
theorem quadraticEdge_stabilizer_second_precision (n : ℕ)
    (hm : n + 2 ≤ 2 * (n - sphereExp 2)) (δ : ℤ_[2]) (hδ : 2 ∣ δ) (g : SLZ 2) :
    stabilizesCharacter 2 (edgeTraceCharacter 2 n (n + 2) hm
      ((PadicInt.toZModPow _).mapMatrix (quadraticCompanion δ))) g ↔
    (2 : ℤ_[2]) ∣ g.val 1 0 := by
  rw [edgeTrace_stabilizer_iff_entries n 1]
  dsimp only
  rw [companion_difference]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, pow_one]
  refine ⟨And.left, fun hc => ⟨hc, ?_, ?_, ?_⟩⟩
  · have ha := (iwahori_diag g hc).1
    have h := dvd_sub (mul_dvd_mul hδ (dvd_mul_of_dvd_left ha (g.val 0 0 + 1)))
      (mul_dvd_mul hc hc)
    rw [show 1 + 1 = 2 by rfl, sq (2 : ℤ_[2])]
    convert h using 1
    ring
  · have hd := (iwahori_diag g hc).2
    have h := dvd_sub (dvd_mul_of_dvd_left hd (g.val 1 1 + 1))
      (dvd_mul_of_dvd_left hδ (g.val 0 1 ^ 2))
    convert h using 1
    ring
  · rw [pow_succ, pow_one, sub_neg_eq_add, ← mul_two]
    exact mul_dvd_mul (dvd_sub (dvd_mul_of_dvd_right hc _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hδ _) _)) dvd_rfl

/-- For δ = 2u with u a unit, precision n+3 singles out the first edge group. -/
theorem ramifiedEdge_stabilizer_third_precision (n : ℕ)
    (hm : n + 3 ≤ 2 * (n - sphereExp 2)) (u : ℤ_[2]) (hu : IsUnit u) (g : SLZ 2) :
    stabilizesCharacter 2 (edgeTraceCharacter 2 n (n + 3) hm
      ((PadicInt.toZModPow _).mapMatrix (quadraticCompanion (2 * u)))) g ↔
    g ∈ sphereJr 2 1 := by
  rw [edgeTrace_stabilizer_iff_entries n 2]
  dsimp only
  constructor
  · rw [companion_difference]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    rintro ⟨hc, _, h1, h2⟩
    obtain ⟨ha, hd⟩ := iwahori_diag g hc
    have hb : (2 : ℤ_[2]) ∣ g.val 0 1 := by
      have hh : (2 : ℤ_[2]) ^ 2 ∣ 2 * u * g.val 0 1 ^ 2 := by
        have h := dvd_sub (sq_sub_one_dvd 1 le_rfl (a := g.val 1 1) (by simpa using hd)) h1
        convert h using 1
        ring
      rw [sq, mul_assoc, mul_dvd_mul_iff_left (by norm_num : (2 : ℤ_[2]) ≠ 0),
        hu.dvd_mul_left] at hh
      rcases parity_two (g.val 0 1) with he | ho
      · exact he
      · rw [sq] at hh
        exact (unit_of_even_sub_one ho).dvd_mul_left.mp hh
    have hc' : (2 : ℤ_[2]) ^ 2 ∣ g.val 1 0 := by
      rw [pow_succ, sub_neg_eq_add, ← mul_two,
        mul_dvd_mul_iff_right (by norm_num : (2 : ℤ_[2]) ≠ 0)] at h2
      apply (unit_of_even_sub_one hd).dvd_mul_left.mp
      have hh : (2 : ℤ_[2]) ^ 2 ∣ 2 * u * g.val 0 0 * g.val 0 1 := by
        rw [sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hb
      simpa using dvd_add h2 hh
    rw [edge_entries 1 le_rfl, pow_one]
    refine ⟨?_, hb, hc'⟩
    intro i
    fin_cases i
    · exact ha
    · exact hd
  · intro hg
    have hc := ((edge_entries 1 le_rfl g).mp hg).2.2
    exact ⟨(two_pow_dvd (by decide : 1 ≤ 1 + 1)).trans hc,
      edge_fixes_companion 1 le_rfl _ (dvd_mul_right _ u) g hg⟩

end PadicPlancherelSL2.SLZ
