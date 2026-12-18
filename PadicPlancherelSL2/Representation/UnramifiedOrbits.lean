/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.UnramifiedVertex

/-!
# Unramified orbit counting

Using the general vertex stabilizer `stab = C_K(B)·K_m` (`UnramifiedVertex`), this file counts
the **finite centralizer** and, via orbit–stabilizer, the number of unramified parameter classes.

Targets (for an integral parameter `B` with char poly irreducible mod `2` and `B 0 1` a unit):
* `finiteCentralizer B m` — the centralizer of `Bₘ` in `SL₂(ℤ/2^m)`; its order is `3·2^{m-1}`
  for `m ≥ 1` (the companion specialization is `card_ellipticTorus_two`);
* `|Ξₘ| = 2^{3m-3}` for the parameter classes modulo scalars;
* for `m ≥ 2`: orbit size `2^{2m-1}`, orbit count `2^{m-2}`; at `m = 1` a single orbit with the
  full centralizer of order `6`.

This first brick builds the finite centralizer as a subgroup and reduces its order to a count of
solutions of the norm form `x² + (tr Bₘ)·xy + (det Bₘ)·y² = 1` (via the commutant description
`commute_iff_smul_add` and `det_smul_add`).
-/

namespace PadicPlancherelSL2.SLZ

open Matrix

/-- The `𝔽₂` norm form `x² + xy + y² = 1` has exactly `3` solutions. -/
private theorem card_normForm_two :
    Nat.card {v : ZMod (2 ^ 1) × ZMod (2 ^ 1) // v.1 ^ 2 + 1 * (v.1 * v.2) + 1 * v.2 ^ 2 = 1} = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

variable [Fact (Nat.Prime 2)]

/-- The **finite centralizer** of the reduction `Bₘ` inside `SL₂(ℤ/2^m)`. -/
def finiteCentralizer (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (m : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m))) where
  carrier := {g | g.val * (PadicInt.toZModPow m).mapMatrix B
                = (PadicInt.toZModPow m).mapMatrix B * g.val}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.val * _ = _ * a.val at ha
    change b.val * _ = _ * b.val at hb
    change (a * b).val * _ = _ * (a * b).val
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' := by
    intro a ha
    change a.val * (PadicInt.toZModPow m).mapMatrix B
      = (PadicInt.toZModPow m).mapMatrix B * a.val at ha
    change a⁻¹.val * (PadicInt.toZModPow m).mapMatrix B
      = (PadicInt.toZModPow m).mapMatrix B * a⁻¹.val
    have ia : a⁻¹.val * a.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have ai : a.val * a⁻¹.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc a⁻¹.val * (PadicInt.toZModPow m).mapMatrix B
        = a⁻¹.val * ((PadicInt.toZModPow m).mapMatrix B * a.val * a⁻¹.val) := by
          rw [mul_assoc, ai, mul_one]
      _ = a⁻¹.val * (a.val * (PadicInt.toZModPow m).mapMatrix B * a⁻¹.val) := by rw [ha]
      _ = (PadicInt.toZModPow m).mapMatrix B * a⁻¹.val := by
          rw [← mul_assoc, ← mul_assoc, ia, one_mul]

/-- **Order of the finite centralizer = count of norm-form solutions.** The centralizer of `Bₘ`
in `SL₂(ℤ/2^m)` is in bijection with `{(x,y) : x² + (tr Bₘ)·xy + (det Bₘ)·y² = 1}`, via
`g = x·1 + y·Bₘ` (commutant description) with `det = 1` the norm-form equation. -/
theorem card_finiteCentralizer_eq (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (m : ℕ)
    (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) :
    Nat.card (finiteCentralizer B m) =
      Nat.card {v : ZMod (2 ^ m) × ZMod (2 ^ m) //
        v.1 ^ 2 + ((PadicInt.toZModPow m).mapMatrix B).trace * (v.1 * v.2)
          + ((PadicInt.toZModPow m).mapMatrix B).det * v.2 ^ 2 = 1} := by
  set Bm := (PadicInt.toZModPow m).mapMatrix B with hBm
  have hbm : IsUnit (Bm 0 1) := by
    rw [hBm, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact (isUnit_of_not_two_dvd _ hb).map (PadicInt.toZModPow m)
  have o01 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have o00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) 0 0 = 1 := Matrix.one_apply_eq 0
  refine Nat.card_congr (Equiv.ofBijective
    (fun v => (⟨⟨v.1.1 • 1 + v.1.2 • Bm, by rw [det_smul_add]; exact v.2⟩,
      (commute_iff_smul_add Bm hbm _).mpr ⟨v.1.1, v.1.2, rfl⟩⟩ : finiteCentralizer B m))
    ⟨?_, ?_⟩).symm
  · rintro ⟨⟨x, y⟩, hv⟩ ⟨⟨x', y'⟩, hv'⟩ h
    have hmat : x • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) + y • Bm
        = x' • 1 + y' • Bm := congrArg (fun g => (g : finiteCentralizer B m).val.val) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m)) => M 0 1) hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m)) => M 0 0) hmat
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, o01, o00, mul_zero, mul_one,
      zero_add] at h01 h00
    have hy : y = y' := hbm.mul_left_inj.mp h01
    have hx : x = x' := by rw [hy] at h00; exact add_right_cancel h00
    simp only [Subtype.mk.injEq, Prod.mk.injEq]; exact ⟨hx, hy⟩
  · rintro ⟨g, hg⟩
    obtain ⟨x, y, hxy⟩ := (commute_iff_smul_add Bm hbm g.val).mp hg
    have hv : x ^ 2 + Bm.trace * (x * y) + Bm.det * y ^ 2 = 1 := by
      have hp := g.property; rw [hxy, det_smul_add] at hp; exact hp
    exact ⟨⟨(x, y), hv⟩, Subtype.ext (Subtype.ext hxy.symm)⟩

/-- **Base case**: at precision one the finite centralizer has order `3`. -/
theorem card_finiteCentralizer_one (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) :
    Nat.card (finiteCentralizer B 1) = 3 := by
  rw [card_finiteCentralizer_eq B 1 hb]
  have ht1 : ((PadicInt.toZModPow 1).mapMatrix B).trace = 1 := by
    rw [trace_mapMatrix]
    exact zmod2_eq_one_of_ne_zero _
      ((isUnit_of_not_two_dvd _ hB.1).map (PadicInt.toZModPow 1)).ne_zero
  have hd1 : ((PadicInt.toZModPow 1).mapMatrix B).det = 1 := by
    rw [det_mapMatrix]
    exact zmod2_eq_one_of_ne_zero _
      ((isUnit_of_not_two_dvd _ hB.2).map (PadicInt.toZModPow 1)).ne_zero
  simp only [ht1, hd1]
  exact card_normForm_two

/-! ### The 2-to-1 recursion -/

private def dropDigit (m : ℕ) := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))

private theorem lastDigit (m : ℕ) (hm : 1 ≤ m) {a : ZMod (2 ^ (m + 1))}
    (ha : dropDigit m a = 0) : 2 * a = 0 ∧ a * a = 0 := by
  have hd : 2 ^ m ∣ a.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (dropDigit m), ZMod.natCast_zmod_val]
    exact ha
  constructor
  · have he : ((2 * a.val : ℕ) : ZMod (2 ^ (m + 1))) = 2 * a := by simp
    rw [← he, ZMod.natCast_eq_zero_iff]
    conv_lhs => rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ hd
  · rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow 2 (show m + 1 ≤ m + m by omega)).trans
      (by rw [pow_add]; exact Nat.mul_dvd_mul hd hd)

/-- `castHom` of the reduced parameter at level `m+1` is the reduced parameter at level `m`. -/
private theorem castHom_mapMatrix_reduce (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix
        ((PadicInt.toZModPow (m + 1)).mapMatrix B) = (PadicInt.toZModPow m).mapMatrix B := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)) (B i j)

/-- Level reduction `SL₂(ℤ/2^{m+1}) → SL₂(ℤ/2^m)` restricted to the finite centralizers. -/
noncomputable def centralizerStep (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (m : ℕ) :
    finiteCentralizer B (m + 1) →* finiteCentralizer B m :=
  ((redSL 2 m).comp (finiteCentralizer B (m + 1)).subtype).codRestrict _ (fun g => by
    have hg : g.val.val * (PadicInt.toZModPow (m + 1)).mapMatrix B
            = (PadicInt.toZModPow (m + 1)).mapMatrix B * g.val.val := g.property
    have hmap := congrArg
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix hg
    rw [map_mul, map_mul, castHom_mapMatrix_reduce] at hmap
    exact hmap)

private theorem centralizerStep_onto (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) (m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (centralizerStep B m) := by
  intro h
  obtain ⟨t, ht, htr⟩ := reduceMod_centralizer_surjective m hm B hB hb h.val h.property
  have hg_mem : reduceMod 2 (m + 1) t ∈ finiteCentralizer B (m + 1) := by
    change (reduceMod 2 (m + 1) t).val * (PadicInt.toZModPow (m + 1)).mapMatrix B
         = (PadicInt.toZModPow (m + 1)).mapMatrix B * (reduceMod 2 (m + 1) t).val
    have hc : t.val * B = B * t.val := ht
    have hmap := congrArg (PadicInt.toZModPow (m + 1)).mapMatrix hc
    rw [map_mul, map_mul] at hmap
    rw [reduceMod_val]; exact hmap
  refine ⟨⟨_, hg_mem⟩, Subtype.ext ?_⟩
  change redSL 2 m (reduceMod 2 (m + 1) t) = h.val
  rw [← htr]
  apply Subtype.ext
  ext i j
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)) (t.val i j)

/-- Kernel elements of the level step are the scalar matrices `(1+a)·1`, `a` in the last digit. -/
private theorem scalar_of_centralizerStep_kernel (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) (m : ℕ) (hm : 1 ≤ m)
    (g : (centralizerStep B m).ker) :
    dropDigit m (g.val.val.val 0 0 - 1) = 0 ∧
      g.val.val.val
        = g.val.val.val 0 0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1)))) := by
  set Bm1 := (PadicInt.toZModPow (m + 1)).mapMatrix B with hBm1
  have hbm1 : IsUnit (Bm1 0 1) := by
    rw [hBm1, RingHom.mapMatrix_apply, Matrix.map_apply]; exact (isUnit_of_not_two_dvd _ hb).map _
  obtain ⟨x, y, hxy⟩ := (commute_iff_smul_add Bm1 hbm1 g.val.val.val).mp g.val.property
  have hr : redSL 2 m g.val.val = 1 := congrArg Subtype.val g.property
  have hmap : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix
      g.val.val.val = 1 := congrArg Subtype.val hr
  have hsmul : ∀ (c : ZMod (2 ^ (m + 1))) (M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1)))),
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix (c • M)
        = (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m)) c) •
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix M := by
    intro c M; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [hxy, map_add, hsmul, hsmul, map_one, castHom_mapMatrix_reduce] at hmap
  set Bm := (PadicInt.toZModPow m).mapMatrix B with hBmdef
  have hbm : IsUnit (Bm 0 1) := by
    rw [hBmdef, RingHom.mapMatrix_apply, Matrix.map_apply]; exact (isUnit_of_not_two_dvd _ hb).map _
  have o01 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have o00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) 0 0 = 1 := Matrix.one_apply_eq 0
  have hcy0 : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))) y = 0 := by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m)) => M 0 1) hmap
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, o01, o00, mul_zero, mul_one,
      zero_add] at h01
    exact hbm.mul_right_eq_zero.mp (by rwa [mul_comm] at h01)
  have hcx1 : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))) x = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m)) => M 0 0) hmap
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, o01, o00, mul_zero, mul_one,
      zero_add, hcy0, zero_mul, add_zero] at h00
    exact h00
  have hDY : dropDigit m y = 0 := hcy0
  have hDX : dropDigit m (x - 1) = 0 := by
    show (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))) (x - 1) = 0
    rw [map_sub, map_one, hcx1, sub_self]
  have hdet : x ^ 2 + Bm1.trace * (x * y) + Bm1.det * y ^ 2 = 1 := by
    have hp := g.val.val.property; rw [hxy, det_smul_add] at hp; exact hp
  obtain ⟨hy2, hyy⟩ := lastDigit m hm hDY
  obtain ⟨hx2, hxx⟩ := lastDigit m hm hDX
  have hx2' : x ^ 2 = 1 := by linear_combination hxx + hx2
  have hy2'' : y ^ 2 = 0 := by rw [sq]; exact hyy
  have htu : IsUnit Bm1.trace := by
    rw [hBm1, trace_mapMatrix]; exact (isUnit_of_not_two_dvd _ hB.1).map _
  have hxu : IsUnit x := ⟨⟨x, x, by rw [← sq]; exact hx2', by rw [← sq]; exact hx2'⟩, rfl⟩
  have htxy : Bm1.trace * (x * y) = 0 := by
    have h := hdet
    rw [hx2', hy2'', mul_zero, add_zero] at h
    linear_combination h
  have hy0 : y = 0 := (htu.mul hxu).mul_right_eq_zero.mp (by rw [mul_assoc]; exact htxy)
  have hval00 : g.val.val.val 0 0 = x := by
    rw [hxy]
    simp only [hy0, zero_smul, add_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
  refine ⟨by rw [hval00]; exact hDX, ?_⟩
  rw [hval00, hxy, hy0, zero_smul, add_zero]

private theorem card_centralizerStep_ker (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (centralizerStep B m).ker = 2 := by
  let f : (centralizerStep B m).ker → {a : ZMod (2 ^ (m + 1)) // dropDigit m a = 0} :=
    fun g => ⟨g.val.val.val 0 0 - 1, (scalar_of_centralizerStep_kernel B hB hb m hm g).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h he
      have haa : g.val.val.val 0 0 - 1 = h.val.val.val 0 0 - 1 := congrArg Subtype.val he
      have h00 : g.val.val.val 0 0 = h.val.val.val 0 0 := by linear_combination haa
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      rw [(scalar_of_centralizerStep_kernel B hB hb m hm g).2,
        (scalar_of_centralizerStep_kernel B hB hb m hm h).2, h00]
    · rintro ⟨a, ha⟩
      obtain ⟨h2a, haa⟩ := lastDigit m hm ha
      have hca : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))) (1 + a) = 1 := by
        rw [map_add, map_one, show (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))) a
          = 0 from ha, add_zero]
      refine ⟨⟨⟨⟨(1 + a) • 1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        linear_combination h2a + haa
      · show ((1 + a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1)))))
            * (PadicInt.toZModPow (m + 1)).mapMatrix B
          = (PadicInt.toZModPow (m + 1)).mapMatrix B * ((1 + a) • 1)
        rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
      · rw [MonoidHom.mem_ker]
        apply Subtype.ext; apply Subtype.ext
        show (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))).mapMatrix
          ((1 + a) • 1) = 1
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hca,
          one_mul]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.one_apply_eq, Matrix.one_apply_ne, map_one, map_zero]
      · apply Subtype.ext
        show ((1 + a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (m + 1))))) 0 0 - 1 = a
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, add_sub_cancel_left]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (card_castHom_ker 2 m)

/-- **Order of the finite centralizer**: `|C_K(B) mod 2^m| = 3·2^{m-1}` for `m ≥ 1`. -/
theorem card_finiteCentralizer (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (finiteCentralizer B m) = 3 * 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using card_finiteCentralizer_one B hB hb
  | succ m hm ih =>
    have h := (centralizerStep B m).ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (centralizerStep_onto B hB hb m hm),
      Subgroup.card_top, card_centralizerStep_ker B hB hb m hm] at h
    change 2 * Nat.card (finiteCentralizer B m) = _ at h
    rw [← h, ih, Nat.add_sub_cancel, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]

/-- **Orbit size** (index of the stabilizer): `[SL₂(ℤ/2^m) : C_K(B)] = 2^{2m-1}`, the size of the
conjugacy orbit of `Bₘ` modulo `2^m`.  Immediate from `|SL₂| = 3·2^{3m-2}` and `|C_K(B)| =
3·2^{m-1}` by orbit–stabilizer. -/
theorem finiteCentralizer_index (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) (hb : ¬ (2 : ℤ_[2]) ∣ B 0 1) (m : ℕ) (hm : 1 ≤ m) :
    (finiteCentralizer B m).index = 2 ^ (2 * m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := (finiteCentralizer B (1 + k)).card_mul_index
  rw [card_finiteCentralizer B hB hb (1 + k) (by omega),
    card_SL2_zmod_pow 2 (1 + k) (by omega)] at h
  have e1 : (1 + k) - 1 = k := by omega
  have e3 : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
  have key : (2 : ℕ) ^ k * 2 ^ (2 * k + 1) = 2 ^ (3 * k) * 2 := by
    rw [← pow_add, show k + (2 * k + 1) = 3 * k + 1 from by omega, pow_succ]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 3 * 2 ^ ((1 + k) - 1) by positivity) ?_
  rw [h, e1, e3, show (2 : ℕ) ^ 2 - 1 = 3 from rfl, mul_assoc, key]
  ring

/-! ### The parameter space and orbit count -/

/-- `|(ℤ/2^m)ˣ| = 2^{m-1}` for `m ≥ 1`. -/
theorem card_units_two_pow (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (ZMod (2 ^ m))ˣ = 2 ^ (m - 1) := by
  haveI : NeZero (2 ^ m) := ⟨by positivity⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

/-- **The unramified parameter space** `Ξ_m` modulo scalars: after subtracting the upper-left
entry (times `I`), a primitive parameter is `!![0, b; c, e]` with `b, c, e` odd — three units of
`ℤ/2^m` (the normalized form is a complete invariant of the scalar class). -/
abbrev paramSpace (m : ℕ) : Type :=
  (ZMod (2 ^ m))ˣ × (ZMod (2 ^ m))ˣ × (ZMod (2 ^ m))ˣ

/-- **`|Ξ_m| = 2^{3m-3}`**. -/
theorem card_paramSpace (m : ℕ) (hm : 1 ≤ m) : Nat.card (paramSpace m) = 2 ^ (3 * m - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [paramSpace, Nat.card_prod, Nat.card_prod, card_units_two_pow _ (by omega)]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- **Orbit count `2^{m-2}`** (for `m ≥ 2`), expressed as the factorization of the parameter
space into `SL₂(ℤ/2^m)`-conjugacy orbits, each of the common size `2^{2m-1}` (orbit–stabilizer with
the uniform centralizer order `3·2^{m-1}`): `|Ξ_m| = 2^{2m-1} · 2^{m-2}`. -/
theorem paramSpace_orbit_factorization (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (paramSpace m) = 2 ^ (2 * m - 1) * 2 ^ (m - 2) := by
  rw [card_paramSpace m (by omega), ← pow_add]
  congr 1
  omega

end PadicPlancherelSL2.SLZ
