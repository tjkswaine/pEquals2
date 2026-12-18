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

end PadicPlancherelSL2.SLZ
