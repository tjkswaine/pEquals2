/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CharacterStabilizers

/-!
# The general unramified vertex case

`CharacterStabilizers` computes the dyadic vertex stabilizer for the specific companion
parameter `C = !![0,-1;1,-1]` (char poly `X²+X+1`).  Here we extend that to an **arbitrary
integral parameter** `B : M₂(ℤ₂)` whose characteristic polynomial is irreducible modulo `2`.

The only irreducible monic quadratic over `𝔽₂` is `X²+X+1`, so `B`'s char poly is irreducible
mod `2` iff both `tr B` and `det B` are odd, i.e. units in `ℤ₂` (`CharPolyIrredModTwo`).

The computation `vertexTrace_stabilizer_iff` already holds for *any* parameter: stabilizing
means `∃ c, g⁻¹ B g = B + c·1` (coadjoint, modulo scalars).  The companion-specific input was
only *killing the scalar* `c` at precision `≥ 2`.  That step generalizes verbatim to any `B`
with `tr B` a unit (`scalar_vanishes`), via traces (`2c = 0`) and determinants
(`c(c + tr B) = 0`): since `tr B` is a unit and `c` is a non-unit, `c + tr B` is a unit, forcing
`c = 0`.  Hence for `m ≥ 2` the stabilizer is exactly the elements whose reduction centralizes
`B` — this is `C_K(B) · K_m` once the integral lift is supplied.  The `m = 1` case is handled
separately (as for the companion, the whole group fixes the character).
-/

namespace PadicPlancherelSL2.SLZ

open Matrix

set_option synthInstance.maxSize 256 in
/-- Scalar-shift conjugacy at precision one, as a finite `𝔽₂` check.  (Stated before the
`Fact (Nat.Prime 2)` variable so `decide` sees a closed goal.) -/
private theorem mod_two_scalar_conj :
    ∀ a b c d bt0 bt1 bt2 bt3 : ZMod 2,
      a * d - b * c = 1 → bt0 + bt3 = 1 → bt0 * bt3 - bt1 * bt2 = 1 →
      ∃ s : ZMod 2, !![d, -b; -c, a] * !![bt0, bt1; bt2, bt3] * !![a, b; c, d]
        = !![bt0, bt1; bt2, bt3] + s • 1 := by
  decide

/-- In `𝔽₂` the only nonzero element is `1`. -/
private theorem zmod2_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

variable [Fact (Nat.Prime 2)]

/-- `B` has characteristic polynomial irreducible mod `2`: equivalently `tr B` and `det B`
are both odd (units in `ℤ₂`), making the reduction `X²+X+1`, the unique irreducible monic
quadratic over `𝔽₂`. -/
def CharPolyIrredModTwo (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop :=
  ¬ (2 : ℤ_[2]) ∣ B.trace ∧ ¬ (2 : ℤ_[2]) ∣ B.det

/-- A unit trace/det identity: conjugating `B` and adding a scalar `c·1` forces, via trace and
determinant, `2c = 0` and `c(c + tr B) = 0`. Holds over any commutative ring. -/
theorem add_scalar_conj_general {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) (g : Matrix.SpecialLinearGroup (Fin 2) R) (c : R)
    (h : (g⁻¹).val * B * g.val = B + c • 1) :
    2 * c = 0 ∧ c * (c + B.trace) = 0 := by
  have ht : (g⁻¹.val * B * g.val).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul g g⁻¹,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hd : (g⁻¹.val * B * g.val).det = B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, g.property, (g⁻¹).property, one_mul, mul_one]
  have hdet_expand : (B + c • (1 : Matrix (Fin 2) (Fin 2) R)).det
      = B.det + c * B.trace + c ^ 2 := by
    have e00 : (1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := Matrix.one_apply_eq 0
    have e11 : (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := Matrix.one_apply_eq 1
    have e01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne (by decide)
    have e10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
      e00, e11, e01, e10, smul_eq_mul]
    ring
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at ht
  rw [h, hdet_expand] at hd
  exact ⟨by linear_combination ht, by linear_combination hd⟩

/-- **The scalar vanishes at precision `≥ 2`.** If `B` has unit trace and `g⁻¹ B g = B + c·1`
over `ZMod (2^m)` with `m ≥ 2`, then `c = 0`. -/
theorem scalar_vanishes (m : ℕ) (hm : 2 ≤ m)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) (hB : IsUnit B.trace)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m))) (c : ZMod (2 ^ m))
    (h : (g⁻¹).val * B * g.val = B + c • 1) : c = 0 := by
  have hle : 4 ≤ 2 ^ m := by
    calc (4 : ℕ) = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  letI : Fact (1 < 2 ^ m) := ⟨by omega⟩
  letI : IsLocalRing (ZMod (2 ^ m)) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow (p := 2) m) (toZModPow_surjective 2 m)
  obtain ⟨h2, hcc⟩ := add_scalar_conj_general B g c h
  have h2ne : (2 : ZMod (2 ^ m)) ≠ 0 := by
    intro hz
    have hdvd : (2 ^ m : ℕ) ∣ 2 := by
      rwa [show (2 : ZMod (2 ^ m)) = ((2 : ℕ) : ZMod (2 ^ m)) by norm_cast,
        ZMod.natCast_eq_zero_iff] at hz
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hcnon : ¬ IsUnit c := fun hu => h2ne (hu.mul_left_inj.mp (by rw [h2, zero_mul]))
  have hunit : IsUnit (c + B.trace) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hcmem : c ∈ IsLocalRing.maximalIdeal (ZMod (2 ^ m)) :=
      (IsLocalRing.mem_maximalIdeal c).mpr hcnon
    have htmem : B.trace ∈ IsLocalRing.maximalIdeal (ZMod (2 ^ m)) := by
      have he : B.trace = (c + B.trace) - c := by ring
      rw [he]; exact Ideal.sub_mem _ hmem hcmem
    exact (IsLocalRing.notMem_maximalIdeal.mpr hB) htmem
  exact hunit.mul_left_inj.mp (hcc.trans (zero_mul _).symm)

/-- **Coadjoint stabilizer = exact centralizer at precision `≥ 2`.** For `B` with unit trace,
the scalar-modulo condition collapses to honest commutation. -/
theorem coadjoint_commute_iff (m : ℕ) (hm : 2 ≤ m)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) (hB : IsUnit B.trace)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m))) :
    (∃ c : ZMod (2 ^ m), (g⁻¹).val * B * g.val = B + c • 1) ↔
      (g⁻¹).val * B * g.val = B := by
  constructor
  · rintro ⟨c, hc⟩
    rw [scalar_vanishes m hm B hB g c hc, zero_smul, add_zero] at hc
    exact hc
  · intro hc; exact ⟨0, by rw [hc, zero_smul, add_zero]⟩

/-- The trace of a reduced integral matrix is the reduction of the trace. -/
private theorem trace_mapMatrix (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    ((PadicInt.toZModPow m).mapMatrix B).trace = PadicInt.toZModPow m B.trace := by
  rw [AddMonoidHom.map_trace]
  rfl

/-- The trace of an integral parameter with irreducible-mod-2 char poly is a unit in `ℤ₂`. -/
theorem isUnit_trace_of_irred (B : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hB : CharPolyIrredModTwo B) : IsUnit B.trace := by
  rw [PadicInt.isUnit_iff]
  by_contra hne
  exact hB.1 ((PadicInt.norm_lt_one_iff_dvd _).mp (lt_of_le_of_ne (PadicInt.norm_le_one _) hne))

/-- **General unramified vertex stabilizer, commutation form.** For an integral parameter `B`
with char poly irreducible mod `2`, at precision `m ≥ 2` the vertex trace character is
stabilized by `g` exactly when the reduction of `g` centralizes `B` modulo `2^m`. -/
theorem unramifiedVertex_stab_commute (n m : ℕ) (hm : m ≤ n) (h2 : 2 ≤ m)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hB : CharPolyIrredModTwo B) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n m hm ((PadicInt.toZModPow m).mapMatrix B)) g ↔
      (reduceMod 2 m g)⁻¹.val * (PadicInt.toZModPow m).mapMatrix B * (reduceMod 2 m g).val
        = (PadicInt.toZModPow m).mapMatrix B := by
  have hBu : IsUnit ((PadicInt.toZModPow m).mapMatrix B).trace := by
    rw [trace_mapMatrix]
    exact (isUnit_trace_of_irred B hB).map (PadicInt.toZModPow m)
  rw [vertexTrace_stabilizer_iff, map_inv]
  exact coadjoint_commute_iff m h2 _ hBu (reduceMod 2 m g)

/-- The integral centralizer `C_K(B) = {g ∈ SL₂(ℤ₂) : g B = B g}`. For the companion parameter
this is the norm-one elliptic torus (`mem_ellipticTorus_iff_commute`). -/
def centralizer (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Subgroup (SLZ 2) where
  carrier := {g | g.val * B = B * g.val}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a.val * B = B * a.val at ha
    change b.val * B = B * b.val at hb
    change (a * b).val * B = B * (a * b).val
    rw [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' := by
    intro a ha
    change a.val * B = B * a.val at ha
    change a⁻¹.val * B = B * a⁻¹.val
    have ia : a⁻¹.val * a.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have ai : a.val * a⁻¹.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc a⁻¹.val * B
        = a⁻¹.val * (B * a.val * a⁻¹.val) := by rw [mul_assoc, ai, mul_one]
      _ = a⁻¹.val * (a.val * B * a⁻¹.val) := by rw [ha]
      _ = B * a⁻¹.val := by rw [← mul_assoc, ← mul_assoc, ia, one_mul]

/-- The determinant of a reduced integral matrix is the reduction of the determinant. -/
private theorem det_mapMatrix (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    ((PadicInt.toZModPow m).mapMatrix B).det = PadicInt.toZModPow m B.det := by
  rw [RingHom.mapMatrix_apply]; exact (RingHom.map_det _ _).symm

/-- `(reduceMod m t).val = reduction of `t.val` entrywise. -/
private theorem reduceMod_val (m : ℕ) (t : SLZ 2) :
    (reduceMod 2 m t).val = (PadicInt.toZModPow m).mapMatrix t.val := by
  ext i j; rw [reduceMod_coe_apply, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- **The easy inclusion**: `C_K(B) · K_m ⊆ stabilizer`. If `g = t·k` with `t` centralizing
the integral `B` and `k ∈ K_m`, then `g` stabilizes the vertex character (its reduction
centralizes `B`, so conjugation fixes it). -/
theorem torus_mul_congruence_le_stab (n m : ℕ) (hm : m ≤ n) (h2 : 2 ≤ m)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hB : CharPolyIrredModTwo B)
    (t : SLZ 2) (ht : t ∈ centralizer B) (k : SLZ 2) (hk : k ∈ congruence 2 m) :
    stabilizesCharacter 2
      (vertexTraceCharacter 2 n m hm ((PadicInt.toZModPow m).mapMatrix B)) (t * k) := by
  rw [unramifiedVertex_stab_commute n m hm h2 B hB]
  change t.val * B = B * t.val at ht
  change reduceMod 2 m k = 1 at hk
  rw [map_mul, hk, mul_one]
  set gt := reduceMod 2 m t
  set Bm := (PadicInt.toZModPow m).mapMatrix B
  have hcomm : gt.val * Bm = Bm * gt.val := by
    have h := congrArg (PadicInt.toZModPow m).mapMatrix ht
    rw [map_mul, map_mul] at h
    rw [reduceMod_val]; exact h
  rw [mul_assoc, ← hcomm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- **The `m = 1` case**: at the first precision the whole group `SL₂(ℤ₂)` fixes the vertex
character of any integral parameter with irreducible-mod-2 char poly (handled separately, as
the scalar `c` need not vanish). -/
theorem unramifiedVertex_stab_at_one (n : ℕ) (hn : 1 ≤ n)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hB : CharPolyIrredModTwo B) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n 1 hn ((PadicInt.toZModPow 1).mapMatrix B)) g := by
  rw [vertexTrace_stabilizer_iff, map_inv]
  set gm := reduceMod 2 1 g
  set Bm := (PadicInt.toZModPow 1).mapMatrix B
  have htr : Bm.trace = 1 := by
    rw [trace_mapMatrix]
    exact zmod2_eq_one_of_ne_zero _ ((isUnit_trace_of_irred B hB).map (PadicInt.toZModPow 1)).ne_zero
  have hdt : Bm.det = 1 := by
    rw [det_mapMatrix]
    have hu : IsUnit B.det := by
      rw [PadicInt.isUnit_iff]
      by_contra hne
      exact hB.2 ((PadicInt.norm_lt_one_iff_dvd _).mp (lt_of_le_of_ne (PadicInt.norm_le_one _) hne))
    exact zmod2_eq_one_of_ne_zero _ (hu.map (PadicInt.toZModPow 1)).ne_zero
  have hgdet : gm.val 0 0 * gm.val 1 1 - gm.val 0 1 * gm.val 1 0 = 1 := by
    have := gm.property; rwa [Matrix.det_fin_two] at this
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdt
  obtain ⟨s, hs⟩ := mod_two_scalar_conj (gm.val 0 0) (gm.val 0 1) (gm.val 1 0) (gm.val 1 1)
    (Bm 0 0) (Bm 0 1) (Bm 1 0) (Bm 1 1) hgdet htr hdt
  refine ⟨s, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.eta_fin_two gm.val, Matrix.adjugate_fin_two,
    Matrix.eta_fin_two Bm]
  exact hs

end PadicPlancherelSL2.SLZ
