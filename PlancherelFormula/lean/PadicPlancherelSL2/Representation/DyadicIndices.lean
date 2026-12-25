/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CharacterStabilizers

/-!
# Counting the dyadic norm-one torus

Reduction is onto by integral lifting. Its kernel consists of scalar
matrices 1 + a with a in the last binary digit.
-/

namespace PadicPlancherelSL2.SLZ

open Matrix

private abbrev torusLevel (m : ℕ) := ellipticTorus (ZMod (2 ^ m))

private def dropDigit (m : ℕ) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))

private noncomputable def torusStep (m : ℕ) : torusLevel (m + 1) →* torusLevel m :=
  ((redSL 2 m).comp (torusLevel (m + 1)).subtype).codRestrict _ (by
    intro g
    obtain ⟨x, y, h⟩ := g.property
    refine ⟨dropDigit m x, dropDigit m y, ?_⟩
    ext i j
    change dropDigit m (g.val.val i j) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> simp)

private theorem torusStep_onto (m : ℕ) (hm : 1 ≤ m) : Function.Surjective (torusStep m) := by
  intro g
  obtain ⟨t, ht, hg⟩ := ellipticTorus_reduce_surjective m hm g.val g.property
  have ht' : reduceMod 2 (m + 1) t ∈ torusLevel (m + 1) := by
    obtain ⟨x, y, he⟩ := ht
    refine ⟨PadicInt.toZModPow (m + 1) x, PadicInt.toZModPow (m + 1) y, ?_⟩
    ext i j
    rw [reduceMod_coe_apply, he]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨⟨_, ht'⟩, Subtype.ext ?_⟩
  change redSL 2 m (reduceMod 2 (m + 1) t) = g.val
  rw [← hg]
  apply Subtype.ext
  ext i j
  exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m))
    (t.val i j)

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

private theorem scalar_of_step_kernel (m : ℕ) (hm : 1 ≤ m)
    (g : (torusStep m).ker) :
    let a := g.val.val.val 0 0 - 1
    dropDigit m a = 0 ∧ g.val.val.val = !![1 + a, 0; 0, 1 + a] := by
  obtain ⟨x, y, h⟩ := g.val.property
  have hr : redSL 2 m g.val.val = 1 :=
    congrArg Subtype.val (show torusStep m g.val = 1 from g.property)
  have hentry (i j : Fin 2) : dropDigit m (g.val.val.val i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) i j :=
    congrArg (fun z : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m)) => z.val i j) hr
  have hx : dropDigit m (x - 1) = 0 := by
    have h0 := hentry 0 0
    simpa [h, map_sub, sub_eq_zero] using h0
  have hy : dropDigit m y = 0 := by simpa [h] using hentry 1 0
  have hd := g.val.val.property
  rw [h, Matrix.det_fin_two_of] at hd
  obtain ⟨hx2, hxx⟩ := lastDigit m hm hx
  have hyy := (lastDigit m hm hy).2
  have hxx1 : x * x = 1 := by linear_combination hxx + hx2
  have hxy : x * y = 0 := by linear_combination hxx1 + hyy - hd
  have hy0 : y = 0 := by linear_combination x * hxy - y * hxx1
  dsimp only
  rw [h, hy0]
  exact ⟨hx, by simp⟩

private theorem card_torusStep_ker (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (torusStep m).ker = 2 := by
  let f : (torusStep m).ker → {a // dropDigit m a = 0} :=
    fun g => ⟨g.val.val.val 0 0 - 1, (scalar_of_step_kernel m hm g).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h he
      have haa := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact (scalar_of_step_kernel m hm g).2.trans
        ((congrArg (fun a => !![1 + a, 0; 0, 1 + a]) haa).trans
          (scalar_of_step_kernel m hm h).2.symm)
    · rintro ⟨a, ha⟩
      obtain ⟨hd, hs⟩ := lastDigit m hm ha
      let t : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ (m + 1))) :=
        ⟨!![1 + a, 0; 0, 1 + a], by rw [Matrix.det_fin_two_of]; linear_combination hd + hs⟩
      have ht : t ∈ torusLevel (m + 1) := ⟨1 + a, 0, by simp [t]⟩
      have hk : (⟨t, ht⟩ : torusLevel (m + 1)) ∈ (torusStep m).ker := by
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        change dropDigit m (t.val i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ m))) i j
        fin_cases i <;> fin_cases j <;> simp [t, ha]
      exact ⟨⟨_, hk⟩, Subtype.ext (show 1 + a - 1 = a by abel)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans (card_castHom_ker 2 m)

private theorem torus_mod_two : Nat.card (ellipticTorus (ZMod 2)) = 3 := by
  let P := {v : ZMod 2 × ZMod 2 // v.1 * (v.1 - v.2) - (-v.2) * v.2 = 1}
  let f : P → ellipticTorus (ZMod 2) := fun v =>
    ⟨⟨!![v.val.1, -v.val.2; v.val.2, v.val.1 - v.val.2],
      by rw [Matrix.det_fin_two_of]; exact v.property⟩, v.val.1, v.val.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (congrArg (fun t : ellipticTorus (ZMod 2) =>
        (t.val.val 0 0, t.val.val 1 0)) h)
    · intro g
      obtain ⟨x, y, h⟩ := g.property
      have hd := g.val.property
      rw [h, Matrix.det_fin_two_of] at hd
      exact ⟨⟨(x, y), hd⟩, Subtype.ext (Subtype.ext h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  change Nat.card {v : ZMod 2 × ZMod 2 // v.1 * (v.1 - v.2) - (-v.2) * v.2 = 1} = 3
  rw [Nat.card_eq_fintype_card]
  decide

/-- Order of the unramified elliptic torus at every positive dyadic level. -/
theorem card_ellipticTorus_two (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (ellipticTorus (ZMod (2 ^ m))) = 3 * 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using torus_mod_two
  | succ m hm ih =>
    have h := (torusStep m).ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (torusStep_onto m hm),
      Subgroup.card_top, card_torusStep_ker m hm] at h
    change 2 * Nat.card (ellipticTorus (ZMod (2 ^ m))) = _ at h
    rw [← h, ih, Nat.add_sub_cancel, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]

/-- The index of the inverse image of the finite torus in the maximal compact. -/
theorem ellipticTorus_preimage_index (m : ℕ) (hm : 1 ≤ m) :
    ((ellipticTorus (ZMod (2 ^ m))).comap (reduceMod 2 m)).index = 2 ^ (2 * m - 1) := by
  rw [Subgroup.index_comap_of_surjective _ (reduceMod_surjective 2 m)]
  have h := (ellipticTorus (ZMod (2 ^ m))).index_mul_card
  rw [card_ellipticTorus_two m hm, ← congruence_index_eq_card, formal_degree_ordinary m hm] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

end PadicPlancherelSL2.SLZ
