import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.FieldTheory.Finite.Basic

/-!
# The order of `SL₂` over a finite field

`|SL₂(𝔽_q)| = q(q² − 1) = q³ − q`.

The determinant `det : GL₂(𝔽_q) → 𝔽_q^×` is a surjective group homomorphism whose
kernel is (the image of) `SL₂`.  Hence `|GL₂| = |SL₂|·(q−1)`, and Mathlib's
`Matrix.card_GL_field` evaluates `|GL₂(𝔽_q)| = (q²−1)(q²−q)`, giving
`|SL₂| = q(q²−1)` after cancelling `q−1`.
-/

open Matrix

namespace PadicPlancherelSL2

/-- **Order of `SL₂` over a finite field**: `|SL₂(𝔽_q)| = q·(q² − 1)`. -/
theorem card_SL2_field {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    Nat.card (SpecialLinearGroup (Fin 2) K)
      = Fintype.card K * (Fintype.card K ^ 2 - 1) := by
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  -- the determinant homomorphism `GL₂(K) → K^×`
  set f : GL (Fin 2) K →* Kˣ := Matrix.GeneralLinearGroup.det with hf
  -- surjectivity: `diag(u, 1) ↦ u`
  have hsurj : Function.Surjective f := by
    intro u
    set d : Matrix (Fin 2) (Fin 2) K :=
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then (u : K) else 1) with hd_def
    have hd : d.det = (u : K) := by
      simp [hd_def, Matrix.det_diagonal, Fin.prod_univ_two]
    have hunit : IsUnit d := by rw [Matrix.isUnit_iff_isUnit_det, hd]; exact u.isUnit
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    show (hunit.unit : Matrix (Fin 2) (Fin 2) K).det = (u : K)
    rw [IsUnit.unit_spec]; exact hd
  -- `SL₂ ≃ ker f` (range of `toGL` is exactly `det ⁻¹ {1} = ker f`)
  have hset : Set.range
        (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) K → GL (Fin 2) K)
      = (f.ker : Set (GL (Fin 2) K)) := by
    rw [hf, SpecialLinearGroup.range_toGL, MonoidHom.coe_ker]
  have hSL : Nat.card (SpecialLinearGroup (Fin 2) K) = Nat.card f.ker := by
    rw [Nat.card_congr (Equiv.ofInjective _ SpecialLinearGroup.toGL_injective)]
    exact Nat.card_congr (Equiv.setCongr hset)
  -- `[GL : ker f] = |K^×| = q − 1`
  have hidx : f.ker.index = Fintype.card K - 1 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units]
  -- `|ker f|·(q−1) = |GL₂|`
  have hmul : Nat.card f.ker * (Fintype.card K - 1) = Nat.card (GL (Fin 2) K) := by
    rw [← hidx]; exact Subgroup.card_mul_index f.ker
  -- `|GL₂(K)| = (q²−1)(q²−q)`
  have hGL : Nat.card (GL (Fin 2) K)
      = (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
    rw [Matrix.card_GL_field (n := 2), Fin.prod_univ_two]
    simp
  -- `q² − q = q(q−1)`
  have hqq : Fintype.card K ^ 2 - Fintype.card K = Fintype.card K * (Fintype.card K - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card K ≠ 0 by omega)
    rw [hk, Nat.succ_sub_one, pow_two, Nat.mul_succ, Nat.add_sub_cancel]
  -- combine and cancel `(q − 1)`
  have hfin : Nat.card (SpecialLinearGroup (Fin 2) K) * (Fintype.card K - 1)
      = (Fintype.card K * (Fintype.card K ^ 2 - 1)) * (Fintype.card K - 1) := by
    rw [hSL, hmul, hGL, hqq]; ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) hfin

/-! ### Order of `GL_n` and `SL₂` over `ℤ/pᵐ`

The reduction `ℤ/p^{m+1} → ℤ/pᵐ` reflects units (its kernel is nilpotent), which
drives both the surjectivity and the kernel count of the group reduction. -/

section PrimePow

variable (p : ℕ) [Fact p.Prime]

/-- The reduction `ℤ/p^{m+1} → ℤ/pᵐ` reflects units (for `m ≥ 1`): `x` is a unit
iff its reduction is.  Both are equivalent to `p ∤ x`. -/
theorem isUnit_castHom_iff (m : ℕ) (hm : 1 ≤ m) (x : ZMod (p ^ (m + 1))) :
    IsUnit (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) x) ↔ IsUnit x := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [show x = ((x.val : ℕ) : ZMod (p ^ (m + 1))) from (ZMod.natCast_zmod_val x).symm,
    map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < m),
    Nat.coprime_pow_right_iff (by omega : 0 < m + 1)]

/-- Reduction `GL_n(ℤ/p^{m+1}) → GL_n(ℤ/pᵐ)`. -/
noncomputable def redGL (n m : ℕ) :
    GL (Fin n) (ZMod (p ^ (m + 1))) →* GL (Fin n) (ZMod (p ^ m)) :=
  Units.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix.toMonoidHom

/-- `redGL` is surjective (`m ≥ 1`): lift entries via `castHom_surjective`; the
determinant of the lift is a unit since its reduction is (`isUnit_castHom_iff`). -/
theorem redGL_surjective (n m : ℕ) (hm : 1 ≤ m) : Function.Surjective (redGL p n m) := by
  intro B
  choose M hM using fun (i j : Fin n) =>
    ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ m)) (B.val i j)
  have hred : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix M = B.val := by
    ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply]; exact hM i j
  have hdet : IsUnit (Matrix.det M) := by
    rw [← isUnit_castHom_iff p m hm, RingHom.map_det, hred]
    exact (Matrix.isUnit_iff_isUnit_det _).mp B.isUnit
  refine ⟨((Matrix.isUnit_iff_isUnit_det M).mpr hdet).unit, ?_⟩
  apply Units.ext
  show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix
      (((Matrix.isUnit_iff_isUnit_det M).mpr hdet).unit : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1))))
      = B.val
  rw [IsUnit.unit_spec]; exact hred

/-- The kernel of `redGL` biject with the additive reduction kernel on matrices,
via `g ↦ g − 1`. -/
noncomputable def kerRedGLEquiv (n m : ℕ) (hm : 1 ≤ m) :
    (redGL p n m).ker ≃
      {X : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1))) //
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix X = 0} where
  toFun g := by
    refine ⟨g.1.val - 1, ?_⟩
    have hg : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix
        g.1.val = 1 := by
      have h := Units.ext_iff.mp (MonoidHom.mem_ker.mp g.2)
      simpa [redGL, Units.coe_map] using h
    rw [map_sub, hg, map_one, sub_self]
  invFun X := by
    have hdet : IsUnit (Matrix.det ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) + X.1)) := by
      rw [← isUnit_castHom_iff p m hm, RingHom.map_det, map_add, map_one, X.2, add_zero,
        Matrix.det_one]
      exact isUnit_one
    refine ⟨((Matrix.isUnit_iff_isUnit_det
        ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) + X.1)).mpr hdet).unit, ?_⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix
      (((Matrix.isUnit_iff_isUnit_det _).mpr hdet).unit :
        Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) = 1
    rw [IsUnit.unit_spec, map_add, map_one, X.2, add_zero]
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    rw [IsUnit.unit_spec]
    show (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) + (g.1.val - 1) = g.1.val
    abel
  right_inv X := by
    apply Subtype.ext
    dsimp only
    rw [IsUnit.unit_spec]
    show (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1)))) + X.1 - 1 = X.1
    abel

/-- The reduction `ℤ/p^{m+1} → ℤ/pᵐ` has kernel of size `p`. -/
theorem card_castHom_ker (m : ℕ) :
    Nat.card {a : ZMod (p ^ (m + 1)) //
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) a = 0} = p := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 := AddSubgroup.card_mul_index
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).toAddMonoidHom.ker
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ m))),
    AddSubgroup.card_top] at h1
  have e1 : Nat.card (ZMod (p ^ m)) = p ^ m := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have e2 : Nat.card (ZMod (p ^ (m + 1))) = p * p ^ m := by
    rw [Nat.card_eq_fintype_card, ZMod.card, pow_succ, Nat.mul_comm]
  rw [e1, e2] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos m) h1

/-- Matrices reducing to `0` correspond entrywise to tuples of kernel elements. -/
def matrixReductionKerEquiv (n m : ℕ) :
    {X : Matrix (Fin n) (Fin n) (ZMod (p ^ (m + 1))) //
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))).mapMatrix X = 0} ≃
    (Fin n → Fin n → {a : ZMod (p ^ (m + 1)) //
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) a = 0}) where
  toFun X i j := ⟨X.1 i j, by
    have := congrFun (congrFun X.2 i) j
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this⟩
  invFun Y := ⟨fun i j => (Y i j).1, by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    exact (Y i j).2⟩
  left_inv X := by apply Subtype.ext; rfl
  right_inv Y := by ext i j; rfl

/-- The kernel of the group reduction has order `p^{n²}`. -/
theorem card_ker_redGL (n m : ℕ) (hm : 1 ≤ m) :
    Nat.card (redGL p n m).ker = p ^ (n ^ 2) := by
  rw [Nat.card_congr (kerRedGLEquiv p n m hm), Nat.card_congr (matrixReductionKerEquiv p n m),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_castHom_ker, ← pow_mul, ← sq]

/-- The reduction recursion: `|GL_n(ℤ/p^{m+1})| = p^{n²}·|GL_n(ℤ/pᵐ)|`. -/
theorem card_GL_zmod_step (n m : ℕ) (hm : 1 ≤ m) :
    Nat.card (GL (Fin n) (ZMod (p ^ (m + 1))))
      = p ^ (n ^ 2) * Nat.card (GL (Fin n) (ZMod (p ^ m))) := by
  have hmul := Subgroup.card_mul_index (redGL p n m).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (redGL_surjective p n m hm),
    Subgroup.card_top, card_ker_redGL p n m hm] at hmul
  exact hmul.symm

/-- **Order of `GL_n` over `ℤ/pᵐ`**:
`|GL_n(ℤ/pᵐ)| = p^{n²(m-1)} · ∏_{i<n} (pⁿ − pⁱ)`. -/
theorem card_GL_zmod_pow (n m : ℕ) (hm : 1 ≤ m) :
    Nat.card (GL (Fin n) (ZMod (p ^ m)))
      = p ^ (n ^ 2 * (m - 1)) * ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    haveI : Fact (Nat.Prime (p ^ 1)) := ⟨by rw [pow_one]; exact Fact.out⟩
    have hcard : Fintype.card (ZMod (p ^ 1)) = p := by rw [ZMod.card, pow_one]
    rw [Nat.sub_self, mul_zero, pow_zero, one_mul, card_GL_field (n := n), hcard]
  | succ k hk ih =>
    rw [card_GL_zmod_step p n k hk, ih, ← mul_assoc, ← pow_add]
    have he : n ^ 2 + n ^ 2 * (k - 1) = n ^ 2 * k := by
      conv_rhs => rw [show k = (k - 1) + 1 from (Nat.succ_pred_eq_of_pos hk).symm]
      rw [Nat.mul_succ]; ring
    rw [he, show (k + 1) - 1 = k from by omega]

/-- **The `SL₂`–`GL₂` exact sequence count** over any finite commutative ring:
`|SL₂(K)|·|Kˣ| = |GL₂(K)|`, since `det : GL₂ → Kˣ` is surjective with kernel `SL₂`. -/
theorem card_SL2_mul_card_units {K : Type*} [CommRing K] [Fintype K] [DecidableEq K] :
    Nat.card (SpecialLinearGroup (Fin 2) K) * Nat.card Kˣ = Nat.card (GL (Fin 2) K) := by
  set f : GL (Fin 2) K →* Kˣ := Matrix.GeneralLinearGroup.det with hf
  have hsurj : Function.Surjective f := by
    intro u
    set d : Matrix (Fin 2) (Fin 2) K :=
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then (u : K) else 1) with hd_def
    have hd : d.det = (u : K) := by simp [hd_def, Matrix.det_diagonal, Fin.prod_univ_two]
    have hunit : IsUnit d := by rw [Matrix.isUnit_iff_isUnit_det, hd]; exact u.isUnit
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    show (hunit.unit : Matrix (Fin 2) (Fin 2) K).det = (u : K)
    rw [IsUnit.unit_spec]; exact hd
  have hset : Set.range
        (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) K → GL (Fin 2) K)
      = (f.ker : Set (GL (Fin 2) K)) := by
    rw [hf, SpecialLinearGroup.range_toGL, MonoidHom.coe_ker]
  have hSL : Nat.card (SpecialLinearGroup (Fin 2) K) = Nat.card f.ker := by
    rw [Nat.card_congr (Equiv.ofInjective _ SpecialLinearGroup.toGL_injective)]
    exact Nat.card_congr (Equiv.setCongr hset)
  have hidx : f.ker.index = Nat.card Kˣ := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
  rw [hSL, ← hidx]; exact Subgroup.card_mul_index f.ker

/-- **Order of `SL₂` over `ℤ/pᵐ`**: `|SL₂(ℤ/pᵐ)| = p^{3(m-1)}·p(p²−1)`. -/
theorem card_SL2_zmod_pow (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (p ^ m)))
      = p ^ (3 * (m - 1)) * (p * (p ^ 2 - 1)) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hunits : Nat.card (ZMod (p ^ m))ˣ = p ^ (m - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow (Fact.out : p.Prime) (by omega)]
  have hGL : Nat.card (GL (Fin 2) (ZMod (p ^ m)))
      = p ^ (4 * (m - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    rw [card_GL_zmod_pow p 2 m hm, Fin.prod_univ_two]
    norm_num
  have hmul := card_SL2_mul_card_units (K := ZMod (p ^ m))
  rw [hunits, hGL] at hmul
  have hexp : p ^ (3 * (m - 1)) * p ^ (m - 1) = p ^ (4 * (m - 1)) := by
    rw [← pow_add]; congr 1; ring
  have harith : p ^ (3 * (m - 1)) * (p * (p ^ 2 - 1)) * (p ^ (m - 1) * (p - 1))
      = p ^ (4 * (m - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    rw [← hexp]
    zify [Nat.one_le_pow 2 p (by omega), show p ≤ p ^ 2 by nlinarith [hp2], show 1 ≤ p by omega]
    ring
  have hpos : 0 < p ^ (m - 1) * (p - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans harith.symm)

end PrimePow

end PadicPlancherelSL2
