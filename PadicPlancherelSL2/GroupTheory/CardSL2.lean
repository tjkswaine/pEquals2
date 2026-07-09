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

end PadicPlancherelSL2
