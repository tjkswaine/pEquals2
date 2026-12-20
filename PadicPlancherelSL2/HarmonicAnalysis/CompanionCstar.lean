/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Hilbert completion of a smooth compact induction

The invariant Hermitian form `SmoothCharacter.pair` is positive definite
(`pair_pos`), conjugate-symmetric (`pair_conj`), and linear in its second argument
(`pair` lands in the dual).  Hence it is a genuine inner product on the smooth
induction space `D.V`, packaged here as an `InnerProductSpace.Core`.  This is the
first step of the C\*-algebra bridge: it exhibits `D.V` as a pre-Hilbert space whose
completion carries the unitary representation attached to the compact induction.
-/

namespace PadicPlancherelSL2.SLZ

open MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime] (D : SmoothCharacter p)

/-- The invariant positive form `pair` as an inner-product-space core on the smooth
induction space `D.V` (conjugate-linear in the first argument, linear in the second). -/
noncomputable def innerCore : InnerProductSpace.Core ℂ D.V where
  inner w f := D.pair w f
  conj_inner_symm x y := D.pair_conj y x
  re_inner_nonneg x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [(D.pair 0).map_zero]; simp
    · exact (D.pair_pos x hx).le
  add_left x y z := by
    rw [← D.pair_conj, (D.pair z).map_add, map_add, D.pair_conj, D.pair_conj]
  smul_left x y r := by
    rw [← D.pair_conj, map_smul, smul_eq_mul, map_mul, D.pair_conj]
  definite x hx := by
    by_contra hne
    have hp := D.pair_pos x hne
    rw [hx] at hp
    simp at hp

end PadicPlancherelSL2.SLZ
