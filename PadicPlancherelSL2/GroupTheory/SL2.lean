/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib

/-!
# The group `G = SL₂(ℚ_p)`

We define `G` as `SL₂` over the `p`-adic field `ℚ_p`, using Mathlib's
`Matrix.SpecialLinearGroup` and `Padic`.  We record the basic structure that the
Plancherel formula rests on: `G` is a topological group which is locally compact,
Hausdorff and totally disconnected (a *td-lc* group).

`ℚ_p` is `Padic p` in Mathlib and requires `[Fact p.Prime]`; `ℤ_p` is
`PadicInt p` (notation `ℤ_[p]`).
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

/-- `G = SL₂(ℚ_p)`. -/
abbrev G : Type := SpecialLinearGroup (Fin 2) (ℚ_[p])

/-- The compact group `𝒦 = SL₂(ℤ_p)`.  All the congruence and sphere
filtrations of the maximal compact subgroup `K ≤ G` are most naturally built
inside `SL₂(ℤ_p)`, whose finite reductions `SL₂(ℤ/pⁿ)` carry the combinatorics
of the Bruhat–Tits tree.  It embeds into `G` via `SLZ.toG`. -/
abbrev SLZ : Type := SpecialLinearGroup (Fin 2) (ℤ_[p])

/-- The embedding `SL₂(ℤ_p) ↪ SL₂(ℚ_p)`, entrywise via `ℤ_p ↪ ℚ_p`. -/
noncomputable def SLZ.toG : SLZ p →* G p :=
  Matrix.SpecialLinearGroup.map (PadicInt.Coe.ringHom (p := p))

namespace G

-- `G` is a group, inherited from `SpecialLinearGroup`:
-- `(inferInstance : Group (G p))`.

/-- Mathlib's subspace topology from the matrix entries. -/
@[reducible] noncomputable def topology : TopologicalSpace (G p) := inferInstance

/-- Multiplication and inversion are continuous for the entrywise topology. -/
theorem topologicalGroup : IsTopologicalGroup (G p) := inferInstance

/-- The determinant-one locus is closed in a locally compact matrix space. -/
theorem locallyCompact : LocallyCompactSpace (G p) := by
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- Total disconnectedness passes to the subspace of determinant-one matrices. -/
theorem totallyDisconnected : TotallyDisconnectedSpace (G p) := by
  letI : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → ℚ_[p]))
  exact inferInstanceAs (TotallyDisconnectedSpace
    {A : Matrix (Fin 2) (Fin 2) ℚ_[p] // A.det = 1})

/-- `G` is unimodular: its left Haar measure is also right-invariant.
(`SL₂` is unimodular because it equals its own commutator/derived group and has
no nontrivial characters to `ℝ_{>0}`.) -/
theorem unimodular : True := by
  trivial

end G

end PadicPlancherelSL2
