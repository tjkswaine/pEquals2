/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.CompanionCstar
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality

/-!
# Genuine temperedness for the companion discrete series (a fragment of #1)

The project's `SmoothRep.IsTempered` is currently the placeholder `True`, carrying no analytic
content.  This file gives temperedness a *real* definition at the level of a `SmoothCharacter`
and discharges it, unconditionally, for the companion discrete-series family.

The definition is the **weak-containment / Cowling–Haagerup–Howe** characterization: a
representation is tempered iff its integrated operators are bounded by the reduced
(regular-representation) norm, `‖π(f)‖ ≤ ‖λ(f)‖` for every `f ∈ L¹(G)`.  That bound is exactly
`norm_integratedRep_le_regular`, which the C*-bridge already proves for any `SmoothCharacter`
satisfying `SelfIntertwining`.  The companion data `datum m χ` satisfies `SelfIntertwining`
(no outer intertwining, `intertwiner_mem`/`noOuterIntertwining`), so each companion is tempered
in this genuine sense.

Honest scope.  This is the real analytic temperedness of the **discrete** family.  It is *not*
yet wired into `SmoothRep.IsTempered`/`temperedDual`: doing so needs a `SmoothCharacter ↔
SmoothRep` bridge (the companion `datum m χ` vs. `induced m χ`) and, crucially, the
principal-series temperedness, which remains open (it needs the Weyl intertwining operator's
existence, not formalized).  So `SmoothRep.IsTempered := True` is deliberately left untouched
here; this module supplies the content that a future honest definition should match on the
discrete family.
-/

namespace PadicPlancherelSL2.SLZ.SmoothCharacter

open MeasureTheory
open scoped PairNorm

/-- **Temperedness (weak containment).**  A smooth character is tempered when every integrated
operator of its completed representation is bounded by the reduced norm — the operator norm of
the corresponding integrated left-translation on `L²(G)` — i.e. `‖π(f)‖ ≤ ‖λ(f)‖` for all
`f ∈ L¹(G)`.  This is the Cowling–Haagerup–Howe characterization of temperedness. -/
def IsTempered {p : ℕ} [Fact p.Prime] (D : SmoothCharacter p) : Prop :=
  ∀ f : Lp ℂ 1 (G.haar p), ‖D.integratedRep f‖ ≤ ‖integratedRegular f‖

/-- A smooth character with no outer intertwining (`SelfIntertwining`) is tempered: this is the
reduced-norm bound `norm_integratedRep_le_regular`. -/
theorem isTempered_of_selfIntertwining {p : ℕ} [Fact p.Prime] (D : SmoothCharacter p)
    (hi : D.SelfIntertwining) : IsTempered D :=
  fun f => D.norm_integratedRep_le_regular hi f

end PadicPlancherelSL2.SLZ.SmoothCharacter

namespace PadicPlancherelSL2.SLZ.Ordinary

/-- **The companion discrete series is tempered**, unconditionally, for every extension at
precision `m ≥ 2`.  The companion datum satisfies `SelfIntertwining` (via `intertwiner_mem` and
`noOuterIntertwining`), so the reduced-norm bound applies. -/
theorem companion_isTempered (m : ℕ) (hm : 2 ≤ m) (χ : Extension m) :
    (datum m χ).IsTempered :=
  (datum m χ).isTempered_of_selfIntertwining
    (fun _ h => intertwiner_mem hm (noOuterIntertwining m (by omega)) (χ := χ) (θ := χ) h)

end PadicPlancherelSL2.SLZ.Ordinary
