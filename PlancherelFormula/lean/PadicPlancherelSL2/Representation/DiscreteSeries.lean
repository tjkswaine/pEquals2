/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Tempered
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality

/-!
# Discrete series from the dyadic companion family

The action of `datum m χ` is definitionally the action of `induced m χ`,
so its invariant form and formal degree apply directly to the induction.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

/-- Every companion induction at level `m ≥ 2` is discrete series. -/
theorem induced_isDiscreteSeries (m : ℕ) (hm : 2 ≤ m) (χ : Extension m) :
    G.SmoothRep.IsDiscreteSeries 2 (induced m χ) :=
  ⟨induced_irreducible m hm χ, (datum m χ).pair, (2 : ℝ) ^ (2 * m - 1),
    (datum m χ).pair_conj, (datum m χ).pair_pos, (datum m χ).pair_act,
    induced_formalDegree m hm χ⟩

end PadicPlancherelSL2.SLZ.Ordinary
