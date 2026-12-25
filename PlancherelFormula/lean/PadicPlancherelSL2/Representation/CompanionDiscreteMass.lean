/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionIrreducibility
import PadicPlancherelSL2.HarmonicAnalysis.CharacterOrthogonality

/-!
# Discrete-mass accounting for the companion supercuspidals

The discrete part of the Plancherel formula weights each discrete-series representation by its
formal degree.  For the unramified companion family at level `m ≥ 2` this file records the
finite-level consistency underlying that contribution:

* the companion inductions are **pairwise inequivalent** (unconditionally, since the outer
  intertwining obstruction `noOuterIntertwining` is discharged), so the `3·2^{m-1}` extensions
  index `3·2^{m-1}` distinct supercuspidals;
* each has **formal degree `2^{2m-1}`** (`induced_formalDegree`);
* hence their **total mass** `(number of extensions) · 2^{2m-1}` equals the index
  `[K : K_m] = 3·2^{3m-2}` (`formal_degree_ordinary`).

This is exactly the discrete-side bookkeeping `3·2^{m-1} · 2^{2m-1} = 3·2^{3m-2} = [K:K_m]`
of the Plancherel formula, now machine-checked.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

/-- **The companion inductions are pairwise inequivalent** (unconditionally for `m ≥ 2`):
equivalence of two companion inductions forces equality of the inducing extensions.  This
discharges the `NoOuterIntertwining` hypothesis via `noOuterIntertwining`. -/
theorem induced_inequiv {m : ℕ} (hm : 2 ≤ m) {χ θ : Extension m}
    (e : (induced m χ).π.Equiv (induced m θ).π) : χ = θ :=
  extension_eq_of_equiv hm (noOuterIntertwining m (by omega)) e

/-- **Each companion induction is a discrete series of formal degree `2^{2m-1}`** (with
`vol(K) = 1`). -/
theorem induced_hasFormalDegree {m : ℕ} (hm : 2 ≤ m) (χ : Extension m) :
    (datum m χ).HasFormalDegree ((2 : ℝ) ^ (2 * m - 1)) :=
  induced_formalDegree m hm χ

/-- **Discrete-mass accounting.** At level `m ≥ 2` the companion family carries total
formal-degree mass equal to the index `[K : K_m]`:
`(number of companion extensions) · 2^{2m-1} = [K : K_m]`,
i.e. `3·2^{m-1} · 2^{2m-1} = 3·2^{3m-2}`. -/
theorem companion_mass_eq_index (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (Extension m) * 2 ^ (2 * m - 1) = (congruence 2 m).index := by
  rw [card_extension m hm, formal_degree_ordinary m (by omega)]
  ring

/-- **The companion discrete Plancherel mass equals the index** (real-valued form): the number
of companion extensions times the common formal degree `2^{2m-1}` equals `[K : K_m]`.  This is the
discrete-spectrum contribution `∑_{π} d(π) = [K:K_m]` at a fixed level `m ≥ 2`. -/
theorem companion_total_mass (m : ℕ) (hm : 2 ≤ m) :
    (Nat.card (Extension m) : ℝ) * (2 : ℝ) ^ (2 * m - 1) = ((congruence 2 m).index : ℝ) := by
  exact_mod_cast companion_mass_eq_index m hm

end PadicPlancherelSL2.SLZ.Ordinary
