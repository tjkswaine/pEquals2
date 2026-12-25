/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeriesIntertwining

/-!
# Compact-model foundation for the unramified principal series (toward #2)

Measurability of `θ ↦ Θ_{I(χ_θ)}(f)` requires a model of the `K_n`-fixed space that does not vary
with the parameter `θ`.  For an *unramified* character the inducing factor `χ·δ_B^{1/2}` is trivial
on `B ∩ K`, so a fixed vector's restriction to `K` is left-`(B∩K)`-invariant — i.e. it descends to
a function on `(B∩K)\K`, a space independent of `χ` (hence of `θ`).  This is the seed of the
compact model on which the Hecke action has `θ`-measurable (indeed `exp(iθ·v)`-trigonometric)
matrix entries.

This file establishes that seed:

* `inducingChar_eq_one_of_mem_K` — the inducing character is trivial on `B ∩ K` (unramified case);
* `principalSeries_fixed_leftInvariant_of_mem_K` — a vector of `I(χ)` is left-`(B∩K)`-invariant.

The remaining steps toward `PrincipalSeriesCharMeasurable` (surjectivity onto the `(B∩K)`-invariant
functions giving the `θ`-independent model, the Iwasawa cocycle for the transported Hecke action,
and measurability of the resulting trace) are not done here.
-/

namespace PadicPlancherelSL2.G.PrincipalSeries

variable {p : ℕ} [Fact p.Prime] {χ : UnitaryChar p}

/-- The inducing character `χ·δ_B^{1/2}` is trivial on `B ∩ K` when `χ` is unramified:
the diagonal entry of an element of `B ∩ K` is a unit of `ℤ_p` (norm one). -/
theorem inducingChar_eq_one_of_mem_K (hχ : IsUnramified χ) (b : B p) (hb : b.val ∈ K p) :
    inducingChar p χ b = 1 := by
  have hd : ∀ g : G p, g ∈ K p → ‖g.val 0 0‖ ≤ 1 := by
    intro g hg
    obtain ⟨k, rfl⟩ := hg
    exact (k.val 0 0).property
  have hu : ‖(borelUnit p b : ℚ_[p])‖ = 1 := by
    refine le_antisymm (hd _ hb) ?_
    have hi : ‖(borelUnit p b⁻¹ : ℚ_[p])‖ ≤ 1 := hd _ ((K p).inv_mem hb)
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
    exact (inv_le_one₀ (norm_pos_iff.mpr (borelUnit p b).ne_zero)).mp hi
  simp [inducingChar, sqrt_modularCharacter, hu, hχ _ hu]

/-- **θ-independence seed.**  For unramified `χ`, every vector of `I(χ)` is left-`(B∩K)`-invariant:
`f(b·x) = f(x)` for `b ∈ B ∩ K`.  Hence its restriction to `K` descends to `(B∩K)\K`, a space
independent of the parameter. -/
theorem principalSeries_fixed_leftInvariant_of_mem_K (hχ : IsUnramified χ)
    (f : principalSeriesSpace p χ) (b : B p) (hb : b.val ∈ K p) (x : G p) :
    f.val (b.val * x) = f.val x := by
  rw [((mem_principalSeriesSpace_iff p χ f.val).mp f.property).2 b x,
    inducingChar_eq_one_of_mem_K hχ b hb, one_mul]

end PadicPlancherelSL2.G.PrincipalSeries
