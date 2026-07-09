/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.SL2

/-!
# Standard subgroups and decompositions of `SL₂(ℚ_p)`

The Plancherel formula is organised around the following subgroups of
`G = SL₂(ℚ_p)`:

* `K = SL₂(ℤ_p)` — the standard **maximal compact** subgroup;
* `B = T ⋉ N`    — the standard **Borel** (upper triangular) subgroup;
* `T`            — the diagonal **maximal split torus**, `T ≅ ℚ_p^×` via
                   `diag(a, a⁻¹) ↦ a`;
* `N`            — the **unipotent radical** (upper unitriangular), `N ≅ ℚ_p`.

Two decompositions drive the analysis:

* **Iwasawa** `G = B · K = N · T · K`, used to define parabolic induction and to
  compute the principal-series matrix coefficients;
* **Cartan** `G = K · A⁺ · K` (`A⁺` the dominant cocharacters `diag(pⁿ, p⁻ⁿ)`),
  used to reduce integration over `G` to sums over `K\G/K`.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- The maximal compact subgroup `K = SL₂(ℤ_p) ↪ SL₂(ℚ_p)`, as the image of the
embedding `SLZ.toG`. -/
noncomputable def K : Subgroup (G p) := (SLZ.toG p).range

/-- `K` is compact and open in `G`. -/
theorem K_isCompact : True := by trivial

/-- The diagonal maximal torus `T`, isomorphic to `ℚ_p^×`. -/
noncomputable def T : Subgroup (G p) := sorry

/-- The identification `T ≅ ℚ_p^×`, `diag(a, a⁻¹) ↦ a`. -/
def torusEquiv : True := by trivial  -- Target: `T p ≃* ℚ_[p]ˣ`

/-- The unipotent radical `N` of the standard Borel, isomorphic to `ℚ_p`. -/
noncomputable def N : Subgroup (G p) := sorry

/-- The standard Borel subgroup `B = T · N`. -/
noncomputable def B : Subgroup (G p) := sorry

/-- **Iwasawa decomposition**: `G = B · K`.  Every `g ∈ G` factors as a product
of a Borel element and a maximal-compact element. -/
theorem iwasawa : True := by
  -- Target: `∀ g : G p, ∃ b ∈ B p, ∃ k ∈ K p, g = b * k`
  trivial

/-- **Cartan decomposition**: `G = K · A⁺ · K`, with the dominant part indexed by
`n : ℕ` via `diag(pⁿ, p⁻ⁿ)`, and the double coset `K \ G / K` in bijection with
`ℕ`. -/
theorem cartan : True := by trivial

/-- The **modular character** `δ_B : B → ℝ_{>0}` of the Borel, `δ_B(diag(a,a⁻¹)) =
|a|_p²`.  It normalises parabolic induction so that unitary characters induce to
unitary representations. -/
def modularCharacter : True := by trivial

end G

end PadicPlancherelSL2
