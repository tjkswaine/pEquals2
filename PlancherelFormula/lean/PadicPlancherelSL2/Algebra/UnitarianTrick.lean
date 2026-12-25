/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The unitarian trick (the algebra kernel of G2b)

Complete reducibility of a unitary representation: if a group `G` acts on a finite-dimensional inner
product space `V` by linear isometries, then every invariant subspace `W` has an **invariant**
orthogonal complement `Wᗮ`, so the representation is completely reducible.

This is the reusable heart of "tempered ⟹ semisimple" (G2b).  Mathlib has complete reducibility of
finite-group representations (via averaging, `char_orthonormal`), but *not* the inner-product /
unitarian-trick form, which is what applies to a unitary action of an infinite group.

Honest scope: this is the finite-dimensional kernel.  Connecting it to the project's tempered
representations is the hard tail — those are infinite-dimensional smooth representations, so one
needs (i) temperedness ⟹ a genuine invariant inner product (G1) and (ii) a completion/admissibility
argument to apply the complement statement.  Neither is done here.
-/

namespace PadicPlancherelSL2.UnitarianTrick

open scoped InnerProductSpace

variable {𝕜 V G : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Group G] (ρ : G →* (V ≃ₗᵢ[𝕜] V))

/-- **Unitarian trick, invariance of the orthogonal complement.**  If `ρ` acts by linear isometries
and `W` is `ρ`-invariant, then its orthogonal complement `Wᗮ` is `ρ`-invariant. -/
theorem orthogonal_invariant {W : Submodule 𝕜 V} (hW : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W)
    (g : G) {x : V} (hx : x ∈ Wᗮ) : ρ g x ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hww : ρ g (ρ g⁻¹ w) = w := by
    have hmul : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have := congrArg (fun e : V ≃ₗᵢ[𝕜] V => e w) hmul
    simpa only [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_one,
      Function.comp_apply, id_eq] using this
  calc ⟪w, ρ g x⟫_𝕜 = ⟪ρ g (ρ g⁻¹ w), ρ g x⟫_𝕜 := by rw [hww]
    _ = ⟪ρ g⁻¹ w, x⟫_𝕜 := (ρ g).inner_map_map _ _
    _ = 0 := (Submodule.mem_orthogonal W x).mp hx _ (hW g⁻¹ w hw)

/-- **Complete reducibility (unitarian trick).**  A `ρ`-invariant subspace of a finite-dimensional
unitary representation has a `ρ`-invariant complement. -/
theorem exists_invariant_isCompl [FiniteDimensional 𝕜 V] {W : Submodule 𝕜 V}
    (hW : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ W' : Submodule 𝕜 V, (∀ g : G, ∀ w ∈ W', ρ g w ∈ W') ∧ IsCompl W W' :=
  ⟨Wᗮ, fun g _ hw => orthogonal_invariant ρ hW g hw, Submodule.isCompl_orthogonal W⟩

end PadicPlancherelSL2.UnitarianTrick
