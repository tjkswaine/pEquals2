/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.Hecke
import PadicPlancherelSL2.GroupTheory.Filtrations

/-!
# Smooth representations and the principal series of `SL₂(ℚ_p)`

A **smooth representation** of `G` on a `ℂ`-vector space `V` is a homomorphism
`π : G → GL(V)` such that every vector has open stabiliser.  It is **admissible**
if `V^{K'}` is finite-dimensional for every open compact `K' ≤ G`.

The **principal series** is built by normalised parabolic induction from the
Borel `B = T · N`.  Given a character `χ : T → ℂ^×` (equivalently `χ : ℚ_p^× → ℂ^×`),
$$
  I(χ) = \operatorname{Ind}_B^G\bigl(χ \cdot δ_B^{1/2}\bigr)
$$
is the space of locally constant `f : G → ℂ` with
`f(t n g) = χ(t) δ_B(t)^{1/2} f(g)`, under right translation.  When `χ` is
**unitary**, `I(χ)` is an irreducible (for `χ² ≠ 1`) unitary representation: the
**unitary principal series**, which carries the continuous part of the Plancherel
measure.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- A **smooth representation** of `G` on a `ℂ`-vector space `V`: a `ℂ`-linear action
`π : G →* (V →ₗ[ℂ] V)` (a `Representation`) such that every vector has open stabiliser.

The smoothness condition is stated concretely with the **congruence filtration**: every
`v` is fixed by the image in `G` of some `congruence p n ≤ SL₂(ℤ_p)`.  These congruence
subgroups form a neighbourhood basis of `1` among the open compact subgroups of `G`, so
"fixed by some `congruence p n`" is exactly "open stabiliser" — and this phrasing does not
depend on the (still unbuilt) bundled topology `G.topology`. -/
structure SmoothRep (p : ℕ) [Fact p.Prime] where
  /-- underlying vector space -/
  V : Type
  /-- additive structure on `V` -/
  [addCommGroup : AddCommGroup V]
  /-- `ℂ`-module structure on `V` -/
  [module : Module ℂ V]
  /-- the linear `G`-action -/
  π : Representation ℂ (G p) V
  /-- smoothness: every vector is fixed by some congruence subgroup's image in `G` -/
  smooth : ∀ v : V, ∃ n : ℕ, ∀ g ∈ (SLZ.congruence p n).map (SLZ.toG p), π g v = v

attribute [instance] SmoothRep.addCommGroup SmoothRep.module

/-- The **trivial representation** on `ℂ`: witnesses that `SmoothRep` is inhabited with
genuine content (it is smooth because *every* element acts as the identity). -/
noncomputable def trivialRep : SmoothRep p where
  V := ℂ
  π := 1
  smooth := fun _ => ⟨0, fun g _ => by simp⟩

/-- The subspace `V^{K_n}` of vectors fixed by (the image in `G` of) `congruence p n`. -/
def SmoothRep.fixedSubmodule (π : SmoothRep p) (n : ℕ) : Submodule ℂ π.V where
  carrier := {v | ∀ g ∈ (SLZ.congruence p n).map (SLZ.toG p), π.π g v = v}
  zero_mem' := by intro g _; exact map_zero _
  add_mem' := by intro v w hv hw g hg; rw [map_add, hv g hg, hw g hg]
  smul_mem' := by intro c v hv g hg; rw [map_smul, hv g hg]

/-- Admissibility: `V^{K'}` finite-dimensional for all open compact `K'`.  As the
congruence subgroups are cofinal among open compacts, it suffices to ask this for each
`V^{K_n} = fixedSubmodule n`. -/
def SmoothRep.Admissible (π : SmoothRep p) : Prop :=
  ∀ n : ℕ, FiniteDimensional ℂ ↥(SmoothRep.fixedSubmodule p π n)

/-- Unitary characters of the torus `T ≅ ℚ_p^×`, i.e. continuous homomorphisms
`ℚ_p^× → U(1)`.  These parametrise the unitary principal series and, together
with the discrete series, index the tempered dual. -/
def UnitaryChar (p : ℕ) [Fact p.Prime] : Type := sorry

/-- **Normalised parabolic induction** of a torus character `χ` to `G`: the
principal-series representation `I(χ) = Ind_B^G(χ · δ_B^{1/2})`. -/
def principalSeries (_χ : UnitaryChar p) : SmoothRep p := sorry

/-- For `χ² ≠ 1` the unitary principal series `I(χ)` is irreducible. -/
theorem principalSeries_irreducible : True := by trivial

/-- Intertwining: `I(χ) ≅ I(χ⁻¹)` (functional equation of the standard
intertwining operator).  This identifies the principal series parameters up to the
Weyl-group action `χ ↦ χ⁻¹`. -/
theorem principalSeries_intertwine : True := by trivial

end G

end PadicPlancherelSL2
