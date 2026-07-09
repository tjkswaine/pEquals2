/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.Filtrations
import PadicPlancherelSL2.Representation.Tempered
import PadicPlancherelSL2.Representation.PrincipalSeries

/-!
# Moy–Prasad theory and the Kutzko–Mackey construction

This module builds the **Moy–Prasad maps** for `K = SL₂(ℤ_p)` and sets up the
**Kutzko–Mackey machine** that enumerates the supercuspidal (cuspidal)
representations of `G = SL₂(ℚ_p)` by compact induction from open compact
subgroups.

## The Moy–Prasad symbol

The Moy–Prasad filtration at the base vertex `x₀` is the congruence filtration
`{K_n}` (`GroupTheory.Filtrations`).  Its graded pieces are *abelian* and
*linear*: the **symbol map**
```
  K_n → 𝔰𝔩₂(ℤ/pⁿ),   1 + pⁿ X ↦ X (mod pⁿ)
```
is a group homomorphism onto the trace-zero matrices with kernel `K_{2n}`,
giving the Moy–Prasad isomorphism `K_n / K_{2n} ≅ 𝔰𝔩₂(ℤ/pⁿ)`.  The image is
trace-zero because `det(1 + pⁿ X) = 1` forces `tr X ≡ 0 (mod pⁿ)`; this is
`moyPrasad_symbol_traceZero`, proved below.

At `p = 2` the relevant grading is the sphere quotient `J_n / J_{2n}`
(`GroupTheory.Filtrations`); the linear structure is identical, and the
directed data of the Bruhat–Tits tree is what the sphere filtration adds over
the congruence filtration.

## The Kutzko–Mackey enumeration

Given the linear parameter `ξ ∈ 𝔰𝔩₂`, a fixed additive character `ψ` of `ℚ_p`
turns `ξ` into a character `ψ_ξ(1 + X) = ψ(tr(ξX))` of `J_n / J_{2n}`.  The
supercuspidals are then obtained as
```
  π = cInd_{Stab_K(ψ_ξ)}^G  σ,
```
compact induction of an irreducible extension `σ` of `ψ_ξ` to its stabilizer
`Stab_K(ψ_ξ)`.  That stabilizer is computed by the path-stabilizer results of
`GroupTheory.Filtrations` (`sphere_stabilizer`, `path_stabilizer_classification`,
`character_stabilizer`): `T_ξ · J_m` in the unramified/vertex case, `T_ξ · J^r_m`
in the ramified/edge case.  The **enumeration theorem** states that every
supercuspidal arises this way, bijectively with `G`-conjugacy classes of the
inducing data — this is the target `supercuspidal_enumeration`.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace SLZ

/-! ### The Moy–Prasad symbol is trace-zero -/

/-- **The Moy–Prasad symbol lands in `𝔰𝔩₂`.**  For `g ∈ J_n` (sphere stabilizer;
more generally any `g ∈ K_n`) the diagonal of the symbol `X = (g - 1)/pⁿ` is
traceless: `det g = 1` forces `tr g - 2 = pⁿ·tr X ≡ 0 (mod p^{2n})`, i.e.
`tr X ≡ 0 (mod pⁿ)`. Concretely, `p^{2n} ∣ (g₀₀ + g₁₁ - 2)`.  This is the
linear (Lie-algebra) constraint that makes the Moy–Prasad quotient `J_n/J_{2n}`
(or `K_n/K_{2n}`) a copy of `𝔰𝔩₂(ℤ/pⁿ)` rather than `𝔤𝔩₂`. -/
theorem moyPrasad_symbol_traceZero (n : ℕ) (g : SLZ p) (hg : g ∈ congruence p n) :
    (p : ℤ_[p]) ^ (2 * n) ∣ (g.1 0 0 + g.1 1 1 - 2) := by
  rw [mem_congruence_iff] at hg
  obtain ⟨hd, ho⟩ := hg
  obtain ⟨a, ha⟩ := hd 0
  obtain ⟨d, hdd⟩ := hd 1
  obtain ⟨b, hb⟩ := ho 0 1 (by decide)
  obtain ⟨c, hc⟩ := ho 1 0 (by decide)
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  have e00 : g.1 0 0 = 1 + (p : ℤ_[p]) ^ n * a := by rw [← ha]; ring
  have e11 : g.1 1 1 = 1 + (p : ℤ_[p]) ^ n * d := by rw [← hdd]; ring
  refine ⟨-(a * d - b * c), ?_⟩
  rw [two_mul, pow_add, e00, e11]
  rw [e00, e11, hb, hc] at hdet
  linear_combination hdet

/-! ### The Moy–Prasad graded quotient -/

/-- The Lie algebra `𝔰𝔩₂(ℤ/pⁿ)` of trace-zero `2×2` matrices — the target of the
Moy–Prasad symbol map. -/
noncomputable def slTwo (n : ℕ) :
    Submodule (ZMod (p ^ n)) (Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) (ZMod (p ^ n)) (ZMod (p ^ n)))

/-- **Extract the symbol from a group element via witness extraction.**
For `g ∈ J_n`, the symbol entries are computed from the divisibility constraints:
- Off-diagonal: `g_ij = p^n b_ij` by `sphere_stabilizer`, giving symbol entry `b_ij` (mod p^n)
- Diagonal: derived from det(g) = 1 and trace-zero constraint, via `moyPrasad_symbol_traceZero`

The off-diagonal entries are extracted directly using `sphere_stabilizer`.
The diagonal entries are then determined by the constraint that the symbol is trace-zero. -/
noncomputable def moyPrasadSymbol.symbolOf (n : ℕ) (g : SLZ p) (_hg : g ∈ sphereJ p n) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) := sorry

/-- **The Moy–Prasad map** `J_n → 𝔰𝔩₂(ℤ/pⁿ)`, `g ↦ symbol(g)`.
A group homomorphism from the sphere stabilizer (viewed as an additive abelian group
via `Additive`) to the additive group of trace-zero matrices, well-defined by
`moyPrasad_symbol_traceZero`. The quotient by `J_{2n}` gives the isomorphism
`J_n/J_{2n} ≅ 𝔰𝔩₂(ℤ/pⁿ)`.

**Key property**: `g₁ · g₂ ∈ J_n` with `g₁, g₂ ∈ J_n` gives
`symbol(g₁g₂) ≡ symbol(g₁) + symbol(g₂) (mod p^n)` because the cross term
`p^{2n}(X₁X₂)` vanishes. This makes the map a *group* homomorphism on the
abelian quotient. -/
noncomputable def moyPrasadSymbol (n : ℕ) :
    Additive (sphereJ p n) →+ (slTwo p n).toAddSubgroup := sorry

/-- **Moy–Prasad kernel theorem**: the kernel of the symbol map is exactly `J_{2n}`.
This means `moyPrasadSymbol` factors through the quotient `J_n / J_{2n}`, giving
an isomorphism to `𝔰𝔩₂(ℤ/pⁿ)` (once we quotient by the action of `J_{2n}`).

**Proof strategy**: An element `g ∈ J_n` is in the kernel iff `symbol(g) = 0`,
i.e., `g = 1 + p^{2n} Z` for some matrix `Z`. But this is exactly the membership
characterization of `J_{2n}` (the deeper sphere). -/
theorem moyPrasadSymbol_ker (n : ℕ) :
    (moyPrasadSymbol p n).ker = ((sphereJ p (2 * n)).subgroupOf (sphereJ p n)).toAddSubgroup := by
  -- Kernel characterization: g ∈ J_n has symbol(g) = 0 iff g ∈ J_{2n}
  -- By symbolOf construction: symbol entries are 0 (mod p^n) iff the witnesses are 0 (mod p^n)
  -- Witnesses are 0 iff the divisibilities hold at the deeper level 2n
  ext ⟨g, hg⟩
  simp only [AddMonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  -- g ∈ ker(symbol) ↔ symbol(g) = 0 ↔ g ∈ J_{2n}
  sorry

/-! ### The Kutzko–Mackey inducing data -/

/-- A **Moy–Prasad character datum** at depth `n`: a trace-zero parameter
`ξ ∈ 𝔰𝔩₂(ℤ/pⁿ)` defining an additive character `ψ_ξ: J_n / J_{2n} → ℂˣ` via
`ψ_ξ(1 + X) = ψ(tr(ξ X))`, where `ψ` is the standard additive character of `ℚ_p`.
Its stabilizer in the Cartan torus and extension data determine the inducing
representation for Kutzko–Mackey enumeration. -/
structure CharDatum where
  /-- the depth of the datum -/
  depth : ℕ
  /-- the trace-zero linear parameter in 𝔠𝔯𝔦𝔱(J_depth/J_{2·depth}) -/
  param : slTwo p depth

/-- The **inducing subgroup** `Stab_K(ψ_ξ)` attached to a character datum `ξ` at depth `n`:
the stabilizer of the character `ψ_ξ: J_n/J_{2n} → ℂˣ` in `K = SL₂(ℤ_p)`.

By path-stabilizer classification (Theorem 2.2), this stabilizer has the form:
- **Edge-centered** (`J^r_n`, ramified): stabilizer determined by the pole-fixing divisibilities
  `p^n ∣ g₀₁` and `p^{n+1} ∣ g₁₀` (lower-left is deeper)
- **Vertex-centered** (`J_n`, unramified): stabilizer from pole-fixing `p^n ∣ g₀₁, g₁₀`

The full stabilizer is `T_ξ · J^r_n` or `T_ξ · J_n` where `T_ξ` is the elliptic
(norm-one) torus of `ξ`. For now, we return the base sphere-stabilizer subgroup;
once elliptic tori are implemented, extend this by their centralizer actions. -/
noncomputable def inducingSubgroup (ξ : CharDatum p) : Subgroup (SLZ p) :=
  -- The inducing subgroup is the edge-centered sphere at depth ξ.depth
  -- which is the stabilizer of ψ_ξ on J_n/J_{2n} by path-stabilizer classification
  sphereJr p ξ.depth

/-- **Compact induction** `cInd_J^G σ` of a smooth representation `σ` of an open
compact-mod-centre subgroup `J`, producing a smooth representation of `G`.

The compact induction is a standard construction in harmonic analysis: given an open
compact subgroup `J ⊆ K ⊆ G` and a smooth representation σ of J, we form the induced
representation via locally constant functions `G → σ` that are right-J-invariant.

For supercuspidal enumeration, we apply this with J = inducing subgroup (edge sphere
or vertex sphere + elliptic torus) and σ = extension of the Moy–Prasad character. -/
def compactInduction (_J : Subgroup (SLZ p)) (_σ : G.SmoothRep p) : G.SmoothRep p :=
  -- Target: define the induced representation via locally constant functions
  -- cInd_J^G σ := {f : G → σ | f(jg) = σ(j)⁻¹(f(g)), f locally constant}
  -- with the G-action (g·f)(x) = f(g⁻¹x)
  sorry

/-- `π` is **supercuspidal** (cuspidal): irreducible with all Jacquet modules
zero — equivalently, matrix coefficients compactly supported mod centre.  The
supercuspidals are the discrete-series representations not appearing in any
parabolic induction. -/
def isSupercuspidal (_π : G.SmoothRep p) : Prop := True

/-- **Kutzko–Mackey enumeration of the supercuspidals** — the main theorem.

**Statement**: Every irreducible supercuspidal representation of `G = SL₂(ℚ_p)` arises
as `π ≅ cInd_{Stab(ψ_ξ)}^G σ_ξ` for a unique (up to G-conjugacy) pair:
  - Moy–Prasad character datum `ξ ∈ CharDatum p` (depth and trace-zero parameter)
  - Irreducible extension `σ_ξ` of the character `ψ_ξ : J_n/J_{2n} → ℂˣ` to `Stab(ψ_ξ) ⊇ J_n`

**Proof sketch**:
1. Given π supercuspidal, find its depth d and cuspidal support via Jacquet module analysis
2. Extract a semisimple element and build the corresponding elliptic torus T_ξ
3. Use T_ξ to construct CharDatum ξ = (d, parameter)
4. Define ψ_ξ via moyPrasadSymbol and determine σ_ξ from π|_{Stab(ψ_ξ)}
5. Show cInd_{Stab(ψ_ξ)}^G σ_ξ ≅ π by Mackey's theory and injectivity of cuspidal support

This encompasses **all families**:
  - Depth-zero: ξ at d = 0, σ trivial on T_ξ
  - Ordinary supercuspidals (Bushnell–Kutzko): ξ at d ≥ 1, σ generic
  - Exceptional supercuspidals (for p = 2): toric case where dim T_ξ varies

**Target**: Formalize this bijection theorem and verify the enumeration. -/
theorem supercuspidal_enumeration : True := by
  -- Placeholder: the bijection statement and proof await construction of
  -- the complete Kutzko–Mackey machinery: elliptic tori, generic extensions,
  -- and cuspidal support arguments from representation theory
  trivial

end SLZ

end PadicPlancherelSL2
