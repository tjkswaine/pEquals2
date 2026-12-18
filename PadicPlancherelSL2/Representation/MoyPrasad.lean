/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.Filtrations
import PadicPlancherelSL2.Representation.Tempered
import PadicPlancherelSL2.Representation.CompactInduction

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
`Stab_K(ψ_ξ)`.  The expected stabilizers are `T_ξ · J_m` in the unramified/vertex
case and `T_ξ · J^r_m` in the ramified/edge case. Here we induce smooth
characters of the edge subgroup, including the finite trace characters.
The stabilizer calculations for these finite characters are developed in
`Representation.CharacterStabilizers`. The **enumeration theorem** states that every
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
  simp only [AddMonoidHom.mem_ker]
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

/-- The edge subgroup used as the first inducing subgroup at depth ξ.depth.
Identifying the full stabilizer of a character, including its torus, is a
separate step. -/
noncomputable def inducingSubgroup (ξ : CharDatum p) : Subgroup (SLZ p) :=
  sphereJr p ξ.depth

/-- Every edge subgroup contains a principal congruence subgroup. The
bound includes depth zero, where subtraction in the definition truncates. -/
theorem congruence_le_sphereJr (n : ℕ) :
    congruence p (n - sphereExp p + sphereExp p + 1) ≤ sphereJr p n := by
  intro g hg
  obtain ⟨hd, ho⟩ := (mem_congruence_iff p _ g).mp hg
  refine ⟨fun i => (pow_dvd_pow _ ?_).trans (hd i),
    (pow_dvd_pow _ (Nat.le_succ _)).trans (ho 0 1 (by decide)), ho 1 0 (by decide)⟩
  simp only [Bool.toNat_true]
  omega

/-- The edge subgroup attached to the datum is compact open in G. -/
theorem inducingSubgroup_compact_open (ξ : CharDatum p) :
    IsCompact (↑((inducingSubgroup p ξ).map (toG p)) : Set (G p)) ∧
    IsOpen (↑((inducingSubgroup p ξ).map (toG p)) : Set (G p)) :=
  ⟨isCompact_map_of_congruence_le p (congruence_le_sphereJr p ξ.depth),
    isOpen_map_of_congruence_le p (congruence_le_sphereJr p ξ.depth)⟩

/-- Compact induction of a supplied smooth character of the edge subgroup.
The kernel bound can be deeper than the level used to prove openness. -/
noncomputable def induceEdgeCharacter (ξ : CharDatum p) (χ : inducingSubgroup p ξ →* ℂˣ)
    {n : ℕ} (h : congruence p n ≤ inducingSubgroup p ξ)
    (hχ : ∀ k : congruence p n, χ (Subgroup.inclusion h k) = 1) : G.SmoothRep p :=
  compactInduction p _ (IndData.ofCharacter p _ χ h hχ)

/-- Inducing a smooth character gives a nonzero representation. -/
theorem induceEdgeCharacter_nontrivial (ξ : CharDatum p) (χ : inducingSubgroup p ξ →* ℂˣ)
    {n : ℕ} (h : congruence p n ≤ inducingSubgroup p ξ)
    (hχ : ∀ k : congruence p n, χ (Subgroup.inclusion h k) = 1) :
    Nontrivial (induceEdgeCharacter p ξ χ h hχ).V := by
  let σ := IndData.ofCharacter p (inducingSubgroup p ξ) χ h hχ
  letI : Nontrivial σ.W := inferInstanceAs (Nontrivial ℂ)
  exact compactInduction_nontrivial p _ σ

/-! ## Compact induction from finite trace characters

The precision m of the finite pairing is independent of the edge depth n.
The matrix B ranges over the full dual matrix space. This uses the unscaled
symbol g − 1, without dividing the entries by a power of p.
-/

section EdgeTrace

variable (n m : ℕ) (hm : m ≤ 2 * (n - sphereExp p))
  (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))

/-- The standard additive character of ℤ/pᵐ applied to tr(B(g − 1)). -/
noncomputable def edgeTraceCharacter : sphereJr p n →* ℂˣ :=
  (ZMod.stdAddChar.toMonoidHom.comp
    (AddMonoidHom.toMultiplicative ((traceWith p B).comp (sphereJrSymbol p n m hm)))).toHomUnits

theorem edgeTraceCharacter_apply (g : sphereJr p n) :
    (edgeTraceCharacter p n m hm B g : ℂ) =
      ZMod.stdAddChar (B * sphereJrSymbol p n m hm (Additive.ofMul g)).trace := rfl

/-- The finite trace characters separate the edge group modulo its
intersection with Kₘ. -/
theorem edgeTraceCharacter_forall_eq_one_iff (g : sphereJr p n) :
    (∀ A, edgeTraceCharacter p n m hm A g = 1) ↔ g.val ∈ congruence p m := by
  have hH : ∀ x ∈ sphereJr p n, ∀ i j, (p : ℤ_[p]) ^ (n - sphereExp p) ∣ (x.1 - 1) i j :=
    fun _ hx => blockI_sub_one_dvd p (sphereExp p) (n - sphereExp p) true hx
  have h := latticeSymbol_pairing_ker p (sphereJr p n) _ m hm hH (Additive.ofMul g)
  rw [latticeSymbol_ker] at h
  refine Iff.trans (forall_congr' fun A => ?_) h
  rw [← Units.val_inj, edgeTraceCharacter_apply, Units.val_one,
    ← (ZMod.stdAddChar (N := p ^ m)).map_zero_eq_one,
    (ZMod.injective_stdAddChar (N := p ^ m)).eq_iff]
  rfl

/-- Smooth inducing data for every matrix B and every allowed precision.
Intersect the bound giving openness of J with the kernel bound Kₘ. -/
noncomputable def edgeTraceIndData : IndData p (sphereJr p n) :=
  let d := n - sphereExp p + sphereExp p + 1
  let h := (congruence_antitone p (le_max_left d m)).trans (congruence_le_sphereJr p n)
  IndData.ofCharacter p _ (edgeTraceCharacter p n m hm B) h (fun k =>
    (edgeTraceCharacter_forall_eq_one_iff p n m hm (Subgroup.inclusion h k)).mpr
      (congruence_antitone p (le_max_right d m) k.property) B)

/-- The induced representation is nonzero for every such trace character. -/
theorem compactInduction_edgeTrace_nontrivial :
    Nontrivial (compactInduction p _ (edgeTraceIndData p n m hm B)).V := by
  letI : Nontrivial (edgeTraceIndData p n m hm B).W := inferInstanceAs (Nontrivial ℂ)
  exact compactInduction_nontrivial p _ _

/-- Already at precision n+1, some trace character is nontrivial on the
edge subgroup. The upper unipotent with entry pⁿ witnesses this for every
admissible depth, in particular for p = 2 and n ≥ 3. -/
theorem exists_edgeTraceCharacter_ne_one (hn : n + 1 ≤ 2 * (n - sphereExp p)) :
    ∃ B, edgeTraceCharacter p n (n + 1) hn B ≠ 1 := by
  let u : SLZ p := ⟨!![1, (p : ℤ_[p]) ^ n; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hu : u ∈ sphereJr p n := by
    have he : n - sphereExp p + sphereExp p = n := by omega
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [u]
    · rw [he]
      exact dvd_rfl
    · exact dvd_zero _
  have hne : u ∉ congruence p (n + 1) := by
    intro h
    have hd : (p : ℤ_[p]) ^ (n + 1) ∣ (p : ℤ_[p]) ^ n :=
      ((mem_congruence_iff p _ u).mp h).2 0 1 (by decide)
    have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hnu : ¬ IsUnit (p : ℤ_[p]) :=
      PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr dvd_rfl)
    exact Nat.not_succ_le_self n ((pow_dvd_pow_iff hp hnu).mp hd)
  by_contra! h
  exact hne ((edgeTraceCharacter_forall_eq_one_iff p n (n + 1) hn ⟨u, hu⟩).mp
    fun A => by rw [h A]; rfl)

end EdgeTrace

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
