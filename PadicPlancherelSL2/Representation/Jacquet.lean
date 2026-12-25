/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Tempered
import PadicPlancherelSL2.Representation.PrincipalSeries

/-!
# The Jacquet module and supercuspidal support (toward spectral exhaustion)

The Jacquet functor `r_N` of `N`-coinvariants is the principled tool for spectral exhaustion:
every irreducible admissible representation is either **supercuspidal** (`r_N = 0`) — forcing it
into the discrete spectrum — or has nonzero Jacquet module, hence embeds in a principal series.

Here we build the genuine foundations:

* `jacquetSubmodule ρ = V(N)` — the `N`-augmentation submodule `span{ π(n)v − v }`.
* `jacquetSubmodule_apply_mem` — `V(N)` is `B`-invariant (since `N ◁ B`, via `N_normal`), so the
  torus `T = B/N` acts on the quotient; this is what makes `r_N` a representation of `T`.
* `jacquetModule ρ = ρ.V / V(N)`, with the quotient map `jacquetMap`.
* `IsSupercuspidal ρ := V(N) = ⊤` — the classical `r_N = 0` definition of supercuspidality.

The deep classification theorems are isolated as explicit hypotheses, not proved:

* `JacquetDichotomy` — every irreducible admissible `ρ` is supercuspidal or embeds in a
  principal series.  This is the representation-theoretic heart of exhaustion; it (together with
  Casselman's temperedness criterion and Jacquet's finiteness theorem, likewise unformalized)
  is what a full discharge of `TemperedExhaustion` needs.

Nothing here proves exhaustion; it supplies the Jacquet apparatus and the precise open input.
-/

namespace PadicPlancherelSL2.G

variable {p : ℕ} [Fact p.Prime]

/-- The `N`-augmentation submodule `V(N) = span{ π(n)v − v : n ∈ N, v ∈ V }`.  Its quotient is the
Jacquet module `r_N(ρ)`. -/
def jacquetSubmodule (ρ : SmoothRep p) : Submodule ℂ ρ.V :=
  Submodule.span ℂ {x | ∃ (n : N p) (v : ρ.V), ρ.π (n : G p) v - v = x}

/-- **`V(N)` is `B`-invariant.**  For `b ∈ B` and a generator `π(n)v − v`,
`π(b)(π(n)v − v) = π(m)(π(b)v) − π(b)v` with `m = b n b⁻¹ ∈ N` (normality of `N` in `B`), again a
generator.  Hence the torus `B/N` acts on the Jacquet module. -/
theorem jacquetSubmodule_apply_mem (ρ : SmoothRep p) (b : B p) {x : ρ.V}
    (hx : x ∈ jacquetSubmodule ρ) : ρ.π (b : G p) x ∈ jacquetSubmodule ρ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, v, rfl⟩ := hx
    -- conjugate n by b inside B, landing in N by normality
    have hnB : (⟨(n : G p), N_le_B p n.2⟩ : B p) ∈ (N p).subgroupOf (B p) := n.2
    have hconj : b * ⟨(n : G p), N_le_B p n.2⟩ * b⁻¹ ∈ (N p).subgroupOf (B p) :=
      (N_normal p).conj_mem _ hnB b
    refine Submodule.subset_span ⟨⟨(b : G p) * (n : G p) * (b : G p)⁻¹, ?_⟩, ρ.π (b : G p) v, ?_⟩
    · -- membership of the conjugate in N
      have := (Subgroup.mem_subgroupOf).mp hconj
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this
    · -- the algebraic identity π(b)(π(n)v − v) = π(bnb⁻¹)(π(b)v) − π(b)v
      rw [map_sub]
      congr 1
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2
      simp only [Subgroup.coe_mk]
      group
  | zero => simpa using Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- The **Jacquet module** `r_N(ρ) = ρ.V / V(N)` (a `ℂ`-module; the torus `B/N` acts by
`jacquetSubmodule_apply_mem`). -/
abbrev jacquetModule (ρ : SmoothRep p) : Type := ρ.V ⧸ jacquetSubmodule ρ

/-- The canonical projection `ρ.V → r_N(ρ)`. -/
def jacquetMap (ρ : SmoothRep p) : ρ.V →ₗ[ℂ] jacquetModule ρ := (jacquetSubmodule ρ).mkQ

/-- **Supercuspidal** (`r_N = 0`): the Jacquet module vanishes, i.e. `V(N) = V`.  This is the
classical Jacquet-module definition of supercuspidality. -/
def IsSupercuspidal (ρ : SmoothRep p) : Prop := jacquetSubmodule ρ = ⊤

theorem isSupercuspidal_iff_subsingleton (ρ : SmoothRep p) :
    IsSupercuspidal ρ ↔ Subsingleton (jacquetModule ρ) := by
  rw [IsSupercuspidal, Submodule.Quotient.subsingleton_iff]

/-- **Open classification input (the exhaustion engine) — dissertation Theorem 2.1.1.1.**  Every
irreducible admissible representation is either supercuspidal (`r_N = 0`) or **embeds as a
`G`-subspace of a principal series** `Ind_B^G χ` — i.e. there is an *injective* intertwining map
`ρ ↪ I(χ)`.  (Note: an embedding, not an isomorphism; `ρ` may be a proper constituent such as the
Steinberg representation.)

**WARNING — this unitary formulation is FALSE** (`not_jacquetDichotomy`, in `JacquetDichotomy.lean`):
the trivial representation is irreducible, admissible, not supercuspidal, yet embeds only in a
*non-unitary* principal series (its Jacquet module is the modular twist `δ_B^{1/2}`).  The
dissertation's Theorem 2.1.1.1 allows an arbitrary character `χ` of `T`, not only a unitary one.
The correct, **proved** statement is `not_isSupercuspidal_iff_borelEmbedding` (embedding into the
unnormalised `borelInduction` by a general locally-constant torus character).  This `Prop` is kept
only as the object that theorem refutes. -/
def JacquetDichotomy (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ρ : SmoothRep p, Representation.IsIrreducible ρ.π → SmoothRep.Admissible p ρ →
    IsSupercuspidal ρ ∨
      ∃ χ : UnitaryChar p, ∃ T : ρ.π.IntertwiningMap (principalSeries p χ).π, Function.Injective T

/-- Under the (open) dichotomy, a non-supercuspidal irreducible admissible representation embeds as
a `G`-subspace of a principal series. -/
theorem exists_embedding_of_not_supercuspidal (hdich : JacquetDichotomy p)
    {ρ : SmoothRep p} (hirr : Representation.IsIrreducible ρ.π)
    (hadm : SmoothRep.Admissible p ρ) (hcusp : ¬ IsSupercuspidal ρ) :
    ∃ χ : UnitaryChar p, ∃ T : ρ.π.IntertwiningMap (principalSeries p χ).π, Function.Injective T :=
  (hdich ρ hirr hadm).resolve_left hcusp

end PadicPlancherelSL2.G
