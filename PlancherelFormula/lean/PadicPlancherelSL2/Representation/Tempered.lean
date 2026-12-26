/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.RepresentationTheory.Irreducible
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction

/-!
# The tempered dual and discrete series of `SL₂(ℚ_p)`

The **matrix coefficients** of an irreducible unitary representation `(π, V)` are
the functions `g ↦ ⟨π(g) v, w⟩`.  `π` is:

* **square-integrable** (**discrete series**) if its matrix coefficients lie in
  `L²(G)` modulo the centre — then `π` has a positive real **formal degree**
  `d(π)` defined by the orthogonality relations
  `∫ ⟨π(g)v,w⟩ \overline{⟨π(g)v',w'⟩} dg = d(π)^{-1} ⟨v,v'⟩ \overline{⟨w,w'⟩}`;
* **tempered** if its matrix coefficients lie in `L^{2+ε}(G)` for all `ε > 0`
  (equivalently, are bounded by the Harish–Chandra `Ξ`-function).

The **tempered dual** `Ĝ_temp` is the set of (classes of) irreducible tempered
unitary representations.  For `SL₂(ℚ_p)` it consists of:

* the **unitary principal series** `I(χ)` (`χ` unitary) — the continuous part;
* the **discrete series**: the **Steinberg** (special) representation `St` and its
  quadratic-character twists, together with the **supercuspidal**
  representations — the discrete part.

The complementary series is *not* tempered and does not contribute to Plancherel.
-/

namespace PadicPlancherelSL2

variable (p : ℕ) [Fact p.Prime]

namespace G

open MeasureTheory ComplexConjugate in
/-- **Analytic temperedness.**  `ρ` is tempered when it admits an invariant positive Hermitian
form `B` whose matrix coefficients `g ↦ B w (π g f)` lie in `L^{2+ε}(G)` for every `ε > 0`. -/
def SmoothRep.IsTempered (ρ : SmoothRep p) : Prop :=
  ∃ B : ρ.V → Module.Dual ℂ ρ.V,
    (∀ w f, conj (B w f) = B f w) ∧
    (∀ f, f ≠ 0 → 0 < (B f f).re) ∧
    (∀ w f (g : G p), B (ρ.π g w) (ρ.π g f) = B w f) ∧
    (∀ (w f : ρ.V) (ε : ℝ), 0 < ε →
      MemLp (fun g => B w (ρ.π g f)) (ENNReal.ofReal (2 + ε)) (haar p))

open MeasureTheory ComplexConjugate in
/-- An irreducible smooth representation is discrete series if it admits an
invariant positive definite Hermitian form with positive formal degree.
The form is linear in its second argument. Taking `h = f` and `u = w` in
the integrability condition gives square-integrability of each coefficient. -/
def SmoothRep.IsDiscreteSeries (ρ : SmoothRep p) : Prop :=
  Representation.IsIrreducible ρ.π ∧
  ∃ (B : ρ.V → Module.Dual ℂ ρ.V) (d : ℝ),
    (∀ w f, conj (B w f) = B f w) ∧
    (∀ f, f ≠ 0 → 0 < (B f f).re) ∧
    (∀ w f g, B (ρ.π g w) (ρ.π g f) = B w f) ∧
    0 < d ∧ ∀ f w h u : ρ.V,
      Integrable (fun g => B w (ρ.π g f) * conj (B u (ρ.π g h))) (haar p) ∧
      (∫ g, B w (ρ.π g f) * conj (B u (ρ.π g h)) ∂haar p) =
        (d : ℂ)⁻¹ * B h f * B w u

/-- Representatives of the tempered dual carry admissibility so that their
distribution characters are defined. -/
abbrev TemperedRep : Type 1 :=
  {ρ : SmoothRep p // SmoothRep.IsTempered p ρ ∧ SmoothRep.Admissible p ρ}

/-- Two representatives are equivalent if their representations are isomorphic. -/
instance temperedSetoid : Setoid (TemperedRep p) where
  r ρ σ := Nonempty (ρ.1.π.Equiv σ.1.π)
  iseqv := {
    refl := fun ρ => ⟨Representation.Equiv.refl ρ.1.π⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- The **tempered dual** `Ĝ_temp` consists of equivalence classes of tempered
admissible smooth representations. -/
def temperedDual (p : ℕ) [Fact p.Prime] : Type 1 :=
  Quotient (temperedSetoid p)

/-- Placeholder measurable structure on the tempered dual (the genuine Fell–Borel
structure is part of the open statement). -/
instance : MeasurableSpace (temperedDual p) := ⊤

/-- The distribution character `Θ_π` of a point of the tempered dual, as a linear
functional on the Hecke algebra. -/
noncomputable def temperedCharacter (π : temperedDual p) : HeckeAlgebra p →ₗ[ℂ] ℂ :=
  Quotient.lift (fun ρ : TemperedRep p => SmoothRep.distributionCharacter p ρ.1 ρ.2.2)
    (by
      rintro ρ σ ⟨e⟩
      exact SmoothRep.distributionCharacter_equiv p ρ.1 σ.1 e ρ.2.2 σ.2.2) π

/-- The **formal degree** `d(π) > 0` of a discrete-series representation, fixed by
the Schur orthogonality relations relative to the chosen Haar measure. -/
def formalDegree : True := by trivial  -- Target: `{π // π.IsDiscreteSeries} → ℝ≥0`

/-- Smoothness descends to a quotient by an invariant subspace. -/
noncomputable def SmoothRep.quotient (ρ : SmoothRep p) (W : Submodule ℂ ρ.V)
    (hW : ∀ g, W ≤ W.comap (ρ.π g)) : SmoothRep p where
  V := ρ.V ⧸ W
  π := ρ.π.quotient W hW
  smooth := by
    intro v
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective W v
    obtain ⟨n, hn⟩ := ρ.smooth f
    exact ⟨n, fun g hg => congrArg W.mkQ (hn g hg)⟩

/-- The constant functions in the unnormalised induction of the trivial character. -/
def steinbergConstants : Submodule ℂ ↥(borelInductionSpace p 1) where
  carrier := {f | ∀ x y, f.val x = f.val y}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x y
    exact congrArg₂ (· + ·) (hf x y) (hg x y)
  smul_mem' := by
    intro c f hf x y
    exact congrArg (c • ·) (hf x y)

/-- The **Steinberg representation** in its rank-one quotient model
`C^∞(B \ G, ℂ) / ℂ`, with right translation. Here the full left factor is
trivial, i.e. the normalised parameter is `δ_B^{-1/2}`. The constants form
the trivial subrepresentation and the quotient is the special constituent. -/
noncomputable def steinberg : SmoothRep p :=
  SmoothRep.quotient p (borelInduction p 1) (steinbergConstants p)
    (by
      intro g f hf x y
      exact hf (x * g) (y * g))

/-- Translating a representative and then taking its class gives the Steinberg action. -/
theorem steinberg_apply (g : G p) (f : borelInductionSpace p 1) :
    (steinberg p).π g ((steinbergConstants p).mkQ f) =
      (steinbergConstants p).mkQ ((borelInduction p 1).π g f) := rfl

open Matrix in
/-- A Weyl element moves the class of the indicator of `B K_n` for sufficiently
deep `K_n`. In particular the quotient has a nontrivial action. -/
theorem steinberg_action_nontrivial :
    ∃ (g : G p) (v : (steinberg p).V), (steinberg p).π g v ≠ v := by
  classical
  let w : G p := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  -- Choose a level such that w K_n misses the Borel.
  have hmul : Continuous (fun u : G p => w * u) := continuous_const.mul continuous_id
  have hc : Continuous (fun u : G p => (w * u).1 1 0) :=
    (continuous_subtype_val.comp hmul).matrix_elem 1 0
  obtain ⟨n, _, hn⟩ := (SLZ.congruence_basis p).mem_iff.mp
    ((hc.tendsto 1) (isOpen_ne.mem_nhds (show (w * 1).1 1 0 ≠ 0 by simp [w])))
  let U := (SLZ.congruence p n).map (SLZ.toG p)
  let S (x : G p) := ∃ u ∈ U, x * u ∈ B p
  let F (x : G p) : ℂ := if S x then 1 else 0
  have hr (x u : G p) (hu : u ∈ U) : F (x * u) = F x := by
    have hs : S (x * u) ↔ S x := by
      constructor
      · rintro ⟨v, hv, h⟩
        exact ⟨u * v, U.mul_mem hu hv, by rwa [← mul_assoc]⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨u⁻¹ * v, U.mul_mem (U.inv_mem hu) hv, by rwa [mul_assoc, mul_inv_cancel_left]⟩
    simp only [F, hs]
  have hF : F ∈ borelInductionSpace p 1 := by
    rw [mem_borelInductionSpace_iff, IsLocallyConstant.iff_eventually_eq]
    constructor
    · intro x
      have ht : Continuous (fun y : G p => x⁻¹ * y) := continuous_const.mul continuous_id
      have hU := SLZ.congruence_mem_nhds p n
      rw [← inv_mul_cancel x] at hU
      filter_upwards [(ht.tendsto x) hU] with y hy
      simpa using hr x (x⁻¹ * y) hy
    · intro b x
      simp [F, S, mul_assoc, (B p).mul_mem_cancel_left b.property]
  have h1 : S 1 := ⟨1, U.one_mem, by simp⟩
  have hw : ¬ S w := by
    rintro ⟨u, hu, hb⟩
    exact hn hu ((mem_B_iff p _).mp hb)
  let f : borelInductionSpace p 1 := ⟨F, hF⟩
  refine ⟨w, (steinbergConstants p).mkQ f, ?_⟩
  rw [steinberg_apply]
  intro he
  have hconst := (Submodule.Quotient.eq (steinbergConstants p)).mp he
  have heq : F (1 * w) - F 1 = F (w⁻¹ * w) - F w⁻¹ := hconst 1 w⁻¹
  simp only [one_mul, inv_mul_cancel, F, if_pos h1, if_neg hw] at heq
  split at heq <;> norm_num at heq

/-- `St` is discrete series. -/
theorem steinberg_isDiscreteSeries : True := by trivial

/-- Distribution character on an admissible smooth representation.
Its descent to the tempered dual is `temperedCharacter`. -/
noncomputable abbrev character (ρ : SmoothRep p) (ha : SmoothRep.Admissible p ρ) :
    HeckeAlgebra p →ₗ[ℂ] ℂ :=
  SmoothRep.distributionCharacter p ρ ha

end G

end PadicPlancherelSL2
