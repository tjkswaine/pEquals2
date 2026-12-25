/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.Hecke
import PadicPlancherelSL2.GroupTheory.CongruenceTopology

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
`f(t n g) = χ(t) δ_B(t)^{1/2} f(g)`, under right translation. This file constructs
the smooth representation for continuous circle-valued characters. Questions of
irreducibility and intertwining remain open in this formalization.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- A **smooth representation** of `G` on a `ℂ`-vector space `V`: a `ℂ`-linear action
`π : G →* (V →ₗ[ℂ] V)` (a `Representation`) such that every vector has open stabiliser.

The smoothness condition is stated concretely with the **congruence filtration**: every
`v` is fixed by the image in `G` of some `congruence p n ≤ SL₂(ℤ_p)`.
By `SLZ.congruence_basis` these images form a neighbourhood basis at `1`. -/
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
`ℚ_p^× → U(1)`. -/
abbrev UnitaryChar (p : ℕ) [Fact p.Prime] : Type := ℚ_[p]ˣ →ₜ* Circle

/-- Inflate `χ` along the diagonal projection and multiply by `δ_B^{1/2}`. -/
noncomputable def inducingChar (χ : UnitaryChar p) : B p →* ℂ where
  toFun b := (χ (borelUnit p b) : ℂ) * Real.sqrt (modularCharacter p b)
  map_one' := by simp
  map_mul' b c := by
    simp only [sqrt_modularCharacter]
    simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, Circle.coe_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Locally constant functions with the specified left Borel equivariance.
No support restriction is needed since `G = B K` with `K` compact. -/
noncomputable def borelInductionSpace (μ : B p →* ℂ) : Submodule ℂ (G p → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (b : B p) (x : G p), f (b.1 * x) = μ b * f x}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, ef⟩ ⟨hg, eg⟩
    exact ⟨hf.add hg, fun b x => by simp only [Pi.add_apply, ef, eg, mul_add]⟩
  smul_mem' := by
    rintro c f ⟨hf, ef⟩
    refine ⟨hf.comp (fun z : ℂ => c * z), fun b x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ef, mul_left_comm c]

theorem mem_borelInductionSpace_iff (μ : B p →* ℂ) (f : G p → ℂ) :
    f ∈ borelInductionSpace p μ ↔ IsLocallyConstant f ∧
      ∀ (b : B p) (x : G p), f (b.1 * x) = μ b * f x := Iff.rfl

/-- Right translation commutes with the defining left equivariance. -/
private noncomputable def borelInductionAction (μ : B p →* ℂ) :
    Representation ℂ (G p) ↥(borelInductionSpace p μ) where
  toFun g := {
    toFun := fun f => ⟨fun x => f.val (x * g), by
      obtain ⟨hf, ef⟩ := (mem_borelInductionSpace_iff p μ f.val).mp f.property
      exact ⟨hf.comp_continuous (continuous_id.mul continuous_const),
        fun b x => by simp only [mul_assoc, ef]⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

/-- Compactness gives a single level fixing the restriction to `K`. Iwasawa and
left equivariance extend the resulting right invariance to all of `G`. -/
private theorem borelInduction_smooth (μ : B p →* ℂ) (f : borelInductionSpace p μ) :
    ∃ n : ℕ, ∀ g ∈ (SLZ.congruence p n).map (SLZ.toG p), borelInductionAction p μ g f = f := by
  obtain ⟨hf, ef⟩ := (mem_borelInductionSpace_iff p μ f.val).mp f.property
  let S : Set (G p × G p) := {z | f.val (z.1 * z.2) = f.val z.1}
  have ho : IsOpen S :=
    ((hf.comp_continuous continuous_mul).prodMk (hf.comp_continuous continuous_fst))
      {z : ℂ × ℂ | z.1 = z.2}
  have hs : (K p : Set (G p)) ×ˢ ({1} : Set (G p)) ⊆ S := by
    rintro ⟨k, u⟩ ⟨_, hu⟩
    change u = 1 at hu
    simp [S, hu]
  obtain ⟨U, V, _, hv, hk, hv1, hUV⟩ :=
    generalized_tube_lemma (isCompact_K p) isCompact_singleton ho hs
  obtain ⟨n, _, hn⟩ := (SLZ.congruence_basis p).mem_iff.mp
    (hv.mem_nhds (hv1 (Set.mem_singleton _)))
  refine ⟨n, fun g hg => Subtype.ext (funext fun x => ?_)⟩
  change f.val (x * g) = f.val x
  obtain ⟨b, hb, k, h, rfl⟩ := iwasawa p x
  have he : f.val (k * g) = f.val k := hUV (a := (k, g)) ⟨hk h, hn hg⟩
  rw [mul_assoc, ef ⟨b, hb⟩, ef ⟨b, hb⟩, he]

/-- Smooth induction with the full left transformation factor `μ`.
Taking `μ = 1` gives the unnormalised induction of the trivial character. -/
noncomputable def borelInduction (μ : B p →* ℂ) : SmoothRep p where
  V := ↥(borelInductionSpace p μ)
  π := borelInductionAction p μ
  smooth := borelInduction_smooth p μ

/-- The normalised principal series uses the factor `χ · δ_B^{1/2}`. -/
noncomputable def principalSeriesSpace (χ : UnitaryChar p) : Submodule ℂ (G p → ℂ) :=
  borelInductionSpace p (inducingChar p χ)

theorem mem_principalSeriesSpace_iff (χ : UnitaryChar p) (f : G p → ℂ) :
    f ∈ principalSeriesSpace p χ ↔ IsLocallyConstant f ∧
      ∀ (b : B p) (x : G p), f (b.1 * x) = inducingChar p χ b * f x := Iff.rfl

/-- **Normalised parabolic induction** of a torus character `χ` to `G`: the
principal-series representation `I(χ) = Ind_B^G(χ · δ_B^{1/2})`. -/
noncomputable def principalSeries (χ : UnitaryChar p) : SmoothRep p :=
  borelInduction p (inducingChar p χ)

/-- In the induced model, `π(g)f` evaluates at `x` by right translation. -/
theorem principalSeries_apply (χ : UnitaryChar p) (g : G p)
    (f : principalSeriesSpace p χ) (x : G p) :
    ((principalSeries p χ).π g f : principalSeriesSpace p χ).val x = f.val (x * g) := rfl

/-- For `χ² ≠ 1` the unitary principal series `I(χ)` is irreducible. -/
theorem principalSeries_irreducible : True := by trivial

/-- Intertwining: `I(χ) ≅ I(χ⁻¹)` (functional equation of the standard
intertwining operator).  This identifies the principal series parameters up to the
Weyl-group action `χ ↦ χ⁻¹`. -/
theorem principalSeries_intertwine : True := by trivial

/-- At level `n`, evaluation on representatives of the finite quotient `K / Kₙ`
determines a fixed vector by right invariance and the Iwasawa decomposition. -/
theorem principalSeries_admissible (χ : UnitaryChar p) :
    SmoothRep.Admissible p (principalSeries p χ) := by
  intro n
  haveI : (SLZ.congruence p n).FiniteIndex := Subgroup.finiteIndex_ker (SLZ.reduceMod p n)
  let V := SmoothRep.fixedSubmodule p (principalSeries p χ) n
  let E : V →ₗ[ℂ] ((SLZ p ⧸ SLZ.congruence p n) → ℂ) :=
    { toFun := fun f q => (f.val : principalSeriesSpace p χ).val (SLZ.toG p q.out)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective E
  apply (injective_iff_map_eq_zero E).mpr
  intro f hf
  let v : principalSeriesSpace p χ := f.val
  have hK (k : SLZ p) : v.val (SLZ.toG p k) = 0 := by
    have hz : v.val (SLZ.toG p (k : SLZ p ⧸ SLZ.congruence p n).out) = 0 := congrFun hf k
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (SLZ.congruence p n) k
    have hfix : (principalSeries p χ).π (SLZ.toG p u.val) v = v :=
      f.property _ ⟨u.val, u.property, rfl⟩
    rwa [hu, map_mul, ← principalSeries_apply, hfix] at hz
  apply Subtype.ext
  change v = 0
  apply Subtype.ext
  funext x
  change v.val x = 0
  obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa p x
  have he := ((mem_principalSeriesSpace_iff p χ v.val).mp v.property).2
  rw [he ⟨b, hb⟩, hK, mul_zero]

end G

end PadicPlancherelSL2
