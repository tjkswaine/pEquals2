/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.FiniteLevelSeparation

/-!
# Smooth representation equivalences and the tower of Hecke modules

Restriction to congruence fixed spaces remembers the entire equivalence.
Compatibility means commutation with the inclusions of fixed spaces.
The inverse in `heckeModuleDictionary` uses translated averaging idempotents
to recover the group action.

For irreducibles, `exists_equiv_of_fixedHeckeEquiv` extends a given isomorphism
at a single nonzero level by comparing the averages of all group translates.
The same compressed translates prove `fixedSpaceSimplicity`, giving character
separation for irreducible admissible representations in `distributionCharacter_eq_iff`.
-/

noncomputable section

namespace PadicPlancherelSL2.G.SmoothRep

open MeasureTheory

variable (p : ℕ) [Fact p.Prime] (ρ σ : SmoothRep p)

/-- Restriction of an intertwining equivalence, with linearity over the corner. -/
def fixedHeckeEquiv (e : ρ.π.Equiv σ.π) (n : ℕ) :
    fixedSubmodule p ρ n ≃ₗ[Hn p n] fixedSubmodule p σ n where
  toEquiv := (fixedEquiv p ρ σ e n).toEquiv
  map_add' := map_add (fixedEquiv p ρ σ e n)
  map_smul' a v := Subtype.ext (heckeAction_equiv p ρ σ e a.val v.val)

@[simp] theorem fixedHeckeEquiv_apply (e : ρ.π.Equiv σ.π) (n : ℕ)
    (v : fixedSubmodule p ρ n) :
    (fixedHeckeEquiv p ρ σ e n v).val = e.toLinearEquiv v.val := rfl

@[simp] theorem fixedHeckeEquiv_refl (n : ℕ) :
    fixedHeckeEquiv p ρ ρ (.refl ρ.π) n = LinearEquiv.refl _ _ := by
  exact LinearEquiv.ext fun _ => Subtype.ext rfl

theorem fixedHeckeEquiv_trans (τ : SmoothRep p) (e : ρ.π.Equiv σ.π) (d : σ.π.Equiv τ.π)
    (n : ℕ) : fixedHeckeEquiv p ρ τ (e.trans d) n =
      (fixedHeckeEquiv p ρ σ e n).trans (fixedHeckeEquiv p σ τ d n) := by
  exact LinearEquiv.ext fun _ => Subtype.ext rfl

/-- A family of corner isomorphisms commuting with the fixed-space inclusions. -/
@[ext] structure CompatibleFixedEquivs where
  atLevel (n : ℕ) : fixedSubmodule p ρ n ≃ₗ[Hn p n] fixedSubmodule p σ n
  compatible {m n : ℕ} (h : m ≤ n) (v : fixedSubmodule p ρ m) :
    atLevel n (Submodule.inclusion (fixed_mono p ρ h) v) =
      Submodule.inclusion (fixed_mono p σ h) (atLevel m v)

/-- Restriction at all levels. -/
def restrictEquiv (e : ρ.π.Equiv σ.π) : CompatibleFixedEquivs p ρ σ where
  atLevel := fixedHeckeEquiv p ρ σ e
  compatible _ _ := Subtype.ext rfl

namespace CompatibleFixedEquivs

variable {p ρ σ} (E : CompatibleFixedEquivs p ρ σ)

private def assemble (v : ρ.V) : σ.V :=
  (E.atLevel (ρ.smooth v).choose ⟨v, (ρ.smooth v).choose_spec⟩).val

private theorem assemble_eq {n : ℕ} {v : ρ.V} (hv : v ∈ fixedSubmodule p ρ n) :
    E.assemble v = (E.atLevel n ⟨v, hv⟩).val := by
  let m := (ρ.smooth v).choose
  let w : fixedSubmodule p ρ m := ⟨v, (ρ.smooth v).choose_spec⟩
  exact (congrArg Subtype.val (E.compatible (le_max_left m n) w)).symm.trans
    (congrArg Subtype.val (E.compatible (le_max_right m n) ⟨v, hv⟩))

private def assembledMap : ρ.V →ₗ[ℂ] σ.V where
  toFun := E.assemble
  map_add' v w := by
    obtain ⟨m, hv⟩ := ρ.smooth v
    obtain ⟨n, hw⟩ := ρ.smooth w
    have hv' := fixed_mono p ρ (le_max_left m n) hv
    have hw' := fixed_mono p ρ (le_max_right m n) hw
    rw [E.assemble_eq (Submodule.add_mem _ hv' hw'), E.assemble_eq hv', E.assemble_eq hw']
    exact congrArg Subtype.val (map_add (E.atLevel (max m n)) ⟨v, hv'⟩ ⟨w, hw'⟩)
  map_smul' c v := by
    obtain ⟨n, hv⟩ := ρ.smooth v
    change v ∈ fixedSubmodule p ρ n at hv
    rw [E.assemble_eq (Submodule.smul_mem _ c hv), E.assemble_eq hv]
    exact congrArg Subtype.val (map_smul ((E.atLevel n).restrictScalars ℂ) c ⟨v, hv⟩)

/-- Extend the compatible maps by smoothness. Bijectivity can be tested levelwise. -/
def toLinearEquiv : ρ.V ≃ₗ[ℂ] σ.V := by
  refine LinearEquiv.ofBijective E.assembledMap ⟨?_, ?_⟩
  · intro v w h
    obtain ⟨m, hv⟩ := ρ.smooth v
    obtain ⟨n, hw⟩ := ρ.smooth w
    change E.assemble v = E.assemble w at h
    rw [E.assemble_eq (fixed_mono p ρ (le_max_left m n) hv),
      E.assemble_eq (fixed_mono p ρ (le_max_right m n) hw)] at h
    exact congrArg Subtype.val ((E.atLevel (max m n)).injective (Subtype.ext h))
  · intro w
    obtain ⟨n, hw⟩ := σ.smooth w
    obtain ⟨v, hv⟩ := (E.atLevel n).surjective ⟨w, hw⟩
    exact ⟨v.val, (E.assemble_eq v.property).trans (congrArg Subtype.val hv)⟩

theorem toLinearEquiv_apply {n : ℕ} (v : fixedSubmodule p ρ n) :
    E.toLinearEquiv v.val = (E.atLevel n v).val :=
  E.assemble_eq v.property

/-- Every test belongs to a corner deep enough to contain the input vector too. -/
theorem map_heckeAction (f : HeckeAlgebra p) (v : ρ.V) :
    E.toLinearEquiv (heckeAction p ρ f v) = heckeAction p σ f (E.toLinearEquiv v) := by
  obtain ⟨m, hv⟩ := ρ.smooth v
  obtain ⟨n, hf, hn⟩ := ((eventually_levelUnit p f).and (Filter.eventually_ge_atTop m)).exists
  let a : Hn p n := ⟨f, hf⟩
  let w : fixedSubmodule p ρ n := ⟨v, fixed_mono p ρ hn hv⟩
  change E.toLinearEquiv (a • w).val = heckeAction p σ f (E.toLinearEquiv w.val)
  rw [E.toLinearEquiv_apply, E.toLinearEquiv_apply, map_smul]
  rfl

end CompatibleFixedEquivs

/-- Left translation of a compactly supported locally constant test function. -/
def leftTranslateTest (g : G p) (f : HeckeAlgebra p) : HeckeAlgebra p :=
  ⟨fun x => f.val (g⁻¹ * x),
    (f.locallyConstant p).comp_continuous (Homeomorph.mulLeft g⁻¹).continuous,
    (f.compactSupport p).comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

/-- Translating the test function acts by the group element on the output. -/
theorem heckeAction_leftTranslateTest (g : G p) (f : HeckeAlgebra p) (v : ρ.V) :
    heckeAction p ρ (leftTranslateTest p g f) v = ρ.π g (heckeAction p ρ f v) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  change _ = (l.comp (ρ.π g)) (heckeAction p ρ f v)
  rw [heckeAction_pair, heckeAction_pair, ← integral_mul_left_eq_self
    (fun x => (leftTranslateTest p g f).val x * l (ρ.π x v)) g]
  simp only [leftTranslateTest, inv_mul_cancel_left, map_mul, Module.End.mul_apply,
    LinearMap.comp_apply]

/-- A translated averaging idempotent realizes the group action on a fixed vector. -/
theorem heckeAction_leftTranslateTest_levelUnit (g : G p) (n : ℕ) (v : ρ.V)
    (hv : v ∈ fixedSubmodule p ρ n) :
    heckeAction p ρ (leftTranslateTest p g (levelUnit p n)) v = ρ.π g v := by
  rw [heckeAction_leftTranslateTest, heckeAction_levelUnit_fixed p ρ n v hv]

/-- On smooth representations, commuting with every integrated operator suffices
for intertwining the group actions. -/
theorem intertwines_of_map_heckeAction (T : ρ.V →ₗ[ℂ] σ.V)
    (h : ∀ f v, T (heckeAction p ρ f v) = heckeAction p σ f (T v))
    (g : G p) (v : ρ.V) : T (ρ.π g v) = σ.π g (T v) := by
  obtain ⟨n, hv⟩ := ρ.smooth v
  rw [← heckeAction_leftTranslateTest_levelUnit p ρ g n v hv, h,
    heckeAction_leftTranslateTest, ← h, heckeAction_levelUnit_fixed p ρ n v hv]

namespace CompatibleFixedEquivs

variable {p ρ σ} (E : CompatibleFixedEquivs p ρ σ)

/-- Recovery of a representation equivalence from compatible corner isomorphisms. -/
def toRepEquiv : ρ.π.Equiv σ.π :=
  Representation.Equiv.mk E.toLinearEquiv fun g =>
    LinearMap.ext (intertwines_of_map_heckeAction p ρ σ E.toLinearEquiv.toLinearMap
      E.map_heckeAction g)

@[simp] theorem toRepEquiv_apply {n : ℕ} (v : fixedSubmodule p ρ n) :
    E.toRepEquiv v.val = (E.atLevel n v).val :=
  E.toLinearEquiv_apply v

@[simp] theorem restrict_toRepEquiv : restrictEquiv p ρ σ E.toRepEquiv = E := by
  apply CompatibleFixedEquivs.ext
  funext n
  exact LinearEquiv.ext fun v => Subtype.ext (E.toRepEquiv_apply v)

end CompatibleFixedEquivs

@[simp] theorem toRepEquiv_restrict (e : ρ.π.Equiv σ.π) :
    (restrictEquiv p ρ σ e).toRepEquiv = e := by
  apply Representation.Equiv.ext
  funext v
  obtain ⟨n, hv⟩ := ρ.smooth v
  exact (restrictEquiv p ρ σ e).toRepEquiv_apply (n := n) ⟨v, hv⟩

/-- Restriction and recovery are mutually inverse for arbitrary smooth representations. -/
def heckeModuleDictionary : (ρ.π.Equiv σ.π) ≃ CompatibleFixedEquivs p ρ σ where
  toFun := restrictEquiv p ρ σ
  invFun := CompatibleFixedEquivs.toRepEquiv
  left_inv := toRepEquiv_restrict p ρ σ
  right_inv := CompatibleFixedEquivs.restrict_toRepEquiv

section Orbit

/- For irreducibles one nonzero level suffices. Compare the functions
   g ↦ A (π(g)v) and g ↦ B (σ(g)w). A common nonzero function forces
   their images to coincide, and a nonzero observation detects every orbit. -/

variable [Representation.IsIrreducible ρ.π] [Representation.IsIrreducible σ.π]
variable {U : Type} [AddCommGroup U] [Module ℂ U]

private theorem extend_orbit (A : ρ.V →ₗ[ℂ] U) (B : σ.V →ₗ[ℂ] U)
    (v₀ : ρ.V) (w₀ : σ.V) (hv : v₀ ≠ 0) (hw : B w₀ ≠ 0)
    (h₀ : ∀ g, A (ρ.π g v₀) = B (σ.π g w₀)) :
    ∃ e : ρ.π.Equiv σ.π, ∀ v w, (∀ g, A (ρ.π g v) = B (σ.π g w)) → e v = w := by
  let F : ρ.V →ₗ[ℂ] (G p → U) := LinearMap.pi fun g => A.comp (ρ.π g)
  let L : σ.V →ₗ[ℂ] (G p → U) := LinearMap.pi fun g => B.comp (σ.π g)
  have shift (v : ρ.V) (w : σ.V) (h : L w = F v) (x : G p) :
      L (σ.π x w) = F (ρ.π x v) := by
    funext g
    have hg : B (σ.π (g * x) w) = A (ρ.π (g * x) v) := congrFun h (g * x)
    rw [map_mul, map_mul] at hg
    exact hg
  have inj : Function.Injective L := by
    let K : Subrepresentation σ.π := {
      toSubmodule := LinearMap.ker L
      apply_mem_toSubmodule := by
        intro x w hw'
        change L w = 0 at hw'
        change L (σ.π x w) = 0
        simpa only [map_zero] using shift 0 w (by rw [hw', map_zero]) x }
    apply LinearMap.ker_eq_bot.mp
    have hK : K = ⊥ := (eq_bot_or_eq_top K).resolve_right fun ht => by
      have h : w₀ ∈ K := ht.symm ▸ (show w₀ ∈ (⊤ : Subrepresentation σ.π) from trivial)
      have he : B (σ.π 1 w₀) = 0 := congrFun (show L w₀ = 0 from h) 1
      exact hw (by simpa using he)
    exact congrArg Subrepresentation.toSubmodule hK
  have total (v : ρ.V) : ∃ w, L w = F v := by
    let D : Subrepresentation ρ.π := {
      toSubmodule := (LinearMap.range L).comap F
      apply_mem_toSubmodule := by
        rintro x u ⟨w, h⟩
        exact ⟨σ.π x w, shift u w h x⟩ }
    have hD : D = ⊤ := (eq_bot_or_eq_top D).resolve_left fun hb => by
      have h : v₀ ∈ D := ⟨w₀, (funext h₀).symm⟩
      rw [hb] at h
      exact hv h
    change v ∈ D
    rw [hD]
    trivial
  choose T hT using total
  let f : ρ.π.IntertwiningMap σ.π := {
    toFun := T
    map_add' := fun v w => inj (by rw [hT, map_add, map_add, hT, hT])
    map_smul' := fun c v => inj (by simp only [hT, map_smul, RingHom.id_apply])
    isIntertwining' := fun x => LinearMap.ext fun v =>
      inj ((hT (ρ.π x v)).trans (shift v (T v) (hT v) x).symm) }
  have spec (v : ρ.V) (w : σ.V) (h : ∀ g, A (ρ.π g v) = B (σ.π g w)) : f v = w :=
    inj ((hT v).trans (funext h))
  have hf : f ≠ 0 := by
    intro he
    have h := spec v₀ w₀ h₀
    rw [he] at h
    change 0 = w₀ at h
    exact hw (by rw [← h, map_zero])
  exact ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf),
    spec⟩

end Orbit

private def levelProjection (n : ℕ) : ρ.V →ₗ[ℂ] fixedSubmodule p ρ n :=
  (heckeAction p ρ (levelUnit p n)).codRestrict _ (actsAt_Hn p n ρ 1)

private theorem levelProjection_fixed (n : ℕ) (v : fixedSubmodule p ρ n) :
    levelProjection p ρ n v.val = v :=
  Subtype.ext (heckeAction_levelUnit_fixed p ρ n v.val v.property)

private def compressedTranslate (n : ℕ) (g : G p) : Hn p n := by
  let u := levelUnit p n
  let f := leftTranslateTest p g u
  refine ⟨conv p u (conv p f u), ?_⟩
  have hu : conv p u u = u := (levelUnit_compat p (le_refl n)).1
  change conv p u (conv p u (conv p f u)) = conv p u (conv p f u) ∧
    conv p (conv p u (conv p f u)) u = conv p u (conv p f u)
  constructor
  · rw [← heckeAlgebra_assoc, hu]
  · rw [heckeAlgebra_assoc, heckeAlgebra_assoc, hu]

private theorem compressedTranslate_smul (n : ℕ) (g : G p) (v : fixedSubmodule p ρ n) :
    compressedTranslate p n g • v = levelProjection p ρ n (ρ.π g v.val) := by
  apply Subtype.ext
  change heckeAction p ρ (conv p (levelUnit p n)
    (conv p (leftTranslateTest p g (levelUnit p n)) (levelUnit p n))) v.val = _
  rw [heckeAction_conv, heckeAction_conv, Module.End.mul_apply, Module.End.mul_apply,
    heckeAction_levelUnit_fixed p ρ n v.val v.property,
    heckeAction_leftTranslateTest_levelUnit p ρ g n v.val v.property]
  rfl

section OneLevel

variable [Representation.IsIrreducible ρ.π] [Representation.IsIrreducible σ.π]

/-- For irreducibles, an isomorphism at one nonzero level extends to an equivalence
of representations inducing the given isomorphism. No compatibility choices are needed. -/
theorem exists_equiv_of_fixedHeckeEquiv (n : ℕ) [Nontrivial (fixedSubmodule p ρ n)]
    (E : fixedSubmodule p ρ n ≃ₗ[Hn p n] fixedSubmodule p σ n) :
    ∃ e : ρ.π.Equiv σ.π, fixedHeckeEquiv p ρ σ e n = E := by
  let A := (E.restrictScalars ℂ).toLinearMap.comp (levelProjection p ρ n)
  let B := levelProjection p σ n
  have h (v : fixedSubmodule p ρ n) (g : G p) :
      A (ρ.π g v.val) = B (σ.π g (E v).val) := by
    change E (levelProjection p ρ n (ρ.π g v.val)) = levelProjection p σ n _
    rw [← compressedTranslate_smul, ← compressedTranslate_smul, map_smul]
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedSubmodule p ρ n)
  have hv' : v.val ≠ 0 := fun he => hv (Subtype.ext he)
  have hw : B (E v).val ≠ 0 := by
    rw [show B (E v).val = E v from levelProjection_fixed p σ n (E v)]
    exact E.map_ne_zero_iff.mpr hv
  obtain ⟨e, he⟩ := extend_orbit p ρ σ A B v.val (E v).val hv' hw (h v)
  exact ⟨e, LinearEquiv.ext fun w => Subtype.ext (he _ _ (h w))⟩

/-- Character separation given simplicity at a single common level. -/
theorem nonempty_equiv_of_distributionCharacter_eq (n : ℕ)
    (ha : Admissible p ρ) (hb : Admissible p σ)
    [IsSimpleModule (Hn p n) (fixedSubmodule p ρ n)]
    [IsSimpleModule (Hn p n) (fixedSubmodule p σ n)]
    (h : distributionCharacter p ρ ha = distributionCharacter p σ hb) :
    Nonempty (ρ.π.Equiv σ.π) := by
  obtain ⟨E⟩ := nonempty_fixedLinearEquiv_of_distributionCharacter_eq p n ρ σ ha hb h
  letI := IsSimpleModule.nontrivial (Hn p n) (fixedSubmodule p ρ n)
  obtain ⟨e, _⟩ := exists_equiv_of_fixedHeckeEquiv p ρ σ n E
  exact ⟨e⟩

end OneLevel

/-- For an irreducible representation, each nonzero fixed space is simple over its corner. -/
def FixedSpaceSimplicity : Prop :=
  Representation.IsIrreducible ρ.π → ∀ n : ℕ, Nontrivial (fixedSubmodule p ρ n) →
    IsSimpleModule (Hn p n) (fixedSubmodule p ρ n)

/-- Averaging every translate of a vector in a corner submodule `M` lands back in
`M` by `compressedTranslate_smul`. The vectors with this property form a
subrepresentation, so if `M` is nonzero they exhaust the representation. -/
theorem fixedSpaceSimplicity : FixedSpaceSimplicity p ρ := by
  intro hirr n hn
  apply (isSimpleModule_iff _ _).mpr
  apply IsSimpleOrder.of_forall_eq_top
  intro M hM
  obtain ⟨v, hv, hv₀⟩ := M.ne_bot_iff.mp hM
  let N : Subrepresentation ρ.π := {
    toSubmodule := {
      carrier := {w | ∀ g, levelProjection p ρ n (ρ.π g w) ∈ M}
      zero_mem' := fun g => by simp
      add_mem' := fun hx hy g => by
        rw [map_add, map_add]
        exact M.add_mem (hx g) (hy g)
      smul_mem' := fun c _ hx g => by
        rw [map_smul, map_smul]
        exact M.smul_of_tower_mem c (hx g) }
    apply_mem_toSubmodule := by
      intro x w hw g
      simpa only [map_mul, Module.End.mul_apply] using hw (g * x) }
  have hvN : v.val ∈ N := by
    intro g
    rw [← compressedTranslate_smul]
    exact M.smul_mem _ hv
  have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun hb => by
    rw [hb] at hvN
    exact hv₀ (Subtype.ext hvN)
  apply Submodule.eq_top_iff'.mpr
  intro w
  have hw : w.val ∈ N := by rw [hN]; trivial
  simpa only [map_one, Module.End.one_apply, levelProjection_fixed] using hw 1

variable [Representation.IsIrreducible ρ.π] [Representation.IsIrreducible σ.π]

/-- An irreducible smooth representation has nonzero fixed vectors at all deep levels. -/
theorem eventually_nontrivial_fixedSubmodule :
    ∀ᶠ n in Filter.atTop, Nontrivial (fixedSubmodule p ρ n) := by
  letI : Nontrivial ρ.V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G p)) ρ.π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.V)
  obtain ⟨m, hm⟩ := ρ.smooth v
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact ⟨⟨⟨v, fixed_mono p ρ hn hm⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩

/-- Character separation from fixed-space simplicity at a sufficiently deep common level. -/
theorem distributionCharacter_eq_iff_of_fixedSpaceSimplicity
    (ha : Admissible p ρ) (hb : Admissible p σ)
    (hρ : FixedSpaceSimplicity p ρ) (hσ : FixedSpaceSimplicity p σ) :
    distributionCharacter p ρ ha = distributionCharacter p σ hb ↔
      Nonempty (ρ.π.Equiv σ.π) := by
  constructor
  · intro h
    obtain ⟨n, hn, hn'⟩ := ((eventually_nontrivial_fixedSubmodule p ρ).and
      (eventually_nontrivial_fixedSubmodule p σ)).exists
    letI := hρ inferInstance n hn
    letI := hσ inferInstance n hn'
    exact nonempty_equiv_of_distributionCharacter_eq p ρ σ n ha hb h
  · rintro ⟨e⟩
    exact distributionCharacter_equiv p ρ σ e ha hb

/-- Distribution characters classify irreducible admissible smooth representations
up to equivalence. -/
theorem distributionCharacter_eq_iff (ha : Admissible p ρ) (hb : Admissible p σ) :
    distributionCharacter p ρ ha = distributionCharacter p σ hb ↔
      Nonempty (ρ.π.Equiv σ.π) :=
  distributionCharacter_eq_iff_of_fixedSpaceSimplicity p ρ σ ha hb
    (fixedSpaceSimplicity p ρ) (fixedSpaceSimplicity p σ)

end PadicPlancherelSL2.G.SmoothRep
