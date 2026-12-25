/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompactInduction
import Mathlib.RepresentationTheory.Irreducible

/-!
# Intertwining and irreducibility of character compact induction

A function transforming on the right by a second character is supported on
intertwining double cosets. A nonzero invariant subspace contains a nonzero
right eigenvector by finite averaging. When the self-intertwining set is
contained in the inducing subgroup, that vector generates the induction.
-/

namespace PadicPlancherelSL2.SLZ

variable {p : ℕ} [Fact p.Prime]

/-- An element g intertwines χ₁ and χ₂ if the characters agree over
J₁ ∩ gJ₂g⁻¹, transported along g. -/
def Intertwines {J₁ J₂ : Subgroup (SLZ p)} (χ₁ : J₁ →* ℂˣ) (χ₂ : J₂ →* ℂˣ)
    (g : G p) : Prop :=
  ∀ a : J₁, ∀ b : J₂, toG p a.val * g = g * toG p b.val → χ₁ a = χ₂ b

/-- A smooth complex character of an open subgroup of the maximal compact. -/
structure SmoothCharacter (p : ℕ) [Fact p.Prime] where
  J : Subgroup (SLZ p)
  χ : J →* ℂˣ
  level : ℕ
  le : congruence p level ≤ J
  trivial : ∀ k : congruence p level, χ (Subgroup.inclusion le k) = 1

namespace SmoothCharacter

variable (D : SmoothCharacter p)

noncomputable abbrev data : IndData p D.J :=
  IndData.ofCharacter p D.J D.χ D.le D.trivial

noncomputable abbrev V := ↥(indModule p D.J D.data)

noncomputable abbrev ρ : Representation ℂ (G p) D.V :=
  (compactInduction p D.J D.data).π

/-- Evaluation in the function model. -/
noncomputable def ev (x : G p) : D.V →ₗ[ℂ] ℂ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext {f h : D.V} (he : ∀ x, D.ev x f = D.ev x h) : f = h :=
  Subtype.ext (funext he)

@[simp] theorem ev_act (g x : G p) (f : D.V) : D.ev x (D.ρ g f) = D.ev (x * g) f := rfl

theorem ev_left (a : D.J) (x : G p) (f : D.V) :
    D.ev (toG p a.val * x) f = (D.χ a : ℂ) * D.ev x f :=
  f.property.1 a x

/-- The vector supported on J taking value one at the identity. -/
noncomputable def single : D.V := indSingle p D.J D.data (1 : ℂ)

@[simp] theorem ev_single_one : D.ev 1 D.single = 1 :=
  indSingle_one p D.J D.data (1 : ℂ)

theorem ev_single_zero {x : G p} (hx : x ∉ D.J.map (toG p)) : D.ev x D.single = 0 :=
  indSingle_of_notMem p D.J D.data (1 : ℂ) hx

theorem single_ne_zero : D.single ≠ 0 := by
  intro h
  have he := D.ev_single_one
  rw [h, map_zero] at he
  exact zero_ne_one he

theorem act_single (a : D.J) :
    D.ρ (toG p a.val) D.single = (D.χ a : ℂ) • D.single := by
  exact (compactInduction_indSingle p D.J D.data a (1 : ℂ)).trans
    (map_smul (indSingle p D.J D.data) (D.χ a : ℂ) (1 : ℂ))

/-- A nonzero value of a right eigenfunction can only occur on an
intertwining double coset. -/
theorem intertwines_of_ev_ne_zero {E : SmoothCharacter p} {f : D.V}
    (hf : ∀ b : E.J, D.ρ (toG p b.val) f = (E.χ b : ℂ) • f)
    {g : G p} (hg : D.ev g f ≠ 0) : Intertwines D.χ E.χ g := by
  intro a b hab
  apply Units.ext
  apply mul_right_cancel₀ hg
  rw [← ev_left, hab, ← ev_act, hf, map_smul, smul_eq_mul]

theorem eq_smul_single {f : D.V} (hf : ∀ x, D.ev x f ≠ 0 → x ∈ D.J.map (toG p)) :
    f = D.ev 1 f • D.single := by
  apply D.ext
  intro x
  rw [map_smul, smul_eq_mul]
  by_cases hx : x ∈ D.J.map (toG p)
  · obtain ⟨a, ha, rfl⟩ := hx
    have h (v : D.V) : D.ev (toG p a) v = (D.χ ⟨a, ha⟩ : ℂ) * D.ev 1 v := by
      simpa using D.ev_left ⟨a, ha⟩ 1 v
    rw [h, h, ev_single_one, mul_one, mul_comm]
  · rw [D.ev_single_zero hx, mul_zero]
    exact by_contra fun hn => hx (hf x hn)

/-- The distinguished vector generates compact induction. Remove one
coset at a time from a finite cover of the support. -/
theorem eq_top_of_single_mem (W : Subrepresentation D.ρ)
    (hw : D.single ∈ W.toSubmodule) : W = ⊤ := by
  apply top_unique
  intro f htop
  clear htop
  change f ∈ W.toSubmodule
  obtain ⟨s, hs, hcov⟩ := f.property.2
  change ∀ x, D.ev x f ≠ 0 → ∃ a ∈ s, ∃ j : D.J, toG p j.val * a = x at hcov
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty =>
    have he : f = 0 := by
      apply D.ext
      intro x
      rw [map_zero]
      by_contra hn
      obtain ⟨a, ha, _⟩ := hcov x hn
      exact ha
    exact he ▸ W.toSubmodule.zero_mem
  | @insert a s _ _ ih =>
    let v := D.ev a f • D.ρ a⁻¹ D.single
    have hv : v ∈ W.toSubmodule :=
      W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hw)
    have hva : D.ev a (f - v) = 0 := by
      simp [v, smul_eq_mul]
    have ht : f - v ∈ W.toSubmodule := by
      apply ih
      intro x hx
      have hout : x * a⁻¹ ∉ D.J.map (toG p) := by
        rintro ⟨j, hj, he⟩
        have h : toG p j * a = x := by rw [he, inv_mul_cancel_right]
        apply hx
        rw [← h]
        exact (D.ev_left ⟨j, hj⟩ a _).trans (by rw [hva, mul_zero])
      have hz : D.ev x v = 0 := by simp [v, D.ev_single_zero hout]
      rw [map_sub, hz, sub_zero] at hx
      obtain ⟨b, hb, j, hj⟩ := hcov x hx
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact (hout ⟨j.val, j.property, by rw [← hj, mul_inv_cancel_right]⟩).elim
      · exact ⟨b, hb, j, hj⟩
    simpa using W.toSubmodule.add_mem ht hv

/-- Translate, correcting by the inverse character. The evaluation at 1
is unchanged, so averaging these vectors preserves a nonzero value. -/
private noncomputable def twist (a : D.J) : D.V →ₗ[ℂ] D.V :=
  ((D.χ a : ℂ)⁻¹) • D.ρ (toG p a.val)

private theorem twist_mul (a b : D.J) (f : D.V) :
    D.twist (a * b) f = D.twist a (D.twist b f) := by
  simp only [twist, Subgroup.coe_mul, map_mul, Units.val_mul, _root_.mul_inv_rev,
    LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]

private theorem ev_twist (a : D.J) (f : D.V) : D.ev 1 (D.twist a f) = D.ev 1 f := by
  have h : D.ev (toG p a.val) f = (D.χ a : ℂ) * D.ev 1 f := by simpa using D.ev_left a 1 f
  simp [twist, h, smul_eq_mul]

/-- Smoothness gives a finite group through which the twisted orbit map factors. -/
private theorem finite_twist (f : D.V) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : D.J →* Q),
      Function.Surjective q ∧ ∀ a b, q a = q b → D.twist a f = D.twist b f := by
  obtain ⟨n, hn⟩ := indModule_smooth p D.J D.data f f.property
  let r := (reduceMod p (n + D.level)).restrict D.J
  refine ⟨r.range, inferInstance, inferInstance, r.rangeRestrict,
    r.rangeRestrict_surjective, ?_⟩
  intro a b hab
  have h : (a⁻¹ * b).val ∈ congruence p (n + D.level) := by
    change r (a⁻¹ * b) = 1
    rw [map_mul, map_inv, show r a = r b from congrArg Subtype.val hab, inv_mul_cancel]
  have hχ : D.χ (a⁻¹ * b) = 1 :=
    D.trivial ⟨_, congruence_antitone p (Nat.le_add_left _ _) h⟩
  have hr : D.ρ (toG p (a⁻¹ * b).val) f = f := by
    apply D.ext
    exact hn _ ⟨_, congruence_antitone p (Nat.le_add_right _ _) h, rfl⟩
  have ht : D.twist (a⁻¹ * b) f = f := by
    rw [twist, LinearMap.smul_apply, hr, hχ]
    simp
  calc
    D.twist a f = D.twist a (D.twist (a⁻¹ * b) f) := by rw [ht]
    _ = D.twist b f := by rw [← twist_mul, mul_inv_cancel_left]

/-- Finite averaging in an invariant subspace gives a right eigenvector. -/
theorem exists_eigenvector (W : Subrepresentation D.ρ) (f : D.V)
    (hf : f ∈ W.toSubmodule) (h1 : D.ev 1 f ≠ 0) :
    ∃ v ∈ W.toSubmodule, D.ev 1 v ≠ 0 ∧
      ∀ a : D.J, D.ρ (toG p a.val) v = (D.χ a : ℂ) • v := by
  classical
  obtain ⟨Q, instG, instF, q, hq, hfac⟩ := D.finite_twist f
  letI := Fintype.ofFinite Q
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let F (b : Q) := D.twist (s b) f
  let v := ∑ b : Q, F b
  refine ⟨v, ?_, ?_, ?_⟩
  · exact W.toSubmodule.sum_mem fun b _ =>
      W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hf)
  · have he : D.ev 1 v = (Fintype.card Q : ℂ) * D.ev 1 f := by
      simp [v, F, map_sum, ev_twist, nsmul_eq_mul]
    rw [he]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) h1
  · intro a
    have hmul (b : Q) : D.twist a (F b) = F (q a * b) := by
      dsimp only [F]
      rw [← twist_mul]
      exact hfac _ _ (by rw [map_mul, hs b, hs _])
    have ht : D.twist a v = v := by
      dsimp only [v]
      rw [map_sum]
      simp_rw [hmul]
      exact Equiv.sum_comp (Equiv.mulLeft (q a)) F
    rw [twist, LinearMap.smul_apply] at ht
    exact (inv_smul_eq_iff₀ (D.χ a).ne_zero).mp ht

/-- If the character only intertwines with itself inside J, compact
induction is irreducible. -/
theorem irreducible (hself : ∀ g, Intertwines D.χ D.χ g → g ∈ D.J.map (toG p)) :
    Representation.IsIrreducible D.ρ := by
  haveI : Nontrivial (Subrepresentation D.ρ) := by
    refine ⟨⊥, ⊤, fun h => D.single_ne_zero ?_⟩
    have he : D.single ∈ (⊥ : Subrepresentation D.ρ) := by rw [h]; trivial
    exact he
  constructor
  intro W
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hw : W.toSubmodule ≠ ⊥ := fun he => h (Subrepresentation.toSubmodule_injective he)
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  obtain ⟨x, hx⟩ : ∃ x, D.ev x f ≠ 0 := by
    by_contra! hx
    exact hne (D.ext fun x => (hx x).trans (map_zero _).symm)
  have hx' : D.ev 1 (D.ρ x f) ≠ 0 := by simpa using hx
  obtain ⟨v, hv, h1, heig⟩ := D.exists_eigenvector W _ (W.apply_mem_toSubmodule x hf) hx'
  have he := D.eq_smul_single (f := v) fun g hg =>
    hself g (D.intertwines_of_ev_ne_zero (E := D) heig hg)
  apply D.eq_top_of_single_mem
  have hu := W.toSubmodule.smul_mem (D.ev 1 v)⁻¹ hv
  rwa [show (D.ev 1 v)⁻¹ • v = D.single by
    conv_lhs => rhs; rw [he]
    exact inv_smul_smul₀ h1 _] at hu

/-- Equivalent compact inductions require at least one intertwining element. -/
theorem exists_intertwiner_of_equiv {E : SmoothCharacter p} (e : E.ρ.Equiv D.ρ) :
    ∃ g, Intertwines D.χ E.χ g := by
  let f := e.toLinearEquiv E.single
  have hne : f ≠ 0 := by
    intro h
    exact E.single_ne_zero (e.toLinearEquiv.injective (h.trans (map_zero _).symm))
  have heig (a : E.J) : D.ρ (toG p a.val) f = (E.χ a : ℂ) • f := by
    have he : e.toLinearEquiv (E.ρ (toG p a.val) E.single) = D.ρ (toG p a.val) f :=
      e.toIntertwiningMap.isIntertwining _ _ (toG p a.val) E.single
    rw [← he, E.act_single, map_smul]
  obtain ⟨g, hg⟩ : ∃ g, D.ev g f ≠ 0 := by
    by_contra! h
    exact hne (D.ext fun x => (h x).trans (map_zero _).symm)
  exact ⟨g, D.intertwines_of_ev_ne_zero (E := E) heig hg⟩

end SmoothCharacter

end PadicPlancherelSL2.SLZ
