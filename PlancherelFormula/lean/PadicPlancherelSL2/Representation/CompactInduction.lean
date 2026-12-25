/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeries

/-!
# Compact induction from an open subgroup of SL₂(ℤ_p)

We use left J-equivariance and right translation. Since J is open, compact
support modulo J amounts to finitely many cosets Jx. Smoothness follows from
the inducing data and this finite support condition.
-/

namespace PadicPlancherelSL2.SLZ

variable (p : ℕ) [Fact p.Prime]

/-- A smooth representation of an open subgroup J of SL₂(ℤ_p).
Each vector is fixed by a congruence subgroup contained in J. Applying this
to zero gives openness even for the zero representation. -/
structure IndData (J : Subgroup (SLZ p)) where
  /-- The inducing space. -/
  W : Type
  [acg : AddCommGroup W]
  [mod : Module ℂ W]
  /-- The linear action of J. -/
  ρ : Representation ℂ J W
  /-- Each vector has an open stabilizer in the ambient group. -/
  smooth : ∀ w : W, ∃ (n : ℕ) (h : congruence p n ≤ J),
    ∀ u : congruence p n, ρ (Subgroup.inclusion h u) w = w

attribute [instance] IndData.acg IndData.mod

/-- The image of the inducing subgroup is compact and open in G. -/
theorem IndData.compact_open {J : Subgroup (SLZ p)} (σ : IndData p J) :
    IsCompact (↑(J.map (toG p)) : Set (G p)) ∧ IsOpen (↑(J.map (toG p)) : Set (G p)) := by
  obtain ⟨_, h, _⟩ := σ.smooth 0
  exact ⟨isCompact_map_of_congruence_le p h, isOpen_map_of_congruence_le p h⟩

/-- Right translation on the space of all functions from G to W. -/
noncomputable def rightReg (W : Type) [AddCommGroup W] [Module ℂ W] :
    Representation ℂ (G p) (G p → W) where
  toFun g := LinearMap.funLeft ℂ W (fun x => x * g)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [LinearMap.funLeft_apply, mul_assoc]

@[simp] lemma rightReg_apply (W : Type) [AddCommGroup W] [Module ℂ W]
    (g : G p) (f : G p → W) (x : G p) : rightReg p W g f x = f (x * g) := rfl

variable (J : Subgroup (SLZ p)) (σ : IndData p J)

/-- The support of f is covered by finitely many cosets Ja. -/
def FiniteSupportMod {W : Type} [Zero W] (f : G p → W) : Prop :=
  ∃ s : Set (G p), s.Finite ∧ ∀ x, f x ≠ 0 → ∃ a ∈ s, ∃ j : J, toG p j * a = x

/-- The compactly induced space of equivariant functions with finite support modulo J. -/
noncomputable def indModule : Submodule ℂ (G p → σ.W) where
  carrier := {f | (∀ (j : J) (x : G p), f (toG p j * x) = σ.ρ j (f x)) ∧
    FiniteSupportMod p J f}
  zero_mem' := ⟨fun _ _ => by simp, ∅, Set.finite_empty, fun _ hx => (hx rfl).elim⟩
  add_mem' := by
    rintro f g ⟨hf, s, hs, hfs⟩ ⟨hg, t, ht, hgt⟩
    refine ⟨fun j x => by simp only [Pi.add_apply, hf, hg, map_add],
      s ∪ t, hs.union ht, fun x hx => ?_⟩
    by_cases h : f x = 0
    · obtain ⟨a, ha, j, hj⟩ := hgt x (by simpa [h] using hx)
      exact ⟨a, Or.inr ha, j, hj⟩
    · obtain ⟨a, ha, j, hj⟩ := hfs x h
      exact ⟨a, Or.inl ha, j, hj⟩
  smul_mem' := by
    rintro c f ⟨hf, s, hs, hfs⟩
    refine ⟨fun j x => by simp only [Pi.smul_apply, hf, map_smul],
      s, hs, fun x hx => hfs x ?_⟩
    exact fun h => hx (by simp [h])

/-- Translating by g sends a supporting coset Ja to Ja g⁻¹. -/
theorem indModule_invariant (g : G p) (f : G p → σ.W) (hf : f ∈ indModule p J σ) :
    rightReg p σ.W g f ∈ indModule p J σ := by
  obtain ⟨he, s, hs, hfs⟩ := hf
  refine ⟨fun j x => ?_, _, hs.image (fun a => a * g⁻¹), fun x hx => ?_⟩
  · simp only [rightReg_apply, mul_assoc, he]
  · obtain ⟨a, ha, j, hj⟩ := hfs (x * g) hx
    exact ⟨a * g⁻¹, ⟨a, ha, rfl⟩, j, by rw [← mul_assoc, hj, mul_inv_cancel_right]⟩

/-- At each representative a, conjugate a stabilizer of f(a) back along a. -/
private theorem fixed_at (f : G p → σ.W)
    (he : ∀ (j : J) (x : G p), f (toG p j * x) = σ.ρ j (f x)) (a : G p) :
    ∃ m, ∀ k ∈ (congruence p m).map (toG p), f (a * k) = f a := by
  obtain ⟨n, h, hw⟩ := σ.smooth (f a)
  obtain ⟨m, hm⟩ := exists_congruence_conj p a n
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hm k hk
  let j := Subgroup.inclusion h ⟨u, hu⟩
  have hj : toG p j * a = a * k := by
    change toG p u * a = a * k
    rw [hu', inv_mul_cancel_right]
  rw [← hj, he]
  exact hw ⟨u, hu⟩

/-- There is a single congruence level fixing the whole function. Take a
common bound on the levels for the finite cover, then use equivariance on
each coset and the inverse translation off the support. -/
theorem indModule_smooth (f : G p → σ.W) (hf : f ∈ indModule p J σ) :
    ∃ n, ∀ k ∈ (congruence p n).map (toG p), ∀ x, f (x * k) = f x := by
  obtain ⟨he, s, hs, hfs⟩ := hf
  choose m hm using fixed_at p J σ f he
  obtain ⟨n, hn⟩ := (hs.image m).bddAbove
  have onSupport : ∀ k ∈ (congruence p n).map (toG p), ∀ x, f x ≠ 0 → f (x * k) = f x := by
    intro k hk x hx
    obtain ⟨a, ha, j, rfl⟩ := hfs x hx
    have le : m a ≤ n := hn ⟨a, ha, rfl⟩
    have hka : k ∈ (congruence p (m a)).map (toG p) :=
      Subgroup.map_mono (congruence_antitone p le) hk
    rw [mul_assoc, he, hm a k hka, he]
  refine ⟨n, fun k hk x => ?_⟩
  by_cases hx : f x = 0
  · by_cases hy : f (x * k) = 0
    · exact hy.trans hx.symm
    · simpa using (onSupport k⁻¹ (Subgroup.inv_mem _ hk) (x * k) hy).symm
  · exact onSupport k hk x hx

/-- For compact open J the finite coset condition is equivalent to compact
support in G. In the reverse direction use the open cover by all cosets Ja. -/
theorem finiteSupportMod_iff_hasCompactSupport (f : G p → σ.W) :
    FiniteSupportMod p J f ↔ HasCompactSupport f := by
  obtain ⟨hc, ho⟩ := IndData.compact_open p σ
  let H := J.map (toG p)
  constructor
  · rintro ⟨s, hs, hfs⟩
    have hK : IsCompact (⋃ a ∈ s, (fun x => x * a) '' (H : Set (G p))) :=
      hs.isCompact_biUnion fun a _ => hc.image (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    obtain ⟨a, ha, j, rfl⟩ := hfs x hx
    exact Set.mem_iUnion₂.mpr ⟨a, ha, toG p j, ⟨j.val, j.property, rfl⟩, rfl⟩
  · intro hf
    let U (a : G p) := (fun x => x * a⁻¹) ⁻¹' (H : Set (G p))
    have hU (a : G p) : IsOpen (U a) := ho.preimage (by fun_prop)
    have hcover : tsupport f ⊆ ⋃ a, U a := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, by simp [U]⟩
    obtain ⟨s, hs⟩ := hf.isCompact.elim_finite_subcover U hU hcover
    refine ⟨s, s.finite_toSet, fun x hx => ?_⟩
    obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.mp (hs (subset_tsupport f hx))
    obtain ⟨j, hj, hj'⟩ := (show x * a⁻¹ ∈ H from ha')
    exact ⟨a, ha, ⟨j, hj⟩, by change toG p j * a = x; rw [hj', inv_mul_cancel_right]⟩

open Topology Filter in
/-- The function model agrees with the locally constant, compactly supported
equivariant functions. No topology on the inducing space is required. -/
theorem mem_indModule_iff (f : G p → σ.W) :
    f ∈ indModule p J σ ↔
      (∀ (j : J) (x : G p), f (toG p j * x) = σ.ρ j (f x)) ∧
      IsLocallyConstant f ∧ HasCompactSupport f := by
  rw [← finiteSupportMod_iff_hasCompactSupport p J σ]
  refine ⟨fun hf => ⟨hf.1, ?_, hf.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  obtain ⟨n, hn⟩ := indModule_smooth p J σ f hf
  refine (IsLocallyConstant.iff_eventually_eq f).mpr fun x => ?_
  have h : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using (show Continuous (fun y => x⁻¹ * y) by fun_prop).tendsto x
  filter_upwards [h (congruence_mem_nhds p n)] with y hy
  simpa using hn (x⁻¹ * y) hy x

/-- Compact induction c-Ind from J to G, with the right-translation action. -/
noncomputable def compactInduction : G.SmoothRep p where
  V := ↥(indModule p J σ)
  π := (rightReg p σ.W).subrepresentation (indModule p J σ)
    (fun g _ hf => indModule_invariant p J σ g _ hf)
  smooth := by
    intro f
    obtain ⟨n, hn⟩ := indModule_smooth p J σ f f.property
    exact ⟨n, fun k hk => Subtype.ext (funext (hn k hk))⟩

/-- Evaluation of the induced action in the function model. -/
@[simp] theorem compactInduction_apply (g : G p) (f : indModule p J σ) (x : G p) :
    ((compactInduction p J σ).π g f : indModule p J σ).val x = f.val (x * g) := rfl

/-! ## The copy of the inducing representation supported on J -/

private noncomputable def onSubgroup : σ.W →ₗ[ℂ] (G p → σ.W) :=
  LinearMap.pi (Function.extend (fun j : J => toG p j) (fun j => σ.ρ j) 0)

private theorem onSubgroup_apply (w : σ.W) (j : J) :
    onSubgroup p J σ w (toG p j) = σ.ρ j w := by
  have h : Function.Injective (fun j : J => toG p j) :=
    (toG_injective p).comp J.subtype_injective
  exact DFunLike.congr_fun (h.extend_apply (fun i => σ.ρ i) 0 j) w

private theorem onSubgroup_zero (w : σ.W) {x : G p} (hx : x ∉ J.map (toG p)) :
    onSubgroup p J σ w x = 0 := by
  have h : ¬∃ j : J, toG p j = x := by
    rintro ⟨j, rfl⟩
    exact hx ⟨j, j.property, rfl⟩
  exact DFunLike.congr_fun
    (Function.extend_apply' (f := fun j : J => toG p j) (fun i => σ.ρ i) 0 x h) w

private theorem onSubgroup_mem (w : σ.W) :
    onSubgroup p J σ w ∈ indModule p J σ := by
  refine ⟨fun j x => ?_, {1}, Set.finite_singleton _, fun x hx => ?_⟩
  · by_cases h : x ∈ J.map (toG p)
    · obtain ⟨k, hk, rfl⟩ := h
      erw [← map_mul, onSubgroup_apply p J σ w (j * ⟨k, hk⟩), map_mul, Module.End.mul_apply,
        onSubgroup_apply p J σ w ⟨k, hk⟩]
    · have hj : toG p j ∈ J.map (toG p) := ⟨j, j.property, rfl⟩
      rw [onSubgroup_zero p J σ w (mt ((J.map (toG p)).mul_mem_cancel_left hj).mp h),
        onSubgroup_zero p J σ w h, map_zero]
  · have h : x ∈ J.map (toG p) := by
      by_contra hn
      exact hx (onSubgroup_zero p J σ w hn)
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨1, rfl, ⟨k, hk⟩, mul_one _⟩

/-- The function taking value σ(j)w at j ∈ J and zero off J. -/
noncomputable def indSingle : σ.W →ₗ[ℂ] indModule p J σ :=
  (onSubgroup p J σ).codRestrict _ (onSubgroup_mem p J σ)

@[simp] theorem indSingle_apply (w : σ.W) (j : J) :
    (indSingle p J σ w).val (toG p j) = σ.ρ j w :=
  onSubgroup_apply p J σ w j

theorem indSingle_of_notMem (w : σ.W) {x : G p} (hx : x ∉ J.map (toG p)) :
    (indSingle p J σ w).val x = 0 :=
  onSubgroup_zero p J σ w hx

@[simp] theorem indSingle_one (w : σ.W) : (indSingle p J σ w).val 1 = w := by
  simpa using indSingle_apply p J σ w 1

theorem indSingle_injective : Function.Injective (indSingle p J σ) :=
  Function.LeftInverse.injective (g := fun f : indModule p J σ => f.val 1)
    (indSingle_one p J σ)

/-- Restricting the induced action to J recovers the original action on this copy. -/
theorem compactInduction_indSingle (j : J) (w : σ.W) :
    (compactInduction p J σ).π (toG p j) (indSingle p J σ w) =
      indSingle p J σ (σ.ρ j w) := by
  apply Subtype.ext
  funext x
  change (indSingle p J σ w).val (x * toG p j) = (indSingle p J σ (σ.ρ j w)).val x
  by_cases hx : x ∈ J.map (toG p)
  · obtain ⟨k, hk, rfl⟩ := hx
    erw [← map_mul, indSingle_apply p J σ w (⟨k, hk⟩ * j), map_mul, Module.End.mul_apply,
      indSingle_apply p J σ _ ⟨k, hk⟩]
  · have hj : toG p j ∈ J.map (toG p) := ⟨j, j.property, rfl⟩
    rw [indSingle_of_notMem p J σ w (mt ((J.map (toG p)).mul_mem_cancel_right hj).mp hx),
      indSingle_of_notMem p J σ _ hx]

/-- Induction of a nonzero representation is nonzero. -/
theorem compactInduction_nontrivial [Nontrivial σ.W] :
    Nontrivial (compactInduction p J σ).V :=
  (indSingle_injective p J σ).nontrivial

/-- A character trivial on a congruence subgroup gives smooth inducing data. -/
noncomputable def IndData.ofCharacter (χ : J →* ℂˣ) {n : ℕ} (h : congruence p n ≤ J)
    (hχ : ∀ k : congruence p n, χ (Subgroup.inclusion h k) = 1) : IndData p J where
  W := ℂ
  ρ := {
    toFun j := (χ j : ℂ) • LinearMap.id
    map_one' := by ext; simp
    map_mul' := by intro a b; ext; simp [mul_comm] }
  smooth w := ⟨n, h, fun k => by simp [hχ k]⟩

@[simp] theorem IndData.ofCharacter_apply (χ : J →* ℂˣ) {n : ℕ} (h : congruence p n ≤ J)
    (hχ : ∀ k : congruence p n, χ (Subgroup.inclusion h k) = 1) (j : J) (z : ℂ) :
    (IndData.ofCharacter p J χ h hχ).ρ j z = (χ j : ℂ) * z := rfl

end PadicPlancherelSL2.SLZ
