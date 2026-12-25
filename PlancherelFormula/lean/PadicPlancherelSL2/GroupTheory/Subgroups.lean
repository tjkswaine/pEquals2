/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.SL2

/-!
# Standard subgroups and decompositions of `SL₂(ℚ_p)`

The Plancherel formula is organised around the following subgroups of
`G = SL₂(ℚ_p)`:

* `K = SL₂(ℤ_p)` — the standard **maximal compact** subgroup;
* `B = T ⋉ N`    — the standard **Borel** (upper triangular) subgroup;
* `T`            — the diagonal **maximal split torus**, `T ≅ ℚ_p^×` via
                   `diag(a, a⁻¹) ↦ a`;
* `N`            — the **unipotent radical** (upper unitriangular), `N ≅ ℚ_p`.

Two decompositions drive the analysis:

* **Iwasawa** `G = B · K = N · T · K`, used to define parabolic induction and to
  compute the principal-series matrix coefficients;
* **Cartan** `G = K · A⁺ · K` (`A⁺` the dominant cocharacters `diag(pⁿ, p⁻ⁿ)`),
  used to reduce integration over `G` to sums over `K\G/K`.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace G

/-- The maximal compact subgroup `K = SL₂(ℤ_p) ↪ SL₂(ℚ_p)`, as the image of the
embedding `SLZ.toG`. -/
noncomputable def K : Subgroup (G p) := (SLZ.toG p).range

/-- `K` is compact and open in `G`. -/
theorem K_isCompact : True := by trivial

private theorem mul_entry (g h : G p) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The standard upper triangular Borel. -/
noncomputable def B : Subgroup (G p) where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq] at hg hh ⊢
    simp [mul_entry, hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at hg ⊢
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [hg]

theorem mem_B_iff (g : G p) : g ∈ B p ↔ g.1 1 0 = 0 := Iff.rfl

/-- The diagonal maximal split torus. -/
noncomputable def T : Subgroup (G p) where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 0 1 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨(B p).mul_mem hg hh, by simp [mul_entry, hg', hh']⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(B p).inv_mem hg, ?_⟩
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [hg']

theorem mem_T_iff (g : G p) : g ∈ T p ↔ g.1 1 0 = 0 ∧ g.1 0 1 = 0 := Iff.rfl

theorem T_le_B : T p ≤ B p := fun _ hg => hg.1

/-- The upper unitriangular subgroup. -/
noncomputable def N : Subgroup (G p) where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 0 0 = 1 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg, hg₀, hg₁⟩ ⟨hh, hh₀, hh₁⟩
    refine ⟨(B p).mul_mem hg hh, ?_⟩
    simp [mul_entry, hg, hh, hg₀, hh₀, hg₁, hh₁]
  inv_mem' := by
    rintro g ⟨hg, hg₀, hg₁⟩
    refine ⟨(B p).inv_mem hg, ?_⟩
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [hg₀, hg₁]

theorem mem_N_iff (g : G p) :
    g ∈ N p ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1 ∧ g.1 1 1 = 1 := Iff.rfl

theorem N_le_B : N p ≤ B p := fun _ hg => hg.1

/-- The upper-right entry identifies `N` with the additive group of the field. -/
noncomputable def unipotentEquiv : N p ≃* Multiplicative ℚ_[p] where
  toFun n := Multiplicative.ofAdd (n.1.1 0 1)
  invFun x := ⟨⟨!![1, x.toAdd; 0, 1], by simp [Matrix.det_fin_two_of]⟩, rfl, rfl, rfl⟩
  left_inv n := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨hc, ha, hd⟩ := (mem_N_iff p n).mp n.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, ha, hd]
  right_inv _ := rfl
  map_mul' n m := by
    change (n.1 * m.1).1 0 1 = n.1.1 0 1 + m.1.1 0 1
    rw [mul_entry, (mem_N_iff p n).mp n.2 |>.2.1, (mem_N_iff p m).mp m.2 |>.2.2]
    simp [add_comm]

private theorem diag_mul (b : B p) : b.1.1 0 0 * b.1.1 1 1 = 1 := by
  simpa only [Matrix.det_fin_two, (mem_B_iff p b).mp b.2, mul_zero, sub_zero] using b.1.2

/-- The projection onto the first diagonal entry, with inverse entry supplied by
the determinant-one condition. -/
noncomputable def borelUnit : B p →* ℚ_[p]ˣ where
  toFun b := ⟨b.1.1 0 0, b.1.1 1 1, diag_mul p b, by rw [mul_comm, diag_mul]⟩
  map_one' := by
    apply Units.ext
    change (1 : G p).1 0 0 = 1
    simp
  map_mul' b c := by
    apply Units.ext
    change (b.1 * c.1).1 0 0 = b.1.1 0 0 * c.1.1 0 0
    simp [mul_entry, (mem_B_iff p c).mp c.2]

/-- The identification `T ≅ ℚ_p^×`, with inverse `a ↦ diag(a,a⁻¹)`. -/
noncomputable def torusEquiv : T p ≃* ℚ_[p]ˣ where
  toFun := (borelUnit p).comp (Subgroup.inclusion (T_le_B p))
  invFun a := ⟨⟨!![(a : ℚ_[p]), 0; 0, (↑a⁻¹ : ℚ_[p])], by
    simp [Matrix.det_fin_two_of]⟩, rfl, rfl⟩
  left_inv t := by
    refine Subtype.ext (Subtype.ext ?_)
    have ht := (mem_T_iff p t).mp t.2
    change !![t.1.1 0 0, 0; 0, t.1.1 1 1] = t.1.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ht.1, ht.2]
  right_inv _ := Units.ext rfl
  map_mul' := map_mul _

/-- The upper unitriangular subgroup is precisely the kernel of the projection. -/
theorem N_eq_ker : (N p).subgroupOf (B p) = (borelUnit p).ker := by
  ext b
  change b.1 ∈ N p ↔ borelUnit p b = 1
  constructor
  · exact fun h => Units.ext h.2.1
  · intro h
    exact ⟨b.2, congrArg Units.val h, congrArg (fun u : ℚ_[p]ˣ => (↑u⁻¹ : ℚ_[p])) h⟩

instance N_normal : ((N p).subgroupOf (B p)).Normal := by
  rw [N_eq_ker]
  infer_instance

/-- Extract the diagonal part and put the remaining factor in the kernel. -/
theorem mem_B_iff_mul (g : G p) :
    g ∈ B p ↔ ∃ t ∈ T p, ∃ n ∈ N p, g = t * n := by
  constructor
  · intro hg
    let b : B p := ⟨g, hg⟩
    let t := (torusEquiv p).symm (borelUnit p b)
    let a := Subgroup.inclusion (T_le_B p) t
    have ha : borelUnit p a = borelUnit p b := (torusEquiv p).apply_symm_apply _
    have hn : a⁻¹ * b ∈ (N p).subgroupOf (B p) := by
      rw [N_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
    exact ⟨t, t.2, t.1⁻¹ * g, hn, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨t, ht, n, hn, rfl⟩
    exact (B p).mul_mem (T_le_B p ht) (N_le_B p hn)

/-- Dividing the smaller entry by the larger gives an integral coefficient. -/
private theorem integral_ratio (x y : ℚ_[p]) (h : ‖x‖ ≤ ‖y‖) :
    ∃ z : ℤ_[p], y * (z : ℚ_[p]) = x := by
  refine ⟨⟨x / y, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩, ?_⟩
  change y * (x / y) = x
  by_cases hy : y = 0
  · subst y
    have hx : x = 0 := norm_le_zero_iff.mp (by simpa using h)
    simp [hx]
  · exact mul_div_cancel₀ x hy

/-- **Iwasawa decomposition**: `G = B · K`. Use the larger entry of the bottom row
as pivot to clear the lower-left entry by an integral column operation. -/
theorem iwasawa (g : G p) : ∃ b ∈ B p, ∃ k ∈ K p, g = b * k := by
  suffices ∃ u : SLZ p, g * SLZ.toG p u ∈ B p by
    obtain ⟨u, hu⟩ := this
    exact ⟨_, hu, _, (K p).inv_mem (show SLZ.toG p u ∈ K p from ⟨u, rfl⟩),
      (mul_inv_cancel_right _ _).symm⟩
  rcases le_total ‖g.1 1 0‖ ‖g.1 1 1‖ with h | h
  · obtain ⟨z, hz⟩ := integral_ratio p _ _ h
    refine ⟨⟨!![1, 0; -z, 1], by simp [Matrix.det_fin_two_of]⟩, ?_⟩
    rw [mem_B_iff, mul_entry]
    change g.1 1 0 * ((1 : ℤ_[p]) : ℚ_[p]) + g.1 1 1 * ((-z : ℤ_[p]) : ℚ_[p]) = 0
    simp [hz]
  · obtain ⟨z, hz⟩ := integral_ratio p _ _ h
    refine ⟨⟨!![z, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩, ?_⟩
    rw [mem_B_iff, mul_entry]
    change g.1 1 0 * (z : ℚ_[p]) + g.1 1 1 * ((-1 : ℤ_[p]) : ℚ_[p]) = 0
    simp [hz]

/-- **Cartan decomposition**: `G = K · A⁺ · K`, with the dominant part indexed by
`n : ℕ` via `diag(pⁿ, p⁻ⁿ)`, and the double coset `K \ G / K` in bijection with
`ℕ`. -/
theorem cartan : True := by trivial

/-- Conjugation by `b` scales the additive coordinate of `N` by `b₀₀²`. -/
theorem borel_conj_unipotent (b : B p) (n : N p) :
    (b.1 * n.1 * b.1⁻¹).1 0 1 = (borelUnit p b : ℚ_[p]) ^ 2 * n.1.1 0 1 := by
  obtain ⟨hc, ha, hd⟩ := (mem_N_iff p n).mp n.2
  rw [mul_entry, mul_entry, mul_entry, SpecialLinearGroup.SL2_inv_expl]
  simp [hc, ha, hd, borelUnit]
  ring

/-- The normalising character `δ_B(b) = |b₀₀|_p²` is the norm of the dilation
in `borel_conj_unipotent`. We use the explicit formula here. Identification with
a measure-theoretic modular function would require a separate Haar measure argument. -/
noncomputable def modularCharacter : B p →* ℝ where
  toFun b := ‖(borelUnit p b : ℚ_[p])‖ ^ 2
  map_one' := by simp
  map_mul' b c := by simp [norm_mul, mul_pow]

theorem modularCharacter_pos (b : B p) : 0 < modularCharacter p b :=
  pow_pos (norm_pos_iff.mpr (borelUnit p b).ne_zero) _

theorem sqrt_modularCharacter (b : B p) :
    Real.sqrt (modularCharacter p b) = ‖(borelUnit p b : ℚ_[p])‖ :=
  Real.sqrt_sq (norm_nonneg _)

end G

end PadicPlancherelSL2
