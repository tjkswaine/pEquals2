/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.CompanionDistribution

/-!
# The companion discrete Plancherel measure (Sally–Shalika shape)

Sally–Shalika's Plancherel formula for `SL₂` writes `f(1)` as a *discrete* contribution
`∑_π d(π)·Θ_π(f)` plus a continuous contribution.  The file
`Plancherel/CompanionDistribution.lean` already builds the discrete contribution of the proven
unramified companion family as `companionDistribution f = ∑'_m precisionTerm m f`, where
`precisionTerm m f = ∑_{χ : Extension m} 2^{2m-1}·Θ_{induced m χ}(f)` for `m ≥ 2`.

Here we repackage that double sum in the Sally–Shalika *measure* form: the companion supercuspidals
are indexed by `companionIndex = Σ m, Extension m` (only levels `m ≥ 2` carry nonzero weight), each
carrying the formal-degree weight `d(m) = 2^{2m-1}`, and

  `companionDistribution f = ∑' π : companionIndex, d(π)·Θ_π(f)`

i.e. `companionDistribution` is the sum of the character `Θ_π(f)` against the atomic measure placing
mass `2^{2m-1}` at each companion `(m, χ)`.  No exhaustiveness in the full discrete spectrum is
asserted — only the companion contribution is identified with this atomic measure.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

open G.SmoothRep

/-- A point of the proven companion family: a level `m` together with an extension of the companion
character at that level.  Only `m ≥ 2` carries nonzero formal-degree weight. -/
@[reducible] def companionIndex : Type := Σ m : ℕ, Extension m

/-- The level `m` of a companion index. -/
abbrev companionIndex.level (π : companionIndex) : ℕ := π.1

/-- The companion supercuspidal attached to an index `(m, χ)`. -/
noncomputable def companionRepOf (π : companionIndex) : G.SmoothRep 2 := induced π.1 π.2

/-- The distribution character `Θ_π` of the companion supercuspidal `π` (set to `0` at the
degenerate levels `m = 0, 1` that carry no weight). -/
noncomputable def companionCharacter (π : companionIndex) : G.HeckeAlgebra 2 →ₗ[ℂ] ℂ :=
  if h : 1 ≤ π.1 then distributionCharacter 2 (companionRepOf π) (induced_admissible π.1 h π.2)
  else 0

/-- The Sally–Shalika formal-degree weight `d(π) = 2^{2m-1}` (and `0` below level `2`). -/
noncomputable def companionFormalDegree (π : companionIndex) : ℂ :=
  if 2 ≤ π.1 then (2 : ℂ) ^ (2 * π.1 - 1) else 0

/-- The degree-weighted character contribution `d(π)·Θ_π(f)` of a single companion. -/
noncomputable def companionTerm (π : companionIndex) (f : G.HeckeAlgebra 2) : ℂ :=
  companionFormalDegree π * companionCharacter π f

private theorem extension_finite (m : ℕ) (hm : 2 ≤ m) : Finite (Extension m) :=
  Nat.finite_of_card_ne_zero (by rw [card_extension m hm]; positivity)

/-- A `Fintype` structure on the (finite) set of extensions at level `m ≥ 2`. -/
@[reducible] noncomputable def fintypeExtension (m : ℕ) (hm : 2 ≤ m) : Fintype (Extension m) :=
  @Fintype.ofFinite _ (extension_finite m hm)

/-- A companion with level below `2` contributes nothing (its formal-degree weight is `0`). -/
theorem companionTerm_of_lt {π : companionIndex} (hm : ¬ 2 ≤ π.1) (f : G.HeckeAlgebra 2) :
    companionTerm π f = 0 := by
  simp only [companionTerm, companionFormalDegree, if_neg hm, zero_mul]

/-- Above the precision cutoff the companion contribution vanishes: if `f` is fixed on the left by
the level-`n` idempotent and `n < 2·(level)`, then `d(π)·Θ_π(f) = 0`. -/
theorem companionTerm_eq_zero {π : companionIndex} {n : ℕ} {f : G.HeckeAlgebra 2}
    (hf : G.conv 2 (G.levelUnit 2 n) f = f) (hn : n < 2 * π.1) : companionTerm π f = 0 := by
  by_cases hm : 2 ≤ π.1
  · have hchar : companionCharacter π f = 0 := by
      simp only [companionCharacter, companionRepOf, dif_pos (one_le_two.trans hm)]
      exact induced_trace_vanish π.1 (one_le_two.trans hm) π.2 hf hn
    simp only [companionTerm, hchar, mul_zero]
  · exact companionTerm_of_lt hm f

/-- Support bound: a nonvanishing companion contribution forces `2 ≤ level` and `2·level ≤ n`. -/
theorem companionTerm_ne_zero_bound {π : companionIndex} {n : ℕ} {f : G.HeckeAlgebra 2}
    (hf : G.conv 2 (G.levelUnit 2 n) f = f) (h : companionTerm π f ≠ 0) :
    2 ≤ π.1 ∧ 2 * π.1 ≤ n := by
  refine ⟨?_, ?_⟩
  · by_contra hm; exact h (companionTerm_of_lt hm f)
  · by_contra hn; exact h (companionTerm_eq_zero hf (by omega))

/-- The level-`m` fibre of the companion contribution reassembles `precisionTerm m`. -/
theorem companionTerm_tsum_fiber (m : ℕ) (f : G.HeckeAlgebra 2) :
    ∑' χ : Extension m, companionTerm ⟨m, χ⟩ f = precisionTerm m f := by
  by_cases hm : 2 ≤ m
  · letI := fintypeExtension m hm
    rw [tsum_fintype, precisionTerm, dif_pos hm, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    simp only [companionTerm, companionFormalDegree, companionCharacter, companionRepOf,
      if_pos hm, dif_pos (one_le_two.trans hm)]
  · have hz : ∀ χ : Extension m, companionTerm (⟨m, χ⟩ : companionIndex) f = 0 :=
      fun χ => companionTerm_of_lt hm f
    simp_rw [hz]
    rw [tsum_zero, precisionTerm, dif_neg hm, LinearMap.zero_apply]

/-- Each level fibre is summable (finite for `m ≥ 2`, identically zero below). -/
theorem companionTerm_summable_fiber (m : ℕ) (f : G.HeckeAlgebra 2) :
    Summable fun χ : Extension m => companionTerm ⟨m, χ⟩ f := by
  by_cases hm : 2 ≤ m
  · letI := fintypeExtension m hm
    exact summable_of_ne_finset_zero (s := Finset.univ) fun b hb => absurd (Finset.mem_univ b) hb
  · exact summable_of_ne_finset_zero (s := ∅) fun b _ => companionTerm_of_lt hm f

/-- The companion contribution is summable over the whole family: for each `f` it is supported on
the finite set of companions of level `2 ≤ m ≤ n/2` (with `n` a left-invariance level of `f`). -/
theorem companionTerm_summable (f : G.HeckeAlgebra 2) :
    Summable fun π : companionIndex => companionTerm π f := by
  classical
  obtain ⟨n, hn, -⟩ := G.exists_levelUnit 2 f
  letI : ∀ i : {m // m ∈ Finset.Icc 2 (n / 2)}, Fintype (Extension i.1) :=
    fun i => fintypeExtension i.1 (Finset.mem_Icc.1 i.2).1
  refine summable_of_hasFiniteSupport ((Set.finite_range
    (fun p : Σ i : {m // m ∈ Finset.Icc 2 (n / 2)}, Extension i.1 =>
      (⟨p.1.1, p.2⟩ : companionIndex))).subset ?_)
  intro π hπ
  obtain ⟨h2, hle⟩ := companionTerm_ne_zero_bound hn (Function.mem_support.1 hπ)
  exact ⟨⟨⟨π.1, Finset.mem_Icc.2 ⟨h2, by omega⟩⟩, π.2⟩, rfl⟩

/-- **The companion discrete contribution as an atomic Plancherel sum.** The degree-weighted
companion character distribution is the sum of `d(π)·Θ_π(f)` over the companion supercuspidals
`π = (m, χ)`, each weighted by its formal degree `d(π) = 2^{2m-1}`.  This is the Sally–Shalika
*measure* form: summation against the atomic measure of masses `2^{2m-1}`. -/
theorem companionDistribution_apply (f : G.HeckeAlgebra 2) :
    companionDistribution f = ∑' m, precisionTerm m f := rfl

private theorem tsum_sigma_companion (f : G.HeckeAlgebra 2) :
    ∑' π : companionIndex, companionTerm π f = ∑' m, ∑' χ : Extension m, companionTerm ⟨m, χ⟩ f :=
  Summable.tsum_sigma' (fun m => companionTerm_summable_fiber m f) (companionTerm_summable f)

theorem companionDistribution_eq_tsum (f : G.HeckeAlgebra 2) :
    companionDistribution f = ∑' π : companionIndex, companionTerm π f := by
  rw [tsum_sigma_companion, companionDistribution_apply]
  exact tsum_congr fun m => (companionTerm_tsum_fiber m f).symm

end PadicPlancherelSL2.SLZ.Ordinary
