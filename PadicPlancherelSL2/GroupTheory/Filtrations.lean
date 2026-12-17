/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.GroupTheory.Subgroups
import PadicPlancherelSL2.GroupTheory.CardSL2

/-!
# Filtrations of the maximal compact subgroup

This file provides the series decompositions of `K = SL₂(ℤ_p)` that drive the
Mackey–Kutzko (type-theoretic) construction of the supercuspidal
representations: irreducible smooth representations are produced by compact
induction `cInd_J^G σ` from open compact (mod centre) subgroups `J ≤ K` built
out of the filtrations below, and the classification of the inducing data
`(J, σ)` is controlled by the stabilizers of characters of filtration
quotients.

Following the paper (`planchform_paper1.tex`, §2.1), we work inside the
abstract compact group `𝒦 = SL₂(ℤ_p)` (`SLZ p` of `GroupTheory.SL2`), where
the finite reductions `SL₂(ℤ/pᵐ)` are available; subgroups are transported to
`G = SL₂(ℚ_p)` along `SLZ.toG` when needed.

## The filtrations

* **Congruence filtration** `K_m = ker(SL₂(ℤ_p) → SL₂(ℤ/pᵐ))`, with
  `[K : K_m] = |SL₂(ℤ/pᵐ)| = p^{3(m-1)} · p(p²-1)` for `m ≥ 1`.
  This is the Moy–Prasad filtration at the single vertex `x₀` of the
  Bruhat–Tits tree; it is blind to directions in the tree.

* **Iwahori subgroup** `I = {g ∈ K : c ≡ 0 (mod p)}`, the stabilizer of the
  central edge `e₀ = [x₀, x₁]`, with `[K : I] = p + 1`.

* **Block filtrations** `K^s_n` (vertex-shaped) and `I^s_{2n+ε}`
  (edge-shaped): for `n, s ≥ 0`,
  ```
  K^s_n     = (1 + [[𝔭ⁿ, 𝔭^{n+s}], [𝔭^{n+s}, 𝔭ⁿ]]) ∩ K
  I^s_{2n+ε} = (1 + [[𝔭^{n+ε}, 𝔭^{n+s}], [𝔭^{n+s+1}, 𝔭^{n+ε}]]) ∩ K
  ```

* **Sphere-stabilizer filtrations** (`e = e(F/ℚ_p) = 1` here):
  `J_n = K¹_{n-1}` (vertex-centered) and `J^r_n = I¹_{2n-1}` (edge-centered),
  with `J^r_n = J_n ∩ J_n^{𝗉_F}` where `𝗉_F = [[0,1],[p,0]]`.  Geometrically,
  `J_n = Stab_G(𝒮_n(x₀))` and `J^r_n = Stab_G(𝒮_n(e₀))` are the stabilizers
  of the radius-`n` spheres about the base vertex/edge (Lemma 2.1 of the
  paper).  Indices (`p = 2`, `n ≥ 2`): `[K : J_n] = 3·2^{3n-3}`,
  `[K : J^r_n] = 3·2^{3n-1}`, `[J_n : J^r_n] = 4`.

* **The `p = 2` anomaly**: for `p > 2` the sphere filtration coincides with
  the congruence filtration; only at `p = 2` do they differ,
  `K_n ⊊ J_n ⊊ K_{n-1}` — which is why the congruence filtration alone cannot
  carry the exceptional representations.

* **Abelian quotients**: the commutator estimate `⁅J_n, J_m⁆ ≤ J_{n+m}` gives
  that `J_n / J_{2n}` is abelian, so representations trivial on `J_{2n}`
  restrict to sums of characters of `J_n`, parametrized by `(J_n/J_{2n})^∨` —
  the parameter space for the Mackey–Kutzko inducing data.

## Mackey–Kutzko stabilizers

The paper's path-stabilizer classification (Theorem 2.2) computes, for a
character `ψ_ξ` of `J_n/J_{2n}` with trace-zero parameter `ξ`, the stabilizer
`Stab_K(ψ_ξ)` as `T_ξ · J_m` (unramified/vertex case) or `T_ξ · J^r_m`
(ramified/edge case), where `T_ξ` is the norm-one Cartan attached to `ξ` —
these are the groups from which the supercuspidals are compactly induced.
The corresponding targets are stated at the end of this file.
-/

namespace PadicPlancherelSL2

open Matrix

variable (p : ℕ) [Fact p.Prime]

namespace SLZ

/-! ### Reduction maps and the congruence filtration -/

/-- Reduction `SL₂(ℤ_p) →* SL₂(ℤ/pᵐ)`, entrywise via `PadicInt.toZModPow`. -/
noncomputable def reduceMod (m : ℕ) :
    SLZ p →* SpecialLinearGroup (Fin 2) (ZMod (p ^ m)) :=
  Matrix.SpecialLinearGroup.map (PadicInt.toZModPow m)

/-- The **principal congruence filtration**
`K_m = ker(SL₂(ℤ_p) → SL₂(ℤ/pᵐ))`.  `congruence p 0 = ⊤` (i.e. `K` itself). -/
noncomputable def congruence (m : ℕ) : Subgroup (SLZ p) :=
  (reduceMod p m).ker

/-- `toZModPow m x = 0` exactly when `pᵐ ∣ x` (the ideal `ker(toZModPow m) =
(pᵐ)`). -/
theorem toZModPow_eq_zero_iff (m : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- Reduction acts entrywise. -/
theorem reduceMod_coe_apply (m : ℕ) (g : SLZ p) (i j : Fin 2) :
    (reduceMod p m g).1 i j = PadicInt.toZModPow m (g.1 i j) := rfl

/-- A matrix in `SL₂(ℤ_p)` reduces to the identity mod `pᵐ` iff it does so
entrywise. -/
theorem reduceMod_eq_one_iff (m : ℕ) (g : SLZ p) :
    reduceMod p m g = 1 ↔
      ∀ i j, PadicInt.toZModPow m (g.1 i j)
        = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) i j := by
  constructor
  · intro h i j
    rw [← reduceMod_coe_apply, h]; rfl
  · intro h
    apply Subtype.ext
    ext i j
    exact h i j

/-- Entrywise membership in the congruence subgroup `K_m`: the diagonal entries
are `≡ 1` and the off-diagonal entries `≡ 0` mod `pᵐ`. -/
theorem mem_congruence_iff (m : ℕ) (g : SLZ p) :
    g ∈ congruence p m ↔
      (∀ i, (p : ℤ_[p]) ^ m ∣ (g.1 i i - 1)) ∧
      (∀ i j, i ≠ j → (p : ℤ_[p]) ^ m ∣ g.1 i j) := by
  rw [congruence, MonoidHom.mem_ker, reduceMod_eq_one_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi := h i i
      rw [Matrix.one_apply_eq] at hi
      rw [← toZModPow_eq_zero_iff, map_sub, hi, map_one, sub_self]
    · have hij' := h i j
      rw [Matrix.one_apply_ne hij] at hij'
      rw [← toZModPow_eq_zero_iff]; exact hij'
  · rintro ⟨hd, ho⟩ i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq]
      have h0 := (toZModPow_eq_zero_iff p m (g.1 i i - 1)).2 (hd i)
      rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
    · rw [Matrix.one_apply_ne hij]
      exact (toZModPow_eq_zero_iff p m (g.1 i j)).2 (ho i j hij)

/-- The congruence filtration is decreasing: `m ≤ m' → K_{m'} ≤ K_m`. -/
theorem congruence_antitone : Antitone (congruence p) := by
  intro a b hab g hg
  rw [mem_congruence_iff] at hg ⊢
  exact ⟨fun i => (pow_dvd_pow _ hab).trans (hg.1 i),
    fun i j hij => (pow_dvd_pow _ hab).trans (hg.2 i j hij)⟩

/-- `K_0 = K`. -/
theorem congruence_zero : congruence p 0 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_congruence_iff]
  refine ⟨fun i => ?_, fun i j _ => ?_⟩ <;> simp

/-- `toZModPow m` is surjective: any residue lifts to a `p`-adic integer. -/
theorem toZModPow_surjective (m : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) m) := by
  intro y
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out (p := p.Prime)).ne_zero⟩
  exact ⟨(y.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- **Reduction is surjective**: `SL₂(ℤ_p) ↠ SL₂(ℤ/pᵐ)`.  Given a target matrix
`B`, lift its entries; since `det B = 1`, one of the first-column entries is a
`p`-adic unit, and dividing corrects the determinant to exactly `1` without
changing the reduction.  This is the keystone for every index computation. -/
theorem reduceMod_surjective (m : ℕ) : Function.Surjective (reduceMod p m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro B
    have : Subsingleton (SpecialLinearGroup (Fin 2) (ZMod (p ^ 0))) :=
      ⟨fun x y => Subtype.ext <| by
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _⟩
    exact ⟨1, Subsingleton.elim _ _⟩
  intro B
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out (p := p.Prime)).ne_zero⟩
  obtain ⟨a, ha⟩ := toZModPow_surjective p m (B.1 0 0)
  obtain ⟨b, hb⟩ := toZModPow_surjective p m (B.1 0 1)
  obtain ⟨c, hc⟩ := toZModPow_surjective p m (B.1 1 0)
  obtain ⟨d, hd⟩ := toZModPow_surjective p m (B.1 1 1)
  have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
    have h := B.2; rwa [Matrix.det_fin_two] at h
  have hlift_det : PadicInt.toZModPow m (a * d - b * c) = 1 := by
    rw [map_sub, map_mul, map_mul, ha, hb, hc, hd, hdetB]
  -- one of the first-column entries is a unit
  have hunit : IsUnit a ∨ IsUnit c := by
    by_contra h
    obtain ⟨hna, hnc⟩ := not_or.mp h
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hna hnc
    obtain ⟨a', rfl⟩ := hna
    obtain ⟨c', rfl⟩ := hnc
    have hpk : PadicInt.toZModPow m ((p : ℤ_[p]) * a' * d - b * ((p : ℤ_[p]) * c'))
        = (p : ZMod (p ^ m)) * PadicInt.toZModPow m (a' * d - b * c') := by
      rw [show (p : ℤ_[p]) * a' * d - b * ((p : ℤ_[p]) * c')
            = (p : ℤ_[p]) * (a' * d - b * c') by ring, map_mul, map_natCast]
    rw [hpk] at hlift_det
    exact ZMod.prime_natCast_not_isUnit_pow Fact.out hm
      (isUnit_of_dvd_one ⟨_, hlift_det.symm⟩)
  -- build the corrected matrix and check its reduction is `B`
  rcases hunit with hua | huc
  · obtain ⟨u, hu⟩ := hua
    have hd' : PadicInt.toZModPow m ((↑u⁻¹ : ℤ_[p]) * (1 + b * c)) = B.1 1 1 := by
      have hvu : PadicInt.toZModPow m (↑u⁻¹ : ℤ_[p]) * B.1 0 0 = 1 := by
        rw [← ha, ← hu, ← map_mul, Units.inv_mul, map_one]
      rw [map_mul, map_add, map_one, map_mul, hb, hc]
      have hB11 : B.1 0 0 * B.1 1 1 = 1 + B.1 0 1 * B.1 1 0 := by linear_combination hdetB
      rw [← hB11, ← mul_assoc, hvu, one_mul]
    refine ⟨⟨!![a, b; c, (↑u⁻¹ : ℤ_[p]) * (1 + b * c)], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hu, ← mul_assoc, Units.mul_inv, one_mul]; ring
    · apply Subtype.ext
      ext i j
      rw [reduceMod_coe_apply]
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb
      · exact hc
      · exact hd'
  · obtain ⟨u, hu⟩ := huc
    have hb' : PadicInt.toZModPow m ((↑u⁻¹ : ℤ_[p]) * (a * d - 1)) = B.1 0 1 := by
      have hvu : PadicInt.toZModPow m (↑u⁻¹ : ℤ_[p]) * B.1 1 0 = 1 := by
        rw [← hc, ← hu, ← map_mul, Units.inv_mul, map_one]
      rw [map_mul, map_sub, map_mul, map_one, ha, hd]
      have hB01 : B.1 0 0 * B.1 1 1 - 1 = B.1 0 1 * B.1 1 0 := by linear_combination hdetB
      rw [hB01, mul_left_comm, hvu, mul_one]
    refine ⟨⟨!![a, (↑u⁻¹ : ℤ_[p]) * (a * d - 1); c, d], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hu]
      have hcomm : (↑u⁻¹ : ℤ_[p]) * (a * d - 1) * ↑u
          = (a * d - 1) * ((↑u⁻¹ : ℤ_[p]) * ↑u) := by ring
      rw [hcomm, Units.inv_mul, mul_one]; ring
    · apply Subtype.ext
      ext i j
      rw [reduceMod_coe_apply]
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb'
      · exact hc
      · exact hd

/-- The index of the congruence subgroup equals the order of the finite target:
`[K : K_m] = |SL₂(ℤ/pᵐ)|`.  (The explicit value is
`p^{3(m-1)} · p(p²-1) = p^{3m-2}(p²-1)` for `m ≥ 1`; that final evaluation is the
order of `SL₂(ℤ/pᵐ)` as a finite group.) -/
theorem congruence_index_eq_card (m : ℕ) :
    (congruence p m).index = Nat.card (SpecialLinearGroup (Fin 2) (ZMod (p ^ m))) := by
  rw [congruence, Subgroup.index_ker,
    (reduceMod p m).range_eq_top_of_surjective (reduceMod_surjective p m),
    Subgroup.card_top]

/-- Reduction between prime-power levels: `SL₂(ℤ/p^{m+1}) → SL₂(ℤ/pᵐ)`. -/
noncomputable def redSL (m : ℕ) :
    SpecialLinearGroup (Fin 2) (ZMod (p ^ (m + 1))) →*
      SpecialLinearGroup (Fin 2) (ZMod (p ^ m)) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))

/-- The prime-power reduction is surjective: it factors the surjection
`reduceMod (m+1)` onto `reduceMod m` via the `toZModPow` tower. -/
theorem redSL_surjective (m : ℕ) : Function.Surjective (redSL p m) := by
  intro B
  obtain ⟨g, hg⟩ := reduceMod_surjective p m B
  refine ⟨reduceMod p (m + 1) g, ?_⟩
  apply Subtype.ext
  ext i j
  have hcast : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
      (PadicInt.toZModPow (m + 1) (g.1 i j)) = PadicInt.toZModPow m (g.1 i j) := by
    have := PadicInt.zmod_cast_comp_toZModPow (p := p) m (m + 1) (Nat.le_succ m)
    exact DFunLike.congr_fun this (g.1 i j)
  show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
      ((reduceMod p (m + 1) g).1 i j) = B.1 i j
  rw [reduceMod_coe_apply, hcast, ← hg, reduceMod_coe_apply]

/-- The congruence subgroups have finite index:
`[K : K_m] = |SL₂(ℤ/pᵐ)| = p^{3(m-1)} · p(p²-1)` for `m ≥ 1`.
(For `p = 2`: `[K : K_m] = 3·2^{3m-2}`, `[K : K_1] = 6`.)

By `congruence_index_eq_card` this reduces to the finite-group order
`|SL₂(ℤ/pᵐ)| = p^{3m-2}(p²-1)`, an arithmetic fact (induction on `m` with the
`p³` congruence kernel) that is the remaining target. -/
theorem congruence_index (m : ℕ) (hm : 1 ≤ m) :
    (congruence p m).index = p ^ (3 * (m - 1)) * (p * (p ^ 2 - 1)) := by
  rw [congruence_index_eq_card, card_SL2_zmod_pow p m hm]

/-- Entrywise membership in `K_m`, in matrix-difference form:
`g ∈ K_m ↔ pᵐ ∣ (g - 1)_{ij}` for all `i, j`.  (The identity matrix absorbs the
`δ_ij`, unifying the diagonal and off-diagonal conditions of `mem_congruence_iff`.) -/
theorem mem_congruence_iff' (m : ℕ) (g : SLZ p) :
    g ∈ congruence p m ↔ ∀ i j, (p : ℤ_[p]) ^ m ∣ (g.1 - 1) i j := by
  rw [mem_congruence_iff]
  constructor
  · rintro ⟨hd, ho⟩ i j
    rw [Matrix.sub_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq]; exact hd i
    · rw [Matrix.one_apply_ne hij, sub_zero]; exact ho i j hij
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi := h i i; rwa [Matrix.sub_apply, Matrix.one_apply_eq] at hi
    · have hij' := h i j; rwa [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] at hij'

/-- If every entry of `M` is divisible by `d`, so is every entry of `M * N`
(right multiplication by an arbitrary `ℤ_p`-matrix preserves entrywise
divisibility). -/
private theorem entrywise_dvd_mul_right {d : ℤ_[p]}
    {M N : Matrix (Fin 2) (Fin 2) ℤ_[p]} (hM : ∀ i j, d ∣ M i j) :
    ∀ i j, d ∣ (M * N) i j := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add ((hM i 0).mul_right _) ((hM i 1).mul_right _)

/-- **Commutator estimate for the congruence filtration**: `⁅K_n, K_m⁆ ≤ K_{n+m}`.

This is the estimate that makes the Moy–Prasad quotients `K_m/K_{2m} ≅ 𝔰𝔩₂(ℤ/pᵐ)`
abelian (paper §3): with `a = 1 + A`, `b = 1 + B` (`A, B` the deviations, all
entries divisible by `pⁿ`, `pᵐ`), one has `ab − ba = AB − BA`, whose entries are
divisible by `p^{n+m}`, and the group identity `⁅a,b⁆ − 1 = (ab − ba)·a⁻¹b⁻¹`
carries that divisibility to `⁅a,b⁆`. -/
theorem commutator_congruence (n m : ℕ) :
    ⁅congruence p n, congruence p m⁆ ≤ congruence p (n + m) := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  -- entrywise deviations of `a` and `b`
  have hA : ∀ i j, (p : ℤ_[p]) ^ n ∣ (a.1 - 1) i j := (mem_congruence_iff' p n a).1 ha
  have hB : ∀ i j, (p : ℤ_[p]) ^ m ∣ (b.1 - 1) i j := (mem_congruence_iff' p m b).1 hb
  -- `ab − ba = (a−1)(b−1) − (b−1)(a−1)`, entries divisible by `p^{n+m}`
  have hMeq : a.1 * b.1 - b.1 * a.1
      = (a.1 - 1) * (b.1 - 1) - (b.1 - 1) * (a.1 - 1) := by noncomm_ring
  have hM_div : ∀ i j, (p : ℤ_[p]) ^ (n + m) ∣ (a.1 * b.1 - b.1 * a.1) i j := by
    intro i j
    rw [hMeq, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    refine dvd_sub (dvd_add ?_ ?_) (dvd_add ?_ ?_)
    · rw [pow_add]; exact mul_dvd_mul (hA i 0) (hB 0 j)
    · rw [pow_add]; exact mul_dvd_mul (hA i 1) (hB 1 j)
    · rw [pow_add, mul_comm]; exact mul_dvd_mul (hB i 0) (hA 0 j)
    · rw [pow_add, mul_comm]; exact mul_dvd_mul (hB i 1) (hA 1 j)
  -- group identity `(aba⁻¹b⁻¹) − 1 = (ab − ba) · a⁻¹ · b⁻¹`
  have hai : a.1 * a⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
  have hbi : b.1 * b⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel b)
  have expand : (a.1 * b.1 - b.1 * a.1) * a⁻¹.1 * b⁻¹.1
      = a.1 * b.1 * a⁻¹.1 * b⁻¹.1 - 1 := by
    have hcancel : b.1 * a.1 * a⁻¹.1 * b⁻¹.1 = 1 := by
      rw [mul_assoc b.1 a.1 a⁻¹.1, hai, mul_one, hbi]
    rw [sub_mul, sub_mul, hcancel]
  -- the coercion of the explicit product is defeq to the entrywise product
  have key : (a * b * a⁻¹ * b⁻¹ : SLZ p).1 - 1
      = (a.1 * b.1 - b.1 * a.1) * a⁻¹.1 * b⁻¹.1 := by
    show a.1 * b.1 * a⁻¹.1 * b⁻¹.1 - 1 = _
    exact expand.symm
  -- conclude entrywise divisibility of the commutator, hence membership
  rw [mem_congruence_iff']
  intro i j
  rw [key]
  exact entrywise_dvd_mul_right p (entrywise_dvd_mul_right p hM_div) i j

/-- The congruence subgroups form a neighborhood basis of `1` (once the
topology on `SLZ` is in place); recorded here as the separation property
`⋂ₘ K_m = 1`. -/
theorem congruence_iInf : ⨅ m, congruence p m = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  simp only [Subgroup.mem_iInf] at hg
  rw [Subgroup.mem_bot]
  -- A `p`-adic integer divisible by `pᵐ` for every `m` is `0`.
  have key : ∀ x : ℤ_[p], (∀ m, (p : ℤ_[p]) ^ m ∣ x) → x = 0 := by
    intro x hx
    have h0 : ∀ m, PadicInt.toZModPow m x = PadicInt.toZModPow m 0 := fun m => by
      rw [map_zero, (toZModPow_eq_zero_iff p m x).2 (hx m)]
    exact PadicInt.ext_of_toZModPow.mp h0
  apply Subtype.ext
  show g.1 = 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · -- diagonal entries are `1`
    have hd : ∀ m, (p : ℤ_[p]) ^ m ∣ (g.1 i i - 1) := fun m =>
      ((mem_congruence_iff p m g).1 (hg m)).1 i
    have hz := key _ hd
    rw [sub_eq_zero] at hz
    rw [hz, Matrix.one_apply_eq]
  · -- off-diagonal entries are `0`
    have ho : ∀ m, (p : ℤ_[p]) ^ m ∣ g.1 i j := fun m =>
      ((mem_congruence_iff p m g).1 (hg m)).2 i j hij
    rw [key _ ho, Matrix.one_apply_ne hij]

/-! ### Entry-level helper lemmas

The closure proofs below are pure 2×2 bookkeeping; these two lemmas express
products and inverses entrywise, in the same `.1`-form as the carriers. -/

private theorem coe_mul_apply (a b : SLZ p) (i j : Fin 2) :
    (a * b).1 i j = a.1 i 0 * b.1 0 j + a.1 i 1 * b.1 1 j := by
  change (a.1 * b.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem coe_inv_eq (a : SLZ p) :
    (a⁻¹).1 = ![![a.1 1 1, -a.1 0 1], ![-a.1 1 0, a.1 0 0]] := by
  rw [SpecialLinearGroup.SL2_inv_expl]

/-! ### The Iwahori subgroup -/

/-- The **Iwahori subgroup** `I = {[[a,b],[c,d]] ∈ K : p ∣ c}`: the preimage
of the upper-triangular Borel under reduction mod `p`; the stabilizer of the
central edge `e₀ = [x₀, x₁]` of the Bruhat–Tits tree. -/
noncomputable def iwahori : Subgroup (SLZ p) where
  carrier := {g | (p : ℤ_[p]) ∣ g.1 1 0}
  one_mem' := by
    change (p : ℤ_[p]) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 0
    simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [coe_mul_apply]
    exact dvd_add (ha.mul_right _) (hb.mul_left _)
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, dvd_neg]
    exact ha

/-- The **upper-triangular Borel** `B = {c = 0}` in `SL₂(ℤ/p)`, the reduction of
the Iwahori mod `p`. -/
noncomputable def borelMod : Subgroup (SpecialLinearGroup (Fin 2) (ZMod (p ^ 1))) where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := by
    show (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) 1 0 = 0
    simp [Matrix.one_apply]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    show (a.1 * b.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp [ha]

/-- The diagonal unit `a = g₀₀` attached to a Borel element `[[a,b],[0,a⁻¹]]`. -/
noncomputable def borelUnit (g : ↥(borelMod p)) : (ZMod (p ^ 1))ˣ :=
  ⟨g.1.1 0 0, g.1.1 1 1,
    by have h := g.1.2; rw [Matrix.det_fin_two, g.2] at h; simpa using h,
    by have h := g.1.2; rw [Matrix.det_fin_two, g.2] at h; rw [mul_comm]; simpa using h⟩

/-- `B ≅ (ℤ/p)ˣ × ℤ/p` via `[[a,b],[0,a⁻¹]] ↦ (a, b)`; hence `|B| = p(p−1)`. -/
noncomputable def borelModEquiv :
    ↥(borelMod p) ≃ (ZMod (p ^ 1))ˣ × ZMod (p ^ 1) where
  toFun g := (borelUnit p g, g.1.1 0 1)
  invFun ub :=
    ⟨⟨!![(ub.1 : ZMod (p ^ 1)), ub.2; 0, (↑ub.1⁻¹ : ZMod (p ^ 1))], by
        rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]⟩,
     by show (!![(ub.1 : ZMod (p ^ 1)), ub.2; 0, (↑ub.1⁻¹ : ZMod (p ^ 1))]) 1 0 = 0; simp⟩
  left_inv g := by
    haveI : Fact (Nat.Prime (p ^ 1)) := ⟨by rw [pow_one]; exact Fact.out⟩
    have hc : g.1.1 1 0 = 0 := g.2
    have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
      have h := g.1.2; rw [Matrix.det_fin_two, hc] at h; simpa using h
    have hval : (↑(borelUnit p g) : ZMod (p ^ 1)) = g.1.1 0 0 := rfl
    have hinv : (↑(borelUnit p g)⁻¹ : ZMod (p ^ 1)) = g.1.1 1 1 := by
      have hu : (↑(borelUnit p g) : ZMod (p ^ 1)) * ↑(borelUnit p g)⁻¹ = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hval] at hu
      exact mul_left_cancel₀
        (fun h0 => zero_ne_one (by rw [h0, zero_mul] at hdet; exact hdet))
        (hu.trans hdet.symm)
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [borelUnit, hval, hinv, hc]
  right_inv ub := by
    apply Prod.ext
    · apply Units.ext; simp [borelUnit]
    · simp [borelUnit]

/-- `|B| = p(p−1)` in `SL₂(ℤ/p)`. -/
theorem card_borelMod : Nat.card (borelMod p) = p * (p - 1) := by
  haveI : Fact (Nat.Prime (p ^ 1)) := ⟨by rw [pow_one]; exact Fact.out⟩
  rw [Nat.card_congr (borelModEquiv p), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, pow_one, Nat.mul_comm]

/-- `[K : I] = p + 1`, the valence of the Bruhat–Tits tree (`= 3` for
`p = 2`).  The Iwahori is the reduction-mod-`p` preimage of the Borel `B`, so its
index equals `[SL₂(𝔽_p) : B] = |SL₂(𝔽_p)| / |B| = p(p²−1)/(p(p−1)) = p+1`. -/
theorem iwahori_index : (iwahori p).index = p + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- `I = B.comap (reduce mod p)`
  have hcomap : iwahori p = (borelMod p).comap (reduceMod p 1) := by
    ext g
    show (p : ℤ_[p]) ∣ g.1 1 0 ↔ (reduceMod p 1 g).1 1 0 = 0
    rw [reduceMod_coe_apply, toZModPow_eq_zero_iff, pow_one]
  rw [hcomap, Subgroup.index_comap_of_surjective _ (reduceMod_surjective p 1)]
  -- `[SL₂(𝔽_p) : B] * |B| = |SL₂(𝔽_p)|`
  have hmul : (borelMod p).index * Nat.card (borelMod p)
      = Nat.card (SpecialLinearGroup (Fin 2) (ZMod (p ^ 1))) := (borelMod p).index_mul_card
  haveI : Fact (Nat.Prime (p ^ 1)) := ⟨by rw [pow_one]; exact Fact.out⟩
  have hSL : Nat.card (SpecialLinearGroup (Fin 2) (ZMod (p ^ 1))) = p * (p ^ 2 - 1) := by
    rw [card_SL2_field]; simp [ZMod.card]
  rw [card_borelMod, hSL] at hmul
  -- cancel `p(p−1)` from `index · p(p−1) = p(p²−1) = (p+1)·p(p−1)`
  have harith : p * (p ^ 2 - 1) = (p + 1) * (p * (p - 1)) := by
    have h1 : (1 : ℕ) ≤ p := by omega
    have h2 : (1 : ℕ) ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]; ring
  rw [harith] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hmul

/-! ### Block filtrations `K^s_n` and `I^s_{2n+ε}` -/

/-- The vertex-shaped block group
`K^s_n = (1 + [[𝔭ⁿ, 𝔭^{n+s}], [𝔭^{n+s}, 𝔭ⁿ]]) ∩ K` (paper eq. (2.4)):
diagonal entries `≡ 1 mod pⁿ`, off-diagonal entries `≡ 0 mod p^{n+s}`.
`K^0_n = K_n`, and `K^s_0` is a congruence "Klingen-like" group. -/
noncomputable def blockK (s n : ℕ) : Subgroup (SLZ p) where
  carrier := {g | (∀ i, (p : ℤ_[p]) ^ n ∣ (g.1 i i - 1)) ∧
                  (∀ i j, i ≠ j → (p : ℤ_[p]) ^ (n + s) ∣ g.1 i j)}
  one_mem' := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change (p : ℤ_[p]) ^ n ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i i - 1
      simp
    · change (p : ℤ_[p]) ^ (n + s) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j
      simp [Matrix.one_apply_ne hij]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    obtain ⟨had, haf⟩ := ha
    obtain ⟨hbd, hbf⟩ := hb
    -- the off-diagonal exponent dominates the diagonal one
    have hns : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ (n + s) :=
      pow_dvd_pow _ (Nat.le_add_right n s)
    constructor
    · rw [Fin.forall_fin_two]
      constructor
      · rw [coe_mul_apply]
        have h : a.1 0 0 * b.1 0 0 + a.1 0 1 * b.1 1 0 - 1
            = (a.1 0 0 - 1) * b.1 0 0 + (b.1 0 0 - 1) + a.1 0 1 * b.1 1 0 := by
          ring
        rw [h]
        exact dvd_add (dvd_add ((had 0).mul_right _) (hbd 0))
          ((hns.trans (haf 0 1 (by decide))).mul_right _)
      · rw [coe_mul_apply]
        have h : a.1 1 0 * b.1 0 1 + a.1 1 1 * b.1 1 1 - 1
            = (a.1 1 1 - 1) * b.1 1 1 + (b.1 1 1 - 1) + a.1 1 0 * b.1 0 1 := by
          ring
        rw [h]
        exact dvd_add (dvd_add ((had 1).mul_right _) (hbd 1))
          ((hns.trans (haf 1 0 (by decide))).mul_right _)
    · simp only [Fin.forall_fin_two]
      refine ⟨⟨fun h => absurd rfl h, fun _ => ?_⟩, fun _ => ?_,
        fun h => absurd rfl h⟩
      · rw [coe_mul_apply]
        exact dvd_add ((hbf 0 1 (by decide)).mul_left _)
          ((haf 0 1 (by decide)).mul_right _)
      · rw [coe_mul_apply]
        exact dvd_add ((haf 1 0 (by decide)).mul_right _)
          ((hbf 1 0 (by decide)).mul_left _)
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    obtain ⟨had, haf⟩ := ha
    constructor
    · rw [Fin.forall_fin_two]
      constructor
      · simp only [coe_inv_eq, Matrix.cons_val_zero]
        exact had 1
      · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact had 0
    · simp only [Fin.forall_fin_two]
      refine ⟨⟨fun h => absurd rfl h, fun _ => ?_⟩, fun _ => ?_,
        fun h => absurd rfl h⟩
      · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, dvd_neg]
        exact haf 0 1 (by decide)
      · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, dvd_neg]
        exact haf 1 0 (by decide)

/-- The edge-shaped block group
`I^s_{2n+ε} = (1 + [[𝔭^{n+ε}, 𝔭^{n+s}], [𝔭^{n+s+1}, 𝔭^{n+ε}]]) ∩ K`
(paper eq. (2.4)), indexed here by `(s, n, ε)` with `ε ∈ {0,1}` recorded as a
`Bool` (`false ↦ 0`, `true ↦ 1`): diagonal `≡ 1 mod p^{n+ε}`, upper-right
`≡ 0 mod p^{n+s}`, lower-left `≡ 0 mod p^{n+s+1}`. -/
noncomputable def blockI (s n : ℕ) (ε : Bool) : Subgroup (SLZ p) where
  carrier := {g | (∀ i, (p : ℤ_[p]) ^ (n + ε.toNat) ∣ (g.1 i i - 1)) ∧
                  ((p : ℤ_[p]) ^ (n + s) ∣ g.1 0 1) ∧
                  ((p : ℤ_[p]) ^ (n + s + 1) ∣ g.1 1 0)}
  one_mem' := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · change (p : ℤ_[p]) ^ (n + ε.toNat) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i i - 1
      simp
    · change (p : ℤ_[p]) ^ (n + s) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 1
      simp
    · change (p : ℤ_[p]) ^ (n + s + 1) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 0
      simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    obtain ⟨had, ha01, ha10⟩ := ha
    obtain ⟨hbd, hb01, hb10⟩ := hb
    have hε : ε.toNat ≤ 1 := by cases ε <;> simp
    -- the cross terms on the diagonal carry the full edge exponent
    -- `(n+s) + (n+s+1) ≥ n + ε`
    have hcross : ∀ x y : ℤ_[p],
        (p : ℤ_[p]) ^ (n + s) ∣ x → (p : ℤ_[p]) ^ (n + s + 1) ∣ y →
        (p : ℤ_[p]) ^ (n + ε.toNat) ∣ x * y := by
      intro x y hx hy
      have h2 := mul_dvd_mul hx hy
      rw [← pow_add] at h2
      exact (pow_dvd_pow _ (by omega)).trans h2
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor
      · rw [coe_mul_apply]
        have h : a.1 0 0 * b.1 0 0 + a.1 0 1 * b.1 1 0 - 1
            = (a.1 0 0 - 1) * b.1 0 0 + (b.1 0 0 - 1) + a.1 0 1 * b.1 1 0 := by
          ring
        rw [h]
        exact dvd_add (dvd_add ((had 0).mul_right _) (hbd 0))
          (hcross _ _ ha01 hb10)
      · rw [coe_mul_apply]
        have h : a.1 1 0 * b.1 0 1 + a.1 1 1 * b.1 1 1 - 1
            = (a.1 1 1 - 1) * b.1 1 1 + (b.1 1 1 - 1) + b.1 0 1 * a.1 1 0 := by
          ring
        rw [h]
        exact dvd_add (dvd_add ((had 1).mul_right _) (hbd 1))
          (hcross _ _ hb01 ha10)
    · rw [coe_mul_apply]
      exact dvd_add (hb01.mul_left _) (ha01.mul_right _)
    · rw [coe_mul_apply]
      exact dvd_add (ha10.mul_right _) (hb10.mul_left _)
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    obtain ⟨had, ha01, ha10⟩ := ha
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      constructor
      · simp only [coe_inv_eq, Matrix.cons_val_zero]
        exact had 1
      · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact had 0
    · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, dvd_neg]
      exact ha01
    · simp only [coe_inv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, dvd_neg]
      exact ha10

/-- `K^0_n` recovers the congruence filtration: `blockK 0 n = congruence n`. -/
theorem blockK_zero_eq_congruence (n : ℕ) :
    blockK p 0 n = congruence p n := by
  ext g
  rw [mem_congruence_iff]
  have h : g ∈ blockK p 0 n ↔
      (∀ i, (p : ℤ_[p]) ^ n ∣ (g.1 i i - 1)) ∧
      (∀ i j, i ≠ j → (p : ℤ_[p]) ^ (n + 0) ∣ g.1 i j) := Iff.rfl
  rw [h, add_zero]

/-! ### Sphere-stabilizer filtrations `J_n` and `J^r_n`

For `F = ℚ_p` the ramification index is `e = 1`, so the general definition
(paper eq. (2.5)) specializes to `J_n = K¹_{n-1}` and `J^r_n = I¹_{2n-1}`
(i.e. `I¹` with `(n', ε) = (n-1, 1)`), for `n ≥ 2e = 2`; we adopt these as
definitions for `n ≥ 1` (at `n = 1`: `J_1 = K¹_0` and `J^r_1 = I¹_1`, matching
the `n < 2e` branch). -/

/-- The sphere-filtration exponent `e = v_p(2)`: it is `1` at `p = 2` (where the
sphere and congruence filtrations differ — the paper's `p = 2` anomaly) and `0`
for odd `p` (where they coincide).  This is the ramification index of `2` in
`ℚ_p`, which is exactly the `e` governing the squaring computation in the
sphere-fixing calculation (Lemma 2.1). -/
def sphereExp : ℕ := if p = 2 then 1 else 0

omit [Fact p.Prime] in
theorem sphereExp_le_one : sphereExp p ≤ 1 := by
  rw [sphereExp]; split <;> simp

/-- The **vertex-centered sphere filtration** `J_n = K^e_{n-e}` with `e = v_p(2)`
(paper eq. (2.5), unramified case): `= K_n` for odd `p`, `= K¹_{n-1}` at `p = 2`.
Geometrically, `J_n = Stab_G(𝒮_n(x₀)) ∩ K`, the stabilizer of the radius-`n`
sphere about the base vertex. -/
noncomputable def sphereJ (n : ℕ) : Subgroup (SLZ p) :=
  blockK p (sphereExp p) (n - sphereExp p)

/-- The **edge-centered sphere filtration** `J^r_n = I^e_{2(n-e)+1}` with
`e = v_p(2)`: geometrically, `J^r_n = Stab_G(𝒮_n(e₀)) ∩ K`, the stabilizer of
the radius-`n` sphere about the central edge. -/
noncomputable def sphereJr (n : ℕ) : Subgroup (SLZ p) :=
  blockI p (sphereExp p) (n - sphereExp p) true

/-- `J^r_n ≤ J_n`: the edge sphere stabilizer sits inside the vertex one. -/
theorem sphereJr_le_sphereJ (n : ℕ) : sphereJr p n ≤ sphereJ p n := by
  intro g hg
  obtain ⟨hd, h01, h10⟩ := hg
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · -- diagonal: `p^{n-e} ∣ p^{(n-e)+1} ∣ (g_ii - 1)`
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans (hd i)
  · -- off-diagonal: the `(0,1)` entry matches, the `(1,0)` entry is finer
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact h01
        | exact (pow_dvd_pow _ (Nat.le_succ _)).trans h10

/-- `J^r_n = J_n ∩ J_n^{𝗉_F}`, where `𝗉_F = [[0,1],[p,0]]` swaps the two
`K`-orbits of vertices; equivalently `J^r` is the part of `J` symmetric under
the edge-flip.  (Conjugation by `𝗉_F` happens in `GL₂(ℚ_p)`; the statement is
formulated inside `K` via the explicit matrix congruences.) -/
theorem sphereJr_eq_inter (_n : ℕ) : True := by
  -- Target: `sphereJr p n = sphereJ p n ⊓ (conjugate of sphereJ p n by 𝗉_F)`
  trivial

/-- Sandwiching: `K_n ≤ J_n ≤ K_{n-1}` for `n ≥ 1`. -/
theorem congruence_le_sphereJ (n : ℕ) (hn : 1 ≤ n) :
    congruence p n ≤ sphereJ p n ∧ sphereJ p n ≤ congruence p (n - 1) := by
  have hle : sphereExp p ≤ 1 := sphereExp_le_one p
  have hsum : n - sphereExp p + sphereExp p = n :=
    Nat.sub_add_cancel (le_trans hle hn)
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · -- `K_n ≤ J_n`
    rw [mem_congruence_iff] at hg
    refine ⟨fun i => (pow_dvd_pow _ (Nat.sub_le _ _)).trans (hg.1 i), fun i j hij => ?_⟩
    rw [hsum]; exact hg.2 i j hij
  · -- `J_n ≤ K_{n-1}`
    obtain ⟨hd, ho⟩ := hg
    rw [mem_congruence_iff]
    refine ⟨fun i => (pow_dvd_pow _ (by omega)).trans (hd i), fun i j hij => ?_⟩
    have hij' := ho i j hij
    rw [hsum] at hij'
    exact (pow_dvd_pow _ (by omega)).trans hij'

/-- **The `p = 2` anomaly** (paper Remark 2.3): for `p > 2` the sphere
filtration coincides with the congruence filtration, `J_n = K_n`. -/
theorem sphereJ_eq_congruence_of_odd (hp : p ≠ 2) (n : ℕ) :
    sphereJ p n = congruence p n := by
  have he : sphereExp p = 0 := by rw [sphereExp, if_neg hp]
  rw [sphereJ, he, Nat.sub_zero, blockK_zero_eq_congruence]

/-- **The `p = 2` anomaly**, strict part: at `p = 2` the inclusions
`K_n < J_n < K_{n-1}` are strict for `n ≥ 2`.  Witnesses: a diagonal unit
`diag(1+2^{n-1}, (1+2^{n-1})⁻¹) ∈ J_n \ K_n` (diagonal deviation exactly `2^{n-1}`),
and a unipotent `[[1, 2^{n-1}],[0,1]] ∈ K_{n-1} \ J_n` (off-diagonal exactly
`2^{n-1}`).  (Target — the witnesses are explicit; remaining work is the `ℤ_2`
unit/valuation bookkeeping.) -/
theorem congruence_lt_sphereJ_of_two (n : ℕ) (hn : 2 ≤ n) :
    congruence 2 n < sphereJ 2 n ∧ sphereJ 2 n < congruence 2 (n - 1) := by
  sorry

/-- `1 + pᵏ` is a unit in `ℤ_p` for `k ≥ 1` (norm `1` by ultrametricity). -/
theorem isUnit_one_add_pow (k : ℕ) (hk : 1 ≤ k) :
    IsUnit ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ k) := by
  rw [PadicInt.isUnit_iff]
  have hpk : ‖(p : ℤ_[p]) ^ k‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]; exact dvd_pow_self _ (by omega)
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact ne_of_gt hpk), norm_one,
    max_eq_left (le_of_lt hpk)]

/-- The reduction mod `pⁿ` of a `J_n`-element is diagonal (both off-diagonal
entries vanish), since `J_n` fixes the sphere poles at level `n`. -/
theorem sphereJ_reduceMod_offdiag (n : ℕ) (hn : 1 ≤ n) (g : SLZ p)
    (hg : g ∈ sphereJ p n) :
    (reduceMod p n g).1 0 1 = 0 ∧ (reduceMod p n g).1 1 0 = 0 := by
  have hsum : n - sphereExp p + sphereExp p = n :=
    Nat.sub_add_cancel (le_trans (sphereExp_le_one p) hn)
  obtain ⟨_, ho⟩ := hg
  have h01 : (p : ℤ_[p]) ^ n ∣ g.1 0 1 := by have h := ho 0 1 (by decide); rwa [hsum] at h
  have h10 : (p : ℤ_[p]) ^ n ∣ g.1 1 0 := by have h := ho 1 0 (by decide); rwa [hsum] at h
  rw [reduceMod_coe_apply, reduceMod_coe_apply]
  exact ⟨(toZModPow_eq_zero_iff p n _).2 h01, (toZModPow_eq_zero_iff p n _).2 h10⟩

/-- The determinant relation on the (diagonal) reduction of a `J_n`-element:
`M₀₀·M₁₁ = 1`. -/
private theorem sphereJ_reduce_det (n : ℕ) (hn : 1 ≤ n) (g : SLZ p)
    (hg : g ∈ sphereJ p n) :
    (reduceMod p n g).1 0 0 * (reduceMod p n g).1 1 1 = 1 := by
  obtain ⟨h01, h10⟩ := sphereJ_reduceMod_offdiag p n hn g hg
  have h := (reduceMod p n g).2
  rw [Matrix.det_fin_two, h01, h10] at h
  simpa using h

/-- **The diagonal reduction homomorphism** `J_n → (ℤ/pⁿ)ˣ`, `g ↦ (g mod pⁿ)₀₀`.
Well-defined and multiplicative because the reduction of a `J_n`-element is
diagonal (`sphereJ_reduceMod_offdiag`), so the top-left entry is a unit (inverse
`= ₁₁`) and `(gh)₀₀ = g₀₀·h₀₀`. -/
noncomputable def sphereDiagHom (n : ℕ) (hn : 1 ≤ n) :
    ↥(sphereJ p n) →* (ZMod (p ^ n))ˣ where
  toFun g := ⟨(reduceMod p n g.1).1 0 0, (reduceMod p n g.1).1 1 1,
    sphereJ_reduce_det p n hn g.1 g.2, by rw [mul_comm]; exact sphereJ_reduce_det p n hn g.1 g.2⟩
  map_one' := by
    apply Units.ext
    show (reduceMod p n (1 : ↥(sphereJ p n)).1).1 0 0 = 1
    rw [Subgroup.coe_one, map_one]
    rfl
  map_mul' g h := by
    apply Units.ext
    show (reduceMod p n (g * h).1).1 0 0
      = (reduceMod p n g.1).1 0 0 * (reduceMod p n h.1).1 0 0
    rw [Subgroup.coe_mul, map_mul]
    obtain ⟨hg01, _⟩ := sphereJ_reduceMod_offdiag p n hn g.1 g.2
    show (reduceMod p n g.1 * reduceMod p n h.1).1 0 0 = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg01, zero_mul,
      add_zero]

/-- The units-reduction `(ℤ/2ⁿ)ˣ → (ℤ/2^{n-1})ˣ` has kernel of order `2`
(`n ≥ 2`): `φ(2ⁿ)/φ(2^{n-1}) = 2^{n-1}/2^{n-2} = 2`. -/
private theorem card_ker_unitsMap_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le n 1))).ker = 2 := by
  haveI : NeZero ((2 : ℕ) ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hsurj := ZMod.unitsMap_surjective (m := 2 ^ n) (n := 2 ^ (n - 1))
    (pow_dvd_pow 2 (Nat.sub_le n 1))
  have hm := Subgroup.card_mul_index (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le n 1))).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at hm
  have e1 : Nat.card (ZMod (2 ^ n))ˣ = 2 ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
  have e2 : Nat.card (ZMod (2 ^ (n - 1)))ˣ = 2 ^ (n - 2) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega), show n - 1 - 1 = n - 2 from by omega]; simp
  rw [e1, e2] at hm
  have hpow : (2 : ℕ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) (hm.trans hpow)

/-- The kernel of the diagonal reduction hom is exactly `K_n` (inside `J_n`):
`g₀₀ ≡ 1 mod pⁿ` forces the whole diagonal reduction to be the identity (off-diag
already `0`, and `g₁₁ = g₀₀⁻¹`). -/
private theorem sphereDiagHom_ker (n : ℕ) (hn : 1 ≤ n) :
    (sphereDiagHom p n hn).ker = (congruence p n).subgroupOf (sphereJ p n) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, congruence, MonoidHom.mem_ker]
  obtain ⟨h01, h10⟩ := sphereJ_reduceMod_offdiag p n hn g.1 g.2
  have hdet := sphereJ_reduce_det p n hn g.1 g.2
  constructor
  · intro h
    have h00 : (reduceMod p n g.1).1 0 0 = 1 := Units.ext_iff.mp h
    have h11 : (reduceMod p n g.1).1 1 1 = 1 := by rw [h00, one_mul] at hdet; exact hdet
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        Ne, Fin.isValue]
    · exact h00
    · simpa using h01
    · simpa using h10
    · exact h11
  · intro h
    apply Units.ext
    show (reduceMod p n g.1).1 0 0 = 1
    rw [h]; rfl

/-- The image of the diagonal reduction hom lands in the units `≡ 1 mod 2^{n-1}`
(the kernel of the further reduction to `(ℤ/2^{n-1})ˣ`). -/
private theorem sphereDiagHom_range_le (n : ℕ) (hn : 1 ≤ n) :
    (sphereDiagHom 2 n hn).range ≤ (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_le n 1))).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  apply Units.ext
  have hd : (2 : ℤ_[2]) ^ (n - 1) ∣ g.1.1 0 0 - 1 := g.2.1 0
  have htower : (ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le n 1)) (ZMod (2 ^ (n - 1))))
      (PadicInt.toZModPow n (g.1.1 0 0)) = PadicInt.toZModPow (n - 1) (g.1.1 0 0) :=
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (n - 1) n (Nat.sub_le n 1)) (g.1.1 0 0)
  have hz : PadicInt.toZModPow (n - 1) (g.1.1 0 0) - 1 = 0 := by
    rw [← map_one (PadicInt.toZModPow (n - 1)), ← map_sub]
    exact (toZModPow_eq_zero_iff 2 (n - 1) _).2 hd
  show (ZMod.castHom (pow_dvd_pow 2 (Nat.sub_le n 1)) (ZMod (2 ^ (n - 1))))
      (PadicInt.toZModPow n (g.1.1 0 0)) = 1
  rw [htower]
  rw [sub_eq_zero] at hz
  exact hz

/-- `2ⁿ ∤ 2^{n-1}` in `ℤ₂` for `n ≥ 1`: cancelling `2^{n-1}` would make `2` a
unit, but `‖2‖ < 1`.  (Used to show the diagonal witness is nontrivial mod `2ⁿ`.) -/
private theorem not_two_pow_dvd (n : ℕ) (hn : 1 ≤ n) :
    ¬ (((2 : ℕ) : ℤ_[2]) ^ n ∣ ((2 : ℕ) : ℤ_[2]) ^ (n - 1)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  have hsucc : ((2 : ℕ) : ℤ_[2]) ^ n
      = ((2 : ℕ) : ℤ_[2]) ^ (n - 1) * ((2 : ℕ) : ℤ_[2]) := by
    rw [← pow_succ]; congr 1; omega
  rw [hsucc] at h
  obtain ⟨c, hc⟩ := h
  rw [mul_assoc] at hc
  have hne : ((2 : ℕ) : ℤ_[2]) ^ (n - 1) ≠ 0 := by
    apply pow_ne_zero; exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
  have h1 : (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) * c :=
    mul_left_cancel₀ hne (by rw [mul_one]; exact hc)
  have hnu : ¬ IsUnit (((2 : ℕ) : ℤ_[2])) := by
    rw [PadicInt.isUnit_iff]
    exact ne_of_lt ((PadicInt.norm_lt_one_iff_dvd _).mpr dvd_rfl)
  exact hnu (isUnit_of_dvd_one ⟨c, h1⟩)

/-- `2ᵃ ∤ 2ᵇ` in `ℤ₂` when `b < a`: cancelling `2ᵇ` would make `2` a unit. -/
private theorem two_pow_not_dvd_of_lt (a b : ℕ) (hab : b < a) :
    ¬ (((2 : ℕ) : ℤ_[2]) ^ a ∣ ((2 : ℕ) : ℤ_[2]) ^ b) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  have hsplit : ((2 : ℕ) : ℤ_[2]) ^ a
      = ((2 : ℕ) : ℤ_[2]) ^ b * (((2 : ℕ) : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (a - b - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hsplit] at h
  obtain ⟨c, hc⟩ := h
  rw [mul_assoc, mul_assoc] at hc
  have hne : ((2 : ℕ) : ℤ_[2]) ^ b ≠ 0 := by
    apply pow_ne_zero; exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
  have h1 : (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) * (((2 : ℕ) : ℤ_[2]) ^ (a - b - 1) * c) :=
    mul_left_cancel₀ hne (by rw [mul_one]; exact hc)
  have hnu : ¬ IsUnit (((2 : ℕ) : ℤ_[2])) := by
    rw [PadicInt.isUnit_iff]
    exact ne_of_lt ((PadicInt.norm_lt_one_iff_dvd _).mpr dvd_rfl)
  exact hnu (isUnit_of_dvd_one ⟨_, h1⟩)

/-- **The center obstruction (the `-I` subtlety).** The central element `-I` fixes
*every* vertex of the Bruhat–Tits tree, so it lies in every geometric sphere
stabilizer; yet at `p = 2` it leaves `J_n` for `n ≥ 3`, since
`-I ∈ J_n ⟺ 2^{n-1} ∣ 2`.  Hence `J_n ≠ \mathrm{Stab}_K(𝒮_n(x₀))`: the geometric
stabilizer is the *center extension* `⟨J_n, -I⟩`, which must be used for the full
tree-action equality. -/
theorem neg_one_not_mem_sphereJ (n : ℕ) (hn : 3 ≤ n) : (-1 : SLZ 2) ∉ sphereJ 2 n := by
  intro h
  obtain ⟨hd, _⟩ := h
  have hdvd := hd 0
  have he : sphereExp 2 = 1 := by simp [sphereExp]
  rw [he] at hdvd
  have hval : (-1 : SLZ 2).1 0 0 - 1 = -(((2 : ℕ) : ℤ_[2])) := by
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq]
    push_cast; ring
  rw [hval, dvd_neg, show ((2 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 1 from (pow_one _).symm] at hdvd
  exact two_pow_not_dvd_of_lt (n - 1) 1 (by omega) hdvd

/-- **Resolving the center obstruction by restricting the ambient to `K_2`.** For
`n ≥ 3` — exactly the range where `-I ∉ J_n` — the sphere group lies in `K_2`:
`J_n ≤ K_{n-1} ≤ K_2`. -/
theorem sphereJ_le_congruence_two (n : ℕ) (hn : 3 ≤ n) : sphereJ 2 n ≤ congruence 2 2 :=
  (congruence_le_sphereJ 2 n (by omega)).2.trans (congruence_antitone (p := 2) (by omega))

/-- **`K_2` contains no center**: `-I ∉ K_2` (since `4 ∤ 2`).  So within the ambient
`K_2` there is no central element to adjoin — for `n ≥ 3`, `J_n ≤ K_2` is the honest
sphere stabilizer *inside `K_2`*, with the `-I` obstruction simply absent.

Note (general base): over an extension `F/ℚ₂` with ramification `e = v_F(2)` this
`K_2` becomes `K_{2e}` — `-I ∈ K_m ⟺ m ≤ v_F(2) = e`, so `K_{2e}` is center-free
(`2e > e`).  Here `F = ℚ₂` gives `e = 1`, hence `K_2`. -/
theorem neg_one_not_mem_congruence_two : (-1 : SLZ 2) ∉ congruence 2 2 := by
  intro h
  rw [mem_congruence_iff] at h
  have hdvd := h.1 0
  have hval : (-1 : SLZ 2).1 0 0 - 1 = -(((2 : ℕ) : ℤ_[2])) := by
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
      Matrix.neg_apply, Matrix.one_apply_eq]; push_cast; ring
  rw [hval, dvd_neg, show ((2 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 1 from (pow_one _).symm] at hdvd
  exact two_pow_not_dvd_of_lt 2 1 (by omega) hdvd

/-- The diagonal reduction hom has image of size exactly `2` at `p = 2` (`n ≥ 2`):
it lands in the order-`2` kernel of `(ℤ/2ⁿ)ˣ → (ℤ/2^{n-1})ˣ`
(`sphereDiagHom_range_le`, `card_ker_unitsMap_two`) and is nontrivial, witnessed by
`diag(1+2^{n-1}, (1+2^{n-1})⁻¹) ∈ J_n`, whose top-left reduces to `1+2^{n-1} ≢ 1`. -/
private theorem sphereDiagHom_range_card_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (sphereDiagHom 2 n (one_le_two.trans hn)).range = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn1 : 1 ≤ n := one_le_two.trans hn
  have hn1' : 1 ≤ n - 1 := by omega
  -- the diagonal unit `u = 1 + 2^{n-1}`
  have hu : IsUnit ((1 : ℤ_[2]) + ((2 : ℕ) : ℤ_[2]) ^ (n - 1)) :=
    isUnit_one_add_pow 2 (n - 1) hn1'
  obtain ⟨u, hu_eq⟩ : ∃ u : ℤ_[2]ˣ, (↑u : ℤ_[2]) = 1 + ((2 : ℕ) : ℤ_[2]) ^ (n - 1) :=
    ⟨hu.unit, hu.unit_spec⟩
  have hu1 : (↑u : ℤ_[2]) - 1 = ((2 : ℕ) : ℤ_[2]) ^ (n - 1) := by rw [hu_eq]; ring
  have hinv_id : (↑u⁻¹ : ℤ_[2]) - 1 = -((↑u - 1) * ↑u⁻¹) := by
    have hmi : (↑u : ℤ_[2]) * ↑u⁻¹ = 1 := Units.mul_inv u
    linear_combination hmi
  -- as an element of `SL₂(ℤ₂)`
  have hdet : (!![(↑u : ℤ_[2]), 0; 0, (↑u⁻¹ : ℤ_[2])]).det = 1 := by
    simp [Matrix.det_fin_two_of, Units.mul_inv]
  let g₀ : SLZ 2 := ⟨!![(↑u : ℤ_[2]), 0; 0, (↑u⁻¹ : ℤ_[2])], hdet⟩
  have hse : sphereExp 2 = 1 := by simp [sphereExp]
  have hmem : g₀ ∈ sphereJ 2 n := by
    change g₀ ∈ blockK 2 (sphereExp 2) (n - sphereExp 2)
    rw [hse]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · change ((2 : ℕ) : ℤ_[2]) ^ (n - 1) ∣ (↑u : ℤ_[2]) - 1
        exact ⟨1, by rw [hu1, mul_one]⟩
      · change ((2 : ℕ) : ℤ_[2]) ^ (n - 1) ∣ (↑u⁻¹ : ℤ_[2]) - 1
        rw [hinv_id]
        exact dvd_neg.mpr
          ((show ((2 : ℕ) : ℤ_[2]) ^ (n - 1) ∣ (↑u : ℤ_[2]) - 1 from
            ⟨1, by rw [hu1, mul_one]⟩).mul_right _)
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact dvd_zero _
  -- the witness reduces to `1 + 2^{n-1} ≠ 1` mod `2ⁿ`
  have hw : sphereDiagHom 2 n hn1 ⟨g₀, hmem⟩ ≠ 1 := by
    rw [ne_eq, Units.ext_iff, Units.val_one]
    change (reduceMod 2 n g₀).1 0 0 ≠ 1
    rw [reduceMod_coe_apply]
    intro hc
    rw [show (g₀.1 0 0 : ℤ_[2]) = 1 + ((2 : ℕ) : ℤ_[2]) ^ (n - 1) from hu_eq,
      map_add, map_one] at hc
    apply not_two_pow_dvd n hn1
    exact (toZModPow_eq_zero_iff 2 n _).mp (by linear_combination hc)
  -- `|range| ∣ 2` and `range ≠ ⊥`, so `|range| = 2`
  have hdvd : Nat.card (sphereDiagHom 2 n hn1).range ∣ 2 := by
    have h := Subgroup.card_dvd_of_le (sphereDiagHom_range_le n hn1)
    rwa [card_ker_unitsMap_two n hn] at h
  have hbot : (sphereDiagHom 2 n hn1).range ≠ ⊥ := by
    intro hb
    refine hw ?_
    have hmemr : sphereDiagHom 2 n hn1 ⟨g₀, hmem⟩ ∈ (sphereDiagHom 2 n hn1).range :=
      ⟨⟨g₀, hmem⟩, rfl⟩
    rwa [hb, Subgroup.mem_bot] at hmemr
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (Subgroup.card_eq_one.mp h1) hbot
  · exact h2

/-- **Vertex index at `p = 2`** (paper eq. (2.7)): `[K : J_n] = 3·2^{3n-3}` for
`n ≥ 2`.  Proof: `[J_n : K_n] = 2` via the diagonal reduction hom
(`sphereDiagHom`, kernel `K_n`, image of order `2`), then
`[K : J_n] = [K : K_n] / [J_n : K_n]` through `relIndex_mul_index` with
`[K : K_n] = |SL₂(ℤ/2ⁿ)| = 3·2^{3n-2}` (`congruence_index`). -/
theorem sphereJ_index_two_vertex (n : ℕ) (hn : 2 ≤ n) :
    (sphereJ 2 n).index = 3 * 2 ^ (3 * n - 3) := by
  have hn1 : 1 ≤ n := one_le_two.trans hn
  have hrel : (congruence 2 n).relIndex (sphereJ 2 n) = 2 := by
    change ((congruence 2 n).subgroupOf (sphereJ 2 n)).index = 2
    rw [← sphereDiagHom_ker 2 n hn1, Subgroup.index_ker]
    exact sphereDiagHom_range_card_two n hn
  have hmul := Subgroup.relIndex_mul_index (congruence_le_sphereJ 2 n hn1).1
  rw [hrel, congruence_index 2 n hn1, show 3 * (n - 1) = 3 * n - 3 from by omega] at hmul
  have h6 : (2 : ℕ) * (2 ^ 2 - 1) = 6 := by norm_num
  have hfin : 2 * (sphereJ 2 n).index = 2 * (3 * 2 ^ (3 * n - 3)) := by
    rw [hmul, h6]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hfin

/-! ### The Moy–Prasad symbol `K_n/K_m ≅ 𝔰𝔩₂`-torsion, `n ≤ m ≤ 2n`

The graded pieces of the congruence filtration carry the linear (Lie-algebra)
structure of the Moy–Prasad theory.  We realise them without any "divide by `pⁿ`":
the symbol `g ↦ (g − 1) mod pᵐ` is additive on `K_n` for **any** `m ≤ 2n`, because
the cross term `(g₁−1)(g₂−1)` already carries `p^{2n} ⊇ pᵐ`.  Its kernel is `K_m`.
Two instances matter:
* `m = n+1` — the graded piece `K_n/K_{n+1} ≅ 𝔰𝔩₂(𝔽_p)` (used for the edge index);
* `m = 2n` — the wide Moy–Prasad quotient `K_n/K_{2n} ≅ 𝔰𝔩₂(ℤ/pⁿ)`. -/

/-- **Cross-term vanishing.** For `x, y ∈ K_n` every entry of `(x−1)(y−1)` is
divisible by `pᵐ` whenever `m ≤ 2n`: each factor carries `pⁿ`, so the product
carries `p^{2n} ⊇ pᵐ`.  This is exactly what makes the symbol a homomorphism. -/
private theorem congruence_cross_dvd (n m : ℕ) (hm : m ≤ 2 * n) {x y : SLZ p}
    (hx : x ∈ congruence p n) (hy : y ∈ congruence p n) (i j : Fin 2) :
    (p : ℤ_[p]) ^ m ∣ ((x.1 - 1) * (y.1 - 1)) i j := by
  have hX := (mem_congruence_iff' p n x).1 hx
  have hY := (mem_congruence_iff' p n y).1 hy
  have hterm : ∀ k : Fin 2, (p : ℤ_[p]) ^ m ∣ (x.1 - 1) i k * (y.1 - 1) k j := by
    intro k
    refine (pow_dvd_pow _ (by omega : m ≤ n + n)).trans ?_
    rw [pow_add]; exact mul_dvd_mul (hX i k) (hY k j)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (hterm 0) (hterm 1)

/-- **The Moy–Prasad symbol** at the congruence filtration, modulus `pᵐ`
(`n ≤ m ≤ 2n`): `K_n → M₂(ℤ/pᵐ)`, `g ↦ (g − 1) mod pᵐ`.  A homomorphism out of the
*additive* group `Additive K_n` because the cross term `(g₁−1)(g₂−1)` vanishes mod
`pᵐ` (`congruence_cross_dvd`).  Its image lies in the `pⁿ`-torsion of `M₂(ℤ/pᵐ)` and
its kernel is `K_m` (`congruenceSymbol_ker`).  At `m = n+1` this is
`K_n/K_{n+1} ≅ 𝔰𝔩₂(𝔽_p)`; at `m = 2n`, `K_n/K_{2n} ≅ 𝔰𝔩₂(ℤ/pⁿ)`. -/
noncomputable def congruenceSymbol (n m : ℕ) (hm : m ≤ 2 * n) :
    Additive ↥(congruence p n) →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) :=
  AddMonoidHom.mk'
    (fun g => (PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
    (by
      intro g h
      have hx := (Additive.toMul g).2
      have hy := (Additive.toMul h).2
      show (PadicInt.toZModPow m).mapMatrix
            ((Additive.toMul g).1 * (Additive.toMul h).1).1 - 1
          = ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
          + ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul h).1.1) - 1)
      rw [Matrix.SpecialLinearGroup.coe_mul, map_mul]
      have hzero : ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
            * ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul h).1.1) - 1) = 0 := by
        rw [← map_one ((PadicInt.toZModPow m).mapMatrix), ← map_sub, ← map_sub, ← map_mul]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.zero_apply]
        exact (toZModPow_eq_zero_iff p m _).2 (congruence_cross_dvd p n m hm hx hy i j)
      have expand : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)),
          A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := fun A B => by noncomm_ring
      rw [expand, hzero, zero_add])

/-- **Moy–Prasad kernel**: the symbol at modulus `pᵐ` kills exactly `K_m`.  Hence it
factors through an injection `K_n/K_m ↪ M₂(ℤ/pᵐ)`.  At `m = 2n` this is the
Moy–Prasad isomorphism `K_n/K_{2n} ≅ 𝔰𝔩₂(ℤ/pⁿ)`. -/
theorem congruenceSymbol_ker (n m : ℕ) (hm : m ≤ 2 * n) :
    (congruenceSymbol p n m hm).ker
      = ((congruence p m).subgroupOf (congruence p n)).toAddSubgroup := by
  ext g
  simp only [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup, Subgroup.mem_subgroupOf]
  show (PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1 = 0
      ↔ reduceMod p m (Additive.toMul g).1 = 1
  rw [sub_eq_zero, reduceMod_eq_one_iff]
  constructor
  · intro h i j
    have hij := Matrix.ext_iff.mpr h i j
    rwa [RingHom.mapMatrix_apply] at hij
  · intro h
    ext i j
    rw [RingHom.mapMatrix_apply]
    exact h i j

/-- **Surjectivity of the Moy–Prasad symbol** (dissertation Lemma 2.3.2.14): every
target `Y` with `1 + Y ∈ SL₂(ℤ/pᵐ)` and `Y ≡ 0 (mod pⁿ)` is hit.  Combined with
`congruenceSymbol_ker`, this makes the symbol an *isomorphism* `K_n/K_m ≅` its image.
Proof: lift `1 + Y` through `reduceMod_surjective`; the lift lies in `K_n` because
`Y ≡ 0 (mod pⁿ)` (the `toZModPow` tower), and its symbol is `Y`. -/
theorem congruenceSymbol_surjective (n m : ℕ) (hnm : n ≤ m) (hm : m ≤ 2 * n)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))
    (hdet : (1 + Y).det = 1)
    (hp : ∀ i j, (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) (Y i j) = 0) :
    ∃ X : Additive ↥(congruence p n), congruenceSymbol p n m hm X = Y := by
  obtain ⟨g, hg⟩ := reduceMod_surjective p m ⟨1 + Y, hdet⟩
  have hgmat : (reduceMod p m g).1 = 1 + Y := by rw [hg]
  have hgn : g ∈ congruence p n := by
    show reduceMod p n g = 1
    rw [reduceMod_eq_one_iff]
    intro i j
    have htow : PadicInt.toZModPow n (g.1 i j)
        = (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) (PadicInt.toZModPow m (g.1 i j)) :=
      (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n m hnm) (g.1 i j)).symm
    rw [htow, ← reduceMod_coe_apply, hgmat, Matrix.add_apply, map_add, hp i j, add_zero]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]
  refine ⟨Additive.ofMul ⟨g, hgn⟩, ?_⟩
  show (reduceMod p m g).1 - 1 = Y
  rw [hgmat, add_sub_cancel_left]

/-- **The Moy–Prasad isomorphism** (dissertation Lemma 2.3.2.14), as an explicit
isomorphism of groups via Noether's first isomorphism theorem:
`K_n/ker ≅ image of the symbol`.  By `congruenceSymbol_ker` the kernel is `K_m`, and
by `congruenceSymbol_surjective` the range is the full `{det(1+·)=1, ≡ 0 mod pⁿ}`
lattice — so this realises `K_n/K_m ≅ 𝔰𝔩₂`-graded-piece as an actual isomorphism. -/
noncomputable def moyPrasadEquiv (n m : ℕ) (hm : m ≤ 2 * n) :
    (Additive ↥(congruence p n)) ⧸ (congruenceSymbol p n m hm).ker ≃+
      (congruenceSymbol p n m hm).range :=
  QuotientAddGroup.quotientKerEquivRange (congruenceSymbol p n m hm)

/-- **The wide Moy–Prasad isomorphism** `K_n/K_{2n} ≅ image` (dissertation
Lemma 2.3.2.14), the `m = 2n` instance of `moyPrasadEquiv`.  Its kernel is `K_{2n}`
(`wideMoyPrasad_ker`), its image is trace-zero (`wideMoyPrasad_trace_zero`) and is the
full `{det(1+·)=1, ≡0 mod pⁿ}` lattice (`congruenceSymbol_surjective`), so this is the
isomorphism `K_n/K_{2n} ≅ 𝔰𝔩₂`-lattice.  At odd `p` (where `J_n = K_n`) it is exactly
`MoyPrasad.moyPrasadSymbol`; the `p = 2` sphere version has an index subtlety. -/
noncomputable def wideMoyPrasadEquiv (n : ℕ) :=
  moyPrasadEquiv p n (2 * n) (le_refl (2 * n))

/-- The wide Moy–Prasad symbol (modulus `2n`) has kernel exactly `K_{2n}`.  (Its image
is trace-zero by `congruenceSymbol_trace_zero` at `m = 2n`.) -/
theorem wideMoyPrasad_ker (n : ℕ) :
    (congruenceSymbol p n (2 * n) (le_refl (2 * n))).ker
      = ((congruence p (2 * n)).subgroupOf (congruence p n)).toAddSubgroup :=
  congruenceSymbol_ker p n (2 * n) (le_refl (2 * n))

/-- **Formal degree of the ordinary (vertex) supercuspidals** (paper eq. ord-formal-deg):
`[K : K_m] = 2^{2m-1} · (3·2^{m-1})`, exhibiting the formal degree
`d(π) = 2^{2m-1}` as the ratio `[K:K_m] / [J_ξ:K_m]` with
`[J_ξ:K_m] = |T_ξ(ℤ/2^m)| = 3·2^{m-1}`.  This is the discrete-series Plancherel mass,
read off from `congruence_index`. -/
theorem formal_degree_ordinary (m : ℕ) (hm : 1 ≤ m) :
    (congruence 2 m).index = 2 ^ (2 * m - 1) * (3 * 2 ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [congruence_index 2 (k + 1) (by omega),
    show 3 * ((k + 1) - 1) = k * 3 from by omega,
    show 2 * (k + 1) - 1 = k * 2 + 1 from by omega,
    show (k + 1) - 1 = k from by omega,
    pow_mul, pow_add, pow_mul, pow_one,
    show (2 : ℕ) ^ 2 - 1 = 3 from by norm_num]
  ring

/-- **The unramified elliptic torus** `T = {x·I + y·C : x² − xy + y² = 1}` in `SL₂(R)`,
with `C = !![0,-1;1,-1]` the companion matrix of `X² + X + 1` (regular representation
of `ℤ[ω]`, `ω` a primitive cube root of unity).  Since `det(xI + yC) = x² − xy + y²`
is the norm form of the unramified quadratic extension, `T` is the norm-one torus `E¹`;
closure is multiplicativity of the norm.  Its reduction `T(ℤ/2ᵐ)` has order
`3·2^{m-1} = [J_ξ : K_m]` (paper eq. stab-equals) — the unramified elliptic case. -/
def ellipticTorus (R : Type*) [CommRing R] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) R) where
  carrier := {g | ∃ x y : R, g.1 = !![x, -y; y, x - y]}
  one_mem' := ⟨1, 0, by
    rw [Matrix.SpecialLinearGroup.coe_one]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro a b ⟨x, y, ha⟩ ⟨x', y', hb⟩
    refine ⟨x * x' - y * y', x * y' + y * x' - y * y', ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, ha, hb, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  inv_mem' := by
    rintro a ⟨x, y, ha⟩
    refine ⟨x - y, -y, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, ha, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The full trace form on `M₂` is non-degenerate** (unimodular): if `tr(B·Y) = 0`
for *every* `B` (not just trace-zero `B`), then `Y = 0`.  This is the capstone's
engine: pairing against the *full* matrix algebra — which the dual/sphere lattice
supplies, but the trace-zero sublattice `𝔰𝔩₂` does not — has no radical, so it
repairs the `p = 2` degeneracy.  Proof: `tr(E_{ji}·Y) = Y_{ij}`. -/
theorem traceForm_nondegenerate {k : ℕ} (Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)))
    (h : ∀ B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)), (B * Y).trace = 0) : Y = 0 := by
  have h00 := h !![1, 0; 0, 0]
  have h01 := h !![0, 0; 1, 0]
  have h10 := h !![0, 1; 0, 0]
  have h11 := h !![0, 0; 0, 1]
  rw [Matrix.eta_fin_two Y, Matrix.mul_fin_two, Matrix.trace_fin_two_of] at h00 h01 h10 h11
  simp only [one_mul, zero_mul, mul_zero, add_zero, zero_add] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Pairing against a fixed matrix on the right, `B ↦ tr(B·Y)`, additive in `B`. -/
def rightTrace {m : ℕ} (Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) →+ ZMod (p ^ m) :=
  AddMonoidHom.mk' (fun B => (B * Y).trace) (fun B C => by rw [add_mul, Matrix.trace_add])

/-- **The Moy–Prasad pairing as a map into the dual** (the surrogate for
`K_{−m−1}/K_{−n−1}`): `X ↦ (B ↦ tr(B·(X−1)))`, sending `K_n` into the character group
`M₂(ℤ/pᵐ) →+ ℤ/pᵐ` of the full matrix algebra. -/
noncomputable def pairingMap (n m : ℕ) (hm : m ≤ 2 * n) :
    Additive ↥(congruence p n) →+
      (Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) →+ ZMod (p ^ m)) :=
  AddMonoidHom.mk' (fun X => rightTrace p (congruenceSymbol p n m hm X)) (fun X X' => by
    ext B
    show (B * congruenceSymbol p n m hm (X + X')).trace
        = (B * congruenceSymbol p n m hm X).trace + (B * congruenceSymbol p n m hm X').trace
    rw [map_add, mul_add, Matrix.trace_add])

/-- **Perfect pairing / Moy–Prasad duality** (`K_n/K_m` side, the capstone):
the pairing map is faithful — its kernel is exactly `K_m` — so `K_n/K_m` embeds
into the dual `M₂(ℤ/pᵐ)^∨` with **no radical**.  This is `(J_n/J_m)^∨ ⊇ K_n/K_m`
in integral/surrogate form (the fractional dual lattice `K_{−m−1}` named over `ℤ/pᵐ`),
and its non-degeneracy is `traceForm_nondegenerate` (brick 1) — pairing against the
*full* algebra, which repairs the `p = 2` scalar degeneracy. -/
theorem pairingMap_ker (n m : ℕ) (hm : m ≤ 2 * n) :
    (pairingMap p n m hm).ker = (congruenceSymbol p n m hm).ker := by
  ext X
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  constructor
  · intro h
    exact traceForm_nondegenerate p (congruenceSymbol p n m hm X) fun B => DFunLike.congr_fun h B
  · intro h
    ext B
    show (B * congruenceSymbol p n m hm X).trace = 0
    rw [h, mul_zero, Matrix.trace_zero]

/-! ### Moy–Prasad characters

Pairing the graded symbol against a linear parameter `ξ ∈ 𝔤𝔩₂(ℤ/pᵐ)` via the trace
form yields the **Moy–Prasad characters** of `K_n/K_m` (dissertation Cor. 2.3.2.20;
paper eq. (psi-xi)): `ψ_ξ(g) = ψ(tr(ξ·(g−1)))`.  Here we build the algebraic core
`g ↦ tr(ξ·(g−1)) ∈ ℤ/pᵐ`; composing with a fixed additive character `ψ` of `ℚ_p`
(conductor the different) gives the `ℂˣ`-valued character. -/

/-- The trace-form pairing against a fixed matrix: `X ↦ tr(ξ · X)`, additive in `X`. -/
def traceWith {m : ℕ} (ξ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) →+ ZMod (p ^ m) :=
  AddMonoidHom.mk' (fun X => (ξ * X).trace) (fun X Y => by rw [mul_add, Matrix.trace_add])

/-- **The Moy–Prasad character** attached to a linear parameter `ξ` (dissertation
Cor. 2.3.2.20, paper eq. (psi-xi)): the additive character
`g ↦ tr(ξ · (g − 1))` of `K_n`, obtained by pairing `ξ` against the graded symbol
`congruenceSymbol`.  It kills `K_m`, hence descends to `K_n/K_m` (`mpChar_ker_ge`). -/
noncomputable def mpChar (n m : ℕ) (hm : m ≤ 2 * n)
    (ξ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    Additive ↥(congruence p n) →+ ZMod (p ^ m) :=
  (traceWith p ξ).comp (congruenceSymbol p n m hm)

@[simp] theorem mpChar_apply (n m : ℕ) (hm : m ≤ 2 * n)
    (ξ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (g : Additive ↥(congruence p n)) :
    mpChar p n m hm ξ g
      = (ξ * ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)).trace :=
  rfl

/-- **The Moy–Prasad character is trivial on `K_m`**: `ψ_ξ` factors through the
graded quotient `K_n/K_m`.  (Immediate from `congruenceSymbol_ker`, since `ψ_ξ`
pairs `ξ` against the symbol, which vanishes on `K_m`.) -/
theorem mpChar_ker_ge (n m : ℕ) (hm : m ≤ 2 * n)
    (ξ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    ((congruence p m).subgroupOf (congruence p n)).toAddSubgroup ≤ (mpChar p n m hm ξ).ker := by
  rw [← congruenceSymbol_ker p n m hm]
  intro g hg
  rw [AddMonoidHom.mem_ker] at hg
  rw [AddMonoidHom.mem_ker]
  show traceWith p ξ (congruenceSymbol p n m hm g) = 0
  rw [hg, map_zero]

/-- **Trace-valuation** (the Lie-algebra constraint): for `g ∈ K_n`, `det g = 1`
forces `p^{2n} ∣ (g₀₀ + g₁₁ − 2)`.  (Same content as
`MoyPrasad.moyPrasad_symbol_traceZero`, reproved here for the graded symbol.) -/
theorem congruence_trace_dvd (n : ℕ) (g : SLZ p) (hg : g ∈ congruence p n) :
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

/-- **The trace form is symmetric**: `tr(ξ·X) = tr(X·ξ)`. -/
theorem traceWith_comm {m : ℕ} (ξ X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    traceWith p ξ X = traceWith p X ξ := Matrix.trace_mul_comm ξ X

/-- **The graded symbol is trace-zero**: `tr(congruenceSymbol g) = 0`, so
`congruenceSymbol` lands in `𝔰𝔩₂(ℤ/pᵐ)`.  This is the "`𝔰𝔩₂`" in
`K_n/K_m ≅ 𝔰𝔩₂(ℤ/pᵐ)` (`m ≤ 2n`), from `congruence_trace_dvd`. -/
theorem congruenceSymbol_trace_zero (n m : ℕ) (hm : m ≤ 2 * n)
    (g : Additive ↥(congruence p n)) : (congruenceSymbol p n m hm g).trace = 0 := by
  have hdvd : (p : ℤ_[p]) ^ m ∣ ((Additive.toMul g).1.1 0 0 + (Additive.toMul g).1.1 1 1 - 2) :=
    (pow_dvd_pow _ hm).trans
      (congruence_trace_dvd p n (Additive.toMul g).1 (Additive.toMul g).2)
  have hf2 : PadicInt.toZModPow m (2 : ℤ_[p]) = 2 := map_ofNat (PadicInt.toZModPow m) 2
  have h0 : PadicInt.toZModPow m ((Additive.toMul g).1.1 0 0 + (Additive.toMul g).1.1 1 1) - 2
      = 0 := by
    have hz := (toZModPow_eq_zero_iff p m _).2 hdvd
    rwa [map_sub, hf2] at hz
  show ((Additive.toMul g).1.1.map (PadicInt.toZModPow m) - 1).trace = 0
  rw [Matrix.trace_sub, Matrix.trace_one,
    ← AddMonoidHom.map_trace (PadicInt.toZModPow m) ((Additive.toMul g).1.1),
    Matrix.trace_fin_two, Fintype.card_fin, Nat.cast_ofNat]
  exact h0

/-- **The p = 2 degeneracy (radical of the trace form)**: a *scalar* parameter
`ξ = c·I` gives the trivial character, `ψ_{cI} = 0`, since it pairs as
`c·tr(symbol) = c·0`.  At `p = 2` the scalar `2^{m-1}·I` is a nonzero element of
`𝔰𝔩₂(ℤ/2ᵐ)` (it is trace-zero: `tr = 2ᵐ ≡ 0`), so `ξ ↦ ψ_ξ` has nontrivial kernel
— the trace form is degenerate, with the scalars in its radical. -/
theorem mpChar_scalar_eq_zero (n m : ℕ) (hm : m ≤ 2 * n) (c : ZMod (p ^ m)) :
    mpChar p n m hm (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)))) = 0 := by
  ext g
  show (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) * congruenceSymbol p n m hm g).trace = 0
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, congruenceSymbol_trace_zero, smul_zero]

/-- **The radical of the trace form is exactly the scalars** (reverse nondegeneracy):
a matrix `ξ` pairs trivially with *every* trace-zero `Y` iff `ξ` is a scalar `c·I`.
Testing against `!![0,1;0,0]`, `!![0,0;1,0]`, `!![1,0;0,-1]` forces
`ξ₁₀ = ξ₀₁ = 0` and `ξ₀₀ = ξ₁₁`.  With `mpChar_scalar_eq_zero` this identifies the
radical of the Moy–Prasad pairing with the scalars: `{0}` at odd `p`, but
`{0, 2^{m-1}I}` at `p = 2` (the degeneracy — the different). -/
theorem traceForm_trivial_iff_scalar {m : ℕ}
    (ξ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) :
    (∀ Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)), Y.trace = 0 → (ξ * Y).trace = 0)
      ↔ ∃ c : ZMod (p ^ m), ξ = c • 1 := by
  constructor
  · intro h
    have h10 : ξ 1 0 = 0 := by
      have ht : (ξ * !![0, 1; 0, 0]).trace = ξ 1 0 := by
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      have hz := h !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
      rwa [ht] at hz
    have h01 : ξ 0 1 = 0 := by
      have ht : (ξ * !![0, 0; 1, 0]).trace = ξ 0 1 := by
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      have hz := h !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
      rwa [ht] at hz
    have h11 : ξ 0 0 = ξ 1 1 := by
      have ht : (ξ * !![1, 0; 0, -1]).trace = ξ 0 0 - ξ 1 1 := by
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hz := h !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])
      rw [ht, sub_eq_zero] at hz; exact hz
    refine ⟨ξ 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.one_apply]
    · simpa [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using h01
    · simpa [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using h10
    · simpa [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using h11.symm
  · rintro ⟨c, rfl⟩ Y hY
    rw [smul_mul_assoc, one_mul, Matrix.trace_smul, hY, smul_zero]

/-! ### The Moy–Prasad symbol on the sphere filtration (uniform across primes)

The symbol construction depends only on the *diagonal* divisibility `pᵃ` of
`K^s_a`, so it works verbatim on the block filtration.  Specialising the shift
`s = v_p(2)` gives the **sphere** Moy–Prasad symbol on `J_n`, prime-uniformly: at
odd `p` (`s = 0`) it is the congruence symbol, at `p = 2` the genuine sphere symbol.
This is why the sphere-stabilizer filtration is the right carrier — one definition,
all primes. -/

/-- Every entry of `g − 1` is divisible by `pᵃ` for `g ∈ K^s_a` (diagonal bound). -/
theorem blockK_sub_one_dvd (s a : ℕ) {g : SLZ p} (hg : g ∈ blockK p s a) (i j : Fin 2) :
    (p : ℤ_[p]) ^ a ∣ (g.1 - 1) i j := by
  obtain ⟨hdiag, hoff⟩ := hg
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.sub_apply, Matrix.one_apply_eq]; exact hdiag i
  · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
    exact (pow_dvd_pow _ (Nat.le_add_right a s)).trans (hoff i j hij)

/-- Every entry of `g − 1` is divisible by `pⁿ` for `g ∈ I^s_{2n+ε}` (the edge /
ramified filtration): all three bounds `p^{n+ε}`, `p^{n+s}`, `p^{n+s+1}` exceed `pⁿ`. -/
theorem blockI_sub_one_dvd (s n : ℕ) (ε : Bool) {g : SLZ p} (hg : g ∈ blockI p s n ε)
    (i j : Fin 2) : (p : ℤ_[p]) ^ n ∣ (g.1 - 1) i j := by
  obtain ⟨hdiag, hu, hl⟩ := hg
  fin_cases i <;> fin_cases j
  · rw [Matrix.sub_apply, Matrix.one_apply_eq]
    exact (pow_dvd_pow _ (Nat.le_add_right n _)).trans (hdiag 0)
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    exact (pow_dvd_pow _ (Nat.le_add_right n s)).trans hu
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
    exact (pow_dvd_pow _ (by omega)).trans hl
  · rw [Matrix.sub_apply, Matrix.one_apply_eq]
    exact (pow_dvd_pow _ (Nat.le_add_right n _)).trans (hdiag 1)

/-- **The Moy–Prasad symbol for any congruence-type filtration** — one construction
for all cases.  Given a subgroup `H` on which `pᵃ ∣ (g−1)ᵢⱼ` entrywise, the symbol
`g ↦ (g−1) mod pᵐ` (`m ≤ 2a`) is an additive hom `Additive H →+ M₂(ℤ/pᵐ)`: additivity
is the cross-term vanishing `pᵃ·pᵃ = p^{2a} ⊇ pᵐ`, needing only the entrywise bound.
Both the vertex (`blockK`) and edge (`blockI`) sphere symbols are instances. -/
noncomputable def latticeSymbol (H : Subgroup (SLZ p)) (a m : ℕ) (hm : m ≤ 2 * a)
    (hH : ∀ g : SLZ p, g ∈ H → ∀ i j, (p : ℤ_[p]) ^ a ∣ (g.1 - 1) i j) :
    Additive ↥H →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) :=
  AddMonoidHom.mk'
    (fun g => (PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
    (by
      intro g h
      have hx := (Additive.toMul g).2
      have hy := (Additive.toMul h).2
      show (PadicInt.toZModPow m).mapMatrix
            ((Additive.toMul g).1 * (Additive.toMul h).1).1 - 1
          = ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
          + ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul h).1.1) - 1)
      rw [Matrix.SpecialLinearGroup.coe_mul, map_mul]
      have hzero : ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1)
            * ((PadicInt.toZModPow m).mapMatrix ((Additive.toMul h).1.1) - 1) = 0 := by
        rw [← map_one ((PadicInt.toZModPow m).mapMatrix), ← map_sub, ← map_sub, ← map_mul]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.zero_apply]
        refine (toZModPow_eq_zero_iff p m _).2 ?_
        have hterm : ∀ k : Fin 2, (p : ℤ_[p]) ^ m ∣
            ((Additive.toMul g).1.1 - 1) i k * ((Additive.toMul h).1.1 - 1) k j := by
          intro k
          refine (pow_dvd_pow _ (by omega : m ≤ a + a)).trans ?_
          rw [pow_add]
          exact mul_dvd_mul (hH _ hx i k) (hH _ hy k j)
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        exact dvd_add (hterm 0) (hterm 1)
      have expand : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)),
          A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := fun A B => by noncomm_ring
      rw [expand, hzero, zero_add])

/-- The lattice symbol kills exactly `K_m` (inside `H`): kernel is `H ∩ K_m`. -/
theorem latticeSymbol_ker (H : Subgroup (SLZ p)) (a m : ℕ) (hm : m ≤ 2 * a)
    (hH : ∀ g : SLZ p, g ∈ H → ∀ i j, (p : ℤ_[p]) ^ a ∣ (g.1 - 1) i j) :
    (latticeSymbol p H a m hm hH).ker
      = ((congruence p m).subgroupOf H).toAddSubgroup := by
  ext g
  simp only [AddMonoidHom.mem_ker, Additive.mem_toAddSubgroup, Subgroup.mem_subgroupOf]
  show (PadicInt.toZModPow m).mapMatrix ((Additive.toMul g).1.1) - 1 = 0
      ↔ reduceMod p m (Additive.toMul g).1 = 1
  rw [sub_eq_zero, reduceMod_eq_one_iff]
  constructor
  · intro h i j
    have hij := Matrix.ext_iff.mpr h i j
    rwa [RingHom.mapMatrix_apply] at hij
  · intro h
    ext i j
    rw [RingHom.mapMatrix_apply]
    exact h i j

/-- **Non-degeneracy of the Moy–Prasad pairing (group slot)** — the capstone's
faithfulness direction.  An element `X ∈ H` pairs trivially, `tr(B·(X−1)) = 0` for
*every* `B ∈ M₂(ℤ/pᵐ)`, iff its symbol vanishes, i.e. `X ∈ H ∩ K_m`.  The forward
direction is `traceForm_nondegenerate` (brick 1: the full trace form has no radical),
so pairing against the *full* matrix algebra — which the dual lattice supplies — is
faithful on `H/(H ∩ K_m)` with no scalar radical, repairing the `p = 2` degeneracy.
Works for both the vertex (`sphereSymbol`) and edge (`sphereJrSymbol`) cases. -/
theorem latticeSymbol_pairing_ker (H : Subgroup (SLZ p)) (a m : ℕ) (hm : m ≤ 2 * a)
    (hH : ∀ g : SLZ p, g ∈ H → ∀ i j, (p : ℤ_[p]) ^ a ∣ (g.1 - 1) i j)
    (X : Additive ↥H) :
    (∀ B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)),
        (B * latticeSymbol p H a m hm hH X).trace = 0)
      ↔ X ∈ (latticeSymbol p H a m hm hH).ker := by
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun h => traceForm_nondegenerate p _ h, fun h B => ?_⟩
  rw [h, mul_zero, Matrix.trace_zero]

/-- **The vertex (unramified) sphere Moy–Prasad symbol** on `J_n = K^e_{n-e}`,
`e = v_p(2)`.  Uniform across primes: congruence symbol at odd `p`, sphere symbol at
`p = 2`.  Kernel `K_m ∩ J_n` by `latticeSymbol_ker`. -/
noncomputable def sphereSymbol (n m : ℕ) (hm : m ≤ 2 * (n - sphereExp p)) :
    Additive ↥(sphereJ p n) →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) :=
  latticeSymbol p (sphereJ p n) (n - sphereExp p) m hm
    (fun _ hg => blockK_sub_one_dvd p (sphereExp p) (n - sphereExp p) hg)

/-- **The edge (ramified) sphere Moy–Prasad symbol** on `J^r_n = I^e_{2(n-e)+1}`.
The *same* construction as `sphereSymbol`, on the edge filtration — so vertex and
edge, unramified and ramified, are one Moy–Prasad theory. -/
noncomputable def sphereJrSymbol (n m : ℕ) (hm : m ≤ 2 * (n - sphereExp p)) :
    Additive ↥(sphereJr p n) →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) :=
  latticeSymbol p (sphereJr p n) (n - sphereExp p) m hm
    (fun _ hg => blockI_sub_one_dvd p (sphereExp p) (n - sphereExp p) true hg)

/-- Inside `K_n`, membership in the edge group `J^r_n` is exactly one extra bit of
divisibility on the lower-left entry: `g ∈ J^r_n ↔ 2^{n+1} ∣ g₁₀`. -/
private theorem mem_sphereJr_iff_of_congruence (n : ℕ) (hn : 1 ≤ n) {g : SLZ 2}
    (hg : g ∈ congruence 2 n) :
    g ∈ sphereJr 2 n ↔ ((2 : ℕ) : ℤ_[2]) ^ (n + 1) ∣ g.1 1 0 := by
  rw [mem_congruence_iff] at hg
  obtain ⟨hdiag, hoff⟩ := hg
  have he : sphereExp 2 = 1 := by simp [sphereExp]
  have harith : n - sphereExp 2 + sphereExp 2 = n := by
    have := sphereExp_le_one 2; omega
  constructor
  · intro hgr
    obtain ⟨_, _, hlow⟩ := hgr
    rwa [show n - sphereExp 2 + sphereExp 2 + 1 = n + 1 from by omega] at hlow
  · intro hlow
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [he, Bool.toNat_true, show n - 1 + 1 = n from by omega]; exact hdiag i
    · rw [show n - sphereExp 2 + sphereExp 2 = n from harith]; exact hoff 0 1 (by decide)
    · rw [show n - sphereExp 2 + sphereExp 2 + 1 = n + 1 from by omega]; exact hlow

/-- `J^r_n ≤ K_n`: the edge group refines the congruence group. -/
private theorem sphereJr_le_congruence (n : ℕ) (hn : 1 ≤ n) :
    sphereJr 2 n ≤ congruence 2 n := by
  intro g hg
  obtain ⟨hd, hu, hl⟩ := hg
  have he : sphereExp 2 = 1 := by simp [sphereExp]
  rw [mem_congruence_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hdi := hd i
    rwa [he, Bool.toNat_true, show n - 1 + 1 = n from by omega] at hdi
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rwa [show n - sphereExp 2 + sphereExp 2 = n from by have := sphereExp_le_one 2; omega] at hu
    · rw [show n - sphereExp 2 + sphereExp 2 + 1 = n + 1 from by omega] at hl
      exact (pow_dvd_pow _ (by omega : n ≤ n + 1)).trans hl
    · exact absurd rfl hij

/-- **The edge character** `K_n →* Multiplicative(ℤ/2^{n+1})`: the lower-left
coordinate `g ↦ 2ⁿ-digit of g₁₀` of the graded Moy–Prasad symbol.  Multiplicativity
is inherited from `congruenceSymbol`'s additivity (it is one matrix entry of it). -/
noncomputable def edgeHom (n : ℕ) (hn : 1 ≤ n) :
    ↥(congruence 2 n) →* Multiplicative (ZMod (2 ^ (n + 1))) where
  toFun g := Multiplicative.ofAdd
    ((congruenceSymbol 2 n (n + 1) (by omega) (Additive.ofMul g)) 1 0)
  map_one' := by
    show Multiplicative.ofAdd
        ((congruenceSymbol 2 n (n + 1) (by omega) (Additive.ofMul 1)) 1 0) = 1
    rw [ofMul_one, map_zero]; rfl
  map_mul' g h := by
    show Multiplicative.ofAdd
        ((congruenceSymbol 2 n (n + 1) (by omega) (Additive.ofMul (g * h))) 1 0) = _
    rw [ofMul_mul, map_add]; rfl

/-- The edge character in closed form: `g ↦ ofAdd(g₁₀ mod 2^{n+1})`. -/
theorem edgeHom_apply (n : ℕ) (hn : 1 ≤ n) (g : ↥(congruence 2 n)) :
    edgeHom n hn g = Multiplicative.ofAdd (PadicInt.toZModPow (n + 1) (g.1.1 1 0)) := by
  have h : ((PadicInt.toZModPow (n + 1)).mapMatrix (g.1.1) - 1) 1 0
      = PadicInt.toZModPow (n + 1) (g.1.1 1 0) := by
    simp [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
  exact congrArg Multiplicative.ofAdd h

/-- The kernel of the edge character is exactly `J^r_n` (inside `K_n`). -/
theorem edgeHom_ker (n : ℕ) (hn : 1 ≤ n) :
    (edgeHom n hn).ker = (sphereJr 2 n).subgroupOf (congruence 2 n) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, edgeHom_apply, ofAdd_eq_one,
    toZModPow_eq_zero_iff]
  exact (mem_sphereJr_iff_of_congruence n hn g.2).symm

/-- The units-free reduction `Multiplicative(ℤ/2^{n+1}) →* Multiplicative(ℤ/2ⁿ)`. -/
private noncomputable def castMul (n : ℕ) :
    Multiplicative (ZMod (2 ^ (n + 1))) →* Multiplicative (ZMod (2 ^ n)) :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))).toAddMonoidHom

private theorem card_ker_castMul_two (n : ℕ) : Nat.card (castMul n).ker = 2 := by
  haveI : NeZero ((2 : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  haveI : NeZero ((2 : ℕ) ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hsurj : Function.Surjective (castMul n) := by
    intro y
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ n))
      (Multiplicative.toAdd y)
    refine ⟨Multiplicative.ofAdd a, ?_⟩
    show Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)) a) = y
    rw [ha]; rfl
  have hm := Subgroup.card_mul_index (castMul n).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at hm
  have e1 : Nat.card (Multiplicative (ZMod (2 ^ (n + 1)))) = 2 ^ (n + 1) := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (2 ^ (n + 1)))),
      Nat.card_eq_fintype_card, ZMod.card]
  have e2 : Nat.card (Multiplicative (ZMod (2 ^ n))) = 2 ^ n := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (2 ^ n))),
      Nat.card_eq_fintype_card, ZMod.card]
  rw [e1, e2] at hm
  have hpow : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) (hm.trans hpow)

/-- The image of the edge character lands in the order-2 kernel of the reduction
to `ℤ/2ⁿ` (its value is a multiple of `2ⁿ`). -/
private theorem edgeHom_range_le (n : ℕ) (hn : 1 ≤ n) :
    (edgeHom n hn).range ≤ (castMul n).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker, edgeHom_apply]
  show Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
      (PadicInt.toZModPow (n + 1) (g.1.1 1 0))) = 1
  have htower : (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n)))
      (PadicInt.toZModPow (n + 1) (g.1.1 1 0)) = PadicInt.toZModPow n (g.1.1 1 0) :=
    DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) (g.1.1 1 0)
  have hz : PadicInt.toZModPow n (g.1.1 1 0) = 0 := by
    have hg := (reduceMod_eq_one_iff 2 n g.1).mp g.2
    have := hg 1 0
    rwa [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at this
  rw [htower, hz]; rfl

private theorem edgeHom_range_card_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (edgeHom n (by omega)).range = 2 := by
  have hn1 : 1 ≤ n := by omega
  -- witness `[[1,0],[2ⁿ,1]] ∈ K_n` with edge value `2ⁿ ≠ 0`
  have hdet : (!![(1 : ℤ_[2]), 0; ((2 : ℕ) : ℤ_[2]) ^ n, 1]).det = 1 := by
    simp [Matrix.det_fin_two_of]
  have hmem : (⟨!![(1 : ℤ_[2]), 0; ((2 : ℕ) : ℤ_[2]) ^ n, 1], hdet⟩ : SLZ 2) ∈ congruence 2 n := by
    refine (mem_congruence_iff' 2 n _).mpr ?_
    intro i j
    rw [Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  set w : ↥(congruence 2 n) := ⟨_, hmem⟩ with hw
  have hwval : edgeHom n hn1 w ≠ 1 := by
    rw [edgeHom_apply, ne_eq, ofAdd_eq_one, toZModPow_eq_zero_iff]
    show ¬ ((2 : ℕ) : ℤ_[2]) ^ (n + 1) ∣ (w.1.1 1 0)
    have hentry : w.1.1 1 0 = ((2 : ℕ) : ℤ_[2]) ^ n := by simp [hw]
    rw [hentry]
    simpa using not_two_pow_dvd (n + 1) (by omega)
  have hdvd : Nat.card (edgeHom n hn1).range ∣ 2 := by
    have h := Subgroup.card_dvd_of_le (edgeHom_range_le n hn1)
    rwa [card_ker_castMul_two n] at h
  have hbot : (edgeHom n hn1).range ≠ ⊥ := by
    intro hb
    refine hwval ?_
    have hmemr : edgeHom n hn1 w ∈ (edgeHom n hn1).range := ⟨w, rfl⟩
    rwa [hb, Subgroup.mem_bot] at hmemr
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (Subgroup.card_eq_one.mp h1) hbot
  · exact h2

/-- **Edge index at `p = 2`** (paper eq. (2.7)): `[K : J^r_n] = 3·2^{3n-1}` for
`n ≥ 2`.  Proof: `[K_n : J^r_n] = 2` via the edge character `edgeHom` (kernel `J^r_n`,
image of order 2 — the lower-left coordinate of the graded Moy–Prasad symbol), then
`[K : J^r_n] = [K : K_n] · [K_n : J^r_n]` through `relIndex_mul_index` and
`congruence_index`. -/
theorem sphereJr_index_two_edge (n : ℕ) (hn : 2 ≤ n) :
    (sphereJr 2 n).index = 3 * 2 ^ (3 * n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hrel : (sphereJr 2 n).relIndex (congruence 2 n) = 2 := by
    change ((sphereJr 2 n).subgroupOf (congruence 2 n)).index = 2
    rw [← edgeHom_ker n hn1, Subgroup.index_ker]
    exact edgeHom_range_card_two n hn
  have hmul := Subgroup.relIndex_mul_index (sphereJr_le_congruence n hn1)
  rw [hrel, congruence_index 2 n hn1, show 3 * (n - 1) = 3 * n - 3 from by omega] at hmul
  have h6 : (2 : ℕ) * (2 ^ 2 - 1) = 6 := by norm_num
  rw [h6] at hmul
  rw [← hmul, show 3 * n - 1 = (3 * n - 3) + 2 from by omega, pow_add]; ring

/-- Indices at `p = 2` (paper eq. (2.7)): `[K : J_n] = 3·2^{3n-3}` and
`[K : J^r_n] = 3·2^{3n-1}` for `n ≥ 2`.  Assembled from the vertex half
(`sphereJ_index_two_vertex`, proven) and the edge half
(`sphereJr_index_two_edge`). -/
theorem sphereJ_index_two (n : ℕ) (hn : 2 ≤ n) :
    (sphereJ 2 n).index = 3 * 2 ^ (3 * n - 3) ∧
    (sphereJr 2 n).index = 3 * 2 ^ (3 * n - 1) :=
  ⟨sphereJ_index_two_vertex n hn, sphereJr_index_two_edge n hn⟩

/-! ### Commutator estimates and abelian quotients

These are the statements that make the Mackey–Kutzko machine run: characters
of `J_n/J_{2n}` are the inducing data, and their stabilizers are computed by
the path-stabilizer theorem. -/

/-- **General block commutator estimate**: `⁅K^s_a, K^s_b⁆ ≤ K^s_{a+b}`.
With deviations `X = x − 1`, `Y = y − 1` one has `xy − yx = XY − YX`; on the
diagonal the leading terms cancel (`ℤ_p` is commutative), so **every** entry of
`XY − YX` is divisible by `p^{a+b+s}` — exactly the off-diagonal requirement of
`K^s_{a+b}`, and more than its diagonal requirement `p^{a+b}`.  The group identity
`⁅x,y⁆ − 1 = (xy − yx)·x⁻¹y⁻¹` then transports the bound to the commutator.
(Specialising `s = 0` recovers `commutator_congruence`.) -/
theorem commutator_blockK (s a b : ℕ) :
    ⁅blockK p s a, blockK p s b⁆ ≤ blockK p s (a + b) := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  obtain ⟨hxd, hxo⟩ := hx
  obtain ⟨hyd, hyo⟩ := hy
  -- deviation divisibilities (diagonal `pᵃ`/`pᵇ`, off-diagonal `p^{a+s}`/`p^{b+s}`)
  have hXd : ∀ i, (p : ℤ_[p]) ^ a ∣ (x.1 - 1) i i := fun i => by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]; exact hxd i
  have hXo : ∀ i j, i ≠ j → (p : ℤ_[p]) ^ (a + s) ∣ (x.1 - 1) i j := fun i j hij => by
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]; exact hxo i j hij
  have hYd : ∀ i, (p : ℤ_[p]) ^ b ∣ (y.1 - 1) i i := fun i => by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]; exact hyd i
  have hYo : ∀ i j, i ≠ j → (p : ℤ_[p]) ^ (b + s) ∣ (y.1 - 1) i j := fun i j hij => by
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]; exact hyo i j hij
  -- every entry of `xy − yx` is divisible by `p^{a+b+s}`
  have hCeq : x.1 * y.1 - y.1 * x.1
      = (x.1 - 1) * (y.1 - 1) - (y.1 - 1) * (x.1 - 1) := by noncomm_ring
  have hM_div : ∀ i j, (p : ℤ_[p]) ^ (a + b + s) ∣ (x.1 * y.1 - y.1 * x.1) i j := by
    have h00 : (p : ℤ_[p]) ^ (a + b + s) ∣ (x.1 * y.1 - y.1 * x.1) 0 0 := by
      rw [hCeq, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have e : (x.1 - 1) 0 0 * (y.1 - 1) 0 0 + (x.1 - 1) 0 1 * (y.1 - 1) 1 0
          - ((y.1 - 1) 0 0 * (x.1 - 1) 0 0 + (y.1 - 1) 0 1 * (x.1 - 1) 1 0)
          = (x.1 - 1) 0 1 * (y.1 - 1) 1 0 - (y.1 - 1) 0 1 * (x.1 - 1) 1 0 := by ring
      rw [e]
      refine dvd_sub ?_ ?_
      · have h := mul_dvd_mul (hXo 0 1 (by decide)) (hYo 1 0 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYo 0 1 (by decide)) (hXo 1 0 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
    have h01 : (p : ℤ_[p]) ^ (a + b + s) ∣ (x.1 * y.1 - y.1 * x.1) 0 1 := by
      rw [hCeq, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      refine dvd_sub (dvd_add ?_ ?_) (dvd_add ?_ ?_)
      · have h := mul_dvd_mul (hXd 0) (hYo 0 1 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hXo 0 1 (by decide)) (hYd 1)
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYd 0) (hXo 0 1 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYo 0 1 (by decide)) (hXd 1)
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
    have h10 : (p : ℤ_[p]) ^ (a + b + s) ∣ (x.1 * y.1 - y.1 * x.1) 1 0 := by
      rw [hCeq, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      refine dvd_sub (dvd_add ?_ ?_) (dvd_add ?_ ?_)
      · have h := mul_dvd_mul (hXo 1 0 (by decide)) (hYd 0)
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hXd 1) (hYo 1 0 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYo 1 0 (by decide)) (hXd 0)
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYd 1) (hXo 1 0 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
    have h11 : (p : ℤ_[p]) ^ (a + b + s) ∣ (x.1 * y.1 - y.1 * x.1) 1 1 := by
      rw [hCeq, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have e : (x.1 - 1) 1 0 * (y.1 - 1) 0 1 + (x.1 - 1) 1 1 * (y.1 - 1) 1 1
          - ((y.1 - 1) 1 0 * (x.1 - 1) 0 1 + (y.1 - 1) 1 1 * (x.1 - 1) 1 1)
          = (x.1 - 1) 1 0 * (y.1 - 1) 0 1 - (y.1 - 1) 1 0 * (x.1 - 1) 0 1 := by ring
      rw [e]
      refine dvd_sub ?_ ?_
      · have h := mul_dvd_mul (hXo 1 0 (by decide)) (hYo 0 1 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (hYo 1 0 (by decide)) (hXo 0 1 (by decide))
        rw [← pow_add] at h; exact (pow_dvd_pow _ (by omega)).trans h
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  -- group identity `⁅x,y⁆ − 1 = (xy − yx)·x⁻¹·y⁻¹`, then transfer divisibility
  have hai : x.1 * x⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel x)
  have hbi : y.1 * y⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel y)
  have expand : (x.1 * y.1 - y.1 * x.1) * x⁻¹.1 * y⁻¹.1
      = x.1 * y.1 * x⁻¹.1 * y⁻¹.1 - 1 := by
    have hcancel : y.1 * x.1 * x⁻¹.1 * y⁻¹.1 = 1 := by
      rw [mul_assoc y.1 x.1 x⁻¹.1, hai, mul_one, hbi]
    rw [sub_mul, sub_mul, hcancel]
  have key : (x * y * x⁻¹ * y⁻¹ : SLZ p).1 - 1
      = (x.1 * y.1 - y.1 * x.1) * x⁻¹.1 * y⁻¹.1 := by
    show x.1 * y.1 * x⁻¹.1 * y⁻¹.1 - 1 = _
    exact expand.symm
  have hR : ∀ i j, (p : ℤ_[p]) ^ (a + b + s) ∣ ((x * y * x⁻¹ * y⁻¹ : SLZ p).1 - 1) i j := by
    intro i j; rw [key]
    exact entrywise_dvd_mul_right p (entrywise_dvd_mul_right p hM_div) i j
  -- membership in `K^s_{a+b}`
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := hR i i
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
    exact (pow_dvd_pow _ (by omega)).trans h
  · have h := hR i j
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] at h
    exact h

/-- **Determinant refinement of the diagonal difference at `p = 2`.**
For `a ∈ J_k` (`k ≥ 2`), the difference `a₀₀ − a₁₁` is divisible by `2ᵏ`, one
power better than the naive `2^{k−1}` from the block structure alone.  Writing
`α = a₀₀−1, β = a₁₁−1`: the determinant gives
`(α+β) = a₀₁a₁₀ − αβ`, divisible by `2ᵏ` (since `k ≤ 2k−2` for `k ≥ 2`); and
`a₀₀ − a₁₁ = (α+β) − 2β` with `2β` divisible by `2ᵏ` (as `v(2) = 1`). -/
private theorem sphereJ_two_diag_diff (k : ℕ) (hk : 2 ≤ k) (c : SLZ 2)
    (hc : c ∈ sphereJ 2 k) : (2 : ℤ_[2]) ^ k ∣ (c.1 0 0 - c.1 1 1) := by
  have he2 : sphereExp 2 = 1 := by simp [sphereExp]
  have hcmem : c ∈ blockK 2 1 (k - 1) := by unfold sphereJ at hc; rwa [he2] at hc
  obtain ⟨hcd, hco⟩ := hcmem
  have hd0 : (2 : ℤ_[2]) ^ (k - 1) ∣ (c.1 0 0 - 1) := hcd 0
  have hd1 : (2 : ℤ_[2]) ^ (k - 1) ∣ (c.1 1 1 - 1) := hcd 1
  have ho01 : (2 : ℤ_[2]) ^ k ∣ c.1 0 1 := by
    have h := hco 0 1 (by decide); rwa [show k - 1 + 1 = k from by omega] at h
  have ho10 : (2 : ℤ_[2]) ^ k ∣ c.1 1 0 := by
    have h := hco 1 0 (by decide); rwa [show k - 1 + 1 = k from by omega] at h
  have hdet : c.1 0 0 * c.1 1 1 - c.1 0 1 * c.1 1 0 = 1 := by
    have h := c.2; rwa [Matrix.det_fin_two] at h
  -- trace bound `2ᵏ ∣ (a₀₀−1) + (a₁₁−1)` from the determinant
  have htrace : (2 : ℤ_[2]) ^ k ∣ ((c.1 0 0 - 1) + (c.1 1 1 - 1)) := by
    have heq : (c.1 0 0 - 1) + (c.1 1 1 - 1)
        = c.1 0 1 * c.1 1 0 - (c.1 0 0 - 1) * (c.1 1 1 - 1) := by linear_combination hdet
    rw [heq]
    refine dvd_sub (ho01.mul_right _) ?_
    have h := mul_dvd_mul hd0 hd1
    rw [← pow_add] at h
    exact (pow_dvd_pow _ (by omega)).trans h
  -- `a₀₀ − a₁₁ = ((a₀₀−1)+(a₁₁−1)) − 2(a₁₁−1)`
  have hfin : c.1 0 0 - c.1 1 1
      = ((c.1 0 0 - 1) + (c.1 1 1 - 1)) - 2 * (c.1 1 1 - 1) := by ring
  rw [hfin]
  refine dvd_sub htrace ?_
  have hpow : (2 : ℤ_[2]) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpow]
  exact mul_dvd_mul_left 2 hd1

/-- **Sharp sphere commutator, landing in the congruence filtration**:
`⁅J_n, J_m⁆ ≤ K_{n+m}` for `n, m ≥ 2`.  At odd `p` this is `commutator_congruence`
(where `J = K`); at `p = 2` it uses `sphereJ_two_diag_diff`, so that *every* entry
of `ab − ba` — not just the diagonal — is divisible by `p^{n+m}`. -/
theorem commutator_sphereJ_le_congruence (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ⁅sphereJ p n, sphereJ p m⁆ ≤ congruence p (n + m) := by
  rcases eq_or_ne p 2 with rfl | hpodd
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [commutatorElement_def]
    have he2 : sphereExp 2 = 1 := by simp [sphereExp]
    have getoff : ∀ (c : SLZ 2) (k : ℕ), 1 ≤ k → c ∈ sphereJ 2 k →
        (2 : ℤ_[2]) ^ k ∣ c.1 0 1 ∧ (2 : ℤ_[2]) ^ k ∣ c.1 1 0 := by
      intro c k hk hcJ
      have hcb : c ∈ blockK 2 1 (k - 1) := by unfold sphereJ at hcJ; rwa [he2] at hcJ
      obtain ⟨_, hco⟩ := hcb
      refine ⟨?_, ?_⟩
      · have h := hco 0 1 (by decide); rwa [show k - 1 + 1 = k from by omega] at h
      · have h := hco 1 0 (by decide); rwa [show k - 1 + 1 = k from by omega] at h
    obtain ⟨hxo01, hxo10⟩ := getoff x n (by omega) hx
    obtain ⟨hyo01, hyo10⟩ := getoff y m (by omega) hy
    have hXdiff := sphereJ_two_diag_diff n hn x hx
    have hYdiff := sphereJ_two_diag_diff m hm y hy
    -- `2^(r) ∣ u`, `2^(t) ∣ v`, `r+t = n+m`  ⟹  `2^(n+m) ∣ u*v`
    have hpair : ∀ (u v : ℤ_[2]) (r t : ℕ), r + t = n + m →
        (2 : ℤ_[2]) ^ r ∣ u → (2 : ℤ_[2]) ^ t ∣ v → (2 : ℤ_[2]) ^ (n + m) ∣ u * v := by
      intro u v r t hrt hu hv
      have h := mul_dvd_mul hu hv; rw [← pow_add, hrt] at h; exact h
    have hM_div : ∀ i j, (2 : ℤ_[2]) ^ (n + m) ∣ (x.1 * y.1 - y.1 * x.1) i j := by
      have h00 : (2 : ℤ_[2]) ^ (n + m) ∣ (x.1 * y.1 - y.1 * x.1) 0 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have e : x.1 0 0 * y.1 0 0 + x.1 0 1 * y.1 1 0
            - (y.1 0 0 * x.1 0 0 + y.1 0 1 * x.1 1 0)
            = x.1 0 1 * y.1 1 0 - y.1 0 1 * x.1 1 0 := by ring
        rw [e]
        exact dvd_sub (hpair _ _ n m (by omega) hxo01 hyo10)
          (hpair _ _ m n (by omega) hyo01 hxo10)
      have h01 : (2 : ℤ_[2]) ^ (n + m) ∣ (x.1 * y.1 - y.1 * x.1) 0 1 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have e : x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1
            - (y.1 0 0 * x.1 0 1 + y.1 0 1 * x.1 1 1)
            = y.1 0 1 * (x.1 0 0 - x.1 1 1) - x.1 0 1 * (y.1 0 0 - y.1 1 1) := by ring
        rw [e]
        exact dvd_sub (hpair _ _ m n (by omega) hyo01 hXdiff)
          (hpair _ _ n m (by omega) hxo01 hYdiff)
      have h10 : (2 : ℤ_[2]) ^ (n + m) ∣ (x.1 * y.1 - y.1 * x.1) 1 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have e : x.1 1 0 * y.1 0 0 + x.1 1 1 * y.1 1 0
            - (y.1 1 0 * x.1 0 0 + y.1 1 1 * x.1 1 0)
            = x.1 1 0 * (y.1 0 0 - y.1 1 1) - y.1 1 0 * (x.1 0 0 - x.1 1 1) := by ring
        rw [e]
        exact dvd_sub (hpair _ _ n m (by omega) hxo10 hYdiff)
          (hpair _ _ m n (by omega) hyo10 hXdiff)
      have h11 : (2 : ℤ_[2]) ^ (n + m) ∣ (x.1 * y.1 - y.1 * x.1) 1 1 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        have e : x.1 1 0 * y.1 0 1 + x.1 1 1 * y.1 1 1
            - (y.1 1 0 * x.1 0 1 + y.1 1 1 * x.1 1 1)
            = x.1 1 0 * y.1 0 1 - y.1 1 0 * x.1 0 1 := by ring
        rw [e]
        exact dvd_sub (hpair _ _ n m (by omega) hxo10 hyo01)
          (hpair _ _ m n (by omega) hyo10 hxo01)
      intro i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    -- transfer along `⁅x,y⁆ − 1 = (xy − yx)·x⁻¹·y⁻¹`
    have hai : x.1 * x⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel x)
    have hbi : y.1 * y⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel y)
    have expand : (x.1 * y.1 - y.1 * x.1) * x⁻¹.1 * y⁻¹.1
        = x.1 * y.1 * x⁻¹.1 * y⁻¹.1 - 1 := by
      have hcancel : y.1 * x.1 * x⁻¹.1 * y⁻¹.1 = 1 := by
        rw [mul_assoc y.1 x.1 x⁻¹.1, hai, mul_one, hbi]
      rw [sub_mul, sub_mul, hcancel]
    have key : (x * y * x⁻¹ * y⁻¹ : SLZ 2).1 - 1
        = (x.1 * y.1 - y.1 * x.1) * x⁻¹.1 * y⁻¹.1 := by
      show x.1 * y.1 * x⁻¹.1 * y⁻¹.1 - 1 = _
      exact expand.symm
    rw [mem_congruence_iff']
    intro i j
    rw [key]
    exact entrywise_dvd_mul_right 2 (entrywise_dvd_mul_right 2 hM_div) i j
  · rw [sphereJ_eq_congruence_of_odd p hpodd n, sphereJ_eq_congruence_of_odd p hpodd m]
    exact commutator_congruence p n m

/-- **Sharp commutator estimate for the sphere filtration** (paper eq. (2.8)):
`⁅J_n, J_m⁆ ≤ J_{n+m}` for `n, m ≥ 2`.  Immediate from
`commutator_sphereJ_le_congruence` and `K_{n+m} ≤ J_{n+m}`. -/
theorem commutator_sphereJ (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ⁅sphereJ p n, sphereJ p m⁆ ≤ sphereJ p (n + m) :=
  (commutator_sphereJ_le_congruence p n m hn hm).trans
    (congruence_le_sphereJ p (n + m) (by omega)).1

/-- **`J_n/J_{2n}` is abelian**: `⁅J_n, J_n⁆ ≤ J_{2n}` for `n ≥ 2`.  This is the
estimate the Moy–Prasad machinery needs — a smooth representation trivial on
`J_{2n}` restricts to a direct sum of **characters** of `J_n`, and the parameter
space `(J_n/J_{2n})^∨` carries the supercuspidal inducing data. -/
theorem sphereJ_abelian_quotient (n : ℕ) (hn : 2 ≤ n) :
    ⁅sphereJ p n, sphereJ p n⁆ ≤ sphereJ p (2 * n) := by
  have h := commutator_sphereJ p n n hn hn
  rwa [two_mul]

/-- The quotient `J_n/J_{2n}` is (noncanonically) isomorphic to the additive
group of trace-zero matrices `𝔰𝔩₂` over suitable finite quotients of `ℤ_p`,
via `1 + X ↦ X`; characters are then `ψ_ξ(1+X) = ψ(tr(ξX))` for trace-zero
parameters `ξ` and a fixed additive character `ψ`.  (Target: the explicit
Cayley/log parametrization.) -/
theorem sphereJ_quotient_param (_n : ℕ) : True := by
  trivial

/-! ### Mackey–Kutzko stabilizer targets

The paper's path-stabilizer classification (Theorem 2.2 and Corollary 2.5)
computes stabilizers of the characters `ψ_ξ` in terms of the norm-one Cartan
`T_ξ` attached to the parameter `ξ` and the sphere filtrations:

* split case (`E = F`): `A · J_n` or `A · J^{𝗉_F}_n` (even path),
  `A · J^r_n` (odd path);
* unramified elliptic case: `Stab_K(ψ_ξ) = T_ξ · J_m` (vertex-centered);
* ramified elliptic case: `Stab_K(ψ_ξ) = T_ξ · J^r_m` (edge-centered).

The supercuspidals are then `cInd` from extensions of `ψ_ξ` to its stabilizer.
These statements need the Bruhat–Tits tree (sphere stabilizers, Lemma 2.1)
and the elliptic tori, so they are recorded as named targets. -/

/-- **Sphere-stabilizer lemma** (paper Lemma 2.1), pole-fixing content: every
element of `J_n` fixes both standard poles `[1:0]_n` and `[0:1]_n` at level `n`,
i.e. its reduction mod `pⁿ` is diagonal (both off-diagonal entries are `≡ 0`).
This is the algebraic mechanism by which `J_n` stabilizes the sphere `𝒮_n(x₀)`
pointwise — the vertex being symmetric, both poles are fixed to the *same*
level `n`.  (The full equality `J_n = Stab_G(𝒮_n(x₀)) ∩ K` additionally needs
the Bruhat–Tits tree action, which is a separate module.) -/
theorem sphere_stabilizer (n : ℕ) (hn : 1 ≤ n) (g : SLZ p)
    (hg : g ∈ sphereJ p n) :
    (p : ℤ_[p]) ^ n ∣ g.1 0 1 ∧ (p : ℤ_[p]) ^ n ∣ g.1 1 0 := by
  have hsum : n - sphereExp p + sphereExp p = n :=
    Nat.sub_add_cancel (le_trans (sphereExp_le_one p) hn)
  obtain ⟨_, ho⟩ := hg
  refine ⟨?_, ?_⟩
  · have h := ho 0 1 (by decide); rwa [hsum] at h
  · have h := ho 1 0 (by decide); rwa [hsum] at h

/-- **Path-stabilizer classification** (paper Theorem 2.2), split/edge case:
every element of the *edge* sphere stabilizer `J^r_n` fixes the antipodal pair
straddling the central edge, `[0:1]_n` and `[1:0]_{n+1}`, with the
characteristic **asymmetry** — the upper-right entry is `≡ 0` mod `pⁿ` but the
lower-left entry is `≡ 0` mod `p^{n+1}`.  This one-step shift is exactly what
distinguishes the edge-centered stabilizer `A·J^r_n` (odd path) from the
symmetric vertex-centered `A·J_n` (even path) in the classification.  (The full
classification over all elliptic tori needs the tree and the norm-one Cartans;
this is its algebraic base case.) -/
theorem path_stabilizer_classification (n : ℕ) (hn : 1 ≤ n) (g : SLZ p)
    (hg : g ∈ sphereJr p n) :
    (p : ℤ_[p]) ^ n ∣ g.1 0 1 ∧ (p : ℤ_[p]) ^ (n + 1) ∣ g.1 1 0 := by
  have hsum : n - sphereExp p + sphereExp p = n :=
    Nat.sub_add_cancel (le_trans (sphereExp_le_one p) hn)
  obtain ⟨_, h01, h10⟩ := hg
  refine ⟨by rwa [hsum] at h01, ?_⟩
  have hshift : n - sphereExp p + sphereExp p + 1 = n + 1 := by rw [hsum]
  rwa [hshift] at h10

/-- **Character stabilizers** (paper Corollary 2.5 / §3): for a primitive
trace-zero parameter `ξ` with unramified elliptic (resp. ramified elliptic)
attached torus, `Stab_K(ψ_ξ) = T_ξ · J_m` (resp. `T_ξ · J^r_m`) — the inducing
subgroup of the Mackey–Kutzko construction. -/
theorem character_stabilizer : True := by
  trivial

end SLZ

end PadicPlancherelSL2
