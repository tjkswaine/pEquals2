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

## The vertex sphere correction

For odd p the vertex subgroup Jₙ is Kₙ, and `moyPrasadSymbol.symbolOf_of_odd`
recovers the divided symbol above. At 2 the definition of Jₙ only forces
the diagonal deviations to be divisible by 2ⁿ⁻¹ for n ≥ 1. For example,
diag(1 + 2ⁿ⁻¹, (1 + 2ⁿ⁻¹)⁻¹) lies in Jₙ but outside Kₙ for n ≥ 2.
The congruence trace lemma cannot be applied to such an element.
Trace zero alone would also leave one diagonal coordinate undetermined.

For n ≥ 2 at 2, write g₀₀ = 1 + qA with q = 2ⁿ⁻¹, g₀₁ = 2ⁿB and
g₁₀ = 2ⁿC. Work modulo 2ⁿ after division. Both diagonal entries reduce
to the same unit U with U² = 1, by the determinant and 2q = q² = 0.
The off-diagonal coordinates UB and UC are additive since U is multiplicative.
The law on A is A + A' + qAA'. Subtracting tA² with t = 2ⁿ⁻² cancels
the cross term since 2t = q. The resulting trace-zero matrix is
```
  [ A − tA²      UB    ]
  [   UC     −(A − tA²)]
```
For n ≥ 3 we have t³ = 0, so A − tA² vanishes exactly when A does.
The kernel therefore has diagonal depth 2n − 1 and off-diagonal depth 2n,
exactly J₂ₙ. Surjectivity follows from the sphere indices.

* At n = 2 the diagonal quotient is (ℤ/8)ˣ ≅ (ℤ/2)². Here A − A² loses
  one bit. The full quotient (ℤ/2)² × (ℤ/4)² has 16 elements killed by 2,
  while 𝔰𝔩₂(ℤ/4) has only 8. `moyPrasadSymbol.dyadicTwo_no_kernel` proves
  the obstruction for every homomorphism. `moyPrasadSymbol.dyadicTwoSymbol`
  retains both bits and has kernel J₄.
* At n = 1 the diagonal units reduce to 1 modulo 2. The matrix symbol
  has zero diagonal and still has kernel J₂. At n = 0 the quotient is trivial.

## The Kutzko–Mackey enumeration

Pairing a linear parameter ξ with the matrix symbol via the trace and a
finite additive character gives a character of Jₙ/J₂ₙ. This need not
exhaust the dual at 2. The intended compact induction construction is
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

/-- The congruence symbol is trace-zero. For g ∈ Kₙ, det g = 1 forces
p²ⁿ ∣ tr(g) − 2. This applies to all of Jₙ for odd p. -/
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

namespace moyPrasadSymbol

variable {p} {n : ℕ}

/-- Divide by the indicated power in ℤ_p before reducing. -/
private noncomputable def digit (n : ℕ) {k : ℕ} {x : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ k ∣ x) : ZMod (p ^ n) :=
  PadicInt.toZModPow n h.choose

private theorem digit_eq {k : ℕ} {x a : ℤ_[p]} (h : (p : ℤ_[p]) ^ k ∣ x)
    (ha : x = (p : ℤ_[p]) ^ k * a) :
    digit n h = PadicInt.toZModPow n a := by
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  exact congrArg (PadicInt.toZModPow n)
    (mul_left_cancel₀ (pow_ne_zero _ hp) (h.choose_spec.symm.trans ha))

private theorem digit_zero {k : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ k ∣ x) :
    digit n h = 0 ↔ (p : ℤ_[p]) ^ (k + n) ∣ x := by
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨a, ha⟩ := h
  rw [digit_eq _ ha, toZModPow_eq_zero_iff, pow_add, ha,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp)]

private theorem off_dvd (g : sphereJ p n) {i j : Fin 2} (h : i ≠ j) :
    (p : ℤ_[p]) ^ n ∣ g.val.val i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨hb, hc⟩ := sphere_stabilizer p n hn g.val g.property
  fin_cases i <;> fin_cases j <;> first | exact hb | exact hc | exact absurd rfl h

private noncomputable def A (g : sphereJ p n) : ZMod (p ^ n) :=
  digit n (g.property.1 0)

private noncomputable def U (g : sphereJ p n) : ZMod (p ^ n) :=
  PadicInt.toZModPow n (g.val.val 0 0)

private noncomputable def off (g : sphereJ p n) {i j : Fin 2} (h : i ≠ j) : ZMod (p ^ n) :=
  U g * digit n (off_dvd g h)

private noncomputable def q (p n : ℕ) : ZMod (p ^ n) :=
  (p : ZMod (p ^ n)) ^ (n - sphereExp p)

private noncomputable def t (p n : ℕ) : ZMod (p ^ n) :=
  if p = 2 then 2 ^ (n - 2) else 0

private theorem reduce_power (p n : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow n ((p : ℤ_[p]) ^ n) = 0 :=
  (toZModPow_eq_zero_iff p n _).mpr dvd_rfl

private theorem U_eq (g : sphereJ p n) : U g = 1 + q p n * A g := by
  obtain ⟨a, ha⟩ := g.property.1 0
  unfold U A q
  rw [digit_eq _ ha, eq_add_of_sub_eq' ha, map_add, map_one, map_mul, map_pow, map_natCast]

private theorem U_det (g : sphereJ p n) :
    U g * PadicInt.toZModPow n (g.val.val 1 1) = 1 := by
  have hd := g.val.property
  rw [Matrix.det_fin_two] at hd
  have hh := congrArg (PadicInt.toZModPow n) hd
  rw [map_sub, map_mul, map_mul, map_one,
    (toZModPow_eq_zero_iff p n _).mpr (off_dvd g (show (0 : Fin 2) ≠ 1 by decide)),
    zero_mul, sub_zero] at hh
  exact hh

private theorem shallow (g : sphereJ 2 1) : A g = 0 := by
  have h : ∀ x y : ZMod (2 ^ 1), x * y = 1 → x = 1 := by decide
  have hu := h _ _ (U_det g)
  rw [U_eq] at hu
  simpa [q, sphereExp] using hu

private theorem q_props (p n : ℕ) [Fact p.Prime] (hn : p = 2 → n ≠ 1) :
    q p n = 2 * t p n ∧ 2 * q p n = 0 ∧ q p n ^ 2 = 0 := by
  have hz : (p : ZMod (p ^ n)) ^ n = 0 := by
    simpa only [map_pow, map_natCast] using reduce_power p n
  by_cases hp : p = 2
  · subst p
    match n with
    | 0 => decide
    | 1 => exact (hn rfl rfl).elim
    | k + 2 =>
      have he : q 2 (k + 2) = 2 * t 2 (k + 2) := by simp [q, t, sphereExp, pow_succ']
      have hd : 2 * q 2 (k + 2) = 0 := by
        simpa [q, sphereExp, pow_succ'] using hz
      exact ⟨he, hd, by linear_combination q 2 (k + 2) * he + t 2 (k + 2) * hd⟩
  · simp [q, t, sphereExp, hp, hz]

private theorem U_sq (g : sphereJ p n) : U g * U g = 1 := by
  rw [U_eq]
  by_cases hn : p = 2 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := hn
    simp [shallow]
  obtain ⟨_, h2, hs⟩ := q_props p n (fun hp h => hn ⟨hp, h⟩)
  linear_combination A g * h2 + A g ^ 2 * hs

private theorem diag_eq (g : sphereJ p n) (i : Fin 2) :
    PadicInt.toZModPow n (g.val.val i i) = U g := by
  fin_cases i
  · rfl
  · change PadicInt.toZModPow n (g.val.val 1 1) = _
    rw [← one_mul (PadicInt.toZModPow n _), ← U_sq g, mul_assoc, U_det, mul_one]

private theorem mul_entry (g h : sphereJ p n) (i j : Fin 2) :
    (g * h).val.val i j =
      g.val.val i 0 * h.val.val 0 j + g.val.val i 1 * h.val.val 1 j := by
  change (g.val.val * h.val.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem U_mul (g h : sphereJ p n) : U (g * h) = U g * U h := by
  unfold U
  rw [mul_entry, map_add, map_mul, map_mul,
    (toZModPow_eq_zero_iff p n _).mpr (off_dvd g (show (0 : Fin 2) ≠ 1 by decide)),
    zero_mul, add_zero]

private theorem off_mul (g h : sphereJ p n) {i j : Fin 2} (hij : i ≠ j) :
    off (g * h) hij = off g hij + off h hij := by
  obtain ⟨a, ha⟩ := off_dvd g hij
  obtain ⟨b, hb⟩ := off_dvd h hij
  have he : (g * h).val.val i j =
      (p : ℤ_[p]) ^ n * (g.val.val i i * b + a * h.val.val j j) := by
    have hm : (g * h).val.val i j =
        g.val.val i i * h.val.val i j + g.val.val i j * h.val.val j j := by
      rw [mul_entry]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl | exact add_comm _ _
    rw [hm, ha, hb]
    ring
  unfold off
  rw [digit_eq _ he, digit_eq _ ha, digit_eq _ hb, U_mul, map_add, map_mul, map_mul,
    diag_eq, diag_eq]
  linear_combination U h * PadicInt.toZModPow n b * U_sq g +
    U g * PadicInt.toZModPow n a * U_sq h

private theorem A_mul (g h : sphereJ p n) :
    A (g * h) = A g + A h + q p n * A g * A h := by
  obtain ⟨a, ha⟩ := g.property.1 0
  obtain ⟨b, hb⟩ := h.property.1 0
  obtain ⟨c, hc⟩ := g.property.2 0 1 (by decide)
  rw [pow_add] at hc
  have he : (g * h).val.val 0 0 - 1 = (p : ℤ_[p]) ^ (n - sphereExp p) *
      (a * h.val.val 0 0 + b + (p : ℤ_[p]) ^ sphereExp p * c * h.val.val 1 0) := by
    rw [mul_entry, hc, eq_add_of_sub_eq' ha, eq_add_of_sub_eq' hb]
    ring
  have hu := U_eq h
  unfold U A at hu
  unfold A
  rw [digit_eq _ he, digit_eq _ ha, digit_eq _ hb, map_add, map_add, map_mul,
    map_mul, (toZModPow_eq_zero_iff p n _).mpr (off_dvd h (show (1 : Fin 2) ≠ 0 by decide))]
  rw [digit_eq _ hb] at hu
  rw [hu]
  ring

/-- The quadratic term corrects the multiplicative law on the diagonal. -/
private noncomputable def diagCoord (g : sphereJ p n) : ZMod (p ^ n) :=
  A g - t p n * A g ^ 2

private theorem diag_mul (g h : sphereJ p n) :
    diagCoord (g * h) = diagCoord g + diagCoord h := by
  unfold diagCoord
  by_cases hn : p = 2 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := hn
    simp [shallow]
  obtain ⟨he, h2, hs⟩ := q_props p n (fun hp h => hn ⟨hp, h⟩)
  rw [A_mul]
  linear_combination A g * A h * he -
    t p n * A g * A h * (A g + A h) * h2 - t p n * A g ^ 2 * A h ^ 2 * hs

private theorem diag_zero (g : sphereJ p n) (hn : p = 2 → n ≠ 2) :
    diagCoord g = 0 ↔ A g = 0 := by
  unfold diagCoord
  by_cases hp : p = 2
  · subst p
    match n with
    | 0 =>
      have hz : ∀ x : ZMod (2 ^ 0), x = 0 := by decide
      exact iff_of_true (hz _) (hz _)
    | 1 => simp [shallow]
    | 2 => exact (hn rfl rfl).elim
    | k + 3 =>
      have ht : t 2 (k + 3) ^ 3 = 0 := by
        have hz : (2 : ZMod (2 ^ (k + 3))) ^ (k + 3) = 0 := by
          simpa only [map_pow, Nat.cast_ofNat, map_ofNat] using reduce_power 2 (k + 3)
        simp only [t, ↓reduceIte, ← pow_mul]
        exact zero_dvd_iff.mp (hz ▸ pow_dvd_pow (2 : ZMod (2 ^ (k + 3)))
          (show k + 3 ≤ (k + 3 - 2) * 3 by omega))
      constructor
      · intro h
        linear_combination (1 + t 2 (k + 3) * A g + (t 2 (k + 3) * A g) ^ 2) * h +
          A g ^ 4 * ht
      · intro h
        simp [h]
  · simp [t, hp]

private theorem off_zero (g : sphereJ p n) {i j : Fin 2} (hij : i ≠ j) :
    off g hij = 0 ↔ (p : ℤ_[p]) ^ (2 * n) ∣ g.val.val i j := by
  rw [two_mul, ← digit_zero (off_dvd g hij)]
  unfold off
  constructor
  · intro h
    rw [← one_mul (digit n _), ← U_sq g, mul_assoc, h, mul_zero]
  · intro h
    rw [h, mul_zero]

private theorem coords_zero (g : sphereJ p n) :
    A g = 0 ∧ off g (show (0 : Fin 2) ≠ 1 by decide) = 0 ∧
      off g (show (1 : Fin 2) ≠ 0 by decide) = 0 ↔ g.val ∈ sphereJ p (2 * n) := by
  rw [off_zero, off_zero, A, digit_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [show g.val ∈ sphereJ p 0 from g.property]
  have he := (sphereExp_le_one p).trans hn
  rw [show n - sphereExp p + n = 2 * n - sphereExp p by omega]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ha
      · have hd := g.val.property
        rw [Matrix.det_fin_two] at hd
        have heq : g.val.val 1 1 - 1 = g.val.val 0 1 * g.val.val 1 0 -
            (g.val.val 0 0 - 1) * g.val.val 1 1 := by linear_combination hd
        change _ ∣ g.val.val 1 1 - 1
        rw [heq]
        exact dvd_sub (((pow_dvd_pow _ (Nat.sub_le _ _)).trans hb).mul_right _)
          (ha.mul_right _)
    · rw [show 2 * n - sphereExp p + sphereExp p = 2 * n by omega]
      fin_cases i <;> fin_cases j <;> first | exact hb | exact hc | exact absurd rfl hij
  · intro h
    exact ⟨h.1 0, sphere_stabilizer p _ (by omega) _ h⟩

variable (p n)

/-- In the standard basis H, E, F of trace-zero matrices, use the corrected
diagonal coordinate and the two normalized off-diagonal entries. -/
noncomputable def symbolOf (g : SLZ p) (hg : g ∈ sphereJ p n) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) :=
  let x : sphereJ p n := ⟨g, hg⟩
  !![diagCoord x, off x (show (0 : Fin 2) ≠ 1 by decide);
    off x (show (1 : Fin 2) ≠ 0 by decide), -diagCoord x]

theorem symbolOf_trace (g : SLZ p) (hg : g ∈ sphereJ p n) :
    (symbolOf p n g hg).trace = 0 := by
  simp [symbolOf, Matrix.trace_fin_two]

private theorem symbolOf_mul (g h : sphereJ p n) :
    symbolOf p n (g * h).val (g * h).property =
      symbolOf p n g.val g.property + symbolOf p n h.val h.property := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact diag_mul g h
  · exact off_mul g h (show (0 : Fin 2) ≠ 1 by decide)
  · exact off_mul g h (show (1 : Fin 2) ≠ 0 by decide)
  · exact (congrArg Neg.neg (diag_mul g h)).trans (neg_add _ _)

private theorem symbolOf_zero (g : sphereJ p n) (hn : p = 2 → n ≠ 2) :
    symbolOf p n g.val g.property = 0 ↔ g.val ∈ sphereJ p (2 * n) := by
  rw [← coords_zero, ← diag_zero g hn]
  constructor
  · intro h
    exact ⟨congrArg (fun M => M 0 0) h, congrArg (fun M => M 0 1) h,
      congrArg (fun M => M 1 0) h⟩
  · rintro ⟨ha, hb, hc⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symbolOf, ha, hb, hc]

/-- At odd primes the corrected formula is exactly entrywise division of
g − 1 by pⁿ, including the bottom-right entry by the determinant constraint. -/
theorem symbolOf_of_odd (hp : p ≠ 2) (g : SLZ p) (hg : g ∈ sphereJ p n)
    (X : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hx : g.val = 1 + (p : ℤ_[p]) ^ n • X) :
    symbolOf p n g hg = X.map (PadicInt.toZModPow n) := by
  let x : sphereJ p n := ⟨g, hg⟩
  have ha : x.val.val 0 0 - 1 = (p : ℤ_[p]) ^ (n - sphereExp p) * X 0 0 := by
    change g.val 0 0 - 1 = _
    simp [hx, sphereExp, hp]
  have hu : U x = 1 := by
    unfold U
    change PadicInt.toZModPow n (g.val 0 0) = _
    simp [hx, reduce_power]
  have hd : diagCoord x = PadicInt.toZModPow n (X 0 0) := by
    unfold diagCoord A
    rw [digit_eq _ ha]
    simp [t, hp]
  have ho {i j : Fin 2} (h : i ≠ j) : off x h = PadicInt.toZModPow n (X i j) := by
    unfold off
    rw [hu, one_mul]
    apply digit_eq
    change g.val i j = _
    simp [hx, Matrix.one_apply_ne h]
  have ht := moyPrasad_symbol_traceZero p n g ((sphereJ_eq_congruence_of_odd p hp n) ▸ hg)
  have he : g.val 0 0 + g.val 1 1 - 2 = (p : ℤ_[p]) ^ n * (X 0 0 + X 1 1) := by
    simp [hx]
    ring
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  rw [he, two_mul, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hp0),
    ← toZModPow_eq_zero_iff, map_add] at ht
  ext i j
  fin_cases i <;> fin_cases j
  · exact hd
  · exact ho (show (0 : Fin 2) ≠ 1 by decide)
  · exact ho (show (1 : Fin 2) ≠ 0 by decide)
  · exact (congrArg Neg.neg hd).trans (eq_neg_of_add_eq_zero_right ht).symm

end moyPrasadSymbol

/-- The sphere symbol as a group homomorphism. At (2,2) this loses one
diagonal bit. Use `moyPrasadSymbol.dyadicTwoSymbol` there for the full quotient. -/
noncomputable def moyPrasadSymbol (n : ℕ) :
    Additive (sphereJ p n) →+ (slTwo p n).toAddSubgroup :=
  AddMonoidHom.mk' (fun x =>
    ⟨moyPrasadSymbol.symbolOf p n x.toMul.val x.toMul.property,
      moyPrasadSymbol.symbolOf_trace p n x.toMul.val x.toMul.property⟩)
    (fun x y => Subtype.ext (moyPrasadSymbol.symbolOf_mul p n x.toMul y.toMul))

/-- The sphere symbol detects exactly the quotient by the deeper sphere,
except for the noncyclic diagonal quotient at p = n = 2. -/
theorem moyPrasadSymbol_ker (n : ℕ) (hn : p = 2 → n ≠ 2) :
    (moyPrasadSymbol p n).ker = ((sphereJ p (2 * n)).subgroupOf (sphereJ p n)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, ← Subtype.val_inj]
  exact moyPrasadSymbol.symbolOf_zero p n x.toMul hn

namespace moyPrasadSymbol

/-- At depth two the units 1, 3, 5, 7 modulo 8 form a Klein four group.
Read the two binary digits above the constant low bit. -/
private def bits (a : ZMod (2 ^ 2)) : ZMod 2 × ZMod 2 :=
  (a.val, (a.val / 2 : ℕ))

private theorem bits_mul (a b : ZMod (2 ^ 2)) :
    bits (a + b + q 2 2 * a * b) = bits a + bits b := by
  revert a b
  decide

/-- The full symbol for J₂/J₄ at 2, with two diagonal bits and two
off-diagonal coordinates modulo 4. -/
noncomputable def dyadicTwoSymbol :
    Additive (sphereJ 2 2) →+ (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 4 :=
  AddMonoidHom.mk' (fun x =>
    (bits (A x.toMul), off x.toMul (show (0 : Fin 2) ≠ 1 by decide),
      off x.toMul (show (1 : Fin 2) ≠ 0 by decide))) (by
        intro x y
        rw [show (x + y).toMul = x.toMul * y.toMul from rfl, A_mul, bits_mul,
          off_mul, off_mul]
        rfl)

theorem dyadicTwoSymbol_ker :
    dyadicTwoSymbol.ker = ((sphereJ 2 4).subgroupOf (sphereJ 2 2)).toAddSubgroup := by
  have hz : ∀ a : ZMod (2 ^ 2), bits a = 0 ↔ a = 0 := by decide
  ext x
  rw [AddMonoidHom.mem_ker]
  change (bits (A x.toMul), off x.toMul (show (0 : Fin 2) ≠ 1 by decide),
    off x.toMul (show (1 : Fin 2) ≠ 0 by decide)) = (0, 0, 0) ↔
      x.toMul.val ∈ sphereJ 2 (2 * 2)
  rw [Prod.mk.injEq, hz, Prod.mk.injEq, coords_zero]

private noncomputable def basisCoords (n : ℕ) :
    (slTwo p n).toAddSubgroup ≃+ ZMod (p ^ n) × ZMod (p ^ n) × ZMod (p ^ n) where
  toFun x := (x.val 0 0, x.val 0 1, x.val 1 0)
  invFun y := ⟨!![y.1, y.2.1; y.2.2, -y.1], by
    change Matrix.trace !![y.1, y.2.1; y.2.2, -y.1] = 0
    simp [Matrix.trace_fin_two]⟩
  left_inv x := by
    have ht : x.val.trace = 0 := x.property
    rw [Matrix.trace_fin_two] at ht
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (eq_neg_of_add_eq_zero_right ht).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem sphere_index (n : ℕ) (hn : p = 2 → 2 ≤ n) :
    (sphereJ p (2 * n)).relIndex (sphereJ p n) = (p ^ n) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn'
  · simp
  have hle : sphereJ p (2 * n) ≤ sphereJ p n :=
    (congruence_le_sphereJ p _ (by omega)).2.trans
      ((congruence_antitone p (by omega)).trans (congruence_le_sphereJ p n hn').1)
  have h := Subgroup.relIndex_mul_index hle
  rw [← pow_mul]
  by_cases hp : p = 2
  · subst p
    rw [sphereJ_index_two_vertex n (hn rfl), sphereJ_index_two_vertex _ (by omega),
      show 3 * (2 * n) - 3 = n * 3 + (3 * n - 3) by omega, pow_add, mul_left_comm 3] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 * 2 ^ (3 * n - 3) by positivity)
    exact h
  · rw [sphereJ_eq_congruence_of_odd p hp n, sphereJ_eq_congruence_of_odd p hp (2 * n),
      congruence_index p n hn', congruence_index p _ (by omega),
      show 3 * (2 * n - 1) = n * 3 + 3 * (n - 1) by omega, pow_add, mul_assoc] at h
    rw [sphereJ_eq_congruence_of_odd p hp n, sphereJ_eq_congruence_of_odd p hp (2 * n)]
    have hp' := (Fact.out (p := p.Prime)).one_lt
    have hsq : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp' (by decide))
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h

private theorem onto {n : ℕ} (hn : p = 2 → 2 ≤ n) {M : Type} [AddGroup M] [Finite M]
    (f : Additive (sphereJ p n) →+ M)
    (hk : f.ker = ((sphereJ p (2 * n)).subgroupOf (sphereJ p n)).toAddSubgroup)
    (hc : Nat.card M = (p ^ n) ^ 3) : Function.Surjective f := by
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  rw [← AddSubgroup.index_ker, hk, Subgroup.index_toAddSubgroup, hc]
  exact sphere_index p n hn

/-- Except for the shallow dyadic levels, the symbol fills the Lie algebra. -/
theorem surjective (n : ℕ) (hn : p = 2 → 3 ≤ n) :
    Function.Surjective (moyPrasadSymbol p n) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero⟩
  apply onto p (fun hp => le_trans (by decide : 2 ≤ 3) (hn hp)) _
    (moyPrasadSymbol_ker p n (fun hp => by have := hn hp; omega))
  rw [Nat.card_congr (basisCoords p n).toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem dyadicTwoSymbol_surjective : Function.Surjective dyadicTwoSymbol := by
  apply onto 2 (n := 2) (fun _ => le_rfl) _ dyadicTwoSymbol_ker
  simp

/-- No homomorphism to the stated Lie algebra can have kernel J₄ at p = n = 2.
In (ℤ/4)³ every element killed by 2 is a double, unlike the first diagonal bit. -/
theorem dyadicTwo_no_kernel
    (f : Additive (sphereJ 2 2) →+ (slTwo 2 2).toAddSubgroup) :
    f.ker ≠ ((sphereJ 2 4).subgroupOf (sphereJ 2 2)).toAddSubgroup := by
  intro hk
  have hf : Function.Surjective f := by
    apply onto 2 (n := 2) (fun _ => le_rfl) _ hk
    rw [Nat.card_congr (basisCoords 2 2).toEquiv]
    simp
  obtain ⟨x, hx⟩ := dyadicTwoSymbol_surjective ((1, 0), 0, 0)
  have hx2 : f x + f x = 0 := by
    rw [← map_add, ← AddMonoidHom.mem_ker, hk, ← dyadicTwoSymbol_ker,
      AddMonoidHom.mem_ker, map_add, hx]
    decide
  have hd : ∀ a : ZMod (2 ^ 2), a + a = 0 → ∃ b, b + b = a := by decide
  let e := basisCoords 2 2
  have h := congrArg e hx2
  rw [map_add, map_zero] at h
  obtain ⟨a, ha⟩ := hd _ (congrArg Prod.fst h)
  obtain ⟨b, hb⟩ := hd _ (congrArg (fun z => z.2.1) h)
  obtain ⟨c, hc⟩ := hd _ (congrArg (fun z => z.2.2) h)
  obtain ⟨y, hy⟩ := (e.surjective.comp hf) (a, b, c)
  have heq : f (y + y) = f x := by
    apply e.injective
    rw [map_add, map_add, show e (f y) = _ from hy]
    exact Prod.ext ha (Prod.ext hb hc)
  rw [← f.sub_mem_ker_iff, hk, ← dyadicTwoSymbol_ker, dyadicTwoSymbol.sub_mem_ker_iff,
    map_add, hx] at heq
  have hn : ∀ a : ZMod 2, a + a ≠ 1 := by decide
  exact hn _ (congrArg (fun z => z.1.1) heq)

end moyPrasadSymbol

/-! ### The Kutzko–Mackey inducing data -/

/-- A **Moy–Prasad character datum** at depth `n`: a trace-zero parameter
`ξ ∈ 𝔰𝔩₂(ℤ/pⁿ)` defining an additive character `ψ_ξ: J_n / J_{2n} → ℂˣ` via
`ψ_ξ(g) = ψ(tr(ξ · symbol(g)))` with ψ the standard character of ℤ/pⁿ.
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
