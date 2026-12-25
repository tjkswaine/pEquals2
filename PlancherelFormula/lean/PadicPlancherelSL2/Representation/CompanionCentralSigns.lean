/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionAdmissibility
import PadicPlancherelSL2.Representation.UnramifiedOrbits

/-!
# Central signs of the companion extensions

The center `-I` lies in the stabilizer `H m` for `m ≥ 2` (it is in the norm-one torus but not in
`K_m`).  Each extension `χ` therefore has a **central sign** `centralSign m χ = χ(-I) ∈ {±1}`.  The
induced representation acts on *every* vector by this scalar at `-1`, and the two signs are split
evenly among the `3·2^{m-1}` extensions, `3·2^{m-2}` each (for `m ≥ 2`).
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

open Matrix

/-- `-I` lies in the stabilizer `H m`: its reduction is the scalar `-1` in the norm-one torus. -/
theorem neg_one_mem_H (m : ℕ) : (-1 : SLZ 2) ∈ H m := by
  show reduceMod 2 m (-1) ∈ ellipticTorus (ZMod (2 ^ m))
  refine ⟨-1, 0, ?_⟩
  ext i j
  rw [reduceMod_coe_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]

/-- The central element `-I` of `H m`. -/
noncomputable def centralElt (m : ℕ) : H m := ⟨-1, neg_one_mem_H m⟩

theorem centralElt_sq (m : ℕ) : (centralElt m) ^ 2 = 1 := by
  apply Subtype.ext
  show (-1 : SLZ 2) ^ 2 = 1
  rw [sq]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, neg_mul_neg, one_mul]

/-- The **central sign** of an extension: its value at `-I`. -/
noncomputable def centralSign (m : ℕ) (χ : Extension m) : ℂ := (χ.val (centralElt m) : ℂ)

/-- **Theorem 1.** The central sign is `+1` or `-1`. -/
theorem centralSign_eq_one_or_neg_one (m : ℕ) (χ : Extension m) :
    centralSign m χ = 1 ∨ centralSign m χ = -1 := by
  have hsq : centralSign m χ * centralSign m χ = 1 := by
    have h : (χ.val (centralElt m)) ^ 2 = 1 := by rw [← map_pow, centralElt_sq, map_one]
    have := congrArg (Units.val) h
    rw [Units.val_pow_eq_pow_val, Units.val_one, sq] at this
    exact this
  exact mul_self_eq_one_iff.mp hsq

/-- `toG` sends `-I` to `-1` in `G`. -/
theorem toG_neg_one : toG 2 (-1 : SLZ 2) = (-1 : G 2) := by
  apply Subtype.ext
  show (PadicInt.Coe.ringHom (p := 2)).mapMatrix ((-1 : SLZ 2).val) = (-1 : G 2).val
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_one, map_neg, map_one]

/-- `-1` is central in `G`: `x · (-1) = (-1) · x`. -/
theorem neg_one_central (x : G 2) : x * (-1) = (-1 : G 2) * x := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, mul_neg, neg_mul,
    mul_one, one_mul]

/-- Core of Theorem 2, in the function model (`datum`).  Commute the central `-I` past the
evaluation point and apply left covariance; no dimension calculation is involved. -/
theorem datum_neg_one (m : ℕ) (χ : Extension m) (f : (datum m χ).V) :
    (datum m χ).ρ (-1) f = centralSign m χ • f := by
  set z : (datum m χ).J := ⟨-1, neg_one_mem_H m⟩ with hz
  apply (datum m χ).ext
  intro x
  change (datum m χ).ev (x * (-1)) f = (datum m χ).ev x (centralSign m χ • f)
  rw [neg_one_central, ← toG_neg_one, show (-1 : SLZ 2) = z.val from rfl,
    (datum m χ).ev_left z x f, map_smul, smul_eq_mul]
  rfl

/-- **Theorem 2.** The induced representation acts on *every* vector by the central sign at `-1`.
(`(induced m χ).π = (datum m χ).ρ` and `(induced m χ).V = (datum m χ).V`.) -/
theorem induced_neg_one (m : ℕ) (χ : Extension m) (f : (induced m χ).V) :
    (induced m χ).π (-1) f = centralSign m χ • f :=
  datum_neg_one m χ f

/-- The averaging operator `1 + π(-I)` acts on every vector by `1 + centralSign`.  Hence the
projections `(1 ± π(-I))/2` act as the full scalars `(1 ± centralSign)/2` on every congruence
fixed space (and on all of `V`), independently of any dimension. -/
theorem induced_add_neg_one (m : ℕ) (χ : Extension m) (f : (induced m χ).V) :
    f + (induced m χ).π (-1) f = (1 + centralSign m χ) • f := by
  rw [induced_neg_one, add_smul, one_smul]

/-! ### Theorem 3: the two signs each occur `3·2^{m-2}` times -/

/-- The class of `-I` in `H m / N m`. -/
noncomputable def centralClass (m : ℕ) : H m ⧸ N m := QuotientGroup.mk' (N m) (centralElt m)

/-- Twisting an extension by a character of the quotient `H m / N m`. -/
noncomputable def twist (m : ℕ) (η : H m ⧸ N m →* ℂˣ) (θ : Extension m) : Extension m :=
  ⟨θ.val * η.comp (QuotientGroup.mk' (N m)), MonoidHom.ext fun k => by
    have hmk : QuotientGroup.mk' (N m) k.val = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
    have hθ := DFunLike.congr_fun θ.property k
    simp only [MonoidHom.restrict_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, hmk,
      map_one, mul_one] at hθ ⊢
    exact hθ⟩

/-- Twisting multiplies the central sign by `η(z̄)`. -/
theorem centralSign_twist (m : ℕ) (η : H m ⧸ N m →* ℂˣ) (θ : Extension m) :
    centralSign m (twist m η θ) = centralSign m θ * (η (centralClass m) : ℂ) := by
  show ((θ.val * η.comp (QuotientGroup.mk' (N m))) (centralElt m) : ℂ) = _
  rw [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply]
  rfl

theorem twist_one (m : ℕ) (θ : Extension m) : twist m 1 θ = θ := by
  apply Subtype.ext
  show θ.val * (1 : H m ⧸ N m →* ℂˣ).comp (QuotientGroup.mk' (N m)) = θ.val
  rw [MonoidHom.one_comp, mul_one]

theorem twist_mul (m : ℕ) (η ζ : H m ⧸ N m →* ℂˣ) (θ : Extension m) :
    twist m η (twist m ζ θ) = twist m (η * ζ) θ := by
  apply Subtype.ext
  show (θ.val * ζ.comp (QuotientGroup.mk' (N m))) * η.comp (QuotientGroup.mk' (N m))
    = θ.val * (η * ζ).comp (QuotientGroup.mk' (N m))
  rw [MonoidHom.mul_comp, mul_comm (η.comp _), ← mul_assoc]

/-- Twisting by a fixed `η` is a bijection of `Extension m`. -/
noncomputable def twistEquiv (m : ℕ) (η : H m ⧸ N m →* ℂˣ) : Extension m ≃ Extension m where
  toFun := twist m η
  invFun := twist m η⁻¹
  left_inv θ := by rw [twist_mul, inv_mul_cancel, twist_one]
  right_inv θ := by rw [twist_mul, mul_inv_cancel, twist_one]

/-- The central class `z̄` is nontrivial for `m ≥ 2` (since `-I ∉ K_m`). -/
theorem centralClass_ne_one (m : ℕ) (hm : 2 ≤ m) : centralClass m ≠ 1 := by
  intro hc
  rw [centralClass, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, N,
    Subgroup.mem_subgroupOf] at hc
  exact neg_one_not_mem_congruence_two (congruence_antitone 2 hm hc)

theorem centralClass_sq (m : ℕ) : (centralClass m) ^ 2 = 1 := by
  rw [centralClass, ← map_pow, centralElt_sq, map_one]

/-- **Theorem 3.** For `m ≥ 2` the two central signs are split evenly: each of `±1` occurs for
exactly `3·2^{m-2}` of the `3·2^{m-1}` extensions. -/
theorem card_centralSign (m : ℕ) (hm : 2 ≤ m) :
    Nat.card {θ : Extension m // centralSign m θ = 1} = 3 * 2 ^ (m - 2) ∧
    Nat.card {θ : Extension m // centralSign m θ = -1} = 3 * 2 ^ (m - 2) := by
  classical
  letI : CommGroup (H m ⧸ N m) :=
    { (inferInstance : Group (H m ⧸ N m)) with
      mul_comm := isMulCommutative_iff.mp inferInstance }
  obtain ⟨χ₀⟩ := extension_nonempty m hm
  haveI : Finite (Extension m) := Finite.of_equiv _ (extensionEquiv m χ₀).symm
  obtain ⟨η₀, hη₀ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (G := H m ⧸ N m) (M := ℂ) (centralClass_ne_one m hm)
  have hη₀ : (η₀ (centralClass m) : ℂ) = -1 := by
    have hc : (η₀ (centralClass m) : ℂ) * (η₀ (centralClass m) : ℂ) = 1 := by
      rw [← Units.val_mul, ← sq, ← map_pow, centralClass_sq, map_one, Units.val_one]
    rcases mul_self_eq_one_iff.mp hc with h | h
    · exact absurd (Units.ext h) hη₀ne
    · exact h
  have hbij : ∀ θ, centralSign m (twist m η₀ θ) = -centralSign m θ := fun θ => by
    rw [centralSign_twist, hη₀, mul_neg_one]
  have heq : Nat.card {θ : Extension m // centralSign m θ = 1}
      = Nat.card {θ : Extension m // centralSign m θ = -1} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (twistEquiv m η₀) (fun θ => ?_))
    show centralSign m θ = 1 ↔ centralSign m (twist m η₀ θ) = -1
    rw [hbij]
    exact ⟨fun h => by rw [h],
      fun h => by have := congrArg Neg.neg h; simpa using this⟩
  have hpart : Nat.card {θ : Extension m // centralSign m θ = 1}
      + Nat.card {θ : Extension m // ¬ centralSign m θ = 1} = Nat.card (Extension m) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hcompl : Nat.card {θ : Extension m // ¬ centralSign m θ = 1}
      = Nat.card {θ : Extension m // centralSign m θ = -1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun θ =>
      ⟨fun h => (centralSign_eq_one_or_neg_one m θ).resolve_left h, fun h => by rw [h]; norm_num⟩))
  rw [hcompl, ← heq, card_extension m hm] at hpart
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have harith : (3 : ℕ) * 2 ^ (k + 2 - 1) = 2 * (3 * 2 ^ (k + 2 - 2)) := by
    rw [show k + 2 - 1 = k + 1 from rfl, show k + 2 - 2 = k from rfl, pow_succ]; ring
  have hval : Nat.card {θ : Extension (k + 2) // centralSign (k + 2) θ = 1} = 3 * 2 ^ (k + 2 - 2) :=
    Nat.eq_of_mul_eq_mul_left (two_pos) (by rw [← two_mul] at hpart; rw [hpart, harith])
  exact ⟨hval, heq ▸ hval⟩

/-! ### The central sign splits the discrete mass evenly -/

/-- **Each central sign carries mass `3·2^{3m-3}`.** The `3·2^{m-2}` extensions of a given
central sign, each of formal degree `2^{2m-1}`, contribute total mass `3·2^{3m-3}`. -/
theorem centralSign_mass (m : ℕ) (hm : 2 ≤ m) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    Nat.card {θ : Extension m // centralSign m θ = s} * 2 ^ (2 * m - 1) = 3 * 2 ^ (3 * m - 3) := by
  have hc : Nat.card {θ : Extension m // centralSign m θ = s} = 3 * 2 ^ (m - 2) := by
    rcases hs with rfl | rfl
    · exact (card_centralSign m hm).1
    · exact (card_centralSign m hm).2
  rw [hc]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 2 = k from rfl, mul_assoc, ← pow_add,
    show k + (2 * (k + 2) - 1) = 3 * (k + 2) - 3 from by omega]

/-- **The central sign splits the companion discrete mass in half.** The two sign classes carry
equal mass, together summing to the index `[K : K_m] = 3·2^{3m-2}`. -/
theorem centralSign_mass_sum (m : ℕ) (hm : 2 ≤ m) :
    2 * (3 * 2 ^ (3 * m - 3)) = (congruence 2 m).index := by
  rw [formal_degree_ordinary m (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show 3 * (k + 2) - 3 = 3 * k + 3 from by omega,
    show 2 * (k + 2) - 1 = 2 * k + 3 from by omega, show k + 2 - 1 = k + 1 from by omega]
  ring

/-- **Companion discrete-mass bookkeeping, consolidated.** At level `m ≥ 2` every count on the
discrete side of the Plancherel formula is mutually consistent and lands on the index `[K : K_m]`:

1. the extension count times the common formal degree equals the index
   (`3·2^{m-1} · 2^{2m-1} = [K:K_m]`);
2. the even central-sign split re-assembles the same index
   (`2 · (3·2^{3m-3}) = [K:K_m]`);
3. the extensions partition into the two central-sign classes
   (`card (Extension m) = card{χ(-I)=1} + card{χ(-I)=-1}`);
4. the unramified parameter space `Ξ_m` factors into `SL₂(ℤ/2^m)`-orbits of the common size
   `2^{2m-1}`, with `2^{m-2}` orbits (`|Ξ_m| = 2^{2m-1} · 2^{m-2}`).

All four are machine-checked; together they are the finite-level consistency of the companion
discrete contribution. -/
theorem companion_discrete_bookkeeping (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (Extension m) * 2 ^ (2 * m - 1) = (congruence 2 m).index ∧
      2 * (3 * 2 ^ (3 * m - 3)) = (congruence 2 m).index ∧
      Nat.card (Extension m) =
        Nat.card {θ : Extension m // centralSign m θ = 1} +
          Nat.card {θ : Extension m // centralSign m θ = -1} ∧
      Nat.card (paramSpace m) = 2 ^ (2 * m - 1) * 2 ^ (m - 2) := by
  refine ⟨?_, centralSign_mass_sum m hm, ?_, paramSpace_orbit_factorization m hm⟩
  · rw [card_extension m hm, formal_degree_ordinary m (by omega)]
    ring
  · rw [card_extension m hm, (card_centralSign m hm).1, (card_centralSign m hm).2]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 from by omega, show k + 2 - 2 = k from by omega]
    ring

end PadicPlancherelSL2.SLZ.Ordinary
