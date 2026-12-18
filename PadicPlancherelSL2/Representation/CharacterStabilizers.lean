/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.MoyPrasad

/-!
# Stabilizers of finite trace characters

For vertex characters, the divided congruence symbol has the full trace-zero
matrix space as image. Trace duality then gives a conjugacy condition modulo
scalars. For the dyadic unramified companion matrix this yields the integral
norm-one torus times the principal congruence subgroup at precision at least
two. At precision one the full maximal compact subgroup fixes the character.

For dyadic edge characters, the normalizer of the edge subgroup is the
Iwahori. At the first nontrivial precision it fixes every edge trace character.
-/

namespace PadicPlancherelSL2.SLZ

open Matrix

variable (p : ℕ) [Fact p.Prime]

/-- The stabilizer of a character inside the normalizer of its domain. -/
def stabilizesCharacter {H : Subgroup (SLZ p)} (χ : H →* ℂˣ) (g : SLZ p) : Prop :=
  ∃ hg : g ∈ Subgroup.normalizer (H : Set (SLZ p)),
    ∀ x : H, χ ⟨g * x.val * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg x).mp x.property⟩ = χ x

private theorem trace_conjugate {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (B X : Matrix (Fin 2) (Fin 2) R) :
    (B * (g.val * X * (g⁻¹).val)).trace = ((g⁻¹).val * B * g.val * X).trace := by
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm _ (g⁻¹).val]
  simp only [mul_assoc]

theorem edgeTrace_stabilizer_iff (n m : ℕ) (hm : m ≤ 2 * (n - sphereExp p))
    (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (g : SLZ p) :
    stabilizesCharacter p (edgeTraceCharacter p n m hm B) g ↔
    g ∈ Subgroup.normalizer (sphereJr p n : Set (SLZ p)) ∧ ∀ x : sphereJr p n,
      (((reduceMod p m g⁻¹).val * B * (reduceMod p m g).val - B) *
        sphereJrSymbol p n m hm (Additive.ofMul x)).trace = 0 := by
  refine ⟨fun ⟨hg, h⟩ => ⟨hg, fun x => ?_⟩, fun ⟨hg, h⟩ => ⟨hg, fun x => ?_⟩⟩
  all_goals
    have hsym : sphereJrSymbol p n m hm
          (Additive.ofMul (⟨g * x.val * g⁻¹,
            (Subgroup.mem_normalizer_iff.mp hg x).mp x.property⟩ : sphereJr p n)) =
        (reduceMod p m g).val * (sphereJrSymbol p n m hm (Additive.ofMul x)) *
          (reduceMod p m g⁻¹).val := by
      change (reduceMod p m (g * x.val * g⁻¹)).val - 1 =
        (reduceMod p m g).val * ((reduceMod p m x.val).val - 1) * (reduceMod p m g⁻¹).val
      have hi : (reduceMod p m g).val * (reduceMod p m g⁻¹).val = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [map_mul, map_mul]
      simp only [Matrix.SpecialLinearGroup.coe_mul, mul_sub, sub_mul, mul_one, hi]
    have he : (edgeTraceCharacter p n m hm B
          ⟨g * x.val * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg x).mp x.property⟩ =
          edgeTraceCharacter p n m hm B x) ↔
        (((reduceMod p m g⁻¹).val * B * (reduceMod p m g).val - B) *
          sphereJrSymbol p n m hm (Additive.ofMul x)).trace = 0 := by
      rw [← Units.val_inj, edgeTraceCharacter_apply, edgeTraceCharacter_apply,
        (ZMod.injective_stdAddChar (N := p ^ m)).eq_iff, hsym, map_inv, trace_conjugate,
        sub_mul, Matrix.trace_sub, sub_eq_zero]
    first | exact he.mp (h x) | exact he.mpr (h x)

private theorem exists_congruence_deviation (n : ℕ) (x : congruence p n) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ_[p], x.val.val = 1 + ((p : ℤ_[p]) ^ n) • A := by
  choose a ha using (mem_congruence_iff' p n x.val).mp x.property
  refine ⟨Matrix.of a, ?_⟩
  ext i j
  have h := ha i j
  simp only [Matrix.sub_apply] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  exact eq_add_of_sub_eq' h

private noncomputable def congruenceDeviation (n : ℕ) (x : congruence p n) :=
  (exists_congruence_deviation p n x).choose

private theorem congruenceDeviation_spec (n : ℕ) (x : congruence p n) :
    x.val.val = 1 + ((p : ℤ_[p]) ^ n) • congruenceDeviation p n x :=
  (exists_congruence_deviation p n x).choose_spec

private theorem congruenceDeviation_unique (n : ℕ) (x : congruence p n)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[p]) (h : x.val.val = 1 + ((p : ℤ_[p]) ^ n) • A) :
    congruenceDeviation p n x = A := by
  have he := add_left_cancel ((congruenceDeviation_spec p n x).symm.trans h)
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[p] => M i j) he
  change (p : ℤ_[p]) ^ n * _ = (p : ℤ_[p]) ^ n * _ at hij
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ hp) hij

/-- The divided congruence symbol (x − 1)/pⁿ modulo pᵐ for m ≤ n. -/
noncomputable def dividedCongruenceSymbol (n m : ℕ) (hm : m ≤ n) :
    Additive (congruence p n) →+ Matrix (Fin 2) (Fin 2) (ZMod (p ^ m)) :=
  AddMonoidHom.mk'
    (fun x => (PadicInt.toZModPow m).mapMatrix (congruenceDeviation p n (Additive.toMul x)))
    (by
      intro x y
      let A := congruenceDeviation p n (Additive.toMul x)
      let B := congruenceDeviation p n (Additive.toMul y)
      let q := (p : ℤ_[p]) ^ n
      have h : ((Additive.toMul (x + y)).val : SLZ p).val = 1 + q • (A + B + q • (A * B)) := by
        change (Additive.toMul x).val.val * (Additive.toMul y).val.val = _
        rw [congruenceDeviation_spec p n (Additive.toMul x),
          congruenceDeviation_spec p n (Additive.toMul y)]
        change (1 + q • A) * (1 + q • B) = _
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_add]
        abel
      have hq : PadicInt.toZModPow m q = 0 :=
        (toZModPow_eq_zero_iff p m _).mpr (pow_dvd_pow _ hm)
      change (PadicInt.toZModPow m).mapMatrix
        (congruenceDeviation p n (Additive.toMul (x + y))) = _
      rw [congruenceDeviation_unique p n _ _ h, map_add, map_add]
      have hz : (PadicInt.toZModPow m).mapMatrix (q • (A * B)) = 0 := by
        ext i j
        simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, hq]
      rw [hz, add_zero])

private theorem det_one_add_smul {R : Type*} [CommRing R] (q : R) (A : Matrix (Fin 2) (Fin 2) R) :
    (1 + q • A).det = 1 + q * (A.trace + q * A.det) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem dividedCongruenceSymbol_trace_zero (n m : ℕ) (hm : m ≤ n)
    (x : Additive (congruence p n)) : (dividedCongruenceSymbol p n m hm x).trace = 0 := by
  let A := congruenceDeviation p n (Additive.toMul x)
  let q := (p : ℤ_[p]) ^ n
  have hd := (Additive.toMul x).val.property
  rw [congruenceDeviation_spec p n (Additive.toMul x), det_one_add_smul] at hd
  change 1 + q * (A.trace + q * A.det) = 1 at hd
  have hq0 : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero)
  have ht : A.trace + q * A.det = 0 := (mul_eq_zero.mp (by linear_combination hd)).resolve_left hq0
  have hq : PadicInt.toZModPow m q = 0 :=
    (toZModPow_eq_zero_iff p m _).mpr (pow_dvd_pow _ hm)
  have h := congrArg (PadicInt.toZModPow m) ht
  change (A.map (PadicInt.toZModPow m)).trace = 0
  simpa only [map_add, map_mul, map_zero, hq, zero_mul, add_zero,
    AddMonoidHom.map_trace] using h

private theorem congruence_normal (n : ℕ) : (congruence p n).Normal :=
  (reduceMod p n).normal_ker

theorem dividedCongruenceSymbol_conj (n m : ℕ) (hm : m ≤ n) (g : SLZ p) (x : congruence p n) :
    dividedCongruenceSymbol p n m hm (Additive.ofMul
      (⟨g * x.val * g⁻¹, (congruence_normal p n).conj_mem _ x.property g⟩ :
        congruence p n)) =
      (reduceMod p m g).val * dividedCongruenceSymbol p n m hm (Additive.ofMul x) *
        (reduceMod p m g⁻¹).val := by
  let y : congruence p n :=
    ⟨g * x.val * g⁻¹, (congruence_normal p n).conj_mem _ x.property g⟩
  have hy : y.val.val = 1 + ((p : ℤ_[p]) ^ n) •
      (g.val * congruenceDeviation p n x * (g⁻¹).val) := by
    change g.val * x.val.val * (g⁻¹).val = _
    rw [congruenceDeviation_spec p n x, mul_add, add_mul, mul_one, mul_smul_comm,
      smul_mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  change (PadicInt.toZModPow m).mapMatrix (congruenceDeviation p n y) = _
  rw [congruenceDeviation_unique p n y _ hy, map_mul, map_mul]
  rfl

/-- Each trace-zero matrix is the divided symbol of an element of Kₙ. -/
theorem dividedCongruenceSymbol_surjective (n m : ℕ) (hm : m ≤ n)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (hY : Y.trace = 0) :
    ∃ x, dividedCongruenceSymbol p n m hm x = Y := by
  choose a ha using fun i j : Fin 2 => toZModPow_surjective p m (Y i j)
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of a
  let q := (p : ℤ_[p]) ^ n
  let f := PadicInt.toZModPow (p := p) (n + m)
  have hA : (PadicInt.toZModPow m).mapMatrix A = Y := by
    ext i j
    exact ha i j
  have ht : PadicInt.toZModPow m A.trace = 0 := by
    rw [AddMonoidHom.map_trace]
    change ((PadicInt.toZModPow m).mapMatrix A).trace = 0
    rw [hA, hY]
  have hq : PadicInt.toZModPow m q = 0 :=
    (toZModPow_eq_zero_iff p m _).mpr (pow_dvd_pow _ hm)
  have hzero (z : ℤ_[p]) : f (q * z) = 0 ↔ PadicInt.toZModPow m z = 0 := by
    have hq0 : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero)
    rw [toZModPow_eq_zero_iff, toZModPow_eq_zero_iff, pow_add]
    exact mul_dvd_mul_iff_left hq0
  have hdet : (f.mapMatrix (1 + q • A)).det = 1 := by
    rw [← RingHom.map_det, det_one_add_smul, map_add, map_one,
      (hzero _).mpr (by rw [map_add, ht, map_mul, hq, zero_mul, add_zero]), add_zero]
  obtain ⟨g, hg⟩ := reduceMod_surjective p (n + m) ⟨_, hdet⟩
  have he : ∀ i j, f (g.val i j) = f ((1 + q • A) i j) :=
    fun i j => congrArg (fun k : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p ^ (n + m))) =>
      k.val i j) hg
  have hgn : g ∈ congruence p n := by
    apply (mem_congruence_iff' p n g).mpr
    intro i j
    have he' := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_add_right n m))
      (ZMod (p ^ n))) (he i j)
    simp only [f, ← RingHom.comp_apply] at he'
    rw [PadicInt.zmod_cast_comp_toZModPow n (n + m) (Nat.le_add_right n m)] at he'
    apply (toZModPow_eq_zero_iff p n _).mp
    rw [Matrix.sub_apply, map_sub, he', Matrix.add_apply, map_add, Matrix.smul_apply,
      smul_eq_mul, map_mul, (toZModPow_eq_zero_iff p n q).mpr dvd_rfl,
      zero_mul, add_zero, sub_self]
  let x : congruence p n := ⟨g, hgn⟩
  refine ⟨Additive.ofMul x, ?_⟩
  have hgx := congruenceDeviation_spec p n x
  change g.val = _ at hgx
  have ha' : (PadicInt.toZModPow m).mapMatrix (congruenceDeviation p n x) =
      (PadicInt.toZModPow m).mapMatrix A := by
    ext i j
    have hij := he i j
    rw [hgx, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply] at hij
    simp only [smul_eq_mul, map_add] at hij
    have hz : f (q * (congruenceDeviation p n x i j - A i j)) = 0 := by
      rw [mul_sub, map_sub, sub_eq_zero]
      exact add_left_cancel hij
    have hd := (hzero _).mp hz
    rwa [map_sub, sub_eq_zero] at hd
  exact ha'.trans hA

/-- The complex trace character of Kₙ at precision m. -/
noncomputable def vertexTraceCharacter (n m : ℕ) (hm : m ≤ n)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) : congruence p n →* ℂˣ :=
  (ZMod.stdAddChar.toMonoidHom.comp
    (AddMonoidHom.toMultiplicative
      ((traceWith p B).comp (dividedCongruenceSymbol p n m hm)))).toHomUnits

theorem vertexTraceCharacter_apply (n m : ℕ) (hm : m ≤ n)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (x : congruence p n) :
    (vertexTraceCharacter p n m hm B x : ℂ) =
      ZMod.stdAddChar (B * dividedCongruenceSymbol p n m hm (Additive.ofMul x)).trace := rfl

/-- Evaluate the divided symbol from an integral expression for the input. -/
theorem dividedCongruenceSymbol_of_eq (n m : ℕ) (hm : m ≤ n) (x : congruence p n)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hx : x.val.val = 1 + ((p : ℤ_[p]) ^ n) • A) :
    dividedCongruenceSymbol p n m hm (Additive.ofMul x) =
      (PadicInt.toZModPow m).mapMatrix A :=
  congrArg (PadicInt.toZModPow m).mapMatrix (congruenceDeviation_unique p n x A hx)

/-- The divided symbol on Kₙ forgets exactly the congruence subgroup Kₙ₊ₘ. -/
theorem dividedCongruenceSymbol_eq_zero_iff (n m : ℕ) (hm : m ≤ n) (x : congruence p n) :
    dividedCongruenceSymbol p n m hm (Additive.ofMul x) = 0 ↔
      x.val ∈ congruence p (n + m) := by
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  rw [mem_congruence_iff', ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change PadicInt.toZModPow m (congruenceDeviation p n x i j) = 0 ↔ _
  rw [toZModPow_eq_zero_iff, congruenceDeviation_spec p n x, add_sub_cancel_left,
    Matrix.smul_apply, smul_eq_mul, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ hp)]

/-- The vertex character of precision m on Kₙ is trivial on Kₙ₊ₘ. -/
theorem vertexTraceCharacter_eq_one_of_mem (n m : ℕ) (hm : m ≤ n)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (x : congruence p n)
    (hx : x.val ∈ congruence p (n + m)) : vertexTraceCharacter p n m hm B x = 1 := by
  rw [← Units.val_inj, vertexTraceCharacter_apply,
    (dividedCongruenceSymbol_eq_zero_iff p n m hm x).mpr hx]
  simp

/-- The stabilizer is the coadjoint stabilizer of the parameter modulo scalars. -/
theorem vertexTrace_stabilizer_iff (n m : ℕ) (hm : m ≤ n)
    (B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ m))) (g : SLZ p) :
    stabilizesCharacter p (vertexTraceCharacter p n m hm B) g ↔
      ∃ c : ZMod (p ^ m), (reduceMod p m g⁻¹).val * B * (reduceMod p m g).val = B + c • 1 := by
  let H := congruence p n
  have hg : g ∈ Subgroup.normalizer (H : Set (SLZ p)) := by
    letI : H.Normal := congruence_normal p n
    exact Subgroup.mem_normalizer_iff.mpr fun x =>
      ⟨fun hx => (congruence_normal p n).conj_mem x hx g, fun hx => by
        simpa [mul_assoc] using (congruence_normal p n).conj_mem _ hx g⁻¹⟩
  have h1 : stabilizesCharacter p (vertexTraceCharacter p n m hm B) g ↔
      ∀ x : congruence p n,
        (((reduceMod p m g⁻¹).val * B * (reduceMod p m g).val - B) *
          dividedCongruenceSymbol p n m hm (Additive.ofMul x)).trace = 0 := by
    have he (x : congruence p n) :
        vertexTraceCharacter p n m hm B
            ⟨g * x.val * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg x).mp x.property⟩ =
          vertexTraceCharacter p n m hm B x ↔
        (((reduceMod p m g⁻¹).val * B * (reduceMod p m g).val - B) *
          dividedCongruenceSymbol p n m hm (Additive.ofMul x)).trace = 0 := by
      rw [← Units.val_inj, vertexTraceCharacter_apply, vertexTraceCharacter_apply,
        (ZMod.injective_stdAddChar (N := p ^ m)).eq_iff, dividedCongruenceSymbol_conj,
        map_inv, trace_conjugate, sub_mul, Matrix.trace_sub, sub_eq_zero]
    exact ⟨fun ⟨_, h⟩ x => (he x).mp (h x), fun h => ⟨hg, fun x => (he x).mpr (h x)⟩⟩
  rw [h1]
  have hs : (∃ c : ZMod (p ^ m),
      (reduceMod p m g⁻¹).val * B * (reduceMod p m g).val - B = c • 1) ↔ _ :=
    exists_congr fun c => sub_eq_iff_eq_add'
  rw [← hs, ← traceForm_trivial_iff_scalar p]
  constructor
  · intro h Y hY
    obtain ⟨x, rfl⟩ := dividedCongruenceSymbol_surjective p n m hm Y hY
    exact h (Additive.toMul x)
  · intro h x
    exact h _ (dividedCongruenceSymbol_trace_zero p n m hm (Additive.ofMul x))

/-- The matrix of multiplication by a primitive cube root of unity. -/
def ellipticCompanion (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, -1]

theorem mem_ellipticTorus_iff_commute {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    g ∈ ellipticTorus R ↔ g.val * ellipticCompanion R = ellipticCompanion R * g.val := by
  change (∃ x y, g.val = !![x, -y; y, x-y]) ↔ _
  constructor
  · rintro ⟨x, y, hg⟩
    rw [hg, ellipticCompanion, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro h
    rw [ellipticCompanion, Matrix.eta_fin_two g.val, Matrix.mul_fin_two, Matrix.mul_fin_two] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
    simp at h00 h10
    refine ⟨g.val 0 0, g.val 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [sub_eq_add_neg]

theorem ellipticCompanion_add_scalar_conj {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (c : R)
    (h : (g⁻¹).val * ellipticCompanion R * g.val = ellipticCompanion R + c • 1) :
    2 * c = 0 ∧ c * c = c := by
  have ht : (g⁻¹.val * ellipticCompanion R * g.val).trace = -1 := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← (Matrix.SpecialLinearGroup.coe_mul g g⁻¹),
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]
    simp [ellipticCompanion, Matrix.trace_fin_two_of]
  have hd : (g⁻¹.val * ellipticCompanion R * g.val).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, g.property, (g⁻¹).property]
    simp [ellipticCompanion, Matrix.det_fin_two_of]
  have he : ellipticCompanion R + c • (1 : Matrix (Fin 2) (Fin 2) R) =
      !![c, -1; 1, c - 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ellipticCompanion, add_comm, sub_eq_add_neg]
  rw [h, he, Matrix.trace_fin_two_of] at ht
  rw [h, he, Matrix.det_fin_two_of] at hd
  exact ⟨by linear_combination ht, by linear_combination hd⟩

/-- At dyadic precision at least two, a scalar shift preserving the
conjugacy class of the companion matrix must vanish. -/
theorem ellipticCompanion_stab_iff (m : ℕ) (hm : 2 ≤ m)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m))) :
    (∃ c : ZMod (2 ^ m), (g⁻¹).val * ellipticCompanion _ * g.val = ellipticCompanion _ + c • 1) ↔
      g ∈ ellipticTorus (ZMod (2 ^ m)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (n := 2) (by decide) hm
  letI : Fact (1 < 2 ^ m) := ⟨by omega⟩
  letI : IsLocalRing (ZMod (2 ^ m)) :=
    IsLocalRing.of_surjective' (PadicInt.toZModPow (p := 2) m) (toZModPow_surjective 2 m)
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h2, hsq⟩ := ellipticCompanion_add_scalar_conj g c hc
    have h01 : c = 0 ∨ c = 1 := by
      have hz : c * (1 - c) = 0 := by linear_combination -hsq
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with hu | hu
      · right
        have he := hu.mul_left_cancel (hz.trans (mul_zero _).symm)
        exact (sub_eq_zero.mp he).symm
      · left
        exact hu.mul_right_cancel (hz.trans (zero_mul _).symm)
    have hc0 : c = 0 := by
      rcases h01 with h0 | rfl
      · exact h0
      · simp only [mul_one] at h2
        have hd : 2 ^ m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 ^ m)).mp (by exact_mod_cast h2)
        have hle' := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
    rw [hc0, zero_smul, add_zero] at hc
    rw [mem_ellipticTorus_iff_commute]
    have h' := congrArg (g.val * ·) hc
    simpa only [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul] using h'.symm
  · intro hg
    refine ⟨0, ?_⟩
    rw [zero_smul, add_zero, mul_assoc, ← (mem_ellipticTorus_iff_commute g).mp hg, ← mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul]

/-- For the unramified companion parameter the dyadic vertex stabilizer
is the inverse image of the finite norm-one torus, at precision m ≥ 2. -/
theorem unramifiedVertex_stabilizer_iff [Fact (Nat.Prime 2)] (n m : ℕ)
    (hm : m ≤ n) (h2 : 2 ≤ m) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n m hm (ellipticCompanion _)) g ↔
      reduceMod 2 m g ∈ ellipticTorus (ZMod (2 ^ m)) := by
  rw [vertexTrace_stabilizer_iff, map_inv, ellipticCompanion_stab_iff m h2]

/-- At precision one the whole finite special linear group fixes the
companion modulo scalars. -/
theorem ellipticCompanion_stab_mod_two
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) :
    ∃ c : ZMod 2, (g⁻¹).val * ellipticCompanion _ * g.val = ellipticCompanion _ + c • 1 := by
  have h (a b c d : ZMod 2) : a * d - b * c = 1 →
      ∃ s : ZMod 2, !![d,-b;-c,a] * ellipticCompanion _ * !![a,b;c,d] =
        ellipticCompanion _ + s • 1 := by
    revert a b c d
    decide
  obtain ⟨s, hs⟩ := h (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    (by simpa only [Matrix.det_fin_two] using g.property)
  refine ⟨s, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.eta_fin_two g.val, Matrix.adjugate_fin_two]
  exact hs

/-- The exceptional precision-one stabilizer is all of SL₂(ℤ₂). -/
theorem unramifiedVertex_stabilizer_at_one [Fact (Nat.Prime 2)] (n : ℕ)
    (hn : 1 ≤ n) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n 1 hn (ellipticCompanion _)) g := by
  rw [vertexTrace_stabilizer_iff, map_inv]
  exact ellipticCompanion_stab_mod_two (reduceMod 2 1 g)

section DyadicLift

variable [Fact (Nat.Prime 2)]

open Polynomial in
private theorem lift_norm_adjust_left (m : ℕ) (hm : 1 ≤ m) (x y : ℤ_[2])
    (hy : ¬ (2 : ℤ_[2]) ∣ y)
    (hxy : (2 : ℤ_[2]) ^ m ∣ x ^ 2 - x * y + y ^ 2 - 1) :
    ∃ z : ℤ_[2], z ^ 2 - z * y + y ^ 2 = 1 ∧
      PadicInt.toZModPow m z = PadicInt.toZModPow m x := by
  let F : Polynomial ℤ_[2] := X ^ 2 - C y * X + C (y ^ 2 - 1)
  have hf (z : ℤ_[2]) : F.aeval z = z ^ 2 - z * y + y ^ 2 - 1 := by
    simp [F]
    ring
  have hder : F.derivative.aeval x = 2 * x - y := by
    simp [F, derivative_mul, derivative_pow]
  have hu : IsUnit (2 * x - y) := by
    by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    exact hy (by simpa using dvd_sub (dvd_mul_right (2 : ℤ_[2]) x) hd)
  have hv : ‖F.derivative.aeval x‖ = 1 := hder ▸ PadicInt.isUnit_iff.mp hu
  have hsmall : ‖F.aeval x‖ < ‖F.derivative.aeval x‖ ^ 2 := by
    rw [hv, one_pow, hf, PadicInt.norm_lt_one_iff_dvd]
    exact (pow_one (2 : ℤ_[2]) ▸ pow_dvd_pow (2 : ℤ_[2]) hm).trans hxy
  obtain ⟨z, hz, hclose, _⟩ := hensels_lemma hsmall
  have hn : z ^ 2 - z * y + y ^ 2 = 1 := by rw [hf, sub_eq_zero] at hz; exact hz
  have hzd : (2 : ℤ_[2]) ∣ z - x := by
    rw [hv] at hclose
    exact (PadicInt.norm_lt_one_iff_dvd _).mp hclose
  have hunit : IsUnit (z + x - y) := by
    by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    have hh : (2 : ℤ_[2]) ∣ z + x := by
      convert dvd_add hzd (dvd_mul_right (2 : ℤ_[2]) x) using 1
      ring
    exact hy (by simpa using dvd_sub hh hd)
  refine ⟨z, hn, ?_⟩
  rw [← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff]
  have hprod : (2 : ℤ_[2]) ^ m ∣ (z - x) * (z + x - y) := by
    convert dvd_neg.mpr hxy using 1
    linear_combination hn
  exact (hunit.dvd_mul_right).mp hprod

/-- Each finite point of the unramified norm-one torus lifts integrally. -/
theorem ellipticTorus_reduce_surjective (m : ℕ) (hm : 1 ≤ m)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (2 ^ m)))
    (hg : g ∈ ellipticTorus (ZMod (2 ^ m))) :
    ∃ t ∈ ellipticTorus ℤ_[2], reduceMod 2 m t = g := by
  obtain ⟨a, b, hg⟩ := hg
  obtain ⟨x, hx⟩ := toZModPow_surjective 2 m a
  obtain ⟨y, hy⟩ := toZModPow_surjective 2 m b
  have hdet := g.property
  rw [hg, Matrix.det_fin_two_of] at hdet
  have hd : (2 : ℤ_[2]) ^ m ∣ x ^ 2 - x * y + y ^ 2 - 1 := by
    apply (toZModPow_eq_zero_iff 2 m _).mp
    rw [map_sub, map_add, map_sub, map_pow, map_pow, map_mul, hx, hy, map_one]
    linear_combination hdet
  have hLift : ∃ x' y' : ℤ_[2], x' ^ 2 - x' * y' + y' ^ 2 = 1 ∧
      PadicInt.toZModPow m x' = a ∧ PadicInt.toZModPow m y' = b := by
    by_cases hy' : (2 : ℤ_[2]) ∣ y
    · have hx' : ¬ (2 : ℤ_[2]) ∣ x := by
        intro h
        have hd' : (2 : ℤ_[2]) ∣ x ^ 2 - x * y + y ^ 2 - 1 := by
          apply dvd_trans _ hd
          simpa using pow_dvd_pow (2 : ℤ_[2]) hm
        have hsum : (2 : ℤ_[2]) ∣ x ^ 2 - x * y + y ^ 2 :=
          dvd_add (dvd_sub (by rw [pow_two]; exact h.mul_right _) (h.mul_right _))
            (by rw [pow_two]; exact hy'.mul_right _)
        have h1 : (2 : ℤ_[2]) ∣ 1 := by simpa using dvd_sub hsum hd'
        exact (by simpa using (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[2])).mpr h1 : False)
      have hd' : (2 : ℤ_[2]) ^ m ∣ y ^ 2 - y * x + x ^ 2 - 1 := by
        convert hd using 1
        ring
      obtain ⟨z, hz, hzm⟩ := lift_norm_adjust_left m hm y x hx' hd'
      refine ⟨x, z, ?_, hx, hzm.trans hy⟩
      linear_combination hz
    · obtain ⟨z, hz, hzm⟩ := lift_norm_adjust_left m hm x y hy' hd
      exact ⟨z, y, hz, hzm.trans hx, hy⟩
  obtain ⟨x', y', hn, hx', hy'⟩ := hLift
  let t : SLZ 2 := ⟨!![x', -y'; y', x' - y'], by
    rw [Matrix.det_fin_two_of]
    linear_combination hn⟩
  refine ⟨t, ⟨x', y', rfl⟩, ?_⟩
  apply Subtype.ext
  rw [hg]
  ext i j
  rw [reduceMod_coe_apply]
  fin_cases i <;> fin_cases j <;> simp [t, hx', hy']

end DyadicLift

section DyadicStabilizer

variable [Fact (Nat.Prime 2)]

/-- The integral stabilizer of the companion character is the product of
the integral norm-one torus and the precision-m congruence subgroup. -/
theorem unramifiedVertex_stabilizer_iff_torus_mul_congruence (n m : ℕ)
    (hm : m ≤ n) (h2 : 2 ≤ m) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n m hm (ellipticCompanion _)) g ↔
      ∃ t ∈ ellipticTorus ℤ_[2], ∃ k ∈ congruence 2 m, g = t * k := by
  rw [unramifiedVertex_stabilizer_iff n m hm h2]
  constructor
  · intro hg
    obtain ⟨t, ht, he⟩ := ellipticTorus_reduce_surjective m (by omega) _ hg
    refine ⟨t, ht, t⁻¹ * g, ?_, by simp⟩
    change reduceMod 2 m (t⁻¹ * g) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · rintro ⟨t, ht, k, hk, rfl⟩
    change reduceMod 2 m k = 1 at hk
    rw [map_mul, hk, mul_one]
    obtain ⟨x, y, he⟩ := ht
    refine ⟨PadicInt.toZModPow m x, PadicInt.toZModPow m y, ?_⟩
    ext i j
    rw [reduceMod_coe_apply, he]
    fin_cases i <;> fin_cases j <;> simp

private theorem sphereJ_reduce_scalar (m : ℕ) (hm : 2 ≤ m) (k : SLZ 2)
    (hk : k ∈ sphereJ 2 m) :
    reduceMod 2 m k ∈ ellipticTorus (ZMod (2 ^ m)) := by
  obtain ⟨h01, h10⟩ := sphereJ_reduceMod_offdiag 2 m (by omega) k hk
  let x := (reduceMod 2 m k).val 0 0
  let y := (reduceMod 2 m k).val 1 1
  have hdet := (reduceMod 2 m k).property
  rw [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] at hdet
  change x * y = 1 at hdet
  have hx : x * x = 1 := by
    have hdiv : (2 : ℤ_[2]) ^ (m - 1) ∣ k.val 0 0 - 1 := by
      have he := hk.1 0
      simpa [sphereExp] using he
    obtain ⟨a, ha⟩ := hdiv
    have hval : k.val 0 0 = 1 + (2 : ℤ_[2]) ^ (m - 1) * a := eq_add_of_sub_eq' ha
    have hd : (2 : ℤ_[2]) ^ m ∣ k.val 0 0 * k.val 0 0 - 1 := by
      rw [hval]
      have H : (1 + (2 : ℤ_[2]) ^ (m - 1) * a) *
          (1 + (2 : ℤ_[2]) ^ (m - 1) * a) - 1 =
          (2 * (2 : ℤ_[2]) ^ (m - 1)) * a + ((2 : ℤ_[2]) ^ ((m - 1) + (m - 1))) * a * a := by
        rw [pow_add]
        ring
      rw [H, ← pow_succ', show m - 1 + 1 = m by omega]
      exact dvd_add (dvd_mul_right _ _)
        (((pow_dvd_pow (2 : ℤ_[2]) (by omega)).mul_right _).mul_right _)
    have he := (toZModPow_eq_zero_iff 2 m _).mpr hd
    simpa only [x, reduceMod_coe_apply, map_sub, map_mul, map_one, sub_eq_zero] using he
  have hy : y = x := by
    calc
      y = (x * x) * y := by rw [hx, one_mul]
      _ = x := by rw [mul_assoc, hdet, mul_one]
  refine ⟨x, 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simpa using h01
  · simpa using h10
  · simpa [x, y] using hy

/-- Adjoining the vertex sphere subgroup gives the same integral stabilizer. -/
theorem unramifiedVertex_stabilizer_iff_torus_mul_sphere (n m : ℕ)
    (hm : m ≤ n) (h2 : 2 ≤ m) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 n m hm (ellipticCompanion _)) g ↔
      ∃ t ∈ ellipticTorus ℤ_[2], ∃ k ∈ sphereJ 2 m, g = t * k := by
  constructor
  · intro h
    obtain ⟨t, ht, k, hk, he⟩ :=
      (unramifiedVertex_stabilizer_iff_torus_mul_congruence n m hm h2 g).mp h
    exact ⟨t, ht, k, (congruence_le_sphereJ 2 m (by omega)).1 hk, he⟩
  · rintro ⟨t, ht, k, hk, rfl⟩
    have ht' := (unramifiedVertex_stabilizer_iff_torus_mul_congruence n m hm h2 t).mpr
      ⟨t, ht, 1, Subgroup.one_mem _, (mul_one _).symm⟩
    rw [unramifiedVertex_stabilizer_iff n m hm h2] at ht' ⊢
    rw [map_mul]
    exact Subgroup.mul_mem _ ht' (sphereJ_reduce_scalar m h2 k hk)

end DyadicStabilizer

section DyadicEdge

variable [Fact (Nat.Prime 2)]

private theorem edge_mem_iff_divided_lower (n : ℕ) (hn : 1 ≤ n) (x : congruence 2 n) :
    x.val ∈ sphereJr 2 n ↔ dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul x) 1 0 = 0 := by
  have hor : (2 : ℤ_[2]) ^ n ∣ x.val.val 0 1 :=
    ((mem_congruence_iff 2 n x.val).mp x.property).2 0 1 (by decide)
  have hdiag := ((mem_congruence_iff 2 n x.val).mp x.property).1
  have hs : n - 1 + 1 = n := by omega
  have hJ : x.val ∈ sphereJr 2 n ↔ (2 : ℤ_[2]) ^ (n + 1) ∣ x.val.val 1 0 := by
    change ((∀ i, (2 : ℤ_[2]) ^ (n - sphereExp 2 + 1) ∣ (x.val.val i i - 1)) ∧
      (2 : ℤ_[2]) ^ (n - sphereExp 2 + sphereExp 2) ∣ x.val.val 0 1 ∧
      (2 : ℤ_[2]) ^ (n - sphereExp 2 + sphereExp 2 + 1) ∣ x.val.val 1 0) ↔ _
    simp only [sphereExp, if_true, hs, hor, true_and]
    exact ⟨And.right, fun h => ⟨hdiag, h⟩⟩
  rw [hJ]
  change _ ↔ PadicInt.toZModPow 1 (congruenceDeviation 2 n x 1 0) = 0
  rw [toZModPow_eq_zero_iff, pow_add]
  conv_lhs => rw [congruenceDeviation_spec 2 n x]
  simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    zero_add, Matrix.smul_apply, smul_eq_mul]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (2 : ℤ_[2]) ≠ 0))

private theorem dyadic_edge_le_congruence (n : ℕ) (hn : 1 ≤ n) :
    sphereJr 2 n ≤ congruence 2 n := by
  intro x hx
  have hs : n - 1 + 1 = n := by omega
  obtain ⟨hd, hu, hl⟩ := hx
  change (∀ i, (2 : ℤ_[2]) ^ (n - sphereExp 2 + 1) ∣ (x.val i i - 1)) at hd
  simp only [sphereExp, if_true, hs] at hd hu hl
  apply (mem_congruence_iff 2 n x).mpr
  refine ⟨hd, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hu
  · exact (pow_dvd_pow _ (Nat.le_succ n)).trans hl
  · exact (hij rfl).elim

private theorem conj_lower_for_edge (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (ht : A.trace = 0) (hl : A 1 0 = 0) :
    (g.val * A * (g⁻¹).val) 1 0 = -(g.val 1 0)^2 * A 0 1 := by
  have hdiag : A 1 1 = A 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    have h := neg_eq_of_add_eq_zero_left ht
    simpa using h
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.eta_fin_two g.val, Matrix.eta_fin_two A,
    Matrix.adjugate_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  change (g.val 1 0 * A 0 0 + g.val 1 1 * A 1 0) * g.val 1 1 +
    (g.val 1 0 * A 0 1 + g.val 1 1 * A 1 1) * (-g.val 1 0) =
      -(g.val 1 0)^2 * A 0 1
  rw [hdiag, hl]
  ring

/-- The normalizer of the dyadic edge filtration in K is the Iwahori.
Here the Iwahori condition is that the lower-left entry vanishes modulo 2. -/
theorem sphereJr_normalizer_iff (n : ℕ) (hn : 1 ≤ n) (g : SLZ 2) :
    g ∈ Subgroup.normalizer (sphereJr 2 n : Set (SLZ 2)) ↔
      (reduceMod 2 1 g).val 1 0 = 0 := by
  have ha : ∀ x : congruence 2 n, x.val ∈ sphereJr 2 n →
      (dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul x)) 1 0 = 0 :=
    fun x hx => (edge_mem_iff_divided_lower n hn x).mp hx
  have hi (g : SLZ 2) (hg : (reduceMod 2 1 g).val 1 0 = 0)
      (x : SLZ 2) (hx : x ∈ sphereJr 2 n) : g * x * g⁻¹ ∈ sphereJr 2 n := by
    let y : congruence 2 n := ⟨x, dyadic_edge_le_congruence n hn hx⟩
    let z : congruence 2 n := ⟨g * x * g⁻¹, (congruence_normal 2 n).conj_mem _ y.property g⟩
    apply (edge_mem_iff_divided_lower n hn z).mpr
    change dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul
      (⟨g * y.val * g⁻¹, z.property⟩ : congruence 2 n)) 1 0 = 0
    rw [dividedCongruenceSymbol_conj, map_inv, conj_lower_for_edge _ _
      (dividedCongruenceSymbol_trace_zero 2 n 1 hn (Additive.ofMul y)) (ha y hx), hg]
    simp
  constructor
  · intro hg
    let E : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    obtain ⟨x, he⟩ := dividedCongruenceSymbol_surjective 2 n 1 hn E
      (by simp [E, Matrix.trace_fin_two_of])
    let y := Additive.toMul x
    have hy : y.val ∈ sphereJr 2 n := (edge_mem_iff_divided_lower n hn y).mpr
      (by change dividedCongruenceSymbol 2 n 1 hn x 1 0 = _; rw [he]; rfl)
    let z : congruence 2 n :=
      ⟨g * y.val * g⁻¹, (congruence_normal 2 n).conj_mem _ y.property g⟩
    have hz := ha z ((Subgroup.mem_normalizer_iff.mp hg y.val).mp hy)
    change dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul
      (⟨g * y.val * g⁻¹, z.property⟩ : congruence 2 n)) 1 0 = 0 at hz
    rw [dividedCongruenceSymbol_conj, map_inv] at hz
    change ((reduceMod 2 1 g).val * dividedCongruenceSymbol 2 n 1 hn x *
      ((reduceMod 2 1 g)⁻¹).val) 1 0 = 0 at hz
    rw [he, conj_lower_for_edge _ _ (by simp [E, Matrix.trace_fin_two_of]) rfl] at hz
    have hsq : (reduceMod 2 1 g).val 1 0 ^ 2 = 0 := by
      simpa [E] using hz
    exact (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq))
  · intro hg
    have hg' : (reduceMod 2 1 g⁻¹).val 1 0 = 0 := by
      rw [map_inv, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.eta_fin_two (reduceMod 2 1 g).val, Matrix.adjugate_fin_two]
      simpa using neg_eq_zero.mpr hg
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    exact ⟨hi g hg x, fun hx => by simpa [mul_assoc] using hi g⁻¹ hg' _ hx⟩

private theorem conjugate_upper_trace_zero_mod_two
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) (hg : g.val 1 0 = 0)
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (ht : A.trace = 0) (hl : A 1 0 = 0) :
    g.val * A * (g⁻¹).val = A := by
  have hd := g.property
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
  have h0 : g.val 0 0 = 1 := by
    have h : g.val 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hd; exact zero_ne_one hd
    have hcases (z : ZMod 2) : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (hcases _).resolve_left h
  have h1 : g.val 1 1 = 1 := by simpa [h0] using hd
  have hdiag : A 1 1 = A 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    simpa using neg_eq_of_add_eq_zero_left ht
  have hc : g.val * A = A * g.val := by
    rw [Matrix.eta_fin_two g.val, Matrix.eta_fin_two A, h0, h1, hg, hdiag, hl,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm, mul_comm]
  rw [hc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

private theorem reduce_eq_of_divided_eq (n : ℕ) (hn : 1 ≤ n) (x y : congruence 2 n)
    (h : dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul x) =
      dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul y)) :
    reduceMod 2 (n + 1) x.val = reduceMod 2 (n + 1) y.val := by
  apply Subtype.ext
  ext i j
  rw [reduceMod_coe_apply, reduceMod_coe_apply, congruenceDeviation_spec 2 n x,
    congruenceDeviation_spec 2 n y, Matrix.add_apply, Matrix.add_apply, map_add, map_add]
  apply congrArg (fun z => PadicInt.toZModPow (n + 1)
    ((1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) + z)
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    ← sub_eq_zero, ← map_sub, ← mul_sub, toZModPow_eq_zero_iff, pow_add]
  apply mul_dvd_mul_left
  apply (toZModPow_eq_zero_iff 2 1 _).mp
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A i j) h

/-- At the first nontrivial precision n+1, every dyadic edge trace
character has stabilizer equal to the Iwahori in K. -/
theorem edgeTrace_stabilizer_first_precision (n : ℕ)
    (hm : n + 1 ≤ 2 * (n - sphereExp 2))
    (B : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (n + 1)))) (g : SLZ 2) :
    stabilizesCharacter 2 (edgeTraceCharacter 2 n (n + 1) hm B) g ↔
      (reduceMod 2 1 g).val 1 0 = 0 := by
  have hn : 1 ≤ n := by omega
  rw [← sphereJr_normalizer_iff n hn]
  refine ⟨fun ⟨hg, _⟩ => hg, fun hg => ⟨hg, fun x => ?_⟩⟩
  let y : congruence 2 n := ⟨x.val, dyadic_edge_le_congruence n hn x.property⟩
  let z : congruence 2 n :=
    ⟨g * y.val * g⁻¹, (congruence_normal 2 n).conj_mem _ y.property g⟩
  have he : dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul z) =
      dividedCongruenceSymbol 2 n 1 hn (Additive.ofMul y) := by
    change dividedCongruenceSymbol 2 n 1 hn
      (Additive.ofMul (⟨g * y.val * g⁻¹, z.property⟩ : congruence 2 n)) = _
    rw [dividedCongruenceSymbol_conj, map_inv]
    exact conjugate_upper_trace_zero_mod_two _ ((sphereJr_normalizer_iff n hn g).mp hg) _
      (dividedCongruenceSymbol_trace_zero 2 n 1 hn (Additive.ofMul y))
      ((edge_mem_iff_divided_lower n hn y).mp x.property)
  rw [← Units.val_inj, edgeTraceCharacter_apply, edgeTraceCharacter_apply]
  change ZMod.stdAddChar (B * ((reduceMod 2 (n + 1) z.val).val - 1)).trace =
    ZMod.stdAddChar (B * ((reduceMod 2 (n + 1) y.val).val - 1)).trace
  rw [reduce_eq_of_divided_eq n hn z y he]

end DyadicEdge

end PadicPlancherelSL2.SLZ
