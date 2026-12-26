import PadicPlancherelSL2.Representation.SteinbergDiscrete

/-!
# Square-integrability of Steinberg coefficients

In the open cell the dominant diagonal contracts the support of a vector.
A finite translation average reduces the calculation against a smooth functional
to the indicator of the unit ball. At depth n that ball splits into p^(2n)
translates of its contraction. The same residue classes give a cover by at
most 2 p^(2n) translates of K, so the squared coefficients are summable.
-/

noncomputable section

namespace PadicPlancherelSL2.G
namespace SteinbergL2Proof

open Matrix MeasureTheory Filter Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

private def u (x : ℚ_[p]) : G p :=
  ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

private def cell (x : ℚ_[p]) : G p :=
  ⟨!![0, -1; 1, x], by simp [det_fin_two_of]⟩

private def a (p n : ℕ) [Fact p.Prime] : G p :=
  ⟨!![(p : ℚ_[p]) ^ n, 0; 0, ((p : ℚ_[p]) ^ n)⁻¹], by
    simp [det_fin_two_of, (Fact.out : p.Prime).ne_zero]⟩

private lemma nz (p n : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ^ n ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma u_cont : Continuous (u (p := p)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

private lemma u_zero : u (0 : ℚ_[p]) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u]

private lemma u_add (x y : ℚ_[p]) : u (x + y) = u x * u y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma a_add (p m n : ℕ) [Fact p.Prime] : a p (m + n) = a p m * a p n := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, Matrix.mul_apply, Fin.sum_univ_two, pow_add, mul_comm]

private lemma a_u (n : ℕ) (x : ℚ_[p]) :
    a p n * u x = u ((p : ℚ_[p]) ^ (2 * n) * x) * a p n := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a, u, Matrix.mul_apply, Fin.sum_univ_two, mul_comm 2 n, pow_mul]
  field_simp [nz p n]

private lemma u_K (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : u x ∈ K p := by
  refine ⟨⟨!![1, (⟨x, h⟩ : ℤ_[p]); 0, 1], by simp [det_fin_two_of]⟩, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma shrink (n : ℕ) : ‖(p : ℚ_[p]) ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le

private def digit {m : ℕ} (i : ZMod (p ^ m)) : ℚ_[p] := (i.val : ℚ_[p])

private lemma digit_norm {m : ℕ} (i : ZMod (p ^ m)) : ‖digit i‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one ℚ_[p] i.val

private lemma digit_iff {m : ℕ} (x : ℤ_[p]) (i : ZMod (p ^ m)) :
    ‖(x : ℚ_[p]) - digit i‖ ≤ ‖(p : ℚ_[p]) ^ m‖ ↔ PadicInt.toZModPow m x = i := by
  rw [Padic.norm_p_pow]
  have e : (x : ℚ_[p]) - digit i = ((x - (i.val : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    rfl
  rw [e, ← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_eq_zero]

private lemma residue (m : ℕ) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ i : ZMod (p ^ m), ∃ z : ℚ_[p], ‖z‖ ≤ 1 ∧ x = digit i + (p : ℚ_[p]) ^ m * z := by
  let y : ℤ_[p] := ⟨x, hx⟩
  let i := PadicInt.toZModPow m y
  refine ⟨i, (x - digit i) / (p : ℚ_[p]) ^ m, ?_, ?_⟩
  · rw [norm_div]
    exact div_le_one_of_le₀ ((digit_iff y i).mpr rfl) (norm_nonneg _)
  · rw [mul_div_cancel₀ _ (nz p m), add_sub_cancel]

private lemma weyl_K (p : ℕ) [Fact p.Prime] : cell (0 : ℚ_[p]) ∈ K p := by
  refine ⟨⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Eliminate the top right entry using an integral row operation.
The bottom row determines the depth of the diagonal. -/
private lemma pivot (g : G p) (ha : ‖g.val 0 0‖ ≤ ‖g.val 1 1‖)
    (hb : ‖g.val 0 1‖ ≤ ‖g.val 1 1‖) (hc : ‖g.val 1 0‖ ≤ ‖g.val 1 1‖) :
    ∃ (n : ℕ) (y : ℚ_[p]), ‖y‖ ≤ 1 ∧ ∃ k ∈ K p, g = u y * a p n * k := by
  let d := g.val 1 1
  have det : g.val 0 0 * d - g.val 0 1 * g.val 1 0 = 1 := by
    simpa only [det_fin_two] using g.property
  have hd : 1 ≤ ‖d‖ := by
    have h := Padic.nonarchimedean (g.val 0 0 * d) (-(g.val 0 1 * g.val 1 0))
    rw [← sub_eq_add_neg, det, norm_one, norm_neg, norm_mul, norm_mul] at h
    have h' : 1 ≤ ‖d‖ * ‖d‖ := h.trans (max_le
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul hb hc (norm_nonneg _) (norm_nonneg _)))
    nlinarith [norm_nonneg d]
  have hd0 : d ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hd)
  let n := (-d.valuation).toNat
  have hn : ‖d‖ = (p : ℝ) ^ n := by
    rw [Padic.norm_eq_zpow_neg_valuation hd0] at hd ⊢
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [← zpow_natCast, Int.toNat_of_nonneg ((one_le_zpow_iff_right₀ hp).mp hd)]
  let t := (p : ℚ_[p]) ^ n
  have ht : t ≠ 0 := nz p n
  have htd : ‖t * d‖ = 1 := by
    rw [norm_mul, hn, Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  let v : ℤ_[p] := ⟨t * d, htd.le⟩
  let w : ℤ_[p] := ⟨(t * d)⁻¹, by rw [norm_inv, htd, inv_one]⟩
  let z : ℤ_[p] := ⟨t * g.val 1 0, by
    rw [← htd, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)⟩
  have hw : w * v = 1 := by
    apply PadicInt.ext
    exact inv_mul_cancel₀ (mul_ne_zero ht hd0)
  let k : SLZ p := ⟨!![w, 0; z, v], by simp [det_fin_two_of, hw]⟩
  refine ⟨n, g.val 0 1 / d, by rw [norm_div]; exact div_le_one_of_le₀ hb (norm_nonneg _),
    SLZ.toG p k, ⟨k, rfl⟩, ?_⟩
  apply Subtype.ext
  have ek : (SLZ.toG p k).val = !![(t * d)⁻¹, 0; t * g.val 1 0, t * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change g.val = (!![1, g.val 0 1 / d; 0, 1] * !![t, 0; 0, t⁻¹]) * (SLZ.toG p k).val
  rw [ek]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← show d = g.val 1 1 from rfl] <;>
    field_simp
  all_goals linear_combination det

private lemma rows (g : G p)
    (h : max ‖g.val 0 0‖ ‖g.val 0 1‖ ≤ max ‖g.val 1 0‖ ‖g.val 1 1‖) :
    ∃ (n : ℕ) (y : ℚ_[p]), ‖y‖ ≤ 1 ∧ ∃ k ∈ K p, g = u y * a p n * k := by
  rcases le_total ‖g.val 1 0‖ ‖g.val 1 1‖ with hc | hc
  · rw [max_eq_right hc, max_le_iff] at h
    exact pivot g h.1 h.2 hc
  rw [max_eq_left hc, max_le_iff] at h
  obtain ⟨n, y, hy, k, hk, he⟩ := pivot (g * cell 0)
    (by simpa [cell, Matrix.mul_apply, Fin.sum_univ_two] using h.2)
    (by simpa [cell, Matrix.mul_apply, Fin.sum_univ_two] using h.1)
    (by simpa [cell, Matrix.mul_apply, Fin.sum_univ_two] using hc)
  exact ⟨n, y, hy, k * (cell 0)⁻¹, (K p).mul_mem hk ((K p).inv_mem (weyl_K p)),
    by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩

private def flipRow (p : ℕ) [Fact p.Prime] (b : Bool) : G p :=
  if b then (cell 0)⁻¹ else 1

private lemma decompose (g : G p) :
    ∃ (b : Bool) (n : ℕ) (y : ℚ_[p]), ‖y‖ ≤ 1 ∧
      ∃ k ∈ K p, g = flipRow p b * (u y * a p n * k) := by
  rcases le_total (max ‖g.val 0 0‖ ‖g.val 0 1‖) (max ‖g.val 1 0‖ ‖g.val 1 1‖) with h | h
  · obtain ⟨n, y, hy, k, hk, he⟩ := rows g h
    exact ⟨false, n, y, hy, k, hk, by simpa [flipRow] using he⟩
  obtain ⟨n, y, hy, k, hk, he⟩ := rows (cell 0 * g)
    (by simpa [cell, Matrix.mul_apply, Fin.sum_univ_two] using h)
  exact ⟨true, n, y, hy, k, hk, by rw [← he]; simp [flipRow]⟩


private abbrev Index (p n : ℕ) := Bool × ZMod (p ^ (2 * n))

private def rep (p n : ℕ) [Fact p.Prime] (i : Index p n) :=
  flipRow p i.1 * (u (digit i.2) * a p n)

private def coset (g : G p) := (fun k => g * k) '' (K p : Set (G p))

/-- A cover at depth n. We only need an upper bound on the volume, so
the cosets in this union need not be distinct. -/
private def shell (p n : ℕ) [Fact p.Prime] : Set (G p) :=
  ⋃ i : Index p n, coset (rep p n i)

private lemma shell_compact (p n : ℕ) [Fact p.Prime] : IsCompact (shell p n) :=
  isCompact_iUnion fun _ => (isCompact_K p).image (continuous_const.mul continuous_id)

private lemma cover (p : ℕ) [Fact p.Prime] : (⋃ n, shell p n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨b, n, y, hy, k, hk, rfl⟩ := decompose g
  obtain ⟨i, z, hz, rfl⟩ := residue (2 * n) y hy
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨(b, i), u z * k,
    (K p).mul_mem (u_K z hz) hk, ?_⟩⟩
  simp only [rep, u_add, mul_assoc]
  rw [← mul_assoc (a p n), a_u, mul_assoc]

private lemma volume (p n : ℕ) [Fact p.Prime] :
    (haar p).real (shell p n) ≤ 2 * (p : ℝ) ^ (2 * n) := by
  have h (g : G p) : (haar p).real (coset g) = 1 := by
    have e : coset g = (fun x => g⁻¹ * x) ⁻¹' (K p : Set (G p)) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        simpa using hk
      · exact fun hx => ⟨_, hx, mul_inv_cancel_left _ _⟩
    simp [e, Measure.real, measure_preimage_mul]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp [h, Index, ZMod.card]


private abbrev St (p : ℕ) [Fact p.Prime] := (steinberg p).V
private abbrev act (g : G p) := (steinberg p).π g

private def ev (g : G p) : ↥(borelInductionSpace p 1) →ₗ[ℂ] ℂ where
  toFun f := f.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma same (g h : G p) (f : borelInductionSpace p 1)
    (e : g.val 1 0 * h.val 1 1 - g.val 1 1 * h.val 1 0 = 0) :
    ev g f = ev h f := by
  have hb : g * h⁻¹ ∈ B p := by
    change (g.val * (h⁻¹).val) 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using e
  simpa [ev] using f.property.2 ⟨_, hb⟩ h

/-- Open-cell coordinates with the value at infinity subtracted. -/
private def D (x : ℚ_[p]) : Module.Dual ℂ (St p) :=
  (steinbergConstants p).liftQ (ev (cell x) - ev 1)
    (by intro f hf; exact sub_eq_zero.mpr (hf _ _))

private lemma D_ext (v w : St p) (h : ∀ x, D x v = D x w) : v = w := by
  apply sub_eq_zero.mp
  have hz (x : ℚ_[p]) : D x (v - w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) (v - w)
  rw [← hf] at hz ⊢
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have he (g : G p) : ev g f = ev 1 f := by
    by_cases hg : g.val 1 0 = 0
    · exact same _ _ _ (by simp [hg])
    let x := g.val 1 1 / g.val 1 0
    exact (same g (cell x) f (by simp [cell, x, mul_div_cancel₀ _ hg])).trans
      (sub_eq_zero.mp (hz x))
  exact fun g k => (he g).trans (he k).symm

private lemma D_u (x y : ℚ_[p]) (v : St p) : D x (act (u y) v) = D (x + y) v := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
  change ev (cell x * u y) f - ev (1 * u y) f = ev (cell (x + y)) f - ev 1 f
  exact congrArg₂ (· - ·)
    (same _ _ _ (by simp [u, cell, Matrix.mul_apply, Fin.sum_univ_two, add_comm]))
    (same _ _ _ (by simp [u]))

private lemma D_a (x : ℚ_[p]) (n : ℕ) (v : St p) :
    D x (act (a p n) v) = D (x / (p : ℚ_[p]) ^ (2 * n)) v := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
  change ev (cell x * a p n) f - ev (1 * a p n) f =
    ev (cell (x / (p : ℚ_[p]) ^ (2 * n))) f - ev 1 f
  refine congrArg₂ (· - ·) (same _ _ _ ?_) (same _ _ _ (by simp [a]))
  simp [a, cell, Matrix.mul_apply, Fin.sum_univ_two, mul_comm 2 n, pow_mul]
  field_simp [nz p n]
  ring

private lemma bounded (v : St p) : ∃ R : ℝ, ∀ x, D x v ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (steinbergConstants p) v
  let l (z : ℚ_[p]) : G p := ⟨!![1, 0; z, 1], by simp [det_fin_two_of]⟩
  have hc : Continuous l := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have h0 : l 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [l]
  have ht := hc.tendsto 0
  rw [h0] at ht
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp
    (ht ((f.property.1.isOpen_fiber (f.val 1)).mem_nhds rfl))
  refine ⟨ε⁻¹, fun x hx => ?_⟩
  by_contra! hl
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hl)
  have hz : ev (l x⁻¹) f = ev 1 f := hh (by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ he hl)
  exact hx (sub_eq_zero.mpr ((same (cell x) (l x⁻¹) f (by simp [cell, l, hx0])).trans hz))


private def Inside (v : St p) := ∀ x, D x v ≠ 0 → ‖x‖ ≤ 1

private def Fixed (L : Module.Dual ℂ (St p)) :=
  ∀ y : ℚ_[p], ‖y‖ ≤ 1 → ∀ v, L (act (u y) v) = L v

private lemma sub_norm {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le hx (by rwa [norm_neg]))

private lemma inside_add {x y : ℚ_[p]} (hy : ‖y‖ ≤ 1) (h : ‖x + y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  simpa using sub_norm h hy

/-- Partition the unit ball by residue classes, including for a zero average. -/
private lemma split_ball (v : St p) (hv : Inside v)
    (hu : ∀ x : ℚ_[p], ‖x‖ ≤ 1 → act (u x) v = v) (n : ℕ) :
    (∑ i : ZMod (p ^ (2 * n)), act (u (-digit i)) (act (a p n) v)) = v := by
  have eq (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : D x v = D 0 v := by
    simpa only [D_u, zero_add] using congrArg (D 0) (hu x hx)
  apply D_ext
  intro x
  rw [map_sum]
  simp only [D_u, D_a, ← sub_eq_add_neg]
  have h (i : ZMod (p ^ (2 * n))) :
      ‖(x - digit i) / (p : ℚ_[p]) ^ (2 * n)‖ ≤ 1 ↔
        ‖x - digit i‖ ≤ ‖(p : ℚ_[p]) ^ (2 * n)‖ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (nz p _)), one_mul]
  by_cases hx : ‖x‖ ≤ 1
  · let y : ℤ_[p] := ⟨x, hx⟩
    let j := PadicInt.toZModPow (2 * n) y
    rw [Fintype.sum_eq_single j]
    · rw [eq x hx, eq _ ((h j).mpr ((digit_iff y j).mpr rfl))]
    · intro i hi
      by_contra hn
      exact hi ((digit_iff y i).mp ((h i).mp (hv _ hn))).symm
  · rw [show D x v = 0 from by_contra fun hn => hx (hv x hn)]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hn
    have ht := ((h i).mp (hv _ hn)).trans (shrink _)
    have hsum := (Padic.nonarchimedean (x - digit i) (digit i)).trans (max_le ht (digit_norm i))
    exact hx (by simpa using hsum)

private lemma finite_orbit {s : Set (G p)} (hs : IsCompact s) (v : St p) :
    Set.Finite ((fun g => act g v) '' s) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have h := ((SmoothRep.orbit_locallyConstant p (steinberg p) v).comp_continuous
    (continuous_subtype_val (p := fun k => k ∈ s))).range_finite
  exact h.subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩)

/-- Sum the distinct integral translates. Any functional fixed by those
translations has the same value on each summand, even after contraction. -/
private lemma scaling (L : Module.Dual ℂ (St p)) (hl : Fixed L)
    (v : St p) (hv : Inside v) (n : ℕ) :
    (p : ℂ) ^ (2 * n) * L (act (a p n) v) = L v := by
  classical
  have hf := finite_orbit ((isCompact_closedBall (0 : ℚ_[p]) 1).image u_cont) v
  let s := hf.toFinset
  have hs (w : St p) : w ∈ s ↔ ∃ y : ℚ_[p], ‖y‖ ≤ 1 ∧ act (u y) v = w := by
    simp [s, Set.image_image]
  have hn : (s.card : ℂ) ≠ 0 := by
    have hh : s.Nonempty := ⟨act (u 0) v, (hs _).mpr ⟨0, by simp, rfl⟩⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hh).ne'
  let b := ∑ w ∈ s, w
  have hb : Inside b := by
    intro x hx
    by_contra h
    apply hx
    unfold b
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨y, hy, rfl⟩ := (hs w).mp hw
    rw [D_u]
    by_contra he
    exact h (inside_add hy (hv _ he))
  have fix (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : act (u x) b = b := by
    have perm (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) (w : St p) (hw : w ∈ s) :
        act (u y) w ∈ s := by
      obtain ⟨z, hz, rfl⟩ := (hs w).mp hw
      exact (hs _).mpr ⟨y + z, (Padic.nonarchimedean _ _).trans (max_le hy hz),
        by rw [u_add, act, map_mul, Module.End.mul_apply]⟩
    unfold b
    rw [map_sum]
    refine Finset.sum_bij' (fun w _ => act (u x) w) (fun w _ => act (u (-x)) w)
      (perm x hx) (perm (-x) (by rwa [norm_neg])) ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro w _
      simp only [act, ← Module.End.mul_apply, ← map_mul, ← u_add]
      simp [u_zero]
  have he := congrArg L (split_ball b hb fix n)
  rw [map_sum] at he
  simp only [fun i : ZMod (p ^ (2 * n)) => hl (-digit i) (by rw [norm_neg]; exact digit_norm i),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow] at he
  have e₁ : L b = (s.card : ℂ) * L v := by
    unfold b
    rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨y, hy, rfl⟩ := (hs w).mp hw
    exact hl y hy v
  have e₂ : L (act (a p n) b) = (s.card : ℂ) * L (act (a p n) v) := by
    unfold b
    rw [map_sum, map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨y, hy, rfl⟩ := (hs w).mp hw
    simp only [act, ← Module.End.mul_apply, ← map_mul, a_u]
    rw [map_mul, Module.End.mul_apply]
    exact hl _ (by rw [norm_mul]; exact mul_le_one₀ (shrink _) (norm_nonneg _) hy) _
  rw [e₁, e₂, mul_left_comm] at he
  exact mul_left_cancel₀ hn he


private lemma small (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ‖(p : ℚ_[p]) ^ (2 * n)‖ < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (Padic.norm_p_lt_one (p := p))
  refine ⟨n, ?_⟩
  rw [two_mul, pow_add, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (shrink _))
    (by rwa [norm_pow])

private lemma contract (v : St p) : ∃ m, Inside (act (a p m) v) := by
  obtain ⟨R, hR⟩ := bounded v
  have hr : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨m, hm⟩ := small p (inv_pos.mpr hr)
  refine ⟨m, fun x hx => ?_⟩
  rw [D_a] at hx
  have h := (hR _ hx).trans (le_max_left R 1)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (nz p _))] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hm.le hr.le).trans (mul_inv_cancel₀ hr.ne').le)

private lemma fixed_after (w : St p) :
    ∃ m, Fixed ((Steinberg.pair w).comp (act (a p m))) := by
  have ho := (SmoothRep.orbit_locallyConstant p (steinberg p) w).isOpen_fiber w
  have h0 : u (0 : ℚ_[p]) ∈ (fun g => act g w) ⁻¹' {w} := by simp [u_zero, act]
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp
    ((u_cont.tendsto 0) (ho.mem_nhds h0))
  obtain ⟨m, hm⟩ := small p he
  refine ⟨m, fun y hy v => ?_⟩
  have hw : act (u ((p : ℚ_[p]) ^ (2 * m) * y)) w = w := hh (by
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) hm)
  have hi := (steinberg_invariantForm p).2.2 w (act (a p m) v)
    (u ((p : ℚ_[p]) ^ (2 * m) * y))
  rw [show (steinberg p).π _ w = w from hw] at hi
  simp only [LinearMap.comp_apply, act, ← Module.End.mul_apply, ← map_mul, a_u] at hi ⊢
  exact hi

/-- The coefficient times the index is eventually constant. The two
initial shifts accommodate arbitrary support and smoothness levels. -/
private lemma tail (w v : St p) :
    ∃ N : ℕ, ∀ n : ℕ, (p : ℂ) ^ (2 * n) * Steinberg.pair w (act (a p (N + n)) v) =
      Steinberg.pair w (act (a p N) v) := by
  obtain ⟨l, hl⟩ := fixed_after w
  obtain ⟨r, hr⟩ := contract v
  refine ⟨l + r, fun n => ?_⟩
  rw [show l + r + n = l + (n + r) by omega, a_add, a_add, a_add]
  simp only [act, map_mul, Module.End.mul_apply]
  exact scaling _ hl _ hr n

private lemma decay (w v : St p) :
    ∃ C : ℝ, ∀ n : ℕ, (p : ℝ) ^ (2 * n) * ‖Steinberg.pair w (act (a p n) v)‖ ≤ C := by
  obtain ⟨N, hN⟩ := tail w v
  let F (n : ℕ) := (p : ℝ) ^ (2 * n) * ‖Steinberg.pair w (act (a p n) v)‖
  obtain ⟨C, hc⟩ := ((Set.finite_Iic N).image F).bddAbove
  refine ⟨C, fun n => ?_⟩
  rcases le_total n N with h | h
  · exact hc ⟨n, h, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have he := congrArg norm (hN m)
  rw [norm_mul, norm_pow, Complex.norm_natCast] at he
  rw [mul_add, pow_add, mul_assoc, he]
  exact hc ⟨N, Set.mem_Iic.mpr le_rfl, rfl⟩


/-- Smoothness and compactness give only finitely many translates of
the two vectors to consider when bounding an entire shell. -/
private lemma on_shell (w v : St p) :
    ∃ C : ℝ, ∀ (n : ℕ) (g : G p), g ∈ shell p n →
      ‖Steinberg.pair w (act g v)‖ ≤ C / (p : ℝ) ^ (2 * n) := by
  choose c hc using (decay (p := p))
  obtain ⟨C, hC⟩ := (((finite_orbit (isCompact_K p) w).prod
    (finite_orbit (isCompact_K p) v)).image (fun z => c z.1 z.2)).bddAbove
  refine ⟨C, fun n g hg => ?_⟩
  obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.mp hg
  let l := flipRow p i.1 * u (digit i.2)
  have hl : l ∈ K p := by
    refine (K p).mul_mem ?_ (u_K _ (digit_norm _))
    unfold flipRow
    split
    · exact (K p).inv_mem (weyl_K p)
    · exact (K p).one_mem
  have he : Steinberg.pair w (act (rep p n i * k) v) =
      Steinberg.pair (act l⁻¹ w) (act (a p n) (act k v)) := by
    have e : rep p n i = l * a p n := (mul_assoc _ _ _).symm
    rw [e, mul_assoc]
    symm
    calc
      _ = Steinberg.pair (act l (act l⁻¹ w)) (act l (act (a p n) (act k v))) :=
        ((steinberg_invariantForm p).2.2 _ _ l).symm
      _ = _ := by simp only [act, ← Module.End.mul_apply, ← map_mul,
          mul_inv_cancel, map_one, Module.End.one_apply]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [he, le_div_iff₀ (by positivity), mul_comm]
  exact (hc _ _ n).trans (hC ⟨(act l⁻¹ w, act k v),
    ⟨⟨l⁻¹, (K p).inv_mem hl, rfl⟩, ⟨k, hk, rfl⟩⟩, rfl⟩)

/-- The squared bound times the volume is at most 2 C² p^(-2n). -/
private lemma sum_shells (F : G p → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ (n : ℕ) (g : G p), g ∈ shell p n → ‖F g‖ ≤ C / (p : ℝ) ^ (2 * n)) :
    MemLp F 2 (haar p) := by
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  let f (g : G p) := ‖F g‖ ^ 2
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs := summable_geometric_of_lt_one (r := ((p : ℝ) ^ 2)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by decide)))
  suffices IntegrableOn f (⋃ n, shell p n) (haar p) by
    rwa [cover, integrableOn_univ] at this
  apply integrableOn_iUnion_of_summable_integral_norm
  · exact fun n => (hF.norm.pow 2).continuousOn.integrableOn_compact (shell_compact p n)
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) (hs.mul_left (2 * C ^ 2))
  have hb (g : G p) (hg : g ∈ shell p n) :
      ‖‖f g‖‖ ≤ (C / (p : ℝ) ^ (2 * n)) ^ 2 := by
    simpa [f, Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hC n g hg) 2
  exact (le_abs_self _).trans (calc
    ‖∫ g in shell p n, ‖f g‖ ∂haar p‖ ≤
        (C / (p : ℝ) ^ (2 * n)) ^ 2 * (haar p).real (shell p n) :=
      norm_setIntegral_le_of_norm_le_const (shell_compact p n).measure_lt_top hb
    _ ≤ (C / (p : ℝ) ^ (2 * n)) ^ 2 * (2 * (p : ℝ) ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (volume p n) (sq_nonneg _)
    _ = 2 * C ^ 2 * ((p : ℝ) ^ 2)⁻¹ ^ n := by
      rw [inv_pow, ← pow_mul]
      field_simp)

end SteinbergL2Proof

open MeasureTheory

variable (p : ℕ) [Fact p.Prime]

open SteinbergL2Proof in
/-- Every coefficient of the invariant boundary-difference form on Steinberg
is square-integrable for the Haar measure giving K mass one. -/
theorem steinberg_matrixCoeff_memLp (w v : (steinberg p).V) :
    MemLp (fun g => Steinberg.pair w ((steinberg p).π g v)) 2 (haar p) := by
  obtain ⟨C, hC⟩ := on_shell w v
  exact sum_shells _
    ((SmoothRep.orbit_locallyConstant p (steinberg p) v).comp (Steinberg.pair w)).continuous
    C hC

/-- A nonzero Steinberg vector with square-integrable diagonal coefficient. -/
theorem steinberg_L2 : SteinbergL2 p := by
  obtain ⟨g, v, hv⟩ := steinberg_action_nontrivial p
  exact ⟨v, fun he => hv (by rw [he, map_zero]), steinberg_matrixCoeff_memLp p v v⟩

/-- Square-integrability for the dyadic Steinberg representation. -/
theorem steinberg_L2_two : SteinbergL2 2 := steinberg_L2 2

end PadicPlancherelSL2.G
