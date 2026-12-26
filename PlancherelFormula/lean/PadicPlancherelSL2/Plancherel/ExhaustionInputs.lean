import PadicPlancherelSL2.Plancherel.Exhaustion
import PadicPlancherelSL2.HarmonicAnalysis.Unimodular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Inputs to spectral exhaustion

Vanishing coinvariants imply compact support. More generally, strict
Jacquet exponents give summability by induction on generalized eigenspaces.
Conversely, a character quotient gives an exact coefficient on disjoint
level cosets. Integrability forces the weak bound for tempered representations
and excludes unitary quotients for discrete series.

Thus the missing irreducible tempered classes are precisely the proper
constituents of unitary induction. Nullity of that locus remains an input.
For concentration, a zero-character class obstructs the universal statement
as soon as a Plancherel measure exists. A separate criterion works measure by measure.

The Cartan calculation adapts the private pivot lemmas of `SteinbergL2Proof`.
The formal-degree argument generalizes the private Schur argument of
`SteinbergDiscrete` to arbitrary irreducible admissible smooth representations.
-/

noncomputable section
namespace PadicPlancherelSL2.G

open MeasureTheory Representation ComplexConjugate Filter Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {ρ : SmoothRep p}

namespace CartanSupport
open Matrix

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

private lemma cartan_factors {n : ℕ} {g : G p} (hg : g ∈ shell p n) :
    ∃ l ∈ K p, ∃ k ∈ K p, g = l * a p n * k := by
  obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.mp hg
  let l := flipRow p i.1 * u (digit i.2)
  have hl : l ∈ K p := by
    refine (K p).mul_mem ?_ (u_K _ (digit_norm _))
    unfold flipRow
    split
    · exact (K p).inv_mem (weyl_K p)
    · exact (K p).one_mem
  exact ⟨l, hl, k, hk, by simp only [rep, l, mul_assoc]⟩

private lemma finite_orbit {s : Set (G p)} (hs : IsCompact s) (v : ρ.V) :
    Set.Finite ((fun g => ρ.π g v) '' s) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have h := ((SmoothRep.orbit_locallyConstant p ρ v).comp_continuous
    (continuous_subtype_val (p := fun k => k ∈ s))).range_finite
  exact h.subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩)

/-- The contracting diagonal eventually kills every augmentation difference
against a smooth left vector. Span induction permits a separate cutoff for
each vector, without choosing a presentation of the Jacquet module. -/
private lemma eventually_zero (H : ρ.V → Module.Dual ℂ ρ.V)
    (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f) (w : ρ.V)
    {v : ρ.V} (hv : v ∈ jacquetSubmodule ρ) :
    ∀ᶠ n in atTop, H w (ρ.π (a p n) v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨b, x, rfl⟩ := h
    obtain ⟨y, hy⟩ : ∃ y : ℚ_[p], (b : G p) = u y := by
      exact ⟨_, congrArg Subtype.val ((unipotentEquiv p).symm_apply_apply b).symm⟩
    have ht : Tendsto (fun n : ℕ => u ((p : ℚ_[p]) ^ (2 * n) * y)) atTop (𝓝 1) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).comp
        (show Tendsto (fun n : ℕ => 2 * n) atTop atTop from
          tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id)
      simpa only [Function.comp_def, zero_mul, u_zero] using
        (u_cont.tendsto _).comp (hpow.mul_const y)
    have ho := (SmoothRep.orbit_locallyConstant p ρ w).isOpen_fiber w
    filter_upwards [ht (ho.mem_nhds (show (1 : G p) ∈ (fun g => ρ.π g w) ⁻¹' {w}
      from by simp))] with n hn
    let t := u ((p : ℚ_[p]) ^ (2 * n) * y)
    have hw : ρ.π t w = w := hn
    have he := hi w (ρ.π (a p n) x) t
    rw [hw] at he
    rw [hy, map_sub, map_sub, sub_eq_zero, ← Module.End.mul_apply, ← map_mul,
      a_u, map_mul, Module.End.mul_apply]
    exact he
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with n hn hm
    rw [map_add, map_add, hn, hm, add_zero]
  | smul c x _ hx =>
    filter_upwards [hx] with n hn
    rw [map_smul, map_smul, hn, smul_zero]

end CartanSupport

open CartanSupport in
/-- Vanishing Jacquet module gives compact support on the group itself.
Smoothness makes the two K-orbits finite, so the diagonal cutoff is uniform. -/
theorem hasCompactSupport_matrixCoeff_of_isSupercuspidal (hsc : IsSupercuspidal ρ)
    (H : ρ.V → Module.Dual ℂ ρ.V) (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f)
    (w v : ρ.V) : HasCompactSupport (fun g => H w (ρ.π g v)) := by
  have hf := (finite_orbit (isCompact_K p) w).prod (finite_orbit (isCompact_K p) v)
  have he : ∀ᶠ n in atTop, ∀ z ∈ ((fun g => ρ.π g w) '' (K p : Set (G p))) ×ˢ
      ((fun g => ρ.π g v) '' (K p : Set (G p))), H z.1 (ρ.π (a p n) z.2) = 0 := by
    apply (eventually_all_finite hf).mpr
    intro z _
    exact eventually_zero H hi _ (by rw [show jacquetSubmodule ρ = ⊤ from hsc]; trivial)
  obtain ⟨m, hm⟩ := eventually_atTop.1 he
  have hc := (isCompact_K p).mul ((Set.finite_range (fun n : Fin m => a p n)).isCompact.mul
    (isCompact_K p))
  apply HasCompactSupport.of_support_subset_isCompact hc
  rintro g hg
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show g ∈ ⋃ n, shell p n by simp [cover])
  obtain ⟨l, hl, k, hk, rfl⟩ := cartan_factors hn
  by_cases hn : n < m
  · exact ⟨l, hl, _, ⟨_, ⟨⟨n, hn⟩, rfl⟩, k, hk, rfl⟩, (mul_assoc _ _ _).symm⟩
  have hz := hm n (le_of_not_gt hn) (ρ.π l⁻¹ w, ρ.π k v)
    ⟨⟨_, (K p).inv_mem hl, rfl⟩, ⟨k, hk, rfl⟩⟩
  exfalso
  apply hg
  change H w (ρ.π (l * a p n * k) v) = 0
  rw [← hi _ _ l⁻¹, ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
    inv_mul_cancel_left, map_mul, Module.End.mul_apply]
  exact hz

namespace FormalDegree
open SmoothRep

private structure Data (ρ : SmoothRep p) where
  irr : IsIrreducible ρ.π
  adm : Admissible p ρ
  form : ρ.V → Module.Dual ℂ ρ.V
  herm : ∀ w f, conj (form w f) = form f w
  pos : ∀ f, f ≠ 0 → 0 < (form f f).re
  inv : ∀ w f g, form (ρ.π g w) (ρ.π g f) = form w f
  l2 : ∃ v : ρ.V, v ≠ 0 ∧ MemLp (fun g => form v (ρ.π g v)) 2 (haar p)

variable (D : Data ρ)

include D in
private theorem cyclic (v : ρ.V) (hv : v ≠ 0) (P : ρ.V → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hg : ∀ g x, P x → P (ρ.π g x)) (h : P v) : ∀ x, P x := by
  let W : Subrepresentation ρ.π :=
    ⟨{ carrier := {x | P x}, add_mem' := fun {_ _} => ha _ _, zero_mem' := hz,
       smul_mem' := fun c {_} => hs c _ }, fun g {_} => hg g _⟩
  haveI := D.irr
  have ht : W = ⊤ := by
    apply (eq_bot_or_eq_top W).resolve_left
    intro he
    have hw : v ∈ W := h
    rw [he] at hw
    exact hv hw
  intro x
  change x ∈ W
  rw [ht]
  trivial

private theorem pair_add (x y z : ρ.V) : D.form (x + y) z = D.form x z + D.form y z := by
  rw [← D.herm, map_add, map_add, D.herm, D.herm]

private theorem pair_smul (c : ℂ) (x y : ρ.V) : D.form (c • x) y = conj c * D.form x y := by
  rw [← D.herm, map_smul, smul_eq_mul, map_mul, D.herm]

private theorem pair_move (a : G p) (x y : ρ.V) : D.form (ρ.π a x) y = D.form x (ρ.π a⁻¹ y) := by
  conv_rhs => rw [← D.inv _ _ a]
  simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

private def mc (x y : ρ.V) := fun g : G p => D.form x (ρ.π g y)

private theorem all_L2 (x y : ρ.V) : MemLp (mc D x y) 2 (haar p) := by
  obtain ⟨v, hv, h⟩ := D.l2
  refine cyclic D v hv (fun u => MemLp (fun g => D.form x (ρ.π g u)) 2 (haar p)) ?_ ?_ ?_ ?_ ?_ y
  · simp
  · intro a b ha hb
    simpa only [Pi.add_def, map_add] using ha.add hb
  · intro c a ha
    simpa only [map_smul, smul_eq_mul] using ha.const_mul c
  · intro g a ha
    simpa only [Function.comp_def, map_mul, Module.End.mul_apply] using
      ha.comp_measurePreserving (measurePreserving_mul_right (haar p) g)
  refine cyclic D v hv (fun u => MemLp (fun g => D.form u (ρ.π g v)) 2 (haar p)) ?_ ?_ ?_ ?_ h x
  · have he (z : ρ.V) : D.form (0 : ρ.V) z = 0 := by rw [← D.herm, map_zero, map_zero]
    simp [he]
  · intro a b ha hb
    simpa only [Pi.add_def, pair_add D] using ha.add hb
  · intro c a ha
    simpa only [pair_smul D] using ha.const_mul (conj c)
  · intro g a ha
    simp only [pair_move D]
    simpa only [Function.comp_def, map_mul, Module.End.mul_apply] using
      ha.comp_measurePreserving (measurePreserving_mul_left (haar p) g⁻¹)

/-- An invariant sesquilinear form is proportional to the given pairing. Compare the
two forms on one nonzero finite-dimensional fixed space, then average
the second argument and use cyclicity in the first. -/
private theorem scalar (A : ρ.V → Module.Dual ℂ (ρ.V))
    (add : ∀ x y z, A (x + y) z = A x z + A y z)
    (smul : ∀ (c : ℂ) x y, A (c • x) y = conj c * A x y)
    (inv : ∀ g x y, A (ρ.π g x) (ρ.π g y) = A x y) :
    ∃ c : ℂ, ∀ x y, A x y = c * D.form x y := by
  obtain ⟨v, hv, _⟩ := D.l2
  obtain ⟨n, hn⟩ := ρ.smooth v
  let U := fixedSubmodule p ρ n
  haveI : Nontrivial U := ⟨⟨v, hn⟩, 0, fun he => hv (congrArg Subtype.val he)⟩
  haveI : FiniteDimensional ℂ U := D.adm n
  let b := Module.finBasis ℂ U
  let M : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun x i => D.form (b i).val x.val
      map_add' := by intros; ext1; exact map_add _ _ _
      map_smul' := by intros; ext1; exact map_smul _ _ _ }
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    have he : (D.form x.val).comp U.subtype = 0 := by
      apply b.ext
      intro i
      change D.form x.val (b i).val = 0
      rw [← D.herm, show D.form (b i).val x.val = 0 from congrFun hx i, map_zero]
    by_contra h
    have hz : D.form x.val x.val = 0 := DFunLike.congr_fun he x
    exact (D.pos x.val (fun he => h (Subtype.ext he))).ne' (congrArg Complex.re hz)
  have hs : Function.Surjective M := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M) ?_).mp hi
    rw [Module.finrank_pi, Fintype.card_fin]
  let e := LinearEquiv.ofBijective M ⟨hi, hs⟩
  let N : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun x i => conj (A x.val (b i).val)
      map_add' := by
        intro x y
        ext1 i
        simp [add]
      map_smul' := by
        intro c x
        ext1 i
        simp [smul] }
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp N)
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  have he : N x = r • M x := by
    have h := congrArg e hx.apply_eq_smul
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, map_smul] at h
    exact h
  have hfix : (A x.val).comp U.subtype = conj r • (D.form x.val).comp U.subtype := by
    apply b.ext
    intro i
    have h : conj (A x.val (b i).val) = r * D.form (b i).val x.val := congrFun he i
    change A x.val (b i).val = conj r * D.form x.val (b i).val
    simpa only [starRingEnd_self_apply, map_mul, D.herm] using congrArg conj h
  have move (a : G p) (y z : ρ.V) : A (ρ.π a y) z = A y (ρ.π a⁻¹ z) := by
    conv_rhs => rw [← inv a]
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have avg (l : Module.Dual ℂ (ρ.V))
      (hl : ∀ a ∈ (SLZ.congruence p n).map (SLZ.toG p), ∀ y, l (ρ.π a y) = l y)
      (y : ρ.V) : l (heckeAction p ρ (levelUnit p n) y) = l y := by
    rw [heckeAction_pair]
    calc
      _ = ∫ a, (levelUnit p n).val a * l y ∂haar p := by
        apply integral_congr_ae
        filter_upwards with a
        by_cases ha : a ∈ (SLZ.congruence p n).map (SLZ.toG p)
        · rw [hl a ha]
        · rw [levelUnit, averagingIdempotent_apply, Set.indicator_of_notMem ha, zero_mul, zero_mul]
      _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]
  refine ⟨conj r, cyclic D x.val (fun h => hx.2 (Subtype.ext h))
    (fun u => ∀ y, A u y = conj r * D.form u y) ?_ ?_ ?_ ?_ ?_⟩
  · intro y
    have h0 := smul 0 0 y
    have hp := pair_smul D 0 0 y
    simp only [zero_smul, map_zero, zero_mul] at h0 hp
    rw [h0, hp, mul_zero]
  · intro u v hu hv y
    rw [add, pair_add D, hu, hv, mul_add]
  · intro c u hu y
    rw [smul, pair_smul D, hu, mul_left_comm]
  · intro a u hu y
    rw [move, pair_move D, hu]
  · intro y
    have hy : heckeAction p ρ (levelUnit p n) y ∈ U := by
      rw [show U = _ from (heckeAction_levelUnit_range p ρ n).symm]
      exact ⟨_, rfl⟩
    have hA := avg (A x.val) (fun a ha z => by
      simpa only [x.property a ha] using inv a x.val z) y
    have hB := avg (D.form x.val) (fun a ha z => by
      simpa only [x.property a ha] using D.inv x.val z a) y
    rw [← hA, ← hB]
    exact DFunLike.congr_fun hfix ⟨_, hy⟩

private theorem mixed_int (w u x y : ρ.V) :
    Integrable (fun g => D.form w (ρ.π g y) * conj (D.form u (ρ.π g x))) (haar p) :=
  (all_L2 D w y).integrable_mul (all_L2 D u x).star

private def mixed (w u x y : ρ.V) :=
  ∫ g, D.form w (ρ.π g y) * conj (D.form u (ρ.π g x)) ∂haar p

private theorem scalar_right (w u : ρ.V) :
    ∃ c : ℂ, ∀ x y, mixed D w u x y = c * D.form x y := by
  let A (x : ρ.V) : Module.Dual ℂ (ρ.V) :=
    { toFun := mixed D w u x
      map_add' := by
        intro y z
        simp only [mixed, map_add, add_mul]
        exact integral_add (mixed_int D w u x y) (mixed_int D w u x z)
      map_smul' := by
        intro c y
        simp only [mixed, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        rw [integral_const_mul] }
  apply scalar D A
  · intro x y z
    change mixed D w u (x + y) z = mixed D w u x z + mixed D w u y z
    simp only [mixed, map_add, mul_add]
    exact integral_add (mixed_int D w u x z) (mixed_int D w u y z)
  · intro c x y
    change mixed D w u (c • x) y = conj c * mixed D w u x y
    simp only [mixed, map_smul, smul_eq_mul, map_mul]
    simp_rw [mul_left_comm _ (conj c), integral_const_mul]
  · intro a x y
    change mixed D w u (ρ.π a x) (ρ.π a y) = mixed D w u x y
    simpa only [mixed, map_mul, Module.End.mul_apply] using
      integral_mul_right_eq_self (μ := haar p)
        (fun g => D.form w (ρ.π g y) * conj (D.form u (ρ.π g x))) a

private theorem scalar_left (x y : ρ.V) :
    ∃ c : ℂ, ∀ w u, mixed D w u x y = c * D.form w u := by
  let A (w : ρ.V) : Module.Dual ℂ (ρ.V) :=
    { toFun := fun u => mixed D w u x y
      map_add' := by
        intro u v
        simp only [mixed, pair_add D, map_add, mul_add]
        exact integral_add (mixed_int D w u x y) (mixed_int D w v x y)
      map_smul' := by
        intro c u
        simp only [mixed, pair_smul D, map_mul, starRingEnd_self_apply, smul_eq_mul,
          RingHom.id_apply]
        simp_rw [mul_left_comm _ c, integral_const_mul] }
  apply scalar D A
  · intro u v w
    change mixed D (u + v) w x y = mixed D u w x y + mixed D v w x y
    simp only [mixed, pair_add D, add_mul]
    exact integral_add (mixed_int D u w x y) (mixed_int D v w x y)
  · intro c w u
    change mixed D (c • w) u x y = conj c * mixed D w u x y
    simp only [mixed, pair_smul D, mul_assoc]
    rw [integral_const_mul]
  · intro a w u
    change mixed D (ρ.π a w) (ρ.π a u) x y = mixed D w u x y
    simp only [mixed, pair_move D]
    simpa only [map_mul, Module.End.mul_apply] using
      integral_mul_left_eq_self (μ := haar p)
        (fun g => D.form w (ρ.π g y) * conj (D.form u (ρ.π g x))) a⁻¹

include D in
private theorem discrete : SmoothRep.IsDiscreteSeries p ρ := by
  obtain ⟨v, hv, _⟩ := D.l2
  let b := (D.form v v).re
  let m := ∫ g, ‖mc D v v g‖ ^ 2 ∂haar p
  have hb : 0 < b := D.pos v hv
  have he : (b : ℂ) = D.form v v := Complex.conj_eq_iff_re.mp (D.herm _ _)
  have hb' : D.form v v ≠ 0 := he ▸ Complex.ofReal_ne_zero.mpr hb.ne'
  have hm : 0 < m := by
    have hc : Continuous (mc D v v) :=
      ((SmoothRep.orbit_locallyConstant p ρ v).comp (D.form v)).continuous
    have hi : Integrable (fun g => ‖mc D v v g‖ ^ 2) (haar p) :=
      MemLp.integrable_norm_pow (p := 2) (by simpa using all_L2 D v v) (by decide)
    refine integral_pos_of_integrable_nonneg_nonzero (hc.norm.pow 2) hi
      (fun _ => sq_nonneg _) (x := 1) ?_
    simp [mc, hb']
  have hm' : (m : ℂ) = mixed D v v v v := by
    simp only [mixed, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
    rfl
  refine ⟨D.irr, D.form, b ^ 2 / m, D.herm, D.pos, D.inv, by positivity,
    fun f w x u => ⟨mixed_int D w u x f, ?_⟩⟩
  change mixed D w u x f = _ * D.form x f * D.form w u
  obtain ⟨c, hc⟩ := scalar_right D w u
  obtain ⟨d, hd⟩ := scalar_left D v v
  have hcd := (hc v v).symm.trans (hd w u)
  rw [hc, Complex.ofReal_div, Complex.ofReal_pow, he, hm', hd, inv_div]
  field_simp
  linear_combination D.form x f * hcd

end FormalDegree

/-- For an irreducible admissible representation it suffices to test a single
nonzero diagonal coefficient. This includes the formal-degree identity. -/
theorem isDiscreteSeries_of_diagonal_memLp (hirr : IsIrreducible ρ.π)
    (hadm : SmoothRep.Admissible p ρ) (H : ρ.V → Module.Dual ℂ ρ.V)
    (hherm : ∀ w f, conj (H w f) = H f w)
    (hpos : ∀ f, f ≠ 0 → 0 < (H f f).re)
    (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f)
    (h : ∃ v : ρ.V, v ≠ 0 ∧ MemLp (fun g => H v (ρ.π g v)) 2 (haar p)) :
    SmoothRep.IsDiscreteSeries p ρ :=
  FormalDegree.discrete ⟨hirr, hadm, H, hherm, hpos, hi, h⟩

/-- Temperedness supplies the invariant form. Compact support supplies L². -/
theorem isDiscreteSeries_of_isSupercuspidal (hirr : IsIrreducible ρ.π)
    (hadm : SmoothRep.Admissible p ρ) (ht : ρ.IsTemperedCoeff)
    (hsc : IsSupercuspidal ρ) : SmoothRep.IsDiscreteSeries p ρ := by
  obtain ⟨H, hherm, hpos, hi, _⟩ := ht
  have htop : (⊤ : Submodule ℂ ρ.V) ≠ ⊥ :=
    fun h => (top_ne_bot : (⊤ : Subrepresentation ρ.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  exact isDiscreteSeries_of_diagonal_memLp hirr hadm H hherm hpos hi
    ⟨v, hv,
      ((SmoothRep.orbit_locallyConstant p ρ v).comp (H v)).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_matrixCoeff_of_isSupercuspidal hsc H hi v v)⟩

theorem supercuspidalsAreDiscreteSeries : SupercuspidalsAreDiscreteSeries := by
  rintro _ ⟨ρ, rfl, hirr, hsc⟩
  have ht := ρ.property.1
  exact ⟨ρ, rfl, isDiscreteSeries_of_isSupercuspidal hirr ρ.property.2 ht hsc⟩

section Concentration

/-- The character identity cannot detect added mass at a class with zero
distribution character. The second case also covers Bochner's convention
for nonintegrable functions. -/
theorem IsPlancherelMeasure.add_dirac_of_character_eq_zero
    {μ : Measure (temperedDual p)} (hμ : IsPlancherelMeasure p μ)
    {z : temperedDual p} (hz : temperedCharacter p z = 0) :
    IsPlancherelMeasure p (μ + Measure.dirac z) := by
  intro f
  rw [hμ f]
  by_cases hi : Integrable (fun π => temperedCharacter p π f) μ
  · rw [integral_add_measure hi (integrable_dirac (by simp)), integral_dirac, hz]
    simp
  · rw [integral_undef hi, integral_undef (fun h => hi (integrable_add_measure.mp h).1)]

/-- The current dual admits a class outside the irreducible locus whose
character is identically zero. We use the zero space only as a counterexample. -/
theorem exists_zero_character_outside_irreducibleTemperedClasses :
    ∃ z : temperedDual 2, temperedCharacter 2 z = 0 ∧ z ∉ irreducibleTemperedClasses := by
  let Z : SmoothRep 2 :=
    { V := ↥(⊥ : Submodule ℂ ℂ)
      π := 1
      smooth := fun _ => ⟨0, fun _ _ => Subsingleton.elim _ _⟩ }
  haveI : Subsingleton Z.V := inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℂ ℂ))
  have ha : SmoothRep.Admissible 2 Z := by
    intro n
    infer_instance
  have hT : SmoothRep.IsTempered 2 Z := by
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro w f; simp
    · intro f hf; exact absurd (Subsingleton.elim f 0) hf
    · intro w f g; simp
    · intro w f ε hε; simpa using MemLp.zero
  let ζ : TemperedRep 2 := ⟨Z, ⟨hT, ha⟩⟩
  refine ⟨Quotient.mk (temperedSetoid 2) ζ, ?_, ?_⟩
  · apply LinearMap.ext
    intro f
    change SmoothRep.distributionCharacter 2 Z ha f = 0
    obtain ⟨n, hn⟩ := SmoothRep.exists_actsAt 2 Z f
    rw [SmoothRep.distributionCharacter_eq 2 Z ha f n hn, SmoothRep.fixedTrace,
      show SmoothRep.fixedAction 2 Z f n hn = 0 from Subsingleton.elim _ _, map_zero]
  · rintro ⟨σ, he, hirr⟩
    obtain ⟨e⟩ : Nonempty (σ.val.π.Equiv Z.π) := Quotient.exact he
    haveI : Subsingleton σ.val.V := e.toLinearEquiv.injective.subsingleton
    apply (top_ne_bot : (⊤ : Subrepresentation σ.val.π) ≠ ⊥)
    apply Subrepresentation.toSubmodule_injective
    change (⊤ : Submodule ℂ σ.val.V) = ⊥
    apply eq_bot_iff.mpr
    intro x _
    exact show x = 0 from Subsingleton.elim _ _

/-- If a Plancherel measure exists, the universal concentration input in
`Exhaustion` fails for the present dual and the present character identity. -/
theorem not_temperedConcentratedOnClasses_of_plancherelFormula
    (h : PlancherelFormula 2) : ¬ TemperedConcentratedOnClasses := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨z, hz, hout⟩ := exists_zero_character_outside_irreducibleTemperedClasses
  intro hc
  have he := hc _ (hμ.add_dirac_of_character_eq_zero hz)
  rw [Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_compl hout)] at he
  simp at he

end Concentration

/-- Strict contraction of the normalized Jacquet operator. The project
uses unnormalized coinvariants, so the factor p is explicit. -/
def StrictJacquetExponents (ρ : SmoothRep p) : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue (jacquetTorus ρ ((torusEquiv p).symm
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))) z →
    (p : ℝ) * ‖z‖ < 1

namespace CartanSupport

/-- A summable error in a strictly contracting recurrence gives summability. -/
private lemma recurrence {x y : ℕ → ℝ} {r : ℝ} (hr : r < 1)
    (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) (hs : Summable y)
    (h : ∀ n, x (n + 1) ≤ y n + r * x n) : Summable x := by
  refine summable_of_sum_range_le (c := (x 0 + ∑' n, y n) / (1 - r)) hx fun n => ?_
  have he := Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  have he' := Finset.sum_range_succ' x n
  rw [Finset.sum_range_succ] at he'
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  linarith [hx n, hs.sum_le_tsum (Finset.range n) (fun i _ => hy i)]

private def weight (H : ρ.V → Module.Dual ℂ ρ.V) (w v : ρ.V) (n : ℕ) :=
  (p : ℝ) ^ n * ‖H w (ρ.π (a p n) v)‖

private lemma summable_weight (hirr : IsIrreducible ρ.π) (ha : SmoothRep.Admissible p ρ)
    (hs : StrictJacquetExponents ρ) (H : ρ.V → Module.Dual ℂ ρ.V)
    (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f) (w v : ρ.V) :
    Summable (weight H w v) := by
  haveI := jacquetFiniteness p ρ hirr ha
  let R : Module.End ℂ (jacquetModule ρ) := jacquetTorus ρ (⟨a p 1, rfl, rfl⟩ : T p)
  have hR (z : ℂ) (hz : R.HasEigenvalue z) : (p : ℝ) * ‖z‖ < 1 := by
    apply hs
    have he : (⟨a p 1, rfl, rfl⟩ : T p) = (torusEquiv p).symm
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) := by
      apply (torusEquiv p).injective
      rw [MulEquiv.apply_symm_apply]
      apply Units.ext
      exact pow_one _
    rwa [← he]
  let W : Submodule ℂ ρ.V :=
    { carrier := {x | Summable (weight H w x)}
      zero_mem' := by
        change Summable (weight H w 0)
        unfold weight
        simp
      add_mem' := by
        intro x y hx hy
        change Summable (weight H w x) at hx
        change Summable (weight H w y) at hy
        refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hx.add hy)
        · unfold weight; positivity
        · simp only [weight, map_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      smul_mem' := by
        intro c x hx
        change Summable (weight H w x) at hx
        change Summable (weight H w (c • x))
        unfold weight at hx ⊢
        simpa only [map_smul, norm_smul, mul_left_comm] using hx.mul_left ‖c‖ }
  have hker {x : ρ.V} (hx : jacquetMap ρ x = 0) : x ∈ W := by
    have hz := eventually_zero H hi w ((Submodule.Quotient.mk_eq_zero _).mp hx)
    apply (summable_congr_atTop (f₁ := weight H w x) (g₁ := fun _ => (0 : ℝ)) ?_).mpr summable_zero
    filter_upwards [hz] with n hn
    simp [weight, hn]
  have htop : ⊤ ≤ W.map (jacquetMap ρ) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top R]
    apply iSup_le
    intro z
    by_cases hz : R.maxGenEigenspace z = ⊥
    · rw [hz]; exact bot_le
    have hr := hR z (Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one hz)
    intro u hu
    obtain ⟨k, hk⟩ := (R.mem_maxGenEigenspace z u).mp hu
    obtain ⟨x, rfl⟩ := jacquetMap_surjective ρ u
    refine ⟨x, ?_, rfl⟩
    clear hu
    induction k generalizing x with
    | zero => exact hker (by simpa using hk)
    | succ k ih =>
      let y := ρ.π (a p 1) x - z • x
      have hy : Summable (weight H w y) := ih y (by
        rw [pow_succ, Module.End.mul_apply] at hk
        unfold y; rw [map_sub, map_smul]
        exact hk)
      refine recurrence (x := weight H w x) hr (fun n => by unfold weight; positivity)
        (fun n => by unfold weight; positivity) (hy.mul_left (p : ℝ)) ?_
      intro n
      have he : ρ.π (a p (n + 1)) x = ρ.π (a p n) y + z • ρ.π (a p n) x := by
        simp only [y, a_add, map_mul, Module.End.mul_apply, map_sub, map_smul, sub_add_cancel]
      simp only [weight, he, map_add, pow_succ]
      apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
      rw [map_smul, norm_smul]
      exact le_of_eq (by ring)
  obtain ⟨x, hx, he⟩ := htop (show jacquetMap ρ v ∈ ⊤ from Submodule.mem_top)
  have hv : v - x ∈ W := hker (by rw [map_sub, he, sub_self])
  change v ∈ W
  simpa using W.add_mem hv hx

end CartanSupport

open CartanSupport in
/-- Strict Jacquet exponents imply L². A finite sum over K-orbits bounds
the scaled coefficient uniformly on each shell of volume at most 2 p^(2n). -/
theorem matrixCoeff_memLp_of_strictJacquetExponents (hirr : IsIrreducible ρ.π)
    (ha : SmoothRep.Admissible p ρ) (hs : StrictJacquetExponents ρ)
    (H : ρ.V → Module.Dual ℂ ρ.V) (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f)
    (w v : ρ.V) : MemLp (fun g => H w (ρ.π g v)) 2 (haar p) := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let S := ((finite_orbit (isCompact_K p) w).prod (finite_orbit (isCompact_K p) v)).toFinset
  let c (n : ℕ) := ∑ z ∈ S, weight H z.1 z.2 n
  have hc : Summable c := summable_sum fun z _ => summable_weight hirr ha hs H hi z.1 z.2
  have hn (n) : 0 ≤ c n := Finset.sum_nonneg fun _ _ => by unfold weight; positivity
  have hsq : Summable (fun n => c n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hc.mul_left (∑' i, c i))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hc.le_tsum n (fun i _ => hn i)) (hn n)
  have hb (n) (g : G p) (hg : g ∈ shell p n) : ‖H w (ρ.π g v)‖ ≤ c n / (p : ℝ) ^ n := by
    obtain ⟨l, hl, k, hk, rfl⟩ := cartan_factors hg
    rw [le_div_iff₀ (by positivity), mul_comm, ← hi _ _ l⁻¹,
      ← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel_left,
      map_mul, Module.End.mul_apply]
    have hm : (ρ.π l⁻¹ w, ρ.π k v) ∈ S := by
      unfold S; rw [Set.Finite.mem_toFinset]; exact ⟨⟨_, (K p).inv_mem hl, rfl⟩, ⟨k, hk, rfl⟩⟩
    exact Finset.single_le_sum (f := fun z => weight H z.1 z.2 n)
      (fun _ _ => by unfold weight; positivity) hm
  have hF : Continuous (fun g => H w (ρ.π g v)) :=
    ((SmoothRep.orbit_locallyConstant p ρ v).comp (H w)).continuous
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable]
  let f (g : G p) := ‖H w (ρ.π g v)‖ ^ 2
  suffices IntegrableOn f (⋃ n, shell p n) (haar p) by
    rwa [cover, integrableOn_univ] at this
  apply integrableOn_iUnion_of_summable_integral_norm
  · exact fun n => (hF.norm.pow 2).continuousOn.integrableOn_compact (shell_compact p n)
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) (hsq.mul_left 2)
  have he (g : G p) (hg : g ∈ shell p n) : ‖‖f g‖‖ ≤ (c n / (p : ℝ) ^ n) ^ 2 := by
    simpa [f, Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hb n g hg) 2
  exact (le_abs_self _).trans (calc
    ‖∫ g in shell p n, ‖f g‖ ∂haar p‖ ≤
        (c n / (p : ℝ) ^ n) ^ 2 * (haar p).real (shell p n) :=
      norm_setIntegral_le_of_norm_le_const (shell_compact p n).measure_lt_top he
    _ ≤ (c n / (p : ℝ) ^ n) ^ 2 * (2 * (p : ℝ) ^ (2 * n)) :=
      mul_le_mul_of_nonneg_left (volume p n) (sq_nonneg _)
    _ = 2 * c n ^ 2 := by rw [mul_comm 2 n, pow_mul]; field_simp)

theorem isDiscreteSeries_of_strictJacquetExponents (hirr : IsIrreducible ρ.π)
    (ha : SmoothRep.Admissible p ρ) (ht : ρ.IsTemperedCoeff)
    (hs : StrictJacquetExponents ρ) : SmoothRep.IsDiscreteSeries p ρ := by
  obtain ⟨H, hherm, hpos, hi, _⟩ := ht
  have htop : (⊤ : Submodule ℂ ρ.V) ≠ ⊥ :=
    fun h => (top_ne_bot : (⊤ : Subrepresentation ρ.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  exact isDiscreteSeries_of_diagonal_memLp hirr ha H hherm hpos hi
    ⟨v, hv, matrixCoeff_memLp_of_strictJacquetExponents hirr ha hs H hi v v⟩

namespace JacquetBoundary

-- The minimal invariant subspace argument from JacquetDichotomy, now
-- inside a prescribed dual eigenspace to retain the chosen eigenvalue.
private theorem common_eigenvector_in {V I : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (D : I → Module.End ℂ V)
    (hc : ∀ i j v, D i (D j v) = D j (D i v)) :
    ∀ U : Submodule ℂ V, U ≠ ⊥ → (∀ i, ∀ v ∈ U, D i v ∈ U) →
    ∃ v : V, v ∈ U ∧ v ≠ 0 ∧ ∀ i, ∃ c : ℂ, D i v = c • v := by
  -- A minimal nonzero stable subspace is contained in an eigenspace of each D i.
  intro U hu hU
  let P (W : Submodule ℂ V) := W ≤ U ∧ W ≠ ⊥ ∧ ∀ i, ∀ v ∈ W, D i v ∈ W
  obtain ⟨W, ⟨hle, hw, hs⟩, hmin⟩ := exists_minimal_of_wellFoundedLT P
    ⟨U, le_rfl, hu, hU⟩
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine ⟨v, hle hv, hv0, fun i => ?_⟩
  obtain ⟨c, he⟩ := Module.End.exists_eigenvalue ((D i).restrict (hs i))
  obtain ⟨w, hwc, hw0⟩ := he.exists_hasEigenvector
  have heig : D i w.val = c • w.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hwc)
  have hp : P (W ⊓ (D i).eigenspace c) := by
    refine ⟨inf_le_left.trans hle, ?_, ?_⟩
    · intro hz
      have hm : w.val ∈ W ⊓ (D i).eigenspace c :=
        ⟨w.property, Module.End.mem_eigenspace_iff.mpr heig⟩
      rw [hz] at hm
      exact hw0 (Subtype.ext hm)
    · rintro j x ⟨hx, hxc⟩
      refine ⟨hs j x hx, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc, Module.End.mem_eigenspace_iff.mp hxc, map_smul]
  exact ⟨c, Module.End.mem_eigenspace_iff.mp ((hmin hp inf_le_left) hv).2⟩

end JacquetBoundary

open JacquetBoundary in
/-- Every eigenvalue of a fixed torus element occurs on a character quotient. -/
theorem exists_jacquetQuotient_of_hasEigenvalue
    [FiniteDimensional ℂ (jacquetModule ρ)] {a : T p} {z : ℂ}
    (hz : Module.End.HasEigenvalue (jacquetTorus ρ a) z) :
    ∃ τ : T p →* ℂ, HasJacquetQuotient ρ τ ∧ τ a = z := by
  let D (t : T p) := (jacquetTorus ρ t).dualMap
  have hc (s t : T p) (L : Module.Dual ℂ (jacquetModule ρ)) :
      D s (D t L) = D t (D s L) := by
    apply LinearMap.ext
    intro x
    change L (jacquetTorus ρ t (jacquetTorus ρ s x)) = L (jacquetTorus ρ s (jacquetTorus ρ t x))
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      show t * s = s * t from (torusEquiv p).injective (by rw [map_mul, map_mul, mul_comm])]
  let A : Module.End ℂ (jacquetModule ρ) := jacquetTorus ρ a - z • 1
  let U := LinearMap.ker A.dualMap
  have hu : U ≠ ⊥ := by
    intro hu
    apply hz
    rw [Module.End.genEigenspace_one, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    exact LinearMap.dualMap_injective_iff.mp (LinearMap.ker_eq_bot.mp hu)
  have hU (t) (L) (hL : L ∈ U) : D t L ∈ U := by
    change A.dualMap L = 0 at hL
    change A.dualMap (D t L) = 0
    apply LinearMap.ext
    intro x
    have he : jacquetTorus ρ t (A x) = A (jacquetTorus ρ t x) := by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, ← Module.End.mul_apply, ← map_mul, one_mul]
      rw [show t * a = a * t from (torusEquiv p).injective (by rw [map_mul, map_mul, mul_comm])]
    change L (jacquetTorus ρ t (A x)) = 0
    rw [he]
    exact DFunLike.congr_fun hL _
  obtain ⟨L, hLU, hL, he⟩ := common_eigenvector_in D hc U hu hU
  choose c h using he
  have heq (t : T p) (x : jacquetModule ρ) : L (jacquetTorus ρ t x) = c t * L x :=
    DFunLike.congr_fun (h t) x
  obtain ⟨x, hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hL 1
  have hval (t : T p) : c t = L (jacquetTorus ρ t x) := by rw [heq, hx, mul_one]
  let τ : T p →* ℂ :=
    { toFun := c
      map_one' := by rw [hval, map_one, Module.End.one_apply, hx]
      map_mul' := fun s t => by
        rw [hval (s * t), map_mul, Module.End.mul_apply, heq, ← hval t] }
  refine ⟨τ, ⟨⟨L, heq⟩, LinearMap.surjective_iff_ne_zero.mpr hL⟩, ?_⟩
  have he' : L (jacquetTorus ρ a x - z • x) = 0 :=
    DFunLike.congr_fun (show A.dualMap L = 0 from hLU) x
  rw [map_sub, map_smul, hx, smul_eq_mul, mul_one, sub_eq_zero] at he'
  exact (hval a).trans he'

namespace JacquetBoundary

private lemma continuous_diag : Continuous ((torusEquiv p).symm : ℚ_[p]ˣ → T p) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact continuous_const | exact Units.continuous_val |
      exact Units.continuous_val.comp continuous_inv

private lemma unit_norm {τ : T p →* ℂ} (hq : HasJacquetQuotient ρ τ)
    (b : ℚ_[p]ˣ) (hb : ‖(b : ℚ_[p])‖ = 1) : ‖τ ((torusEquiv p).symm b)‖ = 1 := by
  have hk : ((torusEquiv p).symm b).val ∈ K p := by
    let x : ℤ_[p] := ⟨b.val, hb.le⟩
    let y : ℤ_[p] := ⟨↑b⁻¹, by rw [Units.val_inv_eq_inv_val, norm_inv, hb, inv_one]⟩
    have hxy : x * y = 1 := PadicInt.ext b.val_inv
    refine ⟨⟨!![x, 0; 0, y], by simp [Matrix.det_fin_two_of, hxy]⟩, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨L, hL⟩ := hq
  obtain ⟨x, hx⟩ := hL 1
  obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
  let t := (torusEquiv p).symm b
  have hf := (CartanSupport.finite_orbit (isCompact_K p) v).image
    (fun x => ‖L.val (jacquetMap ρ x)‖)
  obtain ⟨C, hC⟩ := hf.bddAbove
  have bound (s : T p) (hs : s.val ∈ K p) : ‖τ s‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    apply hn.not_ge
    apply hC
    refine ⟨_, ⟨_, (K p).pow_mem hs n, rfl⟩, ?_⟩
    change ‖L.val (jacquetTorus ρ (s ^ n) (jacquetMap ρ v))‖ = _
    rw [L.property, hx, mul_one, map_pow, norm_pow]
  apply le_antisymm (bound t hk)
  have h := mul_le_mul_of_nonneg_left (bound t⁻¹ ((K p).inv_mem hk)) (norm_nonneg (τ t))
  rwa [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one, mul_one] at h

end JacquetBoundary

/-- A character quotient on the boundary of the tempered exponent
inequality comes from a continuous unitary character after normalization. -/
theorem HasJacquetQuotient.exists_unitary_of_boundary {τ : T p →* ℂ}
    (hq : HasJacquetQuotient ρ τ)
    (hb : (p : ℝ) * ‖τ ((torusEquiv p).symm
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))‖ = 1) :
    ∃ χ : UnitaryChar p, restrictTorus (inducingChar p χ) = τ := by
  let t := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let F := (τ.comp (torusEquiv p).symm.toMonoidHom).toHomUnits
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht : ‖(F t : ℂ)‖ = (p : ℝ)⁻¹ := by
    rw [← one_div, eq_div_iff hp.ne', mul_comm]
    exact hb
  have hnorm (b : ℚ_[p]ˣ) : ‖(F b : ℂ)‖ = ‖(b : ℚ_[p])‖ := by
    let m := (b : ℚ_[p]).valuation
    have he : ‖(b : ℚ_[p])‖ = (p : ℝ) ^ (-m) := Padic.norm_eq_zpow_neg_valuation b.ne_zero
    have ht' : ‖((t ^ m : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-m) := by
      rw [Units.val_zpow_eq_zpow_val]
      exact Padic.norm_p_zpow m
    have hu : ‖(F (b / t ^ m) : ℂ)‖ = 1 := JacquetBoundary.unit_norm hq _ (by
      rw [Units.val_div_eq_div_val, norm_div, ht', he, div_self (by positivity)])
    rw [map_div, map_zpow, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      norm_div, norm_zpow, ht, inv_zpow, ← _root_.zpow_neg, div_eq_one_iff_eq (by positivity)] at hu
    exact hu.trans he.symm
  let χ : UnitaryChar p :=
    { toFun := fun b => ⟨(F b : ℂ) / (‖(b : ℚ_[p])‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          div_self (norm_ne_zero_iff.mpr b.ne_zero)])⟩
      map_one' := by
        apply Circle.ext
        change (F 1 : ℂ) / (‖((1 : ℚ_[p]ˣ) : ℚ_[p])‖ : ℂ) = 1
        simp
      map_mul' := by
        intro x y
        apply Circle.ext
        rw [Circle.coe_mul]
        simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (hq.locallyConstant.continuous.comp JacquetBoundary.continuous_diag).div
          (Complex.continuous_ofReal.comp Units.continuous_val.norm)
          (fun b => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr b.ne_zero)) }
  refine ⟨χ, ?_⟩
  ext s
  simp only [restrictTorus, MonoidHom.comp_apply, inducingChar, MonoidHom.coe_mk,
    OneHom.coe_mk, sqrt_modularCharacter]
  change (F (torusEquiv p s) : ℂ) / (‖(torusEquiv p s : ℚ_[p])‖ : ℂ) *
    (‖(torusEquiv p s : ℚ_[p])‖ : ℂ) = τ s
  rw [div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (torusEquiv p s).ne_zero))]
  exact congrArg τ ((torusEquiv p).symm_apply_apply s)

namespace CartanSupport
open Matrix SmoothRep
open scoped Matrix.Norms.Elementwise

private abbrev level (p m : ℕ) [Fact p.Prime] :=
  (SLZ.congruence p m).map (SLZ.toG p)

private lemma radius (p m : ℕ) [Fact p.Prime] :
    ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ)⁻¹ ^ m := by
  rw [Padic.norm_p_pow, _root_.zpow_neg, zpow_natCast, inv_pow]

private lemma u_level (m : ℕ) (x : ℚ_[p]) :
    u x ∈ level p m ↔ ‖x‖ ≤ ‖(p : ℚ_[p]) ^ m‖ := by
  rw [radius, SLZ.mem_map_congruence_iff, Matrix.norm_le_iff (by positivity)]
  constructor
  · intro h
    simpa [u] using h 0 1
  intro h i j
  fin_cases i <;> fin_cases j
  · simp [u]
  · simpa [u] using h
  · simp [u]
  · simp [u]

private def tile (m n : ℕ) (i : ZMod (p ^ (2 * n))) : Set (G p) :=
  (fun k => u ((p : ℚ_[p]) ^ m * digit i) * a p n * k) '' (level p m : Set (G p))

private lemma tile_disjoint (p m n : ℕ) [Fact p.Prime] :
    Pairwise (fun i j : ZMod (p ^ (2 * n)) =>
      Disjoint (tile (p := p) m n i) (tile (p := p) m n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨k, hk, rfl⟩ ⟨l, hl, he⟩
  dsimp only at he
  let d := (p : ℚ_[p]) ^ m * (digit i - digit j)
  have he' : u d * a p n * k = a p n * l := by
    apply mul_left_cancel (a := u ((p : ℚ_[p]) ^ m * digit j))
    rw [← mul_assoc, ← mul_assoc, ← u_add, ← mul_assoc, he]
    rw [show (p : ℚ_[p]) ^ m * digit j + d = (p : ℚ_[p]) ^ m * digit i by unfold d; ring]
  have hd : u (d / (p : ℚ_[p]) ^ (2 * n)) = l * k⁻¹ := by
    apply mul_left_cancel (a := a p n)
    rw [a_u, mul_div_cancel₀ _ (nz p _), ← mul_assoc, ← he', mul_inv_cancel_right]
  have h := (u_level m _).mp (hd.symm ▸ (level p m).mul_mem hl ((level p m).inv_mem hk) :
    u (d / (p : ℚ_[p]) ^ (2 * n)) ∈ level p m)
  unfold d at h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (nz p _)),
    norm_mul] at h
  have hi : ‖digit i - digit j‖ ≤ ‖(p : ℚ_[p]) ^ (2 * n)‖ :=
    le_of_mul_le_mul_left h (norm_pos_iff.mpr (nz p _))
  let x : ℤ_[p] := ⟨digit i, digit_norm _⟩
  have hx := (digit_iff x j).mp hi
  have hxi := (digit_iff x i).mp (by
    change ‖digit i - digit i‖ ≤ _
    rw [sub_self, norm_zero]
    exact norm_nonneg _)
  exact hij (hxi.symm.trans hx)

private lemma tile_height {m n : ℕ} (hm : 0 < m) {g : G p}
    (hg : g ∈ ⋃ i : ZMod (p ^ (2 * n)), tile (p := p) m n i) :
    ‖g.val 1 1‖ = (p : ℝ) ^ n := by
  obtain ⟨i, k, hk, rfl⟩ := Set.mem_iUnion.mp hg
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : (p : ℝ)⁻¹ ^ m < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) hm.ne'
  have hh := (Matrix.norm_le_iff (by positivity)).mp ((SLZ.mem_map_congruence_iff p m k).mp hk)
  have hd : ‖k.val 1 1 - 1‖ < ‖(1 : ℚ_[p])‖ := by simpa using (hh 1 1).trans_lt hr
  have hd' : ‖k.val 1 1‖ = 1 := by simpa using Padic.norm_eq_of_norm_sub_lt_right hd
  simp [u, a, Matrix.mul_apply, Fin.sum_univ_two, norm_mul, hd']

/-- Each shell contains p^(2n) disjoint level cosets on which a bi-level
invariant coefficient has its diagonal value. Thus the exponent inequality
is strict for each individual integrability exponent. -/
private lemma exponent_lt {m : ℕ} (hm : 0 < m) (F : G p → ℂ) (z : ℂ)
    (hF : ∀ n (i : ZMod (p ^ (2 * n))), ∀ g ∈ tile (p := p) m n i, F g = z ^ n)
    {q : ℝ} (hi : Integrable (fun g => ‖F g‖ ^ q) (haar p)) :
    (p : ℝ) ^ 2 * ‖z‖ ^ q < 1 := by
  let U := (level p m : Set (G p))
  let μ := haar p
  let S (n : ℕ) := ⋃ i : ZMod (p ^ (2 * n)), tile (p := p) m n i
  have ho : IsOpen U := SLZ.isOpen_map_of_congruence_le p (n := m) le_rfl
  have hc : IsCompact U := SLZ.isCompact_map_of_congruence_le p (n := m) le_rfl
  have hpos : 0 < μ.real U := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨1, (level p m).one_mem⟩).ne' hc.measure_lt_top.ne
  have hme (n) (i : ZMod (p ^ (2 * n))) : MeasurableSet (tile (p := p) m n i) :=
    (hc.image (continuous_const.mul continuous_id)).measurableSet
  have hd : Pairwise (fun n k => Disjoint (S n) (S k)) := by
    intro n k h
    apply Set.disjoint_left.mpr
    intro g hg hg'
    exact h ((pow_right_strictMono₀ (show 1 < (p : ℝ) by
      exact_mod_cast (Fact.out : p.Prime).one_lt)).injective
        ((tile_height hm hg).symm.trans (tile_height hm hg')))
  have hs := (hasSum_integral_iUnion (s := S) (fun n => MeasurableSet.iUnion (hme n)) hd
    hi.integrableOn).summable
  have he (n : ℕ) : (∫ g in S n, ‖F g‖ ^ q ∂μ) =
      μ.real U * ((p : ℝ)^2 * ‖z‖ ^ q)^n := by
    unfold S
    rw [integral_iUnion_fintype (hme n) (tile_disjoint p m n) (fun _ => hi.integrableOn)]
    have hv (i : ZMod (p ^ (2 * n))) :
        (∫ g in tile (p := p) m n i, ‖F g‖ ^ q ∂μ) = μ.real U * (‖z‖ ^ q)^n := by
      have ht : μ.real (tile (p := p) m n i) = μ.real U := by
        let b := u ((p : ℚ_[p]) ^ m * digit i) * a p n
        have e : tile (p := p) m n i = (fun x => b⁻¹ * x) ⁻¹' U := by
          ext x
          constructor
          · rintro ⟨k, hk, rfl⟩
            change b⁻¹ * (b * k) ∈ U
            rwa [inv_mul_cancel_left]
          · exact fun hx => ⟨_, hx, mul_inv_cancel_left b _⟩
        rw [e, Measure.real, measure_preimage_mul]
        rfl
      rw [setIntegral_congr_fun (hme n i) (g := fun _ => (‖z‖ ^ q)^n) (by
        intro g hg
        dsimp only
        rw [hF n i g hg, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _),
          mul_comm, Real.rpow_mul_natCast (norm_nonneg _)]), setIntegral_const, ht, smul_eq_mul]
    unfold μ at hv
    simp only [hv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      mul_pow, pow_mul]
    ring
  have hsum : Summable (fun n : ℕ => ((p : ℝ)^2 * ‖z‖ ^ q)^n) := by
    refine (hs.mul_left (μ.real U)⁻¹).congr fun n => ?_
    rw [he, inv_mul_cancel_left₀ hpos.ne']
  exact (le_abs_self _).trans_lt (summable_geometric_iff_norm_lt_one.mp hsum)

-- The level factorization used in JacquetDichotomy, needed here before
-- projecting the coefficient onto its left fixed space.
private theorem entry_mul (g h : G p) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Eliminate the upper-right entry by a row operation within the level.
The bottom-right entry is a unit since the level is positive. -/
private theorem eliminate_upper {m : ℕ} (hm : 0 < m) {k : G p}
    (hk : k ∈ (SLZ.congruence p m).map (SLZ.toG p)) :
    ∃ u : N p, u.val * k ∈ (SLZ.congruence p m).map (SLZ.toG p) ∧
      (u.val * k).1 0 1 = 0 := by
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out (p := p.Prime)).one_lt
  let r := (p : ℝ)⁻¹ ^ m
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) hm.ne'
  have he := (Matrix.norm_le_iff hr).mp ((SLZ.mem_map_congruence_iff p m k).mp hk)
  have hd : ‖k.1 1 1‖ = 1 := by
    have h : ‖k.1 1 1 - 1‖ < ‖(1 : ℚ_[p])‖ := by simpa using (he 1 1).trans_lt hr1
    simpa using Padic.norm_eq_of_norm_sub_lt_right h
  have hd0 : k.1 1 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  let z := -k.1 0 1 / k.1 1 1
  have hz : ‖z‖ ≤ r := by
    unfold z
    rw [norm_div, norm_neg, hd, div_one]
    simpa using he 0 1
  let u := (unipotentEquiv p).symm (Multiplicative.ofAdd z)
  refine ⟨u, Subgroup.mul_mem _ ?_ hk, ?_⟩
  · rw [SLZ.mem_map_congruence_iff, Matrix.norm_le_iff hr]
    intro i j
    change ‖(!![(1 : ℚ_[p]), z; 0, 1] - 1) i j‖ ≤ r
    fin_cases i <;> fin_cases j <;> simp [hz, hr]
  · rw [entry_mul]
    change 1 * k.1 0 1 + z * k.1 1 1 = 0
    rw [one_mul, show z = -k.1 0 1 / k.1 1 1 from rfl, div_mul_cancel₀ _ hd0, add_neg_cancel]

/-- Conjugating a lower triangular matrix by t⁻¹ scales its lower-left
entry by t₀₀² and preserves the level if |t₀₀| ≤ 1. -/
private theorem lower_conjugate {m : ℕ} {k : G p}
    (hk : k ∈ (SLZ.congruence p m).map (SLZ.toG p)) (h01 : k.1 0 1 = 0)
    (t : T p) (ht : ‖t.val.1 0 0‖ ≤ 1) :
    t.val⁻¹ * k * t.val ∈ (SLZ.congruence p m).map (SLZ.toG p) := by
  obtain ⟨hc, hb⟩ := (mem_T_iff p _).mp t.property
  have hd : t.val.1 0 0 * t.val.1 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hb, zero_mul, sub_zero] using t.val.2
  rw [SLZ.mem_map_congruence_iff, Matrix.norm_le_iff (by positivity)] at hk ⊢
  intro i j
  simp only [Matrix.sub_apply, entry_mul]
  fin_cases i <;> fin_cases j
  · have h (x : ℚ_[p]) : t.val.1 1 1 * x * t.val.1 0 0 = x := by
      rw [mul_right_comm, mul_comm _ (t.val.1 0 0), hd, one_mul]
    simpa [SpecialLinearGroup.SL2_inv_expl, hb, hc, h] using hk 0 0
  · simp [SpecialLinearGroup.SL2_inv_expl, hb, hc, h01]
  · have h : ‖k.1 1 0‖ ≤ (p : ℝ)⁻¹ ^ m := by simpa using hk 1 0
    have h' : ‖t.val.1 0 0‖ * ‖k.1 1 0‖ * ‖t.val.1 0 0‖ ≤ (p : ℝ)⁻¹ ^ m :=
      (mul_le_of_le_one_right (by positivity) ht).trans
        ((mul_le_of_le_one_left (by positivity) ht).trans h)
    simpa [SpecialLinearGroup.SL2_inv_expl, hc] using h'
  · have h (x : ℚ_[p]) : t.val.1 0 0 * x * t.val.1 1 1 = x := by
      rw [mul_right_comm, hd, one_mul]
    simpa [SpecialLinearGroup.SL2_inv_expl, hb, hc, h] using hk 1 1

private lemma represent_on_fixed (ha : Admissible p ρ) (H : ρ.V → Module.Dual ℂ ρ.V)
    (hherm : ∀ w f, conj (H w f) = H f w)
    (hpos : ∀ f, f ≠ 0 → 0 < (H f f).re)
    (m : ℕ) (L : Module.Dual ℂ ρ.V) :
    ∃ w ∈ fixedSubmodule p ρ m, ∀ x ∈ fixedSubmodule p ρ m, H w x = L x := by
  let U := fixedSubmodule p ρ m
  haveI : FiniteDimensional ℂ U := ha m
  let b := Module.finBasis ℂ U
  let M : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun x i => H (b i).val x.val
      map_add' := by intros; ext1; exact map_add _ _ _
      map_smul' := by intros; ext1; exact map_smul _ _ _ }
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    have he : (H x.val).comp U.subtype = 0 := by
      apply b.ext
      intro i
      change H x.val (b i).val = 0
      rw [← hherm, show H (b i).val x.val = 0 from congrFun hx i, map_zero]
    by_contra h
    have hz : H x.val x.val = 0 := DFunLike.congr_fun he x
    exact (hpos x.val (fun he => h (Subtype.ext he))).ne' (congrArg Complex.re hz)
  have hs : Function.Surjective M := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M) ?_).mp hi
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨w, hw⟩ := hs (fun i => conj (L (b i).val))
  have he : (H w.val).comp U.subtype = L.comp U.subtype := by
    apply b.ext
    intro i
    change H w.val (b i).val = L (b i).val
    rw [← hherm, show H (b i).val w.val = _ from congrFun hw i, starRingEnd_self_apply]
  exact ⟨w.val, w.property, fun x hx => DFunLike.congr_fun he ⟨x, hx⟩⟩

private lemma a_pow (p n : ℕ) [Fact p.Prime] : a p n = a p 1 ^ n := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a]
  | succ n ih => rw [a_add, ih, pow_succ]

private lemma coefficient_of_quotient (ha : Admissible p ρ)
    (H : ρ.V → Module.Dual ℂ ρ.V) (hherm : ∀ w f, conj (H w f) = H f w)
    (hpos : ∀ f, f ≠ 0 → 0 < (H f f).re)
    (hi : ∀ w f g, H (ρ.π g w) (ρ.π g f) = H w f)
    {τ : T p →* ℂ} (hq : HasJacquetQuotient ρ τ) :
    ∃ (m : ℕ) (w v : ρ.V), 0 < m ∧ ∀ n (i : ZMod (p ^ (2 * n))),
      ∀ g ∈ tile (p := p) m n i, H w (ρ.π g v) = τ ⟨a p 1, rfl, rfl⟩ ^ n := by
  obtain ⟨L, hL⟩ := hq
  obtain ⟨x, hx⟩ := hL 1
  obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
  obtain ⟨r, hr⟩ := ρ.smooth v
  let m := r + 1
  have hm : 0 < m := Nat.succ_pos _
  have hv : v ∈ fixedSubmodule p ρ m := fixed_mono p ρ (Nat.le_succ r) hr
  let l := L.val.comp (jacquetMap ρ)
  obtain ⟨w, hw, he⟩ := represent_on_fixed ha H hherm hpos m l
  have avg (l : Module.Dual ℂ (ρ.V))
      (hl : ∀ a ∈ (SLZ.congruence p m).map (SLZ.toG p), ∀ y, l (ρ.π a y) = l y)
      (y : ρ.V) : l (heckeAction p ρ (levelUnit p m) y) = l y := by
    rw [heckeAction_pair]
    calc
      _ = ∫ a, (levelUnit p m).val a * l y ∂haar p := by
        apply integral_congr_ae
        filter_upwards with a
        by_cases ha : a ∈ (SLZ.congruence p m).map (SLZ.toG p)
        · rw [hl a ha]
        · rw [levelUnit, averagingIdempotent_apply, Set.indicator_of_notMem ha, zero_mul, zero_mul]
      _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]
  have hleft (g : G p) (hg : g ∈ level p m) (y : ρ.V) : H w (ρ.π g y) = H w y := by
    simpa only [hw g hg] using hi w y g
  refine ⟨m, w, v, hm, ?_⟩
  intro n i g hg
  obtain ⟨k, hk, rfl⟩ := hg
  dsimp only
  have hu : u ((p : ℚ_[p]) ^ m * digit i) ∈ level p m := by
    rw [u_level, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (digit_norm _)
  rw [map_mul, Module.End.mul_apply, hv k hk, map_mul, Module.End.mul_apply, hleft _ hu]
  let t : T p := ⟨a p n, rfl, rfl⟩
  have ht : ‖t.val.val 0 0‖ ≤ 1 := by
    change ‖(p : ℚ_[p]) ^ n‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  have horbit (b : G p) (hb : b ∈ level p m) :
      l (ρ.π b (ρ.π t.val v)) = l (ρ.π t.val v) := by
    obtain ⟨u, huk, h0⟩ := eliminate_upper hm hb
    have h := hv _ (lower_conjugate huk h0 t ht)
    apply congrArg L.val
    rw [← jacquetMap_apply_N ρ u (ρ.π b _)]
    apply congrArg (jacquetMap ρ)
    calc
      _ = ρ.π (u.val * b * t.val) v := by simp only [map_mul, Module.End.mul_apply]
      _ = ρ.π (t.val * (t.val⁻¹ * (u.val * b) * t.val)) v := by group
      _ = _ := by rw [map_mul, Module.End.mul_apply, h]
  have hfix : heckeAction p ρ (levelUnit p m) (ρ.π t.val v) ∈ fixedSubmodule p ρ m := by
    rw [← heckeAction_levelUnit_range]
    exact ⟨_, rfl⟩
  have hav : l (heckeAction p ρ (levelUnit p m) (ρ.π t.val v)) = l (ρ.π t.val v) := by
    rw [heckeAction_pair]
    calc
      _ = ∫ b, (levelUnit p m).val b * l (ρ.π t.val v) ∂haar p := by
        apply integral_congr_ae
        filter_upwards with b
        by_cases hb : b ∈ level p m
        · rw [horbit b hb]
        · rw [levelUnit, averagingIdempotent_apply, Set.indicator_of_notMem hb, zero_mul, zero_mul]
      _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]
  change H w (ρ.π t.val v) = _
  rw [← avg (H w) hleft (ρ.π t.val v), he _ hfix, hav]
  change L.val (jacquetTorus ρ t (jacquetMap ρ v)) = _
  rw [L.property, hx, mul_one]
  have ht' : t = (⟨a p 1, rfl, rfl⟩ : T p) ^ n := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    change a p n = a p 1 ^ n
    exact a_pow p n
  rw [ht', map_pow]

end CartanSupport

open CartanSupport in
/-- The weak exponent bound follows by testing the special coefficient
at every exponent strictly greater than two, then taking the right limit. -/
theorem temperedJacquetBound (hirr : IsIrreducible ρ.π) (ha : SmoothRep.Admissible p ρ)
    (ht : ρ.IsTemperedCoeff) (z : ℂ)
    (hz : Module.End.HasEigenvalue (jacquetTorus ρ ((torusEquiv p).symm
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))) z) :
    (p : ℝ) * ‖z‖ ≤ 1 := by
  haveI := jacquetFiniteness p ρ hirr ha
  obtain ⟨τ, hq, he⟩ := exists_jacquetQuotient_of_hasEigenvalue hz
  obtain ⟨H, hherm, hpos, hi, hLp⟩ := ht
  obtain ⟨m, w, v, hm, hv⟩ := coefficient_of_quotient ha H hherm hpos hi hq
  have he' : τ ⟨a p 1, rfl, rfl⟩ = z := by
    rw [← he]
    apply congrArg τ
    apply (torusEquiv p).injective
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    exact pow_one _
  rw [he'] at hv
  have hlim : Tendsto (fun q : ℝ => (p : ℝ)^2 * ‖z‖ ^ q) (𝓝[>] (2 : ℝ))
      (𝓝 ((p : ℝ)^2 * ‖z‖ ^ (2 : ℝ))) :=
    ((Real.continuousAt_const_rpow' (a := ‖z‖) (b := 2) (by norm_num)).const_mul
      ((p : ℝ)^2)).tendsto.mono_left nhdsWithin_le_nhds
  have h : (p : ℝ)^2 * ‖z‖ ^ (2 : ℝ) ≤ 1 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with q hq'
    change 2 < q at hq'
    have h := hLp w v (q - 2) (by linarith)
    rw [add_sub_cancel] at h
    have hh := h.integrable_norm_rpow (by simp; linarith) (by simp)
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] at hh
    exact (exponent_lt hm (fun g => H w (ρ.π g v)) z hv hh).le
  rw [Real.rpow_two, ← mul_pow] at h
  nlinarith

open CartanSupport in
/-- In particular a discrete series cannot embed in *any* normalized
unitary principal series, including a reducible one. -/
theorem not_unitaryJacquetQuotient_of_isDiscreteSeries
    (ha : SmoothRep.Admissible p ρ) (hd : SmoothRep.IsDiscreteSeries p ρ)
    (χ : UnitaryChar p) : ¬ HasJacquetQuotient ρ (restrictTorus (inducingChar p χ)) := by
  intro hq
  obtain ⟨_, H, _, hherm, hpos, hi, _, hrest⟩ := hd
  obtain ⟨m, w, v, hm, hv⟩ := coefficient_of_quotient ha H hherm hpos hi hq
  have hsq : Integrable (fun g => ‖H w (ρ.π g v)‖ ^ (2 : ℝ)) (haar p) := by
    simp only [Real.rpow_two]
    exact (hrest v w v w).1.re.congr (by
      filter_upwards with g
      rw [RCLike.mul_conj]; norm_cast)
  have h := exponent_lt hm (fun g => H w (ρ.π g v)) _ hv hsq
  let b : B p := ⟨a p 1, rfl⟩
  have hb : ‖inducingChar p χ b‖ = (p : ℝ)⁻¹ := by
    simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, norm_mul, Circle.norm_coe,
      one_mul, sqrt_modularCharacter, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact (radius p 1).trans (pow_one _)
  change (p : ℝ)^2 * ‖inducingChar p χ b‖ ^ (2 : ℝ) < 1 at h
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hb, Real.rpow_two, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow] at h
  exact lt_irrefl _ h

/-- The boundary case supplies an actual unitary quotient. In particular
the character of a previously chosen Borel embedding need not be unitary. -/
theorem discreteSeries_or_unitaryJacquetQuotient
    {σ : SmoothRep 2} (hirr : IsIrreducible σ.π) (ha : SmoothRep.Admissible 2 σ)
    (ht : σ.IsTemperedCoeff) :
    SmoothRep.IsDiscreteSeries 2 σ ∨
      ∃ χ : UnitaryChar 2, HasJacquetQuotient σ (restrictTorus (inducingChar 2 χ)) := by
  by_cases hs : StrictJacquetExponents σ
  · exact Or.inl (isDiscreteSeries_of_strictJacquetExponents hirr ha ht hs)
  unfold StrictJacquetExponents at hs
  push Not at hs
  obtain ⟨z, hz, hge⟩ := hs
  haveI := jacquetFiniteness 2 σ hirr ha
  obtain ⟨τ, hq, he⟩ := exists_jacquetQuotient_of_hasEigenvalue hz
  obtain ⟨χ, hχ⟩ := hq.exists_unitary_of_boundary (by
    rw [he]
    exact le_antisymm (by simpa using temperedJacquetBound hirr ha ht z hz) hge)
  exact Or.inr ⟨χ, hχ.symm ▸ hq⟩

/-- Proper irreducible tempered subrepresentations of reducible unitary induction.
Being a proper constituent alone gives no strict exponent bound. -/
def properUnitaryConstituentClasses : Set (temperedDual 2) :=
  {π | ∃ ρ : TemperedRep 2, Quotient.mk (temperedSetoid 2) ρ = π ∧
    IsIrreducible ρ.val.π ∧
    ∃ χ : UnitaryChar 2, ¬ IsIrreducible (principalSeries 2 χ).π ∧
      ∃ A : ρ.val.π.IntertwiningMap (principalSeries 2 χ).π,
        Function.Injective A ∧ ¬ Function.Surjective A}

/-- Discrete-series classes are disjoint even from proper subrepresentations
of normalized unitary induction. This is an obstruction to the proposed
pointwise route to nullity. -/
theorem properUnitaryConstituentClasses_disjoint_discreteSeriesClasses :
    Disjoint properUnitaryConstituentClasses discreteSeriesClasses := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨ρ, rfl, _, χ, _, A, hinj, _⟩ ⟨σ, he, hd⟩
  obtain ⟨e⟩ : Nonempty (σ.val.π.Equiv ρ.val.π) := Quotient.exact he
  apply not_unitaryJacquetQuotient_of_isDiscreteSeries σ.property.2 hd χ
  exact (principalSeries_embedding_iff hd.1 χ).mp
    ⟨A.comp e.toIntertwiningMap, hinj.comp e.toLinearEquiv.injective⟩

namespace PrincipalSeriesLevels
open SmoothRep

private abbrev PS (χ : UnitaryChar p) := principalSeries p χ
private abbrev val {χ : UnitaryChar p} (x : (PS χ).V) :=
  (x : principalSeriesSpace p χ).val

/-- A nonzero induced function gives a nowhere vanishing one. Take a
common level fixing its finite K-orbit and select a nonvanishing translate
by the set of translates which are nonzero at the given point. -/
private lemma frame {χ : UnitaryChar p} (v : (PS χ).V) (hv : v ≠ 0) :
    ∃ f : (PS χ).V, ∀ g, val f g ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, val v x ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext h))
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa p x
  have left (f : (PS χ).V) (a : B p) (y : G p) :
      val f (a.val * y) = inducingChar p χ a * val f y :=
    (f : principalSeriesSpace p χ).property.2 _ _
  rw [left v ⟨b, hb⟩] at hx
  have hk' := right_ne_zero_of_mul hx
  let S := (fun l => (PS χ).π l v) '' (K p : Set (G p))
  have hs : S.Finite := CartanSupport.finite_orbit (isCompact_K p) v
  let P (g : G p) (f : (PS χ).V) := f ∈ S ∧ val f g ≠ 0
  have hex (g : G p) : ∃ f, P g f := by
    obtain ⟨a, ha, l, hl, rfl⟩ := iwasawa p g
    refine ⟨_, ⟨_, (K p).mul_mem ((K p).inv_mem hl) hk, rfl⟩, ?_⟩
    rw [left _ ⟨a, ha⟩]
    apply mul_ne_zero ((inducingChar p χ).toHomUnits _).ne_zero
    change val v (l * (l⁻¹ * k)) ≠ 0
    rwa [mul_inv_cancel_left]
  let F (g : G p) := val (Classical.epsilon (P g)) g
  have hF : F ∈ principalSeriesSpace p χ := by
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have he : ∀ᶠ y in 𝓝 x, ∀ f ∈ S, val f y = val f x := by
        apply (eventually_all_finite hs).mpr
        intro f _
        have h : IsLocallyConstant (val f) := (f : principalSeriesSpace p χ).property.1
        rw [IsLocallyConstant.iff_eventually_eq] at h
        exact h x
      filter_upwards [he] with y hy
      have hP : P y = P x := by
        funext f
        apply propext
        exact and_congr_right fun hf => by rw [hy f hf]
      unfold F
      rw [hP]
      exact hy _ (Classical.epsilon_spec (hex x)).1
    · intro a g
      have hP : P (a.val * g) = P g := by
        funext f
        have hn : inducingChar p χ a ≠ 0 := ((inducingChar p χ).toHomUnits a).ne_zero
        simp only [P, left, mul_ne_zero_iff, hn, ne_eq, not_false_eq_true, true_and]
      unfold F
      rw [hP, left]
  exact ⟨⟨F, hF⟩, fun g => (Classical.epsilon_spec (hex g)).2⟩

/-- Multiplying by a ratio of nowhere vanishing sections compares deep
fixed spaces even if both inducing characters are ramified. -/
private lemma dimension_le {χ ψ : UnitaryChar p} (n : ℕ)
    (f : (PS χ).V) (g : (PS ψ).V) (hf : ∀ x, val f x ≠ 0) (hg : ∀ x, val g x ≠ 0)
    (hf' : f ∈ fixedSubmodule p (PS χ) n) (hg' : g ∈ fixedSubmodule p (PS ψ) n) :
    Module.finrank ℂ (fixedSubmodule p (PS ψ) n) ≤
      Module.finrank ℂ (fixedSubmodule p (PS χ) n) := by
  let U := fixedSubmodule p (PS ψ) n
  let V := fixedSubmodule p (PS χ) n
  let F (v : U) (x : G p) := val v.val x / val g x * val f x
  have hm (v : U) : F v ∈ principalSeriesSpace p χ := by
    have hc {τ : UnitaryChar p} (w : (PS τ).V) : IsLocallyConstant (val w) :=
      (w : principalSeriesSpace p τ).property.1
    refine ⟨((hc v.val).div (hc g)).mul (hc f), ?_⟩
    intro b x
    have he {τ : UnitaryChar p} (w : (PS τ).V) :
        val w (b.val * x) = inducingChar p τ b * val w x :=
      (w : principalSeriesSpace p τ).property.2 _ _
    unfold F
    have hn : inducingChar p ψ b ≠ 0 := ((inducingChar p ψ).toHomUnits b).ne_zero
    rw [he, he, he, mul_div_mul_left _ _ hn,
      mul_left_comm]
  let A : U →ₗ[ℂ] V :=
    { toFun := fun v => ⟨⟨F v, hm v⟩, by
        intro k hk
        apply Subtype.ext
        funext x
        have hr {τ : UnitaryChar p} (w : (PS τ).V) (hw : w ∈ fixedSubmodule p (PS τ) n) :
            val w (x * k) = val w x := congrArg (fun y => val y x) (hw k hk)
        change F v (x * k) = F v x
        unfold F
        rw [hr v.val v.property, hr f hf', hr g hg']⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (val u.val x + val v.val x) / val g x * val f x = F u x + F v x
        rw [add_div, add_mul]
      map_smul' := by
        intro c v
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (c * val v.val x) / val g x * val f x = c * F v x
        rw [mul_div_assoc, mul_assoc] }
  haveI : FiniteDimensional ℂ V := principalSeries_admissible p χ n
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  apply (injective_iff_map_eq_zero A).mpr
  intro v hv
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have he : F v x = 0 := congrArg (fun y : V => val y.val x) hv
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right (hf x))).resolve_right (hg x)

end PrincipalSeriesLevels

open PrincipalSeriesLevels SmoothRep in
/-- A full principal series cannot occur as a proper subrepresentation of
another. At all sufficiently deep levels their fixed spaces have equal rank. -/
theorem principalSeries_surjective_of_injective {χ ψ : UnitaryChar p}
    (A : (principalSeries p χ).π.IntertwiningMap (principalSeries p ψ).π)
    (hi : Function.Injective A) (v : (principalSeries p χ).V) (hv : v ≠ 0) :
    Function.Surjective A := by
  obtain ⟨f, hf⟩ := frame v hv
  obtain ⟨g, hg⟩ := frame (A v) (fun h => hv (hi (h.trans (map_zero A).symm)))
  obtain ⟨r, hr⟩ := (PS χ).smooth f
  obtain ⟨s, hs⟩ := (PS ψ).smooth g
  intro y
  obtain ⟨t, ht⟩ := (PS ψ).smooth y
  let n := r + s + t
  let U := fixedSubmodule p (PS χ) n
  let V := fixedSubmodule p (PS ψ) n
  haveI : FiniteDimensional ℂ U := principalSeries_admissible p χ n
  haveI : FiniteDimensional ℂ V := principalSeries_admissible p ψ n
  let B : U →ₗ[ℂ] V := (A.toLinearMap.comp U.subtype).codRestrict V (by
    intro x k hk
    change (PS ψ).π k (A x.val) = A x.val
    rw [← A.isIntertwining _ _ k, x.property k hk])
  have hb : Function.Injective B := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have he : Module.finrank ℂ U = Module.finrank ℂ V := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective hb)
    (dimension_le n f g hf hg (fixed_mono p (PS χ) (by unfold n; omega) hr)
      (fixed_mono p (PS ψ) (by unfold n; omega) hs))
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hb
    ⟨y, fixed_mono p (PS ψ) (by unfold n; omega) ht⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩

/-- Neither component of the proposed support contains a proper constituent. -/
theorem properUnitaryConstituentClasses_disjoint_temperedSupport :
    Disjoint properUnitaryConstituentClasses temperedSupport := by
  apply Set.disjoint_left.mpr
  intro π hπ h
  rcases h with hd | ⟨ψ, he⟩
  · exact Set.disjoint_left.mp properUnitaryConstituentClasses_disjoint_discreteSeriesClasses hπ hd
  obtain ⟨σ, rfl, hirr, χ, _, A, hi, hn⟩ := hπ
  obtain ⟨e⟩ : Nonempty (σ.val.π.Equiv (principalSeries 2 ψ).π) := Quotient.exact he.symm
  have htop : (⊤ : Submodule ℂ σ.val.V) ≠ ⊥ :=
    fun h => (top_ne_bot : (⊤ : Subrepresentation σ.val.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  have hs := principalSeries_surjective_of_injective (A.comp e.symm.toIntertwiningMap)
    (hi.comp e.symm.toLinearEquiv.injective) (e.toLinearEquiv v)
    (e.toLinearEquiv.map_ne_zero_iff.mpr hv)
  apply hn
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨e.symm.toLinearEquiv x, hx⟩

/-- The residual Borel set is exactly the locus of proper constituents. -/
theorem exceptionalBorelClasses_diff_eq_properUnitary :
    exceptionalBorelClasses \ discreteSeriesClasses =
      properUnitaryConstituentClasses := by
  have hdiff : irreducibleTemperedClasses \ temperedSupport =
      exceptionalBorelClasses \ discreteSeriesClasses := by
    rw [irreducibleTemperedClasses_diff_temperedSupport,
      Set.sdiff_eq_empty.mpr supercuspidalsAreDiscreteSeries, Set.empty_union]
  rw [← hdiff]
  ext π
  constructor
  · rintro ⟨⟨ρ, rfl, hirr⟩, hout⟩
    have ht := ρ.property.1
    rcases discreteSeries_or_unitaryJacquetQuotient hirr ρ.property.2 ht with hd | ⟨χ, hq⟩
    · exact (hout (Or.inl ⟨ρ, rfl, hd⟩)).elim
    have hred : ¬ IsIrreducible (principalSeries 2 χ).π := fun hi =>
      hout (Or.inr ((mem_range_principalSeriesTempered_iff ρ hirr).mpr ⟨χ, hq, hi⟩))
    obtain ⟨A, hi⟩ := (principalSeries_embedding_iff hirr χ).mpr hq
    refine ⟨ρ, rfl, hirr, χ, hred, A, hi, ?_⟩
    intro hs
    exact hout (Or.inr ⟨χ, Eq.symm (Quotient.sound ⟨A.ofBijective ⟨hi, hs⟩⟩)⟩)
  · intro hπ
    have hout := Set.disjoint_left.mp properUnitaryConstituentClasses_disjoint_temperedSupport hπ
    obtain ⟨ρ, rfl, hirr, _⟩ := hπ
    exact ⟨⟨ρ, rfl, hirr⟩, hout⟩

theorem irreducibleTemperedClasses_diff_eq_properUnitary :
    irreducibleTemperedClasses \ temperedSupport = properUnitaryConstituentClasses := by
  rw [irreducibleTemperedClasses_diff_temperedSupport,
    Set.sdiff_eq_empty.mpr supercuspidalsAreDiscreteSeries, Set.empty_union,
    exceptionalBorelClasses_diff_eq_properUnitary]

/-- The proposed pointwise strategy would require *absence* of proper
tempered constituents. No assertion of their absence is made. -/
theorem exceptionalBorelClasses_subset_discreteSeriesClasses_iff :
    exceptionalBorelClasses ⊆ discreteSeriesClasses ↔ properUnitaryConstituentClasses = ∅ := by
  rw [← Set.sdiff_eq_empty, exceptionalBorelClasses_diff_eq_properUnitary]

theorem exceptionalBorelClassesNull_of_subset
    (h : exceptionalBorelClasses ⊆ discreteSeriesClasses) : ExceptionalBorelClassesNull := by
  intro μ _
  rw [Set.sdiff_eq_empty.mpr h, measure_empty]

/-- The remaining nullity input concerns the entire locus of proper
irreducible tempered constituents of unitary principal series. -/
def ProperUnitaryConstituentsNull : Prop :=
  ∀ μ : Measure (temperedDual 2), IsPlancherelMeasure 2 μ →
    μ properUnitaryConstituentClasses = 0

theorem exceptionalBorelClassesNull_iff :
    ExceptionalBorelClassesNull ↔ ProperUnitaryConstituentsNull := by
  unfold ExceptionalBorelClassesNull ProperUnitaryConstituentsNull
  rw [exceptionalBorelClasses_diff_eq_properUnitary]

/-- A per-measure criterion avoids assuming universal concentration. -/
theorem measure_compl_temperedSupport_eq_zero_iff
    (μ : Measure (temperedDual 2)) (hc : μ irreducibleTemperedClassesᶜ = 0) :
    μ temperedSupportᶜ = 0 ↔ μ properUnitaryConstituentClasses = 0 := by
  rw [← irreducibleTemperedClasses_diff_eq_properUnitary]
  constructor
  · exact measure_mono_null fun _ hx => hx.2
  · intro h
    apply measure_mono_null _ (measure_union_null hc h)
    intro π hπ
    by_cases hi : π ∈ irreducibleTemperedClasses
    · exact Or.inr ⟨hi, hπ⟩
    · exact Or.inl hi

/-- Conditional version for the original universal predicates. See
`not_temperedConcentratedOnClasses_of_plancherelFormula` for the obstruction. -/
theorem isSpectrallyExhaustive_of_exhaustionInputs (hc : TemperedConcentratedOnClasses)
    (hn : ProperUnitaryConstituentsNull) :
    IsSpectrallyExhaustive 2 temperedSupport :=
  isSpectrallyExhaustive_temperedSupport hc supercuspidalsAreDiscreteSeries
    (exceptionalBorelClassesNull_iff.mpr hn)

end PadicPlancherelSL2.G
