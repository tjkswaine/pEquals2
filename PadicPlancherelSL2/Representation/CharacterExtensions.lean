/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.DyadicIndices
import PadicPlancherelSL2.Representation.CharacterExtensionTheory

/-!
# Extensions of the dyadic unramified companion character

At m ≥ 2 the stabilizer Hₘ is a torus times Kₘ. Reduction identifies Hₘ/Kₘ
with the finite torus. For existence of extensions we use a different quotient:
Hₘ modulo the kernel of the original trace character. In that finite quotient
the image of Kₘ is central, so the torus factor makes the quotient abelian.

Each extension yields a nonzero smooth compact induction with a distinguished
eigenvector. Irreducibility and comparison between inductions are separate questions.
-/
namespace PadicPlancherelSL2.SLZ

/-- The integral and finite norm-one tori are abelian by their matrix model. -/
instance ellipticTorus_isMulCommutative (R : Type*) [CommRing R] :
    IsMulCommutative (ellipticTorus R) := by
  apply isMulCommutative_iff.mpr
  intro g h
  obtain ⟨a, b, hg⟩ := g.property
  obtain ⟨c, d, hh⟩ := h.property
  apply Subtype.ext
  apply Subtype.ext
  change (g.val * h.val).val = (h.val * g.val).val
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg, hh,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

namespace Ordinary

/-- Hₘ, the inverse image of the norm-one torus under reduction. -/
noncomputable def H (m : ℕ) : Subgroup (SLZ 2) :=
  (ellipticTorus (ZMod (2 ^ m))).comap (reduceMod 2 m)

theorem congruence_le_H (m : ℕ) : congruence 2 m ≤ H m :=
  Subgroup.ker_le_comap _ _

/-- For m ≥ 2 the companion trace character on Kₘ has stabilizer Hₘ.
At m = 1 the whole of K stabilizes it. -/
theorem stabilizes_iff_mem_H (m : ℕ) (hm : 2 ≤ m) (g : SLZ 2) :
    stabilizesCharacter 2 (vertexTraceCharacter 2 m m le_rfl (ellipticCompanion _)) g ↔
      g ∈ H m :=
  unramifiedVertex_stabilizer_iff m m le_rfl hm g

theorem mem_H_iff (m : ℕ) (hm : 2 ≤ m) (g : SLZ 2) :
    g ∈ H m ↔ ∃ t ∈ ellipticTorus ℤ_[2], ∃ k ∈ congruence 2 m, g = t * k :=
  (stabilizes_iff_mem_H m hm g).symm.trans
    (unramifiedVertex_stabilizer_iff_torus_mul_congruence m m le_rfl hm g)

/-- Kₘ viewed inside Hₘ. -/
noncomputable abbrev N (m : ℕ) := (congruence 2 m).subgroupOf (H m)

instance normal_N (m : ℕ) : (N m).Normal :=
  (reduceMod 2 m).normal_ker.subgroupOf (H m)

/-- Restrict reduction to Hₘ. -/
noncomputable def reduction (m : ℕ) : H m →* ellipticTorus (ZMod (2 ^ m)) :=
  (reduceMod 2 m).subgroupComap _

theorem reduction_ker (m : ℕ) : (reduction m).ker = N m := by
  ext g
  change reduction m g = 1 ↔ reduceMod 2 m g.val = 1
  exact Subtype.ext_iff

/-- The stabilizer quotient is canonically the finite norm-one torus. -/
noncomputable def quotientEquivTorus (m : ℕ) :
    H m ⧸ N m ≃* ellipticTorus (ZMod (2 ^ m)) :=
  (QuotientGroup.quotientMulEquivOfEq (reduction_ker m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (reduction m)
      ((reduceMod 2 m).subgroupComap_surjective_of_surjective _ (reduceMod_surjective 2 m)))

@[simp] theorem quotientEquivTorus_mk (m : ℕ) (g : H m) :
    quotientEquivTorus m (QuotientGroup.mk g) = reduction m g := rfl

open scoped IsMulCommutative in
instance quotient_isMulCommutative (m : ℕ) : IsMulCommutative (H m ⧸ N m) := by
  apply isMulCommutative_iff.mpr
  intro a b
  apply (quotientEquivTorus m).injective
  rw [map_mul, map_mul, mul_comm]

instance quotient_finite (m : ℕ) : Finite (H m ⧸ N m) :=
  Finite.of_equiv _ (quotientEquivTorus m).symm.toEquiv

theorem card_quotient (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (H m ⧸ N m) = 3 * 2 ^ (m - 1) :=
  (Nat.card_congr (quotientEquivTorus m).toEquiv).trans (card_ellipticTorus_two m hm)

/-- The trace character on the copy of Kₘ inside Hₘ. -/
noncomputable def ψ (m : ℕ) : N m →* ℂˣ :=
  (vertexTraceCharacter 2 m m le_rfl (ellipticCompanion _)).comp
    (Subgroup.subgroupOfEquivOfLe (congruence_le_H m)).toMonoidHom

/-- The image of the character kernel inside Hₘ. -/
noncomputable def traceKernel (m : ℕ) : Subgroup (H m) :=
  CharacterExtension.kernel (ψ m)

theorem mem_traceKernel_iff (m : ℕ) (k : N m) :
    k.val ∈ traceKernel m ↔ ψ m k = 1 :=
  CharacterExtension.mem_kernel_iff (ψ m) k

theorem deep_le_traceKernel (m : ℕ) :
    (congruence 2 (2 * m)).subgroupOf (H m) ≤ traceKernel m := by
  intro g hg
  change g.val ∈ congruence 2 (2 * m) at hg
  rw [two_mul] at hg
  let k : N m := ⟨g, congruence_antitone 2 (Nat.le_add_right m m) hg⟩
  apply (mem_traceKernel_iff m k).mpr
  exact vertexTraceCharacter_eq_one_of_mem 2 m m le_rfl (ellipticCompanion _)
    ⟨g.val, k.property⟩ hg

instance traceKernel_finiteIndex (m : ℕ) : (traceKernel m).FiniteIndex := by
  letI : ((congruence 2 (2 * m)).subgroupOf (H m)).FiniteIndex := by
    unfold congruence
    rw [← MonoidHom.ker_restrict]
    exact Subgroup.finiteIndex_ker _
  exact Subgroup.finiteIndex_of_le (deep_le_traceKernel m)

/-- Conjugation by Hₘ preserves ψ, including on its kernel. -/
theorem ψ_conj (m : ℕ) (hm : 2 ≤ m) (g : H m) (k : N m) :
    ψ m ⟨g * k.val * g⁻¹, (normal_N m).conj_mem _ k.property g⟩ = ψ m k := by
  obtain ⟨_, h⟩ := (stabilizes_iff_mem_H m hm g.val).mpr g.property
  exact h ⟨k.val.val, k.property⟩

theorem traceKernel_normal (m : ℕ) (hm : 2 ≤ m) : (traceKernel m).Normal :=
  CharacterExtension.normal (ψ m) (ψ_conj m hm)

private noncomputable abbrev torusIn (m : ℕ) := (ellipticTorus ℤ_[2]).subgroupOf (H m)

private theorem decompose (m : ℕ) (hm : 2 ≤ m) (g : H m) :
    ∃ t : torusIn m, ∃ k : N m, g = t.val * k.val := by
  obtain ⟨t, ht, k, hk, he⟩ := (mem_H_iff m hm g.val).mp g.property
  have ht' := (mem_H_iff m hm t).mpr ⟨t, ht, 1, (congruence 2 m).one_mem, (mul_one t).symm⟩
  exact ⟨⟨⟨t, ht'⟩, ht⟩, ⟨⟨k, congruence_le_H m hk⟩, hk⟩, Subtype.ext he⟩

/-- Modulo the character kernel, Kₘ is central by invariance of ψ.
The other factor of Hₘ is abelian, so the entire quotient is abelian. -/
theorem traceQuotient_isMulCommutative (m : ℕ) (hm : 2 ≤ m) :
    letI := traceKernel_normal m hm
    IsMulCommutative (H m ⧸ traceKernel m) :=
  CharacterExtension.quotient_kernel_comm (ψ m) (torusIn m) (decompose m hm) (ψ_conj m hm)

/-- All characters of Hₘ restricting to the companion trace character on Kₘ. -/
abbrev Extension (m : ℕ) := CharacterExtension.Extensions (ψ m)

/-- Descend ψ to the image of Kₘ in the finite abelian quotient and extend it there. -/
theorem extension_nonempty (m : ℕ) (hm : 2 ≤ m) : Nonempty (Extension m) := by
  letI : (CharacterExtension.kernel (ψ m)).FiniteIndex := traceKernel_finiteIndex m
  exact CharacterExtension.exists_extension (ψ m) (torusIn m) (decompose m hm) (ψ_conj m hm)

/-- Choosing an extension identifies the others with the character group of Hₘ/Kₘ. -/
noncomputable def extensionEquiv (m : ℕ) (χ : Extension m) :
    Extension m ≃ (H m ⧸ N m →* ℂˣ) :=
  CharacterExtension.equiv (ψ m) χ

/-- The exact number of extensions for the unramified companion at m ≥ 2. -/
theorem card_extension (m : ℕ) (hm : 2 ≤ m) : Nat.card (Extension m) = 3 * 2 ^ (m - 1) := by
  letI : (CharacterExtension.kernel (ψ m)).FiniteIndex := traceKernel_finiteIndex m
  exact (CharacterExtension.card_extensions (ψ m) (torusIn m) (decompose m hm) (ψ_conj m hm)).trans
    ((N m).index_eq_card.trans (card_quotient m (by omega)))

/-- Agreement on the original copy of Kₘ, expressed without subgroupOf. -/
theorem extension_apply (m : ℕ) (χ : Extension m) (k : congruence 2 m) :
    χ.val (Subgroup.inclusion (congruence_le_H m) k) =
      vertexTraceCharacter 2 m m le_rfl (ellipticCompanion _) k :=
  DFunLike.congr_fun χ.property (⟨Subgroup.inclusion (congruence_le_H m) k, k.property⟩ : N m)

theorem deep_le_H (m : ℕ) : congruence 2 (2 * m) ≤ H m :=
  (congruence_antitone 2 (show m ≤ 2 * m by omega)).trans (congruence_le_H m)

/-- Every extension is smooth with a common kernel bound K₂ₘ. -/
theorem extension_trivial_deep (m : ℕ) (χ : Extension m) (k : congruence 2 (2 * m)) :
    χ.val (Subgroup.inclusion (deep_le_H m) k) = 1 := by
  exact CharacterExtension.kernel_le (ψ m) χ (deep_le_traceKernel m
    (show Subgroup.inclusion (deep_le_H m) k ∈
      (congruence 2 (2 * m)).subgroupOf (H m) from k.property))

/-- The one-dimensional inducing data attached to an extension. -/
noncomputable def inducingData (m : ℕ) (χ : Extension m) : IndData 2 (H m) :=
  IndData.ofCharacter 2 _ χ.val (deep_le_H m) (extension_trivial_deep m χ)

/-- Smooth compact induction to SL₂(ℚ₂). -/
noncomputable def induced (m : ℕ) (χ : Extension m) : G.SmoothRep 2 :=
  compactInduction 2 (H m) (inducingData m χ)

theorem induced_nontrivial (m : ℕ) (χ : Extension m) : Nontrivial (induced m χ).V := by
  letI : Nontrivial (inducingData m χ).W := inferInstanceAs (Nontrivial ℂ)
  exact compactInduction_nontrivial 2 _ (inducingData m χ)

/-- The function supported on Hₘ with value 1 at the identity spans a
copy of the inducing character inside the restricted representation. -/
theorem induced_has_eigenvector (m : ℕ) (χ : Extension m) :
    ∃ v : (induced m χ).V, v ≠ 0 ∧ ∀ h : H m,
      (induced m χ).π (toG 2 h) v = (χ.val h : ℂ) • v := by
  let σ := inducingData m χ
  let w : σ.W := (1 : ℂ)
  refine ⟨indSingle 2 (H m) σ w, ?_, fun h => ?_⟩
  · intro hz
    have he := indSingle_injective 2 (H m) σ
      (show indSingle 2 (H m) σ w = indSingle 2 (H m) σ 0 from hz.trans (map_zero _).symm)
    exact one_ne_zero (α := ℂ) he
  · change (compactInduction 2 (H m) σ).π (toG 2 h) (indSingle 2 (H m) σ w) =
      (χ.val h : ℂ) • indSingle 2 (H m) σ w
    rw [compactInduction_indSingle, ← map_smul]
    rfl

end Ordinary

end PadicPlancherelSL2.SLZ
