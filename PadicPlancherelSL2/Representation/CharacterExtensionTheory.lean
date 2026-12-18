/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extending invariant characters across an abelian factor

Suppose G = TN, with T abelian and N normal. An invariant complex character
of N whose kernel has finite index in G extends to G. All such extensions
are obtained from one by twisting by a character of G/N.
-/

namespace PadicPlancherelSL2.CharacterExtension

variable {G : Type*} [Group G] {N : Subgroup G} (ψ : N →* ℂˣ)

/-- The kernel viewed in the ambient group. -/
def kernel : Subgroup G := ψ.ker.map N.subtype

theorem mem_kernel_iff (k : N) : k.val ∈ kernel ψ ↔ ψ k = 1 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = k from Subtype.ext he) ▸ (show ψ y = 1 from hy)
  · exact fun hk => ⟨k, hk, rfl⟩

/-- Extensions with the prescribed restriction. -/
abbrev Extensions := {χ : G →* ℂˣ // χ.restrict N = ψ}

/-- The initial kernel bound is valid for every extension. -/
theorem kernel_le (χ : Extensions ψ) : kernel ψ ≤ χ.val.ker := by
  rintro _ ⟨y, hy, rfl⟩
  exact (DFunLike.congr_fun χ.property y).trans hy

/-- Twisting by characters of the quotient parametrizes all extensions. -/
noncomputable def equiv [N.Normal] (χ : Extensions ψ) :
    Extensions ψ ≃ (G ⧸ N →* ℂˣ) := by
  let r := MonoidHom.restrictHom N ℂˣ
  change {θ : G →* ℂˣ // r θ = ψ} ≃ _
  have hχ : ψ = r χ.val := χ.property.symm
  rw [hχ]
  exact (r.fiberEquivKer χ.val).trans (MonoidHom.restrictHomKerEquiv ℂˣ N).toEquiv

variable [N.Normal]

/-- Invariance under the ambient group. -/
def Invariant : Prop :=
  ∀ (g : G) (k : N), ψ ⟨g * k.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.property g⟩ =
    ψ k

theorem normal (hinv : Invariant ψ) : (kernel ψ).Normal := by
  constructor
  rintro _ ⟨k, hk, rfl⟩ g
  exact ⟨⟨g * k.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.property g⟩,
    (hinv g k).trans hk, rfl⟩

variable (T : Subgroup G) [IsMulCommutative T]
  (hprod : ∀ g : G, ∃ t : T, ∃ k : N, g = t.val * k.val)

omit [N.Normal] in
include hprod in
private theorem commute_image {Q : Type*} [Group Q] (q : G →* Q)
    (hc : ∀ (g : G) (k : N), Commute (q g) (q k.val)) (g h : G) :
    Commute (q g) (q h) := by
  obtain ⟨t, k, rfl⟩ := hprod g
  obtain ⟨u, l, rfl⟩ := hprod h
  have htu : Commute t.val u.val := setLike_mul_comm t.property u.property
  rw [map_mul, map_mul]
  exact ((htu.map q).mul_right (hc _ l)).mul_left
    ((hc _ k).symm.mul_right (hc _ l))

include hprod in
theorem quotient_comm : IsMulCommutative (G ⧸ N) := by
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N b
  apply commute_image T hprod (QuotientGroup.mk' N) _ g h
  intro x k
  have hk : QuotientGroup.mk' N k.val = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
  rw [hk]
  exact Commute.one_right _

include hprod in
/-- Invariance makes the image of N central modulo the kernel. -/
theorem quotient_kernel_comm (hinv : Invariant ψ) :
    letI := normal ψ hinv
    IsMulCommutative (G ⧸ kernel ψ) := by
  letI := normal ψ hinv
  let q := QuotientGroup.mk' (kernel ψ)
  apply isMulCommutative_iff.mpr
  intro a b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kernel ψ) a
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (kernel ψ) b
  apply commute_image T hprod q _ g h
  intro x k
  let y : N := ⟨x * k.val * x⁻¹, Subgroup.Normal.conj_mem inferInstance _ k.property x⟩
  have hy : q y.val = q k.val := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply (mem_kernel_iff ψ (y / k)).mpr
    rw [map_div, div_eq_one]
    exact hinv x k
  have he : x * k.val = y.val * x := by simp [y, mul_assoc]
  change q x * q k.val = q k.val * q x
  rw [← map_mul, he, map_mul, hy]

open scoped IsMulCommutative

include hprod in
theorem exists_extension [(kernel ψ).FiniteIndex] (hinv : Invariant ψ) :
    Nonempty (Extensions ψ) := by
  letI := normal ψ hinv
  letI := quotient_kernel_comm ψ T hprod hinv
  let q := QuotientGroup.mk' (kernel ψ)
  let f := q.restrict N
  have hk : f.rangeRestrict.ker ≤ ψ.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro k h
    exact (mem_kernel_iff ψ k).mp ((QuotientGroup.eq_one_iff k.val).mp h)
  let χ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨ψ, hk⟩
  obtain ⟨θ, hθ⟩ := MonoidHom.restrict_surjective ℂ f.range χ
  refine ⟨θ.comp q, MonoidHom.ext fun k => ?_⟩
  have h : θ (f k) = χ (f.rangeRestrict k) := DFunLike.congr_fun hθ (f.rangeRestrict k)
  have hχ : χ (f.rangeRestrict k) = ψ k := by simp [χ]
  exact h.trans hχ

include hprod in
theorem card_extensions [(kernel ψ).FiniteIndex] (hinv : Invariant ψ) :
    Nat.card (Extensions ψ) = N.index := by
  letI : N.FiniteIndex := Subgroup.finiteIndex_of_le (H := kernel ψ)
    (Subgroup.map_subtype_le ψ.ker)
  letI := quotient_comm T hprod
  obtain ⟨χ⟩ := exists_extension ψ T hprod hinv
  rw [Nat.card_congr (equiv ψ χ), CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Subgroup.index_eq_card]

end PadicPlancherelSL2.CharacterExtension
