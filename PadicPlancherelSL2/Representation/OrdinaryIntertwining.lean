/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Intertwining
import PadicPlancherelSL2.Representation.CharacterExtensions

/-!
# Intertwining for the unramified companion

The finite stabilizer theorem handles all integral intertwiners. It remains
to test the original character on Kₘ against elements outside K. A single
such exclusion works for all extensions at the same level.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

/-- The companion character before extension. -/
noncomputable abbrev baseChar (m : ℕ) : congruence 2 m →* ℂˣ :=
  vertexTraceCharacter 2 m m le_rfl (ellipticCompanion _)

/-- The inducing character with its level of smoothness. -/
noncomputable def datum (m : ℕ) (χ : Extension m) : SmoothCharacter 2 where
  J := H m
  χ := χ.val
  level := 2 * m
  le := deep_le_H m
  trivial := extension_trivial_deep m χ

/-- An intertwiner of two extensions intertwines their common restriction. -/
theorem intertwines_base {m : ℕ} {χ θ : Extension m} {g : G 2}
    (hg : Intertwines χ.val θ.val g) : Intertwines (baseChar m) (baseChar m) g := by
  intro a b hab
  exact (extension_apply m χ a).symm.trans
    ((hg (Subgroup.inclusion (congruence_le_H m) a)
      (Subgroup.inclusion (congruence_le_H m) b) hab).trans (extension_apply m θ b))

/-- Inside K the intertwining condition for the base character is exactly
membership in the previously computed stabilizer. -/
theorem integral_intertwines_iff {m : ℕ} (hm : 2 ≤ m) (g : SLZ 2) :
    Intertwines (baseChar m) (baseChar m) (toG 2 g) ↔ g ∈ H m := by
  rw [← stabilizes_iff_mem_H m hm]
  letI : (congruence 2 m).Normal := (reduceMod 2 m).normal_ker
  constructor
  · intro h
    refine ⟨by rw [Subgroup.normalizer_eq_top]; trivial, fun k => ?_⟩
    apply h
    change toG 2 (g * k.val * g⁻¹) * toG 2 g = toG 2 g * toG 2 k.val
    rw [← map_mul, inv_mul_cancel_right, map_mul]
  · rintro ⟨hn, h⟩ a b hab
    have he : a.val * g = g * b.val :=
      toG_injective 2 (by rw [map_mul, map_mul]; exact hab)
    have ha : a = ⟨g * b.val * g⁻¹, (Subgroup.mem_normalizer_iff.mp hn _).mp b.property⟩ :=
      Subtype.ext (by change a.val = g * b.val * g⁻¹; rw [← he, mul_inv_cancel_right])
    rw [ha]
    exact h b

/-- The remaining double-coset condition involves only the original trace character. -/
def NoOuterIntertwining (m : ℕ) : Prop :=
  ∀ g : G 2, Intertwines (baseChar m) (baseChar m) g → g ∈ (toG 2).range

theorem intertwiner_mem {m : ℕ} (hm : 2 ≤ m) (hout : NoOuterIntertwining m)
    {χ θ : Extension m} {g : G 2} (hg : Intertwines χ.val θ.val g) :
    g ∈ (H m).map (toG 2) := by
  have h := intertwines_base hg
  obtain ⟨x, rfl⟩ := hout _ h
  exact ⟨x, (integral_intertwines_iff hm x).mp h, rfl⟩

theorem induced_irreducible_of_noOuter {m : ℕ} (hm : 2 ≤ m)
    (hout : NoOuterIntertwining m) (χ : Extension m) :
    Representation.IsIrreducible (induced m χ).π :=
  (datum m χ).irreducible fun _ h => intertwiner_mem hm hout (χ := χ) (θ := χ) h

/-- Distinct extensions give inequivalent representations if there is no
intertwining of the original character outside K. -/
theorem extension_eq_of_equiv {m : ℕ} (hm : 2 ≤ m) (hout : NoOuterIntertwining m)
    {χ θ : Extension m} (e : (induced m χ).π.Equiv (induced m θ).π) : χ = θ := by
  obtain ⟨g, hg⟩ := (datum m θ).exists_intertwiner_of_equiv (E := datum m χ) e
  change Intertwines θ.val χ.val g at hg
  obtain ⟨x, hx, rfl⟩ := intertwiner_mem hm hout hg
  let t : H m := ⟨x, hx⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  have he := hg (t * a * t⁻¹) a (by
    change toG 2 (x * a.val * x⁻¹) * toG 2 x = toG 2 x * toG 2 a.val
    rw [← map_mul, inv_mul_cancel_right, map_mul])
  rw [map_mul, map_mul, map_inv, mul_comm (θ.val t), mul_inv_cancel_right] at he
  exact he.symm

end PadicPlancherelSL2.SLZ.Ordinary
