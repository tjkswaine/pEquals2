/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.CompanionAdmissibility

/-!
# Congruence fixed vectors for the dyadic companion

The vector supported on Hₘ is fixed at level 2m and at all deeper
levels, since the extended character is trivial on K₂ₘ.
-/

namespace PadicPlancherelSL2.SLZ.Ordinary

theorem induced_fixed_nonzero (m : ℕ) (χ : Extension m) (n : ℕ) (hn : 2 * m ≤ n) :
    ∃ v : (induced m χ).V, v ≠ 0 ∧ v ∈ G.SmoothRep.fixedSubmodule 2 (induced m χ) n := by
  obtain ⟨v, hv, hact⟩ := induced_has_eigenvector m χ
  refine ⟨v, hv, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  let a : congruence 2 (2 * m) := ⟨k, congruence_antitone 2 hn hk⟩
  have h := hact (Subgroup.inclusion (deep_le_H m) a)
  rw [extension_trivial_deep m χ, Units.val_one, one_smul] at h
  exact h

theorem induced_fixed_finrank_pos (m : ℕ) (hm : 1 ≤ m) (χ : Extension m)
    (n : ℕ) (hn : 2 * m ≤ n) :
    0 < Module.finrank ℂ (G.SmoothRep.fixedSubmodule 2 (induced m χ) n) := by
  obtain ⟨v, hv, hfix⟩ := induced_fixed_nonzero m χ n hn
  let W := G.SmoothRep.fixedSubmodule 2 (induced m χ) n
  letI : Nontrivial W := ⟨⟨⟨v, hfix⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  letI : FiniteDimensional ℂ W := induced_admissible m hm χ n
  exact Module.finrank_pos

end PadicPlancherelSL2.SLZ.Ordinary
