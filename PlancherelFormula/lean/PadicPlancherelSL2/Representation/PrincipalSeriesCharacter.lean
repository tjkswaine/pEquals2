/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.PrincipalSeries
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction

/-!
# Principal-series character: the level-unit / dimension slice (a fragment of G3)

The full principal-series character formula (the value of `Θ_{I(χ)}` on regular semisimple elements,
the Weyl-denominator / induced-character formula) is irreducibly the hard analysis and has no
formalizable kernel here.  What *is* provable is the **level-unit / fixed-dimension slice**:

* `principalSeries_finrank_fixed_le`: by Iwasawa `G = B·K`, the `K_n`-fixed space of `I(χ)` injects
  (evaluation on `K/K_n`) into functions on `K/K_n`, so `dim V^{K_n} ≤ [K:K_n]`;
* `principalSeries_character_levelUnit`: the distribution character on the level idempotent `e_n` is
  that fixed dimension, hence `Θ_{I(χ)}(e_n) = dim V^{K_n} ≤ [K:K_n]`.

This is the dimension/level-unit fragment only; the character as a function is not addressed.
-/

namespace PadicPlancherelSL2.G

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation of a `K_n`-fixed vector of `I(χ)` on representatives of the finite quotient `K/K_n`.
This is the injection underlying admissibility (`principalSeries_admissible`). -/
noncomputable def psFixedEval (χ : UnitaryChar p) (n : ℕ) :
    SmoothRep.fixedSubmodule p (principalSeries p χ) n →ₗ[ℂ]
      ((SLZ p ⧸ SLZ.congruence p n) → ℂ) where
  toFun f q := (f.val : principalSeriesSpace p χ).val (SLZ.toG p q.out)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem psFixedEval_injective (χ : UnitaryChar p) (n : ℕ) :
    Function.Injective (psFixedEval χ n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let v : principalSeriesSpace p χ := f.val
  have hK (k : SLZ p) : v.val (SLZ.toG p k) = 0 := by
    have hz : v.val (SLZ.toG p (k : SLZ p ⧸ SLZ.congruence p n).out) = 0 := congrFun hf k
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (SLZ.congruence p n) k
    have hfix : (principalSeries p χ).π (SLZ.toG p u.val) v = v :=
      f.property _ ⟨u.val, u.property, rfl⟩
    rwa [hu, map_mul, ← principalSeries_apply, hfix] at hz
  apply Subtype.ext
  change v = 0
  apply Subtype.ext
  funext x
  change v.val x = 0
  obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa p x
  have he := ((mem_principalSeriesSpace_iff p χ v.val).mp v.property).2
  rw [he ⟨b, hb⟩, hK, mul_zero]

/-- **Iwasawa dimension bound.**  `dim V^{K_n}` of `I(χ)` is at most `[K:K_n] = |K/K_n|`. -/
theorem principalSeries_finrank_fixed_le (χ : UnitaryChar p) (n : ℕ) :
    Module.finrank ℂ (SmoothRep.fixedSubmodule p (principalSeries p χ) n) ≤
      Nat.card (SLZ p ⧸ SLZ.congruence p n) := by
  haveI : (SLZ.congruence p n).FiniteIndex := Subgroup.finiteIndex_ker (SLZ.reduceMod p n)
  haveI : Finite (SLZ p ⧸ SLZ.congruence p n) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (SLZ p ⧸ SLZ.congruence p n) := Fintype.ofFinite _
  calc Module.finrank ℂ (SmoothRep.fixedSubmodule p (principalSeries p χ) n)
      ≤ Module.finrank ℂ ((SLZ p ⧸ SLZ.congruence p n) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective (psFixedEval_injective χ n)
    _ = Nat.card (SLZ p ⧸ SLZ.congruence p n) := by
        rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **The principal-series character on the level idempotent** equals the `K_n`-fixed dimension. -/
theorem principalSeries_character_levelUnit (χ : UnitaryChar p) (n : ℕ) :
    SmoothRep.distributionCharacter p (principalSeries p χ) (principalSeries_admissible p χ)
      (levelUnit p n) =
      (Module.finrank ℂ (SmoothRep.fixedSubmodule p (principalSeries p χ) n) : ℂ) :=
  SmoothRep.distributionCharacter_levelUnit p (principalSeries p χ)
    (principalSeries_admissible p χ) n

end PadicPlancherelSL2.G
