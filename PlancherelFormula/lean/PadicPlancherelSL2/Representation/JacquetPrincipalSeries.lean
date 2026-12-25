/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.Jacquet
import PadicPlancherelSL2.Representation.PrincipalSeriesIntertwining

/-!
# The principal series is not supercuspidal

One elementary, self-contained instance of the Jacquet-module dichotomy (dissertation
Theorem 2.1.1.1): the unramified principal series has **nonzero Jacquet module**, i.e. it is not
supercuspidal.  The witness is the `N`-invariant evaluation functional `ev(f) = f(1)`:

* `ev` is `N`-invariant because the inducing character `χ·δ_B^{1/2}` is trivial on the unipotent
  radical `N` (both `χ` and the modular character are trivial there), so `ev` vanishes on the
  augmentation submodule `V(N) = jacquetSubmodule`;
* `ev` is nonzero — it takes the value `1` on the spherical vector.

Hence `V(N) ⊆ ker ev ⊊ V`, so `V(N) ≠ ⊤` and the representation is not supercuspidal.  This
confirms that the continuous (principal-series) family lands on the non-supercuspidal side of the
dichotomy, consistent with it being the continuous spectrum.
-/

namespace PadicPlancherelSL2.G

open PrincipalSeries

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation at the identity, `f ↦ f(1)`, as a linear functional on the principal series. -/
noncomputable def evalOneFunctional (χ : UnitaryChar p) : (principalSeries p χ).V →ₗ[ℂ] ℂ where
  toFun f := (f : principalSeriesSpace p χ).val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inducing character is trivial on the unipotent radical `N`. -/
theorem inducingChar_of_mem_N (χ : UnitaryChar p) (n : N p) :
    inducingChar p χ ⟨(n : G p), N_le_B p n.2⟩ = 1 := by
  have hb : borelUnit p ⟨(n : G p), N_le_B p n.2⟩ = 1 :=
    Units.ext ((mem_N_iff p _).mp n.2).2.1
  simp [inducingChar, sqrt_modularCharacter, hb]

/-- Evaluation at `1` is `N`-invariant: `ev (π(n) f) = ev f` for `n ∈ N`. -/
theorem evalOneFunctional_apply_N (χ : UnitaryChar p) (n : N p)
    (f : (principalSeries p χ).V) :
    evalOneFunctional χ ((principalSeries p χ).π (n : G p) f) = evalOneFunctional χ f := by
  change (f.val) ((1 : G p) * (n : G p)) = f.val 1
  rw [one_mul]
  have htrans := ((mem_principalSeriesSpace_iff p χ f.val).mp f.property).2
    ⟨(n : G p), N_le_B p n.2⟩ 1
  rw [mul_one, inducingChar_of_mem_N, one_mul] at htrans
  exact htrans

/-- **The unramified principal series is not supercuspidal.**  Its Jacquet module is nonzero:
the `N`-invariant functional `ev(f) = f(1)` is nonzero (value `1` on the spherical vector) yet
vanishes on `V(N)`, so `V(N) ≠ ⊤`. -/
theorem not_isSupercuspidal_principalSeries {χ : UnitaryChar p} (hχ : IsUnramified χ) :
    ¬ IsSupercuspidal (principalSeries p χ) := by
  intro hcusp
  have hvanish : ∀ x ∈ jacquetSubmodule (principalSeries p χ), evalOneFunctional χ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, v, rfl⟩ := hx
      rw [map_sub, evalOneFunctional_apply_N, sub_self]
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
    | smul c x _ ih => rw [map_smul, ih, smul_zero]
  have h0 : evalOneFunctional χ (sphericalVector hχ) = 0 :=
    hvanish _ (Submodule.eq_top_iff'.mp hcusp (sphericalVector hχ))
  have h1 : evalOneFunctional χ (sphericalVector hχ) = 1 := by
    show (sphericalVector hχ).val 1 = 1
    exact sphericalVector_on_K hχ 1 (K p).one_mem
  rw [h1] at h0
  exact one_ne_zero h0

end PadicPlancherelSL2.G
