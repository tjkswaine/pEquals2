/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.HarmonicAnalysis.HeckeAction
import PadicPlancherelSL2.Algebra.CharacterIndependence

/-!
# Character separation at a fixed congruence level

The corner cut out by the averaging idempotent acts unitally on fixed vectors.
Its character is the restriction of the distribution character, so abstract character
separation applies whenever the two fixed spaces are simple over the corner.
-/

noncomputable section

namespace PadicPlancherelSL2.G

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- Test functions fixed by convolution with the level unit on both sides. -/
def levelCorner : Submodule ℂ (HeckeAlgebra p) :=
  (convolution p (levelUnit p n)).eqLocus LinearMap.id ⊓
    ((convolution p).flip (levelUnit p n)).eqLocus LinearMap.id

theorem mem_levelCorner_iff (f : HeckeAlgebra p) :
    f ∈ levelCorner p n ↔ conv p (levelUnit p n) (conv p f (levelUnit p n)) = f := by
  change (conv p (levelUnit p n) f = f ∧ conv p f (levelUnit p n) = f) ↔ _
  constructor
  · rintro ⟨hl, hr⟩
    rw [hr, hl]
  · intro h
    have he := (levelUnit_compat p (le_refl n)).1
    constructor
    · nth_rw 1 [← h]
      rw [← heckeAlgebra_assoc, he, h]
    · nth_rw 1 [← h]
      rw [heckeAlgebra_assoc, heckeAlgebra_assoc, he, h]

/-- The unital Hecke algebra at level `n`. -/
abbrev Hn := ↥(levelCorner p n)

namespace Hn

theorem unit_conv (a : Hn p n) : conv p (levelUnit p n) a.val = a.val :=
  a.property.1

theorem conv_unit (a : Hn p n) : conv p a.val (levelUnit p n) = a.val :=
  a.property.2

instance : One (Hn p n) :=
  ⟨⟨levelUnit p n, levelUnit_compat p (le_refl n)⟩⟩

instance : Mul (Hn p n) where
  mul a b := ⟨conv p a.val b.val, by
    change conv p (levelUnit p n) (conv p a.val b.val) = conv p a.val b.val ∧
      conv p (conv p a.val b.val) (levelUnit p n) = conv p a.val b.val
    constructor
    · rw [← heckeAlgebra_assoc, unit_conv]
    · rw [heckeAlgebra_assoc, conv_unit]⟩

instance : Ring (Hn p n) where
  one_mul a := Subtype.ext (unit_conv p n a)
  mul_one a := Subtype.ext (conv_unit p n a)
  mul_assoc a b c := Subtype.ext (heckeAlgebra_assoc p a.val b.val c.val)
  left_distrib a b c := Subtype.ext (map_add (convolution p a.val) b.val c.val)
  right_distrib a b c := Subtype.ext (map_add ((convolution p).flip c.val) a.val b.val)
  zero_mul a := Subtype.ext (map_zero ((convolution p).flip a.val))
  mul_zero a := Subtype.ext (map_zero (convolution p a.val))

instance : Algebra ℂ (Hn p n) :=
  Algebra.ofModule
    (fun z a b => Subtype.ext (map_smul ((convolution p).flip b.val) z a.val))
    (fun z a b => Subtype.ext (map_smul (convolution p a.val) z b.val))

@[simp] theorem coe_one : ((1 : Hn p n) : HeckeAlgebra p) = levelUnit p n := rfl

@[simp] theorem coe_mul (a b : Hn p n) :
    ((a * b : Hn p n) : HeckeAlgebra p) = conv p a.val b.val := rfl

end Hn

namespace SmoothRep

variable (ρ : SmoothRep p)

/-- Left multiplication by the averaging idempotent factors every corner operator
through the fixed space. -/
theorem actsAt_Hn (a : Hn p n) : ActsAt p ρ a.val n := by
  intro v
  rw [← heckeAction_levelUnit_range]
  exact ⟨heckeAction p ρ a.val v, by
    rw [← Module.End.mul_apply, ← heckeAction_conv, Hn.unit_conv]⟩

instance : Module (Hn p n) (fixedSubmodule p ρ n) where
  smul a v := fixedAction p ρ a.val n (actsAt_Hn p n ρ a) v
  one_smul v := Subtype.ext (heckeAction_levelUnit_fixed p ρ n v.val v.property)
  mul_smul a b v := Subtype.ext (LinearMap.congr_fun (heckeAction_conv p ρ a.val b.val) v.val)
  smul_zero a := map_zero (fixedAction p ρ a.val n (actsAt_Hn p n ρ a))
  smul_add a := map_add (fixedAction p ρ a.val n (actsAt_Hn p n ρ a))
  add_smul a b v := Subtype.ext (LinearMap.congr_fun (map_add (heckeAction p ρ) a.val b.val) v.val)
  zero_smul v := Subtype.ext (LinearMap.congr_fun (map_zero (heckeAction p ρ)) v.val)

instance : IsScalarTower ℂ (Hn p n) (fixedSubmodule p ρ n) where
  smul_assoc z a v :=
    Subtype.ext (LinearMap.congr_fun (map_smul (heckeAction p ρ) z a.val) v.val)

theorem lsmul_eq_fixedAction (a : Hn p n) :
    Algebra.lsmul ℂ ℂ (fixedSubmodule p ρ n) a =
      fixedAction p ρ a.val n (actsAt_Hn p n ρ a) :=
  LinearMap.ext fun _ => rfl

/-- The character of the corner module is the distribution character on the corner. -/
theorem trace_lsmul_eq_distributionCharacter (ha : Admissible p ρ) (a : Hn p n) :
    LinearMap.trace ℂ _ (Algebra.lsmul ℂ ℂ (fixedSubmodule p ρ n) a) =
      distributionCharacter p ρ ha (a : HeckeAlgebra p) := by
  rw [lsmul_eq_fixedAction]
  exact (distributionCharacter_eq p ρ ha a.val n (actsAt_Hn p n ρ a)).symm

variable (σ : SmoothRep p)

/-- Equal distribution characters give isomorphic fixed spaces at any level
where both spaces are simple modules for the level algebra. -/
theorem nonempty_fixedLinearEquiv_of_distributionCharacter_eq
    (ha : Admissible p ρ) (hb : Admissible p σ)
    [IsSimpleModule (Hn p n) (fixedSubmodule p ρ n)]
    [IsSimpleModule (Hn p n) (fixedSubmodule p σ n)]
    (h : distributionCharacter p ρ ha = distributionCharacter p σ hb) :
    Nonempty (fixedSubmodule p ρ n ≃ₗ[Hn p n] fixedSubmodule p σ n) := by
  letI := ha n
  letI := hb n
  apply CharacterIndependence.nonempty_linearEquiv_of_trace_eq ℂ
  intro a
  rw [trace_lsmul_eq_distributionCharacter p n ρ ha,
    trace_lsmul_eq_distributionCharacter p n σ hb, h]

end SmoothRep

end PadicPlancherelSL2.G
