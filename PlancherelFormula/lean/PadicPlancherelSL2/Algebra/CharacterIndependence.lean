import Mathlib

/-!
# Separation of simple modules by their characters

Schur's lemma puts the projection onto the first summand of `M × N` in the bicommutant.
Jacobson density then realizes this projection by a single element of the algebra.
-/

namespace PadicPlancherelSL2.CharacterIndependence

open Module (End)

variable {A : Type*} [Ring A]
variable {M : Type*} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
variable {N : Type*} [AddCommGroup N] [Module A N] [IsSimpleModule A N]

private theorem hom_eq_zero (h : ¬ Nonempty (M ≃ₗ[A] N)) (f : M →ₗ[A] N) : f = 0 :=
  f.bijective_or_eq_zero.resolve_left fun hf ↦ h ⟨LinearEquiv.ofBijective f hf⟩

/-- Every endomorphism is block diagonal, so it commutes with the first projection. -/
private def fstProjection (h : ¬ Nonempty (M ≃ₗ[A] N)) : End (End A (M × N)) (M × N) where
  toFun x := (x.1, 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' f x := by
    obtain ⟨m, n⟩ := x
    have h' : ¬ Nonempty (N ≃ₗ[A] M) := fun ⟨e⟩ ↦ h ⟨e.symm⟩
    have h₁ : (f (0, n)).1 = 0 :=
      LinearMap.congr_fun (hom_eq_zero h'
        ((LinearMap.fst A M N).comp (f.comp (LinearMap.inr A M N)))) n
    have h₂ : (f (m, 0)).2 = 0 :=
      LinearMap.congr_fun (hom_eq_zero h
        ((LinearMap.snd A M N).comp (f.comp (LinearMap.inl A M N)))) m
    change ((f (m, n)).1, (0 : N)) = f (m, 0)
    refine Prod.ext ?_ h₂.symm
    have hsum : f (m, n) = f (m, 0) + f (0, n) := by
      rw [← map_add]
      simp
    simp only [hsum, Prod.fst_add, h₁, add_zero]

variable (k : Type*) [Field k] [Algebra k A]
variable [Module k M] [IsScalarTower k A M] [Module.Finite k M]
variable [Module k N] [IsScalarTower k A N] [Module.Finite k N]

/-- A single algebra element acts as the identity on `M` and as zero on `N`. -/
theorem exists_smul_eq_id_zero (h : ¬ Nonempty (M ≃ₗ[A] N)) :
    ∃ a : A, Algebra.lsmul k k M a = LinearMap.id ∧ Algebra.lsmul k k N a = 0 := by
  haveI : IsSemisimpleModule A (M × N) := by
    rw [← Submodule.topEquiv.isSemisimpleModule_iff, ← LinearMap.sup_range_inl_inr]
    exact .sup (.range _) (.range _)
  haveI : Module.Finite (End A (M × N)) (M × N) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (fstProjection h)
  exact ⟨a, LinearMap.ext fun m ↦ congrArg Prod.fst (LinearMap.congr_fun ha (m, 0)),
    LinearMap.ext fun n ↦ congrArg Prod.snd (LinearMap.congr_fun ha (0, n))⟩

variable [CharZero k]

/-- Nonisomorphic finite-dimensional simple modules in characteristic zero have distinct
characters. -/
theorem exists_trace_ne (h : ¬ Nonempty (M ≃ₗ[A] N)) :
    ∃ a : A, LinearMap.trace k M (Algebra.lsmul k k M a) ≠
      LinearMap.trace k N (Algebra.lsmul k k N a) := by
  obtain ⟨a, hM, hN⟩ := exists_smul_eq_id_zero k h
  refine ⟨a, ?_⟩
  rw [hM, hN, LinearMap.trace_id, map_zero]
  haveI := IsSimpleModule.nontrivial A M
  exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

/-- Equality of characters implies isomorphism of simple modules. -/
theorem nonempty_linearEquiv_of_trace_eq
    (h : ∀ a : A, LinearMap.trace k M (Algebra.lsmul k k M a) =
      LinearMap.trace k N (Algebra.lsmul k k N a)) :
    Nonempty (M ≃ₗ[A] N) := by
  by_contra hne
  obtain ⟨a, ha⟩ := exists_trace_ne k hne
  exact ha (h a)

end PadicPlancherelSL2.CharacterIndependence
