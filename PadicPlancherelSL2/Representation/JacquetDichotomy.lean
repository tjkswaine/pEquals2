/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Representation.JacquetPrincipalSeries

/-!
# Frobenius reciprocity and the character in the Jacquet dichotomy

The Jacquet module here is unnormalised. Thus the character on its quotient must
include the modular factor when the target is normalised induction.

We prove reciprocity for every Borel character trivial on N. For irreducible
admissible representations of this G, we prove finite dimensionality of the
Jacquet module by averaging at a positive congruence level. A common eigenvector
in the dual then gives a smooth character quotient whenever the module is nonzero.
This yields `not_isSupercuspidal_iff_borelEmbedding` with unrestricted characters.

The restriction to unitary parameters in `JacquetDichotomy` is substantive.
We give its conditional reduction to `UnitaryJacquetQuotients`, then refute both
statements using the trivial representation. No general classification of the
tempered dual is asserted here.
-/

namespace PadicPlancherelSL2.G

open Representation

variable {p : ℕ} [Fact p.Prime] (ρ : SmoothRep p)

theorem jacquetMap_surjective : Function.Surjective (jacquetMap ρ) :=
  (jacquetSubmodule ρ).mkQ_surjective

theorem jacquetMap_apply_N (n : N p) (v : ρ.V) :
    jacquetMap ρ (ρ.π n.val v) = jacquetMap ρ v := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨n, v, rfl⟩)

/-- The diagonal torus acts on the unnormalised coinvariants. -/
noncomputable def jacquetTorus : Representation ℂ (T p) (jacquetModule ρ) where
  toFun t := (jacquetSubmodule ρ).mapQ (jacquetSubmodule ρ) (ρ.π t.val)
    (fun _ hx => jacquetSubmodule_apply_mem ρ ⟨_, T_le_B p t.property⟩ hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
    change jacquetMap ρ (ρ.π 1 v) = jacquetMap ρ v
    rw [map_one, Module.End.one_apply]
  map_mul' t u := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
    change jacquetMap ρ (ρ.π (t.val * u.val) v) = jacquetMap ρ (ρ.π t.val (ρ.π u.val v))
    rw [map_mul, Module.End.mul_apply]

theorem jacquetTorus_apply (t : T p) (v : ρ.V) :
    jacquetTorus ρ t (jacquetMap ρ v) = jacquetMap ρ (ρ.π t.val v) := rfl

/-- The space of T-maps from the Jacquet module to the character τ. -/
def jacquetHom (τ : T p →* ℂ) : Submodule ℂ (Module.Dual ℂ (jacquetModule ρ)) where
  carrier := {L | ∀ t x, L (jacquetTorus ρ t x) = τ t * L x}
  zero_mem' := by intro t x; simp
  add_mem' := by intro f g hf hg t x; simp only [LinearMap.add_apply, hf t x, hg t x, mul_add]
  smul_mem' := by
    intro c f hf t x
    simp only [LinearMap.smul_apply, smul_eq_mul, hf t x, mul_left_comm c]

variable (μ : B p →* ℂ)

/-- The restriction of a Borel character to the diagonal torus. -/
noncomputable def restrictTorus : T p →* ℂ := μ.comp (Subgroup.inclusion (T_le_B p))

/-- Triviality on N is exactly the condition needed for descent to coinvariants. -/
def TrivialOnN : Prop := ∀ n : N p, μ ⟨n.val, N_le_B p n.property⟩ = 1

/-- Pull back evaluation at the identity. -/
noncomputable def borelFunctional (A : ρ.π.IntertwiningMap (borelInduction p μ).π) :
    Module.Dual ℂ ρ.V where
  toFun v := (A v).val 1
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem borelFunctional_translate (A : ρ.π.IntertwiningMap (borelInduction p μ).π)
    (g : G p) (v : ρ.V) : borelFunctional ρ μ A (ρ.π g v) = (A v).val g := by
  change (A (ρ.π g v)).val 1 = _
  rw [A.isIntertwining]
  change (A v).val (1 * g) = _
  rw [one_mul]

theorem borelFunctional_apply_B (A : ρ.π.IntertwiningMap (borelInduction p μ).π)
    (b : B p) (v : ρ.V) :
    borelFunctional ρ μ A (ρ.π b.val v) = μ b * borelFunctional ρ μ A v := by
  rw [borelFunctional_translate]
  simpa only [mul_one] using! (A v).property.2 b 1

/-- The evaluation functional kills every N-difference, hence descends. -/
noncomputable def toJacquetHom (hμ : TrivialOnN μ)
    (A : ρ.π.IntertwiningMap (borelInduction p μ).π) : jacquetHom ρ (restrictTorus μ) := by
  have hk : jacquetSubmodule ρ ≤ LinearMap.ker (borelFunctional ρ μ A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, v, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, borelFunctional_apply_B ρ μ A ⟨_, N_le_B p n.2⟩,
      hμ n, one_mul, sub_self]
  refine ⟨(jacquetSubmodule ρ).liftQ _ hk, ?_⟩
  intro t x
  obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
  exact borelFunctional_apply_B ρ μ A ⟨_, T_le_B p t.2⟩ v

theorem jacquetHom_apply_B (hμ : TrivialOnN μ) (L : jacquetHom ρ (restrictTorus μ))
    (b : B p) (v : ρ.V) :
    L.val (jacquetMap ρ (ρ.π b.val v)) = μ b * L.val (jacquetMap ρ v) := by
  obtain ⟨t, ht, n, hn, he⟩ := (mem_B_iff_mul p b.val).mp b.property
  have hb : b = (⟨t, T_le_B p ht⟩ : B p) * ⟨n, N_le_B p hn⟩ := Subtype.ext he
  rw [he, map_mul, Module.End.mul_apply, ← jacquetTorus_apply ρ ⟨t, ht⟩,
    jacquetMap_apply_N ρ ⟨n, hn⟩, L.property, hb, map_mul, hμ ⟨n, hn⟩, mul_one]
  rfl

/-- A smooth vector has a locally constant orbit map, even after applying an
arbitrary algebraic functional. -/
theorem locallyConstant_orbit (f : Module.Dual ℂ ρ.V) (v : ρ.V) :
    IsLocallyConstant fun g => f (ρ.π g v) :=
  (SmoothRep.orbit_locallyConstant p ρ v).comp f

/-- The inverse construction sends v to the function g ↦ L([π(g)v]). -/
noncomputable def ofJacquetHom (hμ : TrivialOnN μ) (L : jacquetHom ρ (restrictTorus μ)) :
    ρ.π.IntertwiningMap (borelInduction p μ).π where
  toFun v := ⟨fun g => L.val (jacquetMap ρ (ρ.π g v)),
    locallyConstant_orbit ρ (L.val.comp (jacquetMap ρ)) v, by
      intro b g
      dsimp only
      rw [map_mul, Module.End.mul_apply, jacquetHom_apply_B ρ μ hμ]⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    exact map_add ((L.val.comp (jacquetMap ρ)).comp (ρ.π g)) v w
  map_smul' c v := by
    apply Subtype.ext
    funext g
    exact map_smul ((L.val.comp (jacquetMap ρ)).comp (ρ.π g)) c v
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change L.val (jacquetMap ρ (ρ.π x (ρ.π g v))) = L.val (jacquetMap ρ (ρ.π (x * g) v))
    rw [map_mul, Module.End.mul_apply]

/-- Frobenius reciprocity for smooth induction from a character trivial on N. -/
noncomputable def jacquetReciprocity (hμ : TrivialOnN μ) :
    ρ.π.IntertwiningMap (borelInduction p μ).π ≃ₗ[ℂ] jacquetHom ρ (restrictTorus μ) where
  toFun := toJacquetHom ρ μ hμ
  invFun := ofJacquetHom ρ μ hμ
  left_inv A := by
    apply DFunLike.ext
    intro v
    apply Subtype.ext
    funext g
    exact borelFunctional_translate ρ μ A g v
  right_inv L := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
    change L.val (jacquetMap ρ (ρ.π 1 v)) = L.val (jacquetMap ρ v)
    rw [map_one, Module.End.one_apply]
  map_add' A D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
    rfl
  map_smul' c A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
    rfl

/-- The exact character required for normalised induction. -/
noncomputable def principalSeriesReciprocity (χ : UnitaryChar p) :
    ρ.π.IntertwiningMap (principalSeries p χ).π ≃ₗ[ℂ]
      jacquetHom ρ (restrictTorus (inducingChar p χ)) :=
  jacquetReciprocity ρ _ (inducingChar_of_mem_N χ)

theorem principalSeriesReciprocity_apply (χ : UnitaryChar p)
    (A : ρ.π.IntertwiningMap (principalSeries p χ).π) (v : ρ.V) :
    (principalSeriesReciprocity ρ χ A).val (jacquetMap ρ v) = evalOneFunctional χ (A v) := rfl

/-- A character quotient means a surjective equivariant linear functional. -/
def HasJacquetQuotient (τ : T p →* ℂ) : Prop :=
  ∃ L : jacquetHom ρ τ, Function.Surjective L.val

theorem hasJacquetQuotient_iff (hμ : TrivialOnN μ) :
    HasJacquetQuotient ρ (restrictTorus μ) ↔
      ∃ A : ρ.π.IntertwiningMap (borelInduction p μ).π, A ≠ 0 := by
  let e := jacquetReciprocity ρ μ hμ
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨e.symm L, e.symm.map_ne_zero_iff.mpr fun he =>
      LinearMap.surjective_iff_ne_zero.mp hL (congrArg Subtype.val he)⟩
  · rintro ⟨A, hA⟩
    exact ⟨e A, LinearMap.surjective_iff_ne_zero.mpr fun he =>
      e.map_ne_zero_iff.mpr hA (Subtype.ext he)⟩

variable {ρ}

/-- Smoothness of the quotient character follows from the orbit of any
lift of a vector sent to 1. -/
theorem HasJacquetQuotient.locallyConstant {τ : T p →* ℂ} (h : HasJacquetQuotient ρ τ) :
    IsLocallyConstant τ := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨x, hx⟩ := hL 1
  obtain ⟨v, rfl⟩ := jacquetMap_surjective ρ x
  have he : (τ : T p → ℂ) = fun t => L.val (jacquetMap ρ (ρ.π t.val v)) := by
    funext t
    rw [← jacquetTorus_apply, L.property, hx, mul_one]
  rw [he]
  exact (locallyConstant_orbit ρ (L.val.comp (jacquetMap ρ)) v).comp_continuous
    continuous_subtype_val

theorem HasJacquetQuotient.not_isSupercuspidal {τ : T p →* ℂ} (h : HasJacquetQuotient ρ τ) :
    ¬ IsSupercuspidal ρ := by
  obtain ⟨L, hL⟩ := h
  intro hc
  haveI := (isSupercuspidal_iff_subsingleton ρ).mp hc
  obtain ⟨x, hx⟩ := hL 1
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact zero_ne_one hx

/-- Evaluation detects every nonzero intertwiner by translation. No assumption
on the source beyond smoothness is needed. -/
theorem not_isSupercuspidal_of_intertwiner {χ : UnitaryChar p}
    {A : ρ.π.IntertwiningMap (principalSeries p χ).π} (hA : A ≠ 0) :
    ¬ IsSupercuspidal ρ :=
  ((hasJacquetQuotient_iff ρ _ (inducingChar_of_mem_N χ)).mpr ⟨A, hA⟩).not_isSupercuspidal

/-- Irreducibility turns the nonzero map obtained from a quotient into an embedding. -/
theorem embedding_of_jacquetQuotient (hμ : TrivialOnN μ) (hirr : IsIrreducible ρ.π)
    (hq : HasJacquetQuotient ρ (restrictTorus μ)) :
    ∃ A : ρ.π.IntertwiningMap (borelInduction p μ).π, Function.Injective A := by
  obtain ⟨A, hA⟩ := (hasJacquetQuotient_iff ρ μ hμ).mp hq
  exact ⟨A, (IsIrreducible.injective_or_eq_zero A).resolve_right hA⟩

private theorem nonzero_vector_of_irreducible (hirr : IsIrreducible ρ.π) :
    ∃ v : ρ.V, v ≠ 0 := by
  have htop : (⊤ : Submodule ℂ ρ.V) ≠ ⊥ :=
    fun h => (top_ne_bot : (⊤ : Subrepresentation ρ.π) ≠ ⊥)
      (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  exact ⟨v, hv⟩

theorem embedding_iff_jacquetQuotient (hμ : TrivialOnN μ) (hirr : IsIrreducible ρ.π) :
    (∃ A : ρ.π.IntertwiningMap (borelInduction p μ).π, Function.Injective A) ↔
      HasJacquetQuotient ρ (restrictTorus μ) := by
  refine ⟨?_, embedding_of_jacquetQuotient μ hμ hirr⟩
  rintro ⟨A, hi⟩
  obtain ⟨v, hv⟩ := nonzero_vector_of_irreducible hirr
  exact (hasJacquetQuotient_iff ρ μ hμ).mpr ⟨A, fun h => hv (hi (by rw [h]; rfl))⟩

/-- Exact pointwise criterion for a specified unitary parameter. -/
theorem principalSeries_embedding_iff (hirr : IsIrreducible ρ.π) (χ : UnitaryChar p) :
    (∃ A : ρ.π.IntertwiningMap (principalSeries p χ).π, Function.Injective A) ↔
      HasJacquetQuotient ρ (restrictTorus (inducingChar p χ)) :=
  embedding_iff_jacquetQuotient _ (inducingChar_of_mem_N χ) hirr

/-- The precise extra requirement imposed by the existing unitary target.
This is stronger than existence of an arbitrary torus character quotient.
The trivial representation below refutes this uniform requirement. -/
def UnitaryJacquetQuotients (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ρ : SmoothRep p, IsIrreducible ρ.π → SmoothRep.Admissible p ρ →
    Nontrivial (jacquetModule ρ) →
      ∃ χ : UnitaryChar p, HasJacquetQuotient ρ (restrictTorus (inducingChar p χ))

/-- Conditional reduction of the original statement, via reciprocity alone.
The hypothesis is false in this generality. -/
theorem jacquetDichotomy_of_unitaryJacquetQuotients (hq : UnitaryJacquetQuotients p) :
    JacquetDichotomy p := by
  intro ρ hirr hadm
  by_cases h : IsSupercuspidal ρ
  · exact Or.inl h
  obtain ⟨χ, hχ⟩ := hq ρ hirr hadm
    (not_subsingleton_iff_nontrivial.mp (mt (isSupercuspidal_iff_subsingleton ρ).mpr h))
  exact Or.inr ⟨χ, (principalSeries_embedding_iff hirr χ).mpr hχ⟩

section Trivial

variable (p)

theorem trivialRep_irreducible : IsIrreducible (trivialRep p).π := by
  haveI : Nontrivial (Subrepresentation (trivialRep p).π) := by
    refine ⟨⊥, ⊤, fun he => ?_⟩
    exact (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) (congrArg Subrepresentation.toSubmodule he)
  constructor
  intro W
  haveI : IsSimpleOrder (Submodule ℂ (trivialRep p).V) :=
    inferInstanceAs (IsSimpleOrder (Submodule ℂ ℂ))
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

theorem trivialRep_admissible : SmoothRep.Admissible p (trivialRep p) := by
  haveI : FiniteDimensional ℂ (trivialRep p).V := inferInstanceAs (FiniteDimensional ℂ ℂ)
  intro n
  infer_instance

theorem not_isSupercuspidal_trivialRep : ¬ IsSupercuspidal (trivialRep p) := by
  have h : jacquetSubmodule (trivialRep p) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, v, rfl⟩
    change v - v = 0
    exact sub_self v
  intro he
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (h (Submodule.eq_top_iff'.mp he (1 : ℂ)))

/-- At diag(p,p⁻¹) the inducing character has absolute value |p|ₚ < 1. -/
theorem exists_inducingChar_ne_one (χ : UnitaryChar p) :
    ∃ t : T p, restrictTorus (inducingChar p χ) t ≠ 1 := by
  let a : ℚ_[p]ˣ := Units.mk0 p (by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero)
  let t := (torusEquiv p).symm a
  let b := Subgroup.inclusion (T_le_B p) t
  have hb : borelUnit p b = a := (torusEquiv p).apply_symm_apply _
  refine ⟨t, fun he => ?_⟩
  have hn : ‖inducingChar p χ b‖ = 1 := (congrArg Norm.norm he).trans norm_one
  simp only [inducingChar, MonoidHom.coe_mk, OneHom.coe_mk, sqrt_modularCharacter, hb,
    norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hn
  exact (Padic.norm_p_lt_one (p := p)).ne hn

/-- The Jacquet module of the trivial representation has no quotient with the required modular twist
of a unitary character. -/
theorem trivialRep_no_unitaryJacquetQuotient (χ : UnitaryChar p) :
    ¬ HasJacquetQuotient (trivialRep p) (restrictTorus (inducingChar p χ)) := by
  rintro ⟨L, hL⟩
  obtain ⟨x, hx⟩ := hL 1
  obtain ⟨t, ht⟩ := exists_inducingChar_ne_one p χ
  have hfix : jacquetTorus (trivialRep p) t x = x := by
    obtain ⟨v, rfl⟩ := jacquetMap_surjective (trivialRep p) x
    rfl
  have he := L.property t x
  rw [hfix, hx, mul_one] at he
  exact ht he.symm

/-- Counterexample to the statement with only unitary parameters. In unnormalised
induction the trivial representation instead embeds as the constant functions. -/
theorem not_jacquetDichotomy : ¬ JacquetDichotomy p := by
  intro hd
  obtain ⟨χ, A, hi⟩ := exists_embedding_of_not_supercuspidal hd (trivialRep_irreducible p)
    (trivialRep_admissible p) (not_isSupercuspidal_trivialRep p)
  exact trivialRep_no_unitaryJacquetQuotient p χ
    ((principalSeries_embedding_iff (trivialRep_irreducible p) χ).mp ⟨A, hi⟩)

theorem not_unitaryJacquetQuotients : ¬ UnitaryJacquetQuotients p :=
  fun h => not_jacquetDichotomy p (jacquetDichotomy_of_unitaryJacquetQuotients h)

end Trivial

/-! ## Arbitrary characters

Here we prove the character quotient step for any nonzero finite-dimensional
Jacquet module. Only the eigenspace argument uses finite dimensionality.
-/

private theorem exists_common_eigenvector {V I : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (D : I → Module.End ℂ V)
    (hc : ∀ i j v, D i (D j v) = D j (D i v)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, D i v = c • v := by
  -- A minimal nonzero stable subspace is contained in an eigenspace of each D i.
  let P (W : Submodule ℂ V) := W ≠ ⊥ ∧ ∀ i, ∀ v ∈ W, D i v ∈ W
  obtain ⟨W, ⟨hw, hs⟩, hmin⟩ := exists_minimal_of_wellFoundedLT P
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hw
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine ⟨v, hv0, fun i => ?_⟩
  obtain ⟨c, he⟩ := Module.End.exists_eigenvalue ((D i).restrict (hs i))
  obtain ⟨w, hwc, hw0⟩ := he.exists_hasEigenvector
  have heig : D i w.val = c • w.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hwc)
  have hp : P (W ⊓ (D i).eigenspace c) := by
    constructor
    · intro hz
      have hm : w.val ∈ W ⊓ (D i).eigenspace c :=
        ⟨w.property, Module.End.mem_eigenspace_iff.mpr heig⟩
      rw [hz] at hm
      exact hw0 (Subtype.ext hm)
    · rintro j x ⟨hx, hxc⟩
      refine ⟨hs j x hx, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc, Module.End.mem_eigenspace_iff.mp hxc, map_smul]
  exact ⟨c, Module.End.mem_eigenspace_iff.mp ((hmin hp inf_le_left) hv).2⟩

private theorem torus_mul_comm (s t : T p) : s * t = t * s :=
  (torusEquiv p).injective (by rw [map_mul, map_mul, mul_comm])

/-- The dual torus operators commute. Their common eigenfunctional gives a
surjection to a character, with no restriction on its absolute value. -/
theorem exists_jacquetQuotient_of_finiteDimensional
    [FiniteDimensional ℂ (jacquetModule ρ)] [Nontrivial (jacquetModule ρ)] :
    ∃ τ : T p →* ℂ, HasJacquetQuotient ρ τ := by
  let D (t : T p) := (jacquetTorus ρ t).dualMap
  have hc (s t : T p) (L : Module.Dual ℂ (jacquetModule ρ)) :
      D s (D t L) = D t (D s L) := by
    apply LinearMap.ext
    intro x
    change L (jacquetTorus ρ t (jacquetTorus ρ s x)) = L (jacquetTorus ρ s (jacquetTorus ρ t x))
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, torus_mul_comm t s]
  obtain ⟨L, hL, he⟩ := exists_common_eigenvector D hc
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
  exact ⟨τ, ⟨L, heq⟩, LinearMap.surjective_iff_ne_zero.mpr hL⟩

/-- Inflate a torus character to B via the diagonal projection. -/
noncomputable def inflateTorus (τ : T p →* ℂ) : B p →* ℂ :=
  τ.comp ((torusEquiv p).symm.toMonoidHom.comp (borelUnit p))

theorem inflateTorus_trivialOnN (τ : T p →* ℂ) : TrivialOnN (inflateTorus τ) := by
  intro n
  have h : borelUnit p ⟨n.val, N_le_B p n.2⟩ = 1 :=
    Units.ext ((mem_N_iff p _).mp n.2).2.1
  simp [inflateTorus, h]

theorem restrictTorus_inflate (τ : T p →* ℂ) : restrictTorus (inflateTorus τ) = τ := by
  apply MonoidHom.ext
  intro t
  change τ ((torusEquiv p).symm (torusEquiv p t)) = τ t
  rw [MulEquiv.symm_apply_apply]

/-- A character quotient yields an actual embedding into the existing smooth
Borel induction, with the full unnormalised character as parameter. -/
theorem embedding_of_torusQuotient (hirr : IsIrreducible ρ.π)
    {τ : T p →* ℂ} (hq : HasJacquetQuotient ρ τ) :
    ∃ A : ρ.π.IntertwiningMap (borelInduction p (inflateTorus τ)).π, Function.Injective A := by
  apply embedding_of_jacquetQuotient _ (inflateTorus_trivialOnN τ) hirr
  rwa [restrictTorus_inflate]

/-! ## Finiteness for irreducible admissible representations -/

open Matrix SmoothRep
open scoped Matrix.Norms.Elementwise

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

open MeasureTheory Set in
/-- If a vector's entire Kₘ-orbit has the same image in the quotient,
averaging gives a Kₘ-fixed representative of that image. -/
private theorem mem_fixed_image_of_orbit {m : ℕ} (v : ρ.V)
    (hv : ∀ k ∈ (SLZ.congruence p m).map (SLZ.toG p),
      jacquetMap ρ (ρ.π k v) = jacquetMap ρ v) :
    jacquetMap ρ v ∈ (fixedSubmodule p ρ m).map (jacquetMap ρ) := by
  refine ⟨heckeAction p ρ (levelUnit p m) v, ?_, ?_⟩
  · rw [← heckeAction_levelUnit_range]
    exact ⟨v, rfl⟩
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  change (l.comp (jacquetMap ρ)) (heckeAction p ρ (levelUnit p m) v) = _
  rw [heckeAction_pair]
  calc
    _ = ∫ k, (levelUnit p m).val k * l (jacquetMap ρ v) ∂haar p := by
      apply integral_congr_ae
      filter_upwards with k
      by_cases hk : k ∈ (SLZ.congruence p m).map (SLZ.toG p)
      · rw [LinearMap.comp_apply, hv k hk]
      · have hz : (levelUnit p m).val k = 0 := by
          rw [levelUnit, averagingIdempotent_apply, indicator_of_notMem hk]
        rw [hz, zero_mul, zero_mul]
    _ = _ := by rw [integral_mul_const, levelUnit, integral_averagingIdempotent, one_mul]

private abbrev fixedImage (ρ : SmoothRep p) (m : ℕ) :=
  (fixedSubmodule p ρ m).map (jacquetMap ρ)

private theorem fixedImage_contracting {m : ℕ} (hm : 0 < m)
    (t : T p) (ht : ‖(torusEquiv p t : ℚ_[p])‖ ≤ 1) :
    ∀ x ∈ fixedImage ρ m, jacquetTorus ρ t x ∈ fixedImage ρ m := by
  rintro _ ⟨v, hv, rfl⟩
  rw [jacquetTorus_apply]
  apply mem_fixed_image_of_orbit
  intro k hk
  obtain ⟨u, huk, hu⟩ := eliminate_upper hm hk
  have he := hv _ (lower_conjugate huk hu t ht)
  rw [← jacquetMap_apply_N ρ u (ρ.π k _)]
  apply congrArg (jacquetMap ρ)
  calc
    _ = ρ.π (u.val * k * t.val) v := by simp only [map_mul, Module.End.mul_apply]
    _ = ρ.π (t.val * (t.val⁻¹ * (u.val * k) * t.val)) v := by group
    _ = _ := by rw [map_mul, Module.End.mul_apply, he]

private theorem fixedImage_stable (hadm : Admissible p ρ) {m : ℕ} (hm : 0 < m)
    (t : T p) (x : jacquetModule ρ) (hx : x ∈ fixedImage ρ m) :
    jacquetTorus ρ t x ∈ fixedImage ρ m := by
  rcases le_total ‖(torusEquiv p t : ℚ_[p])‖ 1 with ht | ht
  · exact fixedImage_contracting hm t ht x hx
  have ht' : ‖(torusEquiv p t⁻¹ : ℚ_[p])‖ ≤ 1 := by
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv]
    exact inv_le_one_of_one_le₀ ht
  haveI := hadm m
  haveI : FiniteDimensional ℂ (fixedImage ρ m) := by unfold fixedImage; infer_instance
  let f := (jacquetTorus ρ t⁻¹).restrict (fixedImage_contracting (ρ := ρ) hm t⁻¹ ht')
  have hleft (y : jacquetModule ρ) : jacquetTorus ρ t (jacquetTorus ρ t⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hi : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    have he : jacquetTorus ρ t⁻¹ y.val = jacquetTorus ρ t⁻¹ z.val := congrArg Subtype.val h
    exact (Function.LeftInverse.injective hleft) he
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hi ⟨x, hx⟩
  have he : jacquetTorus ρ t⁻¹ y.val = x := congrArg Subtype.val hy
  rw [← he, hleft]
  exact y.property

private theorem translate_mem_fixedImage (hadm : Admissible p ρ) {m : ℕ} (hm : 0 < m)
    {v : ρ.V} (hv : v ∈ fixedSubmodule p ρ m) (g : G p) :
    jacquetMap ρ (ρ.π g v) ∈ fixedImage ρ m := by
  obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := iwasawa p g
  obtain ⟨s, hs, u, hu, rfl⟩ := (mem_B_iff_mul p b).mp hb
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
    ← jacquetTorus_apply ρ ⟨s, hs⟩, jacquetMap_apply_N ρ ⟨u, hu⟩]
  apply fixedImage_stable hadm hm
  refine ⟨ρ.π (SLZ.toG p k) v, ?_, rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  have hnorm : (SLZ.congruence p m).Normal := by unfold SLZ.congruence; infer_instance
  have ha' : k⁻¹ * a * k ∈ SLZ.congruence p m := by simpa using hnorm.conj_mem a ha k⁻¹
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul,
    show a * k = k * (k⁻¹ * a * k) by group, map_mul, map_mul, Module.End.mul_apply,
    hv _ ⟨_, ha', rfl⟩]

/-- For irreducible admissible ρ a single level of fixed vectors surjects
onto the whole Jacquet module. Indeed the image contains the orbit of a
nonzero smooth vector after projection, and that orbit spans the source. -/
theorem exists_fixedSubmodule_map_eq_top (hirr : IsIrreducible ρ.π) (hadm : Admissible p ρ) :
    ∃ m, (fixedSubmodule p ρ m).map (jacquetMap ρ) = ⊤ := by
  obtain ⟨v, hv⟩ := nonzero_vector_of_irreducible hirr
  obtain ⟨n, hn⟩ := ρ.smooth v
  let m := n + 1
  have hv' : v ∈ fixedSubmodule p ρ m :=
    fun g hg => hn g (Subgroup.map_mono (SLZ.congruence_antitone (p := p) n.le_succ) hg)
  let S (g : G p) := (fixedImage ρ m).comap ((jacquetMap ρ).comp (ρ.π g))
  let W : Subrepresentation ρ.π :=
    { toSubmodule := ⨅ g, S g
      apply_mem_toSubmodule := by
        intro g w hw
        apply (Submodule.mem_iInf S).mpr
        intro x
        change jacquetMap ρ (ρ.π x (ρ.π g w)) ∈ fixedImage ρ m
        rw [← Module.End.mul_apply, ← map_mul]
        exact (Submodule.mem_iInf S).mp hw (x * g) }
  have hvW : v ∈ W :=
    (Submodule.mem_iInf S).mpr (translate_mem_fixedImage hadm (Nat.succ_pos n) hv')
  have he : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h => hv (by
    rw [h] at hvW
    exact hvW)
  refine ⟨m, Submodule.eq_top_iff'.mpr fun x => ?_⟩
  obtain ⟨w, rfl⟩ := jacquetMap_surjective ρ x
  have hw : w ∈ W.toSubmodule := by rw [he]; trivial
  have h : jacquetMap ρ (ρ.π 1 w) ∈ fixedImage ρ m := (Submodule.mem_iInf S).mp hw 1
  rw [map_one, Module.End.one_apply] at h
  exact h

/-- The finiteness statement for irreducible admissible representations
of this G. No claim about more general reductive groups is needed. -/
def JacquetFiniteness (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ρ : SmoothRep p, IsIrreducible ρ.π → Admissible p ρ →
    FiniteDimensional ℂ (jacquetModule ρ)

/-- Jacquet finiteness in this setting follows from fixed-space surjectivity. -/
theorem jacquetFiniteness (p : ℕ) [Fact p.Prime] : JacquetFiniteness p := by
  intro ρ hirr hadm
  obtain ⟨m, hm⟩ := exists_fixedSubmodule_map_eq_top hirr hadm
  haveI := hadm m
  exact FiniteDimensional.of_surjective (LinearEquiv.ofTop _ hm).toLinearMap
    (LinearEquiv.ofTop _ hm).surjective

/-- Existence of a character quotient for the nonzero Jacquet modules at
issue here. There is no unitary restriction on the full inducing character. -/
def JacquetCharacterQuotients (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ ρ : SmoothRep p, IsIrreducible ρ.π → Admissible p ρ →
    Nontrivial (jacquetModule ρ) → ∃ τ : T p →* ℂ, HasJacquetQuotient ρ τ

theorem jacquetCharacterQuotients (p : ℕ) [Fact p.Prime] : JacquetCharacterQuotients p := by
  intro ρ hirr hadm hn
  haveI := jacquetFiniteness p ρ hirr hadm
  exact exists_jacquetQuotient_of_finiteDimensional

/-- The unrestricted embedding theorem. The parameter is the full character
of T in unnormalised induction. The image consists of locally constant
functions by smoothness of the source. -/
theorem exists_borelEmbedding_of_not_supercuspidal (hirr : IsIrreducible ρ.π)
    (hadm : Admissible p ρ) (h : ¬ IsSupercuspidal ρ) :
    ∃ τ : T p →* ℂ, IsLocallyConstant τ ∧
      ∃ A : ρ.π.IntertwiningMap (borelInduction p (inflateTorus τ)).π,
        Function.Injective A := by
  obtain ⟨τ, hτ⟩ := jacquetCharacterQuotients p ρ hirr hadm
    (not_subsingleton_iff_nontrivial.mp (mt (isSupercuspidal_iff_subsingleton ρ).mpr h))
  exact ⟨τ, hτ.locallyConstant, embedding_of_torusQuotient hirr hτ⟩

/-- The dichotomy with arbitrary smooth torus characters in unnormalised induction.
This result and the counterexample to the unitary formulation hold for every p. -/
theorem not_isSupercuspidal_iff_borelEmbedding (hirr : IsIrreducible ρ.π)
    (hadm : Admissible p ρ) :
    ¬ IsSupercuspidal ρ ↔
      ∃ τ : T p →* ℂ, IsLocallyConstant τ ∧
        ∃ A : ρ.π.IntertwiningMap (borelInduction p (inflateTorus τ)).π, Function.Injective A := by
  refine ⟨exists_borelEmbedding_of_not_supercuspidal hirr hadm, ?_⟩
  rintro ⟨τ, _, h⟩
  exact HasJacquetQuotient.not_isSupercuspidal
    ((embedding_iff_jacquetQuotient _ (inflateTorus_trivialOnN τ) hirr).mp h)

end PadicPlancherelSL2.G
