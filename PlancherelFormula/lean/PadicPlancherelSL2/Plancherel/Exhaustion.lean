/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import PadicPlancherelSL2.Plancherel.Decomposition
import PadicPlancherelSL2.Representation.JacquetDichotomy
import PadicPlancherelSL2.Representation.TemperedCoefficients

/-!
# From the Jacquet dichotomy to conditional spectral exhaustion at 2

The dual currently bundles admissibility, but its temperedness predicate is a placeholder
and irreducibility is separate. We require analytic temperedness and irreducibility on
representatives of the classes carrying Plancherel mass.

The dichotomy supplies an embedding into unnormalised Borel induction. Its character
need not come from a unitary parameter after normalisation, and an embedding can have
proper image. We identify exactly which classes remain outside the proposed support
and isolate their nullity. In particular, the proposed support has no separate Steinberg
term. No Plancherel identity or vanishing of exceptional mass is assumed implicitly.
-/

namespace PadicPlancherelSL2.G

open MeasureTheory Representation SLZ.Ordinary

/-- Classes with a discrete-series (square-integrable) representative.  This is the correct discrete
part of the tempered support: it contains the companion supercuspidals AND the non-supercuspidal
discrete series (Steinberg, the depth-zero `sgn`-pair, the depth-one packets), all of which carry
Plancherel mass.  (Using only the companion `discreteSupport` omitted Steinberg et al. and thereby
falsified `ExceptionalBorelClassesNull` for the genuine measure.) -/
def discreteSeriesClasses : Set (temperedDual 2) :=
  {π | ∃ ρ : TemperedRep 2, Quotient.mk (temperedSetoid 2) ρ = π ∧
    SmoothRep.IsDiscreteSeries 2 ρ.val}

/-- Proposed support: all discrete-series classes together with the full unitary principal series. -/
def temperedSupport : Set (temperedDual 2) :=
  discreteSeriesClasses ∪ Set.range principalSeriesTempered

/-- Classes with an irreducible, analytically tempered representative.
Admissibility comes from `TemperedRep`. -/
def irreducibleTemperedClasses : Set (temperedDual 2) :=
  {π | ∃ ρ : TemperedRep 2, Quotient.mk (temperedSetoid 2) ρ = π ∧
    IsIrreducible ρ.val.π ∧ ρ.val.IsTemperedCoeff}

/-- The supercuspidal part of the irreducible analytically tempered classes. -/
def supercuspidalClasses : Set (temperedDual 2) :=
  {π | ∃ ρ : TemperedRep 2, Quotient.mk (temperedSetoid 2) ρ = π ∧
    IsIrreducible ρ.val.π ∧ ρ.val.IsTemperedCoeff ∧ IsSupercuspidal ρ.val}

/-- An irreducible class is a full unitary principal series exactly when it has a
Jacquet quotient with the required modular twist and irreducible induced target.
Reciprocity gives a nonzero map, which is then an isomorphism. -/
theorem mem_range_principalSeriesTempered_iff (ρ : TemperedRep 2)
    (hirr : IsIrreducible ρ.val.π) :
    Quotient.mk (temperedSetoid 2) ρ ∈ Set.range principalSeriesTempered ↔
      ∃ χ : UnitaryChar 2, HasJacquetQuotient ρ.val (restrictTorus (inducingChar 2 χ)) ∧
        IsIrreducible (principalSeries 2 χ).π := by
  constructor
  · rintro ⟨χ, hχ⟩
    obtain ⟨e⟩ : Nonempty (ρ.val.π.Equiv (principalSeries 2 χ).π) := Quotient.exact hχ.symm
    refine ⟨χ, (principalSeries_embedding_iff hirr χ).mp
      ⟨e.toIntertwiningMap, e.toLinearEquiv.injective⟩, ?_⟩
    let E := LinearEquiv.ofBijective
      (IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap) e.toLinearEquiv.bijective
    exact (irreducible_iff_isSimpleModule_asModule _).mpr
      (E.isSimpleModule_iff.mp ((irreducible_iff_isSimpleModule_asModule _).mp hirr))
  · rintro ⟨χ, hq, hi⟩
    obtain ⟨A, hA⟩ := (hasJacquetQuotient_iff ρ.val _ (inducingChar_of_mem_N χ)).mp hq
    change IsIrreducible (borelInduction 2 (inducingChar 2 χ)).π at hi
    have hbij := (IsIrreducible.bijective_or_eq_zero A).resolve_right hA
    exact ⟨χ, Eq.symm (Quotient.sound ⟨A.ofBijective hbij⟩)⟩

/-- Irreducible analytically tempered classes admitting a smooth Borel embedding
but lacking any Jacquet quotient giving an irreducible unitary principal series.
The quotient sought may differ from the character witnessing the embedding. -/
def exceptionalBorelClasses : Set (temperedDual 2) :=
  {π | ∃ ρ : TemperedRep 2, Quotient.mk (temperedSetoid 2) ρ = π ∧
    IsIrreducible ρ.val.π ∧ ρ.val.IsTemperedCoeff ∧
    (∃ τ : T 2 →* ℂ, IsLocallyConstant τ ∧
      ∃ A : ρ.val.π.IntertwiningMap (borelInduction 2 (inflateTorus τ)).π,
        Function.Injective A) ∧
    ¬ ∃ χ : UnitaryChar 2, HasJacquetQuotient ρ.val (restrictTorus (inducingChar 2 χ)) ∧
      IsIrreducible (principalSeries 2 χ).π}

/-- The Jacquet dichotomy identifies the two possible sources of missing mass
among the irreducible analytically tempered classes. Neither is discarded here. -/
theorem irreducibleTemperedClasses_diff_temperedSupport :
    irreducibleTemperedClasses \ temperedSupport =
      (supercuspidalClasses \ discreteSeriesClasses) ∪ (exceptionalBorelClasses \ discreteSeriesClasses) := by
  ext π
  constructor
  · rintro ⟨⟨ρ, rfl, hirr, ht⟩, hout⟩
    have hd := fun h => hout (Or.inl h)
    by_cases hsc : IsSupercuspidal ρ.val
    · exact Or.inl ⟨⟨ρ, rfl, hirr, ht, hsc⟩, hd⟩
    · have he := (not_isSupercuspidal_iff_borelEmbedding hirr ρ.property.2).mp hsc
      exact Or.inr ⟨⟨ρ, rfl, hirr, ht, he, fun hq =>
        hout (Or.inr ((mem_range_principalSeriesTempered_iff ρ hirr).mpr hq))⟩, hd⟩
  · rintro (⟨⟨ρ, rfl, hirr, ht, hsc⟩, hd⟩ | ⟨⟨ρ, rfl, hirr, ht, _, hn⟩, hd⟩)
    · refine ⟨⟨ρ, rfl, hirr, ht⟩, fun h => ?_⟩
      obtain ⟨_, hq, _⟩ := (mem_range_principalSeriesTempered_iff ρ hirr).mp (h.resolve_left hd)
      exact hq.not_isSupercuspidal hsc
    · exact ⟨⟨ρ, rfl, hirr, ht⟩, fun h =>
        hn ((mem_range_principalSeriesTempered_iff ρ hirr).mp (h.resolve_left hd))⟩

/-- Open concentration input for every Plancherel measure on the current dual. -/
def TemperedConcentratedOnClasses : Prop :=
  IsSpectrallyExhaustive 2 irreducibleTemperedClasses

/-- Every tempered supercuspidal class is a discrete-series class (true in general: supercuspidals
are square-integrable).  This replaces the earlier, false "supercuspidals are companions" demand. -/
def SupercuspidalsAreDiscreteSeries : Prop :=
  supercuspidalClasses ⊆ discreteSeriesClasses

/-- The measure-level requirement on supercuspidals allows exceptions of mass zero. -/
def UnlistedSupercuspidalsNull : Prop :=
  ∀ μ : Measure (temperedDual 2), IsPlancherelMeasure 2 μ →
    μ (supercuspidalClasses \ discreteSeriesClasses) = 0

/-- Open input for Borel embeddings. Any exceptional classes outside the companions
must carry zero Plancherel mass. Positive mass there would obstruct this support. -/
def ExceptionalBorelClassesNull : Prop :=
  ∀ μ : Measure (temperedDual 2), IsPlancherelMeasure 2 μ →
    μ (exceptionalBorelClasses \ discreteSeriesClasses) = 0

/-- Given concentration, the two nullity inputs are necessary and sufficient
for exhaustion. The measure need not be the constructed sum. -/
theorem isSpectrallyExhaustive_temperedSupport_iff (hc : TemperedConcentratedOnClasses) :
    IsSpectrallyExhaustive 2 temperedSupport ↔
      UnlistedSupercuspidalsNull ∧ ExceptionalBorelClassesNull := by
  have split (μ : Measure (temperedDual 2)) :
      μ (irreducibleTemperedClasses \ temperedSupport) = 0 ↔
        μ (supercuspidalClasses \ discreteSeriesClasses) = 0 ∧
        μ (exceptionalBorelClasses \ discreteSeriesClasses) = 0 := by
    rw [irreducibleTemperedClasses_diff_temperedSupport, measure_union_null_iff]
  constructor
  · intro h
    have hn (μ : Measure (temperedDual 2)) (hμ : IsPlancherelMeasure 2 μ) :=
      (split μ).mp (measure_mono_null (fun _ hx => hx.2) (h μ hμ))
    exact ⟨fun μ hμ => (hn μ hμ).1, fun μ hμ => (hn μ hμ).2⟩
  · rintro ⟨hs, hb⟩ μ hμ
    have hn := (split μ).mpr ⟨hs μ hμ, hb μ hμ⟩
    apply measure_mono_null _ (measure_union_null (hc μ hμ) hn)
    intro π hπ
    by_cases h : π ∈ irreducibleTemperedClasses
    · exact Or.inr ⟨h, hπ⟩
    · exact Or.inl h

/-- Conditional exhaustion by companions and the full unitary principal series.
Pointwise companion coverage discharges the supercuspidal nullity requirement. -/
theorem isSpectrallyExhaustive_temperedSupport (hc : TemperedConcentratedOnClasses)
    (hs : SupercuspidalsAreDiscreteSeries) (hb : ExceptionalBorelClassesNull) :
    IsSpectrallyExhaustive 2 temperedSupport := by
  refine (isSpectrallyExhaustive_temperedSupport_iff hc).mpr ⟨?_, hb⟩
  intro μ _
  rw [Set.sdiff_eq_empty.mpr hs, measure_empty]

end PadicPlancherelSL2.G
