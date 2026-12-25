# Restart plan: compare the dyadic Plancherel work with local Langlands

## Goal

Turn the Langlands connection in the project paper into a
careful comparison between the formal degrees computed for representations of
`SL₂(Q₂)` and the formal-degree prediction of Hiraga–Ichino–Ikeda (HII). The
first milestone is one completely specified discrete-series packet, starting
with the verified ordinary companion family. Do not claim an HII verification
until the representation, parameter, enhancement, measures, and all constants
have been matched.

This is initially a mathematics and normalization project, not an immediate
Lean formalization of the local Langlands correspondence. Lean can later check
the finite arithmetic and exact rational identities after the representation-
theoretic inputs are settled.

## Current project state to reload

Repository: `/Users/t/Developer/personal/PadicPlancherelSL2`

At this handoff, `HEAD` is `6bfa1ce` (`Add Claude handoff for the C-star
Plancherel bridge`). The working tree has a pre-existing modified
`PlancherelFormula/lean/PadicPlancherelSL2/.DS_Store`; preserve it and do not stage it.

Paper: `PlancherelFormula/tex/planchform_paper1.tex` and its compiled PDF.
The paper's Langlands section describes a
finite-level Hecke spectral program and briefly identifies the future HII
comparison. The PDF was successfully rebuilt to 32 pages.

Relevant verified work, as documented in `docs/PlancherelProgram.md` and the
paper:

* For the ordinary companion at precision `m ≥ 2`, compact induction is
  irreducible and admissible, and the smooth coefficient orthogonality result
  gives formal degree `2^(2m-1)` for the project's Haar convention
  `vol(K)=1`.
* The invariant positive Hermitian form and absolute integrability of the
  relevant coefficients are proved on the smooth induced space. The Hilbert
  completion and its unitary group representation are still a separate task.
* Exact `K_n`-fixed dimensions and traces of level units are known for this
  family. Its degree-weighted character sum has a finite cutoff on each test.
* The central character is `η(-I) ∈ {±1}`; there are `3·2^(m-2)` extensions
  of each sign at fixed `m`.
* The full Plancherel inversion theorem, spectral exhaustion, and identification
  of all representations in the formula with tempered parameters are open.

The formal-degree result is strong input, but it does not on its own show that
the representation is a unitary discrete-series representation with a local
Langlands parameter.

## Mathematical target

For each eligible irreducible square-integrable representation `π` of
`SL₂(Q₂)`, identify its enhanced local parameter `(φ, ρ)` and compare the
independently computed formal degree with the HII expression. In the customary
form this prediction involves the dimension of the enhancement, the relevant
component group, and the absolute value of the adjoint gamma factor at zero.
The exact version and component-group convention must be taken from a primary
source and specialized carefully to `SL₂`; do not copy a formula from a
different group without checking its dual group and normalization.

For `SL₂`, the complex dual group is `PGL₂(C)` and the adjoint representation
acts on its three-dimensional Lie algebra. A parameter may label an L-packet,
not a unique representation. Determine how the representations in the
companion family sit in packets and how their enhancements distinguish packet
members. Check whether the HII statement applies to the parameter type under
consideration and whether it is established or remains conjectural in this
case.

## Work plan

### 1. Establish the representation-side hypotheses

For the ordinary companion, collect exact declarations and proofs for
irreducibility, admissibility, coefficient square-integrability, formal
degree, and central character. Determine which unitary completion or
square-integrability theorem is needed to pass from the smooth result to the
topological representation. Record any gap explicitly. Do not assign an HII
parameter before the appropriate category of representation has been reached.

### 2. Identify the local Langlands packet

Consult primary literature on the local Langlands correspondence and discrete
series of `SL₂(Q₂)`. Determine, for each relevant precision and character
extension:

* the Weil–Deligne parameter (or projective parameter convention) and its
  equivalence class;
* the packet containing the representation, and the enhancement/component
  group label for that member;
* whether the parameter is discrete and whether the representation is
  square-integrable modulo the center;
* compatibility with the verified central sign, depth/conductor, and any
  packet multiplicities.

If the correspondence is most accessible by restriction from `GL₂(Q₂)`, write
out the restriction and packet argument, including possible reducibility and
multiple constituents. Avoid treating a `GL₂` parameter as automatically
labeling one `SL₂` representation.

### 3. Fix all measure and gamma-factor normalizations

Make a normalization worksheet before comparing numbers:

* Haar measure used in the formal degree proof: `vol(SL₂(Z₂)) = 1`.
* Additive character `ψ` used for epsilon/gamma factors, including its
  conductor.
* Self-dual additive Haar measure attached to `ψ` and the induced measure on
  `SL₂(Q₂)` used by the chosen HII statement.
* The scaling relation between that measure and `vol(K)=1`.
* The definitions of the adjoint gamma factor, component group, and whether
  a factor involving the enhancement dimension or component-group order is
  written in the numerator or denominator in the selected convention.

Derive the measure-scaling effect on formal degree explicitly. A numerical
match without this conversion is not evidence for HII.

### 4. Compute the parameter-side quantities

For each identified parameter, compute the adjoint Weil–Deligne
representation, its local `L`- and epsilon-factors, the adjoint gamma factor
at zero (including the prescribed leading coefficient if the gamma factor
has a zero or pole), and the enhancement/component-group factor. Specialize
to residue cardinality `q=2`. Give exact rational or algebraic expressions
and show every convention-dependent factor.

Start with one small precision, preferably `m=2`, then test `m=3`. Only after
the pattern and multiplicity bookkeeping agree should the calculation be
generalized in `m`.

### 5. Compare and diagnose

Place the representation-side degree and the normalized HII prediction in a
side-by-side table. Include `m`, central sign, parameter class, enhancement,
formal degree under each measure, and the conversion factor. Explain whether
the comparison is:

1. a verified instance of the HII theorem;
2. a check of a conjectural prediction; or
3. currently blocked by an unproved representation or LLC identification.

If values differ, audit in this order: Haar scaling, quotient by the center,
packet versus representation counting, enhancement factor, conductor of `ψ`,
gamma-factor convention, and the degree calculation. Do not adjust a family
multiplicity to force agreement.

### 6. Extend to the full explicit Plancherel program

After the companion case, repeat for the other discrete families in the
completed census. For continuous principal-series terms, compare the computed
Plancherel density with the parameter-side density built from normalized
intertwining operators and local factors. This is distinct from the discrete
formal-degree comparison and requires the full spectral decomposition.

Only once the local comparison is stable should the paper discuss possible
global uses, such as inserting the local spectral data into automorphic trace
formula calculations. The local formula alone does not supply global
automorphic multiplicities or an automorphic realization.

## Deliverables

1. A source-backed note identifying the precise HII statement and its status
   for `SL₂(Q₂)`.
2. A measure-normalization derivation from `vol(K)=1` to the convention in the
   chosen HII reference.
3. One worked companion example at `m=2`, followed by `m=3`, with packet and
   enhancement identified or the exact obstruction documented.
4. A comparison table with a conclusion labeled theorem, conjectural check,
   or blocked.
5. A concise update to Appendix B and the Lean handoff only when the result
   is supported by cited sources and established hypotheses.

## First action when resuming

Read the current `docs/PlancherelProgram.md`, `docs/ClaudeCstarHandoff.md`,
the companion declarations in `Representation/CompanionIrreducibility.lean`,
`Representation/CompanionAdmissibility.lean`,
`Representation/CharacterOrthogonality.lean`,
`Plancherel/CompanionDistribution.lean`, and the final pages of
`PlancherelFormula/tex/planchform_paper1.tex`. Then browse primary
references for (i) the local LLC and packet structure for `SL₂(Q₂)`, (ii) the
HII formal-degree statement and its conventions, and (iii) the gamma factors
for the first candidate parameter. Begin with the `m=2` companion and write
the normalization worksheet before editing either the paper or Lean code.

## Useful primary references to verify on restart

* Hiraga, Ichino, Ikeda, *Formal degrees and adjoint gamma factors*,
  [arXiv:0709.4215](https://arxiv.org/abs/0709.4215).
* The chosen local Langlands reference for `SL₂` and the exact LLC convention
  used for packets and enhancements. Select and verify this source during
  Step 2 rather than presuming a parametrization.
