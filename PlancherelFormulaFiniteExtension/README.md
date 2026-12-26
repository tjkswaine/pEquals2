# Plancherel Formula over finite extensions of `ℚ₂`

This project assesses and develops a generalization of the work in
[`PlancherelFormula/`](../PlancherelFormula/) from `SL₂(ℚ₂)` to
`SL₂(F)` for finite extensions `F/ℚ₂`.

## Initial target

Start with the unramified quadratic extension `F/ℚ₂`. It has ramification
index `e = 1`, residue degree `f = 2`, residue field size `q = 4`, and
uniformizer `2`. This tests which proofs depend only on the valuation and
which depend on the special residue field `𝔽₂`.

Use a totally ramified tame cubic extension, for example
`ℚ₂(∛2)` with `e = 3` and `f = 1`, as the next comparison. Defer extensions
with even ramification index until the unit-square filtration and ramification
breaks have been analyzed.

## Work areas

- `lean/` — finite-extension formalization work.
- `tex/` — any paper or notes specific to the generalization.

The existing Lean development remains the reference implementation. Before
copying modules or creating a separate Lake package, identify the smallest
local-field and group interfaces that can be parameterized by `F`, its ring
of integers, uniformizer, and residue field.

## First milestones

1. Record the invariants `e`, `f`, `q`, the different, and the conductor of the
   chosen additive character for each candidate field.
2. Recompute congruence-quotient sizes and the analogues of the `J_n` and
   sphere-stabilizer indices over the unramified quadratic extension.
3. Compare character stabilizers using the filtration of
   `Fˣ/(Fˣ)²` by principal units.
4. Derive the `q`-dependent principal-series density and fix Haar conventions.
5. Only then formalize the companion representations and Plancherel
   contributions for the extension.

The Bruhat–Tits tree and rank-one geometry are expected to transfer broadly.
The explicit stabilizer, character-extension, and formal-degree calculations
are the main arithmetic questions.
