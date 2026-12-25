# Claude handoff on the C*-algebra Plancherel connection

This is a focused follow-up to `docs/ClaudePrompt.md`. Read `docs/PlancherelProgram.md`, the latest Git log and the modules listed below. Work in an isolated worktree from the latest main branch. Coordinate through a new module and a local commit. Do not edit the paper or Codex-owned Hecke and representation files.

## Goal

Clarify and formalize how the verified smooth companion results pass to the reduced group C*-algebra and its Plancherel trace. The key gap is between a smooth representation with an algebraic invariant positive Hermitian form and a unitary representation weakly contained in the regular representation. A formal-degree identity on the smooth space is valuable input, but by itself does not prove that the representation contributes an atom to the regular Plancherel measure.

## Verified interfaces to build on

* `G.haar` is normalized by `vol(K)=1), and `G.haar_right` proves unimodularity.
* `G.HeckeAlgebra`, `G.conv`, `G.levelUnit` and the involution available from `Hecke.lean` form the compactly supported test algebra.
* `G.SmoothRep.heckeAction` integrates tests on a smooth representation.
* `SLZ.Ordinary.induced_admissible` proves admissibility of each companion induction.
* `SLZ.SmoothCharacter.pair` is the positive invariant Hermitian form on compact induction. `coefficient_orthogonality` proves absolute integrability and the four-vector Schur relation.
* `SLZ.Ordinary.induced_formalDegree` identifies its smooth formal degree as `2^(2*m-1)` for m ≥ 2.
* `SLZ.Ordinary.induced_fixed_finrank` and `induced_character_levelUnit_explicit` give fixed dimensions and traces of level units.
* `SLZ.Ordinary.companionDistribution` defines the finite-on-each-test sum over the extensions of this one companion.
* `Representation/CompanionCentralSigns.lean`, commit `2a28132` on branch `claude/companion-central-signs`, proves central sign, central action and equal sign counts. Build that module before importing it.

## First deliverable

Create a standalone module such as `HarmonicAnalysis/CompanionCstar.lean`. Prove the Hilbert completion step for one companion induction:

1. Construct the completion of `datum m χ.V` using `pair`, and prove the canonical map is injective using positivity.
2. Extend the group action to continuous isometries on that completion using invariance of `pair`. Ensure the convention for the linear versus conjugate-linear variable is consistent with Mathlib.
3. Extend the `HeckeAction` to bounded operators on the completion, or explicitly prove the relevant integrated operators are bounded and agree with the smooth action on the dense subspace.
4. State the precise result obtained. If the action is merely a unitary representation, say so. Do not claim it factors through `C*_r(G)` without a reduced-norm bound or weak-containment proof.

Use existing Mathlib completion and isometry APIs. Avoid introducing quotient representations or new axioms just to force the result. If a general completion construction becomes an obstacle, prove a smaller reusable lemma about extending one isometry or one matrix coefficient, document the exact blocker, and leave an honest partial theorem.

## Follow-up investigation

After the completion result, investigate a route from compact induction and the proved Schur orthogonality relation to weak containment in the left regular representation. Check whether the target theorem is already available in Mathlib or requires an explicit coefficient embedding. Record the exact representation-theoretic statement and hypotheses. Do not assert that every square-integrable irreducible is automatically in the reduced spectrum without proving or citing an allowed theorem.

The longer-term (C^*)-algebra target is to connect the reduced group C*-algebra (C_r^*(G)) to the tempered dual, the canonical Plancherel weight to the direct integral, and each verified companion degree to an atomic mass. The principal-series density, spectral exhaustion and the full Fourier-Plancherel isometry are separate obligations.

## Verification and handoff

Build the new module and a clean project snapshot. Run `#print axioms` on each public theorem. Use no `sorry`, new axioms or native-decision shortcuts. Commit only the new module and any narrowly necessary import change. Report the commit, theorem names and hypotheses, build and axiom results, and whether the result reaches a unitary completion, weak containment, or a representation of `C*_r(G)`.
