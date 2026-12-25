# Companion central signs

Claude owns the action of the center and the split of the extension count. Codex owns the first nonzero congruence level, its dimension, the project imports and the paper. The two proofs meet at the sign projections on the fixed spaces. This assignment takes priority over the earlier list in `ClaudePrompt.md`.

## Working directory

Use `/Users/t/Developer/personal/PadicPlancherelSL2-claude-signs`, branch `claude/companion-central-signs` from `a3d626e`. Work in `PadicPlancherelSL2/Representation/CompanionCentralSigns.lean` only. Import `PadicPlancherelSL2.Representation.CompanionAdmissibility` and use the namespace `PadicPlancherelSL2.SLZ.Ordinary`. Keep shared dependencies, the main checkout and the paper unchanged.

## Theorems to prove

1. For m ≥ 2 and χ in `Extension m`, put z = −I in `H m`. Define `centralSign m χ : ℂ` by evaluating χ at z. Prove its value is 1 or −1.
2. Prove that `(induced m χ).π (-1)` acts on every vector by this scalar. In the function model, commute the central element past the argument and apply left covariance. Deduce the action of (1 ± π(−I))/2 on every congruence fixed space. Keep this independent of any dimension calculation.
3. Prove that each sign occurs exactly 3·2^(m−2) times among the extensions at a fixed m. Use `extensionEquiv` and the nonidentity class of z in Hₘ/Kₘ. A finite dual character detecting this involution gives a twist exchanging the two fibers. Combine with `card_extension`. The expected counts per sign are 3 at m = 2 and 6 at m = 3. The argument excludes m = 1, where −I belongs to K₁.
4. If a target fails, record the precise obstruction and prove the valid parts. Do not assume packet multiplicities, a depth or a classification of all representations.

## Useful declarations

* `SLZ.neg_one_not_mem_congruence_two` and `SLZ.congruence_antitone` show that the class of z is nontrivial for m ≥ 2.
* `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` in `Mathlib.GroupTheory.FiniteAbelian.Duality` separates this element from the identity.
* `SLZ.SmoothCharacter.ev_left`, `ev_act` and `ext` provide the function model for `datum m χ`.

## Verification and handoff

Run `lake build PadicPlancherelSL2.Representation.CompanionCentralSigns`. Check `#print axioms` for every exported theorem. Use no placeholders, new axioms or native decision shortcuts. Commit only the verified module locally. Do not push or merge. Report the commit, names and hypotheses, build and axiom results, small-level checks and remaining gaps. If committing is blocked, leave the source in the worktree for Codex to integrate.
