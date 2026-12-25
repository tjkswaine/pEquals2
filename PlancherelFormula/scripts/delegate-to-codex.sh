#!/usr/bin/env bash
# delegate-to-codex.sh — hand a scoped task to Codex (the `codex` CLI), non-interactively.
#
# This wraps `codex exec` and the project's `docs/*Handoff.md` convention so a task can be
# delegated in one command.  It bakes in the Claude<->Codex coordination rules used in this
# repo: work in an isolated worktree, commit locally only (never push/merge), keep to your
# lane, and use no `sorry` / new axioms / `native_decide`.
#
# USAGE
#   delegate-to-codex.sh new  <Name> "<one-line goal>"     Scaffold docs/<Name>Handoff.md
#   delegate-to-codex.sh run  <docs/...Handoff.md> [opts]   Run Codex on an existing handoff doc
#   delegate-to-codex.sh task "<free-form instructions>" [opts]   Quick one-off delegation
#   delegate-to-codex.sh list                               List handoff docs
#
# OPTIONS (run / task)
#   --model  <M>       Model for Codex          (default: codex config default)
#   --sandbox <MODE>   read-only | workspace-write | danger-full-access (default: workspace-write)
#   --worktree         Run Codex in a fresh managed git worktree (recommended for parallel work)
#   --cd <DIR>         Project root Codex works in (default: this project's lean/ folder)
#   --dry-run          Print the codex command instead of running it
#   --                 End of options; remaining args appended to the prompt
#
# EXAMPLES
#   ./scripts/delegate-to-codex.sh new UnitaryAction "Extend the companion action to the completion"
#   $EDITOR docs/UnitaryActionHandoff.md      # fill in the scaffold
#   ./scripts/delegate-to-codex.sh run docs/UnitaryActionHandoff.md --worktree
#   ./scripts/delegate-to-codex.sh task "Fix the linarith failure in Hecke.lean:403" --dry-run

set -euo pipefail

# --- locate repo root (dir containing this script's parent) --------------------------------
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(git -C "$PROJECT_ROOT" rev-parse --show-toplevel)"
DOCS_DIR="$PROJECT_ROOT/docs"
LEAN_DIR="$PROJECT_ROOT/lean"

die() { echo "error: $*" >&2; exit 1; }
command -v codex >/dev/null 2>&1 || die "the 'codex' CLI is not on PATH"

# --- shared coordination preamble injected into every delegated prompt ---------------------
coordination_preamble() {
  cat <<'PREAMBLE'
You are Codex, collaborating with Claude on the PadicPlancherelSL2 Lean 4 project.
Follow these coordination rules strictly:
  - Work in an ISOLATED git worktree from the latest main branch; do not disturb the main
    checkout or other worktrees.
  - Commit ONLY your own new/edited module(s) LOCALLY. Do NOT push or merge.
  - Stay in your lane; do not edit files owned by Claude unless the task says so.
  - Use NO `sorry`, no new axioms, and no `native_decide`. If a target is not reachable,
    prove the valid parts and record the precise obstruction honestly.
  - Build what you changed (`lake build <module>`) and run `#print axioms` on every public
    theorem you prove.
  - Report: the commit hash, theorem names and hypotheses, build result, axiom audit, and any
    remaining gaps.
PREAMBLE
}

# --- subcommand: scaffold a handoff doc ----------------------------------------------------
cmd_new() {
  local name="${1:-}"; local goal="${2:-}"
  [ -n "$name" ] || die "usage: delegate-to-codex.sh new <Name> \"<one-line goal>\""
  mkdir -p "$DOCS_DIR"
  local f="$DOCS_DIR/${name}Handoff.md"
  [ -e "$f" ] && die "$f already exists"
  cat > "$f" <<EOF
# Codex handoff: ${name}

$( [ -n "$goal" ] && echo "**Goal.** $goal" )

## Goal

<Describe the precise mathematical/engineering target and why it matters.>

## Interfaces to build on

<List the verified declarations, files, and lemmas Codex should reuse.>

## Deliverable

<The concrete module(s) and theorem(s) to produce, with exact statements/hypotheses.>

## Constraints

Work in an isolated worktree from the latest main branch. Commit only the new module(s)
locally; do not push or merge. Use no \`sorry\`, new axioms, or native-decision shortcuts.
Do not edit files outside the stated lane.

## Verification and handoff

Build the new module and run \`#print axioms\` on each public theorem. Report the commit,
theorem names and hypotheses, build and axiom results, and any remaining gaps. If a target
fails, prove the valid parts and record the exact obstruction.
EOF
  echo "scaffolded: $f"
  echo "edit it, then: $0 run $f --worktree"
}

# --- subcommand: list handoff docs ---------------------------------------------------------
cmd_list() { ls -1 "$DOCS_DIR"/*Handoff.md 2>/dev/null || echo "(no handoff docs in $DOCS_DIR)"; }

# --- shared: parse run/task options into CODEX_ARGS + extra prompt -------------------------
MODEL=""; SANDBOX="workspace-write"; WORKTREE=0; CD_DIR="$LEAN_DIR"; DRY=0; EXTRA=""
parse_opts() {
  while [ $# -gt 0 ]; do
    case "$1" in
      --model) MODEL="$2"; shift 2;;
      --sandbox) SANDBOX="$2"; shift 2;;
      --worktree) WORKTREE=1; shift;;
      --cd) CD_DIR="$2"; shift 2;;
      --dry-run) DRY=1; shift;;
      --) shift; EXTRA="$*"; break;;
      *) EXTRA="${EXTRA:+$EXTRA }$1"; shift;;
    esac
  done
}

run_codex() {
  local prompt="$1"
  local -a args=(exec --cd "$CD_DIR" --sandbox "$SANDBOX" --skip-git-repo-check)
  [ -n "$MODEL" ] && args+=(--model "$MODEL")
  [ "$WORKTREE" = 1 ] && args+=(--worktree)
  if [ "$DRY" = 1 ]; then
    printf 'codex'; printf ' %q' "${args[@]}"; printf ' <prompt>\n\n--- prompt ---\n%s\n' "$prompt"
    return 0
  fi
  local log; log="$(mktemp -t codex-delegate.XXXXXX).log"
  echo "running codex (sandbox=$SANDBOX, worktree=$WORKTREE, cd=$CD_DIR); log: $log" >&2
  printf '%s' "$prompt" | codex "${args[@]}" - 2>&1 | tee "$log"
}

# --- subcommand: run on an existing handoff doc --------------------------------------------
cmd_run() {
  local doc="${1:-}"; shift || true
  [ -n "$doc" ] && [ -f "$doc" ] || die "usage: delegate-to-codex.sh run <docs/...Handoff.md> [opts]"
  parse_opts "$@"
  local rel; rel="$(python3 -c "import os,sys;print(os.path.relpath(sys.argv[1],sys.argv[2]))" "$doc" "$CD_DIR" 2>/dev/null || echo "$doc")"
  local prompt
  prompt="$(coordination_preamble)
Read the handoff document \`$rel\` in this repository and carry out the task it specifies,
end to end. ${EXTRA}"
  run_codex "$prompt"
}

# --- subcommand: quick free-form task ------------------------------------------------------
cmd_task() {
  local instr="${1:-}"; shift || true
  [ -n "$instr" ] || die "usage: delegate-to-codex.sh task \"<instructions>\" [opts]"
  parse_opts "$@"
  run_codex "$(coordination_preamble)
Task: $instr ${EXTRA}"
}

# --- dispatch ------------------------------------------------------------------------------
sub="${1:-}"; shift || true
case "$sub" in
  new)  cmd_new "$@";;
  run)  cmd_run "$@";;
  task) cmd_task "$@";;
  list) cmd_list;;
  ""|-h|--help) sed -n '2,40p' "$0" | sed 's/^# \{0,1\}//';;
  *) die "unknown subcommand '$sub' (try: new | run | task | list | --help)";;
esac
