# Plancherel Formula for `SL₂(ℚ_p)`

This project develops a Lean formalization and the paper source
`planchform_paper1.tex` about the Plancherel formula for `SL₂(ℚ₂)`.

## Structure

- `lean/` — the Lean 4 and Mathlib Lake package.
- `tex/` — the paper source and its current PDF.
- `docs/` — project plans and collaboration notes.
- `scripts/` — project helper scripts.

## Build the Lean project

```sh
cd PlancherelFormula/lean
lake exe cache get
lake build
```

The required Lean version is pinned in `lean/lean-toolchain`.

## Build the paper

```sh
cd PlancherelFormula/tex
latexmk -pdf -interaction=nonstopmode -halt-on-error planchform_paper1.tex
```
