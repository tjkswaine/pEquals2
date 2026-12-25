/-
Copyright (c) 2026 Terence Swaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Swaine
-/
import Mathlib

/-!
# The Plancherel Formula for `SL₂(ℚ_p)`

This project works towards a formalisation of the **Plancherel formula** for the
`p`-adic group `G = SL₂(ℚ_p)`.  Informally, for every locally constant,
compactly supported function `f : G → ℂ`,
$$
  f(1) \;=\; \int_{\widehat{G}_{\mathrm{temp}}} \Theta_\pi(f)\, d\mu_{\mathrm{Pl}}(\pi),
$$
where the integral is over the **tempered dual** `Ĝ_temp`, `Θ_π` is the
Harish–Chandra character distribution of the tempered representation `π`, and
`μ_Pl` is the **Plancherel measure**.

For `SL₂(ℚ_p)` the tempered dual decomposes into:

* the **unitary principal series** `π(χ)`, `χ` a unitary character of the maximal
  torus `T ≅ ℚ_p^×`, contributing a continuous part of the Plancherel measure
  whose density is expressed through Harish–Chandra's `c`-function;
* the **discrete series**: the Steinberg (special) representation and the
  supercuspidal representations, each contributing a point mass equal to its
  **formal degree**.

## Roadmap (module map)

* `GroupTheory.SL2`        — `G = SL₂(ℚ_p)` as a topological, totally
                             disconnected, locally compact group.
* `GroupTheory.Subgroups`  — maximal compact `K = SL₂(ℤ_p)`, Borel `B`,
                             torus `T`, unipotent `N`; Iwasawa & Cartan
                             decompositions.
* `HarmonicAnalysis.Hecke` — Haar measure, the Hecke algebra
                             `H(G) = C_c^∞(G)` of locally constant compactly
                             supported functions, convolution.
* `Representation.PrincipalSeries` — normalised parabolic induction,
                             the (unitary) principal series.
* `Representation.Tempered`        — tempered dual, matrix coefficients,
                             formal degree of discrete series.
* `Plancherel.Formula`     — the Plancherel measure and the main statement.

Every `theorem`/`def` marked `sorry` is an explicit mathematical target; the
file set is kept compiling so that the remaining content is exactly the `sorry`s.
-/

namespace PadicPlancherelSL2

end PadicPlancherelSL2
