# PadicPlancherelSL2

A [Lean 4](https://leanprover.github.io/) + [Mathlib](https://github.com/leanprover-community/mathlib4)
project working towards a formalisation of the **Plancherel formula for
`SL₂(ℚ_p)`**.

## The goal

For every locally constant, compactly supported `f : SL₂(ℚ_p) → ℂ`,

$$
  f(1) \;=\; \int_{\widehat{G}_{\mathrm{temp}}} \Theta_\pi(f)\, d\mu_{\mathrm{Pl}}(\pi)
        \;=\; \sum_{\pi \in \mathrm{disc}} d(\pi)\,\Theta_\pi(f)
            + \int_{\widehat{T}} \Theta_{I(\chi)}(f)\, \mu(\chi)\, d\chi,
$$

expanding the functional `f ↦ f(1)` over the tempered dual against the Plancherel
measure: a continuous part on the unitary principal series (density `γ|c(χ)|⁻²`)
plus point masses at the discrete series (Steinberg + supercuspidals) weighted by
their formal degrees.

## Layout

| Module | Content |
| --- | --- |
| `PadicPlancherelSL2/Basic.lean` | Overview and roadmap. |
| `GroupTheory/SL2.lean` | `G = SL₂(ℚ_p)` as a td-lc topological group. |
| `GroupTheory/Subgroups.lean` | `K`, Borel `B`, torus `T`, unipotent `N`; Iwasawa & Cartan. |
| `HarmonicAnalysis/Hecke.lean` | Haar measure, Hecke algebra `C_c^∞(G)`, convolution. |
| `Representation/PrincipalSeries.lean` | Smooth reps, normalised induction, principal series. |
| `Representation/Tempered.lean` | Tempered dual, discrete series, formal degree, characters. |
| `Plancherel/Formula.lean` | Plancherel measure and the main statement. |

Every mathematical target is an explicit `sorry` (or a placeholder `def`/`theorem`
whose intended type is stated in its docstring). The file set is kept compiling, so
the outstanding work is exactly the set of `sorry`s.

## Building

```sh
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
```

Requires the Lean toolchain pinned in `lean-toolchain` (installed automatically by
[`elan`](https://github.com/leanprover/elan)).
