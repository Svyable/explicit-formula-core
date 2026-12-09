# Piece (4): zero counting `N(T, χ) ≪ T log (qT)` — decomposition

Burner 3CORE (Dec 8, 2026). Target theorem: `zeroCount_bound` in
`ExplicitFormulaCore/Spec.lean` — unconditional (needs no GRH).

## The key lemma already exists

`AnalyticOnNhd.sum_divisor_le`
(`Analysis/Complex/JensenFormula.lean`): if `f` is analytic on the
closed ball of radius `R` around `c`, `f c ≠ 0`, and `‖f z‖ ≤ M` on the
sphere of radius `R`, then the number of zeros (counted with
multiplicity, via `divisor`) in the ball of radius `r < R` is at most
`log (M / ‖f c‖) / log (R / r)`.

This IS the Jensen estimate. The work of piece (4) is applying it to
the right function on the right disc with the right bound `M` — not
proving a new Jensen formula.

## Sub-lemmas, in dependency order

### (N1) The function: `completedLFunction χ` is entire (χ ≠ 1)

- `differentiable_completedLFunction` (in Mathlib,
  `DirichletContinuation.lean`): for `χ ≠ 1`, `completedLFunction χ`
  is differentiable everywhere, hence `AnalyticOnNhd` on any ball.
- For `χ = 1` (the ζ case): `completedLFunction` has the pole handled
  separately — use `LFunctionTrivChar₁` / the Riemann ξ-function, or
  count zeros of `LFunction χ` directly on a disc avoiding `s = 1`.
  The ζ case is a separate (easier, classical) application; do the
  non-principal case first.

### (N2) The disc: center `2`, radius `R = T + 2` (say), count in `r = T + 1`

- Zeros with `|Im ρ| ≤ T` and `0 < Re ρ < 1` lie in the disc centered
  at `2` of radius `r = T + 1` (since `|ρ - 2| ≤ 2 + T`... check the
  geometry: `|ρ - 2|² = (2 - Re ρ)² + (Im ρ)² ≤ 4 + T²`, so radius
  `√(T² + 4) ≤ T + 2`; take `r = T + 2`, `R = 2T + 4` to get
  `log (R/r) = log 2`).
- `divisor` counts with multiplicity; zeros are simple-or-not — the
  bound counts multiplicity, which is fine (an upper bound on the
  count with multiplicity is an upper bound on the count).

### (N3) The bound `M`: `log|completedLFunction χ|` on the circle

This is the real work. On `Re s = 2` (the right side of the disc),
`|LFunction χ s| ≤ ∑ 1/n² = π²/6` by absolute convergence
(`LSeriesSummable` / `LFunction_eq_LSeries`). The gamma factor in
`completedLFunction` needs Stirling-type bounds:
`log|Γ(s/2 + a)| ≪ |s| log |s|` on the circle. Mathlib's gamma bounds:
check `Complex.Gamma` estimates in
`Analysis/SpecialFunctions/Gamma/` — a Stirling bound may need to be
proved (standard: `log Γ(z)` via the integral representation or via
`Complex.Gamma`'s existing bounds). The functional equation
(`completedLFunction_one_sub`) transfers the bound from the right side
to the left side of the disc.

Estimated: the gamma/Stirling bounds are the only genuinely new
analysis in (4); everything else is assembly around `sum_divisor_le`.

### (N4) Assembly: `N(T, χ) ≤ C * T * log (qT)`

- `sum_divisor_le` with `r`, `R` as in (N2), `M` from (N3):
  count `≤ log(M/‖f 2‖) / log(R/r)`.
- `log M ≪ T log (qT)` (from (N3): the gamma factor contributes
  `T log T`, the `L`-factor contributes `log q` — the `q`-dependence
  enters through the gamma factor's `a` parameter / conductor).
- `‖f 2‖` is bounded below (away from 0) uniformly: `LFunction χ 2 ≠ 0`
  and the gamma factor at `s = 2` is an explicit nonzero constant.
- Divide by `log(R/r) = log 2` (constant).

## What is NOT needed for (4)

- No GRH (zero counting is unconditional — Jensen + functional equation).
- No Perron, no explicit formula.
- No argument principle (Jensen's inequality replaces it).
- No zero-density beyond the crude `T log (qT)` (the core needs only
  this; sharper zero-density is a different project).
