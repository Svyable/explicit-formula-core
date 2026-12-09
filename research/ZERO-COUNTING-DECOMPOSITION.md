# Piece (4): zero counting `N(T, χ) ≪ T log (qT)` — decomposition

Burner 3CORE (Dec 8, 2026). Target theorem: `zeroCount_bound` in
`ExplicitFormulaCore/Spec.lean` — unconditional (needs no GRH).

**CORRECTIONS Dec 9 (N burner, firsthand audit in
`research/GAMMA-BOUNDS-AUDIT.md`; N0–N4 written-only in
`ExplicitFormulaCore/ZeroCounting.lean`, 748 lines, exactly one `sorry`:
`circle_bound`):**
1. **The factorwise circle bound in (N3) below is FALSE.** `Γ(s/2)`
   has poles at `s ∈ {0, -2, -4, …}` and the Jensen circle
   `|s - 2| = 2T + 4` passes essentially through them, so no uniform
   bound for `|gammaFactor|` on the circle exists. The trivial zeros
   of `L` cancel the poles in the product, so the completed function
   must be bounded **as a whole**, never factorwise. Correct
   architecture: boundary bounds on `Re s = 2` and `Re s = -1` +
   Phragmén–Lindelöf interpolation across the strip + functional-
   equation reflection for `Re z < -1`.
2. **Gamma bounds are NOT the only new analysis.** Mathlib has no
   Stirling / `log|Γ|` / `|Γ|` bounds at all — but full Stirling is
   not needed: the only gamma estimate the boundary bounds need is
   `|Γ(w)| ≤ 2` for `1 ≤ Re w ≤ 2` (Euler integral, written as
   `gamma_norm_le_two_of_re`). The real missing analysis is a **crude
   a-priori growth bound for the completed function in the strip
   `-1 ≤ Re s ≤ 2`** (to feed PL's `IsBigO` hypothesis) — it must come
   from the completed function's own Hurwitz theta-kernel Mellin
   definition, unscoped in detail (rough estimate: one burner,
   several hundred lines). That is the next bottleneck; burner N5 is
   on it.
3. `PhragmenLindelof.vertical_strip` EXISTS in Mathlib and is the
   right interpolation tool (three-lines needs boundedness on the
   whole unbounded strip, so it is not). `‖rootNumber χ‖ = 1` is NOT
   in Mathlib (only a doc comment); the file uses the crude
   `‖rootNumber χ‖ ≤ √N` as a hypothesis.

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

### (N3) The bound `M`: `log|completedLFunction χ|` on the circle — CORRECTED ARCHITECTURE (Dec 9)

This is the real work, and the first draft of it below is wrong — see
the correction note at the top of this file. The completed function
must be bounded **as a whole**: on `Re s = 2` (the right side of the
disc), `|LFunction χ s| ≤ ∑ 1/n² = π²/6` by absolute convergence
(`LSeriesSummable` / `LFunction_eq_LSeries`) and `|γ| ≤ 2` from the
Euler-integral bound `|Γ(w)| ≤ 2` for `1 ≤ Re w ≤ 2` (no Stirling
needed); on `Re s = -1` via the functional equation
(`completedLFunction_one_sub`) from the `Re s = 2` bound for `χ⁻¹`
plus the crude `‖rootNumber χ‖ ≤ √N`. Then interpolate across the
strip `-1 ≤ Re s ≤ 2` with `PhragmenLindelof.vertical_strip`, and
reflect with the functional equation for the part of the circle with
`Re z < -1`. The one genuinely missing input is the crude a-priori
growth bound for the completed function in the strip (to feed PL's
`IsBigO` hypothesis) — burner N5's target.

~~The gamma factor in `completedLFunction` needs Stirling-type bounds:
`log|Γ(s/2 + a)| ≪ |s| log |s|` on the circle. Mathlib's gamma bounds:
check `Complex.Gamma` estimates in
`Analysis/SpecialFunctions/Gamma/` — a Stirling bound may need to be
proved (standard: `log Γ(z)` via the integral representation or via
`Complex.Gamma`'s existing bounds). The functional equation
(`completedLFunction_one_sub`) transfers the bound from the right side
to the left side of the disc.~~

~~Estimated: the gamma/Stirling bounds are the only genuinely new
analysis in (4); everything else is assembly around `sum_divisor_le`.~~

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
