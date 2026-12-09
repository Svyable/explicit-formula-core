# Gamma-bounds audit for zero counting (3CORE-2, N burner)

Burner 3CORE-2 (Dec 8, 2026). Mathlib rev `0653561`, toolchain
`leanprover/lean4:v4.35.0-rc2`. Every claim below was checked firsthand
by reading the Mathlib sources in
`~/workspace/erdos-cook/erdos-514/.lake/packages/mathlib/Mathlib/`
(the paths below are relative to that checkout). Nothing in this audit
was Lean-checked: an execution-risk flag blocks `lake`/`lean`/`git` in
this cell, so the audit is source-reading, not elaboration.

## Verdict in one paragraph

Mathlib has **no Stirling formula, no `log|Γ|` bound, and no
`|Γ|` bound on vertical lines or large discs** — the whole
`Analysis/SpecialFunctions/Gamma/` directory is definitions, functional
equations, and real-line convexity. But a full Stirling formula is
**not needed** for zero counting: the only gamma estimate the boundary
bounds need is `|Γ(w)| ≤ 2` for `1 ≤ Re w ≤ 2`, which follows from the
Euler integral in ~30 lines (`gamma_norm_le_two_of_re` in
`ExplicitFormulaCore/ZeroCounting.lean`, written-only). The gamma
bounds are therefore **not the bottleneck**. The real missing analysis
is a crude growth bound for the *completed* function in the strip
(see §5), and the decomposition doc's plan for the circle bound is
wrong in a second, independent way (see §4).

## 1. What Mathlib has (gamma)

| Item | Location | Exact content |
|---|---|---|
| `Complex.Gamma`, Euler integral | `Analysis/SpecialFunctions/Gamma/Basic.lean` | `Gamma_eq_integral {s : ℂ} (hs : 0 < s.re) : Gamma s = GammaIntegral s`, `GammaIntegral s = ∫ x in Ioi 0, exp(-x) * x^(s-1)`; `Gamma_add_one (s) (h : s ≠ 0) : Gamma (s+1) = s * Gamma s`; `Gamma_one`, `Gamma_nat_eq_factorial` |
| Real gamma integral values | `Basic.lean:465` | `Real.integral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∫ x in Ioi 0, x^(a-1) * exp(-r*x) = Real.Gamma a / r^a` (statement form as read; RHS to be re-confirmed at elaboration) |
| `∫₀^∞ e^{-x} dx = 1` | used at `Basic.lean:132` | `integral_exp_neg_Ioi_zero` |
| Vanishing / nonvanishing | `Gamma/Beta.lean:448,454` | `Complex.Gamma_eq_zero_iff (s : ℂ) : Gamma s = 0 ↔ ∃ m : ℕ, s = -m`; `Complex.Gamma_ne_zero_of_re_pos {s} (hs : 0 < s.re) : Gamma s ≠ 0` |
| Reflection, duplication | `Gamma/Beta.lean` | `Complex.Gamma_mul_Gamma_one_sub` (reflection), `Complex.Gamma_mul_Gamma_add_half` (Legendre duplication) |
| Real log-convexity | `Gamma/BohrMollerup.lean` | `Real.convexOn_log_Gamma : ConvexOn ℝ (Ioi 0) (log ∘ Gamma)`; `BohrMollerup.tendsto_logGammaSeq` (limit formula for `log Γ` on `ℝ_{>0}`); `log_doublingGamma_eq`. All real-line only. |
| Digamma | `Gamma/Digamma.lean` | `digamma = logDeriv Gamma`, recurrence, reflection — no bounds. |
| Deligne factors | `Gamma/Deligne.lean` | `Complex.Gammaℝ s = π^(-s/2) * Gamma (s/2)` (`Gammaℝ_def`); `Gammaℝ_ne_zero_of_re_pos`; `Gammaℝ_add_two`; `Gammaℝ_mul_Gammaℝ_add_one` (doubling); reflection forms `Gammaℝ_one_sub_mul_Gammaℝ_one_add`, `inv_Gammaℝ_one_sub`, `inv_Gammaℝ_two_sub`. |
| Norm of `x^y` | `Analysis/SpecialFunctions/Pow/Real.lean` | `Complex.norm_cpow_eq_rpow_re_of_pos (hx : 0 < x) (y : ℂ) : ‖(x:ℂ)^y‖ = x^(y.re)` (used in `Basic.lean` as `Complex.norm_cpow_eq_rpow_re_of_pos hx ρ`). |

## 2. What Mathlib does NOT have (gamma) — verified by reading the directory

* No file `Gamma/Bounds.lean` or `Gamma/Stirling.lean` (the directory
  is `Basic, Beta, BohrMollerup, Deligne, Deriv, Digamma` only).
* No Stirling formula for `log Γ(z)` or `Γ(z)` in any sector.
* No bound of the form `‖Gamma w‖ ≤ …` or `|log ‖Gamma w‖| ≤ …`
  anywhere in Mathlib (whole-tree grep for `Gamma` + norm/`≤`
  returns only integral-convergence internals and the Bohr–Mollerup
  log-convexity on `ℝ_{>0}`).
* No `logGamma` for complex arguments, no asymptotic expansion.

## 3. The gamma estimate that IS needed, and its build route

Needed (only): an upper bound for `|Γ(w)|` with `Re w ∈ [1, 2]`
(arising as `w = s/2` or `(s+1)/2` at `Re s = 2`), and the same bound
is what the `Re s = -1` boundary bound consumes indirectly through
the `Re s = 2` bound for `χ⁻¹`.

Route (elementary, no Stirling), as written in
`gamma_norm_le_two_of_re` (`ZeroCounting.lean`, written-only):

1. `Complex.Gamma_eq_integral` (`Re w > 0`): `Γ(w) = ∫₀^∞ e^{-x} x^{w-1} dx`.
2. Norm inside: `‖e^{-x} x^{w-1}‖ = e^{-x} · x^{Re w - 1}` via
   `Complex.norm_cpow_eq_rpow_re_of_pos` (this is the only norm
   computation; it is the same one `Basic.lean` already uses).
3. For `x > 0` and exponent `a = Re w - 1 ∈ [0, 1]`: `x^a ≤ 1 + x`
   (split at `x = 1`: `x^a ≤ 1` for `x ≤ 1`, `x^a ≤ x` for `x ≥ 1`,
   via `Real.rpow_le_one_of_le_one` / `Real.rpow_le_self_of_le_one`).
4. `∫₀^∞ e^{-x}(1+x) dx = ∫₀^∞ e^{-x} dx + ∫₀^∞ x e^{-x} dx = 1 + 1 = 2`,
   from `integral_exp_neg_Ioi_zero` and
   `Real.integral_rpow_mul_exp_neg_mul_Ioi` at `a = 2, r = 1`
   (giving `Γ(2) = 1`).

Estimated size: ~40 lines of Lean, all from lemmas listed in §1.
Status: written in `ZeroCounting.lean`, NOT elaborated (see header).

What about `log|Γ|` on a large disc / vertical line (the thing the
decomposition doc asked for)? It is **not needed in that form**: the
Jensen argument only ever evaluates the completed function on the two
vertical lines `Re s = 2` and `Re s = -1` and interpolates between
them. A general Stirling bound `log|Γ(s/2 + a)| ≪ |s| log |s|` on the
circle would be the wrong tool even if it existed (see §4).

## 4. Correction 1: the factorwise circle bound is false

The decomposition doc's (N3) says: bound `log|completedLFunction χ|`
on the circle by bounding `L` and the gamma factor separately, using
Stirling for the gamma factor. That cannot work as stated:

* `gammaFactor χ s = Gammaℝ s` (even) or `Gammaℝ (s+1)` (odd), i.e.
  `π^{-s/2} Γ(s/2)` up to a shift. `Γ(s/2)` has poles at
  `s ∈ {0, -2, -4, …}` (even case; odd case shifted by 1).
* The Jensen circle is `|s - 2| = 2T + 4`. It passes through the real
  point `s = -2T - 2`, and the pole at `s = -2n` with `n ≈ T+1`
  satisfies `|-2n - 2| = 2n + 2 ≈ 2T + 4`: for integer-ish `T` a pole
  lies essentially **on** the circle. No uniform bound for
  `|gammaFactor|` on the circle exists; `log|γ|` is unbounded there.
* The product is still fine: `L(s, χ)` has trivial zeros at exactly
  those points (even `χ`: `s = 0, -2, -4, …`), cancelling the gamma
  poles, and `completedLFunction χ` is entire. So the bound must be
  proved for the completed function **as a whole**, never factorwise
  on the circle.

Correct architecture (as sketched in the `circle_bound` comment in
`ZeroCounting.lean`):

* Boundary bounds (proved in `ZeroCounting.lean`, written-only):
  `‖completed χ s‖ ≤ π²/3` on `Re s = 2` (Dirichlet series +
  §3 gamma bound) and `‖completed χ s‖ ≤ N²·π²/3` on `Re s = -1`
  (functional equation `IsPrimitive.completedLFunction_one_sub` +
  the `Re s = 2` bound for `χ⁻¹` + the crude `‖rootNumber χ‖ ≤ √N`).
* Interpolate across the strip `-1 ≤ Re s ≤ 2` with
  `PhragmenLindelof.vertical_strip` (exists — see §6), giving
  `‖completed χ z‖ ≤ N²·π²/3` throughout the strip.
* The circle is not contained in the strip (`Re z` goes down to
  `-2T-2`), so the strip bound alone does not finish the job: for
  the part of the circle with `Re z < -1`, reflect with the functional
  equation to `Re (1-z) > 2`, where the `Re s = 2` boundary bound
  applies up to the conductor factor `N^{1/2 - Re z}`, contributing
  `O(T log N)` to `log M`. Assembling the two pieces into the stated
  `exp (K * T * log (N*T))` form (numerology: `K = 3` works) is
  unwritten; it lives inside the `circle_bound` sorry.

## 5. Correction 2: the real missing analysis is the strip growth bound

The Phragmén–Lindelöf step in §4 needs one input that is neither in
this file nor in Mathlib in ready form: a crude a-priori growth bound
for the completed function in the strip, e.g.

```
‖completedLFunction χ z‖ ≤ C * (1 + ‖z‖)^A    for -1 ≤ Re z ≤ 2
```

(or any bound implying the `IsBigO` hypothesis of
`PhragmenLindelof.vertical_strip`, i.e.
`completed =O[·] exp (B * exp (c * |Im z|))` for some `c < π/3`).
A polynomial bound implies it immediately, since `exp` dominates any
polynomial.

Why this cannot be proved factorwise: in the strip, `γ` blows up near
its poles while `L` has trivial zeros there; a bound for `L` and a
bound for `γ` do not combine into a bound for the product. The growth
bound must come from the completed function's **own definition**:

* `ZMod.completedLFunction` is defined via `completedHurwitzZetaEven`
  / `completedHurwitzZetaOdd` (`ZMod.lean:295`, `completedLFunction_def_even/odd`),
  which are Mellin transforms of Jacobi theta kernels
  (`HurwitzZetaEven.lean`, importing `JacobiTheta.Bounds`).
* Candidate route: bound the Mellin integral directly using the theta
  bounds, giving a crude `exp (O(|s| log |s|))` (or polynomial)
  bound for the completed Hurwitz zeta functions, hence for the
  completed L-function. This route is **unscoped in detail**: it
  needs a first reading of `HurwitzZetaEven.lean` (Mellin
  representation), `MellinEqDirichlet.lean`, and
  `JacobiTheta/Bounds.lean`. Rough estimate: one burner, several
  hundred lines — flagged as an estimate, not a measurement.
* Alternatives considered and rejected: Hadamard three-lines
  (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`,
  exists) needs `BddAbove` of `‖completed‖` on the *whole unbounded*
  closed strip, which a polynomial bound does not give — so PL
  (`vertical_strip`), not three-lines, is the right tool. A
  Jensen-bootstrap (bound `L` in the strip from zero counting, then
  use it to count zeros) is circular at this stage.

Scope summary for (N3) as a whole:

| Sub-piece | Status |
|---|---|
| Gamma bound `\|Γ(w)\| ≤ 2`, `Re w ∈ [1,2]` | Written (`gamma_norm_le_two_of_re`), elementary, ~40 lines |
| `‖L‖ ≤ π²/6` on `Re s = 2` | Written (`LFunction_norm_le_on_re_two`), Dirichlet series + Basel |
| `‖γ‖ ≤ 2` on `Re s = 2` | Written (`gammaFactor_norm_le_on_re_two`), from §3 + `‖π^{-s/2}‖ ≤ 1` |
| `‖completed‖ ≤ π²/3` on `Re s = 2` | Written (`completedLFunction_norm_le_on_re_two`) |
| `‖completed‖ ≤ N²π²/3` on `Re s = -1` | Written (`completedLFunction_norm_le_on_re_neg_one`), FE + crude `‖rootNumber‖ ≤ √N` |
| Crude growth bound for `completed` in the strip | **MISSING — the bottleneck**; route via Hurwitz theta Mellin, unscoped |
| PL interpolation + FE reflection + assembly to `exp (K·T·log(NT))` | Unwritten; lives in the `circle_bound` sorry |

## 6. What Mathlib has that the inventory/decomposition did NOT record

* `PhragmenLindelof.vertical_strip`
  (`Analysis/Complex/PhragmenLindelof.lean`): for `f` differentiable
  on the open vertical strip `{a < Re z < b}`, continuous on its
  closure, with `f =O[·] exp (B * exp (c * |Im z|))` for some
  `c < π/(b-a)`, and `‖f‖ ≤ C` on both boundary lines, `‖f z‖ ≤ C`
  on the closed strip. This is exactly the interpolation tool (N3)
  needs; the earlier specs did not list it.
* `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`
  (`Analysis/Complex/Hadamard.lean`): three-lines theorem, but it
  needs boundedness on the whole strip (see §5 — not the right tool
  here).
* `MeromorphicOn.divisor` and `AnalyticOnNhd.divisor_apply`
  (`Analysis/Meromorphic/Divisor.lean`): the divisor is
  `(meromorphicOrderAt f z).untop₀` on the domain, and for analytic
  `f` it is `((analyticOrderAt f z).map (↑)).untop₀`. Finite support
  on compacts via `(divisor f U).finiteSupport`.
* `AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected`
  and `eqOn_zero_of_preconnected_of_frequently_eq_zero`
  (`Analysis/Analytic/IsolatedZeros.lean`): the isolated-zeros input
  for finiteness (used in `LZeros_finite_of_isCompact`).

## 7. Other verified facts used by `ZeroCounting.lean`

* `DirichletCharacter.differentiable_completedLFunction`
  (`DirichletContinuation.lean:250`): `χ ≠ 1 → Differentiable ℂ (completedLFunction χ)`.
* `DirichletCharacter.completedLFunction_one_sub`
  (`DirichletContinuation.lean:284`, namespace `IsPrimitive`):
  `completed χ (1-s) = N^(s-1/2) * rootNumber χ * completed χ⁻¹ s`
  for primitive `χ`. Note the root number is stated to have absolute
  value 1 in the doc comment, but **no Mathlib lemma
  `‖rootNumber χ‖ = 1` was found**; `ZeroCounting.lean` uses only the
  crude `‖rootNumber χ‖ ≤ √N` (as a hypothesis, with the intended
  proof being the triangle inequality on the Gauss-sum definition).
* `DirichletCharacter.LFunction_ne_zero_of_one_le_re`
  (`Nonvanishing.lean:400`): `L(χ, s) ≠ 0` for `Re s ≥ 1` (except
  `χ = 1, s = 1`).
* `DirichletCharacter.LFunction_eq_completed_div_gammaFactor`
  (`DirichletContinuation.lean:259`).
* `AnalyticOnNhd.sum_divisor_le` (`JensenFormula.lean:389`): exact
  signature `0 < |r| → |r| < |R| → 1 ≤ M → AnalyticOnNhd ℂ f
  (closedBall c |R|) → f c ≠ 0 → (∀ z ∈ sphere c |R|, ‖f z‖ ≤ M) →
  ∑ᶠ u, divisor f (closedBall c |r|) u ≤ log (M / ‖f c‖) / log (R / r)`.
* Geometry check: `|ρ - 2|² = (2 - Re ρ)² + (Im ρ)² ≤ 4 + T²` for
  `0 < Re ρ < 1`, `|Im ρ| ≤ T`, so `|ρ - 2| ≤ √(T²+4) ≤ T+2` — the
  doc's arithmetic is correct; `ZeroCounting.lean` uses the shorter
  triangle bound `‖ρ-2‖ ≤ |Re ρ - 2| + |Im ρ| ≤ 2 + T` instead.
  Radii: `r = T+2`, `R = 2T+4`, so `R/r = 2` and `log (R/r) = log 2`.
