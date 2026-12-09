# E-TRACE-ZINT — zeta interval zero count (`zetaIntervalZeroCountBound`)

Burner: 3CORE-2 ZINT. Repo `Svyable/explicit-formula-core`, branch `3core-2/zeta`,
Lean v4.35.0-rc2, Mathlib rev 0653561. Date: Wed 2026-12-09.
Only file written: `ExplicitFormulaCore/ZetaInterval.lean` (1250 lines) + this trace.
No other file modified; no git commands run; `ExplicitFormulaCore/Residue.lean`
untouched.

## Target

`zetaIntervalZeroCountBound` (def in `ZetaBound.lean` ~line 408):

```
∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
  ((∑ᶠ u, MeromorphicOn.divisor zetaXi (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
    ≤ K * Real.log (|t| + 2)
```

**Verdict: PROVED.** Theorem `ExplicitFormulaCore.zetaIntervalZeroCountBound_proved`
in `ExplicitFormulaCore/ZetaInterval.lean`, exit 0, `#print axioms` =
`[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom` in the file.
Explicit constant: `K = (log 11232 / log 2 + 3) / log (5/4)`.
This discharges `zetaXiLogDerivOffLineBound` (via the differentiated
Poisson–Jensen assembly from Z2 + this count) and hence, via the already-proved
`zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`, the pole-subtracted off-line
bound `zetaLogDerivOffLineBound` for ζ — zeta gap part 1 closes. Zeta gap part 2
(rectangle identity + residue/zero-sum route) is a separate target, not done here.

## Route (why the naive Jensen fails, and the route that worked)

The hard point from `E-TRACE-ZETA.md`: Jensen from the wide sup bound Z2
(`‖zetaXi z‖ ≤ 200·(|Im|+2)⁴`) alone loses `(π/4)|t|`, because
`‖zetaXi (2+it)‖` is exponentially small (the `Γℝ` factor decays
`e^{-(π/4)|t|}`). Moving the centre right does NOT fix this: the `Γℝ` factor
decays at any centre, and a decaying sup bound for `zetaXi` is equivalent to
ζ-convexity.

Route adopted — the χ ≠ 1 convexity route from `LogDeriv.lean` (B2 → D1),
transferred to the **pole-removed zeta function**
`g(s) = zetaPoleRemoved s = (s-1)·ζ(s)` for `s ≠ 1`, `g(1) = 1`:
`g` is entire, has the same zeros as ζ in the strip, `‖g(2+it)‖ ≥ 1/4`
(Dirichlet series, `LFunction_norm_ge_quarter_of_re_eq_two`), and satisfies a
polynomial convexity bound on `−1 ≤ Re ≤ 2` by three-lines on
`g(z)·(z+2)^(-5/2)`, exactly as in `LFunctionConvexityBound_of_primitive`.
Jensen for `g` then gives the interval count for `g`; a divisor transfer moves
it to `zetaXi` (on the disc, `zetaXi = (s·Γℝ s)·g` except at `s = 0`, where
both functions are nonzero, and `s·Γℝ s` is analytic and nonzero at every
point of the disc except `0`).

## Pieces (all proved, exit 0)

### Part 1 — `g` is entire (`/tmp/zint1.log`, exit 0)
- `zetaPoleRemoved` (noncomputable def), `zetaPoleRemoved_eq_of_ne_one`,
  `zetaPoleRemoved_one`.
- `differentiableAt_zetaPoleRemoved_of_eq_one`: at `s = 1` via EventuallyEq to
  `(s−1)·zetaReg s + 1/Γℝ s` on `ball 1 1` (using `zetaReg_eq` from ZetaBound,
  `Complex.Gammaℝ_one`, `Filter.EventuallyEq.differentiableAt_iff`).
- `differentiableAt_zetaPoleRemoved_of_ne_one`, `differentiable_zetaPoleRemoved`,
  `zetaPoleRemoved_analyticOnNhd`, `zetaPoleRemoved_zero : g 0 = 1/2` (via
  `riemannZeta_zero`), `zetaPoleRemoved_zero_ne_zero`.

### Part 2 — boundary bounds (`/tmp/zint4.log`, exit 0)
- `riemannZeta_norm_le_on_re_neg_one`:
  `‖ζ z‖ ≤ (π²/6)·π^(-3/2)·(|z.im|+2)^(3/2)` for `z.re = −1`. Via the
  functional equation `ζ(z) = Γℝ(1−z)/Γℝ(z)·ζ(1−z)` from
  `completedRiemannZeta_one_sub` + `riemannZeta_def_of_ne_zero`; ratio norm via
  `gamma_ratio_even`; `‖ζ(1−z)‖ ≤ π²/6` from `LFunction_norm_le_of_two_le_re`
  + `LFunction_modOne_eq`.
- `zetaPoleRemoved_norm_le_on_re_neg_one`,
  `zetaPoleRemoved_norm_le_on_re_two`
  (`‖g z‖ ≤ (π²/6)·‖z−1‖` on `Re = 2`, Dirichlet series).

### Part 3 — convexity, three-lines (`/tmp/zint10.log`, exit 0)
- `zetaPoleRemoved_mul_cpow_norm_le_of_mem_strip` (crude bound):
  `‖g(z)·(z+2)^(-5/2)‖ ≤ 8·exp(200·exp|z.im|)` for `−1 < Re z < 2`,
  `1 ≤ |z.im|`. Ingredients: `‖Λ z‖ ≤ 7` (from
  `completedRiemannZeta₀_norm_le_strip`, `π² ≤ 10`, `‖1/z‖, ‖1/(1−z)‖ ≤ 1`);
  gamma lower bound from `gamma_norm_ge_of_mem_strip` at `u = z/2`;
  `‖z−1‖ ≤ (3R)^R` with `R = |t|+5`; `hnum` assembling
  `28π·exp(π|t|/2)·((3R)^R)² ≤ exp(200·exp|t|)`.
- `zetaPoleRemoved_mul_cpow_isBigO_strip` (D3 analogue, c = 1, B = 200).
- `zetaPoleRemovedConvexityBound` (def Prop) and
  `zetaPoleRemoved_norm_le_strip`: `‖g z‖ ≤ 216·(|Im z|+2)^(5/2)` on
  `−1 ≤ Re z ≤ 2` (boundary constant 36, final C = 216, A = 5/2).
  `DiffContOnCl` copied from the L proof with `g` in place of L; Re = 2
  boundary via `‖z−1‖ ≤ ‖z+2‖`; Re = −1 boundary via
  `Cneg = (π²/6)·π^(-3/2) ≤ 2`, `(|t|+2)/‖z+2‖ ≤ 3`, `3^(5/2) = 9√3 ≤ 18`;
  conclusion via `PhragmenLindelof.vertical_strip`,
  `‖z+2‖ ≤ 2(|t|+2)`, `2^(5/2) = 4√2 ≤ 6`.
- `zetaPoleRemovedConvexityBound_proved` is now a wrapper around the strip
  theorem (see the "witness recovery" error below for why the order flipped).

### Part 4 — Jensen for `g` and the interval count (`/tmp/zint14.log`, exit 0)
- `zetaPoleRemoved_centre_norm_ge_quarter`: `‖g(2+it)‖ ≥ 1/4`.
- `divisor_sum_zetaPoleRemoved_le_of_sup_bound`: Jensen for `g` (mirror of
  `divisor_sum_le_of_sup_bound`), divisor count `≤ log(4M)/log(5/4)`, via
  `AnalyticOnNhd.sum_divisor_le` (centre `2+it`, r = 2, R = 5/2).
- `zetaPoleRemoved_interval_zero_count`: sup bound on the sphere packaged as
  `M = 2808·(|t|+2)^3` (strip part: `216·(5/2)^(5/2)·X^(5/2) ≤ 216·13·X^3`;
  `Re > 2` part: `‖g‖ ≤ 2·‖z−1‖ ≤ 8X ≤ 8X^3`), then
  `log(4M) ≤ (log 11232/log 2 + 3)·log X` using `log X ≥ log 2 > 0`.

### Part 5 — divisor transfer `zetaXi` ↔ `g` (`/tmp/zint14.log`, exit 0)
- `zetaXi_zero : zetaXi 0 = 1`.
- `gammaR_ne_zero_of_mem_closedBall_two`: `Γℝ u ≠ 0` on the disc for `u ≠ 0`
  (bad points `u/2 = −m` have `Re u = −2m ≤ 0`, forcing `m = 0`, hence `u = 0`).
- `differentiableAt_gammaR_of_re_gt_neg_one`: `Γℝ` differentiable at `s` with
  `−1 < Re s`, `s ≠ 0` (via `Complex.Gammaℝ_def`, `DifferentiableAt.const_cpow`,
  `Complex.differentiableAt_Gamma`).
- `zetaXi_analyticOrderAt_eq_zetaPoleRemoved`: order equality at every disc
  point — at `u = 0` both orders are 0 (both functions nonzero); at `u ≠ 0`
  via `analyticOrderAt_congr` + `analyticOrderAt_mul` with factor
  `s·Γℝ s` (analytic at `u` via
  `Complex.analyticAt_iff_eventually_differentiableAt`, nonzero at `u`).
- `zetaXi_divisor_eq_zetaPoleRemoved_divisor`: divisor equality at every point
  (outside the disc both divisors are 0 by `MeromorphicOn.divisor_def`).
- `zetaIntervalZeroCountBound_proved`: the target, via `finsum_congr`.

## Lean errors and fixes

### Pre-compaction (from the session summary; logs `/tmp/zint1.log`–`/tmp/zint8.log`)
- `lake` not on PATH (exit 127). Fix: `export PATH="$HOME/.elan/bin:$PATH"`.
- `Complex.cpow_ne_zero` does not exist. Fix: `Complex.cpow_ne_zero_iff.mpr (Or.inl …)`.
- `Γ(z/2) ≠ 0` side goal: needs `∀ m, z/2 ≠ −↑m`, proved from Re = −1/2 by
  `congrArg re` + `simpa` + a `2*m = 1` in ℕ contradiction via `omega`.
- `hFE` (functional-equation norm identity): `field_simp`/`linear_combination`
  failed. Fix: `rw [div_mul_eq_mul_div, eq_div_iff hΓz, mul_comm …]; exact hΛ.symm`.
- `hpi32` (`π^(-3/2)` ratio): fix via `← Real.rpow_sub`.
- `hz1 : z ≠ 1` proofs: `simp at hz` fails; `norm_num at hz` works.
- `hpre`: needs explicit `(z−1).re = −2` via `simp` + `rw [hz]` + `norm_num`.
- `← Real.rpow_one` over-rewrites (rewrites bases inside other rpows too).
  Workaround used everywhere: exponent-side pattern — prove
  `x^a = x^b·x^c` by `rw [← Real.rpow_add …]; congr 1; norm_num`, then
  `rw [h, Real.rpow_one]`.
- Trailing `ring` after `rw [h]` errored "No goals" (rw had closed the goal);
  removed.
- `Real.rpow_two` (not `Real.rpow_natCast`) for `3^(5/2) = 9√3`,
  `2^(5/2) = 4√2`.
- A `muse.edit` inserted Part 3 before Part 2 and dropped
  `zetaPoleRemoved_zero_ne_zero` and the first line of a doc comment; both
  restored with a Python reorder script; current order is Part 1, Part 2,
  Part 3, Part 4, Part 5, single trailing `end ExplicitFormulaCore`.

### Part 3, final three errors (`/tmp/zint8.log`, exit 1)
1. Line 474 (`hsq` in the crude bound):
   ```
   error: linarith failed to find a contradiction
   ⊢ 2 * (Real.log (3 * R) * R) ≤ 6 * R ^ 2  -- after apply Real.exp_le_exp.mpr
   ```
   `linarith [hRlog2]` failed on the `↑2` cast from `Real.exp_nat_mul`
   (`exp (↑2 * x)`). Fix: avoid `exp_nat_mul`; prove
   `((3R)^R)^2 = exp(log(3R)·R) * exp(log(3R)·R) = exp(log(3R)·R + log(3R)·R)`
   via `pow_two` + `← Real.exp_add`, then `linarith [hRlog2]` on the
   `x + x ≤ 6R²` form.
2. Line 634 (`hle_b`, in the `e` helper):
   ```
   error: unknown identifier `hz2norm`
   ```
   `hz2norm` was a local of the crude-bound lemma, not in scope in `hle_b`.
   Fix: `have hnn : ‖z + 2‖ ≠ 0 := norm_ne_zero_iff.mpr hz2ne`
   (`hz2ne : z + 2 ≠ 0` is in scope there).
3. Line 715 (`hpow` in `hle_a`):
   ```
   error: rewrite failed, motive is not type correct / pattern mismatch:
   goal's second factor is (|t|+2)^(3 * 2⁻¹), does not match e's LHS (|t|+2) * (|t|+2)^(3/2)
   ```
   The `div_eq_mul_inv` in the `rw` list rewrote the division inside the
   exponent `(3/2 : ℝ)` to `3 * 2⁻¹` before `rw [e]` could match. Fix: do
   `rw [Real.div_rpow …, Real.rpow_neg …]` first, then `rw [e]`, then close
   with `exact (div_eq_mul_inv _ _).symm`. (A follow-up attempt with
   `rw [e, div_eq_mul_inv]` still failed: `div_eq_mul_inv` rewrote the first
   `/` it found — an exponent `5/2` — leaving the main division intact;
   the `.symm` form fixes it.)

### Part 4 errors (`/tmp/zint11.log`, exit 1 — 6 errors)
1. Line 817 (`zetaPoleRemoved_norm_le_strip` corollary):
   ```
   error: Type mismatch
     hb z hz0 hz1
   has type ‖zetaPoleRemoved z‖ ≤ C * (|z.im| + 2) ^ A
   but is expected to have type ‖zetaPoleRemoved z‖ ≤ 216 * (|z.im| + 2) ^ (5 / 2)
   ```
   `obtain` on the existential def makes `C`, `A` opaque fvars — the
   witnesses 216, 5/2 are not recoverable from the destructured proof.
   Fix: restate the convexity theorem itself in direct form
   (`theorem zetaPoleRemoved_norm_le_strip {z} (hz0) (hz1) :
   ‖g z‖ ≤ 216 * (|z.im|+2)^(5/2)`, proof body unchanged except the final
   `refine ⟨216, 5/2, …⟩` line deleted — `z`, `hz0`, `hz1` are already the
   theorem binders), and keep `zetaPoleRemovedConvexityBound_proved` as a
   wrapper `⟨216, 5/2, by norm_num, by norm_num, fun z hz0 hz1 =>
   zetaPoleRemoved_norm_le_strip hz0 hz1⟩`.
2. Line 828 (centre bound):
   ```
   error: unsolved goals ⊢ 2 - 1 = 1
   ```
   `simp` on `((2 + t * Complex.I) - 1).re = 1` left `2 - 1 = 1`. Fix:
   `rw [show (2 + t * Complex.I) - 1 = 1 + t * Complex.I by ring]; simp`.
3. Line 943 (`h52 : (5/2)^(5/2) ≤ 13`):
   ```
   error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
     (5 / 2) ^ (?y + ?z) in the target expression
     (2 + 1 / 2) ^ (2 + 1 / 2) = (2 + 1 / 2) ^ 2 * √(2 + 1 / 2)
   ```
   The `show (5/2:ℝ) = 2 + 1/2` rewrite hit the base AND the exponent.
   Fix: split with `Real.rpow_add` directly:
   `(5/2)^(5/2) = (5/2)^(2:ℝ) * (5/2)^(1/2:ℝ)` via
   `rw [← Real.rpow_add …]; congr 1; norm_num`, then
   `rw [h1, Real.rpow_two, ← Real.sqrt_eq_rpow]`.
4. Lines 1061, 1099 (two `hure` proofs):
   ```
   error: Invalid rewrite argument: Expected an equality or iff proof or
   definition name, but `hu` is a proof of ‖u - (2 + ↑t * Complex.I)‖ ≤ 2
   ```
   `rw [hu] at h` with `hu : ‖…‖ ≤ 2` (an inequality, not an equality).
   Fix: `have h := le_trans h hu` (shadow the `abs_re_le_norm` bound).
5. Line 1128 (`hfunAn`):
   ```
   error(lean.invalidField): Invalid field `analyticAt`: The environment does
   not contain `Exists.analyticAt`, so it is not possible to project the field
   `analyticAt` from an expression
     DifferentiableAt.mul ?m hΓ of type ∃ f', HasFDerivAt (?m * Complex.Gammaℝ) f' u
   ```
   There is no `DifferentiableAt.analyticAt` in this Mathlib rev (dot notation
   unfolds `DifferentiableAt` to `Exists`). Fix: prove `AnalyticAt` via
   `Complex.analyticAt_iff_eventually_differentiableAt`
   (`AnalyticAt ℂ f c ↔ ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z`), with
   differentiability on the ball `min (‖u‖/2) 1` around `u`, factored through
   the helper `differentiableAt_gammaR_of_re_gt_neg_one`. (The iff itself is
   `Complex`-namespaced; the unqualified name is an unknown identifier —
   `/tmp/zint13.log`.)
6. Line 1166 (`hΓs`'s `hnotm`):
   ```
   error: linarith failed to find a contradiction
   case h2 … hre : s.re / 2 = -↑m, h1 : 0 ≤ ↑m, a✝ : 0 < ↑m ⊢ False
   ```
   From `hre` + `hsre : -1 < s.re` one gets `↑m < 1/2`, but `↑m = 0` needs
   integrality, which `linarith` cannot see. Fix: use
   `Nat.cast_lt_one : (↑n : ℝ) < 1 ↔ n = 0` (in this Mathlib rev it is stated
   directly as `↔ n = 0`, not `↔ n < 1` — `Nat.cast_lt_one.mp hlt : m = 0`).

### Axiom-print placement (`/tmp/zint15.log`, exit 1)
```
error(lean.unknownIdentifier): Unknown constant `zetaIntervalZeroCountBound_proved`
```
`#print axioms` placed after `end ExplicitFormulaCore` cannot see the
namespaced theorem. Fix: `#print axioms ExplicitFormulaCore.zetaIntervalZeroCountBound_proved`
(`-- /tmp/zint16.log`, exit 0).

## Verification (exact commands and outputs)

All runs: `cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
export PATH="$HOME/.elan/bin:$PATH" && timeout 1200 lake env lean
ExplicitFormulaCore/ZetaInterval.lean > /tmp/zintN.log 2>&1`

- `/tmp/zint10.log`: Part 3 convexity — exit 0.
- `/tmp/zint14.log`: full file with Parts 4–5 — exit 0.
- `/tmp/zint16.log`: final, with `#print axioms` — **exit 0**:
  ```
  'ExplicitFormulaCore.zetaIntervalZeroCountBound_proved' depends on axioms:
  [propext, Classical.choice, Quot.sound]
  ```
  (only other output is the benign manifest-out-of-date warning for mathlib).
- `grep -n "sorry\|admit" ExplicitFormulaCore/ZetaInterval.lean` — no matches
  (the file's header comment itself states "No `sorry` in this file").
- `wc -l ExplicitFormulaCore/ZetaInterval.lean` — 1250 lines.

## What remains

- Nothing remains for this target: `zetaIntervalZeroCountBound` is proved.
- Downstream (not this burner): the differentiated Poisson–Jensen assembly
  for `zetaXi` (Z2 + this count → `zetaXiLogDerivOffLineBound`), which then
  closes zeta gap part 1 via `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`;
  zeta gap part 2 (rectangle identity + residue/zero-sum route) is separate.
- Note for the record: the `zetaPoleRemovedConvexityBound` Prop def is kept
  only as a wrapper; the working form is `zetaPoleRemoved_norm_le_strip`.
