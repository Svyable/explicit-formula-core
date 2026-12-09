# E-TRACE-ZASM — the zetaXi off-line bound (3CORE-2, ZASM burner, Dec 9, 2026)

Trace for the ZASM burner. Deliverable: `ExplicitFormulaCore/ZetaAssembly.lean`
(new file only; nothing else touched) + this trace. Branch `3core-2/zeta-interval`.
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.

## 0. Target

`zetaXiLogDerivOffLineBound` (def in `ZetaBound.lean` ~578):

```
∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
  1 / 2 + ε ≤ s.re → s.re ≤ 2 →
  ‖deriv zetaXi s / zetaXi s‖ ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2
```

**Verdict: PROVED, under GRH.** Theorem
`ExplicitFormulaCore.zetaXiLogDerivOffLineBound_of_GRH (hGRH : GRHZerosOnLine) :
zetaXiLogDerivOffLineBound` in `ExplicitFormulaCore/ZetaAssembly.lean`,
exit 0, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`admit`/`axiom` in the file. Corollary
`zetaLogDerivOffLineBound_of_GRH` proves `zetaLogDerivOffLineBound` for ζ
under GRH (via the already-proved
`zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`) — **zeta gap part 1
CLOSES**. Zeta gap part 2 (rectangle identity + residue/zero-sum route) is
a separate target, not done here.

Note the def itself carries no GRH hypothesis, so it is proved in the
conditional form `GRHZerosOnLine → zetaXiLogDerivOffLineBound` — that is
the honest form (the bound is false if a zero lies off the line), and it
is exactly what the downstream reduction consumes.

## 1. Route decision (read first — the naive mirror is FALSE)

Do NOT mirror the (B) assembly for `zetaXi` directly. It is mathematically
blocked at the Poisson lower bound / circle-integral step:

- On the small circle around `s`, `log ‖zetaXi ζ‖ ≈ -(π/4)|t|`: the `Γℝ`
  factor decays `e^{-(π/4)|t|}`. So `∫ |log ‖zetaXi‖|` on the small circle
  is `Θ(|t|)`, not `O(log)`, and `-log ‖zetaXi s‖` is `Θ(|t|)` too.
  The L-analogues `log_LFunction_ge_of_poisson` and
  `integral_abs_log_LFunction_small` are FALSE for `zetaXi` as stated
  (with an `O((1/ε)·log)` RHS). The differentiated Poisson–Jensen
  formula itself is fine — it is the *estimates* that fail.

Route adopted — mirror the (B) assembly for the **pole-removed function**
`g(s) = zetaPoleRemoved s = (s-1)·ζ(s)` (entire, `g(1) = 1`), then transfer:

- `g` has the same zeros as `ζ` in the strip, `‖g(2+it)‖ ≥ 1/4`, and the
  polynomial strip bound `‖g z‖ ≤ 216·(|Im z|+2)^(5/2)` on `-1 ≤ Re ≤ 2`
  (`zetaPoleRemoved_norm_le_strip`, ZINT) — so every L-step goes through
  for `g` with `N = 1`, `X = |t|+2`, `C = 216`, `A = 5/2`.
- Transfer: `(g'/g)(s) = (ζ'/ζ)(s) + 1/(s-1)` for `s ≠ 1`, `ζ s ≠ 0`
  (`zetaPoleRemoved_logDeriv_eq`), and `zetaXi_logDeriv_eq` gives
  `(zetaXi'/zetaXi)(s) = 1/s + 1/(s-1) + (Γℝ'/Γℝ)(s) + (ζ'/ζ)(s)`; hence
  `(zetaXi'/zetaXi)(s) = (g'/g)(s) + 1/s + (Γℝ'/Γℝ)(s)`, and the
  `1/s` term (`≤ 2`) plus the gamma bound (`gammaR_logDeriv_bound`,
  `≤ Cγ·log`) are absorbed into `C₀` using `log(|t|+2) ≥ log 2`
  (mirroring the absorption in `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`).

Constants: the L file has `log (N·X) ≥ 1` (from `N ≥ 2`); here
`log X ≥ log 2 ≈ 0.693` only, so constants are re-derived with that in
mind. Sup constant `CsupZ = 14` (plain number) throughout: for the strip
case `log ‖g‖ ≤ log 216 + (5/2)(log(7/4) + log X) ≤ 5.6 + (5/2)(3/4 +
log X)`, and `11.5·log 2 > 7.97 ≥ 5.6 + 1.875`. The `log → log²` upgrade
at the end divides by `log 2` instead of using `log ≥ 1`.

## 2. Per-stage status (all in `ExplicitFormulaCore/ZetaAssembly.lean`, exit 0)

- **Numeric facts** (`log_two_gt/lt`, `log_216_le`, `log_74_le`,
  `log_54_le`, `log_pi_sq_div_six_le`) — PROVED.
- **Sup bounds** — PROVED: `zetaPoleRemoved_norm_le_of_two_le_re`
  (`‖g‖ ≤ (π²/6)·‖z−1‖` for `Re ≥ 2`), `g_log_le_of_convexity`
  (big circle, `≤ 14·log X`), `g_log_le_of_convexity_small` (small
  circle, `≤ 14·log X`).
- **Zero location** — PROVED: `zetaPoleRemoved_zero_re_half_of_mem_ball`
  (big disc, GRH trichotomy), `zetaPoleRemoved_eq_zero_of_divisor_ne_zero`,
  `zetaPoleRemoved_zero_re_half_of_mem_ball_small`.
- **Circle average + big-circle integral** — PROVED:
  `circleAverage_log_g_eq` (Jensen average = `log ‖g(2+it)‖`; every
  divisor point is `1/2+it` on the boundary), `integral_abs_log_g_le`
  (`∫|log ‖g‖| ≤ 2π·(2·14 + 2·log 4)·log X`).
- **Poisson lower bound** — PROVED: `zetaPoleRemoved_ne_zero_of_off_line`,
  `log_g_ge_of_poisson` (`-log ‖g s‖ ≤ (3/ε)·(2·14 + 2·log 4)·log X`;
  the Poisson–Jensen value zero sum vanishes — every divisor point is
  `1/2+it`, Blaschke factor exactly `1`), `integral_abs_log_g_small`
  (`∫|log ‖g‖| ≤ (2π·(8·14 + 6·log 4)/ε)·log X`).
- **Counts** — PROVED: `divisor_finsum_le_of_subset_g` (divisor finsums
  monotone in the disc), `divisor_sum_le_small_g` (small disc ≤ radius-2
  count), `divisor_sum_le_three_half_g` (disc 3/2 ≤ radius-2 count).
  Count lemmas are parametrized by an abstract `K` with the radius-2
  bound as hypothesis (the existential witness of
  `zetaPoleRemoved_interval_zero_count` is not definitionally
  accessible — see §3).
- **Zero sums** — PROVED: `zero_sum_bound_g` (big disc, `≤ (2/ε)·(K·log X)`).
- **Small disc** — PROVED: `logDeriv_offLine_small_disc_g`
  (`‖g'/g‖ ≤ ((4·(8·14 + 6·log 4) + 3·K)/ε)·log X`).
- **Big-disc identity** — PROVED: `logDeriv_eq_big_integral_g`.
- **Blocker + final `g` bound** — PROVED: `logDeriv_g_blocker`,
  `logDeriv_g_offLine` (`‖g'/g‖ ≤ (C₀/ε)·log²`, `C₀ = (Cint/(2π) + 2K)/log 2`).
- **Transfer + main** — PROVED: `zetaPoleRemoved_logDeriv_eq`,
  `zetaXiLogDerivOffLineBound_of_GRH`, `zetaLogDerivOffLineBound_of_GRH`.

## 3. Lean errors and fixes

- `Real.log_two_lt_d9` is `< 0.6931471808`, not `...810` — literal fixed.
- Term-mode `Real.log_le_log (by norm_num) ...` leaves a stuck
  `SeminormedAddGroup ?m` instance (the `by` block elaborates before the
  implicit `x` is fixed). Fix everywhere: `apply Real.log_le_log
  (show (0:ℝ) < 2 by norm_num)` then `linarith`.
- `lt_of_lt_of_le log_two_gt hlogX` type mismatch (`0.693… < log 2` vs
  `0 < log 2` expected). Fix: `lt_of_lt_of_le (show (0:ℝ) < Real.log 2
  by linarith [log_two_gt]) hlogX`.
- `h3.le` on a `Real.le` hypothesis is an invalid field projection.
  Fix: use `h3` (and `mul_le_mul_of_nonneg_left h3 …`, not `mul_nonneg … h3`).
- `Complex.norm_le_abs_re_add_abs_im _` does not unify `‖ζ - 1‖` with
  `|ζ.re - 1| + |ζ.im|` (needs `(ζ-1).re = ζ.re - 1`). Fix: apply to
  `(ζ - 1)` explicitly, then `simp only [Complex.sub_re, Complex.sub_im,
  Complex.one_re, Complex.one_im, sub_zero] at hnorm`.
- Calc step `5/2 + (|t|+3/2) = 2*(|t|+2)` is false (LHS `|t|+4`, RHS
  `2|t|+4`). Fix: `≤` instead of `=`.
- `push Not at h0` made no progress on `¬‖ζ-1‖ ≠ 0`. Fix: prove
  `‖ζ-1‖ ≠ 0` directly via `norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ1)`.
- `mul_le_mul_of_nonneg_right hζ (norm_nonneg _)` fails after `norm_mul`
  (factor order `‖z-1‖ * ‖ζ‖` vs `‖ζ‖ * ‖z-1‖`): the `?_` for the
  nonneg side stays a metavariable ("typeclass instance problem is
  stuck"). Fix: `rw [mul_comm (‖z-1‖:ℝ) (‖riemannZeta z‖:ℝ)]` first.
- `rw [hXdef] at h2` / `rw [hcdef] at h` fail: `set` introduces the
  local definition, so the goal/hypothesis is already defeq — `exact h2`
  / `exact h` suffice; the `rw` is dropped.
- Missing `end ZeroLocation` / `end Assembly` before the next `section`
  (the `muse.edit` old_text consumed the closing `end`). Fix: re-add.
- `K = KcountZ` by `rfl` is WRONG: `obtain` on
  `zetaPoleRemoved_interval_zero_count` makes `K` an opaque variable,
  not definitionally the witness expression. Fix: parametrize the count
  lemmas by abstract `K` + the radius-2 bound hypothesis; the final
  theorem obtains `⟨K, hK0, hcount⟩` once and threads it through.
- Linter warning: `hs2` unused in `zetaPoleRemoved_ne_zero_of_off_line`
  (the dichotomy needs no upper bound). Renamed to `_hs2`.

## 4. Verification (exact commands and outputs)

All runs: `cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
export PATH="$HOME/.elan/bin:$PATH" && timeout 1500 lake env lean
ExplicitFormulaCore/ZetaAssembly.lean > /tmp/zasmN.log 2>&1`

- `/tmp/zasm12.log`: full file — **exit 0**:
  ```
  'ExplicitFormulaCore.zetaXiLogDerivOffLineBound_of_GRH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
  ```
- `/tmp/zasm13.log`: with the `zetaLogDerivOffLineBound_of_GRH` corollary — **exit 0**:
  ```
  'ExplicitFormulaCore.zetaXiLogDerivOffLineBound_of_GRH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zetaLogDerivOffLineBound_of_GRH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
  ```
- `lake build ExplicitFormulaCore.ZetaAssembly` (`/tmp/zasm14.log`) — **exit 0**,
  "Build completed successfully (3745 jobs)".
- `grep -n "sorry\|admit\|axiom" ExplicitFormulaCore/ZetaAssembly.lean` — only
  hits are the header comment ("No `sorry` in this file") and the two
  `#print axioms` lines.
- `wc -l ExplicitFormulaCore/ZetaAssembly.lean` — 2248 lines.
- `git status` (branch `3core-2/zeta-interval`): this burner's files are
  `?? ExplicitFormulaCore/ZetaAssembly.lean` and `?? research/E-TRACE-ZASM.md`,
  both uncommitted. `ExplicitFormulaCore/Residue.lean` (parallel burner)
  untouched. No git checkout/branch/commit/push commands run.

## 5. What remains

- Nothing remains for this target: `zetaXiLogDerivOffLineBound` is proved
  (under GRH) and `zetaLogDerivOffLineBound` for ζ follows — zeta gap
  part 1 is closed.
- Downstream (not this burner): zeta gap part 2 — the contour-shift
  rectangle identity with the `s = 1` pole term (residue `x/2`, already
  proved as `perronIntegrand_residue_one`) plus the residue/zero-sum
  route; and Bach (3)/(4).
