# E-trace (3CORE-2, explicit formula) — Dec 9, 2026

Burner log for piece (E). Parent brief: prove BOTH remaining
explicit-formula theorems in `Spec.lean` — `explicitFormula_truncated`
and `smoothed_explicit_bound` — as the last analytic step before Bach.
Repo: `Svyable/explicit-formula-core`, branch `3core-2/zero-sum`,
head `d5b88c8` at start (Spec sorries 5 → 4, (Z) proved). Toolchain
leanprover/lean4:v4.35.0-rc2, Mathlib rev 0653561.
**No commit/push** (coordinator handles wiring and commit).

## 0. Deliverables

* `ExplicitFormulaCore/ExplicitFormula.lean` (NEW, untracked, ~1350 lines,
  0 sorry) — the reduction: rectangle-residue lemma, `(L'/L)` bound on
  `Re s = 2`, the unconditional finite-`T` contour-shift identity, the
  `Re s = 1/2 + ε` vertical line, the horizontal estimates, and the
  assembly `smoothed_explicit_bound_of_logDeriv_bound` (χ ≠ 1 case),
  conditional on the explicitly stated strip bound
  `logDerivStripBound`. Full verification in §1.
* `ExplicitFormulaCore/Spec.lean` — **untouched**. Both (E) sorries remain
  (see §2 for why, and §6 for the exact wiring once the blocker is
  discharged).
* This trace (`research/E-TRACE.md`).

## 1. Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/ExplicitFormula.lean` → **exit 0**
  (~24 s). Only output: the benign manifest warning
  (`manifest out of date: git revision of dependency 'mathlib' changed`).
  No errors, no other warnings (the stale `haveI` linter warning at the
  old line 315 was removed during the transplant).
* `lake build ExplicitFormulaCore.ExplicitFormula` → **exit 0**,
  "Build completed successfully (3646 jobs)".
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0**, 0 errors
  (Spec untouched, still 4 sorries — §2).
* `#print axioms` on all 13 printed theorems in `ExplicitFormula.lean`
  (7 pre-existing + 6 new) = standard axioms only, no `sorryAx`:
  `[propext, Classical.choice, Quot.sound]`. Verbatim new ones:
  ```
  'ExplicitFormulaCore.smoothed_explicit_bound_of_logDeriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.horizontal_integral_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.perron_integral_bound_re_half_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.perronIntegrand_integrable_re_half_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.integral_log_sq_N_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.intervalIntegral_bound_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
* Scratch files `echeck0.lean`, `echeck0b.lean`, `echeck1.lean`,
  `echeck2.lean`, `echeck3.lean`, `echeck4.lean`, `echeck5.lean`
  (repo root) were deleted after the transplant; the stage-5 scratch
  was validated green (`lake env lean echeck5.lean` exit 0) before
  transplanting, and the transplanted file re-checked green from scratch.

## 2. Verdict: REDUCTION, not full proof

Neither Spec sorry is replaced. The full (E) proof needs three
sub-projects, each too big for one session; the deliverable is the
maximal proved reduction plus exact blocker statements.

**Blocker (a) — the `(L'/L)` strip bound (the only blocker for the
smoothed bound, χ ≠ 1).** Stated exactly as a `def` in
`ExplicitFormula.lean` (`logDerivStripBound`, line ~396):
```lean
def logDerivStripBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2
```
Not proved. The standard route is Borel–Carathéodory / Poisson–Jensen
from the `log|L|` circle bound already proved in `ZeroCounting.lean`
(Mathlib HAS `Complex.borelCaratheodory` and Jensen's formula —
verified firsthand by grep), or a Hadamard product + digamma bounds.
None of that machinery is proved in this repo. Everything in the
assembly is conditional on this hypothesis. Once it is proved, the
smoothed bound for χ ≠ 1 follows immediately from
`smoothed_explicit_bound_of_logDeriv_bound` (§6).

**Blocker (b) — the truncated formula.** In addition to (a), it needs
a truncated Perron formula for `ψ` itself with kernel `x^s/s` (the
proved (P) is only the smoothed version, kernel `x^s/(s(s+1))`), and a
decision on multiplicity: the contour shift yields a
multiplicity-weighted zero sum, while (Z) sums over the SET of zeros
(each once). Options recorded, none executed: prove a multiplicity
bound `m(ρ) ≪ log(qT)` from Jensen, or a multiplicity-weighted version
of the (Z) estimate. The `x·log²/T` piece is the zero-sum tail, the
`log` piece is archimedean.

**Blocker (c) — the χ = 1 case of the smoothed bound.** The assembly
covers χ ≠ 1 only. The χ = 1 case needs the ζ pole subtraction at
`s = 1` (main term `x/2`) plus ζ differentiability at `Re s = 2`.
Related: `bach_lemma1_part3` (the ζ case) is a separate target.

**Spec sorry count: still 4** — `explicitFormula_truncated` (line 173),
`smoothed_explicit_bound` (184), `bach_lemma1_part3` (192),
`bach_lemma1_part4` (203). No statement changed anywhere.

## 3. What IS proved (all exit 0, standard axioms)

In `ExplicitFormulaCore/ExplicitFormula.lean` (pre-existing, kept):

* `boundary_rect_inv_sub_eq_two_pi_I` — the 4-term Mathlib boundary
  expression for `(s−ρ)⁻¹` on a rectangle equals `2·π·I`. Proof via FTC
  with `Complex.log`; the `2πi` comes from two `log(−w)` jumps at the
  left corners. Supporting: `hasDerivAt_ofReal_coe`,
  `log_neg_of_im_neg` / `log_neg_of_im_pos`, three FTC helpers.
* `logDeriv_bound_re_two` — `‖(L'/L)(s)‖ ≤ logDerivBound χ` for
  `s.re = 2`, via `neg_logDeriv_LFunction_eq` +
  `norm_LSeries_twist_vonMangoldt_le_of_re_eq_two`.
* `perronIntegrand` def + `differentiableAt_perronIntegrand`
  (χ ≠ 1, `0 < x`, `L s ≠ 0`, `s ≠ 0`, `s+1 ≠ 0`).
* `contourShift_rect_smooth` — finite-`T` rectangle identity for
  `perronIntegrand` on `[1/2+ε, 2] × [−T, T]` equals 0 (χ ≠ 1,
  `GRHNonvanishing`, `1 ≤ x`, `0 < ε ≤ 1`, `1 ≤ T`), via
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
* Re = 2 line: `norm_sq_two_add_mul_I`, `norm_sq_three_add_mul_I`,
  `sqrt_one_add_sq_le_norm_two_add_mul_I`,
  `sqrt_one_add_sq_le_norm_three_add_mul_I`,
  `perronIntegrand_norm_le_of_re_two`,
  `continuous_perronIntegrand_re_two`,
  `perronIntegrand_integrable_re_two`.
* `intervalIntegral_trunc_tendsto_of_integrable` — generic DCT
  truncation convergence `∫_{-n}^{n} f → ∫ f` for integrable `f : ℝ → ℂ`.
* `sqrt_abs_add_two_le`, `log_abs_add_two_le`,
  `integrable_one_add_sq_rpow_neg_three_div_four`,
  `integrable_log_sq_div_one_add_sq`.

New in this session (stage 5, transplanted from `echeck5.lean`):

* `logSqIntegral` (def) — the finite constant
  `K₀ = ∫ log²(|t|+2)/(1+t²) dt`; `logSqIntegral_nonneg`.
* `integrable_log_sq_N_div_one_add_sq` (hN : `1 ≤ N`) — integrability
  of `log²(N(|t|+2))/(1+t²)`, via domination by
  `2·log²(|t|+2)·(1+t²)⁻¹ + 2·log²N·(1+t²)⁻¹`.
* `integral_log_sq_N_le` (hN : `2 ≤ N`) —
  `∫ log²(N(|t|+2))/(1+t²) ≤ 2π·log²N + 2·K₀`, using
  `log(N(|t|+2)) = log N + log(|t|+2)` and `(a+b)² ≤ 2a²+2b²`,
  plus `integral_univ_inv_one_add_sq`.
* `perronIntegrand_norm_le_of_re_half_eps` — vertical pointwise bound
  `‖F((1/2+ε)+it)‖ ≤ C·log²(N(|t|+2))·x^(1/2+ε)·(2·(1+t²)⁻¹)`.
  Denominator `‖s‖·‖s+1‖ ≥ (1/2)(1+t²)` via normSq
  (`‖s‖²=(1/2+ε)²+t²`, `‖s+1‖²=(3/2+ε)²+t²`) and `sq_le_sq₀`.
* `continuous_perronIntegrand_re_half_eps` (χ ≠ 1, GRH; `L ≠ 0` on the
  line since `Re s > 1/2`) and `perronIntegrand_integrable_re_half_eps`.
* `perron_integral_bound_re_half_eps` —
  `‖∫ F(1/2+ε+it)‖ ≤ (C·x^(1/2+ε)·2)·(2π·log²N + 2·K₀)`.
* `intervalIntegral_bound_of_pointwise` —
  `‖∫ σ in a..b, f σ‖ ≤ (b−a)·M` from a pointwise bound on `uIcc a b`
  (via `intervalIntegral.norm_integral_le_of_norm_le`;
  `intervalIntegral.integral_const` already simplifies the volume to
  `b − a` — see §5).
* `perronIntegrand_norm_le_horizontal_of` — for `1/2 ≤ Re s ≤ 2`,
  `|Im s| = T`: `‖F(s)‖ ≤ C·log²(N(T+2))·x²/T²` (uses
  `Complex.abs_im_le_norm` for `‖s‖, ‖s+1‖ ≥ T`).
* `horizontal_integral_bound` — `‖∫ σ in (1/2+ε)..2, F(w σ)‖ ≤
  (3/2)·C·log²(N(T+2))·x²/T²`.
* `horizontal_integral_tendsto_zero` — both top and bottom horizontal
  integrals → 0 as `n → ∞`, via `squeeze_zero_norm` with dominating
  `(3/2)·C·log²(N((n+1)+2))·x²/(n+1)²`, using `log² ≤ 4N(n+2)` and
  `K/((n:ℝ)+1) → 0`; shifted→unshifted via
  `Filter.tendsto_add_atTop_iff_nat`.
* `smoothed_explicit_bound_of_logDeriv_bound` — the assembly (χ ≠ 1):
  `∃ C, 0 ≤ C ∧ ∀ x, 1 ≤ x → ‖chebPsiSmooth χ x‖ ≤
  C * √x * (log (N*x))²`. Route: `mainTermSmooth = 0` for χ ≠ 1;
  small-x case (`1 ≤ x ≤ e`) via `chebPsiSmooth_norm_le`
  (`‖ψ‖ ≤ x·log x ≤ e`) with constant `e/(log 2)²`; large-x case
  (`e < x`) with `ε = 1/log x ∈ (0,1]`, `x^(1/2+ε) = √x·e`; per-`n`
  rectangle identity from `contourShift_rect_smooth`; limits via
  `intervalIntegral_trunc_tendsto_of_integrable` +
  `Filter.Tendsto.const_smul` and `tendsto_nhds_unique` to get
  `∫ F(2+it) = ∫ F(1/2+ε+it)`; cancel `I` via `mul_left_cancel₀`;
  `smoothedPerron` gives `chebPsiSmooth = (1/(2π))·∫ F(2+it)`.
  Final constant
  `C = max ((2·CL·e)·(1 + K₀/(π·(log 2)²))) (e/(log 2)²)`.
  `N ≥ 2` comes from χ ≠ 1 via the `Subsingleton
  (DirichletCharacter ℂ 1)` instance (probed firsthand).

## 4. Verified Mathlib facts (probed firsthand Dec 9; use these names)

* Exists: Borel–Carathéodory (`Complex.borelCaratheodory`); Jensen's
  formula (`MeromorphicOn.circleAverage_log_norm`,
  `AnalyticOnNhd.circleAverage_log_norm`,
  `AnalyticOnNhd.sum_divisor_le`); rectangle Cauchy theorem
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`);
  `Complex.hasDerivAt_log`; `HasDerivAt.clog_real`;
  `Complex.log_mul_eq_add_log_iff`, `Complex.log_exp`,
  `Complex.exp_pi_mul_I`, `Complex.log_neg_one`, `Complex.log_conj`,
  `Complex.arg_neg_iff`, `Complex.arg_nonneg_iff`,
  `Complex.arg_eq_pi_iff`, `Complex.zero_notMem_slitPlane`;
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`;
  `Complex.ofRealCLM`;
  `DirichletCharacter.differentiable_LFunction (hχ: χ ≠ 1)`;
  `Differentiable.deriv`; `differentiableAt_const_cpow_of_neZero`;
  `DirichletCharacter.LFunction_ne_zero_of_one_le_re`;
  `Complex.mem_reProdIm` (NOT `Set.mem_reProdIm`);
  `intervalIntegral.integral_of_le`; `MeasureTheory.integral_Icc_eq_integral_Ioc`;
  `MeasureTheory.tendsto_integral_of_dominated_convergence`;
  `integrable_inv_one_add_sq`; `integral_univ_inv_one_add_sq`;
  `integrableOn_Ioi_rpow_of_lt`; `div_le_div₀`; `div_le_iff₀`;
  `sq_le_sq₀`; `Continuous.rpow_const`; `Real.sqrt_eq_rpow`;
  `Real.rpow_le_rpow_of_nonpos`; `Real.rpow_add` (needs `0 < x`);
  `Real.rpow_mul`; `Real.rpow_natCast`; `Real.rpow_neg_one`;
  `Real.rpow_def_of_pos`; `Real.rpow_le_rpow_of_exponent_le`;
  `Complex.norm_cpow_eq_rpow_re_of_pos`; `Complex.abs_im_le_norm`;
  `intervalIntegral.norm_integral_le_of_norm_le`;
  `MeasureTheory.norm_integral_le_of_norm_le`;
  `MeasureTheory.integral_const_mul`; `MeasureTheory.integral_mono`;
  `MeasureTheory.integral_add`; `squeeze_zero`; `squeeze_zero_norm`;
  `tendsto_const_div_atTop_nhds_zero_nat`;
  `Filter.tendsto_add_atTop_nat`; `Filter.tendsto_add_atTop_iff_nat`;
  `Filter.Tendsto.const_smul`; `tendsto_nhds_unique`;
  `Complex.I_ne_zero`; `mul_left_cancel₀`; `Real.log_exp`;
  `Real.log_lt_log`; `MulChar.ext`;
  `Subsingleton (DirichletCharacter ℂ 1)` instance EXISTS;
  `MeasureTheory.Integrable.norm`;
  `MeasureTheory.AEStronglyMeasurable.indicator`;
  `MeasureTheory.ae_restrict_mem`;
  `IntegrableOn.comp_neg_Iio`; `RCLike.norm_ofReal`
  (`‖(r : K)‖ = |r|`, coercion is `algebraMap` — `rw` does NOT match a
  `Complex.ofReal` goal; use `exact` for the defeq, §5);
  `Real.rpow_two`; `Real.log_le_log`; `Real.log_pos`;
  `Real.one_le_sqrt`; `intervalIntegral.integral_const`
  (already gives `(b − a) • M` for volume — §5).
* Absent / do not use: residue theorem; winding-number-for-rectangle;
  Hadamard product; `IntegrableOn.mono'` (use `Integrable.mono'`);
  `Set.Ioc_subset_uIcc` (use `Set.uIcc_of_le` + `Set.mem_Ioc`);
  `div_le_div_right`, `div_le_div_iff`, unqualified
  `tendsto_add_atTop_nat`; `integral_nonneg` is ambiguous (qualify as
  `MeasureTheory.integral_nonneg`); `ae_restrict_iff` takes
  `MeasurableSet {x | p x}` — avoid, use `ae_restrict_mem` +
  `Filter.Eventually.mono`; `integrableOn_Ici_iff_integrableOn_Ioi`
  has an autoParam — avoid; `Complex.norm_ofReal` and
  `Complex.norm_eq_abs` do NOT exist in this Mathlib rev.
* Traps (from Z-TRACE, still in force): `∑' k, A + B` parses as
  `(∑' k, A) + B` — parenthesize `∑'` bodies containing `+`.
  `lake env lean` uses stale oleans — `lake build` dependencies first
  after moving defs. `GRHNonvanishing`/`GRHZerosOnLine` are `def`s, not
  `∀` — unfold via type ascription before applying. `[Fact p.Prime]`
  needed on binders mentioning level `p` for `NeZero p`. `push_cast at
  hrect ⊢` normalizes `↑(1/2+ε)`/`↑2` coercions. `push_neg` is
  deprecated — use `push Not`. `neg_le_self` takes `(h: 0 ≤ a)`, not
  an iff. `Real.rpow_add` needs strict `0 < x`.
  `IntegrableOn.comp_neg_Iio` needs explicit `(f:=...) (c:=...)` or
  elaboration times out in whnf/isDefEq; `rw` with lambda equalities
  or backward `← neg_sq` (bare-variable pattern `?a^2`) times out —
  use forward rewrites and exact-type ascriptions. `by positivity`
  inside an `exact` term can fail when the side-goal function is still
  a metavariable — prove `≠ 0` facts as standalone `have`s first.
  Never `git add -A`; per-repo git identity `Sven` /
  `svensonbenson@gmail.com` before committing (this task leaves
  everything uncommitted). Do NOT run `lake update` (git wrapper
  refuses Lake materialization); Mathlib pinned to rev 0653561.

## 5. Errors and fixes (stage-5 session, `echeck5.lean`)

Chronological; each fix re-checked with `lake env lean echeck5.lean`
(one job at a time, detached, never concurrent).

1. Doc comment before `import` — Lean requires imports first.
   Fix: move `import` to line 1. (Same for the doc comment before
   `namespace` — doc comments cannot precede `namespace`; changed to a
   plain `/- ... -/` comment.)
2. `integrable_log_sq_N_div_one_add_sq` / `perronIntegrand_integrable_re_half_eps`
   / `horizontal_integral_tendsto_zero` take Nat hypotheses (`1 ≤ N`),
   but call sites passed the real-cast version (`(1:ℝ) ≤ ↑N`).
   Fix: pass `(by omega : 1 ≤ N)` at the three assembly call sites and
   in `integral_log_sq_N_le`.
3. `field_simp` closes the goal, so a following `ring` errors
   "No goals to be solved" — happened three times (`htarget`,
   `hK0le`, the big calc step). Fix: drop the trailing `ring`.
4. `mul_nonneg` association: `mul_nonneg hC (mul_nonneg (sq_nonneg _)
   ...)` proves `0 ≤ C * (log² * x^…)` but the goal needs
   `0 ≤ (C * log²) * x^…`. Fix: left-associate
   `mul_nonneg (mul_nonneg hC (sq_nonneg _)) ...`.
5. `intervalIntegral.integral_const` for volume already yields
   `(b − a) • M`, so the follow-up `Real.volume_Ioc` rewrite failed
   ("pattern not found"). Fix: `rw [intervalIntegral.integral_const,
   smul_eq_mul] at h` only.
6. `Real.rpow_le_rpow_of_exponent_le` gives `x ^ s.re ≤ x ^ (2:ℝ)`
   (rpow) but the goal's `x ^ 2` is npow. Fix: `← Real.rpow_two`
   before applying it.
7. `perronIntegrand_norm_le_horizontal_of` takes `hsre2 : 1/2 ≤ s.re`;
   the call site passed `h1 : 1/2 + ε ≤ (w σ).re`. Fix: `(by linarith)`.
8. `hNy`'s `have h1 : (1:ℝ) ≤ (N:ℝ) := hN` — `hN` is Nat.
   Fix: `by exact_mod_cast hN`.
9. Bottom horizontal `hw` proof: `simp [abs_neg, abs_of_nonneg ...]`
   left `|-1 + -↑n| = ↑n + 1` (simp normalized the im to `-1 + -↑n`,
   so `abs_of_nonneg` never fired). Fix: explicit
   `have him : (σ - ((n:ℝ)+1)*I).im = -((n:ℝ)+1) := by simp` then
   `rw [him, abs_neg, abs_of_nonneg ...]` (same explicit form for the
   top case).
10. Final `Filter.Tendsto.congr` for the unshifted horizontal limits:
    the `↑(n+1)` (Nat cast) vs `↑n + 1` (real) coercion placement
    differs between `key` and the target (`(↑↑n + 1 : ℂ)` vs
    `↑(↑(n+1))`). Fix: `simp only [Nat.cast_add, Nat.cast_one,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]`.
11. `mainTermSmooth` is unknown in `ExplicitFormula.lean` — it is
    defined in `Spec.lean`, which this file must not import (cycle:
    Spec will import this file to apply the assembly). Fix: state the
    assembly for `‖chebPsiSmooth χ x‖` (see §6); `mainTermSmooth χ x = 0`
    for χ ≠ 1 is applied at the Spec wiring.
12. `linear_combination hr` failed with a `* 2` residual: the goal
    `I•left + (top − bottom) = I•right` is the NEGATIVE of `hr`
    (`bottom − top + I•right − I•left = 0`). Fix:
    `linear_combination -hr`.
13. In `hEq` (the eventually-equality for `tendsto_nhds_unique`), the
    `+ (top − bottom)` parsed INSIDE the integral body
    (`I • ∫ t, (F t + (top − bottom))`). Fix: parenthesize
    `(Complex.I • ∫ ...) + (...)`.
14. `simpa using hlim'` already simplified `I•∫left + 0` to `I•∫left`,
    so `rw [add_zero] at huniq` failed. Fix: drop that rewrite.
15. Norm of the real scalar `1/(2π)` in ℂ: `Real.norm_eq_abs` does not
    apply (ℂ norm, not ℝ norm); `Complex.norm_ofReal` and
    `Complex.norm_eq_abs` do not exist in this Mathlib rev.
    Fix: rewrite the scalar to ofReal form
    (`show (1/(2*↑π)) = ↑(1/(2*π)) by norm_cast`), then
    `exact (RCLike.norm_ofReal _).trans (abs_of_pos hnn)` — `exact`
    (defeq) works where `rw [RCLike.norm_ofReal]` fails, because the
    lemma's coercion is `algebraMap ℝ ℂ` while the goal's is
    `Complex.ofReal`.
16. `mul_le_mul_of_nonneg_left h1 (by positivity)` failed: positivity
    cannot see through the opaque def `logSqIntegral` to prove
    `0 ≤ K₀ / (π·(log 2)²)`. Fix:
    `div_nonneg logSqIntegral_nonneg (by positivity)`.
17. Linter warnings cleaned during the transplant: `omit [NeZero N] in`
    added to `integrable_log_sq_N_div_one_add_sq` and
    `integral_log_sq_N_le` (unused section variable); `hε2` renamed
    `_hε2` in `continuous_perronIntegrand_re_half_eps`; the unused `hM`
    hypothesis removed from `intervalIntegral_bound_of_pointwise`
    (caller updated); the stale unused `haveI hxC : NeZero (x:ℂ)` line
    removed from `differentiableAt_perronIntegrand`.

## 6. Spec wiring (for the coordinator, once blocker (a) is discharged)

`Spec.lean` will need `import ExplicitFormulaCore.ExplicitFormula`
(no cycle: `ExplicitFormula` imports only `Basic`, `Perron`, Mathlib).
For `smoothed_explicit_bound` with χ primitive and χ ≠ 1 (note:
χ primitive + `N ≥ 2` gives χ ≠ 1; `N = 1` is the ζ case, blocker (c)):
```lean
  -- inside smoothed_explicit_bound, after obtaining hL : logDerivStripBound χ:
  obtain ⟨C, hC, hbound⟩ := smoothed_explicit_bound_of_logDeriv_bound χ hχne hGRH hL
  refine ⟨C, hC, fun x hx => ?_⟩
  have hmain : mainTermSmooth χ x = 0 := by simp [mainTermSmooth, hχne]
  rw [hmain, sub_zero]
  exact hbound x hx
```
The χ = 1 case, the truncated formula, and the multiplicity decision
(§2) remain open work.

## 7. Files

* `ExplicitFormulaCore/ExplicitFormula.lean` — the proved reduction
  (~1350 lines, 0 sorry, standard axioms; untracked, uncommitted).
* `ExplicitFormulaCore/Spec.lean` — untouched, 4 sorries.
* `research/E-TRACE.md` — this file.
* Scratch `echeck*.lean` deleted. Disposable axiom probes
  `/tmp/probe1.lean`–`/tmp/probe4.lean`, `/tmp/axcheck5.lean`,
  `/tmp/echeck5.log`, `/tmp/efinal.log`, `/tmp/ebuild.log`,
  `/tmp/espec.log` (in `/tmp`, ephemeral).

## 8. Correction: `logDerivStripBound` is FALSE (3CORE-2 follow-up, Dec 9, 2026)

**Verdict: the primary target of this burner is unprovable as stated —
the hypothesis is false, not merely unproved.** The assembly
`smoothed_explicit_bound_of_logDeriv_bound` is unaffected as a
conditional theorem (it takes the bound as an explicit hypothesis), but
it can never be applied as written: no `C` exists. Nothing in `Spec.lean`
was changed, and the stretch goal (Spec wiring for the χ ≠ 1 smoothed
bound) was NOT attempted — there is no true hypothesis to wire.

### 8.1 Why it is false

A pointwise bound on `(L'/L)(s)` over any two-dimensional region
containing a zero in its interior is impossible. If `ρ` is a zero of
`L(χ, ·)` of order `m ≥ 1`, then near `ρ`,
`(L'/L)(s) = m/(s - ρ) + (g'/g)(s)` with `g` analytic and `g(ρ) ≠ 0`,
so `|(L'/L)(s)| → ∞` as `s → ρ`, while the claimed right-hand side
`C · log²(N(|Im s| + 2))` stays bounded along any approach to `ρ`.
The classical "≪ log²" claim the (E) burner recorded is true only
off the zeros (e.g. for `Re s ≥ 1/2 + δ` with `δ > 0` fixed, under
GRH, where every zero lies on `Re s = 1/2` and is at distance `≥ δ`),
or in integrated/averaged form — never pointwise on the whole strip
`1/2 ≤ Re s ≤ 2`, which contains zeros in its interior. The same
argument kills the bound for χ = 1 as well (already false at the pole
`s = 1`), and it kills it for any `δ`-version whose region contains a
zero.

Classically the falsity is unconditional: `L(χ, ·)` has zeros in the
strip (the zero-counting main term `N(T, χ) ~ (T/π)·log(qT/2πe)`),
and the functional equation pairs a zero `ρ` with `1 - ρ̄`, so some
zero has `Re ≥ 1/2`. Under GRH every zero has `Re = 1/2`.

### 8.2 What was proved in Lean (all exit 0, standard axioms)

In `ExplicitFormulaCore/ExplicitFormula.lean` (only file changed;
`lake env lean ExplicitFormulaCore/ExplicitFormula.lean` → **exit 0**,
~28 s; `lake env lean ExplicitFormulaCore/Spec.lean` → exit 0,
untouched):

* `not_logDerivStripBound_of_zero` — the conditional negation, proved
  in full:
  ```lean
  theorem not_logDerivStripBound_of_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
      {ρ : ℂ} (hρ : ρ ∈ LZeros χ) (hρre : 1 / 2 ≤ ρ.re) :
      ¬ logDerivStripBound χ
  ```
  Route: the analytic order of `L` at `ρ` is finite (identity
  principle, since `L(χ, 2) ≠ 0` — the same argument as in
  `divisor_ge_one_of_mem_zerosUpToN`), so
  `L z = (z - ρ)^(k+1) * g z` near `ρ` with `g` analytic,
  `g ρ ≠ 0` (`AnalyticAt.analyticOrderAt_eq_natCast`); along the
  horizontal ray `s = ρ + t` (`t > 0` real) the strip bound would give
  `‖(L'/L)(s)‖ ≤ K` with the `t`-independent
  `K = C·log²(N(|ρ.im|+2))`, while the factorisation gives
  `(L'/L)(s) = (k+1)/t + (deriv g s)/(g s)` with the second term
  bounded (`‖deriv g s / g s‖ ≤ B` from continuity of `g`, `deriv g`
  at `ρ`, via `AnalyticAt.deriv` and `AnalyticAt.exists_ball_analyticOnNhd`
  for differentiability of `g` at `s`); choosing
  `t < (k+1)/(2(K+B+1))` contradicts the bound.
  `#print axioms`:
  ```
  'ExplicitFormulaCore.not_logDerivStripBound_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
* `logDeriv_bound_of_three_half_le_re` — the proved fragment of the
  strip bound: for `3/2 ≤ s.re`,
  `‖(L'/L)(s)‖ ≤ logDerivBoundThreeHalf χ` (a constant, no `log`
  factor), from absolute convergence of the `χΛ` Dirichlet series
  (`neg_logDeriv_LFunction_eq` +
  `LSeries.norm_term_le_of_re_le_re`, mirroring
  `norm_LSeries_twist_vonMangoldt_le_of_re_eq_two`). The obstruction
  is exactly the region near `Re s = 1/2`. Standard axioms.
* `logDerivStripBoundOffLine_of_logDerivStripBound` — for `ε ≥ 0`
  the off-line bound follows from the (false) full bound; i.e. the
  off-line bound is strictly weaker. Standard axioms.

### 8.3 The precise replacement targets (defs, NOT proved)

* `logDerivStripBoundOffLine χ ε` — same shape as the false bound
  but only for `1/2 + ε ≤ Re s ≤ 2`. This is what the horizontal
  estimates in the assembly actually need (any `ε`-dependent constant
  works there, since the horizontals only have to vanish as `T → ∞`
  for fixed `ε`). Under GRH it should hold with `C ≪ 1/ε`.
* `logDerivLineBound χ` — the sharp line bound the vertical integral
  actually needs: on `Re s = 1/2 + ε`,
  `‖(L'/L)(s)‖ ≤ C · log(N(|t|+2)) · log(2 + 1/ε)`. With this, the
  assembly's `√x·(log Nx)²` survives (`∫ log(N(|t|+2))/(1+t²) dt ≪
  log N`, and `log(2+1/ε) ≤ log(Nx)` for `ε = 1/log x`). The crude
  off-line bound alone (constant `≪ 1/ε`) would only give
  `√x·(log Nx)³`, so `Spec.smoothed_explicit_bound` would need its
  exponent weakened to 3 if the sharp line bound is not proved.
  Note the assembly as written must also be reworked to take these
  two hypotheses instead of `logDerivStripBound` (its vertical-line
  lemmas currently consume the full-strip `hbound` verbatim).

### 8.4 Route for the replacement proof (next burner)

Differentiated Poisson–Jensen from the already-proved `circle_bound`
(K = 30), as the (E) burner sketched — but the differentiated formula
is the missing piece, not Borel–Carathéodory itself:

* Mathlib HAS `Complex.borelCaratheodory` (re-verified firsthand:
  `Mathlib/Analysis/Complex/BorelCaratheodory.lean`, bounds `‖f z‖`
  from a bound on `Re f` — it controls a function, not its log
  derivative, and it needs `f` analytic, i.e. zero-free after dividing
  out the zeros) and Jensen's formula
  (`MeromorphicOn.circleAverage_log_norm`,
  `AnalyticOnNhd.circleAverage_log_norm`,
  `AnalyticOnNhd.sum_divisor_le` — the last gives zero counts in
  discs from a circle bound, which is how the nearby-zero sum is
  controlled).
* Mathlib does NOT have the differentiated Poisson–Jensen formula
  `(f'/f)(z) = (integral of log|f| over the circle) + Σ 1/(z - ρ)`
  (no such statement found; `Mathlib/Analysis/Complex/Poisson.lean`
  is the Poisson kernel for harmonic functions, and
  `Mathlib/Analysis/Complex/Hadamard.lean` is three-lines
  interpolation, not the Hadamard product). That formula must be
  proved first, by differentiating Jensen's formula / the Poisson
  representation — the main work item.
* Digamma: Mathlib HAS `Complex.digamma = logDeriv Gamma`
  (`Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean`) with
  `digamma_apply_add_one` / `digamma_apply_add_nat` (recurrence) and
  `digamma_one_sub` (reflection), but NO bounds on `‖digamma‖`. The
  gamma-factor log-derivative can instead be bounded from the Euler
  integral / the recurrence `Γ(w+1) = w·Γ(w)` (the shift-down pattern
  of `gamma_norm_le_of_one_le_re` in `ZeroCounting.lean`), or a
  digamma bound proved from the integral representation.
* For the SHARP `log(2 + 1/ε)` factor, the nearby-zero sum needs
  short-interval zero counting (`N(T+1) - N(T-1) ≪ log qT`, and the
  shell estimate `Σ_{|γ-t|≤1} 1/|s-ρ| ≪ log qT · log(1/ε)`); the
  crude `1/ε` version only needs the disc count
  (`AnalyticOnNhd.sum_divisor_le` with `circle_bound`).

### 8.5 Errors and fixes (negation proof, scratch `negcheck.lean`)

1. `min_le_left/right` chains for `δ = min (min (min ε1 δg) δd) r`:
   the nesting associates to the left, so `δ ≤ ε1` needs
   `le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))`,
   not the two-step chain (and `δ ≤ δd` is `le_trans (min_le_left _ _)
   (min_le_right _ _)`).
2. `div_lt_iff₀` vs `lt_div_iff₀`: goal `K + B < (k+1)/t` needs
   `lt_div_iff₀` (`a < b/c ↔ a*c < b`), not `div_lt_iff₀`.
3. `RCLike.norm_ofReal`'s coercion is `algebraMap ℝ ℂ`, while the
   goal's is `Complex.ofReal`: `rw` with that equation fails ("pattern
   not found"); use `exact` (defeq) for `‖(t:ℂ)‖ = t`, and state the
   norm facts as standalone `have`s before `rw` (same trap as E-TRACE
   §5.15).
4. `div_le_div₀`'s first argument is nonnegativity of the UPPER
   numerator (`0 ≤ b`), not of the lower one (cf. its use in
   `perronIntegrand_norm_le_of_re_half_eps`).
5. `hε1U : ∀ y ∈ ball, ...` takes the point explicitly:
   `hε1U s hs_ball1`, not `hε1U hs_ball1`.
6. `Metric.eventually_nhds_iff_ball` does not `rw` an `=ᶠ[𝓝 s]` goal
   (EventuallyEq is a def, not an eventually): prove the underlying
   `∀ᶠ z in 𝓝 s, ...` first, then `exact` it (defeq).
7. `HasDerivAt.pow` is Pi-pow (`(fun z => z-ρ)^(k+1)`), which `simpa`
   could not match against the lambda form (instance mismatch after
   simplification): use `hasDerivAt_pow` composed with
   `(hasDerivAt_id s).sub_const ρ` instead.
8. `norm_sub_le` is `‖a - b‖ ≤ ‖a‖ + ‖b‖` (two arguments); the triangle
   bound `‖z - ρ‖ ≤ ‖z - s‖ + ‖s - ρ‖` goes via
   `‖z - ρ‖ = ‖(z - s) + (s - ρ)‖` (`sub_add_sub_cancel`) +
   `norm_add_le`.
9. The off-line implication needs `0 ≤ ε`: for `ε < 0` the off-line
   region is LARGER than the strip, so the implication is false as
   stated without it (`linarith` failure exposed this).
10. `AnalyticAt.deriv` (in `Mathlib/Analysis/Calculus/FDeriv/Analytic.lean`)
    gives continuity of `deriv g` at `ρ`; `AnalyticAt.exists_ball_analyticOnNhd`
    gives analyticity (hence differentiability) of `g` at the nearby
    point `s` — `AnalyticAt` at `ρ` alone does not give `DifferentiableAt g s`.

### 8.6 Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/ExplicitFormula.lean` → **exit 0**.
  Only output: the benign manifest warning. No errors, no warnings.
  `#print axioms` on the four new theorems = standard axioms only
  (verbatim in §8.2 and in the file's own `#print axioms` block).
  Zero `sorry`/`admit`/`axiom` in the file (the one `sorry` grep hit
  is the word in a pre-existing comment).
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0**,
  untouched, still 4 sorries.
* `git status`: only `ExplicitFormulaCore/ExplicitFormula.lean`
  modified (+367/−6), uncommitted. Scratch files `negcheck.lean`,
  `negcheck_ax.lean`, `negcheck2.lean` deleted after transplant;
  logs in `/tmp/negcheck*.log`, `/tmp/negax.log`, `/tmp/efinal.log`,
  `/tmp/espec2.log` (ephemeral).
* The `logDerivStripBound` def and the assembly theorem statement
  were NOT changed. The stretch goal (Spec wiring) is blocked by the
  falsity itself, not by a missing lemma: it needs the replacement
  targets of §8.3 proved first (route in §8.4).

## 9. Replacement targets: line bound FALSE, exponent-3 assembly PROVED (3CORE-2, Dec 9, 2026)

Targets: `logDerivStripBoundOffLine χ ε` (off-line bound) and
`logDerivLineBound χ` (sharp line bound) in `ExplicitFormula.lean`.
Neither target def nor the existing assembly statement was changed.

### 9.1 Verdicts

1. **`logDerivLineBound` is FALSE as stated — PROVED.**
   `not_logDerivLineBound_of_zero` (in `ExplicitFormula.lean`, after the
   `logDerivLineBound` def): for `χ ≠ 1`, any `ρ ∈ LZeros χ` with
   `1/2 ≤ ρ.re` refutes the bound. Same obstruction as §8, one dimension
   lower: along `s = ρ + t`, `(L'/L)(s) = (k+1)/t + O(1)` while the
   claimed RHS is `O(log(1/ε))` with `ε = ρ.re - 1/2 + t ≥ t`, and
   `1/t ≫ log(1/t)`. The def's author erred: the classical sharp bound
   only holds for `ε ≥ c/log(qT)` or with the `log(2+1/ε)` factor
   replaced by something like `1/ε`. `#print axioms` = standard only.
   Conditional on a zero existing (no existence lemma in the repo;
   coordinator's discharge, or a later burner via FE pairing /
   zero-counting main term).
2. **`logDerivStripBoundOffLine` is TRUE under GRH but NOT provable
   this session — scoped, not attempted in full.** Route is
   differentiated Poisson–Jensen from the proved `circle_bound`
   (K = 30) + FE reflection. Blockers are exactly the lemmas in §9.3.
3. **Exponent-3 conditional assembly PROVED** (fallback deliverable):
   `smoothed_explicit_bound_of_logDeriv_bound_offLine` — the smoothed
   explicit bound with `(log Nx)³`, conditional on the UNIFORM off-line
   hypothesis `∀ ε ∈ (0,1], ∀ s, 1/2+ε ≤ s.re → s.re ≤ 2 →
   ‖(L'/L)(s)‖ ≤ (C₀/ε)·(log(N(|s.im|+2)))²`. Plus six off-line copies
   of the vertical/horizontal helpers. All exit 0, standard axioms
   only. No `Spec` statement was weakened; `Spec.smoothed_explicit_bound`
   keeps its sorry until the `²` version lands.

### 9.2 Line-bound falsity: method

Common core extracted from the §8 proof into
`logDeriv_lower_bound_near_zero`: for `χ ≠ 1`, `ρ ∈ LZeros χ`,
`∃ k B δ, 0 < δ ∧ ∀ t ∈ (0,δ), (k+1)/t - B ≤ ‖(L'/L)(ρ+t)‖`,
via the local factorisation `L z = (z-ρ)^(k+1) * g z` with `g ρ ≠ 0`
(`AnalyticAt.analyticOrderAt_eq_natCast`, finite order by the identity
principle since `L(χ,2) ≠ 0`). Then `not_logDerivLineBound_of_zero`
chooses `t = min (δ/2) (min (1/2) (((k+1)/(2*E))^2))` with
`E := 3*A + |B| + 2*A + 1`, `A := C * Real.log (N * (|ρ.im| + 2))`,
`ε := ρ.re - 1/2 + t`, using helper
`log_two_add_inv_le : 0 < ε → ε ≤ 1 → Real.log (2 + 1/ε) ≤ 3 + 2*(1/Real.sqrt ε)`
(from `Real.log x ≤ 2√x`, i.e. repo lemma `log_le_two_mul_sqrt`
in `Perron.lean:759` — NOT a Mathlib lemma; `Real.log_le_two_mul_sqrt`
does not exist). The point `ρ + t` equals
`(1/2:ℂ) + ↑ε + ↑ρ.im * Complex.I` (via `Complex.ext_iff` + `simp`;
note the def's point elaborates as `(1/2:ℂ) + ↑ε + ↑t * I`, NOT
`↑(1/2+ε) + ↑t * I`).

Errors fixed during the falsity proof (for reference):
- `𝓝[≠]` needs `open scoped Topology` (module opens at
  `ExplicitFormula.lean:66-67`).
- `linarith` fails on `2/√ε` vs `2*(1/√ε)` atom mismatch — use
  `2 * (1/Real.sqrt ε)` consistently and calc steps instead of
  `linarith` for those.
- `mul_le_mul_of_nonneg_right` with a metavariable first argument
  elaborates before the expected type propagates — give the `≤` fact
  as a standalone `have` first.
- `rw [hEdef]` closes a goal when the result is `rfl` (drop a
  trailing `ring` in that case).
- `field_simp` needs `ε ≠ 0` as an explicit hypothesis in context.

### 9.3 Off-line bound: why it blocks (exact sub-lemmas)

Verified firsthand in the Mathlib checkout (rev 0653561):
- `Complex.borelCaratheodory` exists
  (`Mathlib/Analysis/Complex/BorelCaratheodory.lean`): needs
  `DifferentiableOn` on a ball + `MapsTo f (ball 0 R) {z | z.re ≤ M}`,
  gives `‖f z‖ ≤ 2*M*‖z‖/(R-‖z‖) + ‖f 0‖*(R+‖z‖)/(R-‖z‖)`. It
  controls a function, NOT its log-derivative. Applied to `log(ξ/B)`
  the `‖f 0‖` term is `~ (π/4)T` (since `ξ(2+it)` is exponentially
  small from the gamma factor), so plain Borel–Carathéodory gives an
  `O(T)` bound, useless. The route must be differentiated
  Poisson–Jensen (kernel has mean zero, so the `-(π/4)T` cancels).
- Jensen's formula EXISTS:
  `AnalyticOnNhd.circleAverage_log_norm` and
  `MeromorphicOn.circleAverage_log_norm` and
  `AnalyticOnNhd.sum_divisor_le` in
  `Mathlib/Analysis/Complex/JensenFormula.lean` (lines 375, 307, 389).
- The Poisson kernel for `log ‖· - ρ‖` EXISTS:
  `circleAverage_re_herglotzRieszKernel_mul_log`
  (`JensenFormula.lean:207`) — Poisson integral formula for the
  circle average of `log ‖· - ρ‖` against the Herglotz–Riesz kernel.
- Cauchy estimate EXISTS:
  `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
  (`Mathlib/Analysis/Complex/Liouville.lean:76`):
  `‖deriv f c‖ ≤ C / R` given `DiffContOnCl ℂ f (ball c R)` and
  `∀ z ∈ sphere c R, ‖f z‖ ≤ C`.
- MISSING: no differentiated Poisson–Jensen anywhere; no Hadamard
  product (`Mathlib/Analysis/Complex/Hadamard.lean` is interpolation,
  not the product); no digamma bounds — `Complex.digamma = logDeriv Gamma`
  has only recurrence (`digamma_apply_add_one`,
  `digamma_apply_add_nat`) and reflection (`digamma_one_sub`), NO
  bounds, NO series, NO Weierstrass product for Γ (no `tprod` in
  `Gamma/Basic.lean`); no Stirling for complex `log Γ`
  (`Stirling.lean` is factorials only). The gamma factor cannot be
  avoided: applying Borel–Carathéodory to `L` directly fails because
  `sup log|L|` on the circle `|z-(2+it)| = R` is `~ +(π/4)T` (FE makes
  `|L|` huge on the left half of the circle).

Exact blocker, stated as Lean propositions (the two lemmas whose
proofs would unblock the off-line bound; everything else in the route
— Jensen, Cauchy estimate, FE reflection — is available):

```lean
-- (A) Digamma bound for Re w ≥ 1 (controls gamma-factor variation
--     around the Poisson–Jensen circle; Mathlib has no digamma bound).
theorem digamma_bound : ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.re →
    ‖Complex.digamma w‖ ≤ C * Real.log (2 + ‖w‖)

-- (B) Differentiated Poisson–Jensen: from the proved `circle_bound`
--     (log|L| ≤ 30·log(N(T+2)) on the circle) + GRH + (A), the
--     off-line bound with the 1/ε uniformity the assembly needs.
theorem logDeriv_offLine_of_circle_bound {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine χ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
      1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s‖
        ≤ (C₀ / ε) * (Real.log (N * (|s.im| + 2))) ^ 2
```

Each of (A) and (B) is a substantial formalisation (Blaschke product
+ holomorphic log on a disc + Cauchy estimates + small-disc zero
counting via Jensen + FE); total is a multi-session project, not a
single burner session. The small-disc zero count itself needs (A)/(B)
machinery plus the functional equation.

Note on the hypothesis shape: the per-ε def
`logDerivStripBoundOffLine χ ε` alone does NOT imply the exponent-3
assembly — the assembly needs the `1/ε` uniformity (the off-line
bound proof must deliver `C ≤ C₀/ε`). The reworked assembly therefore
takes the uniform hypothesis inline (see §9.4), rather than consuming
the def.

### 9.4 Exponent-3 assembly: method

`build_offcheck.py` (scratch generator, deleted after transplant)
extracted the vertical/horizontal helpers + assembly from the module
by doc-comment markers and applied mechanical replacements:
`{C: ℝ}` → `{C ε: ℝ}`; hbound domain `1/2 ≤ s.re` →
`1/2 + ε ≤ s.re`; `{x ε: ℝ}` → `{x: ℝ}` (vertical helpers),
`{x ε T: ℝ}` → `{x T: ℝ}` (horizontal bound); call-site updates
(`perronIntegrand_norm_le_horizontal_of... (by linarith) h2 h3` →
off-line version with `h1` directly). Continuity helper
`continuous_perronIntegrand_re_half_eps` needed NO off-line copy
(takes no hbound). The assembly takes
`{C₀: ℝ} (hC₀: 0 ≤ C₀) (hL: ∀ ε, 0 < ε → ε ≤ 1 → ∀ s,
1/2+ε ≤ s.re → s.re ≤ 2 → ‖(L'/L)(s)‖ ≤ (C₀/ε) * (log(N(|s.im|+2)))^2)`
and concludes
`∃ C, 0 ≤ C ∧ ∀ x ≥ 1, ‖chebPsiSmooth χ x‖ ≤ C * √x * (log(N*x))^3`.
Structure: copy of the original assembly with `ε = 1/log x`,
`hbound := hL ε hε hε2`, `hCL : 0 ≤ C₀/ε`, final constant
`max ((2*C₀*e)*(1 + logSqIntegral/(π*(log 2)^2))) (e/(log 2)^3)`,
small-x case redone at `^3`, large-x final calc gains the
`1/ε = log x` step (`hεinv: 1/ε = Real.log x` via
`rw [hεdef, one_div_one_div]`) and an `hinner` inequality factoring
`√x * log x * ((log N)^2 + K₀/π) ≤ √x * log(Nx) * ((1 + K₀/(π(log 2)^2)) * (log Nx)^2)`.

Errors fixed in the scratch assembly (3, all in `offcheck.lean`):
1. H4 extraction overshot and included the already-declared
   `intervalIntegral_bound_of_pointwise` (duplicate declaration).
   Fix: marker-based extraction (doc-comment starts, not line
   numbers — line numbers had shifted after the falsity transplant;
   also the `Re s = 2` integrability doc is a prefix-collision for
   the `Re s = 1/2 + ε` one, so markers must be full doc starts).
2. `positivity` cannot prove `0 ≤ √x * (log Nx)^3` (odd power; needs
   `Nx ≥ 1`). Fix (two places, small-x max step and large-x max
   step): explicit
   `mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (le_trans hlog2pos.le hlogNx) 3)`.
   (The `0 ≤ e/(log 2)^3` goals DID go through `positivity` — the
   log extension proves `0 < log 2`.)
3. Same H4 overshoot also broke the build script's line-number
   ranges; resolved by the marker-based rewrite.

Transplant: six off-line helpers in a new section
`## Off-line versions of the vertical/horizontal helpers` before the
`## Assembly` section; off-line assembly after the original assembly,
before `end ExplicitFormulaCore`; 7 `#print axioms` lines appended.

Transplant-ordering bug (caught by the full-file check, exit 1):
the falsity theorems were first inserted after line 683, i.e. BEFORE
the `logDerivLineBound` def (line 1124 pre-move), so Lean reported
`logDerivLineBound` unknown and `not_logDerivLineBound_of_zero`
showed `sorryAx`. Fix: moved the whole falsity block
(`logDeriv_lower_bound_near_zero`, `log_two_add_inv_le`,
`not_logDerivLineBound_of_zero`) to immediately AFTER the
`logDerivLineBound` def. Lesson: transplanted theorems must come
after every def they reference — scratch files hide this because they
re-declare the defs up front.

### 9.5 Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/ExplicitFormula.lean` → **exit 0**
  (2599 lines). Only output: the benign manifest warning. No errors,
  no warnings. All 26 `#print axioms` lines = standard axioms only
  (`[propext, Classical.choice, Quot.sound]`), including the three
  falsity theorems and all seven off-line theorems (verbatim in
  `/tmp/ef-final2.log`).
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0**,
  untouched, still exactly 4 sorries (lines 167, 179, 189, 199).
* Zero `sorry`/`admit`/`axiom` in `ExplicitFormula.lean` (the one
  `sorry` grep hit is the word in a pre-existing comment at line 20).
* `git status`: only `ExplicitFormulaCore/ExplicitFormula.lean`
  modified, uncommitted, plus this trace. Scratch files
  `linecheck.lean`, `offcheck.lean`, `build_offcheck.py` deleted after
  transplant verification; logs in `/tmp/ef-final2.log`,
  `/tmp/spec-final.log`, `/tmp/offcheck3.log` (ephemeral).
* The two target defs and the existing assembly statement were NOT
  changed. Everything left UNCOMMITTED for the coordinator.

## 10. Digamma bound PROVED (3CORE-2 digamma burner, Dec 9, 2026)

Blocker (A) from §9.3 is discharged. `ExplicitFormulaCore/Digamma.lean`
(new file, 971 lines) proves the §9.3 proposition verbatim, with `C = 10`:

```lean
theorem digamma_bound : ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.re →
    ‖Complex.digamma w‖ ≤ C * Real.log (2 + ‖w‖)
```

Final verification (Dec 9):
* `lake env lean ExplicitFormulaCore/Digamma.lean` → **exit 0**. Only output:
  the benign manifest warning (`git revision of dependency 'mathlib' changed`).
* `#print axioms ExplicitFormulaCore.digamma_bound` →
  `'ExplicitFormulaCore.digamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`
  (standard axioms only, no `sorryAx`).
* Zero `sorry`/`admit`/`axiom` in the file (the one `sorry` grep hit is the
  word "sorry-free" in the header comment).
* `ExplicitFormula.lean` and `Spec.lean` NOT modified. The coordinator wires
  the new file into the root module + sorry gate and commits. Everything left
  UNCOMMITTED. Scratch files `dcheck0.lean`, `dcheck1.lean`, `dcheckP.lean`
  deleted after transplant verification; logs in `/tmp/dcheck1.log`,
  `/tmp/dcheck1ax.log`, `/tmp/digamma_final.log`, `/tmp/digamma_ax.log`
  (ephemeral).

### 10.1 Route (proved feasible end-to-end)

No Binet/Stirling, no Gamma-integral oscillation estimates — the crude
integral bound fails for large `|Im w|` because `|Γ|` is exponentially small
there. Instead, real series + identity theorem:

1. **Real series (Stage B).** Differentiate `Real.BohrMollerup.logGammaSeq`
   termwise via `hasDerivAt_of_tendstoUniformlyOn` on balls
   (`tendstoUniformlyOn_tsum_nat` M-test with bound `B/(m+1)²`, plus
   `Real.tendsto_harmonic_sub_log.neg` for `log n - harmonic n → -γ`),
   giving `deriv (fun x => Real.log (Real.Gamma x)) x = dlim x` for `x > 0`,
   where `dlim x = -γ - 1/x + ∑' m, x/((m+1)(m+1+x))`. Transfer to complex
   via `HasDerivAt.comp_ofReal` / `HasDerivAt.ofReal_comp` + derivative
   uniqueness, giving `digamma_series_real`:
   `Complex.digamma (↑x + 1) = -↑γ + ∑' m, ↑x/((↑m+1)((↑m+1)+↑x))`.
2. **Complex series (Stage C).** Define `digSeries z = -↑γ + ∑' m,
   z/((↑m+1)((↑m+1)+z))`. It is differentiable on `U' = {z | -1 < z.re}`
   (`hasDerivAt_digSeries`, via `hasDerivAt_of_tendsto_locally_uniformly_on'`
   on balls of radius `(z₀.re+1)/2`, M-test majorant `(c²)⁻¹/(m+1)²`,
   `c = min r 1`). `ψ(·+1)` is analytic on `U'` (`differentiableOn_digamma_shift`:
   `digamma = logDeriv Gamma = deriv Gamma / Gamma` via `Complex.digamma_def`
   + `logDeriv_apply`; Gamma analytic near `w+1` via `DifferentiableOn.analyticAt`
   on a ball of radius `(w+1).re`, `AnalyticAt.deriv` for `deriv Gamma`,
   `DifferentiableAt.fun_comp'` for the shift, `DifferentiableAt.div` with
   `Complex.Gamma_ne_zero_of_re_pos`). `U'` is convex (`convex_U'`,
   `Convex ℝ`, case split on `a = 0` / `b = 0` for the strict inequality),
   hence preconnected. Agreement on real points `2 + 1/(n+2)` accumulating at
   `2` (`Filter.Tendsto.frequently`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`)
   plus `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` gives
   `digamma_series`: `Complex.digamma (z + 1) = digSeries z` for all `-1 < z.re`.
   The identity is kept as a non-private lemma for burner (B).
3. **Bound (Stage D).** For `w` with `Re w ≥ 1`, write `z = w - 1`
   (`Re z ≥ 0`), split at `N = ⌊‖z‖⌋₊ + 1`: head terms
   `‖digTermC z m‖ ≤ 2/(m+1)` (via `‖z‖ ≤ 2‖(m+1)+z‖`, from
   `‖(m+1)+z‖ ≥ (m+1)` by the real-part bound), so head
   `≤ 2 * harmonic N ≤ 2(1 + log N)` (`harmonic_le_one_add_log`); tail
   `‖digTermC z (m+N)‖ ≤ ‖z‖/(m+N+1)²`, so tail `≤ ‖z‖ * ∑' 1/(m+N+1)²
   ≤ ‖z‖/N ≤ 1` (`tsum_one_div_sq_tail_le`, telescoping comparison
   `1/(n+N+1)² ≤ 1/(n+N) - 1/(n+N+1)`, partial sums by induction
   `sum_range_telescope'`, value by `tendsto_nhds_unique`). Total
   `≤ γ + 2(1+L) + 1 ≤ 10L` with `L = log (2 + ‖w‖)`, using `γ < 2/3`
   (`Real.one_half_lt_eulerMascheroniConstant`,
   `Real.eulerMascheroniConstant_lt_two_thirds`) and `log 2 > 0.693`
   (`Real.log_two_gt_d9`).

### 10.2 Mathlib inventory (verified firsthand this session)

Working: `hasDerivAt_of_tendstoUniformlyOn`;
`hasDerivAt_of_tendsto_locally_uniformly_on'` (underscores, not camelCase);
`tendstoUniformlyOn_tsum_nat`; `Summable.sum_add_tsum_nat_add` (method on
`Summable`); `Real.BohrMollerup.tendsto_log_gamma`;
`Real.tendsto_harmonic_sub_log` (+ `.neg`); `summable_one_div_nat_pow`
(needs `Mathlib.Analysis.PSeries`); `harmonic_le_one_add_log` (root namespace,
no hypothesis, needs `Mathlib.NumberTheory.Harmonic.Bounds`);
`Complex.Gamma_ne_zero_of_re_pos`; `DifferentiableOn.analyticOnNhd`
(needs `Mathlib.Analysis.Complex.CauchyIntegral`, takes an `IsOpen` argument);
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`
(needs `Mathlib.Analysis.Analytic.IsolatedZeros`);
`Complex.differentiableAt_Gamma (s) (hs : ∀ m, s ≠ -↑m)` (point FIRST);
`Complex.digamma_def`, `logDeriv_apply`; `AnalyticAt.deriv`;
`DifferentiableAt.fun_comp'` (takes the point `x` FIRST: `fun_comp' w hg hf`,
result is the lambda form, unlike `.comp` which gives `g ∘ f`);
`AnalyticOnNhd.deriv`; `DifferentiableOn.analyticAt`;
`Complex.digamma_apply_add_one`; `Summable.of_norm_bounded`;
`Real.one_half_lt_eulerMascheroniConstant`;
`Real.eulerMascheroniConstant_lt_two_thirds`; `Real.log_two_gt_d9`
(`0.6931471803 < Real.log 2`, NOT `0.693`); `Metric.tendstoUniformlyOn_iff`;
`Metric.tendsto_atTop`; `HasDerivAt.ofReal_comp`, `HasDerivAt.comp_ofReal`;
`Complex.ofReal_tsum`; `tsum_congr`; `HasDerivAt.fun_sum` (lambda form) vs
`HasDerivAt.sum` (Pi-sum form); `DifferentiableOn.sum` (Pi-sum form);
`HasDerivAt.div`; `HasDerivAt.const_add`; `Summable.tendsto_sum_tsum_nat`;
`tendstoLocallyUniformlyOn_iff_filter`; `tendstoUniformlyOnFilter_iff_tendsto`;
`Filter.Tendsto.frequently` (takes `∃ᶠ`, NOT `∀ᶠ` — convert with
`Filter.Eventually.frequently`); `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`;
`Complex.norm_real`; `Complex.abs_re_le_norm`; `Summable.tsum_le_tsum`;
`Real.log_le_log`; `Nat.floor_le`; `Nat.lt_floor_add_one`;
`Convex.isPreconnected`; `Complex.smul_re`; `Complex.norm_natCast`;
`isOpen_lt`; `Complex.continuous_re`; `tendsto_nhds_unique`;
`summable_nat_add_iff` (`Summable (fun n => f (n+k)) ↔ Summable f` —
`.mpr` goes from `Summable f` to the shifted series);
`summable_of_sum_range_le` (needs the bound `c` given explicitly, e.g.
`(c := 1/(N:ℝ))`, else the second goal's `?c` stays a metavariable);
`tendsto_one_div_atTop_nhds_zero_nat` (needs an ascribed expected type or
the `𝕜` metavariable drifts — first attempt produced a spurious
`ContinuousSMul ℚ≥0` synthesis failure); `tendsto_add_atTop_iff_nat`;
`Summable.mul_left`; `tsum_mul_left`; `one_div_le_one_div_of_le`;
`div_le_iff₀`; `div_mul_cancel₀`; `div_le_div_of_nonneg_left`;
`div_le_one`; `norm_sub_le`; `norm_tsum_le_tsum_norm`; `Summable.norm`;
`Complex.continuous_ofReal`; `Finset.sum_apply'` (exists but
`(Finset.sum_apply').symm` needs parens; plain `simp only [Finset.sum_apply]`
is the robust way to discharge Pi-sum/lambda funext goals).

NOT existing / failed: `Finset.sum_apply` with explicit args in the assumed
order (use it only inside `simp only`); `HasSum.telescope` / `Finset.sum_range_sub`
(not found — telescoping partial sums proved by induction instead);
`div_sub_div` (not found — the `1/(n+N) - 1/(n+N+1) = 1/((n+N)(n+N+1))`
step done with `field_simp` + `ring`, with the `≠ 0` facts in context);
`div_le_div_iff` (not found under that name); `Real.harmonic_le_one_add_log`
(root name only); `le_or_lt` (use `le_total`); `inv_le_inv_of_le₀`; `abs_add`;
`tendstoUniformlyOn_iff` (use `Metric.` prefix); `isOpen_ball` (use `Metric.`
prefix); `DifferentiableAt.logDeriv`; bare `sum_add_tsum_nat_add` (method on
`Summable`); `tendstoLocallyUniformlyOn_iff` (use
`tendstoLocallyUniformlyOn_iff_filter`); `TendstoUniformlyOnFilter.mono`;
`HasDerivAt.add_const` produces `(f · + c)`, not `(c + f ·)` — use `const_add`;
`add_le_add_left (h) (c)` in this Mathlib puts `c` on the RIGHT
(`a + c ≤ b + c`) — replaced both uses by `linarith` over a named hypothesis;
`Real.eulerMascheroniConstant_nonneg` (not found — use
`Real.one_half_lt_eulerMascheroniConstant` for `0 < γ`); `n!` factorial
notation fails to parse inside parentheses — use `Nat.factorial n`;
`Real.dist_eq` does not apply to ℂ dist — use `Complex.dist_eq`;
`Finset.sum_range_succ'` puts the shifted sum first;
`gcongr` sometimes closes the goal entirely (then a following tactic errors
"No goals"); `field_simp` sometimes closes the goal (then trailing `ring`
errors); `mul_le_mul_left` is not a rewrite rule; `Set.mem_setOf_eq` is
deprecated — use `Set.mem_ofPred_eq`; `Convex ℂ` is wrong for a subset of ℂ
as a real vector space — `Convex ℝ`; `Complex.digamma` displays as
`(z+1).digamma` in error messages (dot-notation display, same term).

### 10.3 Errors and fixes (this session, `dcheck1.lean`)

* `HasDerivAt.congr_of_eventuallyEq` takes only ONE more argument (the
  function eventuallyEq) — the derivative is fixed separately with
  `.congr_deriv`. Fixed by `refine (hdiv.congr_of_eventuallyEq ?_).congr_deriv ?_`.
* `Finset.sum_apply` explicit-arg order is not (finset, function, point) —
  abandoned explicit use; `simp only [Finset.sum_apply]` discharges the
  funext goal. `Finset.sum_apply'` exists but needs `(… ).symm` parens.
* `le_or_lt` unknown — use `le_total`.
* `mul_le_of_le_one_right` gives `↑m * r ≤ ↑m`, not `r * ↑m ≤ ↑m` — use
  `mul_le_of_le_one_left`.
* `fun m w : ℂ => …` ascribes the type to BOTH binders — write
  `fun (m : ℕ) (w : ℂ) => …`.
* `field_simp` left a numerator identity in `hasDerivAt_digTermC` — added
  `ring` after it (field_simp does NOT always close the goal).
* `DifferentiableOn` goal after `intro w hw` is `DifferentiableWithinAt`,
  not `DifferentiableAt` — finish with `exact hdiv.differentiableWithinAt`.
  Membership `hw : w ∈ {z | -1 < z.re}` is not usable by `linarith` directly
  — introduce `have hw' : -1 < w.re := hw` first.
* `DifferentiableAt.comp` dot-notation misplaces the hypothesis (result came
  back as `?g ∘ f` with `g` a metavariable) — use
  `DifferentiableAt.fun_comp' w hg hf` (point first, lambda-form result).
* `Complex.differentiableAt_Gamma` takes the point first:
  `differentiableAt_Gamma (w+1) (fun m => …)`.
* `∀ᶠ n in Filter.atTop` without a binder type ascribes `n : ℝ` (from the
  `(n:ℝ)` cast inside) — write `∀ᶠ (n : ℕ) in Filter.atTop`.
* `1 / N` with `N : ℕ` in a `≤`-statement over ℝ fails with `HDiv ℝ ℝ ℕ` —
  write `1 / (N:ℝ)`.
* `apply summable_of_sum_range_le (fun n => ?_) (fun n => ?_)` mis-assigns
  the hole goals (first bullet got goal `ℝ`, second got the nonneg goal, and
  the bound `?c` stayed a metavariable) — use
  `refine summable_of_sum_range_le (c := 1/(N:ℝ)) ?_ ?_` with `intro n`
  in each bullet.
* `norm_div` does not split `‖a * b‖` — add `norm_mul` after it.
* `Real.log_two_gt_d9` is `0.6931471803 < Real.log 2` — use the lemma
  directly in `linarith`, not via a `0.693` ascription.
* `congr 1` closed the `digamma_series_real`/`digSeries` agreement goal
  outright (the sides are defeq) — dropped the trailing `tsum_congr` block.
* Doc comment `/-! -/` must come AFTER all `import` lines (transplant bug:
  first `Digamma.lean` check failed with "invalid 'import' command, it must
  be used in the beginning of the file").

## 11. Off-line bound (B): REDUCTION (3CORE-2 off-line burner, Dec 9, 2026)

File: `ExplicitFormulaCore/LogDeriv.lean` (863 lines, NEW, uncommitted).
Check: `lake env lean ExplicitFormulaCore/LogDeriv.lean` — **exit 0 in 16 s**
(only the benign manifest warning). All 12 proved theorems `#print axioms`
= `[propext, Classical.choice, Quot.sound]` only — no `sorryAx`.
`grep sorry|admit|axiom` hits only the word "axioms" in the header comment
and the `#print axioms` lines. `Spec.lean` and `ExplicitFormula.lean`
untouched (`git status` shows only the new file + deleted scratch files).

### 11.1 Verdict

The full (B) is NOT proved. This is a **reduction**, delivered as a
first-class result: 12 proved lemmas/theorems + the exact remaining
blockers as Lean `def` Props + one proved conditional theorem that
reduces (B) to a bound on `(ξ'/ξ)`. The full proof is a multi-session
project; the two remaining blockers are (B1) and (B2) below.

### 11.2 Dependency graph (established this session)

```
(B)  logDerivOffLineBound   (def Prop in LogDeriv.lean; exact §9.3 shape,
                             with the two corrections in §11.3)
  ⇐  logDeriv_offLine_of_completed_bound  (PROVED) + ξ-bound:
       ‖(ξ'/ξ)(s)‖ ≤ (Cξ/ε)·(log(N(|s.im|+2)))²  for 1/2+ε ≤ Re s ≤ 2
         [needs GRH for L(s) ≠ 0; gamma part (C1) absorbed since
          log(N(|t|+2)) ≥ 1 ≥ ε]
  ⇐  (B1) differentiatedPoissonJensen  (def Prop; BLOCKER)
     + (D1) interval_zero_count_of_convexity  (PROVED, conditional on (B2))
     + (C3) divisor_sum_le_of_sup_bound  (PROVED)
     + circle_bound  (proved, K = 30, ZeroCounting.lean)
     + (C4) LFunction_norm_ge_quarter_of_re_eq_two  (PROVED)
  ⇐  (B2) LFunctionConvexityBound  (def Prop; BLOCKER — the deepest
         remaining analytic input)
```

### 11.3 Corrections to the §9.3 statement as written

1. `GRHZerosOnLine` in `Basic.lean` takes NO χ argument — it is a global
   `Prop` (`∀ M [NeZero M] χ s, 0 < s.re → s.re < 1 → L χ s = 0 →
   s.re = 1/2`); use `hGRH : GRHZerosOnLine`.
2. `circle_bound` needs `hprim : DirichletCharacter.IsPrimitive χ`; the
   (B) assembly will need primitivity discharged at the Spec wiring
   (χ primitive there).

### 11.4 What IS proved (all exit 0, standard axioms)

* **(C4) `LFunction_norm_ge_quarter_of_re_eq_two`**: `∀ χ t,
  1/4 ≤ ‖LFunction χ (2 + t·I)‖`. Dirichlet series at Re s = 2 is
  1 + tail; tail ≤ ζ(2) − 5/4 = π²/6 − 5/4 ≤ 3/4 via `hasSum_zeta_two`
  (root namespace) + `Summable.sum_add_tsum_nat_add 2` +
  `Real.pi_lt_d2` (π < 3.15). Template copied from
  `LFunction_norm_le_on_re_two` (`ZeroCounting.lean` ~line 340).
* **(C3) `divisor_sum_le_of_sup_bound`**: for χ ≠ 1, M ≥ 1, sup ‖L χ‖ ≤ M
  on sphere (2+it, 5/2) ⟹ `((∑ᶠ u, divisor (L χ) (closedBall (2+it) 2)
  u : ℤ):ℝ) ≤ log(4M)/log(5/4)`, via
  `AnalyticOnNhd.sum_divisor_le` (centre 2+it, r = 2, R = 5/2) + (C4).
  Multiplicity-weighted, exactly as the differentiated-PJ zero sum
  needs it.
* **`digamma_norm_le_of_quarter_re`**: `∃ C ≥ 0, ∀ w, 1/4 ≤ w.re →
  ‖digamma w‖ ≤ C·log(2+‖w‖)`, C = `2 * max Cd 0 + 8` where Cd is the
  opaque constant from `digamma_bound`. Via `digamma_apply_add_nat`
  (n = 2): ψ(w) = ψ(w+2) − w⁻¹ − (w+1)⁻¹; ‖w⁻¹‖ ≤ 4, ‖(w+1)⁻¹‖ ≤ 1;
  log(2+‖w+2‖) ≤ 2·log(2+‖w‖); 5 ≤ 8·log(2+‖w‖) from
  `Real.log_two_gt_d9`.
* **`hasDerivAt_Gammaℝ`**: for 0 < w.re, `HasDerivAt Gammaℝ
  (Gammaℝ w * (-(log π)/2 + digamma (w/2)/2)) w`. Gammaℝ w =
  π^(−w/2)·Γ(w/2); π-factor via `Complex.cpow_def_of_ne_zero` +
  `Complex.ofReal_log` rewrite to exp form, `HasDerivAt.cexp` +
  linear-factor chain; Γ-factor via `Complex.differentiableAt_Gamma` +
  `HasDerivAt.comp` + `digamma_def`/`logDeriv_apply`.
* **`Gammaℝ_logDeriv_eq`**: `deriv Gammaℝ w / Gammaℝ w =
  -(log π)/2 + digamma (w/2)/2` (via `.deriv` + `mul_div_cancel_left₀`,
  `Gammaℝ_ne_zero_of_re_pos`).
* **`gammaFactor_logDeriv_eq_of_even` / `..._of_odd`** (both
  `omit [NeZero N] in`): gamma factor is `Gammaℝ s` (even) /
  `Gammaℝ (s+1)` (odd); odd case via `deriv_comp` with
  `deriv (fun u => u+1) s = 1` (by `simp`). Log-derivative =
  `-(log π)/2 + digamma (s/2)/2` resp. `-(log π)/2 +
  digamma ((s+1)/2)/2`.
* **(C1) `gammaFactor_logDeriv_bound`**: for χ ≠ 1, `∃ C ≥ 0, ∀ s,
  1/2 ≤ s.re → s.re ≤ 2 → ‖deriv (gammaFactor χ) s / gammaFactor χ s‖
  ≤ C·log(N·(|s.im|+2))`, C = Cd+2. Uses N ≥ 2 from χ ≠ 1
  (by_contra + interval_cases N + `Subsingleton.elim χ 1`), ‖s‖ ≤
  2+|s.im|, log(N(|t|+2)) ≥ log π (via `Real.pi_lt_four`), and the
  digamma shift at w = s/2 or (s+1)/2.
* **(C2) `logDeriv_LFunction_eq_logDeriv_completed_sub_gamma`**: for
  χ ≠ 1, 1/2 ≤ s.re, L χ s ≠ 0: `deriv L s / L s = deriv ξ s / ξ s −
  deriv γ s / γ s`. Via `completedLFunction_eq_mul_gammaFactor`
  eventually near s (ball radius 1/4, `Metric.eventually_nhds_iff_ball`
  after `show ∀ᶠ z in 𝓝 s, …` to unfold `EventuallyEq`),
  `Filter.EventuallyEq.deriv_eq`, `deriv_mul`, then `field_simp` +
  `ring`. Needs `open scoped Topology` for `𝓝`.
* **`one_le_log_N_add_two`**: `1 ≤ log (N*(|t|+2))` for N ≥ 2
  (`omit [NeZero N] in` — the instance is unused).
* **(D1) `interval_zero_count_of_convexity`**: from (B2), `∃ K ≥ 0,
  ((∑ᶠ u, divisor (L χ) (closedBall (2+it) 2) u : ℤ):ℝ) ≤
  K * log(N*(|t|+2))`. Via (C3) with M = max 2 (C·(N(|t|+5))^A):
  sphere points have Re ∈ [−1/2, 9/2] and |Im z| ≤ |t|+5/2
  (`Complex.abs_re_le_norm`, `Complex.abs_im_le_norm`); Re ≤ 2 by
  convexity (rpow monotone, `Real.rpow_le_rpow`, `Real.one_le_rpow`),
  Re ≥ 2 by `LFunction_norm_le_of_two_le_re` (≤ π²/6 ≤ 2);
  log(4M) ≤ [log(4(2+C)) + A·log(5/2) + A]·log(N(|t|+2)) using
  N(|t|+5) ≤ (5/2)·N(|t|+2), log(N(|t|+2)) ≥ log 4 > 1,
  `Real.log_rpow`, `Real.log_le_log`.
* **`logDeriv_offLine_of_completed_bound`**: (B) for `L` follows from
  the same-shaped uniform bound for `ξ`, under GRH (which gives
  `L(s) ≠ 0` for Re s ≥ 1/2+ε: if L s = 0 and Re s < 1, GRH forces
  Re s = 1/2, contradicting Re s ≥ 1/2+ε; if Re s ≥ 1,
  `LFunction_ne_zero_of_one_le_re`) + (C1) + (C2), with
  C₀ = Cξ + Cγ. The gamma `O(log)` term is absorbed into the
  `(Cγ/ε)·log²` term via `log ≥ 1 ≥ ε`.

### 11.5 Exact remaining blockers (Lean `def` Props in `LogDeriv.lean`)

* **(B1) `differentiatedPoissonJensen`**: for analytic f on closedBall
  c R, f c ≠ 0, z ∈ ball c R, f z ≠ 0:
  `deriv f z / f z = (1/(2π)) * ∫ θ in (0)..(2π),
  Real.log ‖f (c + R·exp(θ·I))‖ * K(θ) dθ
  + ∑ᶠ u, (divisor f (closedBall c R) u : ℂ) * (1/(z−u) +
  conj(u−c)/(R² − conj(u−c)·(z−c)))`,
  with kernel `K(θ) = 2·(R² − conj(z−c)·R·exp(θ·I)) /
  ((R·exp(θ·I) − (z−c))² · (R·exp(−θ·I) − conj(z−c)))`
  (derived this session from 2∂P/∂z of the Poisson kernel
  P = (R²−|w|²)/|Re^{iθ}−w|²; verified at w = 0 gives (2/R)e^{−iθ}).
  Conjugation: `starRingEnd ℂ` / `conj` under
  `open scoped ComplexConjugate` (as in `JensenFormula.lean`).
* **(B2) `LFunctionConvexityBound`**: `∃ C A, 0 ≤ C ∧ 0 ≤ A ∧ ∀ z,
  -1 ≤ z.re → z.re ≤ 2 → ‖L χ z‖ ≤ C * (N * (|z.im| + 2)) ^ A`
  (rpow). Its sub-blocker: the sharp gamma ratio via the digamma
  series, split-sum estimate (the crude digamma-integral bound gives
  exp(O(|t|log|t|)), not polynomial — the cancellation in Im ψ along
  the segment is essential).
* The **(B) target itself** as the `def` Prop `logDerivOffLineBound`
  (exact §9.3 shape, with the two corrections of §11.3).

### 11.6 Route analysis (why this decomposition, and the gaps found)

* The full (B) is a multi-session project; the scoped §9.3 route
  ("Blaschke + holomorphic log + Cauchy + small-disc zero counting via
  Jensen + FE") has a **gap found firsthand this session**: the
  small-disc/interval zero count needs Γ-asymptotics (Stirling) /
  convexity, which is in neither Mathlib nor the repo.
* Dependency graph: (B) ⟸ [differentiated Poisson–Jensen for ξ on the
  big disc centred at 2, radius 2T+4] + [short-interval zero count
  N(t+1)−N(t−1) ≪ log(NT)] + [gamma log-derivative bound (C1, proved)]
  + [transfer (C2, proved)].
* Integral term of differentiated PJ does NOT need Stirling:
  ∫|log‖ξ‖‖ ≪ T·log(NT) follows from `circle_bound` + Jensen
  (`AnalyticOnNhd.circleAverage_log_norm`) + a lower bound on
  log‖ξ(2)‖; kernel derivative ≲ 1/T. Zero-sum shells with |γ−t| > 1
  follow from the already-proved total counts (Z)
  (`zeroCount_bound_of_circleBound`); only the |γ−t| ≤ 1 shell needs
  the interval count.
* Interval count ⟸ convexity for L ⟸ sharp gamma ratio +
  Phragmén–Lindelöf three-lines + crude growth. Sharp gamma ratio
  needs the digamma-series split-sum estimate. Mathlib HAS
  `PhragmenLindelof.vertical_strip` but it takes a single constant C
  on both boundary lines, so the three-lines trick (apply to
  L(z)·(z+2)^{-(2-z)/2}) is needed. `sum_divisor_le` with M = sup
  cannot give the interval count from the strip bound alone (sup
  log‖ξ‖ ≈ O(log N) vs log‖ξ(2+it)‖ ≈ −(π/4)|t| loses (π/4)|t|);
  the circle-average form of Jensen is required.
* `Complex.borelCaratheodory` is useless here (verified firsthand by
  the earlier Poisson–Jensen burner; do not re-attempt): it controls a
  function, not its log-derivative, and its ‖f 0‖ term is ~(π/4)T for
  log(ξ/B).

### 11.7 Mathlib inventory verified firsthand this session

* `AnalyticOnNhd.circleAverage_log_norm`,
  `MeromorphicOn.circleAverage_log_norm`,
  `AnalyticOnNhd.sum_divisor_le` (`∑ᶠ divisor (closedBall c |r|) ≤
  log(M/‖f c‖)/log(R/r)`, needs `1 ≤ M`, `f c ≠ 0`, sup M on sphere
  radius |R|) — `Mathlib/Analysis/Complex/JensenFormula.lean`
  lines 307/375/389. `circleAverage_re_herglotzRieszKernel_mul_log`
  exists (line 207); `herglotzRieszKernel c w z =
  ((z−c)+(w−c))/((z−c)−(w−c))` (`Mathlib/Analysis/Complex/Poisson.lean`
  line 37); Jensen file opens `ComplexConjugate` scope.
* `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (Cauchy
  estimate) — `Mathlib/Analysis/Complex/Liouville.lean:76`.
* `PhragmenLindelof.vertical_strip` exists
  (`Mathlib/Analysis/Complex/PhragmenLindelof.lean:275`) with
  same-constant-C boundary bounds + growth `f =O[comap (|im ·|) atTop ⊓
  𝓟 (re ⁻¹' Ioo a b)] fun z ↦ expR (B * expR (c * |z.im|))`,
  c < π/(b−a).
* `Complex.digamma = logDeriv Gamma` (`digamma_def`);
  `digamma_apply_add_one: digamma (s+1) = digamma s + s⁻¹` (needs
  `∀ m, s ≠ -↑m`); `digamma_apply_add_nat`. `logDeriv_apply` (rfl),
  `logDeriv_mul`, `logDeriv_comp` — `Mathlib/Analysis/Calculus/LogDeriv.lean`.
* `gammaFactor χ s = Gammaℝ s` (even) / `Gammaℝ (s+1)` (odd);
  `Gammaℝ s = π^(-s/2) * Gamma (s/2)` (`Gammaℝ_def`);
  `Gammaℝ_ne_zero_of_re_pos`, `Gamma_ne_zero_of_re_pos`,
  `differentiableAt_Gamma (s) (hs: ∀ m, s ≠ -↑m)` (point first).
* `DirichletCharacter.LFunction_eq_LSeries χ (hs: 1 < s.re)`;
  `LSeries.term_def: term f s n = if n = 0 then 0 else f n / ↑n ^ s`;
  `DirichletCharacter.norm_le_one`;
  `LFunction_norm_le_of_two_le_re: 2 ≤ s.re → ‖L χ s‖ ≤ π²/6` (repo,
  `ZeroCounting.lean`); `gamma_norm_le_two_of_re` (repo,
  Euler-integral bound, 1 ≤ Re w ≤ 2 ⟹ ‖Γ w‖ ≤ 2).
* `completedLFunction_one_sub (hχ: IsPrimitive χ) (s):
  completedLFunction χ (1−s) = N^(s−1/2) * rootNumber χ *
  completedLFunction χ⁻¹ s`.
* `hasSum_zeta_two: HasSum (fun n => 1/↑n^2) (π^2/6)` (root namespace;
  `Real.hasSum_zeta_two` does NOT exist). `Real.summable_one_div_nat_pow`;
  `Summable.sum_add_tsum_nat_add (k) (hf)`; `summable_nat_add_iff` —
  pass `(f:= …)` explicitly or higher-order unification times out
  (heartbeat timeout seen at `acheck.lean:40`).
* `Real.pi_lt_d2: π < 3.15`; `Real.pi_gt_three`; `Real.pi_lt_four`;
  `Real.pi_pos`; `Real.log_two_gt_d9`. `Real.pi_lt_315` and
  `Real.pi_lt_d9` do NOT exist; `Complex.norm_inv` does NOT exist (use
  root `norm_inv`); `tsum_eq_zero_add` does NOT exist.
* `HasDerivAt.cexp`, `Complex.hasDerivAt_exp`, `HasDerivAt.const_mul`,
  `HasDerivAt.div_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.comp (x)`,
  `HasDerivAt.add_const (c)`, `deriv_comp (x) (hh₂) (hh)`, `deriv_mul`,
  `HasDerivAt.mul`, `logDeriv_exp: logDeriv cexp = 1`.
  `Complex.norm_real: ‖(r:ℂ)‖ = ‖r‖` (real norm on RHS, not `|r|` —
  needs `Real.norm_eq_abs` then `abs_of_pos`).
  `div_le_div_of_nonneg_right` exists
  (`Mathlib/Algebra/Order/GroupWithZero/Basic.lean:1194`).
* `completedLFunction_norm_le_strip` (‖ξ‖ ≤ N²π²/3 for −1 ≤ Re ≤ 2),
  `completedLFunction_norm_le_of_two_le_re` (‖ξ w‖ ≤
  (π²/6)·(2·(3(T+4))^(T+4)) for Re w ≥ 2, ‖w‖ ≤ 2T+7),
  `completedLFunction_isBigO_strip`, `LFunction_norm_le_on_re_two`
  (repo, `ZeroCounting.lean`).
* `abs_add` does NOT exist — the triangle inequality for `|·|` is
  `abs_add_le`. `one_le_div (hb : 0 < b) : 1 ≤ a / b ↔ b ≤ a`.
  `Real.one_le_rpow (hx : 1 ≤ x) (hz : 0 ≤ z) : 1 ≤ x ^ z`;
  `Real.rpow_le_rpow (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z)`;
  `Real.log_rpow (hx : 0 < x) : log (x ^ y) = y * log x`.

### 11.8 Errors and fixes (LogDeriv.lean assembly, Dec 9)

* `sum_divisor_le` wants `closedBall c |R|` / `sphere c |R|` — the
  `|·|` must be discharged with `show |(5:ℝ)/2| = 5/2 by norm_num`
  rewrites.
* `-(Real.log Real.pi)/2` elaborates at ℝ inside standalone norms
  (needs explicit `((Real.log Real.pi : ℂ))` coercion).
* `add_le_add_right` adds on the LEFT in this Mathlib (and
  `add_le_add_left` adds on the RIGHT — the names are swapped vs.
  intuition); fixed by using `add_le_add le_rfl h` everywhere.
* `simp at hs` does not close `1/2 ≤ (0:ℂ).re` (use `norm_num at hs`);
  `positivity` cannot prove `1 ≤ …` goals (use
  `linarith [norm_nonneg …]`); `rw [← hLne]` invalid;
  `HasDerivAt.neg` gives Pi-neg form (use `(-u)/2` form, not `-(u/2)`,
  for the linear factor); `rw [← add_assoc]` vs `rw [add_assoc]`
  direction matters.
* `omit [NeZero N] in` must come BEFORE a doc comment, not after it
  ("unexpected token 'omit'; expected 'lemma'").
* `← mul_add` pattern `?a * ?b + ?a * ?c` does not match
  `(Cξ/ε)*L² + (Cγ/ε)*L²` (common factor on the RIGHT) — use
  `← add_mul` first, then `← add_div`.
* Tactic-block ordering bug: an `exact` referencing `h1`/`h2` was placed
  before the `have h1`/`have h2` lines — moved to the end of the block.
* `Real.log_mul` needs `≠ 0` arguments (use `by positivity` /
  `by norm_num`), `Real.log_rpow` needs `0 < x`.

### 11.9 Files

* `ExplicitFormulaCore/LogDeriv.lean` — the deliverable (863 lines).
* Scratch files `probe0.lean`, `probe1.lean`, `probe2.lean`,
  `acheck.lean`, `bcheck.lean` (repo root) — DELETED after transplant
  verification (logs in `/tmp/probe0.log`, `/tmp/probe1.log`,
  `/tmp/probe2.log`, `/tmp/acheck.log`, `/tmp/bcheck.log`,
  `/tmp/logderiv.log`, `/tmp/logderiv2.log`, `/tmp/logderiv3.log`).

### 11.10 Next steps (for the coordinator / next burner)

1. Wire `LogDeriv.lean` into the root module + sorry gate (coordinator).
2. Attack (B2) first: the sharp gamma ratio via the digamma-series
   split-sum estimate, then Phragmén–Lindelöf three-lines to get
   `LFunctionConvexityBound`. (B2) is the deepest remaining analytic
   input; (D1) already converts it into the interval count.
3. Attack (B1): differentiated Poisson–Jensen from Jensen's formula
   (`AnalyticOnNhd.circleAverage_log_norm` +
   `circleAverage_re_herglotzRieszKernel_mul_log`) by differentiating
   under the integral sign — or from the Poisson–Jensen formula for
   `log ‖f‖` directly.
4. Assemble (B): (B1) + (D1) + (C3) + `circle_bound` + (C4) give the
   ξ-bound; `logDeriv_offLine_of_completed_bound` (proved) converts it
   to (B). Note the assembly needs the integral term
   `(1/2π)∫ |log‖ξ‖‖ ≪ T·log(NT)` on the big circle (from
   `circle_bound` + circle-average Jensen + log‖ξ(2)‖ ≥ −4) and the
   kernel bound — neither attempted this session.

## 12. Convexity bound (B2) PROVED (3CORE-2 convexity burner, Dec 9, 2026)

### 12.0 Verdict: PROVED for χ ≠ 1; FALSE for χ = 1

* `LFunctionConvexityBound_of_ne_one : ∀ {χ : DirichletCharacter ℂ N}, χ ≠ 1 →
  LFunctionConvexityBound χ` — proved, exit 0, standard axioms only.
  Witnesses: `C = 8 * ∏ p ∈ N.primeFactors, (1 + p)`, `A = 7/2`.
* `not_LFunctionConvexityBound_one : ¬ LFunctionConvexityBound 1` — proved,
  exit 0, standard axioms only. The def as stated is FALSE for the trivial
  character: `L(1,·)` has a genuine pole at `s = 1`
  (`DirichletCharacter.LFunctionTrivChar_residue_one`: `(s−1)·L(1,s) → ∏_{p|N}(1−p⁻¹) > 0`,
  so `|L| ~ c/|s−1| → ∞` while the RHS stays bounded near `s = 1`).
  Follows the §8/§9 precedent: prove the true fragment for χ ≠ 1 (the case
  (D1)/(B) need — both assume `hχ : χ ≠ 1`) and prove the falsity for χ = 1.
* Consequence: (D1) `interval_zero_count_of_convexity` is now UNCONDITIONAL
  for χ ≠ 1 (feed it `LFunctionConvexityBound_of_ne_one hχ`). The only
  remaining blocker for (B) is (B1) differentiated Poisson–Jensen.
* Deliverable: `ExplicitFormulaCore/LogDeriv.lean` (~2320 lines, was 863).
  Def `LFunctionConvexityBound` untouched (only its doc comment + the file
  header updated to record the proved status). `lake env lean
  ExplicitFormulaCore/LogDeriv.lean` exit 0, zero errors, zero warnings
  (apart from the environmental manifest-out-of-date warning), zero `sorry`
  in the whole file. `lake build ExplicitFormulaCore.LogDeriv` exit 0
  (3731 jobs). Left UNCOMMITTED for the coordinator.

### 12.1 Route (differs from the brief's suggested digamma-series route)

The brief suggested the sharp gamma ratio via the digamma-series split-sum
estimate. That was NOT used: the reflection formula gives exact
norm-squared identities, so the ratio is polynomial with elementary real
analysis only — no series, no cancellation argument needed.

* Three-lines with a CONSTANT real exponent −3/2, not an interpolated
  complex exponent: `f(z) = L(χ,z)·(z+2)^(-3/2:ℂ)`. On `Re z = 2`,
  `‖f‖ ≤ π²/6`; on `Re z = −1`, `‖f‖ ≤ 2N²` (via the gamma ratio +
  `(|t|+2)/‖z+2‖ ≤ 3` since `‖z+2‖² = 1+t²` there). Hence `‖L(z)‖ ≤
  2N²·‖z+2‖^{3/2} ≤ 8·(N(|t|+2))^{7/2}` on the strip.
* Growth condition for `vertical_strip` (c = 1 < π/3) from a crude strip
  bound via the uniform `‖ξ‖ ≤ K` (`completedLFunction_norm_le_of_mem_strip`,
  primitive case not needed — D2 uses only `hχ`) plus a gamma lower bound
  via reflection + double shift.
* Imprimitive χ ≠ 1 reduces to primitive `χ.primitiveCharacter` via
  `DirichletCharacter.LFunction_changeLevel`; the Euler-factor product over
  `N.primeFactors` is a constant depending only on `N`, absorbed into `C`
  (no sharp Euler bound needed).

### 12.2 What was proved (all exit 0, standard axioms)

Stage A (helpers): `norm_cpow_ofReal` (`‖w^(c:ℂ)‖ = ‖w‖^c`, w ≠ 0),
`sinh_nonneg_of_nonneg`, `sinh_nonpos_of_nonpos`, `norm_sin_le_exp_abs_im`
(`‖sin z‖ ≤ exp|Im z|` via `Complex.sin_eq`), `cosh_div_sinh_le`
(coth x ≤ 1+1/x, x > 0), `sinh_div_cosh_le_one` (tanh ≤ 1, x ≥ 0).

Stage B (sharp gamma ratio): `gamma_one_sub_norm_sq` (t ≠ 0:
`‖Γ(1−it/2)‖² = π|t|/(2 sinh(π|t|/2))`), `gamma_half_add_norm_sq`
(`‖Γ(1/2+it/2)‖² = π/cosh(πt/2)`), `gamma_ratio_even`
(`‖Γ(1−it/2)/Γ(−1/2+it/2)‖ ≤ (|t|+2)^(3/2)`),
`gamma_ratio_odd` (t ≠ 0: `‖Γ(3/2−it/2)/Γ(it/2)‖ ≤ (|t|+2)^(3/2)`).

Stage C (Re = −1 bound): `LFunction_norm_le_on_re_neg_one_of_primitive`
(`‖L(χ,z)‖ ≤ (N²/3)·(|z.im|+2)^(3/2)` for primitive χ, `z.re = −1`).
The `hχ : χ ≠ 1` hypothesis was DROPPED (linter-flagged unused; the bound
holds for every primitive χ — χ ≠ 1 is only needed later, for
differentiability of L on the strip). FE transfer
(`completedLFunction_one_sub` at `1−z`), gamma ratio (B), `‖L(χ⁻¹,1−z)‖ ≤
π²/6`, `‖rootNumber‖ ≤ √N`, `‖N^{(1−z)−1/2}‖ = N^{3/2}`. Odd case, t = 0
handled via `Odd.LFunction_neg_two_mul_nat_sub_one 0` (`L(χ,−1) = 0`).
Parity of χ⁻¹ via `MulChar.inv_apply_eq_inv'` (χ⁻¹(−1) = (χ(−1))⁻¹ is NOT
`rfl`; `MulChar.inv_apply`/`Ring.inverse_eq_inv` do not apply — the domain
is `ZMod N`, not `(ZMod N)ˣ`).

Stage D1 (gamma lower bound): `gamma_norm_ge_of_mem_strip`
(`1/(4·exp(π|u.im|)·(3R)^R) ≤ ‖Γ u‖` for `−1/2 < Re u < 3/2`,
`1/2 ≤ |Im u|`, `|Im u|+5 ≤ R`). Reflection
(`Gamma_mul_Gamma_one_sub`) + double shift (`Γ(3−u) = (2−u)(1−u)Γ(1−u)`,
denominators `‖1−u‖, ‖2−u‖ ≥ 1/2` from `|Im u| ≥ 1/2`),
`‖Γ(3−u)‖ ≤ 2(3R)^R` (`gamma_norm_le_of_one_le_re`),
`‖sin(πu)‖ ≤ exp(π|Im u|)`.

Stage D2 (crude strip bound): `LFunction_mul_cpow_norm_le_of_mem_strip`
(`‖L(χ,z)·(z+2)^(-3/2:ℂ)‖ ≤ (K+1)·exp(200·exp|z.im|)` for `−1 < Re z < 2`,
`1 ≤ |Im z|`). `hprim` dropped (linter-verified unused).

Stage D3 (IsBigO): `LFunction_mul_cpow_isBigO_strip` (c = 1, B = 200),
via the atTop/comap eventually pattern of
`completedLFunction_isBigO_strip`.

Stage E (three-lines): `LFunctionConvexityBound_of_primitive`
(C = 8, A = 7/2). `DiffContOnCl` built manually:
`DifferentiableOn` on the open strip + `ContinuousOn` on the closure
(closure ⊆ closed strip via `closure_minimal`), both via
`DifferentiableOn.cpow_const`/`ContinuousOn.cpow_const` with
`z+2 ∈ Complex.slitPlane` (Re(z+2) > 1). Boundary constants `2N²` both
lines. Final conversion: `‖L‖ = ‖f‖·‖z+2‖^{3/2}`, `‖z+2‖ ≤ 2(|t|+2)`,
`2^{3/2} ≤ 4`, `N² ≤ N^{7/2}`, `(|t|+2)^{3/2} ≤ (|t|+2)^{7/2}`.

Stage F (imprimitive reduction): `LFunctionConvexityBound_of_ne_one`
(C = `P * C₀` with `P = ∏_{p|N}(1+p)`, A = 7/2).

Stage G (falsity): `not_LFunctionConvexityBound_one`, via the residue
(`(s−1)·L(1,s) → R ≠ 0`) against the squeeze `t·L(1+t) → 0` along
`t ↦ 1+t`, `t ∈ (0,1)` (the `t < 1` restriction is ESSENTIAL: the bound
only applies for `Re z ≤ 2`).

### 12.3 `#print axioms` (verbatim, `axiomcheck.lean`, exit 0)

```
'ExplicitFormulaCore.LFunctionConvexityBound_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.not_LFunctionConvexityBound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunctionConvexityBound_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_mul_cpow_isBigO_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_norm_le_on_re_neg_one_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.gamma_ratio_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.gamma_ratio_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.gamma_norm_ge_of_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_mul_cpow_norm_le_of_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 12.4 Errors and fixes (this session)

* D2 one-div chains (both parities): `mul_le_mul_of_nonneg_left` does not
  unify against `(4*exp1)*P ≤ (4*exp2)*P` — the common factor `P` is on the
  RIGHT, so `mul_le_mul_of_nonneg_right _ hPnn` must come FIRST, then
  `mul_le_mul_of_nonneg_left`. (The two applies were in the wrong order.)
* D2 single-step `calc` in `hLbound`: Lean reports "invalid 'calc' step,
  relation expected" at the following `have` — a single-step calc whose
  step proof is a `by` block does not parse cleanly here. Replaced by a
  direct proof (`apply mul_le_mul ...; have h1 ...; rwa ...`).
* D2 parse confusion: the file's parens were balanced; the EOF parse error
  was a cascade of the single-step calc above. Bisected with truncated
  copies (`trunc_test.lean`, `trunc2.lean`, `trunc3.lean`).
* D3: `IsBigO` is a def, not an inductive — `refine ⟨1, ..., 200, ?_⟩`
  fails with "Invalid ⟨...⟩ notation". D3 proves the `=O[...]` directly;
  the `∃ c < π/3, ∃ B` packaging belongs to the `vertical_strip` call site
  (Stage E), as in `completedLFunction_norm_le_strip`.
* Stage E `hdiff`: `continuousOn_const` takes `c` IMPLICITLY —
  `continuousOn_const (2 : ℂ)` elaborates to a `ContinuousWithinAt`
  term. Use `continuousOn_const (c := (2 : ℂ))`.
* Stage E `hnorm2`: after `rw [h1, h2]`, `norm_num` leaves `t * t = t ^ 2`;
  use `ring` (normSq gives `*`, not `^2`, on the nose).
* Stage E `hprod`: trailing `rw [..., div_eq_mul_inv]` leaves
  `X * Y⁻¹ = X / Y` unsolved — finish with `exact (div_eq_mul_inv _ _).symm`.
* Stage E `vertical_strip` application: with a type ascription on `hfz`,
  higher-order unification assigns `?f := HMul.hMul (LFunction χ z)` (wrong)
  from the expected type. Drop the ascription (`have hfz :=
  vertical_strip ...`) so `f` is inferred from `hdiff`.
* Stage E `hcpow3`: `((3/2:ℝ):ℂ) = (3/2:ℂ)` is NOT proved by `norm_cast`
  (leaves `↑(3/2) = 3/2` unsolved — verified in `probeE.lean`), but IS by
  `simp`. (The `(-3/2)` version IS proved by `norm_cast`.)
* Stage F `hχ₀`: `set` folds only pre-existing occurrences, so
  `changeLevel_primitiveCharacter` elaborated after the `set` still shows
  `χ.primitiveCharacter`, not `χ₀` — use `rw [← hχ₀def]` (not `rw [hχ₀def]`).
* Stage F `hprim₀`: `primitiveCharacter_isPrimitive` takes χ EXPLICITLY
  (`DirichletCharacter.primitiveCharacter_isPrimitive χ`); same for
  `DirichletCharacter.norm_le_one χ₀ _`.
* Stage F `hprod`: `Finset.prod_le_prod` in this rev requires
  `[MulLeftMono N]` and takes only the `≤` hypothesis — `MulLeftMono ℝ`
  does NOT exist (multiplication by negatives reverses order). Use
  `Finset.prod_le_prod₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i)`.
* Stage F `hpow`: `Complex.norm_cpow_eq_rpow_re_of_pos` expects the base
  as `((p:ℝ):ℂ)` (double cast), but the goal has `(p:ℂ)` (direct cast) —
  first `rw [← Complex.ofReal_natCast]`.
* Stage F per-factor calc: `add_le_add_left h 1` in this rev gives
  `a + 1 ≤ b + 1` (adds on the RIGHT), not `1 + a ≤ 1 + b` — replaced by
  `linarith` from the `mul_le_mul` bound.
* Stage G `hpc`: there is NO `LE ℂ` instance (ℂ is not ordered) —
  `(2:ℂ) ≤ (p:ℂ)` is ill-typed, not just unproved. Use cast injectivity
  (`exact_mod_cast h` gives `p = 1` in ℕ) + `omega`.
* Stage G `hpath`: `add_left_eq_self` does not exist in this rev — use
  `linear_combination hcon` to get `(t:ℂ) = 0` from `1 + (t:ℂ) = 1`.
* Stage G `hlim0`: `tendsto_id` does not exist — use
  `(continuous_id.mul_const K).tendsto 0` + `simpa` + `mono_left
  nhdsWithin_le_nhds`.
* Stage G `hto0`: the norm-tendsto lemma is
  `tendsto_zero_iff_norm_tendsto_zero` (not `tendsto_iff_norm_tendsto_zero`).
* Stage G squeeze: `ht : t ∈ Set.Ioi 0` is a MEMBERSHIP, and `linarith`
  cannot use it as `0 < t` — extract `ht0 := Set.mem_Ioi.mp ht`.
  REAL BUG caught here: the squeeze needs `Re(1+t) = 1+t ≤ 2`, i.e. `t ≤ 1`,
  which fails for `t > 1` — restrict to `t ∈ (0,1)` via
  `mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 ...))`
  (note: `Ioo_mem_nhdsWithin_Ioi` and `Set.Iio_mem_nhds` do NOT exist in
  this rev — the un-namespaced `Iio_mem_nhds` does).
* Stage G `hto0` squeeze: pass `hlim0` as the `g0` argument directly
  (`refine squeeze_zero' _ ?_ hlim0`) so the bounding function `g` is fixed
  upfront; otherwise the second bullet's expected type shows `g` unified
  with the wrong function.
* `squeeze_zero'` (eventually version) is the right squeeze lemma;
  `squeeze_zero` needs the bound for ALL `t` (false for `t ≤ 0`).
* `haveI` for the `NeZero χ.conductor` instance triggers a style linter
  warning — plain `have` suffices (local class hypotheses are used by TC
  synthesis).

### 12.5 Verified Mathlib/repo facts (firsthand, Dec 9, 2026)

* `PhragmenLindelof.vertical_strip` hB filter is
  `comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)`; `expR` there is a
  local notation for `Real.exp` (`PhragmenLindelof.lean:52`). A D3-style
  IsBigO stated with `(fun z => |z.im|)` is accepted by `refine ⟨c, ?_, B,
  hO⟩` (defeq with `_root_.abs ∘ Complex.im`).
* `DiffContOnCl ℂ f s` is a structure with fields `differentiableOn` /
  `continuousOn`; `Differentiable.diffContOnCl` needs global
  differentiability (used for ξ in `ZeroCounting.lean:594`), NOT usable for
  `L·(z+2)^(-3/2)` (branch cut) — build manually.
* `DifferentiableOn.cpow_const (hf) (h0 : ∀ x ∈ s, f x ∈ slitPlane)`,
  `ContinuousOn.cpow_const` similarly; `Complex.slitPlane = {z | 0 < z.re ∨
  z.im ≠ 0}` (`Complex/Basic.lean:628`).
* `Complex.cpow_add (y z : ℂ) (hx : x ≠ 0) : x^(y+z) = x^y * x^z` (RHS is
  the product — use `←` to combine).
* `sq_le_sq₀ (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2 ≤ b^2 ↔ a ≤ b`.
* `DirichletCharacter.changeLevel_primitiveCharacter :
  (changeLevel χ.conductor_dvd_level) χ.primitiveCharacter = χ`;
  `DirichletCharacter.conductor_dvd_level`, `conductor_ne_zero`,
  `changeLevel_one (h : d ∣ n) : changeLevel h 1 = 1`,
  `DirichletCharacter.norm_le_one (χ) (a : ZMod n) : ‖χ a‖ ≤ 1`
  (Bounds.lean:37), `Finset.norm_prod_le` (product of norms),
  `LFunction_changeLevel (hMN) (χ) (h : χ ≠ 1 ∨ s ≠ 1)`.
* `DirichletCharacter.LFunctionTrivChar_residue_one :
  Tendsto (fun s ↦ (s-1) * LFunctionTrivChar N s) (𝓝[≠] 1)
  (𝓝 ∏ p ∈ N.primeFactors, (1 - (p:ℂ)⁻¹))`.
* `tendsto_nhds_unique [T2Space] [NeBot l]` (Hausdorff.lean:181);
  `squeeze_zero'` (Pseudo/Lemmas.lean:32);
  `tendsto_zero_iff_norm_tendsto_zero`.
* `-3/2: ℝ` parses as `(-3)/2`, not `-(3/2)` — `Real.rpow_neg`'s pattern
  `x^(-?y)` does not match it; write `-(3/2:ℝ)` where `rpow_neg` must apply.
  (Still in force from §11.8, plus: `norm_cast` proves the `(-3/2)` cast
  identity but NOT the `(3/2)` one — use `simp` there.)

### 12.6 Files

* `ExplicitFormulaCore/LogDeriv.lean` — the deliverable (~2320 lines).
  New content inserted after `interval_zero_count_of_convexity`, before
  `differentiatedPoissonJensen` (line ~751); def at line 581 untouched.
* Scratch files `b2check.lean`, `probeB.lean`, `probeB2.lean`,
  `probeB3.lean`, `probeC.lean`, `probeC2.lean`, `probeC3.lean`,
  `probeD.lean`, `probeE.lean`, `probeF.lean`, `trunc_test.lean`,
  `trunc2.lean`, `trunc3.lean`, `axiomcheck.lean` (repo root) — DELETED after
  transplant verification.

### 12.7 Next steps (for the coordinator / next burner)

1. (B2) is DONE. (D1) is unconditional for χ ≠ 1 — the coordinator can
   feed `LFunctionConvexityBound_of_ne_one hχ` into
   `interval_zero_count_of_convexity` wherever the interval count is needed.
2. Attack (B1): differentiated Poisson–Jensen (§11.10 item 3, unchanged).
3. Assemble (B): (B1) + (D1) + (C3) + `circle_bound` + (C4) as in §11.10
   item 4.
4. Note for the record: the sharp gamma ratio did NOT need the digamma
   series — the reflection-formula route is shorter. If a future target
   needs the digamma-series split-sum estimate, it remains unwritten.

## 13. Differentiated Poisson–Jensen (B1) PROVED (3CORE-2 B1 burner, Dec 9, 2026)

`differentiatedPoissonJensen_proof : differentiatedPoissonJensen` in
`ExplicitFormulaCore/LogDeriv.lean`. `lake env lean
ExplicitFormulaCore/LogDeriv.lean` exit 0 (68 s), zero `sorry`/`admit`/`axiom`
in the file, standard axioms only for every new theorem (see §13.6). The
def's statement is untouched; only its doc comment and the file-header
status lines were updated. (B1) is unconditional complex analysis — no GRH
anywhere. With (B2) proved Dec 9 (§12), (B) now has its last missing piece:
the coordinator can assemble (B) from (B1) + (D1) + (C3) + `circle_bound`
+ (C4) as in §11.10 item 4.

### 13.1 Statement check (before burning hours): the def is TRUE as stated

* Kernel `K(θ) = 2∂P/∂z` of the Poisson kernel, verified by direct
  Wirtinger computation; also `K = 2ζ/(ζ−v)²` with `ζ = Re^{iθ}`,
  `v = z−c` (cross-multiplying uses `ζ·ζ̄ = R²`).
* Zero term `1/(w−a) + ā/(R²−āw)` matches the `(1/2)·(g'/g)`-doubled
  Blaschke factor `g(w) = R(w−a)/(R²−āw)`.
* Sanity checks: `f ≡ 1` (both sides 0); `f(z) = z`; `f(z) = z−a`.
  Boundary zeros (`|u−c| = R`) contribute 0 to the zero sum, so summing
  the divisor over the closed ball is harmless.

### 13.2 Parenthesization trap (found at the final step — read this first)

The def's divisor sum sits INSIDE the circle integral as elaborated:
`∫ θ, ... + ∑ᶠ u, ...` binds the `+ ∑ᶠ` into the integrand, i.e. the def
reads `(1/2π) ∫ θ, (log|f| · kernel(θ) + ∑ᶠ u, (divisor) u · β_u)`.
Verified by probing `intervalIntegral.integral_add` (it fires on the
def's integrand, so the sum is inside) and by the elaborated goal
display (the `+ ∑ᶠ` is indented under the integral body). The def is
still TRUE and still the usual formula: the sum is constant in `θ`, so
`(1/2π) ∫₀^{2π} (A θ + S) dθ = (1/2π) ∫ A θ dθ + S`. The proof handles
it by splitting the integral (`intervalIntegral.integral_add` +
`intervalIntegral.integral_const`, `(2π − 0) • S`, then `1/(2π) · 2π = 1`
via `div_mul_cancel₀`). This is recorded in the def's doc comment.
DO NOT "fix" the def's parentheses — the statement is true as written.

### 13.3 Route (5 steps, all in `LogDeriv.lean`)

1. **Kernel identity** (`diffPoissonKernel_eq`): the def's kernel equals
   `2ζ/(ζ−v)²`, the complex derivative of the Herglotz–Riesz kernel in
   its second argument (`hasDerivAt_herglotzRieszKernel`).
2. **Holomorphic Poisson integral** (`poissonIntegralHol`,
   `hasDerivAt_poissonIntegralHol`): `Φ(w) = (1/2π)∫ log‖f‖·(Herglotz–
   Riesz kernel) dθ`, differentiated under the integral sign via
   `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   (dominated on `ball w₀ ρ`, `ρ = (R−‖w₀−c‖)/2`, bound
   `θ ↦ (2R/(R−r)²)·|log‖f‖|`).
3. **Poisson–Jensen value formula** (`poissonJensen_value`): `log‖f w‖ =
   (Φ w).re + ∑ᶠ u, (D u:ℝ)·log‖R(w−u)/(R²−conj(u−c)(w−c))‖`, via the
   factorization (`exists_factorization`, from
   `MeromorphicOn.extract_zeros_poles` + Lemma A
   `meromorphicOrderAt_ne_top_of_analyticOnNhd`), the codiscrete
   `extract_zeros_poles_log` transport to the sphere, the per-factor
   identities `circleAverage_log_sub` (interior via
   `HarmonicOnNhd.circleAverage_re_herglotzRieszKernel_smul` on
   `log‖(R²−conj(u−c)(x−c))/R‖`; boundary via Mathlib's
   `circleAverage_re_herglotzRieszKernel_mul_log`), and the per-factor
   Blaschke identity.
4. **Log-norm Fréchet derivative** (`hasFDerivAt_log_norm`):
   `w ↦ log‖φ w‖` has real derivative `h ↦ Re((φ'/φ z)·h)`, via
   `log‖φ w‖ = (1/2)·log((φ w·conj(φ w)).re)`; plus
   `hasFDerivAt_re_of_hasDerivAt` for `w ↦ (φ w).re`.
5. **Assembly** (`differentiatedPoissonJensen_proof`): value formula near
   `z` (where `f ≠ 0`) ⇒ the Fréchet derivatives of `log‖f‖` and of the
   sum side agree (`HasFDerivAt.unique` + `congr_of_eventuallyEq`);
   evaluating the linear-map identity at `h = 1` and `h = i`
   (`Complex.mul_I_re`) gives the re/im parts; `Complex.ext` + the
   per-factor identity `hbeta` (`deriv (B u) z / B u z = β_u`, via the
   div rule + `field_simp` + `ring`) gives
   `deriv f z / f z = deriv Φ z + ∑ᶠ u, (D u:ℂ)·β_u`; the kernel
   identity converts `deriv Φ z` to the def's integral (§13.2).

### 13.4 New lemmas (all in `LogDeriv.lean`, in order)

`diffPoissonKernel_eq`, `hasDerivAt_herglotzRieszKernel`,
`poissonIntegralHol` (def), `hasDerivAt_poissonIntegralHol`,
`poissonIntegrand_integrable`, `re_poissonIntegralHol`,
`meromorphicOrderAt_ne_top_of_analyticOnNhd`,
`exists_factorization`, `Complex.div_ofReal_re`,
`circleAverage_log_sub_of_interior`,
`circleAverage_log_sub_of_boundary`, `circleAverage_log_sub`,
`continuous_re_herglotzRieszKernel_circleMap`,
`circleIntegrable_re_kernel_mul`, `circleIntegrable_finset_sum`,
`finprod_fun_apply`, `poissonJensen_value`, `hasFDerivAt_log_norm`,
`hasFDerivAt_re_of_hasDerivAt`, `hasFDerivAt_finset_sum`,
`ContinuousLinearMap.finset_sum_apply`, `Complex.re_finset_sum`,
`Complex.im_finset_sum`, `derivPoissonIntegrand_integrable`,
`differentiatedPoissonJensen_proof`.

### 13.5 Errors / fixes (exact Lean error text for the hard ones)

* `Complex.mul_I_re` etc. probed first: `ring` FAILS on
  `conj (exp (θ * I)) = exp (-θ * I)` after the `rw`s
  (`The ring tactic failed to close the goal. Use ring_nf...`) because
  plain `ring` does not normalize the coercion `↑(-θ)` to `-↑θ`;
  `ring_nf` closes it.
* `HasDerivAt.const_mul` produces derivative `↑R * 1`, not `↑R`, and
  function `fun y => ↑R * (id y - u)`:
  `error: Type mismatch / HasDerivAt.const_mul (↑R) ... has type
  HasDerivAt (fun y => ↑R * (id y - u)) (↑R * 1) z but is expected to
  have type HasDerivAt (fun w => ↑R * (w - u)) (↑R) z`.
  Fix: `.congr_deriv (by simp)`.
* `field_simp` in `hbeta` left `(↑R² + c·conj(u−c) − conj(u−c)·z)⁻¹`
  in the goal and `ring` could not close it: `field_simp` did not know
  the Blaschke denominator was nonzero (only `z − u ≠ 0` was in
  context). Fix: `have hDd : (R:ℂ)^2 - conj (u - c) * (z - c) ≠ 0 :=
  hden u hu` before `field_simp`.
* `rw [h0]` on a goal `(fun i => ↑(D i) * ...) u = 0`:
  `error: Tactic rewrite failed: Did not find an occurrence of the
  pattern D u` — the `D u` is under an un-beta-reduced lambda
  application. Fix: `show (↑(D u) : ℂ) * (...) = 0` first.
* `Complex.re_finset_sum` / `Complex.im_finset_sum` do NOT apply to a
  finsum `∑ᶠ`: `error: Tactic rewrite failed: Did not find an
  occurrence of the pattern (∑ i ∈ ?m, ?f i).re in the target
  expression (∑ᶠ (u : ℂ), ...).re`. Fix: convert the finsum to the
  Finset sum over `S` first (`finsum_eq_sum_of_support_subset`).
* `ContinuousLinearMap.restrictScalars_apply` does NOT exist
  (`error(lean.unknownIdentifier)`); restrictScalars application is
  defeq only — drop it from `simp only` sets and let `exact` close by
  defeq. `ContinuousLinearMap.add_apply` / `smul_apply` are deprecated;
  use root `add_apply` / `smul_apply`.
* `add_left_inj` is the RIGHT-cancel iff in this Mathlib rev
  (pattern `?b + ?a = ?c + ?a`); use `congr 1` to strip a common
  summand instead.
* `field_simp` at the very end mangled the goal (it normalized INSIDE
  the integrals, producing two syntactically different integral atoms
  `ring` cannot identify). Fix: finish the `(1/2π)·(2π) = 1` arithmetic
  by hand — `rw [mul_add]`, `congr 1`, `← mul_assoc`,
  `div_mul_cancel₀ 1 h2π`, `one_mul` — never `field_simp` a goal
  containing integrals.
* Transplant gotcha 1: the theorem must come AFTER the def in the file.
  Placing `differentiatedPoissonJensen_proof` before the def made Lean
  elaborate `differentiatedPoissonJensen` as a fresh auto-bound sort
  variable: `error: type of theorem
  ExplicitFormulaCore.differentiatedPoissonJensen_proof is not a
  proposition / {differentiatedPoissonJensen : Sort u_1} →
  differentiatedPoissonJensen`. Helper lemmas stay before the def;
  only the theorem moved after it.
* Transplant gotcha 2: `b1check.lean` used `open Metric Complex
  MeasureTheory`; `LogDeriv.lean` does not. `circleMap`,
  `herglotzRieszKernel`, `continuous_circleMap` are root-namespace
  Mathlib names (fine), but `volume`, `Integrable`,
  `AEStronglyMeasurable` need `MeasureTheory.` qualification (31 / 15 /
  5 occurrences). `IntervalIntegrable` and `intervalIntegral.*` are
  root-namespace and need no qualification.

### 13.6 Axioms (`#print axioms`, verbatim, in the transplanted file)

```
'ExplicitFormulaCore.differentiatedPoissonJensen_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.poissonJensen_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.hasDerivAt_poissonIntegralHol' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.hasFDerivAt_log_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.derivPoissonIntegrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.exists_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.hasFDerivAt_re_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 13.7 Files

* `ExplicitFormulaCore/LogDeriv.lean` — the deliverable (3835 lines;
  +1506/−3 vs branch head). The def statement is byte-identical; only
  its doc comment and the file-header status lines changed.
* Scratch files `b1check.lean`, `b1probe.lean`, `b1axcheck.lean`
  (repo root) — DELETED after transplant verification.

### 13.8 Next steps (for the coordinator)

1. (B1) is DONE. Assemble (B): (B1) + (D1) + (C3) + `circle_bound` +
   (C4) as in §11.10 item 4, feeding `logDeriv_offLine_of_completed_bound`.
2. The (B1) proof is the full unconditional differentiated
   Poisson–Jensen formula; nothing in it is conditional or a fragment.

## §14 — (B) fixed-ε assembly (Dec 9, 2026; burner 3CORE-2 (B))

### 14.1 Verdict

* `logDerivOffLineBound χ` for all `ε ∈ (0,1]`: **NOT proved**. The
  remaining blocker is stated exactly as a Lean Prop def
  (`logDerivOffLineBound_full_eps_blocker`, see §14.3).
* `logDerivOffLineBound χ` restricted to `ε ∈ [1/2, 1]`: **PROVED**
  (`logDeriv_offLine_fixed_eps`, exit 0, standard axioms only).
  The full-ε statement needs one more ingredient (the near-boundary
  cancellation for the integral term); everything else is in place.
* All sub-lemmas proved and transplanted into `LogDeriv.lean`
  (3836 → 4968 lines, +1132, no statement of any existing def/theorem
  changed; `logDerivOffLineBound` itself untouched).

### 14.2 Route (deviation from the brief's ξ-route, recorded as a correction)

The brief's route was: prove the ξ-bound (the `hξ` hypothesis of
`logDeriv_offLine_of_completed_bound`) from (B1) applied to
`ξ = completedLFunction χ`, then apply the conditional theorem. That
route was **not** followed; (B1) was applied to `L` directly, on the
small disc centre `c = 2 + s.im·I`, radius `R = 3/2`. Reasons, all
checked firsthand:

* `circle_bound` is centred at `2` (not `2+it`) with radius `2T+4`;
  it does not directly give a sup bound on the small circle. On the
  small circle, `sup log ‖ξ‖` needs a sharp Γ-decay upper bound
  (`‖Γ‖ ~ exp(−π|t|/4)`); the crude bound `‖Γ‖ ≤ 2` loses the decay,
  leaving a `(π/4)|t|` slack in `sup log ‖ξ‖ − log ‖ξ(c)‖`, which
  kills the integral-term bound even for fixed `ε`.
* Applying (B1) to `L` avoids all gamma analysis: `log ‖L(c)‖ ∈
  [log(1/4), log(π²/6)] = O(1)` by (C4), and `sup log ‖L‖ ≤ O(log)`
  by convexity (B2).
* Under GRH, zeros of `L` in the closed disc `|u − (2+it)| ≤ 3/2`
  have `Re u = 1/2`, hence lie on the boundary circle at the single
  point `1/2 + it`, where the Jensen weight
  `log (R·‖c − u‖⁻¹) = log 1 = 0` and the (B1) Blaschke term
  `β_u = 1/(σ − 1/2) − 1/(σ − 1/2) = 0`. So the Jensen average is
  exactly `log ‖L(c)‖` and the zero sum has ≤ 1 contributing point.
* Consequence: primitivity is **not** needed anywhere in this
  assembly (no `circle_bound`, no `completedLFunction`). The only
  hypotheses are `χ ≠ 1` and the global `GRHZerosOnLine`.

The assembly chain (all in `LogDeriv.lean`, in dependency order):

1. `LFunction_log_le_of_convexity` — sup bound for `log ‖L‖` on the
   small circle: `log ‖L χ ζ‖ ≤ (max (Real.log C) 0 + 2*A + 1) *
   log (N(|t|+2))` for `ζ ∈ sphere (2+it) (3/2)`, from explicit
   convexity witnesses `(C, A, hbound)`.
2. `circleAverage_log_LFunction_eq` — Jensen average:
   `Real.circleAverage (fun z => Real.log ‖L χ z‖) (2+it) (3/2)
   = Real.log ‖L χ (2+it)‖` under GRH (uses
   `AnalyticOnNhd.circleAverage_log_norm` + the GRH trichotomy).
3. `integral_abs_log_LFunction_le` — `∫₀^{2π} |log ‖L‖| ≤ 2π·
   (2·Csup + log 4)·log (N(|t|+2))` with `Csup = max (Real.log C) 0
   + 2*A + 1`, via `|g| = 2·max(g,0) − g`, the sup bound, and
   `∫ g = 2π·log ‖L(2+it)‖ ≥ −2π·log 4`.
4. `LFunction_zero_re_half_of_mem_ball` + `LFunction_eq_zero_of_divisor_ne_zero`
   — GRH trichotomy and divisor-point-is-zero helpers for the small disc.
5. `interval_zero_count_three_half` — the (D1) proof
   (`interval_zero_count_of_convexity`) rerun at `r = 3/2`
   (`R/r = 5/3`) via `AnalyticOnNhd.sum_divisor_le` directly (the
   (C3) lemma `divisor_sum_le_of_sup_bound` has `r = 2` hardcoded):
   the multiplicity-weighted count in `|u − (2+it)| ≤ 3/2` is
   `≤ Kcount·log (N(|t|+2))` with
   `Kcount = (log (4(2+C)) + A·log(5/2) + A) / log (5/3)`.
6. `diffPoissonKernel_norm_le` — kernel pointwise bound
   `‖2(ζ − c)/(ζ − s)²‖ ≤ 3/ε²` for `‖s − c‖ ≤ 3/2 − ε`
   (`‖ζ − c‖ = 3/2`, `‖ζ − s‖ ≥ ε` by the triangle inequality).
7. `zero_sum_bound` — the (B1) zero sum:
   `‖∑ᶠ u, D(u)·β_u‖ ≤ (2/ε)·(Kcount·log (N(|t|+2)))`; each
   Blaschke term is `≤ 2/ε` (its two summands each `≤ 1/ε`, the
   second via `‖(3/2)² − conj(u−c)(s−c)‖ ≥ (3/2)·ε` from
   `norm_sub_norm_le`).
8. `logDeriv_offLine_fixed_eps` — the assembly: (B1) at `R = 3/2`
   (kernel identity copied from the (B1) proof's `hKern`/`hK`/`hEqOn`
   blocks), `intervalIntegral.integral_add` with
   `derivPoissonIntegrand_integrable` for the integral term,
   `intervalIntegral.integral_const` for the zero sum, then the norm
   computation. With `C₀ = 6·(2·Csup + log 4) + 2·Kcount`:
   `‖deriv (L χ) s / L χ s‖ ≤ (C₀/ε)·(log (N(|s.im|+2)))²`
   for `ε ∈ [1/2, 1]`, `1/2 + ε ≤ Re s ≤ 2`. The `3/ε²` from the
   kernel is absorbed as `6/ε` using `ε ≥ 1/2`.

### 14.3 The remaining blocker (full `ε ∈ (0,1]`)

The integral term is the only obstruction. Bounding
`∫|log ‖L‖|·|K|` pointwise gives `O(log/ε²)`: the positive part is
fine (`∫|K| ≤ 4π/ε` via the Poisson kernel), but the negative part of
`log ‖L‖` near the boundary zero `1/2 + it` contributes
`(1/ε)·log(1/ε)` under `|·|` estimates. The true integral is
`O(1/ε)` (Fourier computation: `log|ζ − ρ|` against the kernel gives
`~1/(σ − 1/2)`, no `log(1/ε)`), so the `log(1/ε)` loss is an artifact
of `|·|` estimates; capturing the cancellation needs Fourier/residue
machinery for the near-boundary zero, beyond one session. The exact
missing statement is a Lean Prop def in `LogDeriv.lean`:

`logDerivOffLineBound_full_eps_blocker` — `∃ Cint ≥ 0, ∀ ε ∈ (0,1],
∀ s, 1/2+ε ≤ Re s ≤ 2 → ‖∫₀^{2π} (log ‖L χ (circleMap (2+s.im·I)
(3/2) θ)‖ : ℂ)·(2(ζ−c)/(ζ−s)²)‖ ≤ (Cint/ε)·log (N(|s.im|+2))`.

Proving the blocker + replaying the §14.2 assembly with it (replacing
the `3/ε²` kernel estimate by the blocker's `Cint/ε`) gives
`logDerivOffLineBound χ` for all `ε ∈ (0,1]`; the ξ-route and
`logDeriv_offLine_of_completed_bound` are not needed for that step.

### 14.4 Errors and fixes (exact Lean error text for the hard ones)

* `bcheck.lean:269:4: error: failed to create binder due to failure
  when reverting variable dependencies` — a `have` created after
  `set` folds. Cause: `set` folds occurrences in hypotheses too, and
  a later `have` whose type mentions the folded value breaks
  elaboration. Fix: create the `have`s (e.g. `hN2`, `hlog1`) BEFORE
  the `set` commands; the `set` then folds them automatically.
* Name probes (see §13 pattern): `Complex.poissonKernel` unknown →
  root `poissonKernel`; `norm_finsum_le` unknown → `norm_sum_le`
  after `finsum_eq_sum_of_support_subset`; `Integrable.posPart` /
  `intervalIntegral.integral_posPart` unknown → `max(g,0) =
  (g+|g|)/2`; `div_le_div_left`, `inv_le_inv_of_le₀` unknown →
  `one_div_le_one_div_of_le : 0 < a → a ≤ b → 1/b ≤ 1/a`;
  `div_le_div_of_nonneg_left : 0 ≤ a → 0 < c → c ≤ b → a/b ≤ a/c`
  (second arg is the SMALLER denominator's positivity).
* Stage 4, `hb1`: `error: Type mismatch / one_div_le_one_div_of_le
  hε hsu / has type 1 / ‖s - u‖ ≤ 1 / ε / but is expected to have
  type ‖s - u‖⁻¹ ≤ 1 / ε` — fix: drop the `one_div` rewrite, apply
  the lemma directly after `rw [norm_div, norm_one]`.
* Stage 4, `hnum`: `error: Type mismatch / hdist / has type
  ‖c - u‖ ≤ 3 / 2 / but is expected to have type ‖u - c‖ ≤ 3 / 2`
  — fix: drop `norm_sub_rev` from the `dist_eq_norm` rewrite (it was
  correct in the Jensen lemma where the goal was `‖c − u‖`, wrong
  here).
* Assembly: `error(lean.unknownIdentifier): Unknown identifier 'hε'`
  (twice, at the `zero_sum_bound` and `diffPoissonKernel_norm_le`
  applications) — the local hypothesis is named `hε0`, not `hε`.
* Assembly, `hnorm1`: `error: Tactic 'rewrite' failed: Did not find
  an occurrence of the pattern ‖↑?r‖ in the target expression
  1 / ‖2 * ↑Real.pi‖ = 1 / (2 * Real.pi)` — `((2*π:ℝ):ℂ)`
  elaborates as `(2:ℂ) * ↑π`, not `↑(2*π)`. Fix: `rw [norm_div,
  norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
  abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]`.
* Assembly, final calc first step: `error: invalid 'calc' step,
  left-hand side is ‖1/(2*↑π) * ∫ θ, (log·kernel) + (2*π:ℝ) • S‖
  but is expected to be ‖1/(2*↑π) * ((∫ θ, log·kernel) + (2*π:ℝ)
  • S)‖` — after `integral_add`, the zero sum sits OUTSIDE the
  integral; the calc's first two steps must parenthesize `(∫A) +
  (2π:ℝ) • S`.
* Assembly: `error: No goals to be solved` at the `ring` after
  `field_simp` in the `(1/(2π))` cancellation step — `field_simp`
  closed the goal alone; drop `ring`.
* Assembly: `error: Type mismatch / add_le_add_right h32le ?m /
  has type ?m + 3/ε²·… ≤ ?m + 6/ε·…` — in this Mathlib,
  `add_le_add_right h c : c + a ≤ c + b`; the step needs the added
  term on the right. Fix: `by linarith [h32le]`.
* Transplant: first full-file run failed with
  `error(lean.unknownIdentifier): Unknown identifier
  'integral_abs_log_LFunction_le'` — the Stage 3 lemma was not
  transplanted in the first pass (only Stage 4+ was). Second
  transplant added Stages 1–3. In the broken run, `#print axioms`
  showed `logDeriv_offLine_fixed_eps` depending on `sorryAx`; after
  the fix, standard axioms only (see §14.5).
* `MeromorphicOn.divisor f U : Function.locallyFinsuppWithin U ℤ`,
  not a plain function — `set D` must ascribe that type for
  `D.finiteSupport` / `D.supportWithinDomain` to resolve.
  `Int.cast_sum` exists (`Algebra/BigOperators/Ring/Finset.lean:377`,
  `@[simp, norm_cast]`).
  `intervalIntegral.norm_integral_le_of_norm_le (hab : a ≤ b)
  (h : ∀ᵐ t ∂μ, t ∈ Set.Ioc a b → ‖f t‖ ≤ g t)
  (hbound : IntervalIntegrable g μ a b)` — it takes NO
  `IntervalIntegrable f` hypothesis.
* Runtime restart killed one `bcheck.lean` check mid-run (12m41s in,
  no result recorded); re-ran from scratch. Cell load: other agents'
  Lean jobs (`StepanovD2.lean`, `checks/Combined.lean`) ran
  concurrently throughout; expect ~8–20 min wall per full check.

### 14.5 Axioms (`#print axioms`, verbatim, final full-file check)

```
'ExplicitFormulaCore.LFunction_log_le_of_convexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.circleAverage_log_LFunction_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.integral_abs_log_LFunction_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_zero_re_half_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_eq_zero_of_divisor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.interval_zero_count_three_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.diffPoissonKernel_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zero_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDeriv_offLine_fixed_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 14.6 Verification

* `lake env lean bcheck.lean` (scratch, all 9 new results): exit 0,
  1162 s wall under load, no errors/warnings.
* `lake env lean ExplicitFormulaCore/LogDeriv.lean` (transplanted,
  4968 lines): exit 0, 808 s wall, no errors/warnings; `#print
  axioms` output as in §14.5.
* `lake build ExplicitFormulaCore.LogDeriv`: exit 0, 166 s,
  "Build completed successfully (3731 jobs)". Olean refreshed.
* `grep -c sorry/admit/^axiom ExplicitFormulaCore/LogDeriv.lean`:
  0 / 0 / 0.
* `git diff --stat`: `ExplicitFormulaCore/LogDeriv.lean | 1132
  +++++++++++++++++++++++++++++++++++++` (insertions only).
  Scratch files deleted; `git status` shows only `LogDeriv.lean`
  + `research/E-TRACE.md` modified.

### 14.7 Files

* `ExplicitFormulaCore/LogDeriv.lean` — the deliverable. New
  lemmas/theorem/def inserted between the end of
  `differentiatedPoissonJensen_proof` and the `logDerivOffLineBound`
  def (which is untouched), plus 9 new `#print axioms` lines in the
  existing block at the end of the file.
* Scratch files `bcheck.lean`, `bcheck2.lean`, `stage3.lean`,
  `stage4.lean`, `stage5.txt`, `probe0.lean`, `probe1.lean`,
  `probe2.lean` (repo root) — DELETED after transplant verification.

### 14.8 Next steps (for the coordinator)

1. The blocker `logDerivOffLineBound_full_eps_blocker` is the single
   remaining ingredient for full (B). Attack it with a
   Fourier/residue cancellation argument for the near-boundary zero
   (or a sharper Jensen/Poisson estimate); a pointwise kernel bound
   cannot do it (it provably loses `log(1/ε)`).
2. Once the blocker is proved, replay the §14.2 assembly with the
   blocker's `Cint/ε` in place of the `3/ε²` kernel estimate to get
   `logDerivOffLineBound χ` for all `ε ∈ (0,1]`; then feed
   `smoothed_explicit_bound_of_logDeriv_bound_offLine`.
3. The ξ-route of §11.10 item 4 is superseded for (B) — do not
   resurrect it (the Γ-decay obstruction in §14.2 stands).

## §15 — Full-ε blocker repair + transplant (Dec 9, 2026; repair burner)

### 15.1 Salvage

The previous full-ε burner died mid-flight (killed by the runtime),
leaving an almost-complete proof in scratch `fcheck.lean` (1580 lines)
with 13 localized Lean errors (`research/FCHECK-2026-12-09.log`,
EXIT:1; 4 of the 10 results already clean on standard axioms). This
session repaired that file, verified it, and transplanted it into
`ExplicitFormulaCore/LogDeriv.lean`. No proof was restarted from
scratch and no statement was changed — only proof bodies. One further
error, hidden behind the original blockage, surfaced during the repair
(§15.3 item 13).

### 15.2 Route as actually proved (from the doc comments in the file)

* Stage 1 `log_LFunction_ge_of_poisson`: lower bound for
  `log ‖L χ s‖` via Poisson–Jensen on the big disc. The zero sum
  vanishes (only the boundary zero `1/2 + it` can contribute, and its
  Blaschke factor is `1`), and the Poisson kernel is `≤ 3/ε` on the
  circle, so the negative part of the circle average is controlled by
  the proved `∫ |log ‖L‖|` bound.
* Stage 2 `interval_zero_count_two_explicit`: radius-`2` disc zero
  count with an explicit constant. `LFunction_log_le_of_convexity_small`:
  sup bound for `log ‖L‖` on the small circle `|ζ - s| = 1/2`, from
  convexity (for `Re ζ ≤ 2`) and the Dirichlet-series bound (for
  `Re ζ > 2`); points of the circle have `|Im ζ| ≤ |s.im| + 1/2`, so
  the log factor grows by at most `log (5/4) ≤ 1`.
* Stage 3 `integral_abs_log_LFunction_small`: `∫ |log ‖L‖|` on the
  small circle `|ζ - s| = 1/2`, from the Jensen average at `s` (whose
  zero sum is nonnegative, so the average is at least `log ‖L χ s‖`)
  and the lower bound `log_LFunction_ge_of_poisson`; write
  `|g| = 2·max(g,0) - g`, bound `∫ max(g,0)` by the sup bound.
* Stage 4a `LFunction_zero_re_half_of_mem_ball_small`: GRH trichotomy
  for a zero of `L` in the small disc `|u - s| ≤ 1/2`: if `L χ u = 0`
  then `u.re = 1/2`.
* Stage 4b `divisor_sum_le_small`: the multiplicity-weighted zero
  count in the small disc `|u - s| ≤ 1/2`, with the explicit constant
  from `interval_zero_count_two_explicit`.
* Stage 4c `logDeriv_offLine_small_disc`: the off-line bound for
  `(L'/L)(s)` from (B1) on the small disc centred at `s` itself,
  radius `1/2`: the kernel is the constant `4·e^{-iθ}`, so the
  integral term is bounded by `∫ |log ‖L‖|` on that circle (Stage 3),
  and the zero sum is bounded by the count in `|u - s| ≤ 1/2`
  (Stage 4b).
* Stage 5, helper `logDeriv_eq_big_integral`: the (B1) identity on the
  big disc, in circleMap form: `(L'/L)(s)` is `(1/2π)` times the
  big-disc integral plus the zero sum.
* Stage 5 `logDerivOffLineBound_full_eps_blocker_proof`: proves the def
  `logDerivOffLineBound_full_eps_blocker` (LogDeriv.lean ~4849): the
  big-disc integral is `2π·((L'/L)(s) − S_big)` by the helper
  identity, and both pieces are `O((1/ε)·log)` — `(L'/L)(s)` by the
  small-disc bound (Stage 4c) and the zero sum by `zero_sum_bound`.
* Full (B) `logDeriv_offLine_of_circle_bound`: proves
  `logDerivOffLineBound χ` for all `ε ∈ (0,1]`, from the blocker
  (Stage 5) plus the helper identity and `zero_sum_bound`, upgrading
  `log` to `log²` via `log ≥ 1`.

Per-stage status: all 10 results CLEAN, standard axioms only (§15.4).
The §14.8 next steps 1–2 (prove the blocker, replay the assembly for
full (B)) are DONE in this file; what remains is the coordinator's
verify + commit, and feeding `logDerivOffLineBound χ` to
`smoothed_explicit_bound_of_logDeriv_bound_offLine`.

### 15.3 Errors and fixes (original `fcheck.lean` line numbers)

1. `:421` `linarith failed` in `LFunction_log_le_of_convexity_small`
   (`hXpos`): goal `0 < (N : ℝ)`, but `hN2 : 2 ≤ N` is a `ℕ`
   inequality and `linarith` does not cast. Fix: a separate
   `have hNpos : (0 : ℝ) < (N : ℝ)` proved by `exact_mod_cast hN2`
   to `(2 : ℝ) ≤ (N : ℝ)` then `linarith`, and `mul_pos hNpos ...`.
   (First attempt — an inline
   `by have h2 ... := by exact_mod_cast hN2; linarith` — mis-parsed:
   the `; linarith` bound inside the `have`'s own `by` block, giving
   "No goals to be solved" plus unsolved `0 < ↑N`. The separate
   `have` is the fix.)
2. `:656` type mismatch in `integral_abs_log_LFunction_small`
   (`hDs` about the divisor at `s` vs expected at `u`): `rw [hsu] at
   hDs` rewrote *every* `s`, including the `closedBall s (1/2)`
   centre. Fix: `exact hDu (by rw [← hsu]; exact hDs)` — rewrite
   `u → s` in the goal instead.
3. `:722` application type mismatch + `linarith failed` in
   `integral_abs_log_LFunction_small` (`hA0`): the nesting
   `mul_nonneg (mul_nonneg (by positivity) hCsup0) (by linarith)`
   elaborated the inner `mul_nonneg` against `0 ≤ 2 * Real.pi`,
   splitting it as `a = 2, b = π`, so `hCsup0` was expected at
   `0 ≤ Real.pi`; the outer `by linarith` then faced the whole
   product `0 ≤ Csup * log`, which `linarith` cannot multiply. Fix:
   re-nest as `mul_nonneg (by positivity)
   (mul_nonneg hCsup0 (by linarith))` — the inner `linarith` now
   proves `0 ≤ Real.log …` from `hlog1`.
4. `:739` application type mismatch in `add_le_add hA hB`:
   `hB : -2 * π * log ≤ …` (i.e. `((-2)*π)*log`) vs expected
   `-(2 * π * log) ≤ …`. Fix: state `hB` with the negated product
   `-(2 * Real.pi * Real.log …)` and adjust its internal `show`
   rewrite to the same form (proved `by ring`).
5. `:796` `error(lean.invalidField)`: `Function.Finite` does not
   exist. Cause: in
   `Function.support (fun u => …).Finite`, dot notation binds to the
   lambda, not to the `support` application. Fix: the whole `hmono`
   block was restructured (item 6); the `.Finite` statements are gone.
6. `:867` application type mismatch in `le_trans hmono …`:
   `interval_zero_count_two_explicit` (and the goal of
   `divisor_sum_le_small`) carry the cast *outside* the finsum,
   `((∑ᶠ u, divisor … u : ℤ) : ℝ)`, while `hmono` had the cast
   inside, `∑ᶠ u, ((divisor … u : ℤ) : ℝ)`. There is no
   `Int.cast_finsum` in this Mathlib rev (checked firsthand; only
   `Nat.cast_finsum`, which also needs `[Finite ι]`). Fix: prove the
   integer finsum inequality directly as `hmonoℤ` with
   `finsum_le_finsum hfin1 hfin2` (support finiteness of the divisor
   itself via `finiteSupport`), reusing the pointwise argument
   unchanged except `le_of_eq hEq` / `exact hD2nn` in place of the
   cast versions, then `exact_mod_cast hmonoℤ`. Verified firsthand
   (`apicheck.lean`): `finsum_le_finsum` takes
   `Function.HasFiniteSupport` arguments and a Pi-order `f ≤ g`;
   `Function.HasFiniteSupport f` is *defined* as
   `(Function.support f).Finite`, so `Set.Finite` arguments pass
   directly (the anonymous constructor `⟨h⟩` does NOT work — it
   elaborates to `Finite.intro`).
7. `:937` `rewrite` failed in `logDeriv_offLine_small_disc`
   (`hKern`): after `hζ` rewrote `circleMap s (1/2) θ - s` to
   `↑(1/2) * exp …` everywhere, the trailing `h2` in the `rw` chain
   found no occurrence of its LHS pattern. Fix: drop `h2` from the
   chain (and delete the now-unused `h2` have) and close the
   remaining goal `2 * X / (X - (s - s))^2 = 2 * X / X^2` with
   `simp only [sub_self, sub_zero]`.
8. `:1055` `linarith failed` in `logDeriv_offLine_small_disc`
   (`hβbound`, `1/ε + 2 ≤ 3/ε`): `linarith` cannot derive
   `2 ≤ 2/ε` from `1 ≤ 1/ε`. Fix: explicit
   `h2 : (2:ℝ) ≤ 2 / ε` via `le_div_iff₀ hε` plus
   `mul_le_mul_of_nonneg_left hε1`, and
   `h3 : (3:ℝ) / ε = 1 / ε + 2 / ε` via `← add_div`; then `linarith
   [h1, h2]`.
9. `:1075` and 10. `:1093` `simp` made no progress (two `hnn`
   proofs in `logDeriv_offLine_small_disc`, negative branch after
   `rw [hDdef, MeromorphicOn.divisor_def]`): `simp [huCB]` leaves
   the goal `0 ≤ if MeromorphicOn … ∧ u ∈ closedBall s (1/2) then …
   else 0` completely untouched, reporting `huCB` as an unused simp
   argument. Reproduced firsthand in `apicheck.lean` with the exact
   `set D` + concrete-ball shape (the abstract-`U` version closes
   fine); the concrete `u ∈ Metric.closedBall` does not match simp's
   normal form. Fix (both spots): `split_ifs with h`,
   `exact absurd h.2 huCB`, `exact le_refl 0`.
11. `:1139` unsolved goals, `case calc.step`, in `hKnorm`:
   `4 * |…| ≤ 4 * |…|`. The calc's steps are all `=`, but the goal
   is a `≤`, so calc leaves the final `≤` step unproved. Fix: change
   the last step from `_ = 4 * |…| := by ring` to
   `_ ≤ 4 * |…| := le_of_eq (by ring)`.
12. `:1464` unsolved goals in
   `logDerivOffLineBound_full_eps_blocker_proof` (assembly): after
   `field_simp` the goal is the pure ring identity
   `2 * (4 * (8 * Csup + 3 * Real.log 4) + 3 * K2 + 2 * Kcount) =
   2 * (4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) + 4 * Kcount`.
   Fix: `field_simp; ring`.
13. (Hidden — surfaced only once items 5–6 unblocked the
   `divisor_sum_le_small` block; the original run never reached it.)
   In `hD0`, `rw [MeromorphicOn.divisor_def]; simp [hu]` fails:
   simp normalizes the `=`-goal into an implication
   `MeromorphicOn … → dist u s ≤ 2⁻¹ → meromorphicOrderAt … = 0 ∨
   meromorphicOrderAt … = ⊤` (note `1/2` rewritten to `2⁻¹`) and
   cannot close it, again reporting `hu` unused. Fix: `split_ifs
   with h`, `exact absurd h.2 hu`, `rfl`. (The sibling
   `simp [hu2]` in `hD2nn`, on a `≤`-goal, was already fine and is
   untouched.)

### 15.4 Verification

* `lake env lean fcheck.lean` (repaired scratch): exit 0, 37.5 s
  wall, no errors/warnings; `#print axioms` on all 10 results =
  `[propext, Classical.choice, Quot.sound]` only.
  Log `research/FCHECK-REPAIR-2026-12-09.log`.
* Transplant: `fcheck.lean` lines 10–1574 (doc comments + the 10
  results, without import/opens/namespace/variable/`end`) inserted
  into `ExplicitFormulaCore/LogDeriv.lean` before the trailing
  `#print axioms` block (after the `logDerivOffLineBound` def, which
  the new theorems reference); 10 `#print axioms` lines appended to
  that block. `git diff --numstat`: `1577 0` — insertions only.
* `lake env lean ExplicitFormulaCore/LogDeriv.lean` (transplanted,
  6545 lines): exit 0, 2m01 s wall, no errors; all 31 `#print axioms`
  lines (21 pre-existing + 10 new) standard.
  Log `research/LOGDERIV-REPAIR-2026-12-09.log`.
* `lake build ExplicitFormulaCore.LogDeriv`: exit 0, 2m27 s, "Build
  completed successfully (3731 jobs)". Olean refreshed.
  Log `research/BUILD-REPAIR-2026-12-09.log`. (Two pre-existing
  unused-section-variable linter warnings in `ZeroCounting.lean`, an
  untouched file.)
* Temp-file `#print axioms` check (`axiomcheck.lean`, after the build
  refreshed the olean): exit 0, all 10 new results standard axioms
  only. (First attempt was interrupted by a service restart; the
  re-run completed, 365 s wall under load.)
* `grep -c sorry/admit/^axiom ExplicitFormulaCore/LogDeriv.lean`:
  0 / 0 / 0.
* No name collisions: all 10 names were fresh in `LogDeriv.lean`
  (the single grep hit for `logDeriv_offLine_of_circle_bound` was a
  header doc-comment mention at line 17, not a declaration).

### 15.5 Axioms (`#print axioms`, verbatim, temp-file check)

```
'ExplicitFormulaCore.log_LFunction_ge_of_poisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.interval_zero_count_two_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_log_le_of_convexity_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.integral_abs_log_LFunction_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.LFunction_zero_re_half_of_mem_ball_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.divisor_sum_le_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDeriv_offLine_small_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDeriv_eq_big_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDerivOffLineBound_full_eps_blocker_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDeriv_offLine_of_circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 15.6 Files

* `ExplicitFormulaCore/LogDeriv.lean` — the deliverable (6545
  lines, was 4968). New content between the end of
  `logDeriv_offLine_of_completed_bound` and the trailing
  `#print axioms` block; the `logDerivOffLineBound` def is untouched.
* Scratch files `fcheck.lean`, `stage05.lean`, `stage2.lean`,
  `stage3.lean`, `stage4.lean`, `stage5.lean`, `apicheck.lean`,
  `axiomcheck.lean` (repo root) — DELETED after transplant
  verification.
* Logs kept in `research/`: `FCHECK-2026-12-09.log` (the dead
  burner's run), `FCHECK-REPAIR-2026-12-09.log`,
  `LOGDERIV-REPAIR-2026-12-09.log`, `BUILD-REPAIR-2026-12-09.log`.

### 15.7 Next steps (for the coordinator)

1. Verify + commit: `git status` should show only
   `ExplicitFormulaCore/LogDeriv.lean` and `research/E-TRACE.md`
   modified (plus the four untracked `research/*.log` evidence files).
   Nothing was committed, pushed, or PR'd by this session, per the
   brief.
2. Full (B) is now proved in this file
   (`logDeriv_offLine_of_circle_bound : logDerivOffLineBound χ`).
   Feed it to `smoothed_explicit_bound_of_logDeriv_bound_offLine`
   (the §14.2 assembly's consumer).
3. Cosmetic: the file-header roadmap at `LogDeriv.lean:17` still
   lists `logDeriv_offLine_of_circle_bound` as a planned result; it
   is now proved — update the header when convenient.

## 16. Exponent-3 unconditional for χ ≠ 1 PROVED; exponent-2 and χ = 1 gaps stated exactly (3CORE-2, Dec 9, 2026)

Target: close the gap between proved (B) and `Spec.smoothed_explicit_bound`.
Deliverable file: new `ExplicitFormulaCore/SmoothedBound.lean` (254
lines), wired into the root module `ExplicitFormulaCore.lean` and the CI
sorry gate (`.github/workflows/verify.yml`, proved-file list) plus the
proved-files list in `formalization.yaml` (sorry_count unchanged: 4,
all in `Spec.lean`). `Spec.lean` untouched. Nothing committed, pushed,
or PR'd.

### 16.1 Verdicts

1. **Main term (1): PROVED trivial, as suspected.** `mainTermSmooth`
   (`Spec.lean`) is `if χ = 1 then (x : ℂ) / 2 else 0`, so for
   `χ ≠ 1` it is `0` (`mainTermSmooth_eq_zero_of_ne_one`, by
   `simp [mainTermSmooth, hχ]` — the §6 wiring shape) and for
   `χ = 1` it is `(x : ℂ) / 2` (`mainTermSmooth_eq_of_one`, by
   `simp [mainTermSmooth]`). For `χ ≠ 1` the Spec LHS
   `‖chebPsiSmooth χ x - mainTermSmooth χ x‖` is therefore just
   `‖chebPsiSmooth χ x‖`; the assembly's conclusion matches Spec's
   LHS for `χ ≠ 1` on the nose.
2. **Exponent-3 theorem (2): PROVED, unconditional under the two GRH
   hypotheses.** `smoothed_explicit_bound_exp3_of_ne_one`
   (`χ ≠ 1`, `GRHNonvanishing`, `GRHZerosOnLine`):
   `∃ C ≥ 0, ∀ x ≥ 1, ‖chebPsiSmooth χ x‖ ≤ C·√x·(log (Nx))³`,
   plus the Spec-shaped twin
   `smoothed_explicit_bound_exp3_specShape_of_ne_one` (same bound
   with `mainTermSmooth` subtracted). One-line application: `obtain`
   the `∃ C₀` from `logDeriv_offLine_of_circle_bound hχ hGRH2`
   (`rcases` unfolds the `logDerivOffLineBound` def directly — no
   `unfold` needed) and feed it to
   `smoothed_explicit_bound_of_logDeriv_bound_offLine χ hχ hGRH hC₀ hL`.
   **Hypothesis-shape check, character-for-character:** (B) delivers
   `∀ ε, 0 < ε → ε ≤ 1 → ∀ s, 1/2 + ε ≤ s.re → s.re ≤ 2 →
   ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ (C₀/ε)·(log (N(|t|+2)))²`
   (`LogDeriv.lean`, `logDerivOffLineBound` def); the assembly's `hL`
   (`ExplicitFormula.lean:2350`) is the identical string. No
   primitivity needed anywhere (neither (B) nor the assembly asks for
   it). No `ε`-range or log-factor mismatch: the fallback (proved
   sub-lemmas + blocker Prop) was NOT needed.
3. **Exponent 2 for `χ ≠ 1`: NOT proved — gap stated exactly, and the
   decomposition is proved sufficient.** The `³` comes from
   `ε = 1/log x` in the contour shift: the `C₀/ε` off-line constant
   costs one `log`. The residue-sum route to `²` needs two missing
   pieces, stated as Lean `Prop` defs in `SmoothedBound.lean`:
   * `smoothedExplicitResidueGap χ` — the smoothed explicit formula
     as an identity: `∃ C ≥ 0, ∀ x ≥ 1, Summable (mult-weighted zero
     sum) ∧ ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ,
     zeroSumMultTerm χ x ρ‖ ≤ C`, where
     `zeroSumMultTerm χ x ρ = (LZeroMultiplicity χ ρ.1 : ℂ) *
     (x:ℂ)^ρ.1 / (ρ.1 * (ρ.1 + 1))` and `LZeroMultiplicity χ ρ` is
     the divisor `MeromorphicOn.divisor (LFunction χ) Set.univ ρ`
     (order of vanishing; `0` off the zero set). The `O(1)` error
     absorbs the archimedean terms (`(L'/L)(0)`, the `s = 0` pole of
     the kernel `x^s/(s(s+1))`) and the trivial zeros. This is the
     smoothed analogue of `Spec.explicitFormula_truncated`, zero sum
     untruncated and multiplicity-weighted.
   * `zeroSumMultiplicityBoundGap χ` — the multiplicity-weighted zero
     sum is `≪ √x·(log Nx)²` (plus `Summable`). Under GRH
     `|x^ρ| = √x`, so this is a bound on `∑_ρ m_ρ/|ρ(ρ+1)|`; the
     missing input is the multiplicity bound
     `m_ρ ≪ log (N(|γ|+2))` (Jensen/local zero count) plus dyadic
     summation as in `ZeroSum.lean`.
   * **Multiplicity subtlety (the exact point):** the proved (Z)
     bound `zeroSum_tsum_bound_aux` sums each *distinct* zero once,
     but the residue theorem weights each zero by its multiplicity.
     The multiplicity-weighted version is the missing lemma; it is
     NOT a corollary of (Z).
   * Proved combination theorem `smoothed_explicit_bound_exp2_of_gaps`:
     the two gaps together imply the Spec exponent-2 statement for
     `χ ≠ 1` (the `O(1)` error is absorbed since
     `√x·(log Nx)² ≥ (log 2)²` for `x ≥ 1`, `N ≥ 2`). So the `²` gap
     is exactly these two defs — no hidden third piece in the
     combination step.
4. **`χ = 1`: NOT proved — gap stated exactly.** `Spec` needs
   `‖chebPsiSmooth 1 x - x/2‖ ≤ C·√x·(log Nx)²`; the pole at `s = 1`
   must be subtracted before any off-line bound can hold (the `χ ≠ 1`
   convexity bound (B2) is FALSE for `χ = 1`, §12/§15, and
   `logDeriv_offLine_of_circle_bound` requires `χ ≠ 1`). Two defs:
   * `zetaLogDerivOffLineBound` — the pole-subtracted off-line bound
     for `ζ = L(s, 1)` at level 1: `∃ C₀ ≥ 0, ∀ ε ∈ (0,1], ∀ s,
     1/2+ε ≤ Re s ≤ 2 → ‖(ζ'/ζ)(s) + 1/(s-1)‖ ≤
     (C₀/ε)·(log (|t|+2))²`. (Plain `(ζ'/ζ)` is unbounded near
     `s = 1` since `(ζ'/ζ)(s) ~ -1/(s-1)`.)
   * `zetaSmoothedAssemblyGap` — the `ζ` contour-shift assembly as an
     implication: from the pole-subtracted bound,
     `∃ C ≥ 0, ∀ x ≥ 1, ‖chebPsiSmooth 1 x - x/2‖ ≤ C·√x·(log x)²`.
     The `χ ≠ 1` assembly does not apply (it needs `χ ≠ 1`
     throughout, and the `s = 1` pole contributes the residue `x/2`
     when the contour shifts). The sharp form is
     `Spec.bach_lemma1_part3` (`≤ √x/20 + 3`).
   * Proved combination theorem
     `smoothed_explicit_bound_one_of_zeta_gaps`: the two gaps give
     the `χ = 1` instance of the Spec exponent-2 statement at level 1
     (where the principal character is primitive).
5. **`Spec.smoothed_explicit_bound` is NOT closed.** It needs `²`
   (not `³`), the main-term subtraction (done for `χ ≠ 1` here), and
   `χ = 1` included. The `³` theorem + the exact gap defs are the
   honest deliverable; no `Spec.lean` statement was weakened.

### 16.2 `#print axioms` (verbatim, `lake env lean` exit 0)

```
'ExplicitFormulaCore.mainTermSmooth_eq_zero_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.mainTermSmooth_eq_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.smoothed_explicit_bound_exp3_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.smoothed_explicit_bound_exp3_specShape_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.smoothed_explicit_bound_one_of_zeta_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 16.3 Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/SmoothedBound.lean` → **exit 0**
  (6.5s). Only output: the benign manifest warning
  (`git revision of dependency 'mathlib' changed`) + the six
  `#print axioms` lines above. No errors, no warnings, no `sorryAx`.
* `lake build` (full, root now imports `SmoothedBound`) → **exit 0**
  (12.0s; 3744 jobs). First full build (3m4.6s) failed only on
  `SmoothedBound` (see §16.4); nothing else in the repo broke.
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0** (6.1s);
  its 4 sorries by design (warnings at lines 179/189/199 + one more).
* CI sorry gate (workflow's exact grep): proved-file sorries **0**,
  Spec sorries **4** — matches.
* `grep` for `sorry`/`admit`/`axiom` in `SmoothedBound.lean`: no
  matches (only the words "sorry-free"/"sorryAx" in comments/doc).

### 16.4 Errors and fixes (this session)

1. `field_simp` without a nonvanishing hypothesis (first build).
   The inner calc step `C₁ = (C₁ / (Real.log 2)^2) * (Real.log 2)^2
   := by field_simp` failed; the build log showed the leftover goal
   `⊢ C₁ + C₂ * √x * Real.log (↑N * x) ^ 2 ≤ C₁ / Real.log 2 ^ 2 *
   (√x * Real.log (↑N * x) ^ 2) + C₂ * √x * Real.log (↑N * x) ^ 2`
   and `'smoothed_explicit_bound_exp2_of_gaps' depends on axioms:
   [propext, sorryAx, Classical.choice, Quot.sound]`. Fix: add
   `have hlog2ne : (Real.log 2 : ℝ)^2 ≠ 0 := pow_ne_zero 2
   (ne_of_gt hlog2pos)` and prove the step as
   `(div_mul_cancel₀ C₁ hlog2ne).symm` instead of `field_simp`.
2. `add_le_add_right` argument order (second build). Exact error:
   `ExplicitFormulaCore/SmoothedBound.lean:199:8: error: Tactic
   'apply' failed: could not unify the type of 'add_le_add_right
   ?m.703 ?m.704', '?m.704 + ?m.698 ≤ ?m.704 + ?m.699', with the
   goal 'C₁ + C₂ * √x * Real.log (↑N * x) ^ 2 ≤ C₁ / Real.log 2 ^ 2
   * (√x * Real.log (↑N * x) ^ 2) + C₂ * √x * Real.log (↑N * x) ^ 2'`.
   In this Mathlib rev `add_le_add_right h c` puts the common addend
   on the LEFT (`c + a ≤ c + b`), so it cannot match a goal with the
   common addend on the right. Fix: `apply add_le_add _ le_rfl`
   (i.e. `add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d`) and prove the
   `C₁ ≤ (C₁/(log 2)^2) * (√x * (log Nx)^2)` side by the calc.
   Lesson: do not trust `add_le_add_right`/`add_le_add_left` names
   for side; `add_le_add` + `le_rfl` is side-explicit.
3. `omit ... in` placement (third check). Exact error:
   `ExplicitFormulaCore/SmoothedBound.lean:76:42: error: unexpected
   token 'omit'; expected 'lemma'`. The `omit [NeZero N] in` prefix
   must come BEFORE the `/-- -/` doc comment, not between the doc
   comment and the theorem. Fix: reorder to `omit ... in` / doc /
   theorem.
4. Deprecation + linter warnings (fixed in the same pass as (3)):
   `` `if_neg` has been deprecated: Use `ite_eq_right` instead `` and
   `` `if_pos` has been deprecated: Use `ite_eq_left` instead `` —
   replaced both proofs with `simp [mainTermSmooth, hχ]` /
   `simp [mainTermSmooth]` (the §6 wiring shape); and the
   unused-section-variable linter for `[NeZero N]` on the two
   main-term lemmas — fixed with `omit [NeZero N] in` (see (3)).

### 16.5 Files

* `ExplicitFormulaCore/SmoothedBound.lean` — NEW, 254 lines, untracked,
  uncommitted. Six proved theorems + `LZeroMultiplicity` /
  `zeroSumMultTerm` defs + four gap defs
  (`smoothedExplicitResidueGap`, `zeroSumMultiplicityBoundGap`,
  `zetaLogDerivOffLineBound`, `zetaSmoothedAssemblyGap`).
* `ExplicitFormulaCore.lean` — root module, +1 import line.
* `.github/workflows/verify.yml` — proved-file grep list + comment,
  `SmoothedBound.lean` added.
* `formalization.yaml` — proved-files list in the description,
  `SmoothedBound` added; `sorry_count` unchanged (4).
* `research/E-TRACE.md` — this section.
* Scratch: `/tmp/sbcheck.log`, `/tmp/sbcheck2.log`,
  `/tmp/sbcheck3.log` (per-check `lake env lean` output) — ephemeral,
  deleted at session end. No scratch files in the repo.

### 16.6 Next steps (for the coordinator)

1. Verify + commit: `git status` should show only
   `ExplicitFormulaCore/SmoothedBound.lean` (untracked),
   `ExplicitFormulaCore.lean`, `.github/workflows/verify.yml`,
   `formalization.yaml`, `research/E-TRACE.md` modified. Nothing was
   committed, pushed, or PR'd by this session, per the brief.
2. `Spec.smoothed_explicit_bound` wiring is now mechanical for the
   `χ ≠ 1` part once the two `²`-gap defs are proved: `Spec` needs
   `import ExplicitFormulaCore.SmoothedBound` (no cycle:
   `SmoothedBound` imports only `Basic`, `ExplicitFormula`,
   `LogDeriv`, `Spec` — wait, that IS a cycle if `Spec` imports
   `SmoothedBound` and `SmoothedBound` imports `Spec`. The wiring
   must go the other way: the `²` combination theorem lives in
   `SmoothedBound` and already has Spec shape, so `Spec`'s sorry is
   discharged by moving the proved statement — either `Spec` drops
   its `mainTermSmooth` def into `Basic` (breaking the cycle the way
   `GRHNonvanishing` was moved Dec 9) or the coordinator rewires
   `SmoothedBound` to not import `Spec` once the gaps land. Flag,
   do not silently create the cycle.)
3. Attack order for the `²` gap: `zeroSumMultiplicityBoundGap` first
   (multiplicity bound `m_ρ ≪ log (N(|γ|+2))` + dyadic summation —
   closest to the proved (Z) machinery), then
   `smoothedExplicitResidueGap` (smoothed Perron + rectangle residue
   theorem `boundary_rect_inv_sub_eq_two_pi_I` already proved in
   `ExplicitFormula.lean`; needs the multiplicity-weighted divisor sum
   and the `s = 0`/`s = -1` pole + trivial-zero bookkeeping).
4. `χ = 1` is Bach-part-(3) territory: `zetaLogDerivOffLineBound`
   (pole-subtracted convexity/Poisson–Jensen for `ζ`) then the `ζ`
   assembly. The `χ ≠ 1` (B) proof does not transfer (its (B2) is
   false for `χ = 1`).
