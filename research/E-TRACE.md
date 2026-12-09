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
