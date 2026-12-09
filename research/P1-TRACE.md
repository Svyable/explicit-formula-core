# P1 trace — Mellin transform of the smoothed sum (3CORE-2)

Burner 3CORE-2, Dec 8–9, 2026. Target file:
`ExplicitFormulaCore/MellinTransform.lean`. Lean setup: the core
workspace's own lake project (`.lake` with built oleans for
Basic/Chebyshev/Continuity/PerronAssembly); check with
`cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
lake env lean ExplicitFormulaCore/MellinTransform.lean`
(detached, one check at a time).

## 0. Spec correction (found before any proof attempt, Dec 8)

The brief's P1 form — `mellin (chebPsiSmooth χ) s = -(L'/L)(s)/(s(s+1))`
for `1 < s.re` — is FALSE for Mathlib's `mellin`
(`mellin f s = ∫ t in Ioi 0, (t:ℂ)^(s-1) • f t`, no normalization).
Evidence, checked firsthand:
- `‖chebPsiSmooth χ t‖ ~ t` (χ = 1: `~ t/2`), so the Mellin integrand
  is `~ t^s` at ∞, integrable only for `Re s < -1`. For `Re s > 1`
  the Bochner integral is the junk value `0` while the RHS is `≠ 0`
  (e.g. χ = 1, s = 2: RHS `= -(ζ'/ζ)(2)/6 ≈ 0.095`).
- The decomposition doc's kernel formula is also wrong:
  `∫_n^∞ (1-n/t)·t^(s-1) dt = n^s/(s(s-1))`, NOT `n^s/(s(s+1))`
  (direct computation: `-n^s/s + n^s/(s-1) = n^s/(s(s-1))`).
  The `s+1` form belongs to the classical `t^(-s-1)` convention.
- The assembly burner independently proved the same (Lean-green
  `PerronAssembly.lean` + `research/PERRON-ASSEMBLY-NOTES.md` §4–5);
  parent confirmed by correction Dec 8, 19:48 CT: target is P1′.
- NOTHING was proved under the old (false) form — the correction was
  identified from the definitions before writing any proof, so there
  is nothing to salvage; the P1′ proof below is the first proof attempt.

Corrected target (P1′), matching assembly `hP1` character for character:
`∀ s : ℂ, s.re < -1 → mellin (chebPsiSmooth χ) s =
  -(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`,
proved as `mellin_chebPsiSmooth_of_re_lt_neg_one`, plus the classical-form
corollary `mellin_chebPsiSmooth_neg`.

## 1. Mathlib names verified firsthand (rev 0653561, rc2)

- `mellin`, `MellinConvergent`, `mellinInv`: root namespace,
  `Mathlib/Analysis/MellinTransform.lean`.
- `mellinInv_mellin_eq`: root namespace (`MellinInversion.lean` has no
  `namespace`); `Complex.mellinInv_mellin_eq` does not exist.
- `hasDerivAt_ofReal_cpow_const`: root namespace (`Pow/Deriv.lean:295`).
- `Complex.continuousAt_ofReal_cpow_const (x) (y) (h : 0 < y.re ∨ x ≠ 0)`.
- `Complex.cpow_add (y z) (hx)`, `Complex.cpow_sub (y z) (hx)`,
  `Complex.cpow_neg`, `Complex.cpow_one`.
- `integrableOn_Ioi_rpow_of_lt`, `integral_Ioi_rpow_of_lt`,
  `integrableOn_Ioi_cpow_of_lt`: root namespace (`ImproperIntegrals.lean`
  has no namespace).
- `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'`.
- `MeasureTheory.hasSum_integral_of_summable_integral_norm`.
- `tendsto_rpow_neg_atTop`: root namespace (`Pow/Asymptotics.lean`).
- `DirichletCharacter.LSeriesSummable_twist_vonMangoldt` (namespace
  `DirichletCharacter`); `↗f` is notation for `fun n : ℕ ↦ (f n : ℂ)`,
  so it matches `Basic.lean`'s explicit-lambda form exactly.
- `LSeries.term`, `LSeries.norm_term_eq`, `LSeries.term_of_ne_zero`
  (namespace `LSeries`).
- `MeasureTheory.setIntegral_union (hst) (ht) (hfs) (hft)`;
  `MeasureTheory.setIntegral_mono_on (hf) (hg) (hs) (h)`;
  `Set.Ioc_union_Ioi_eq_Ioi`; `IntegrableOn.mono_set`.
  NOTE: `Integrable.mono_set` does NOT exist (`Integrable` is a def,
  an `And`); use `Integrable.mono_measure` +
  `MeasureTheory.Measure.restrict_mono_set`.
- `neg_div (a b : R) : -b / a = -(b / a)` (`Algebra/Ring/Basic.lean:272`)
  — arguments swapped from the naive guess; `rw [neg_div]` on a
  quotient matches the whole quotient, not the inner negation.
- Reused from the core: `smoothTerm`, `continuous_smoothTerm`,
  `vonMangoldt_zero`, `chebPsiSmooth_eq_sum_smoothTerm`
  (`Continuity.lean`); `neg_logDeriv_LFunction_eq` (`Basic.lean`).

## 2. Lean check log

- **Check 1 (Dec 8, ~44s, exit 1)** — 4 errors: `congr 1` already closes
  a goal (trailing `simp` → "no goals"); `Complex.norm_real` is
  `‖(r:ℂ)‖ = ‖r‖` (real norm, needs `Real.norm_eq_abs` too);
  `linarith` can't use `hx : x ∈ Set.Ici n` without unfolding it first;
  `simp` doesn't simplify `(s-2).re`.
- **Check 2 (exit 1)** — run-1 output was truncated at 60 lines, hiding
  that `Integrable`/`IntegrableOn`/`Tendsto`/`𝓝` need
  `open MeasureTheory`, `open Filter`, `open scoped Topology` (as in
  `PerronAssembly.lean`). Also: `HasDerivAt.const_mul`/`Tendsto.const_mul`
  use `*`, not `•` (the `simp only [smul_eq_mul]` made no progress);
  `hasDerivAt_ofReal_cpow_const` gives exponent `s - 1 - 1`, not `s - 2`.
- **Check 3 (exit 1)** — bare `fun t => (t : ℂ) ^ ...` lambdas in
  statements/`have`s elaborate `t : ℂ` (the ascription wins) — every one
  needs a `: ℝ` binder annotation. `EqOn` is `Set.EqOn`.
  `summable_norm_iff.mp` is the wrong direction — use `.mpr`.
  `neg_logDeriv_LFunction_eq` is stated as `(-deriv)/L = LSeries`,
  the goal has `-(deriv/L)`.
- **Check 4 (exit 1)** — `Integrable` is a def (`And`), so
  `hint.mono_set` doesn't exist: use
  `hint.mono_measure (Measure.restrict_mono_set _ hsub)`.
  `Integrable.congr` needs the `=ᵐ` in the right direction (`hEq.symm`).
  `Set.EqOn` goals are unreduced beta-redexes after `intro` — add
  `dsimp only`. `kernel_integral` takes a real `n`, so its `(n:ℂ)` is
  `↑↑n` (double coercion) vs the goal's `↑n` — bridge with
  `show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast` before the rewrite.
  `div_inv_eq_mul_inv` does not exist in this Mathlib; use
  `simp only [div_eq_mul_inv, inv_inv]`. `Summable.of_norm_bounded`
  needs the `div_const` argument explicit (`(-s.re)`), not `_`.
  `have hle := term_norm_le χ n ht` can't infer implicit `s` — pass
  `(s := s)`.
- **Check 5 (exit 1)** — two errors. (a) The `rw [Real.norm_eq_abs, …]`
  after the `mono'` filter_upwards was unnecessary: the goal already
  equals `term_norm_le`'s conclusion — just `exact` it. (b) `neg_div`
  is `neg_div (a b : R) : -b / a = -(b / a)` (arguments swapped from
  the guess). So `rw [neg_div]` on the goal matches the WHOLE quotient
  `(-(deriv/L))/(s*(s-1))` and moves the negation outside it — that is
  why the `neg_logDeriv` rewrite then failed. Fix: build the bridge
  equation in a `have` (`rw [← neg_div]` there, where the match is
  unambiguous) and `rw [hlog]` in the goal — verified first by a
  scratch experiment (`ParseTest.lean`, since deleted) that `rw [h]`
  with `h : L = -(a/b)` closes `L/(s*(s-1)) = -(a/b)/(s*(s-1))`.
- **Check 6 (Dec 9, ~11s, exit 0)** — GREEN. No errors, no warnings
  (only the benign "manifest out of date" notice; do NOT run
  `lake update`). `#print axioms`:
  - `mellin_chebPsiSmooth_of_re_lt_neg_one` depends on
    `[propext, Classical.choice, Quot.sound]`
  - `mellin_chebPsiSmooth_neg` depends on
    `[propext, Classical.choice, Quot.sound]`
  Standard axioms only, no `sorryAx`, no `sorry`/`admit`/custom axioms
  anywhere in the file (grep-verified; the only matches are the
  docstring word "sorry-free" and the `#print axioms` lines themselves).

## 3. Per-lemma status (final, Dec 9)

All proved with Lean exit 0, standard axioms only:

- `smoothTerm_zero`, `smoothTerm_mul_eq_zero_of_le`, `term_norm_le` —
  PROVED.
- `kernel_integral` (`∫_{t=n}^∞ t^(s-1)(1-n/t) dt = n^s/(s(s-1))`,
  `Re s < 0`) — PROVED (FTC on `(n,∞)`).
- `term_integrable`, `term_integral` — PROVED.
- `term_norm_integral_le` — PROVED.
- `chebPsiSmooth_eq_tsum_smoothTerm` — PROVED.
- `mellin_chebPsiSmooth_of_re_lt_neg_one` (P1′, matches assembly `hP1`
  character for character, verified by diffing against
  `PerronAssembly.lean:142–145`) — PROVED.
- `mellin_chebPsiSmooth_neg` (classical form, `Re z > 1`) — PROVED.

Nothing is blocked; nothing is written-only. File left in the working
tree, uncommitted, per instructions. `Perron.lean` not written.
Next bottleneck: P3′ (`VerticalIntegrable` at `σ = -2`, separate burner)
and the coordinator's consolidation of P1′ + P3′ + assembly into
`Perron.lean`.
