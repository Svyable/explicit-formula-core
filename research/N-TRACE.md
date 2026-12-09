# N-trace (3CORE-2, zero counting) — Dec 8, 2026

Burner log for piece (N). Parent brief: prove N1–N4 in
`ExplicitFormulaCore/ZeroCounting.lean`, ending in `zeroCount_bound`
for χ ≠ 1. Repo: `Svyable/explicit-formula-core`, main at `16c1ceb`;
workspace dir is the repo checkout. **No commit/push** (coordinator
handles branches; proof work never goes to main directly).

## Environment block (read this first)

An execution-risk flag blocks `lake`/`lean`/`git` invocations in this
cell (a plain `ls`/`cat` exec was flagged by the runtime's
execution-risk check). Consequences, all complied with:

* **No Lean check was run.** Not `lake build`, not `lake env lean`,
  not a scratch check of `Basic.lean`. The file is therefore
  **WRITTEN-ONLY**: carefully-written Lean text, Mathlib names
  verified by *reading* the Mathlib sources, but nothing has
  elaborated. Nothing in this file may be called proved until a
  machine check exits 0 and `#print axioms` shows standard axioms
  only.
* **No git commands were run** (no status/diff/commit/push). The new
  file and the two research docs below are left uncommitted in the
  working tree, per the updated brief.
* All Mathlib verification below was done with plain file reads
  (`muse.read`), never by executing code from the checkout.

## Deliverables

* `ExplicitFormulaCore/ZeroCounting.lean` — N0–N4, one `sorry`
  (`circle_bound`), final theorem `zeroCount_bound_nonprincipal`
  (blocked on that sorry). NOT added to `ExplicitFormulaCore.lean`.
* `research/GAMMA-BOUNDS-AUDIT.md` — the gamma audit (first-class
  deliverable per the brief).
* `research/N-TRACE.md` — this file.

## What was verified firsthand by reading Mathlib (rev 0653561)

* Gamma directory contents: `Basic, Beta, BohrMollerup, Deligne,
  Deriv, Digamma` — no `Bounds`/`Stirling` file. Whole-tree grep for
  Gamma norm/`≤` bounds: no `log|Γ|` or `|Γ|` bound exists.
* `Complex.Gamma_eq_integral`, `Gamma_add_one`, `Gamma_ne_zero_of_re_pos`,
  `Gamma_eq_zero_iff`, `Gammaℝ` def + `Gammaℝ_ne_zero_of_re_pos`,
  `Complex.norm_cpow_eq_rpow_re_of_pos` — all as cited in the audit.
* `AnalyticOnNhd.sum_divisor_le` exact signature (JensenFormula.lean:389).
* `differentiable_completedLFunction`, `completedLFunction_one_sub`,
  `LFunction_eq_completed_div_gammaFactor`, `gammaFactor` def
  (DirichletContinuation.lean).
* `LFunction_ne_zero_of_one_le_re` (Nonvanishing.lean:400).
* `MeromorphicOn.divisor` definition + `AnalyticOnNhd.divisor_apply`
  (full name `MeromorphicOn.AnalyticOnNhd.divisor_apply`) +
  `(divisor f U).finiteSupport` (Divisor.lean).
* `AnalyticAt.analyticOrderAt_ne_zero`, `analyticOrderAt_eq_top`,
  `AnalyticAt.analyticOrderAt_ne_top`,
  `AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero_of_preconnected`,
  `eqOn_zero_of_preconnected_of_frequently_eq_zero`
  (IsolatedZeros.lean, Order.lean).
* `PhragmenLindelof.vertical_strip` — full statement read; it needs
  a `DiffContOnCl` + `IsBigO exp (B * exp (c * |Im z|))` hypothesis
  with `c < π/(b-a)` + boundary bounds.
* `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`
  — full statement read; needs `BddAbove` on the whole closed strip
  (hence NOT the right tool here — see audit §5).
* `PhragmenLindelof` also has `horizontal_strip`, quadrants, and
  right-half-plane versions; only `vertical_strip` is needed.
* Hurwitz setup (for the growth-bound route, NOT yet read in detail):
  `ZMod.completedLFunction` is built from
  `completedHurwitzZetaEven/Odd`, which are Mellin transforms of
  Jacobi theta kernels (`HurwitzZetaEven.lean` imports
  `JacobiTheta.Bounds`).

## Corrections to the decomposition doc (both found by reading)

1. **Geometry**: doc's `√(T²+4) ≤ T+2` is correct; the file uses the
   shorter triangle bound `‖ρ-2‖ ≤ |Re ρ - 2| + |Im ρ| ≤ 2 + T`.
   Radii `r = T+2`, `R = 2T+4`, `R/r = 2`, `log(R/r) = log 2` — all
   as in the doc (the doc's heading saying `r = T+1` is a stale
   inconsistency; the text's `r = T+2` is the one used).
2. **Factorwise circle bound is false** (audit §4): `Γ(s/2)` poles at
   `s ∈ {0,-2,-4,…}` lie essentially on the Jensen circle
   `|s-2| = 2T+4`. Must bound the completed function as a whole.
3. **Gamma bounds are not the only new analysis** (audit §5): the
   Phragmén–Lindelöf step needs a crude growth bound for the
   completed function in the strip, from its Hurwitz/theta
   definition. That is the actual bottleneck; the gamma bound needed
   is the elementary `|Γ(w)| ≤ 2` for `Re w ∈ [1,2]`.
4. **`‖rootNumber χ‖ = 1` is not in Mathlib** (only a doc comment
   claims it). The file uses only the crude `‖rootNumber χ‖ ≤ √N`
   as a hypothesis.

## Per-lemma status (all WRITTEN-ONLY, none Lean-checked)

| Lemma | Status |
|---|---|
| `completedLFunction_eq_mul_gammaFactor` | Written, complete proof |
| `completedLFunction_analyticOnNhd` (N1) | Written, 1 line from `differentiable_completedLFunction` |
| `completedLFunction_two_ne_zero` (N1) | Written, complete proof |
| `completedLFunction_eq_zero_iff_of_mem_strip` (N1) | Written, complete proof |
| `LZeros_finite_of_isCompact` (N0) | Written, complete proof (codiscrete route); same statement as `Spec.zeros_finite_of_isCompact` — the swap candidate |
| `zeros_mem_closedBall_two` (N2) | Written, complete proof |
| `zerosUpToN` / `zeroCountN` / `zerosUpToN_mem` (N2) | Written; `zerosUpToN_mem` proof is `by simp [zerosUpToN]` (let-unfolding — check first at elaboration) |
| `divisor_nonneg_of_analyticOnNhd` (N2) | Written, complete proof |
| `divisor_ge_one_of_mem_zerosUpToN` (N2) | Written, complete proof (order finiteness via identity principle) |
| `zeroCountN_le_divisor_finsum` (N2) | Written, complete proof |
| `LFunction_norm_le_on_re_two` (N3) | Written, complete proof modulo the two flagged names below |
| `gamma_norm_le_two_of_re` (N3) | Written, complete proof modulo the flagged names below |
| `gammaFactor_norm_le_on_re_two` (N3) | Written, complete proof |
| `completedLFunction_norm_le_on_re_two` (N3) | Written, complete proof |
| `completedLFunction_norm_le_on_re_neg_one` (N3) | Written, complete proof (takes `‖rootNumber‖ ≤ √N` as hypothesis) |
| `circle_bound` (N3) | **BLOCKED — the file's only `sorry`**. See audit §4–§5. |
| `zeroCount_le_of_circleBound` (N4) | Written, complete proof, conditional only on a circle bound, no `sorry` |
| `zeroCount_bound_of_circleBound` (N4) | Written, complete proof, conditional, no `sorry` |
| `zeroCount_bound_nonprincipal` (N) | Written, 2-line assembly; **BLOCKED** (depends on `circle_bound`'s sorry) |

`#print axioms`: **not run** (no Lean in this cell). Expected once
green: `zeroCount_bound_nonprincipal` shows `sorryAx` (via
`circle_bound`) until that lemma is proved; the N4 assembly lemmas
should show standard axioms only.

## Check-first list for the first elaboration run

These are the names/steps most likely to need adjustment. In order
of risk:

1. `Real.zeta_two` (Basel, in `LFunction_norm_le_on_re_two`): the
   exact name/statement was not verified by reading. Alternatives if
   wrong: `Real.hasSum_zeta_two`, or bound `∑' 1/n² ≤ 2` by
   telescoping instead of evaluating it.
2. `Real.summable_one_div_nat_rpow` (same lemma): verify the
   namespace/statement (`Summable (fun n => 1/(n:ℝ)^p) ↔ 1 < p`).
3. `LSeries` unfolding (`show ‖∑' n, (χ n:ℂ)/(n:ℂ)^s‖ …`): assumes
   `LSeries f s = ∑' n, f n / (n:ℂ)^s`. If the definition is the
   `* (n:ℂ)^(-s)` form, the `show` and the termwise norm computation
   need adjusting (the mathematics is identical).
4. `Real.GammaIntegral_convergent` (in `gamma_norm_le_two_of_re`):
   exact conclusion form (IntegrableOn on `Ioi 0` of
   `exp(-x) * x^(s-1)`) to be confirmed; the `simpa using h` steps
   for `hint1`/`hint2` depend on it.
5. `Real.integral_rpow_mul_exp_neg_mul_Ioi` (same lemma): RHS form
   not fully read; the `simpa [mul_comm]` step assumes it evaluates
   to `Real.Gamma 2 / 1^2`.
6. `integral_exp_neg_Ioi_zero`: namespace (used unqualified in
   `Gamma/Basic.lean`).
7. `Real.log_two_gt_d9` (in `zeroCount_bound_of_circleBound`):
   verify the name; fallback is a direct `log 2 > 1/2` proof via
   `exp (1/2) < 2`.
8. `Differentiable.analyticOnNhd`: verify the name (alternative:
   `DifferentiableOn.analyticOnNhd`).
9. `Filter.codiscreteWithin_univ`: verify the name/namespace.
10. `WithTop.ne_top_iff_exists`: verify the name (used twice, for
    order finiteness / nonnegativity).
11. `analyticOrderAt_eq_top` (root namespace, as used): verify.
12. `div_le_div_right` (used as `(div_le_div_right hlog2).mpr`):
    verify the iff form.
13. `Real.rpow_le_one_of_le_one`, `Real.rpow_le_self_of_le_one`,
    `Real.rpow_le_one_of_nonpos`: verify argument orders.
14. `Complex.norm_of_nonneg`: verify the name (alternative:
    `Complex.norm_real` + `Real.norm_eq_abs`).
15. `norm_integral_le_integral_norm`, `setIntegral_congr_fun`,
    `setIntegral_mono_on`, `finsum_eq_sum_of_support_subset`,
    `Finset.sum_le_sum_of_subset_of_nonneg`: standard names, low risk.
16. `(1/2 : ℂ).re` evaluation inside `hNpow` (via `hhalf` +
    `Complex.ofReal_re`): check the `norm_cast` step.
17. `zerosUpToN_mem` (`by simp [zerosUpToN]`): the def contains a
    `let`-bound finiteness proof; check simp unfolds it.

## Design decisions (for the coordinator)

* The final theorem is about `zeroCountN` (this file's own counting
  function), NOT `Spec.zeroCount`: `Spec.zerosUpTo` is built on the
  sorry-marked `zeros_finite_of_isCompact`, so any theorem about it
  inherits `sorryAx` through the definition. The swap path is
  documented in the file header and in the TODO block at the end of
  the file: replace `Spec`'s finiteness sorry with
  `LZeros_finite_of_isCompact` (identical statement), then
  `zeroCountN = Spec.zeroCount` by proof irrelevance.
* `Spec.lean` was read but not edited and not imported for its
  sorry theorems; it is imported only for the (clean) `LZeros`
  definition. This file must NOT be added to
  `ExplicitFormulaCore.lean` until the swap is done and the file is
  green.
* `IsPrimitive χ` is assumed only where the functional equation is
  used (`completedLFunction_norm_le_on_re_neg_one`, `circle_bound`,
  `zeroCount_bound_nonprincipal`). The imprimitive reduction and the
  ζ case are documented as TODOs at the end of the file, not
  attempted.
* No GRH hypotheses anywhere in the file (zero counting is
  unconditional), as briefed.

## Next bottleneck (in order)

1. **Crude strip growth bound for the completed function** (audit
   §5): read `HurwitzZetaEven.lean` + `JacobiTheta/Bounds.lean`,
   scope the Mellin-integral estimate. This is the next burner.
2. **PL interpolation + FE reflection + assembly** inside
   `circle_bound` (once (1) exists; numerology `K = 3` is already
   worked out in the comment).
3. **First Lean elaboration** of this file (needs a cell without the
   execution-risk block, or the coordinator's CI): work through the
   check-first list above, then `#print axioms`.
4. **`Spec` swap** (coordinator): finiteness lemma in, then
   `zeroCount_bound` sorry out.

## Repair log — ZeroCounting burner (3CORE-2), Dec 8–9 2026

Burner session `f2b6ef13-4452-4e78-a1e0-f8d8253f148e`. Goal: the file elaborates
with exit 0 and ONLY the `circle_bound` sorry remaining. No statement was
changed anywhere; all edits are proof-only (plus two added imports and two
added `open` lines). No `admit`, no custom axioms, no GRH hypotheses.
Nothing committed or pushed; work left uncommitted for the coordinator.

### Environment verdict (Step 0)

Fine. `lake env lean ExplicitFormulaCore/Basic.lean` → exit 0. Batteries
oleans exist (`.lake/packages/batteries/.lake/build/lib/lean/Batteries.ilean`).
Mathlib checkout HEAD = `065356127b1dc0016f66b7283ce0ce2c4055aa55`, exactly the
manifest rev. The coordinator's first `unknown package 'Batteries'` error was
a transient/starvation artifact of a truncated, SIGTERM-killed capture, not a
real environment problem. The `warning: manifest out of date: git revision of
dependency 'mathlib' changed` line appears on every run and is benign.

### Diagnostics baseline (Step 1)

Coordinator's clean capture `/tmp/zc-errors.txt`: 27 errors, exit 1.
Re-captured fresh as `/tmp/zc-errors-fresh.txt`: `diff` IDENTICAL, so the
baseline was trustworthy. Error lines: 116, 130, 150, 165, 174, 240, 252,
265, 313, 344, 371 (warning only), 373, 374, 377, 381, 382, 383, 385, 386,
390, 391, 392, 400, 425, 428, 431, 433, 442, 445, 448, 450, 472, 490, 493,
498, 582, 618, 686, 694, 708. The `Real.zeta_two` / `Real.Gamma_two` /
`Real.summable_one_div_nat_rpow` "unknown constant" errors from the truncated
run were phantoms (masked by an aborted calc); the real names are below.

### Global fixes

* Added after the imports:
  ```lean
  open MeasureTheory
  open scoped Topology
  ```
  This resolves `IntegrableOn`, `volume`, `norm_integral_le_integral_norm`,
  `setIntegral_congr_fun`, `setIntegral_mono_on`, `integral_add` (all
  `MeasureTheory.*`) and the `𝓝` / `𝓝[≠]` notations (Topology scope).
  Verified by scratch checks that all of these resolve unqualified.
* Added `import Mathlib.NumberTheory.ZetaValues` (for `hasSum_zeta_two`)
  and `import Mathlib.Analysis.Real.Pi.Bounds` (for `Real.pi_gt_three`;
  the name exists in namespace `Real` but its module was not transitively
  imported, hence the earlier "unknown constant" error).

### N1 — analyticity

* Error: `Differentiable.analyticOnNhd` does not exist; the differentiability
  lemmas return `∀ x, DifferentiableAt`.
  Mathlib source: `Mathlib/Analysis/Complex/CauchyIntegral.lean:728`,
  `protected theorem Differentiable.analyticAt (hf : Differentiable ℂ f)
  (z : ℂ) : AnalyticAt ℂ f z`. `DifferentiableOn.analyticOnNhd` exists
  (line 710) but takes an `IsOpen s` argument and cannot be used on a closed
  ball.
  Fix (both `completedLFunction_analyticOnNhd` and the `hA` in
  `LZeros_finite_of_isCompact`): tactic proof `intro x _; exact
  Differentiable.analyticAt (DirichletCharacter.differentiable_... hχ) x`
  with the full protected name.
* `completedLFunction_two_ne_zero`, odd case: `by simp` left `0 < 2 + 1`.
  Fix: `(by simp; norm_num)`.
* `completedLFunction_eq_zero_iff_of_mem_strip`: `add_re` / `one_re`
  unknown unqualified. They are `Complex.add_re`, `Complex.one_re`
  (`Mathlib/Basic/Complex/Basic.lean`). Fix: qualify with `Complex.`.

### N0 — `LZeros_finite_of_isCompact`

* Error: `Filter.codiscreteWithin_univ` does not exist, and the first repair
  attempt (`isCompact_univ.codiscreteWithin_eq`) failed differently:
  `isCompact_univ` needs a `CompactSpace ℂ` instance, which does not exist
  (ℂ is not compact).
  Mathlib source: `Mathlib/Topology/DiscreteSubset.lean:541`,
  `IsCompact.codiscreteWithin_eq (hK : IsCompact K) : codiscreteWithin K =
  cofinite ⊓ 𝓟 K`; line 301, `Filter.codiscreteWithin_mono (hs : s₁ ⊆ s) :
  codiscreteWithin s₁ ≤ codiscreteWithin s`; line 527,
  `IsCompact.finite_sdiff_of_mem_codiscreteWithin (hK : IsCompact K)
  (hs : s ∈ codiscreteWithin K) : (K \ s).Finite`.
  Fix: transport `hne : ∀ᶠ x in codiscreteWithin univ, f x ≠ 0` down to `K`
  with `hne.filter_mono (Filter.codiscreteWithin_mono (Set.subset_univ K))`,
  then `hK.finite_sdiff_of_mem_codiscreteWithin`, then `.subset` to
  `LZeros χ ∩ K` (a point there is in `K` and `f` vanishes there, so it is
  not in `{x | f x ≠ 0}`).

### N2 — divisor lemmas

* `divisor_nonneg_of_analyticOnNhd`: `rw [hn]` failed — `hn : ↑n =
  analyticOrderAt f z`, so the goal contains `analyticOrderAt f z`, not
  `↑n`. Fix: `rw [← hn]`. Then plain `simp` left `0 ≤ ENat.map Nat.cast ↑n`
  unsolved (simp rewrites the goal via the simp lemma
  `WithTop.untop₀_nonneg : 0 ≤ a.untop₀ ↔ 0 ≤ a` but does not unfold
  `ENat.map`). Fix: `simp only [ENat.map, WithTop.map_coe,
  WithTop.untop₀_coe, Int.natCast_nonneg]`.
* `divisor_ge_one_of_mem_zerosUpToN`:
  - The `obtain` ascription was backwards: `WithTop.ne_top_iff_exists :
    x ≠ ⊤ ↔ ∃ a, ↑a = x`, but the file ascribed `∃ n, analyticOrderAt … = n`.
    Fix: drop the ascription (`obtain ⟨n, hn⟩ := …`), so
    `hn : ↑n = analyticOrderAt …`, and use `← hn` in both rewrites.
  - Final step: `simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]`
    (the `ENat.map` unfolding was missing).
  - `hn0` proof: `rw [← hn, h]; simp` left a mysterious `0 = 0` unsolved;
    `by simpa using hn.symm` failed with an `Eq (WithTop ℕ)` vs `Eq ℕ∞`
    mismatch (simp unfolds `ENat` to `WithTop ℕ` in the type). Fix:
    `rintro rfl; exact hne hn.symm` (direct term, no simp).
  - `Filter.eventually_nhdsWithin_of_eventually_nhds` does not exist; the
    lemma is root-level `eventually_nhdsWithin_of_eventually_nhds`
    (`Mathlib/Topology/NhdsWithin.lean:489`). Dropped the `Filter.` prefix.
  - Identity-principle application: `eqOn_zero_of_preconnected_of_frequently_eq_zero`
    (`Mathlib/Analysis/Analytic/IsolatedZeros.lean:219`) takes the
    preconnectedness of the ANALYTICITY DOMAIN (the closed ball), not `univ`,
    and concludes `EqOn f 0` on that domain. The original call passed
    `isPreconnected_univ` / `Set.mem_univ ρ` / concluded `EqOn … Set.univ`.
    Fix: `(convex_closedBall (2:ℂ) (T+2)).isPreconnected`, `hρball`,
    conclude `EqOn … (Metric.closedBall 2 (T+2))`; the point `2` is in the
    ball via `Metric.mem_closedBall_self` with `0 ≤ T + 2`, where
    `0 ≤ T` comes from `|ρ.im| ≤ T` (`hρmem.2`).
* `zeroCountN_le_divisor_finsum`:
  - `Set.Finite.mem_toFinset.mp hρt` fails: `Set.Finite.mem_toFinset` is an
    `Iff` with an explicit finiteness argument, so `.mp` cannot be applied
    to the bare constant. Fix: `(Set.Finite.mem_toFinset hfin).mp hρt`.
  - The `by simpa using hρt` replacement (v2) and the `set f := …` /
    `set ball := …` abbreviations were removed in the rewrite; the lemma is
    now written with the full `completedLFunction χ` / `closedBall` terms
    and `exact Int.cast_ne_zero.mp hx` for the final cast step.
  - NOTE: this lemma never produced the whnf timeout — the timeout reported
    at its end position (v2 line 327, v3 line 327, v4 line 339) actually
    belonged to the following declaration, `LFunction_norm_le_on_re_two`
    (see below). The `set`-removal was harmless but not the fix.

### N3 — `LFunction_norm_le_on_re_two` (the hard one: two latent bugs)

This lemma was the source of the whnf timeout that made the whole file fail
to elaborate in v2–v4 (the timeout was reported at the end of the PRECEDING
declaration / at the docstring, which misled the first diagnosis; it was
localized by extracting the lemma into a standalone scratch file
`/tmp/scratch3.lean` and watching which step timed out).

* Bug 1 — rpow/npow mismatch (the timeout). `Real.summable_one_div_nat_rpow`
  (`Mathlib/Analysis/PSeries.lean:317`) is about RPOW:
  `Summable (fun n => 1 / (n:ℝ)^p) ↔ 1 < p` with `p : ℝ`. The file's
  dominating function `(1:ℝ) / (n:ℝ)^2` uses NPOW (numeric literal exponent).
  Unifying npow with rpow sends the elaborator into a whnf loop
  (200000 heartbeats, deterministic timeout at `whnf`, reported at the
  declaration's docstring). The first repair (`have hsum2` with the type
  ascription) did NOT fix it, because the mismatch is in the function, not
  in the exponent value. Fix: use the NPOW version
  `Real.summable_one_div_nat_pow {p : ℕ} :
  Summable (fun n => 1 / (n:ℝ)^p) ↔ 1 < p` (PSeries.lean:330):
  `Real.summable_one_div_nat_pow.mpr (by norm_num)`.
* Bug 2 — `LSeries` does not unfold to the naive tsum. After
  `rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]` the goal is
  `‖LSeries (χ ·) s‖ ≤ π²/6`, and `LSeries f s = ∑' n, term f s n`
  (`Mathlib/NumberTheory/LSeries/Basic.lean:164`), where
  `term f s n = if n = 0 then 0 else f n / n^s` (`term_def`, line 77).
  So `show ‖∑' n, (χ n)/(n)^s‖ ≤ …` fails defeq, and `LSeries_def₀`
  (which would give the `/` form) needs `(χ ·) 0 = 0`, which is FALSE when
  `N = 1` (then `χ = 1` and `χ 0 = 1`) — and this lemma has no `χ ≠ 1`
  hypothesis, so `LSeries_def₀` is unusable here.
  Fix: work in `term` form throughout. `hterm` is now
  `∀ n, ‖LSeries.term (χ ·) s n‖ ≤ 1/(n:ℝ)^2` (n = 0 case closed by
  `simp [LSeries.term_def]`; n ≠ 0 case by
  `simp only [LSeries.term_def, hn0, ite_false]` then the old norm
  argument); `hsumf : Summable (LSeries.term (χ ·) s)`; after the rw,
  `show ‖∑' n, LSeries.term (χ ·) s n‖ ≤ …` (delta-unfolding `LSeries`
  itself works); the calc is in `term` form.
* `norm_tsum_le_tsum_norm` takes `Summable fun i => ‖f i‖`, not
  `Summable f` (`Mathlib/Analysis/Normed/Group/InfiniteSum.lean:151`).
  Fix: `norm_tsum_le_tsum_norm hsumf.norm`.
* `tsum_le_tsum` (root-level) does not exist. The lemma is
  `Summable.tsum_le_tsum (h : ∀ i, f i ≤ g i) (hf : Summable f)
  (hg : Summable g)`. Fix: `Summable.tsum_le_tsum hterm hsumf.norm hsum2`.
* `Real.zeta_two` does not exist. The Basel sum is `hasSum_zeta_two`
  (ROOT namespace, `Mathlib/NumberTheory/ZetaValues.lean:453`,
  `HasSum (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (π^2/6)`), used as
  `hasSum_zeta_two.tsum_eq`.
* `if_false` is deprecated; use `ite_false`.

### N3 — `gamma_norm_le_two_of_re`

* hI2: `Real.Gamma 2 = 1` by plain `simp` (the `Gamma_nat_eq_factorial`
  detour + `simpa` triggered the "simp already closes the goal" linter
  warning). The integral identity
  `Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2)(r:=1)` has RHS
  `(1/r)^a * Real.Gamma a`, and plain simp does NOT compute `(2:ℝ)-1 = 1`
  in the exponent. Fix: `rw [hG] at h`, `have e : ((2:ℝ)-1) = 1`, `rw [e] at h`,
  `simpa [mul_comm] using h`. Note: `rw [Real.rpow_one] at h` does NOT find
  `t ^ 1` under the integral binder (rw's matching is stricter than simp's
  for `HPow`); `simp only [Real.rpow_one]` does.
* hint2: same exponent issue. Fix: `rw [e] at h` then `simpa using h`
  (hint1's `simpa using h` was already fine).
* Calc first term: `(↑x) ^ (w-1)` elaborated the coercion target as a
  metavariable defaulting to ℝ (`HPow ℝ ℂ` failure). Fix: explicit
  coercions `((Real.exp (-x) : ℂ)) * ((x : ℂ) ^ (w - 1))` in the `show`
  line and the calc, with `show` after `rw [Complex.Gamma_eq_integral hw0]`
  (the def's `↑(-x).exp` is `↑(Real.exp (-x))` per the technical note in
  `Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean`).
* `setIntegral_congr_fun` step: after `intro x hx` the goal is a
  beta-redex `(fun x => …) x = (fun x => …) x`, so `rw [norm_mul]` cannot
  find the pattern. Fix: a `show` with the beta-reduced form first.
  Also `Complex.norm_cpow_eq_rpow_re_of_pos` needs a real `0 < x`, but
  `hx : x ∈ Set.Ioi 0` is not accepted by `le_of_lt`-style elaboration;
  fix: `(Set.mem_Ioi.mp hx)` everywhere (`le_of_lt hx` failed the same way
  in the pointwise bound — introduced `hx0 : (0:ℝ) < x := Set.mem_Ioi.mp hx`).
* Pointwise bound: `Real.rpow_le_one_of_le_one` does not exist; replacement
  is `Real.rpow_le_one (hx1:0≤x) (hx2:x≤1) (hz:0≤z)` (Pow/Real.lean:662).
  `Real.rpow_le_self_of_le_one` was the WRONG lemma for the `x ≥ 1` branch
  (it is for `x ≤ 1`, `y ≥ 1`); replacement is
  `Real.rpow_le_self_of_one_le (h₁:1≤x) (h₂:y≤1)` (Pow/Real.lean:748).
* Calc-bullet parse failure: a multiline `by` block as a calc step's proof
  inside a `·` bullet reproducibly produces `unexpected identifier; expected
  ':='` + `Unknown identifier 'apply'` + `invalid 'calc' step, left-hand
  side is true: Bool` (reproduced in scratch2 Test B; the restructured
  Test A with `have` + term-proof calc steps passed). The inner calcs were
  restructured to `have h1 … := by apply …; linarith` + `calc … := h1; _ ≤ …
  := by linarith …`.
* `IntegrableOn.add` mismatch: `hint1.add hint2` has type with the Pi-sum
  `(fun x => …) + (fun x => …)` and different instance paths, which `simpa
  [mul_add]` could not bridge to `fun x => exp(-x) * (1+x)`. Fix:
  restructured the calc's intermediate integrand to the SUM form
  `Real.exp (-x) + Real.exp (-x) * x`, so the integrability bullet is just
  `exact hint1.add hint2` (defeq via Pi.add unfolding) and the final step
  is `rw [integral_add hint1 hint2, hI1, hI2]; norm_num` (no `mul_add`
  rewrite under the binder — `rw [mul_add]` also failed to find its pattern
  under the integral binder; the pointwise bullet now carries the
  `mul_add`/`mul_one` step on a plain equation instead).

### N3 — `gammaFactor_norm_le_on_re_two` / boundary bounds

* All `.re` computations: qualify with `Complex.` (`Complex.neg_re`,
  `Complex.add_re`, `Complex.sub_re`, `Complex.one_re`,
  `Complex.div_ofNat_re`). Verified in scratch that the four computations
  close with `simp only [Complex.…]; norm_num` given `hs : s.re = 2`.
* `Real.rpow_le_one_of_nonpos` does not exist. Replacement:
  `Real.rpow_le_one_of_one_le_of_nonpos (hx : 1 ≤ x) (hz : z ≤ 0)`.
  The old first argument `Real.pi_pos.le : 0 ≤ π` was also wrong (needs
  `1 ≤ π`); fix: `by linarith [Real.pi_gt_three]`.
* `completedLFunction_norm_le_on_re_two` line: `simp only [add_re, one_re, hs]`
  → `simp only [Complex.add_re, Complex.one_re, hs]`.

### N3 — `completedLFunction_norm_le_on_re_neg_one`

* `(hprim : IsPrimitive χ)` → `(hprim : DirichletCharacter.IsPrimitive χ)`
  (same fix at `circle_bound` and `zeroCount_bound_nonprincipal`). The
  line-493 cascade (context showing only `hNpos, hN1, hu`) was entirely due
  to the broken `IsPrimitive`.
* `simp only [sub_re, one_re, …]` → `simp only [Complex.sub_re,
  Complex.one_re, …]` (lines for `hu` and `hNpow`).
* `hNpow`: the `hhalf` approach left `⊢ 1 / 2 = ↑(1 / 2)` unsolved (the
  coercion rewrite did not fire under `.re`). Fix: compute the real part
  directly with `Complex.div_ofNat_re`:
  `simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, hs];
  norm_num`, then `rw […, hre]`.
* The `mul_le_mul` bullet used `hW'` (`‖rootNumber‖ * (π²/3) ≤ √N * (π²/3)`)
  where the goal needed `‖rootNumber‖ ≤ √N` — a genuine bug in the original
  proof (the `(π²/3)` factors do not appear in that subgoal). Fix: use `hW`
  directly (`apply mul_le_mul _ hW (norm_nonneg _) (by positivity); rw [hNpow]`)
  and delete the now-unused `hW'`.
* Final step: `rw [hN32, ← mul_assoc, Real.mul_self_sqrt …]` failed —
  `← mul_assoc` rewrites the OUTERMOST association, so the two `√N` factors
  never become adjacent. Fix: an explicit associativity rewrite
  `rw [hN32, show (↑N * √↑N) * √↑N = (↑N:ℝ) * (√↑N * √↑N) by ring,
  Real.mul_self_sqrt hNpos.le]; ring`.

### N4 — Jensen assembly

* `zeroCount_le_of_circleBound`: `AnalyticOnNhd.sum_divisor_le` concludes
  `↑(∑ᶠ u, divisor … u)` (cast of an integer finsum) but the calc expects
  `∑ᶠ u, (divisor … u : ℝ)`. Fix: a `map_finsum` bridge step mirroring
  `Mathlib/Analysis/Complex/JensenFormula.lean:399`:
  `(map_finsum (Int.castRingHom ℝ) ((divisor …).finiteSupport
  (isCompact_closedBall _ _))).symm`, inserted as a calc step. Note
  `map_finsum`'s hypothesis type is `Function.HasFiniteSupport f`, not
  `Function.HasFiniteAddSupport`.
* `zeroCount_bound_of_circleBound`: `add_le_add_left h2' _` appends on the
  right in this toolchain (contrary to its name); fix: `add_le_add
  (le_refl _) h2'`. `div_le_div_right` does not exist as an iff here; fix:
  `div_le_div_of_nonneg_right hnum hlog2.le`.

### Error counts

* Baseline (coordinator's clean capture): 27 errors, exit 1.
* v2 (after the first repair pass): 18 error lines, exit 1 — all remaining
  errors were in `LZeros` (CompactSpace), the divisor lemmas (ENat.map /
  identity-principle domain / `hn0`), the gamma lemma (beta-redex,
  IntegrableOn.add, `le_of_lt hx`), `Real.pi_gt_three` (import), the
  neg-one lemma (`hNpow`, `hW'`, `← mul_assoc`), plus the whnf timeout and
  the `LFunction` kernel-unknown cascade.
* v3: 4 errors (divisor_ge_one parse error at 283, its cascade, the timeout,
  the kernel-unknown cascade) + the `gammaFactor` unused-section-var warning.
* v4: 2 errors (`hn0` simpa mismatch, the timeout) + the same warning.
* v5 (final): 0 errors, exit 0. Warnings only: the benign manifest warning,
  the `gammaFactor_norm_le_on_re_two` unused-section-variable linter warning
  (`[NeZero N]`, pre-existing shape — the theorem genuinely does not use
  `NeZero N`), and the single `circle_bound` sorry warning.

### Final Lean status (v5)

* `lake env lean ExplicitFormulaCore/ZeroCounting.lean` → exit 0.
* `grep -c sorry` on the file = 15, of which 14 are the word "sorry" inside
  docstrings/comments (e.g. "the ONLY sorry", "sorry-marked", "sorryAx-free");
  exactly ONE `sorry` term in code, at line 614, inside `circle_bound`.
  `grep -c admit` = 0.
* `lake build ExplicitFormulaCore.ZeroCounting` → produced
  `.lake/build/lib/lean/ExplicitFormulaCore/ZeroCounting.olean` (766504
  bytes). (The build also rebuilt `Spec`, whose 7 pre-existing sorry
  warnings are unrelated to this file.)
* `#print axioms` (via `/tmp/axioms.lean`, run after the build):
  - `ExplicitFormulaCore.zeroCount_le_of_circleBound` depends on axioms:
    `[propext, Classical.choice, Quot.sound]`
  - `ExplicitFormulaCore.zeroCount_bound_of_circleBound` depends on axioms:
    `[propext, Classical.choice, Quot.sound]`
  - `ExplicitFormulaCore.zeroCount_bound_nonprincipal` depends on axioms:
    `[propext, sorryAx, Classical.choice, Quot.sound]` (inherits `sorryAx`
    only through `circle_bound`, as designed)
  - `ExplicitFormulaCore.LFunction_norm_le_on_re_two` depends on axioms:
    `[propext, Classical.choice, Quot.sound]`

### Scratch files (in `/tmp`, not deliverables)

* `/tmp/scratch.lean` / `/tmp/scratch-out.txt` — first probes (name checks,
  `.re` computations, rpow calc parse-error reproduction, hint1/hint2,
  map_finsum bridge).
* `/tmp/scratch2.lean` / `/tmp/scratch2-out.txt` — Tests A–H (calc-bullet
  restructure passes, original pattern reproduces the parse error;
  `rw [Real.rpow_one]` fails under the binder while `simp only` works;
  `Differentiable.analyticAt` route confirmed; `hasSum_zeta_two` shown to
  be root-namespace, not `Real.`).
* `/tmp/scratch3.lean` / `/tmp/scratch3-out.txt` — standalone
  `LFunction_norm_le_on_re_two` isolation: localized the whnf timeout to
  the `summable_one_div_nat_rpow` line (rpow/npow), verified the npow
  fix, the `term`-form rewrite, `Summable.tsum_le_tsum`, and
  `norm_tsum_le_tsum_norm hsumf.norm`; final run exit 0.
  NOTE: `/tmp` was wiped by a session restart during the axioms step
  (the first `/tmp/axioms.lean` vanished); the scratch files may no longer
  be on disk, but their conclusions are all recorded here and in the file.

---

# `circle_bound` proved (Dec 9, 2026) — 3CORE-2 circle_bound burner

Target: the ONLY remaining sorry in `ZeroCounting.lean` (line 614,
inside `circle_bound`). Status after this burner: **PROVED — 0 sorries
in the file, `lake env lean` exit 0, standard axioms only.**

## 0. Route (three steps, as assigned)

(i) Phragmén–Lindelöf on the strip `-1 ≤ Re z ≤ 2` via
`PhragmenLindelof.vertical_strip` (a = −1, b = 2, C = N²·π²/3),
using the already-proved boundary bounds +
`differentiable_completedLFunction` + the N5 growth bound
`completedLFunction_isBigO_strip` (`CompletedGrowth.lean`).
(ii) Functional-equation reflection for the circle part with
`Re z < -1` (`completedLFunction_one_sub`); the γ-factor poles are
cancelled by trivial zeros — the completed function is bounded as a
whole, never factorwise.
(iii) Assembly to `exp (K·T·log(NT))` with **K = 30** (see §4 for why
not K = 3).

New lemmas added to `ZeroCounting.lean` (all proved, standard axioms):
`rootNumber_norm_le`, `completedLFunction_norm_le_strip`,
`LFunction_norm_le_of_two_le_re`, `gamma_norm_le_of_one_le_re`,
`gammaFactor_norm_le_of_two_le_re`,
`completedLFunction_norm_le_of_two_le_re`. `Spec.lean` untouched.
`import ExplicitFormulaCore.CompletedGrowth` added.

## 1. Mathlib names verified firsthand (local checkout, before writing)

* `PhragmenLindelof.vertical_strip` (`PhragmenLindelof.lean:275`):
  `(hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo a b))`
  `(hB : ∃ c < π / (b - a), ∃ B, f =O[comap (_root_.abs ∘ im) atTop ⊓
  𝓟 (re ⁻¹' Ioo a b)] fun z ↦ expR (B * expR (c * |z.im|)))`
  `(hle_a) (hle_b) (hza : a ≤ re z) (hzb : re z ≤ b) : ‖f z‖ ≤ C`;
  all of `f C a b z` implicit (section variable line 96).
  `expR` is local notation for `Real.exp` (line 52).
* `Differentiable.diffContOnCl` (`DiffContOnCl.lean:42`).
* `DirichletCharacter.rootNumber` (`DirichletContinuation.lean:272`):
  `gaussSum χ stdAddChar / I ^ (if χ.Even then 0 else 1) / N ^ (1 / 2 : ℂ)`.
  `gaussSum χ ψ = ∑ a, χ a * ψ a` (root namespace,
  `GaussSum.lean:72`); `stdAddChar` is `ZMod.stdAddChar`
  (`CircleAddChar.lean:83`), `ZMod.stdAddChar_apply : stdAddChar j =
  ↑(toCircle j)`, `Circle.norm_coe (z : Circle) : ‖(z : ℂ)‖ = 1`
  (`Circle.lean:74`).
* `Complex.Gamma_add_one (s : ℂ) (h2 : s ≠ 0) : Gamma (s + 1) = s * Gamma s`
  (`Gamma/Basic.lean:312`).
* `Complex.Gammaℝ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < re s) : Gammaℝ s ≠ 0`
  (`Deligne.lean:68`).
* `ZMod.card (n : ℕ) [Fintype (ZMod n)] : Fintype.card (ZMod n) = n`
  (`Data/ZMod/Defs.lean:163`).
* `Finset.norm_prod_le (s) (f) : ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖`
  (`Normed/Ring/Basic.lean:384`); `Finset.prod_le_prod₀ (h0 : ∀ i ∈ s,
  0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i)` (`BigOperators/GroupWithZero/Finset.lean:39`).
* `div_le_div_of_nonneg_right (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c`
  and `div_le_div_of_nonneg_left (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) :
  a / b ≤ a / c` (both `lemma`, `GroupWithZero/Basic.lean:1194,1270`).
  NOTE: in this rev `add_le_add_right (h : a ≤ b) (c) : c + a ≤ c + b`
  and `add_le_add_left (h : a ≤ b) (c) : a + c ≤ b + c` — the two names
  are swapped relative to the naive reading; both errors below came
  from assuming the naive reading.
* `Real.log_pow (x) (n) : log (x ^ n) = ↑n * log x`,
  `Real.log_rpow (hx : 0 < x) (y) : log (x ^ y) = y * log x`,
  `Real.log_sqrt (hx : 0 ≤ x) : log √x = log x / 2`,
  `Real.log_lt_log (hx : 0 < x) (h : x < y)` (`Log/Basic.lean`),
  `Real.exp_one_gt_d9 : 2.7182818283 < exp 1`,
  `Real.log_two_gt_d9`, `Real.log_two_lt_d9`
  (`Complex/ExponentialBounds.lean:35,83,86`),
  `Real.pi_lt_four : π < 4` (`Pi/Bounds.lean:155`),
  `Real.sqrt_pos : 0 < √x ↔ 0 < x` (`Real/Sqrt.lean:286`),
  `Real.rpow_natCast (x) (n) : x ^ (n : ℝ) = x ^ n`,
  `pow_lt_pow_left₀ (hab : a < b) (ha : 0 ≤ a) (hn : n ≠ 0)`.

## 2. Method: scratch-file validation first

The new lemmas were written and checked in a scratch file
(`scratch-circle.lean`, in the repo root, importing
`ExplicitFormulaCore.ZeroCounting` + `CompletedGrowth`, lemmas named
`*_scratch`) before transplanting into `ZeroCounting.lean` with the
final names. Scratch checks ran in ~8–15 s each (oleans cached);
the full-file check ran in ~18 s. Scratch files deleted after the
transplant; only `ZeroCounting.lean` is modified (uncommitted).

## 3. Errors encountered and fixes (scratch iterations)

Scratch check 1 (2m33s, first run — cold): 8 errors.
* `rootNumber_norm_le`: `failed to synthesize Decidable χ.Even` at the
  `hI` statement — the `if χ.Even then 0 else 1` in `rootNumber` lives
  under `open scoped Classical`. Fix: `classical` as the first tactic.
* Strip lemma, Re = 2 boundary: `invalid 'calc' step` — the inner calc
  started from `Real.pi ^ 2 / 3` instead of `‖completed χ z‖`. Fix:
  first calc step is `‖completed χ z‖ ≤ π²/3 := h2`.
* `LFunction_norm_le_of_two_le_re`, `hnorm`: parse error from
  `(by exact_mod_cast` split across two lines — the term argument was
  not consumed across the line break. Fix: keep the whole
  `(by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)` on one line
  (mirrors the existing file's usage).
* Gamma shift, `hnR`: `linarith` failed — it did not know
  `w.re ≤ |w.re|`. Fix: `linarith [hn2, hR, le_abs_self w.re]`.
* Gamma shift, product factor bound: `add_le_add_right hR _` produced
  `?m + ‖w‖ ≤ ?m + R`, not `‖w‖ + ↑n ≤ R + ↑n` (see §1 note on the
  swapped names). Fix: `by linarith [hR]`.
* Warnings only: unused `[NeZero N]` in `gammaFactor_norm_le_of_two_le_re`
  (no `NeZero` needed there); unused `hχ` in the case-C lemma
  (`completedLFunction_norm_le_of_two_le_re` genuinely needs no `χ ≠ 1`
  — the Re ≥ 2 bounds work for any χ). Fix: dropped `hχ` from the
  case-C signature. (`omit [NeZero N] in` before a doc comment is a
  parse error in this Lean — `unexpected token 'omit'`; the linter
  warning is left in place, benign.)

Scratch check 2 (11.7 s): exit 1, only the `omit` parse error.
Removed the `omit` line.

Scratch check 3 (7.9 s): **exit 0** — all six helper lemmas green
(only the benign manifest warning + the one linter warning).

Scratch check 4 (after appending `circle_bound_scratch`, 14 s):
3 errors, all in the assembly.
* `hC12`: `add_le_add_left hlogT _` has type
  `log T + ?m ≤ log (↑N*T) + ?m`, expected
  `log 15 + log T ≤ log 15 + log (↑N*T)` — same swapped-names trap.
  Fix: `add_le_add_right hlogT _`.
* Case B final calc step: unsolved goal
  `30 * (T * log (↑N*T)) ≤ 30 * T * log (↑N*T)` — `30 * (T*L)` and
  `(30*T)*L` are equal by `mul_assoc` but NOT defeq for ℝ, so the
  calc's final term did not match the goal. Fix (all three cases):
  append a final calc step `_ = 30 * T * Real.log (↑N * T) := by ring`.
* Case A `h1`: `mul_le_mul_of_nonneg_right hT` — `hT : 2 ≤ T` but the
  lemma needs `1 ≤ T`. Fix: `(by linarith : (1:ℝ) ≤ T)`.

Scratch check 5 (15.2 s): **exit 0** — `circle_bound_scratch` proved
(only the benign warnings).

## 4. The K = 30 decision

The audit's `K = 3` numerology counted only the FE-reflected part
(`(2T+5/2)·log N`) against the strip bound and did not cover the
`Re z > 2` part. The crude gamma-shift bound contributes
`(T+4)·log(3T+12)` to `log M`, which needs a larger constant:
case totals are ≈ 21·(T·log(NT)) for the FE case (worst),
14 for `Re z > 2`, 4 for the strip. `K = 30` covers all three with
margin. `K` is existentially quantified and the final `C` in
`zeroCount_bound_of_circleBound` absorbs it, so this is not a
weakening of any statement — only the witness constant changes.
A sharper gamma bound (Stirling) could recover K = 3, but is not
needed for the zero-counting theorem.

## 5. Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/ZeroCounting.lean` → **exit 0**
  (18.4 s). Only output: the benign manifest warning
  (`manifest out of date: git revision of dependency 'mathlib' changed`)
  and two unused-section-variable linter warnings
  (`[NeZero N]` in `gammaFactor_norm_le_on_re_two` — pre-existing —
  and in `gammaFactor_norm_le_of_two_le_re` — new, benign).
* `grep` for `sorry`/`admit` as terms: none in code; all remaining
  `sorry` mentions are doc-text (`sorry-marked`, `sorryAx-free`,
  `the ONLY sorry` in historical comments).
* `lake build ExplicitFormulaCore.ZeroCounting` → **exit 0**,
  `Build completed successfully (3726 jobs)`, fresh olean written.
  (The build's `declaration uses 'sorry'` warnings are all in
  `Spec.lean` — its 7 pre-existing sorries, unrelated to this file,
  coordinator-owned.)
* `#print axioms` (via temp `scratch-axioms.lean`, run after the build,
  file deleted afterwards) — exit 0, verbatim:
  ```
  'ExplicitFormulaCore.circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroCount_bound_nonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.completedLFunction_norm_le_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.completedLFunction_norm_le_of_two_le_re' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.rootNumber_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.gamma_norm_le_of_one_le_re' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  No `sorryAx` anywhere. `zeroCount_bound_nonprincipal` is now
  unconditional (previously it inherited `sorryAx` only through
  `circle_bound`).

## 6. What remains (not this burner)

* The `Spec` swap (coordinator-owned): replace the sorry in
  `Spec.zeros_finite_of_isCompact` by `LZeros_finite_of_isCompact`,
  delete `zerosUpToN`/`zeroCountN` in favour of `Spec.zerosUpTo`/
  `Spec.zeroCount`, replace the sorry in `Spec.zeroCount_bound` by
  `zeroCount_bound_nonprincipal` (+ the imprimitive reduction).
* The imprimitive-χ and ζ (χ = 1) cases (TODOs at the end of
  `ZeroCounting.lean`).
* Files changed by this burner (uncommitted, as instructed):
  `ExplicitFormulaCore/ZeroCounting.lean` only (1254 lines).
  `Spec.lean`, `CompletedGrowth.lean`, `Basic.lean` untouched.

---

# (N)-completion — all characters (Dec 9, 2026) — 3CORE-2 (N)-completion burner

Target: `Spec.zeroCount_bound` and `Spec.zeros_finite_of_isCompact` for
ALL characters (no primitivity, no `χ ≠ 1` hypothesis), replacing the
last two (N)-related sorries in `Spec.lean`. Status after this burner:
**DONE — `lake env lean ExplicitFormulaCore/Spec.lean` exit 0,
`#print axioms` standard only on both theorems, 5 sorries left in
`Spec.lean` (the (Z)/(E)/(Bach) targets, not (N)).** Nothing committed
or pushed; work left uncommitted for the coordinator.

## 0. Deliverables

* `ExplicitFormulaCore/ZetaZeroCounting.lean` (NEW, 907 lines, 0 sorry
  terms — the only two `sorry` mentions are doc text) — the ζ case and
  the imprimitive reduction, plus the Jensen assembly for ζ.
* `ExplicitFormulaCore/Spec.lean` — both (N) sorries replaced by proofs
  (cases on `χ = 1` vs `χ ≠ 1`); new `zerosUpTo_mem` lemma; imports
  `ZeroCounting` + `ZetaZeroCounting`; header updated.
* `ExplicitFormulaCore/Basic.lean` — `LZeros` moved here verbatim
  (same name/namespace/statement) to break the import cycle.
* `ExplicitFormulaCore/ZeroCounting.lean` — `import ExplicitFormulaCore.Spec`
  removed (1 line); header + end-of-file TODO comments updated to
  record the done status. No proof changed in this file.
* This trace (§4).

## 1. Step 1 — import cycle (refactor)

* Moved `LZeros` verbatim from `Spec.lean` into `Basic.lean` (inside
  `namespace ExplicitFormulaCore`, after the `variable` line).
  `zerosUpTo`/`zeroCount` stay in `Spec.lean` (they only *use*
  `LZeros`, which now comes via `Basic`); nothing else needed to move
  (grep: only `ZeroCounting.lean` imported `Spec`, and only for `LZeros`).
* Removed `import ExplicitFormulaCore.Spec` from `ZeroCounting.lean`.
* First check (`lake env lean ZeroCounting.lean`) FAILED with
  `LZeros` unknown identifier at every use site: the `Basic.lean`
  olean was stale (the edit had not been built). Fix: `lake build
  ExplicitFormulaCore.Basic ExplicitFormulaCore.ZeroCounting` → exit 0
  (3725 jobs; only the two pre-existing unused-section-variable
  linter warnings). Lesson: after editing a dependency, build it
  before `lake env lean`-checking a dependent — `lake env lean` does
  not compile dependencies on the fly.

## 2. Mathlib names verified firsthand (local checkout, before writing)

* `DirichletCharacter.LFunction_modOne_eq` (`LFunction χ = riemannZeta`
  for level 1, `@[simp]`), `completedLFunction_modOne_eq`,
  `LFunctionTrivChar_eq_mul_riemannZeta` (`s ≠ 1`),
  `LFunction_changeLevel` (level-change Euler-factor identity,
  `DirichletContinuation.lean`), `differentiableAt_LFunction` /
  `differentiableAt_completedLFunction` (punctured differentiability).
* `DirichletCharacter.primitiveCharacter` / `changeLevel_primitiveCharacter` /
  `primitiveCharacter_isPrimitive` / `primitiveCharacter_one` /
  `conductor_dvd_level` / `conductor_ne_zero` / `conductor_one` /
  `changeLevel_one` (`DirichletCharacter/Basic.lean`).
* `completedRiemannZeta₀` / `completedRiemannZeta` defs,
  `completedRiemannZeta_eq` (`Λ = Λ₀ - 1/s - 1/(1-s)`),
  `differentiable_completedZeta₀`, `completedRiemannZeta₀_one_sub`,
  `riemannZeta_def_of_ne_zero`, `riemannZeta_two_mul_nat`,
  `riemannZeta_two` (**root namespace** — the file's
  `namespace HurwitzZeta` ends at line 196, the theorem is at line
  226; needs `import Mathlib.NumberTheory.LSeries.HurwitzZetaValues`),
  `Complex.Gammaℝ_def`, `Complex.cpow_neg_one`, `Complex.Gamma_one`
  (`RiemannZeta.lean`, `HurwitzZetaValues.lean`, `Gamma/Deligne.lean`).
* `riemannZetaZeros`, `IsCompact.inter_riemannZetaZeros_finite`
  (`ZetaZeros.lean`).
* `Real.rpow_lt_one_of_one_lt_of_neg`, `one_div_le_one_div_of_le`
  (used for the `|1/s|`, `|1/(1-s)|` bounds).

## 3. Design decisions (why this shape)

* **ζ via `completedRiemannZeta₀`, not `completedRiemannZeta`.**
  `completedRiemannZeta` has poles at 0 and 1, both inside the
  Phragmén–Lindelöf strip, so PL cannot be applied to it directly.
  `completedRiemannZeta₀` is entire (`differentiable_completedZeta₀`),
  has the FE `completedRiemannZeta₀_one_sub`, and is bounded by a
  constant on the strip (CompletedGrowth's
  `completedHurwitzZetaEven₀_norm_le_of_mem_strip` at `a = 0`).
  The Jensen function is `zetaXi s = s * (s - 1) * completedRiemannZeta₀ s + 1`,
  which equals `s * (s - 1) * completedRiemannZeta s` (the `+1`
  cancels the pole terms exactly), so its zeros in the strip are
  exactly the ζ-zeros there, and `zetaXi 2 = π/3` (from `ζ(2) = π²/6`
  and `Gammaℝ 2 = 1/π`).
* **Imprimitive via `LFunction_changeLevel`, not a custom Euler product.**
  Mathlib has the identity; the only new input is the factorwise
  nonvanishing `eulerFactor_ne_zero_of_mem_strip`
  (`|χ₀(p) p^{-s}| = p^{-Re s} < 1` in the strip).
* **Bridge via `Finset.ext`, not `toFinset` congruence.** The Spec and
  N-file counting functions are `toFinset`s of the *same set* under
  different finiteness proofs; equality is proved by `Finset.ext` +
  the membership lemmas (`zerosUpTo_mem`, `zerosUpToN_mem`,
  `zetaZerosUpTo_mem`), never by reasoning about `toFinset` itself.
* **`NeZero χ.conductor` is an instance binder.** `LZeros`/`LFunction`
  at level `χ.conductor` need a `NeZero` instance; lemmas about
  `χ.primitiveCharacter` take `[NeZero χ.conductor]` as a binder and
  callers supply it with
  `have : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩`.
* **K = 30 again** for `zetaXi_circle_bound` (same numerology as
  `circle_bound`: the `(T+4)·log(3(T+4))` gamma-shift term needs it;
  the strip case needs only `211·T²`). The bound is stated with
  `log T` (the `N = 1` case); `Spec` upgrades to `log (N·T)` via
  `log T ≤ log (N·T)`.

## 4. Scratch validation (all in `/tmp`, deleted-or-ephemeral, not deliverables)

* `zeta-scratch1.lean` — 6 errors. Fixes, all applied:
  - `Gammaℝ 2`: `norm_num` leaves `↑π ^ (-1) = (↑π)⁻¹` unsolved;
    fix is `rw [e, Complex.cpow_neg_one]` with `e : -(2:ℂ)/2 = -1`.
  - `riemannZeta_two` unknown: missing import (needs
    `HurwitzZetaValues`, not transitively imported).
  - `linarith` over ℂ fails (ℂ is not ordered): use
    `linear_combination -h` for the `completedRiemannZeta₀ 2` value.
  - `Complex.cpow_ne_zero_of_ne_zero` does not exist: prove
    `0 < ‖p ^ (-ρ)‖` via `norm_cpow_eq_rpow_re_of_pos` + `rpow_pos`.
  - `NeZero χ.conductor` must be an instance binder in the *statement*
    (the statement itself mentions `LZeros χ.primitiveCharacter`).
  - `rw [h] at hρ.2.2` is a parse error (location must be a single
    hypothesis): destructure with `obtain` first.
* `zeta-scratch2.lean` — 3 errors left, all in the `ζ(2)` value
  computation: `HurwitzZeta.riemannZeta_two` is the wrong qualification
  (root namespace, see §2); the `rw [← h]` for `completed₀ 2` must be
  `linear_combination -h`. Probes 4 (Euler factor) and 5 (`LZeros`
  equality with the primitive character) passed.
* `zeta-scratch3.lean` — 5 errors. Fixes:
  - `rw [eq_div_iff hγ] at h` must run *before* `rw [hγv] at h`
    (after the value rewrite, `Gammaℝ 2` no longer occurs in `h`).
  - `div_le_div_of_nonneg_left` gives `1/‖1-s‖ ≤ 1/1`, not `≤ 1`:
    use `one_div_le_one_div_of_le` + `simpa`.
  - `add_le_add_right` has the swapped argument order in this rev
    (same trap as in the circle-bound burner): use `linarith` with the
    `norm_add_le` facts.
  - `fun_prop` cannot prove `Differentiable ℂ zetaXi` (no fun_prop
    entry for `completedRiemannZeta₀`): explicit term with
    `differentiable_id.mul/sub`, `differentiable_completedZeta₀`.
  - Probe 7b (`zetaXi` zeros ↔ ζ zeros in the strip) passed.
* `zeta-scratch4.lean` — 2 errors, both "`ring` after `field_simp`:
  no goals" (field_simp already closes the `ζ(2)` computation):
  drop the trailing `ring`. Everything else passed, including the
  Phragmén–Lindelöf strip bound for `completedRiemannZeta₀` (probe 8).

## 5. `ZetaZeroCounting.lean` — chunk-by-chunk checks

* Chunk 1 (Euler factor, `LZeros_eq_primitiveCharacter`, ζ finiteness,
  `zetaXi` + value + differentiability + zero-iff): first check failed
  at `LZeros_finite_of_isCompact_one` — `rw [conductor_one] at h`
  fails with "motive is not type correct": the `NeZero (conductor 1)`
  instance in `h`'s type depends on the rewritten term. Fix:
  never rewrite the conductor index; prove the value-level
  `LFunction_one_eq_zero_iff_of_mem_strip` from
  `LFunctionTrivChar_eq_mul_riemannZeta` + factor nonvanishing, then
  `LZeros_one_eq` by `ext` + constructor. Re-check exit 0 (8 s).
* Chunk 2 (`completedRiemannZeta₀` boundary/strip/`Re > 2` bounds):
  exit 0 first try (13 s).
* Chunk 3 (`zetaXi_circle_bound`, K = 30): 1 error — inner
  `mul_le_mul`'s `0 ≤ Real.pi ^ 2` side goal is not provable by
  `norm_num` (π is opaque); fix is `by positivity`. Re-check exit 0
  (36 s).
* Chunk 4 (ζ Jensen assembly: `zetaZerosUpTo`/`zetaZeroCount`,
  divisor lemmas, `zetaZeroCount_le_of_circleBound`,
  `zetaZeroCount_bound_of_circleBound`, `zeroCount_bound_zeta`):
  exit 0 first try (26 s).

## 6. `Spec.lean` assembly and final checks

* `lake build ExplicitFormulaCore.ZetaZeroCounting ExplicitFormulaCore.ZeroCounting`
  → exit 0 (3728 jobs).
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0** (24 s).
  Only warnings: the 5 remaining `declaration uses 'sorry'` warnings
  for the (Z)/(E)/(Bach) targets, plus one `haveI` linter warning at
  the `NeZero χ.conductor` line. Fixed by using `have` (the instance
  is still found by typeclass search); `lake build ExplicitFormulaCore.Spec`
  → exit 0, re-check → exit 0, no `haveI` warning.
* `#print axioms` (via `/tmp/axioms-n.lean`, after the Spec build,
  exit 0), verbatim:
  ```
  'ExplicitFormulaCore.zeros_finite_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroCount_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroCount_bound_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zetaXi_circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.LZeros_eq_primitiveCharacter' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.LZeros_finite_of_isCompact_one' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroCount_bound_nonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  No `sorryAx` anywhere.
* `lake build` (full root) → exit 0 — the `Basic.lean` change
  (added `LZeros`) did not break `Chebyshev`/`Continuity`/`Perron`.
* Spec sorry count: **5 sorry terms remain**, at lines 171, 184, 195,
  203, 214 (`zeroSum_tsum_bound`, `explicitFormula_truncated`,
  `smoothed_explicit_bound`, `bach_lemma1_part3`,
  `bach_lemma1_part4`). (`grep -c sorry` on `Spec.lean` is 9 because
  it also counts the word in the header/doc comments.) No `admit`
  anywhere in `Basic`/`Spec`/`ZeroCounting`/`ZetaZeroCounting`;
  `ZetaZeroCounting.lean` has no sorry terms (its 2 `sorry` grep hits
  are doc text: "Nothing here is a `sorry`" and "`sorryAx`-free").
* `git status`: modified `Basic.lean` (+7), `Spec.lean` (+83/−13),
  `ZeroCounting.lean` (−1 import + comment updates); new file
  `ExplicitFormulaCore/ZetaZeroCounting.lean` (907 lines). All
  uncommitted, as instructed. `ExplicitFormulaCore.lean` (root) NOT
  modified — adding `ZetaZeroCounting` (and `Spec`) to the root is the
  coordinator's wiring decision.

## 7. What remains (not this burner)

* The 5 remaining `Spec` sorries: (Z) `zeroSum_tsum_bound`,
  (E) `explicitFormula_truncated` + `smoothed_explicit_bound`,
  (Bach) `bach_lemma1_part3` + `bach_lemma1_part4` — all now have (N)
  available as an input.
* Root wiring: whether `ZetaZeroCounting` (and `Spec`) join
  `ExplicitFormulaCore.lean`'s import list.
* The `zetaXi` machinery is ζ-specific; a future sharpening (e.g. a
  uniform `K = 3` via Stirling, or a shared Jensen-assembly
  abstraction over `completedLFunction`/`zetaXi`) is not needed for
  the core.
