# P3 trace — VerticalIntegrable on Re s = -2 (P3') (burner 3CORE-2, Dec 8, 2026)

## Lean setup (established this burn)

- Repo checkout `~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`
  is the `Svyable/explicit-formula-core` repo (main `16c1ceb`); lakefile +
  toolchain `v4.35.0-rc2` + lake-manifest.json committed.
- No `.lake` in the checkout. Working invocation: symlink the package
  checkouts from the erdos-514 project into `.lake/packages/`:
  `mathlib batteries Qq aesop proofwidgets Cli plausible LeanSearchClient
  importGraph` → `~/workspace/erdos-cook/erdos-514/.lake/packages/<pkg>`.
  The erdos-514 mathlib checkout is exactly rev `0653561`, matching the
  core manifest, and its `.lake/build` holds prebuilt Mathlib oleans, so
  no Mathlib rebuild is needed. (`.lake/` is gitignored.)
- Verified: `lake env lean ExplicitFormulaCore/Basic.lean` → exit 0,
  `BASIC_GREEN` (62s; only warning is "manifest out of date: git revision
  of dependency 'mathlib' changed" — harmless, the checkout rev matches
  the manifest; `lake` wants `lake update mathlib`, which is not run on
  this cell).
- `lake build` compiles the core lib (Basic/Chebyshev/Continuity + root)
  into `.lake/build`; then `lake env lean ExplicitFormulaCore/VerticalIntegrable.lean`
  checks the new file against the built `ExplicitFormulaCore.Basic` olean.
- ONE Lean job at a time on this cell; all checks run detached.

## Mathlib lemma names verified firsthand (rev 0653561)

- `Complex.VerticalIntegrable (f : ℂ → E) (σ : ℝ) (μ := by volume_tac) : Prop`
  `:= Integrable (fun y ↦ f (σ + y * I)) μ`
  (`Mathlib/Analysis/MellinTransform.lean:86`). `mellin` is root-namespace.
- `DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ) (hs : 1 < s.re) :
  LSeriesSummable (↗χ * ↗Λ) s` (`NumberTheory/LSeries/Dirichlet.lean:400`).
  `↗f` is notation for `fun n : ℕ ↦ (f n : ℂ)` — identical to the
  coefficient lambda in `Basic.lean`'s `neg_logDeriv_LFunction_eq`.
- `LSeries.norm_term_eq (f) (s) (n) : ‖term f s n‖ = if n = 0 then 0 else
  ‖f n‖ / n ^ s.re` (`NumberTheory/LSeries/Basic.lean`). This is what makes
  the norm-tsum `t`-independent: `(2 + it).re = 2`.
- `norm_tsum_le_tsum_norm (hf : Summable fun i => ‖f i‖)`; `summable_norm_iff`.
- `integrable_inv_one_add_sq : Integrable fun (x : ℝ) ↦ (1 + x ^ 2)⁻¹`
  (root namespace, `Analysis/SpecialFunctions/ImproperIntegrals.lean:274`).
- `Measurable.tsum` (via `to_additive` on `Measurable.tprod`,
  `MeasureTheory/Constructions/Polish/Basic.lean:1036`).
- `continuous_const_cpow (z : ℂ) [NeZero z] : Continuous fun s : ℂ ↦ z ^ s`
  (root namespace, `Analysis/SpecialFunctions/Pow/Continuity.lean:139`).
- `Complex.normSq_eq_norm_sq`, `Complex.normSq_apply`
  (`normSq z = z.re * z.re + z.im * z.im`).
- `Real.sqrt_le_sqrt`, `Real.mul_self_sqrt`, `Real.sqrt_sq`.
- `Measurable.const_div`, `Complex.continuous_ofReal`,
  `Integrable.mono'`, `Integrable.congr`, `Integrable.const_mul`,
  `neg_div` (see note below — swapped args), `inv_anti₀`, `gcongr`
  (for `a / d ≤ c / b` and `b⁻¹ ≤ a⁻¹`).
- NOT present at this rev (unknown identifiers, micro-tested):
  `div_le_div`, `div_le_div_iff`, `inv_le_inv_of_le`, `inv_le_inv_of_le₀`.
  Use `gcongr` / `inv_anti₀` / `one_div_le_one_div_of_le` instead.

## Design notes (corrected form — see CORRECTION section below)

- (P1') hypothesis stated exactly as in `PerronAssembly.lean`:
  `-(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`
  for `s.re < -1`, with the negation outside the inner quotient.
  `Basic.lean`'s `neg_logDeriv_LFunction_eq` has `(-deriv) /
  LFunction`; bridge is `rw [← neg_div]` inside `hval` (NOT
  `simp only [neg_div]` — that pushes the negation outward; see the
  `neg_div` note below).
- Measurability goes through the `LSeries` tsum (`Measurable.tsum` +
  per-term continuity), NOT through continuity of `deriv (LFunction χ)`,
  which would need `ContDiff` machinery on the half-plane. The denominator
  `(-2+it)(-3+it)` is continuous, hence measurable.
- `logDerivBound χ` is defined as the `tsum` of term-norms at `s = 2`
  (a fixed real number, finite by absolute convergence); no explicit
  numeric constant is attempted — the assembly only needs *some* finite
  uniform bound.

## Check log

- `lake build` — builds Basic/Chebyshev/Continuity + root. EXIT 0
  (3637 jobs, ~15s; Mathlib oleans reused from the erdos-514 checkout).
- OLD-FORM file check (`lake env lean ExplicitFormulaCore/VerticalIntegrable.lean`,
  σ = 2 form): **FAILED — 6 errors, no exit 0.** Nothing from the old
  form counts as proved.
  Errors (all in the old file, since superseded):
  1. `norm_LSeries_twist_vonMangoldt_le`, tsum_congr step: after
     `rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre]` the goal was
     `(if n = 0 then 0 else ‖f n‖ / ↑n ^ 2) = if n = 0 then 0 else
     ‖f n‖ / ↑n ^ Complex.re 2` — `rw`'s auto-`rfl` (reducible
     transparency) could not close `(2:ℂ).re = 2`. Fix: prove
     `((2:ℂ)).re = 2` explicitly (micro-tested; see below) and rewrite it.
  2. `norm_sq_two_add_mul_I` / `norm_sq_three_add_mul_I`: `simp` left
     `2 * 2 + t * t = 4 + t ^ 2` / `3 * 3 + t * t = 9 + t ^ 2` unsolved.
     Fix: `simp` then `ring`.
  3. `norm_inv_kernel_le`: `inv_le_inv_of_le` is an unknown identifier
     at this rev. Fix: `inv_anti₀` (micro-tested).
  4. `measurable_LSeries_twist_vonMangoldt`: `rw [LSeries.term_of_ne_zero hn]`
     failed under the `fun t => …` binder ("did not find pattern").
     Fix: `simp only [LSeries.term_of_ne_zero hn]`.
  5. `verticalIntegrable_mellin_chebPsiSmooth_of_mellin_eq`, `hval`:
     after `rw [hP1 _ hre, neg_div]` the `neg_logDeriv_LFunction_eq`
     pattern `(-deriv)/L` was not found — the `-(deriv/L)` in hP1's RHS
     parses with the negation OUTSIDE the whole quotient, so a single
     `rw [neg_div]` did not normalize it (rw rewrites the outermost
     match first). Fix: `simp only [neg_div]` (rewrites repeatedly).
  6. Unused-variable warnings: `[NeZero N]` unused in
     `logDerivBound_nonneg`, `summable_norm_term_twist_vonMangoldt`.
     Fix: `omit [NeZero N] in` (as in Basic/Chebyshev).
  Also found while fixing: `Integrable.mono'` bounds `‖f a‖ ≤ g a`
  (no norm on the RHS `g`, which must be real-valued) — the dominating
  function `logDerivBound χ * (1 + t²)⁻¹` is real-valued, so the final
  calc step targets `g t` directly, not `‖g t‖`; the `hrhs` rewrite
  first written was wrong and was removed before the check.

- `((2:ℂ)).re = 2`: `rfl` ✓ (also `norm_num`, `simp`).
- `(↑(-2:ℝ) : ℂ) = (-2:ℂ)`: `norm_cast` ✓, `simp` ✓; `push_cast` ✗
  (leaves `-2 = -2` unsolved — do NOT use `push_cast` for this cast).
- `(2 - ↑t * I).re = 2`, `(↑(-2:ℝ) + ↑t * I).re = -2`: `by simp` ✓.
- `inv_le_inv_of_le` ✗ unknown, `inv_le_inv_of_le₀` ✗ unknown,
  `div_le_div` ✗ unknown, `div_le_div_iff` ✗ unknown at this rev.
  Working replacements (micro-tested): `inv_anti₀ h hle` for
  `b⁻¹ ≤ a⁻¹`; `gcongr` for `a / d ≤ c / b` (needs the `≤` facts and
  the positivity facts as local hypotheses) and for `b⁻¹ ≤ a⁻¹`;
  `one_div_le_one_div_of_le` also works (via `inv_eq_one_div`).

## Rewrite for P3' (Dec 8, ~19:52 CT)

File rewritten in full for the corrected target. Changes vs the old file:
- Uniform bound generalized to any `s` with `s.re = 2`
  (`norm_LSeries_twist_vonMangoldt_le_of_re_eq_two`); the old
  `(2 + t·i)`-specific version is gone (its content is the `s = 2 - it`
  instance now). `tsum_congr` step fixed with `h2re : ((2:ℂ)).re = 2 := rfl`.
- Kernel factors `(-2+it)(-3+it)`; `simp` + `ring` for the `normSq`
  computations; `inv_anti₀` for the inverse bound.
- Measurability on the line `2 - it`; `simp only [LSeries.term_of_ne_zero hn]`
  instead of `rw` under the binder.
- Assembly: `verticalIntegrable_mellin_chebPsiSmooth_neg_two`, conditional
  on (P1') in the assembly file's exact form; `rw [← neg_div]` for the
  negation-form bridge (see `neg_div` note below); `gcongr` for the
  division bound (with `hC := logDerivBound_nonneg χ` in context); `hval`
  stated with the coerced point `↑(-2:ℝ) + ↑t * I` so the final
  `Integrable.congr` transfer is syntactic.
- `open MeasureTheory` added at the top: without it, `Integrable`,
  `Integrable.mono'`, `Integrable.congr` are unknown identifiers.
  (The old file lacked it too — its check output was truncated by
  `head -60`, so those errors were not seen; the old file had more
  than the 6 listed errors.)
- Check: (pending) `lake env lean ExplicitFormulaCore/VerticalIntegrable.lean`.
- (pending) `#print axioms` output for the four main lemmas.
- Second check (after `rw [← neg_div]` + `open MeasureTheory` fixes):
  only ONE error left — the `gcongr` division bound left side goal
  `hdb : 1 + t² ≤ ‖-2+it‖ * ‖-3+it‖` unsolved. Cause: `gcongr` wants
  the denominator bound in product-of-norms form, but `hden` was
  stated as `1 + t² ≤ ‖(-2+it)(-3+it)‖` (norm of product). Fix: state
  `hden` in the product-of-norms form directly (drop the `rw [norm_mul]`
  in its proof; the calc already ends at the product form).

## Final check — GREEN (Dec 8, ~19:56 CT)

`lake env lean ExplicitFormulaCore/VerticalIntegrable.lean`: **EXIT 0,
no errors, no warnings** (8.7s; only the benign manifest-out-of-date
warning). No `sorry` / `admit` / custom axioms anywhere in the file
(grep confirms: only the words "sorry-free" in a comment and the
`#print axioms` lines).
`#print axioms` output (all standard only):
- `verticalIntegrable_mellin_chebPsiSmooth_neg_two`: [propext, Classical.choice, Quot.sound]
- `norm_LSeries_twist_vonMangoldt_le_of_re_eq_two`: [propext, Classical.choice, Quot.sound]
- `norm_inv_kernel_le`: [propext, Classical.choice, Quot.sound]
- `measurable_LSeries_twist_vonMangoldt_sub`: [propext, Classical.choice, Quot.sound]
Interface check: the `hP1` hypothesis text is character-for-character
identical to `PerronAssembly.smoothedPerron_conditional`'s `hP1`
(verified by `diff` — only difference is the trailing ` :` closing
my binder vs the assembly's next binder), and the conclusion is
exactly the assembly's `hP3`:
`Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ)`.
So the coordinator's one-line application typechecks as soon as (P1')
is proved. Nothing committed or pushed; files left in the working
tree (`VerticalIntegrable.lean`, `P3-TRACE.md`); `Spec.lean`,
`Basic`/`Chebyshev`/`Continuity` untouched; no `Perron.lean` written.

## `neg_div` — the negation-form bridge (micro-tested Dec 8, ~19:54 CT)

- `-(a / b) / c` parses as `(-(a / b)) / c` (negation binds to the
  parenthesized quotient, NOT over the whole `/ c`). Micro-tested:
  `h : -(a/b)/c = 0` does NOT have type `-((a/b)/c) = 0`, but DOES
  have type `(-(a/b))/c = 0`.
- `neg_div : -b / a = -(b / a)` — arguments SWAPPED relative to the
  name's suggestion. So `simp only [neg_div]` pushes a negation
  OUTWARD over a division (`(-x)/y ↦ -(x/y)`), which is the WRONG
  direction here: in `hval` it rewrote `(Neg (deriv/L))/den` to
  `Neg ((deriv/L)/den)`, after which `neg_logDeriv_LFunction_eq`
  could not find its `(-deriv)/L` pattern. The correct bridge is
  `rw [← neg_div]`, which pulls the negation inside:
  `-(deriv/L) ↦ (-deriv)/L`. Do NOT "fix" this back to `simp only`.

## CORRECTION (Dec 8, ~19:48 CT) — old P3 form is FALSE

Per the assembly burner (`ExplicitFormulaCore/PerronAssembly.lean`,
`research/PERRON-ASSEMBLY-NOTES.md`): `MellinConvergent (chebPsiSmooth χ) 2`
is false (`‖f t‖ ~ t`, so the Mellin integrand at σ = 2 is ~t²); the
Mellin integral converges absolutely only for `Re s < -1`. The brief's
P1/P3 at σ = 2 are false for Mathlib's `mellin`. Corrected targets:
- **P1'**: `∀ s, s.re < -1 → mellin (chebPsiSmooth χ) s =
  -(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`.
- **P3'**: `Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ)`.
- Assembly inverts at σ = -2, substitutes `t ↦ -t`, recovers exactly
  `Spec.smoothedPerron` (spec statement itself unchanged).
What carries over from the old file: the uniform-bound argument
(generalized below to any `s` with `s.re = 2` — the assembly evaluates
`L'/L` at `2 - it`), the kernel-bound argument (factors now
`(-2+it)(-3+it)`), the measurability argument (line now `2 - it`),
the `Integrable.mono'` + `Integrable.congr` assembly shape.
What does NOT carry over: the σ = 2 statement, the old P1 hypothesis
form, the old kernel factors `(2+it)(3+it)` in the assembly (they
reappear only after the `t ↦ -t` substitution, inside the assembly
file, not here).
