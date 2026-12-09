# Trace — 3CORE-2 residue burner (E-TRACE-RES)

Date: Dec 9, 2026. Burner: residue (explicit-formula core).
Working tree: branch `3core-2/multiplicity` (commit `0a9db6b`, pushed).
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
`lake` is NOT on default PATH; use `export PATH="$HOME/.elan/bin:$PATH"`.

## Deliverable

- `ExplicitFormulaCore/Residue.lean` (1494 lines) — the ONLY file modified
  (plus this trace). No other file touched; `ZetaBound.lean` (parallel
  burner) untouched; no git checkout/branch/commit/push commands run.
- Verification command (run from the repo root):
  ```
  cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
  export PATH="$HOME/.elan/bin:$PATH"
  timeout 900 lake env lean ExplicitFormulaCore/Residue.lean > /tmp/res9.log 2>&1
  echo "exit=$?"; cat /tmp/res9.log
  ```
  Final output (`/tmp/res9.log`): `exit=0`, no errors, no warnings except
  the pre-existing `manifest out of date: git revision of dependency
  'mathlib' changed` warning (unrelated to this file).

## Verdict — CONDITIONAL REDUCTION, not a full proof

The target def `smoothedExplicitResidueGapCorrected χ` is **not** proved
unconditionally. What is proved (Lean exit 0, standard axioms only) is the
sharpest conditional reduction available in one session:

```
smoothedExplicitResidueGapCorrected_of_identities (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine)
    (hR : rectangleResidueIdentity χ) (hG : logDerivLeftHalfPlaneBound χ) :
    smoothedExplicitResidueGapCorrected χ
```

Two exact analytic inputs remain as `Prop` defs in the same file:

* `(G)` `logDerivLeftHalfPlaneBound χ` — the `(L'/L)` growth bound
  `O(log²(N(|t|+2)))` on the vertical lines `Re s = -(M+1/2)` (all
  `M : ℕ`, `t : ℝ`), plus nonvanishing of `L` on those lines, plus a
  sequence `Tₙ → ∞` with `(n:ℝ) ≤ Tₙ`, avoiding all zero ordinates,
  carrying the horizontal bound `O(log²(N(Tₙ+2)))` for
  `σ ∈ [-(n+1/2), 2]`. The nonvanishing clause is essential: Lean's
  totalized division makes a bare `(L'/L)` bound vacuous at zeros, and
  continuity of the integrand on the far-left line needs `L ≠ 0` there.
  Route to (G): functional equation (`completedLFunction_one_sub`,
  exists in Mathlib) + the proved digamma bound (`digamma_bound`,
  `C = 10`) + the proved `(L'/L)` bound at `Re s ≥ 2`
  (`logDeriv_bound_re_two` pattern). Not attempted here.
* `(R)` `rectangleResidueIdentity χ` — the finite-rectangle residue
  identity for the Perron integrand on `[-(M+1/2), 2] × [-T, T]`:
  the four-term boundary integral equals `2πi · (archimedeanResidue
  χ x M − ∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ)`. Route to
  (R): subtract the principal parts at the finitely many poles in the
  rectangle (nontrivial zeros, `s = 0`, the trivial zeros, `s = -1`),
  apply the rectangle Cauchy theorem
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
  exists in Mathlib) to the corrected function, and add back the
  single-pole computation `boundary_rect_inv_sub_eq_two_pi_I` (proved
  in `ExplicitFormula.lean`). This Mathlib rev has NO general residue
  theorem — only circle-integral Cauchy formulas plus the rectangle
  zero-integral above. The trivial-zero classification for Dirichlet
  `L`-functions does not exist in this Mathlib rev. Not attempted here.

When (R) and (G) are proved, the assembly gives the target, and the
already-proved `smoothed_explicit_bound_exp2_of_corrected_gaps` in
`Multiplicity.lean` gives the Spec exponent-2 bound for `χ ≠ 1`.
GRH enters only as the explicit hypothesis `GRHZerosOnLine`
(used for the proved summability `zeroSumMultiplicityBoundGap_of_GRH`).
Nothing here is claimed ZFC-unconditional.

## Route

Contour shift of the smoothed Perron integral to `Re s → −∞`, via the
per-`n` rectangle identity at `(M, T) = (n, Tₙ)` and `n → ∞`:

1. `(R)` rearranged: `i·Pₙ = 2πi·(Aₙ − Sₙ) − (H₋ₙ − H₊ₙ) + i·Lₙ`,
   where `Pₙ` is the right truncated vertical integral, `Lₙ` the left
   truncated vertical integral, `H±ₙ` the horizontal integrals, `Aₙ`
   the archimedean residue, `Sₙ` the finite zero sum.
2. Limits: `Pₙ → P` (real-height truncation lemma, new);
   `Lₙ → 0` (dominated convergence + majorant tail, far-left
   vanishing via the `‖s‖‖s+1‖ ≥ (1/4)(1+t²)` denominator bound —
   works even at `x = 1`, where the `x^(−M)` decay does not help);
   `H±ₙ → 0` (length grows like `n`, bound
   `O((n/Tₙ)·(log²(Tₙ)/Tₙ))` with `log²(T)/T → 0`, proved as
   `tendsto_log_sq_div_atTop` via
   `Real.tendsto_pow_log_div_mul_add_atTop`; the shift `n ↦ n+1`
   keeps `Tₙ ≥ 1`); `Aₙ → archimedeanLimit χ x`;
   `Sₙ → ∑' ρ, zeroSumMultTerm χ x ρ` (finite-set exhaustion).
3. `tendsto_nhds_unique` identifies the two limits of `i·Pₙ`, giving
   `P = 2π·(A_∞ − S_∞)` after cancelling `i`; the smoothed Perron
   formula (`smoothedPerron`) gives `ψ = (1/(2π))·P = A_∞ − S_∞`,
   hence `‖ψ + ∑' ρ‖ = ‖archimedeanLimit‖ ≤ C·log (N x)`
   (`archimedeanLimit_bound`). Summability is the proved
   `zeroSumMultiplicityBoundGap_of_GRH`.

## What is proved in the file (all exit 0, standard axioms only)

* Stage 0 — defs: `(G)` `logDerivLeftHalfPlaneBound`, `logDerivConstTermZero`
  / `logDerivConstTermMinusOne`, `trivialZeroTerm`, `archimedeanResidue`,
  `archimedeanLimit`, `zerosInRect` (+ `zerosInRect_finite`,
  `zerosInRect_mem`), `(R)` `rectangleResidueIdentity`.
* Stage 1 — kernel estimates + archimedean bound: `perronKernel_norm_le`,
  `perronIntegrand_norm_le_of_logDeriv_le`, `sum_range_one_div_sq_le`,
  `trivialZeroTerm_norm_le`, `trivialZeroSum_norm_le`,
  `archimedeanResidue_bound` (needs `χ ≠ 1`, `N ≥ 2`).
* Stage 2 — `trivialZeroTerm_summable`,
  `archimedeanResidue_tendsto_limit`, `archimedeanLimit_bound`,
  `finiteZeroSum_tendsto_tsum`.
* Stage 3 — far-left vertical integral:
  `perronIntegrand_norm_le_re_neg` (pointwise + majorant),
  `continuous_perronIntegrand_re_neg` (needs (G) nonvanishing;
  `s = 0` and `s = -1` are not on the line since `Re s = -(M+1/2)` is
  a half-integer — the `s = -1` case needs the integrality argument:
  from `Re = 1/2 − M = 0` get `(M:ℝ) = 1/2`, then `2*M = 1` in `ℕ`,
  `omega`), `perronIntegrand_integrable_re_neg`,
  `perron_integral_bound_re_neg`, `perronIntegrand_norm_le_re_neg_decay`,
  `farLeftIntegral_tendsto_zero` (DCT), `majorantTailIntegral_tendsto_zero`
  (filter DCT with indicators), `farLeftTruncIntegral_tendsto_zero`.
* Stage 4 — horizontal vanishing: `tendsto_log_sq_div_atTop`,
  `perronIntegrand_norm_le_horizontal_left`,
  `horizontalIntegral_bound_left`, `horizontalIntegral_tendsto_zero_left`.
* Stage 5 — assembly: `intervalIntegral_trunc_tendsto_of_integrable_real`
  (real-height truncation, mirroring the `ℕ`-indexed
  `intervalIntegral_trunc_tendsto_of_integrable` in `ExplicitFormula.lean`
  but with the filter DCT and an eventual set-integral conversion, since
  the conversion needs `T ≥ 0`), and
  `smoothedExplicitResidueGapCorrected_of_identities`.

## Axiom audit (from `/tmp/res9.log`)

```
'ExplicitFormulaCore.smoothedExplicitResidueGapCorrected_of_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.intervalIntegral_trunc_tendsto_of_integrable_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.farLeftTruncIntegral_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.horizontalIntegral_tendsto_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -n "sorry\|admit\|axiom" ExplicitFormulaCore/Residue.lean` hits only
line 37 (the comment "standard axioms only") and lines 1489–1492 (the
`#print axioms` commands themselves). Zero `sorry` / `admit` / `axiom`
in code.

## Lean error log — Stages 0–4 (from the working session)

Quirks verified firsthand (each cost at least one failed check):

* `Complex.norm_cpow_eq_rpow_re_of_pos hx0 s` — needs the `s` argument explicitly.
* `add_le_add_right` / `add_le_add_left` are SWAPPED vs usual naming:
  `add_le_add_left h c : a + c ≤ b + c` (adds on the right); use
  `add_le_add_right` to add on the left.
* `if_pos` / `if_neg` are deprecated → use `ite_eq_left` / `ite_eq_right`;
  `if_true` / `if_false` deprecated → `ite_true` / `ite_false`.
* `Finset.attachFinset` does NOT exist → use `Set.Finite.toFinset`.
* `Finset.le_sup` needs `OrderBot` — ℝ has none; use `Finset.single_le_sum`
  with `(f := ...)` given explicitly.
* `Finset.le_iff_subset` is deprecated (≤ on Finset is now syntactic
  equality with ⊆); `intro ρ hρ` works directly on a `s ≤ t` Finset goal.
* `le_of_tendsto_of_tendsto'` takes a ∀-bound, not an eventually-bound;
  use `le_of_tendsto_of_tendsto` with `≤ᶠ`.
* Implicit `χ` cannot be inferred in a bare `have h := theorem hx …`
  with no expected type — pass `(χ := χ)` explicitly. Same for implicit
  `M` in `perronIntegrand_norm_le_re_neg` — pass `(M := M)`.
* `rw` on an unfolded `if` fails with "did not find an occurrence"
  (decidability-instance mismatch between the two defs' `if`s) — use
  `simp only [hpar, ite_true]` / `simp only [hpar, ite_false]` instead.
* `simp` and `field_simp` often close the goal outright; a following
  `ring` then errors "No goals to be solved" — drop the `ring`.
* `Integrable`, `AEStronglyMeasurable`, `volume`, and the `∀ᵐ t ∂μ`
  notation need `MeasureTheory`: `open MeasureTheory` +
  `open scoped MeasureTheory`. The `∀ᵐ` notation is global `notation3`,
  but its binder type is a metavariable resolved by the body — a body
  containing `t * Complex.I` elaborates `t : ℂ` unless the binder is
  typed explicitly: use `∀ᵐ (t : ℝ) ∂volume, ...`.
* `Real.rpow_le_one_of_nonpos` does NOT exist →
  `Real.rpow_le_one_of_one_le_of_nonpos (hx : 1 ≤ x) (hz : z ≤ 0)`.
* `MeasureTheory.norm_integral_le_of_norm_le (hg : Integrable g μ)
  (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x)` — takes the *bound's* integrability,
  not f's measurability.
* `MeasureTheory.integral_add_compl (hs : MeasurableSet s)
  (hfi : Integrable f μ) : ∫ in s + ∫ in sᶜ = ∫`;
  `MeasureTheory.setIntegral_compl` needs its set pinned by a type
  ascription (else `measurableSet_Ioc`'s a/b can't be inferred).
* `intervalIntegral.integral_of_le (h : a ≤ b) :
  ∫ x in a..b, f x ∂μ = ∫ x in Ioc a b, f x ∂μ` (Ioc, not Icc).
* `intervalIntegral_trunc_tendsto_of_integrable (hf : Integrable f)` —
  ℕ-indexed only (this is why Stage 5 needs the real-height version).
* `MeasureTheory.tendsto_integral_of_dominated_convergence (bound)
  (F_measurable) (bound_integrable) (h_bound) (h_lim)` and
  `MeasureTheory.tendsto_integral_filter_of_dominated_convergence
  (bound) (hF_meas) (h_bound) (bound_integrable) (h_lim)` — pass `F`
  and `f` explicitly as named implicits to avoid unification timeouts
  (a 200000-heartbeat `whnf` timeout was observed at the DCT call in
  `farLeftIntegral_tendsto_zero` before this fix).
* `AEStronglyMeasurable.indicator` already returns the
  AEStronglyMeasurable — do NOT append `.aestronglyMeasurable`.
* `omit [NeZero N] in` does NOT parse in this Lean version when placed
  after a doc comment ("unexpected token 'omit'; expected 'lemma'") —
  it parses when placed BEFORE the doc comment (as in `Basic.lean`).
  For the unused-section-variable linter warning, use
  `set_option linter.unusedSectionVars false in` placed BEFORE the doc
  comment.
* Theorem binders must be declared before use: a hypothesis mentioning
  `n`/`T` placed before `{n : ℕ} {T : ℝ}` makes Lean auto-bind shadow
  copies (`n✝ : ℝ`, `T✝ : ℂ`).
* A `by ... : type` ascription inside a `rw [...]` list does not parse
  — hoist the proof out (e.g. `have hT0 : (0:ℝ) ≤ T := by linarith`).
* Bare `Nat.cast_nonneg n` as a tactic hint leaves its ring ambiguous
  (`IsOrderedRing ?m` stuck) — ascribe it, e.g.
  `have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n`.
* `tendsto_const_nhds`'s constant must be pinned by a type ascription
  on the `have`; `tendsto_const_div_atTop_nhds_zero_nat`'s constant
  must be passed explicitly.
* `tendsto_of_tendsto_of_tendsto_of_le_of_le'` needs `f`/`g`/`h` given
  explicitly when used with `refine` + holes, else "don't know how to
  synthesize implicit argument `h`".
* `simpa only [Function.comp_apply, ...]` does NOT unfold an unapplied
  `∘` — use `h.congr (fun T => by simp only [Function.comp_apply,
  one_mul, add_zero])` instead.
* A `calc` step's LHS must match the previous term's association exactly
  (e.g. `(a + 5/2) * (C * log² * x² / T²)` vs
  `((a + 5/2) * C) * log² * x² / T²` are different terms).
* `hG` is consumed by `obtain ... := hG`; keep a copy
  (`have hG' := hG`) if sub-lemmas still need `hG`.

## Lean error log — Stage 5 (this session)

### Run 1 (`/tmp/res6.log`, exit 1) — refactor mistakes

The Stage 3(g)/Stage 4 `∃ T` statements were refactored to take `T` as an
explicit argument (the assembly needs ONE shared sequence), using `-`
patterns in `obtain` and destructuring `hG` in the assembly. Verbatim:

```
ExplicitFormulaCore/Residue.lean:1227:24: error(lean.unknownIdentifier): Unknown identifier `hTbound`
ExplicitFormulaCore/Residue.lean:1275:24: error(lean.unknownIdentifier): Unknown identifier `hTbound`
ExplicitFormulaCore/Residue.lean:1395:54: error(lean.unknownIdentifier): Unknown identifier `hG`
ExplicitFormulaCore/Residue.lean:1403:57: error(lean.unknownIdentifier): Unknown identifier `hG`
ExplicitFormulaCore/Residue.lean:1404:57: error(lean.unknownIdentifier): Unknown identifier `hG`
```

Fixes: (a) the `-` patterns in `obtain` did not leave `hTbound` bound
(observed; the trailing-`-` version in Stage 3(g) had no such error, the
mid-pattern `-` in Stage 4 did) — replaced with underscore-prefixed
names (`_hbound`, `_hnonvan`, `_T`, …), which the unused-variables
linter exempts; (b) `obtain ... := hG` consumes `hG`, so the assembly
keeps a copy (`have hG' := hG`) and obtains from the copy.

### Run 2 (`/tmp/res7.log`, exit 1) — two-T mismatch + consumed copy

Verbatim:

```
ExplicitFormulaCore/Residue.lean:1227:24: error: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been reached
ExplicitFormulaCore/Residue.lean:1194:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached
ExplicitFormulaCore/Residue.lean:1396:54: error(lean.unknownIdentifier): Unknown identifier `hG'`
ExplicitFormulaCore/Residue.lean:1404:57: error(lean.unknownIdentifier): Unknown identifier `hG'`
ExplicitFormulaCore/Residue.lean:1405:57: error(lean.unknownIdentifier): Unknown identifier `hG'`
ExplicitFormulaCore/Residue.lean:1352:8: error: (kernel) unknown constant 'ExplicitFormulaCore.horizontalIntegral_tendsto_zero_left'
```

Diagnosis: the 1227 `isDefEq` timeout is the two-T mismatch. In the
refactored Stage 4, `T` is a theorem argument, but `hTbound` obtained
from `hG` is about `hG`'s *internal* sequence `_T`, not the argument
`T`. The call `horizontalIntegral_bound_left χ hC hx (hT1 n)
(fun σ hσ1 hσ2 => hTbound (n + 1) σ hσ1 hσ2)` then asks the unifier to
identify `T (n+1)` with `_T (n+1)` inside the large `LFunction`
expressions, which times out instead of failing fast (the unifier
unfolds `LFunction` looking for a match). The 1194 `whnf` timeout and
the 1352 kernel error are cascades of the same failure (the theorem
did not elaborate, so the assembly's reference to it is an unknown
constant). The `hG'` errors: `obtain ... := hG'` consumes `hG'` too,
so the later calls must use the original `hG`, not the copy.

Fix: Stage 4 no longer takes `hG` at all. It takes `C`/`hC` and the
horizontal bound `hTbound` as explicit hypotheses *about the argument
`T`*:

```
theorem horizontalIntegral_tendsto_zero_left (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    {x : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N)
    (T : ℕ → ℝ) (hTlim : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTn : ∀ n : ℕ, (n : ℝ) ≤ T n)
    (hTbound : ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2) : ...
```

In the assembly, `T`, `hTlim`, `hTn`, `hTbound`, `CG`, `hCG` all come
from the single `obtain` on the `hG` copy, so they are about the same
sequence; the calls are
`horizontalIntegral_tendsto_zero_left χ hCG hx hN1 T hTlim hTn hTbound`
and `farLeftTruncIntegral_tendsto_zero χ hχ hG hx hN1 T hTlim hTn`
(`hG` itself stays alive because the obtain consumed the copy).
Stage 3(g) has no two-T problem: the pieces it obtains from `(G)`
(`C`, `hC`, the vertical bound) are `T`-independent, and its
integrability call takes `hG` whole.

### Run 3 (`/tmp/res8.log`, exit 0) — green

Full-file check exit 0, no errors, no warnings (only the pre-existing
manifest warning). Run 4 (`/tmp/res9.log`, exit 0) adds the
`#print axioms` audit quoted above.

## What remains

1. Prove `(G)` `logDerivLeftHalfPlaneBound χ`: functional equation +
   digamma bound (`C = 10`) + `(L'/L)` bound at `Re s ≥ 2`. The
   vertical bound, the nonvanishing on the half-integer lines, the
   zero-avoiding sequence `Tₙ`, and the horizontal bound are all
   packaged in the one def; the sequence construction (choose `Tₙ`
   between consecutive zero ordinates, using that zeros are discrete)
   is the fiddliest part.
2. Prove `(R)` `rectangleResidueIdentity χ`: needs the rectangle
   residue machinery (principal-part subtraction + the rectangle
   Cauchy theorem + `boundary_rect_inv_sub_eq_two_pi_I`) and the
   trivial-zero classification for Dirichlet `L`-functions, which does
   not exist in this Mathlib rev. The residue *values* are already
   stated explicitly as `archimedeanResidue`.
3. Then the coordinator wires
   `smoothedExplicitResidueGapCorrected_of_identities` into
   `smoothed_explicit_bound_exp2_of_corrected_gaps` (already proved in
   `Multiplicity.lean`) to get the Spec exponent-2 bound for `χ ≠ 1`.
   Note the publication gate: (R) and (G) are GRH-independent analytic
   inputs, but the assembly as a whole is GRH-conditional (summability
   via `zeroSumMultiplicityBoundGap_of_GRH`), so the resulting
   exponent-2 bound is a GRH-conditional result, not an unconditional
   submission.
