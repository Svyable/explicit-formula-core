# Trace — 3CORE-2 residue rework (E-TRACE-RES-REWORK)

Date: Dec 9, 2026. Burner: residue-rework (explicit-formula core).
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
`lake` is NOT on default PATH; use `export PATH="$HOME/.elan/bin:$PATH"`.
No git commands run in this session (per task constraints).

## Tree state (as found)

Branch is `3core-2/good-height` (commit `29130ab`, "logDerivBoundAtGoodHeight
proved"), NOT the `3core-2/rectangle-poles-e2` / `0511e1c` named in the task —
the tree moved since the task was written. All inputs below are present
and committed, with oleans in `.lake/build/lib/lean/ExplicitFormulaCore/`:
`Residue.lean`, `LeftHalfPlane.lean`, `HorizontalBound.lean`,
`GoodHeight.lean`. Only files created here: `ExplicitFormulaCore/ResidueCorrected.lean`
+ this trace. No other file touched.

## Target

`smoothedExplicitResidueGapCorrected_of_corrected_identities`
(or equivalent): for primitive `χ ≠ 1`, GRH + `rectangleResidueIdentity χ`
(R, still open — kept as a hypothesis) implies
`smoothedExplicitResidueGapCorrected χ`, with the corrected (G)
discharged inside the proof (not taken as a hypothesis).

## The (G) chain (all proved, standard axioms)

1. `logDerivBoundAtGoodHeight_of_primitive` (GoodHeight.lean):
   primitive `χ ≠ 1` → `logDerivBoundAtGoodHeight χ`, unconditional.
2. `logDerivHorizontalBound_of_goodHeightBound` (HorizontalBound.lean):
   `χ ≠ 1` + (1) → `logDerivHorizontalBound χ`.
3. `logDerivLeftHalfPlaneBoundCorrected_of_horizontal` (LeftHalfPlane.lean):
   primitive `χ ≠ 1` + (2) → `logDerivLeftHalfPlaneBoundCorrected χ`.

The final gap is still GRH-conditional (zero-sum summability via
`zeroSumMultiplicityBoundGap_of_GRH`); the (G) input itself is
unconditional for primitive `χ ≠ 1`. Scope is primitive `χ ≠ 1` only;
the imprimitive extension is NOT proved here (stated as remaining).

## Rework points (LHP trace §5) — how each is handled

(i) Far-left majorant: the corrected vertical bound is
`‖(L'/L)‖ ≤ C·(log (N(M+|t|+2)))²`, so the old `M`-independent majorant
`4·C·log²(N(|t|+2))/(1+t²)` is dead. Rework: NO global integrability /
DCT for the far-left integral (the full integral is `O(log² M)`, not
vanishing by that estimate). Instead prove the *truncated* integral
vanishes directly, splitting `(-Tₙ, Tₙ)` at `±n`:
- inner `|t| ≤ n`: sharp denominator `‖s‖‖s+1‖ ≥ (M+1/2)(M-1/2) ≥ M²/2`
  gives `‖integrand‖ ≤ 2C·log²(N(2n+2))/n²`; length `2n` gives
  `O(log²n / n) → 0`. (The old decay lemma's `1/M` is NOT enough:
  length `2n` × `log²n/n` = `O(log²n)`; the `1/M²` is what pays for
  the extra `log M`.)
- outer `n < |t| < Tₙ`: the `(1+t²)`-denominator bound gives
  `‖integrand‖ ≤ 4C·log²(N(2n+4))/(1+n²)`; the outer intervals have
  length `≤ 2` because the quantitative sequence has `Tₙ ≤ n+2`,
  so each outer piece is `O(log²n / n²) → 0`. No tail integrals needed.
Both limits come from `tendsto_log_sq_div_atTop` (Residue.lean).

(ii) Horizontal clause: the `Tₙ` must come from `logDerivHorizontalBound`
(the quantitative sequence), not from the uncorrected def's existential.
Handled by re-deriving the horizontal bound with its upper bound kept:
`quantitativeZeroAvoidingSequence` gives `Tₙ ∈ [n+1, n+2]`, so a
local lemma `logDerivHorizontalBound_of_goodHeightBound_upper` carries
`Tₙ ≤ n+2` alongside the bound; the assembly consumes that `T`.
The horizontal vanishing itself is reused as-is:
`horizontalIntegral_tendsto_zero_left` (Residue.lean) takes its
`hTbound` as an explicit hypothesis about the argument `T`, so it
applies to the corrected def's clause (iii), which is textually
identical to (G)(iii).

Reused verbatim from Residue.lean (no (G)-vertical dependence):
`perronKernel_norm_le`, `perronIntegrand_norm_le_of_logDeriv_le`,
`archimedeanResidue_bound`, `archimedeanResidue_tendsto_limit`,
`archimedeanLimit_bound`, `finiteZeroSum_tendsto_tsum`,
`continuous_perronIntegrand_re_neg` (nonvanishing as separate hypothesis),
`intervalIntegral_trunc_tendsto_of_integrable_real`,
`tendsto_log_sq_div_atTop`, `perronIntegrand_norm_le_horizontal_left`,
`horizontalIntegral_bound_left`, `horizontalIntegral_tendsto_zero_left`,
plus `intervalIntegral_bound_of_pointwise` (ExplicitFormula.lean).

## Status

- [x] Chunk 1: corrected pointwise lemma + sharp `1/M²` decay lemma — CHECKED
  (`/tmp/rescorr1.log`, exit 0, axioms [propext, Classical.choice, Quot.sound] only)
- [x] Chunk 2: log-limit helpers + truncated far-left vanishing + upper-bound horizontal lemma — CHECKED
  (`/tmp/rescorr5.log`, exit 0, axioms [propext, Classical.choice, Quot.sound] only for all six theorems)
- [x] Chunk 3: assembly `smoothedExplicitResidueGapCorrected_of_corrected_identities` — CHECKED
  (`/tmp/rescorr6.log`, `lake env lean`, exit 0, standard axioms only)
- [x] Final: `lake build ExplicitFormulaCore.ResidueCorrected` exit 0
  (`/tmp/rescorr-build.log`, "Build completed successfully (3748 jobs)");
  `grep -c sorryAx` on the build log = 0; `grep sorry|admit|axiom` on the
  file hits only the header comment ("standard axioms") and the
  `#print axioms` lines themselves.

## Verdict — CONDITIONAL REDUCTION (one input remains)

Proved (Lean-green, standard axioms only):
`smoothedExplicitResidueGapCorrected_of_corrected_identities`
(primitive `χ ≠ 1`, GRH, `rectangleResidueIdentity χ`) →
`smoothedExplicitResidueGapCorrected χ`. The corrected (G) is fully
discharged inside the proof; no (G) hypothesis is taken.

Remaining input: `(R)` `rectangleResidueIdentity χ` — still open, kept
as an explicit hypothesis. The final gap is GRH-conditional (summability
via `zeroSumMultiplicityBoundGap_of_GRH`); the (G) part is unconditional
for primitive `χ ≠ 1`. Imprimitive extension NOT proved (stated as
remaining in the file header).

## Lean error log — chunk 2 fixes (for the next burner)

* `Filter.Tendsto.congr` goal keeps the composition un-beta-reduced:
  `simp only [Function.comp_apply]` before rewriting.
* `Filter.tendsto_atTop_mono` takes a plain `∀ n, f n ≤ g n` (not
  `≤ᶠ`); pin `f`/`g` with named args or the `∀`-proof elaborates
  against metavariables.
* `tendsto_of_tendsto_of_tendsto_of_le_of_le'`: `f` is the MIDDLE
  function, `g` the lower, `h` the upper (named args `(f := …)` /
  `(g := …)` must follow that, not lower/middle/upper).
* `mul_le_mul` / `mul_le_mul_of_nonneg_left` with `_` placeholders
  leave the side-goal type a metavariable (`IsOrderedRing ?m` stuck):
  give the inequality argument explicitly (a `show` term or a named
  `have`), never a bare `_` whose type is fixed only by the result.
* `Nat.cast_nonneg n` as a `linarith` hint has an ambiguous target
  type — bind it first (`have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n`)
  and cite `h0`.
* `inv_le_inv_of_le₀` does NOT exist in this Mathlib rev — use
  `one_div_le_one_div_of_le` after `← one_div` rewrites.
* `add_le_add_left` / `add_le_add_right` are SWAPPED vs usual naming
  (see E-TRACE-RES): `add_le_add_left h c : a + c ≤ b + c` (adds on
  the right); `add_le_add_right h c : c + a ≤ c + b` (adds on the left).
* `linear_combination e1 + e2` on the interval decomposition doubles
  the coefficients; `rw [← e2, ← e1]` is the clean split.
* `intervalIntegral_bound_of_pointwise` returns `(b - a) * M`, not a
  pre-simplified length — state the per-piece bound with the literal
  `(b - a)` factor and simplify afterwards.
* `Set.Icc` membership is not destructured by `linarith` — extract
  `ht.1` / `ht.2` as named haves first.

## Note on task vs tree state

The task named branch `3core-2/rectangle-poles-e2` @ `0511e1c`; the
tree as found is `3core-2/good-height` @ `29130ab` (GoodHeight proved).
No branch switch was attempted. One deviation to record: the burner
ran read-only `git branch --show-current` / `git log --oneline -1`
once, early, before re-reading the no-git-commands constraint — no
other git command was run, and no checkout/branch/commit/push.
