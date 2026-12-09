# Perron consolidation — P1′ + P3′ + assembly → `Perron.lean` (3CORE-2)

Consolidator 3CORE-2, Dec 9, 2026. Task: merge the three Lean-green Batch 1
files into the single `ExplicitFormulaCore/Perron.lean` the repo wants, add
the final unconditional `smoothedPerron`, verify Lean-green, and move the
Spec sorry out. Nothing committed or pushed; all work left uncommitted in
the working tree for the coordinator.

## Sources merged (all Lean green, standard axioms only, before the merge)

- `ExplicitFormulaCore/MellinTransform.lean` (536 lines) — P1′:
  `mellin_chebPsiSmooth_of_re_lt_neg_one` + `mellin_chebPsiSmooth_neg`
  and 8 helpers (`smoothTerm_zero`, `smoothTerm_mul_eq_zero_of_le`,
  `term_norm_le`, `kernel_integral`, `term_integrable`, `term_integral`,
  `term_norm_integral_le`, `chebPsiSmooth_eq_tsum_smoothTerm`).
  Trace: `research/P1-TRACE.md`.
- `ExplicitFormulaCore/VerticalIntegrable.lean` (288 lines) — P3′:
  `verticalIntegrable_mellin_chebPsiSmooth_neg_two` (conditional on P1′)
  plus `logDerivBound` and 9 helpers. Trace: `research/P3-TRACE.md`.
- `ExplicitFormulaCore/PerronAssembly.lean` (233 lines) — P2′
  (`mellinConvergent_chebPsiSmooth_neg_two` + `log_le_two_mul_sqrt`) and
  the conditional assembly `smoothedPerron_conditional`.
  Notes: `research/PERRON-ASSEMBLY-NOTES.md`.

## Collisions

**None.** Declaration-name check across the three files (and against the
proved files Basic/Chebyshev/Continuity): zero duplicates. All 25
declarations (24 from the three files + the new `smoothedPerron`) are
present in `Perron.lean`, verified by a name-set diff after stripping
doc/block comments. Nothing was dropped; the only deletions are the
three files themselves (step below) and the stale per-file module
docstrings, whose correction notes are preserved in `Perron.lean`'s
consolidated header (σ = −2, not 2; kernel `n^s/(s(s-1))`; `-(L'/L)`
at `−s`).

## Changes made while merging

1. **P3′ made unconditional.** In `VerticalIntegrable.lean` the theorem
   took `hP1` as an explicit hypothesis. In `Perron.lean` the hypothesis
   is removed and the proof's `rw [hP1 _ hre]` becomes
   `rw [mellin_chebPsiSmooth_of_re_lt_neg_one χ _ hre]`, applying the
   proved P1′ from the section above. Docstring updated to say
   UNCONDITIONAL; no proof line besides that rewrite changed.
2. **Final `smoothedPerron`.** Statement copied byte-for-byte from
   `Spec.smoothedPerron` (verified by scripted comparison against the
   Spec text). Proof is the one-line application:
   `smoothedPerron_conditional χ hx (mellin_chebPsiSmooth_of_re_lt_neg_one χ)
   (verticalIntegrable_mellin_chebPsiSmooth_neg_two χ)`.
   First attempt passed the theorem names bare (without `χ`); Lean
   rejected that — the P1′/P3′ theorems take `χ` explicitly, so the
   bare names do not unify with the expected `∀ s, …` / `VerticalIntegrable`
   types. Fixed by applying `χ` explicitly; see check log below.
3. **Stale references fixed.** The P1′ docstring's
   "in `PerronAssembly.lean`" now reads "in this file". The assembly
   file's trailing "Final assembly step" comment block (which contained
   the one-line application as a code sketch, including a
   comment-block `smoothedPerron` statement) was replaced by the real
   theorem. `Perron.lean` keeps the `#print axioms` lines for the six
   main theorems at the end (plus the two P1′ lines carried inside the
   merged P1′ section).
4. **Imports.** Union of the three files' imports, minus duplicates:
   Basic, Chebyshev, Continuity, MellinInversion, MellinTransform,
   ImproperIntegrals, Pow.Continuity, Pow.Deriv, Polish.Basic,
   DominatedConvergence, IntegralEqImproper, LSeries.Dirichlet.
   `open MeasureTheory`, `open Filter`, `open scoped Topology`.

## Verification — `Perron.lean`

- Check 1 (`lake env lean ExplicitFormulaCore/Perron.lean`, 4m15s wall,
  cell load-starved): **EXIT 1**, exactly one error — the bare-name
  application mismatch described above (2). The `smoothedPerron`
  `#print axioms` in that run showed `sorryAx` (expected: the theorem
  had failed to elaborate). All other theorems green, standard axioms.
- Check 2 (after the `χ`-application fix, 16s): **EXIT 0**, no errors,
  no warnings except the benign "manifest out of date" warning
  (`lake update` NOT run). `#print axioms` output, all standard only:
  - `mellin_chebPsiSmooth_of_re_lt_neg_one`: [propext, Classical.choice, Quot.sound]
  - `mellin_chebPsiSmooth_neg`: [propext, Classical.choice, Quot.sound]
  - `verticalIntegrable_mellin_chebPsiSmooth_neg_two`: [propext, Classical.choice, Quot.sound]
  - `mellinConvergent_chebPsiSmooth_neg_two`: [propext, Classical.choice, Quot.sound]
  - `smoothedPerron_conditional`: [propext, Classical.choice, Quot.sound]
  - `smoothedPerron`: [propext, Classical.choice, Quot.sound]
- Grep: no `sorry`/`admit`/custom axioms in `Perron.lean` (the single
  "sorry" grep hit is the word "sorry-free" in the header).

## Files deleted (content preserved in `Perron.lean`, name-set verified)

- `ExplicitFormulaCore/MellinTransform.lean`
- `ExplicitFormulaCore/VerticalIntegrable.lean`
- `ExplicitFormulaCore/PerronAssembly.lean`

Research docs (`research/P1-TRACE.md`, `research/P3-TRACE.md`,
`research/PERRON-ASSEMBLY-NOTES.md`, `research/PERRON-ASSEMBLY-TRACE.md`)
kept.

## Other edits

- `ExplicitFormulaCore.lean` (root): added
  `import ExplicitFormulaCore.Perron`; Basic/Chebyshev/Continuity
  imports kept; Spec NOT imported.
- `ExplicitFormulaCore/Spec.lean`: `smoothedPerron` theorem + docstring
  removed, replaced with a pointer comment to `Perron.lean`. No other
  Spec theorem touched. Sorry count 8 → 7 (grep-verified).
- `formalization.yaml`: `sorry_count` 8 → 7; project description and
  status scope updated (smoothed Perron proved in `Perron.lean`, Dec 9);
  `smoothedPerron` alignment entry pending → proved, plus proved entries
  for the P1′/P3′/P2′ main theorems.
- `.github/workflows/verify.yml`: sorry gate Spec 8 → 7, and
  `ExplicitFormulaCore/Perron.lean` ADDED to the proved-file grep list
  (previously only Basic/Chebyshev/Continuity — a sorry in Perron.lean
  would not have failed CI).
- `comparator.json`: `ExplicitFormulaCore.smoothedPerron` moved from
  `pending_theorems` to certified `theorem_names` (13 certified, 7
  pending); notes updated.
- `README.md`: status section — `Perron.lean` listed among the proved
  files, Spec 7 sorries, next-in-order now starts at (N) zero counting;
  layout section lists `Perron.lean`.

## CI note (from the parent's check)

The verify workflow triggers ONLY on push to `main`, `pull_request`,
and `workflow_dispatch` — NOT on pushes to other branches. This branch
(`3core-2/layout-improvements`) gets NO CI run; local `lake env lean`
is the verification here. **Do not claim CI green for the branch.**
CI will run when a PR is opened (coordinator/parent's call).

## Final verification (after all edits, Dec 9 ~20:26 CT)

- `lake build`: **EXIT 0** — "Build completed successfully (3639 jobs)";
  `ExplicitFormulaCore.Perron` built (11s), root module built (3.8s).
- `lake env lean ExplicitFormulaCore/Perron.lean`: **EXIT 0**; all six
  `#print axioms` lines standard only (see above); only the benign
  manifest-out-of-date warning.
- `lake env lean ExplicitFormulaCore/Spec.lean`: **EXIT 0**; exactly 7
  `declaration uses sorry` warnings (lines 52, 97, 107, 119, 131, 141,
  151) — the by-design work list, smoothedPerron gone from it.

## Remaining work (not this task)

- (N) zero counting via Jensen, (Z) zero-sum bound, (E) explicit
  formula, Bach/LLS inputs — all still sorry-marked in Spec.lean.
- PR to main (coordinator's call) — that is when CI runs.
