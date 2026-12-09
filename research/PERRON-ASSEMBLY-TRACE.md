# Perron assembly trace (3CORE-2)

Burner 3CORE-2, Dec 8–9, 2026. Lean setup: repo checkout
`~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`,
toolchain `v4.35.0-rc2`, Mathlib rev `0653561` (prebuilt oleans in
`.lake/packages/mathlib/.lake/build`).

## Setup

- `lake env lean ExplicitFormulaCore/Basic.lean`: EXIT 0 (2m08s,
  mostly olean loading). Setup verified before writing new proofs.
- First `lake env lean ExplicitFormulaCore/PerronAssembly.lean`:
  failed in 6s with `unknown module prefix 'ExplicitFormulaCore'` —
  the project's own oleans had never been built (`.lake/build` empty).
  Fix: `lake build` (55.8s, all 3637 jobs, exit 0 — Basic 23s,
  Chebyshev 11s, Continuity 11s, root 4.4s). The manifest-out-of-date
  warning is benign; `lake update` was NOT run (git wrapper refuses
  Lake materialization on this cell).
- Second check of `PerronAssembly.lean`: EXIT 0 in 8.3s, no errors,
  no warnings. Conditional assembly green on first attempt — every
  step (`unfold mellinInv`, `Complex.real_smul`, `integral_comp_mul_left`
  at `a = -1`, `push_cast`/`ring` for the complex arithmetic) worked
  as written. No repair loop needed.

## The σ = 2 finding (the main result of this burn)

Reading `MellinConvergent` (`MellinTransform.lean`) and
`mellinInv_mellin_eq` (`MellinInversion.lean`) firsthand showed the
brief's P1/P2/P3 forms are false for Mathlib's `mellin`:
`MellinConvergent (chebPsiSmooth χ) 2` fails (`t·ψ(t) ~ t²` at `∞`),
so `mellin f s = 0` (junk) for `Re s > 1` while the claimed P1 RHS is
nonzero. Corrected forms (P1' at `Re s < -1` with `(-s)` and
`s·(s-1)`; P2'/P3' at `σ = -2`) are in `PerronAssembly.lean`'s module
docstring and `research/PERRON-ASSEMBLY-NOTES.md` §4–5. Verified by
hand: kernel integral `∫_n^∞ t^(s-1)(1-n/t)dt = n^s/(s(s-1))`
(`Re s < 0`), and the `t ↦ -t` substitution reproduces exactly the
`Spec.smoothedPerron` integrand — so the spec statement needs no
change, only the decomposition doc's side conditions.

## P2' bridge

- Scratch attempt `/tmp/P2Bridge.lean` (`mellinConvergent_chebPsiSmooth_neg_two`
  via `mellinConvergent_of_isBigO_rpow`, `a = -3/2`, `b = -3`):
  first run failed on (a) `𝓝[>]` notation without `open scoped Topology`,
  (b) `ht.le` — `1 ≤ t` has no `.le` field (twice), (c) `by simp` leaving
  the numeric goals `-2 < -3/2` / `2 < 3` unsolved. Fixed with
  `open scoped Topology`, explicit `(show (0:ℝ) ≤ t by linarith)`,
  `by norm_num [Complex.ofReal_re]`. Second run: EXIT 0 (8.6s) modulo
  one linter warning (unused `[NeZero N]` section var).
- Folded into `PerronAssembly.lean` as a proved lemma (with
  `omit [NeZero N] in` to silence the linter warning, and `Filter.atTop` /
  `Filter.eventually_ge_atTop` qualified since the file does not
  `open Filter` — first fold-in attempt failed on unknown `atTop`).
  Final file check: EXIT 0, 8.2s, zero warnings. The conditional
  theorem now takes only the TWO hypotheses P1' + P3'; the one-line
  application comment in the file was updated accordingly.

## Axiom audit

`#print axioms` (via `/tmp/AxiomAudit.lean`, exit 0):
`mellinConvergent_chebPsiSmooth_neg_two` and `smoothedPerron_conditional`
both depend on axioms `[propext, Classical.choice, Quot.sound]` only.
No `sorryAx`, no custom axioms. Grep confirms no `sorry`/`admit` in
`PerronAssembly.lean`.
