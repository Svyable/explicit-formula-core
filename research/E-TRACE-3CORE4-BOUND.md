# E-TRACE-3CORE4-BOUND — imprimitive exponent-2 smoothed bound (3CORE-4 B2, Dec 9, 2026)

Burner 3CORE-4 B2 (assembly corollary). Status: **proved, exit 0, standard axioms only, zero sorry**.

## Target

`ExplicitFormulaCore/ImprimitiveBound.lean`, imported by `ExplicitFormulaCore.lean`:

```lean
theorem smoothed_explicit_bound_exp2_of_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2
```

plus the one-line Spec-closure record in the same file:

```lean
theorem smoothed_explicit_bound_of_primitive_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
  smoothed_explicit_bound_exp2_of_ne_one χ hχ1 hGRH2
```

This closes `Spec.smoothed_explicit_bound` for primitive `χ ≠ 1`. The
`χ = 1` case of `Spec.smoothed_explicit_bound` is the separate ζ case
and is NOT covered here — the record's `hχ`/`hGRH` hypotheses are the
ones Spec's statement carries; the proof itself only needs `χ ≠ 1` and
`GRHZerosOnLine`, which is why the linter flags them as unreferenced
(harmless warnings, see Verification).

## Proof route (as executed)

Nothing reproved — pure assembly of the merged primitive bound
(`smoothed_explicit_bound_exp2_of_primitive`, Exp2Assembly.lean) and
B1's lemma (`chebPsiSmooth_sub_primitiveCharacter_norm_le` +
`primeFactors_card_le_log_div`, Imprimitive.lean, commit `161d71e`).
Set `χ₀ := χ.primitiveCharacter`, `q := χ.conductor`:

1. **(c) `N ≥ 2`.** `χ ≠ 1` forces it: `N = 1` makes `χ = 1` by
   Subsingleton (pattern copied from
   `zeroSumMultiplicityBoundGap_of_GRH` in Multiplicity.lean —
   `by_contra`, `interval_cases N`).
2. **(a) `χ₀ ≠ 1`.** If `χ₀ = 1` then `χ = changeLevel 1 = 1` via
   `DirichletCharacter.changeLevel_primitiveCharacter` +
   `changeLevel_one` (pattern copied from `Spec.zeroCount_bound`).
3. **(b) `χ₀` primitive** — `DirichletCharacter.primitiveCharacter_isPrimitive`.
4. **(d) `NeZero χ.conductor`** — plain `have` (the `haveI` linter
   warning in the first draft was fixed; a plain `have` of a class type
   still registers as a local instance, as in Spec.lean).
5. **(e) Primitive bound at `χ₀`** — `obtain ⟨C₀, hC₀, hC₀'⟩` from
   `smoothed_explicit_bound_exp2_of_primitive χ.primitiveCharacter`.
6. **(f) Both main terms vanish** — `mainTermSmooth_eq_zero_of_ne_one`
   (SmoothedBound.lean) for `χ` and for `χ₀`; triangle inequality via
   `sub_add_cancel` + `norm_add_le`.
7. **(g) `log (q * x) ≤ log (N * x)`** — `q ≤ N` from
   `Nat.le_of_dvd (NeZero.pos N) (DirichletCharacter.conductor_dvd_level χ)`,
   then `Real.log_le_log`; the square is upgraded with
   `pow_le_pow_left₀` (nonnegativity from `q * x ≥ 1`).
8. **(h) Correction fits.** `ω(N) * log x ≤ (log N / log 2) * log x`
   (B1 helper) `= (1 / log 2) * (log N * log x) ≤
   (1 / log 2) * (log (N * x))²` (`log N ≤ log (N * x)` via
   `le_mul_of_one_le_right`, `log x ≤ log (N * x)` via
   `le_mul_of_one_le_left`, both sides nonneg) `≤
   (1 / log 2) * √x * (log (N * x))²` (`1 ≤ √x` for `x ≥ 1`, proved
   from `Real.sq_sqrt` + `Real.sqrt_nonneg` by `nlinarith`).
   Constant taken: `C := C₀ + 1 / Real.log 2`.

## Repairs during the build (two, both trivial)

- First draft used `add_le_add hcorr hprim'` against a calc middle term
  in `C₀`-first order; the elaborator reported the summand order
  mismatch twice (once missing `htri` in the `le_trans`, once the
  swapped order). Fixed by putting the `(1 / log 2)`-term first in the
  calc and keeping `le_trans htri (add_le_add hcorr hprim')`.
- `haveI` → `have` for the `NeZero χ.conductor` instance (linter
  suggestion; elaboration unchanged).

No statement weakening anywhere: the theorem is exactly as specified.

## Verification — DONE Dec 9, ~17:05 CT

- `lake build ExplicitFormulaCore.ImprimitiveBound` — exit 0
  (`Build completed successfully (3765 jobs)`).
- `lake build ExplicitFormulaCore` (root, with the new import) — exit 0,
  zero `error` lines.
- `#print axioms` (in-file, lines 162–163):
  `smoothed_explicit_bound_exp2_of_ne_one` and
  `smoothed_explicit_bound_of_primitive_ne_one` each depend only on
  `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
- `grep -E "sorry|admit|axiom"` on `ImprimitiveBound.lean`: only hits
  are the doc comment "proved, sorry-free" and the two `#print axioms`
  lines — zero actual sorries.
- Two remaining linter warnings, both harmless: `hχ` and `hGRH` in
  `smoothed_explicit_bound_of_primitive_ne_one` are unreferenced
  (expected — the record keeps Spec's exact hypothesis list while the
  proof needs only `hχ1`/`hGRH2`). Warnings do not fail the build
  (no `warningAsError` in this repo).
- Toolchain: Lean rc2, Mathlib rev `0653561` (unchanged); branch
  `3core-4/imprimitive`, pulled `--rebase` before work (B1 `161d71e`
  on top of B3 `953e785`, already up to date). Only own files committed
  (`ExplicitFormulaCore/ImprimitiveBound.lean`,
  `ExplicitFormulaCore.lean`, this trace). No `git add -A`, no merge —
  merge is the coordinator's/parent's tap.

## Notes for the coordinator

- `Spec.smoothed_explicit_bound` is now closed for primitive `χ ≠ 1`
  by the record theorem. The `χ = 1` (ζ) case remains open in Spec —
  it needs the ζ-side bound (`ZetaAssembly`-style), not this file.
- The same assembly pattern (primitive bound + B1 lemma + `q ≤ N`)
  is reusable for any other `χ ≠ 1` statement stated at level `N`.
