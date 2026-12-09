# E-TRACE-ZZSUM — the ζ multiplicity-weighted zero sum (3CORE-2, ZZSUM burner, Dec 9, 2026)

Trace for the ZZSUM burner. Deliverable: `ExplicitFormulaCore/ZetaZeroSum.lean`
(new file only; nothing else touched) + this trace. Branch
`3core-2/zeta-rectangle` (commit c61d05d). Toolchain: Lean v4.35.0-rc2,
Mathlib rev 0653561.

## 0. Target

`zetaZeroSumMultiplicityBoundGapCorrected` (def in `ZetaRectangle.lean`,
line ~141):

```
∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
  Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
    zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
  ‖∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ ≤
    C * Real.sqrt x * (Real.log x + 1) ^ 2
```

Proved as `zetaZeroSumMultiplicityBoundGapCorrected_of_GRH`
(`hGRH : GRHZerosOnLine` the only hypothesis), in
`ExplicitFormulaCore/ZetaZeroSum.lean`.

## 1. Verdict — PROVED (under GRH)

`zetaZeroSumMultiplicityBoundGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
zetaZeroSumMultiplicityBoundGapCorrected`, in
`ExplicitFormulaCore/ZetaZeroSum.lean` (718 lines). Lean exit 0, standard
axioms only, zero `sorry`/`admit`/`axiom` (grep §4). Together with
`zetaResidueGapCorrected` (separate burner target),
`zetaSmoothedAssemblyGapCorrected_of_gaps` (proved in `ZetaRectangle.lean`)
gives the corrected ζ assembly
`‖ψ_smooth(1,x) − x/2‖ ≤ C·√x·(log x + 1)²`.

## 2. Route

Stage 1 — the ζ multiplicity bound `m_ρ ≪ log (|γ| + 2)`:
* `meromorphicAt_riemannZeta_one` — `ζ` is meromorphic at `s = 1`: the
  `n = 2` witness `(z-1)²·ζ(z)` is analytic at `1`, since it agrees near
  `1` with `(z-1)·g(z)` (`g = zetaPoleRemoved` entire; both sides are `0`
  at `z = 1`, so the eventual equality holds on the full neighbourhood,
  not just punctured). This avoids `zetaReg` entirely.
* `meromorphicOn_LFunction_one` — `L(s, 1)` is meromorphic on `univ`
  (`LFunction_modOne_eq` + analytic away from `1`).
* `zetaLZeroMultiplicity_eq_divisor_ball` — for `ρ` in the strip, the
  ζ-multiplicity (divisor of `LFunction 1` on `univ`) equals the
  `g`-divisor on the disc of radius `2` about `2 + iγ`: both sides reduce
  to `((analyticOrderAt _ ρ).map (↑)).untop₀` (`divisor_apply` /
  `AnalyticOnNhd.divisor_apply` + `AnalyticAt.meromorphicOrderAt_eq`),
  and `analyticOrderAt riemannZeta ρ = analyticOrderAt zetaPoleRemoved ρ`
  since `g = (s-1)·ζ` near `ρ` (`analyticOrderAt_congr` +
  `analyticOrderAt_mul`, the `(s-1)` factor having order `0` at `ρ ≠ 1`).
* `zetaLZeroMultiplicity_nonneg` — via the transfer +
  `divisor_nonneg_of_analyticOnNhd`.
* `divisor_single_le_finsum_zetaPoleRemoved` — copy of
  `Multiplicity.divisor_single_le_finsum` with `g` in place of `L(χ, ·)`.
* `zetaZeroMultiplicity_bound` — `m_ρ ≤` finsum `≤ K·log (|γ|+2)` by the
  proved `zetaPoleRemoved_interval_zero_count`.

Stage 2 — per-term norms at level 1 (`zeroMultTerm_norm_zeta`,
`zeroMultTerm_norm_le_zeta`): copies of `Multiplicity.zeroMultTerm_norm` /
`zeroMultTerm_norm_le` with `χ := 1`, using the ζ nonneg lemma and the
general-level `zeroTerm_norm_gen`.

Stage 3 — the dyadic sum bound: the argument of
`Multiplicity.zeroSumMultiplicityBoundGap_of_GRH` replayed at level 1
with `L := log x + 1` in place of `log (N·x)`, reusing the general-level
dyadic machinery (`zeroBlockIdxGen`, `zeroBlockGen`, `zeroBlockGen_finite`,
`zeroBlockGen_card_le`, `zeroTerm_norm_gen`) verbatim. The only level-1
differences:
* `log 2 ≤ L` (from `log 2 ≤ 1 ≤ L`) replaces `log 2 ≤ log (N·x)`
  (which used `N ≥ 2`); `L ≥ 1` replaces `log (N·x) ≥ log 2` everywhere
  in the absorption.
* The multiplicity input is `log (|γ|+2) ≤ (k+2)·log 2 ≤ L + (k+2)·log 2`
  (no `log N` term).
* The card input is `log (1·2^(k+1)) = (k+1)·log 2 ≤ L + (k+1)·log 2`.
* Final constant `56·CN·KM + 2·S₀` (no division by `(log 2)²`: the
  `2·S₀` term is absorbed via `1 ≤ L²` instead of `(log 2)² ≤ (log Nx)²`).

## 3. Lean errors and fixes

All checks run detached, one at a time, via
`lake env lean <file>` from the repo root (only output besides errors:
the benign manifest warning). Stage 1 was prototyped in `/tmp/zzprobe1.lean`
before the main file was written.

1. `DifferentiableAt.analyticAt` — unknown constant in this Mathlib rev.
   Fix: use the global form — `(differentiable_id.sub_const 1).mul
   differentiable_zetaPoleRemoved` has type `Differentiable ℂ _`, so
   `.analyticAt 1` (`Differentiable.analyticAt`) applies; and for `ζ`
   away from `1` use the existing `analyticOn_riemannZeta ρ hρ1`
   (`AnalyticOnNhd ℂ riemannZeta {1}ᶜ`), then `.meromorphicAt`.
   Exact errors:
   ```
   error(lean.unknownIdentifier): Unknown constant `DifferentiableAt.analyticAt`
   error(lean.invalidField): Invalid field `analyticAt`: The environment does
   not contain `Exists.analyticAt`, so it is not possible to project the field
   `analyticAt` from an expression `differentiableAt_riemannZeta hx`
   of type `∃ f', HasFDerivAt riemannZeta f' x`
   ```
2. `rw [Metric.eventually_nhds_iff_ball]` on an `=ᶠ` goal — `rw` cannot
   see through the `Filter.EventuallyEq` def to find the `∀ᶠ` pattern:
   ```
   error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
     ∀ᶠ (y : ?m.50) in 𝓝 ?m.52, ?m.53 y
   ```
   Fix: `show ∀ᶠ s in 𝓝 x, ...` first (as in `ZetaInterval.lean`'s
   `differentiableAt_zetaPoleRemoved_of_eq_one`).
3. `simp at hρ` for `hρ : (1 : ℂ) ∈ LZeros 1` — "simp made no progress"
   (the `LZeros` def is not unfolded). Fix:
   `simp only [LZeros, Set.mem_ofPred_eq, Complex.one_re] at hρ`, then
   `exact absurd hρ.2.2 (lt_irrefl _)`.
   Note: `Set.mem_setOf_eq` is deprecated in this rev (warning only);
   `Set.mem_ofPred_eq` is the replacement.

Stage 1 probe (`/tmp/zzprobe1.lean`, `/tmp/zzprobe1.log`): **exit 0**
after fixes 1–3 — only the `Set.mem_setOf_eq` deprecation warning
(fixed afterwards in the main file), and
`'ExplicitFormulaCore.zetaZeroMultiplicity_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]`.

4. Level-1 cast mismatch (`((1:ℕ):ℝ)` vs `(1:ℝ)`): `zeroBlockGen_card_le`
expects its `hcount` with `Real.log (↑1 * T)` where `↑1 = ((1:ℕ):ℝ)`,
and `((1:ℕ):ℝ)` is **not** defeq to `(1:ℝ)` at application transparency
(`Nat.cast 1` reduces to `0 + 1`, and `Real.add` does not kernel-reduce
to `1`). Exact error:
   ```
   ExplicitFormulaCore/ZetaZeroSum.lean:346:66: error: Application type mismatch:
   The argument `hcount'` has type
     ∀ (T : ℝ), 2 ≤ T → ↑(zeroCount 1 T) ≤ CN * T * Real.log (1 * T)
   but is expected to have type
     ∀ (T : ℝ), 2 ≤ T → ↑(zeroCount 1 T) ≤ CN * T * Real.log (↑1 * T)
   ```
   Fix: drop the `hcount'` massage entirely (pass `hcount` from
   `zeroCount_bound` straight through — its statement already carries
   `↑(1:ℕ)`), and state `hlog1` / the card calc step with
   `Real.log (((1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))`, proved by
   `rw [Nat.cast_one, one_mul, Real.log_pow]`. This was the only error in
   the first full-file check; everything else elaborated.

## 4. Final verification (Dec 9, 2026)

- `lake env lean ExplicitFormulaCore/ZetaZeroSum.lean`
  (`/tmp/zzmain2.log`): **exit 0**. Only output: the benign manifest
  warning + the four `#print axioms` lines, all standard axioms:
  ```
  'ExplicitFormulaCore.zetaZeroMultiplicity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroMultTerm_norm_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroMultTerm_norm_le_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zetaZeroSumMultiplicityBoundGapCorrected_of_GRH' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- `lake build ExplicitFormulaCore.ZetaZeroSum` (`/tmp/zzbuild.log`):
  **exit 0**, "Build completed successfully (3748 jobs)". The warnings in
  that log are pre-existing (ZeroCounting linter warnings, Spec.lean's 4
  by-design sorries) — none from this file.
- `grep -n "sorry\|admit\|axiom" ExplicitFormulaCore/ZetaZeroSum.lean`:
  only hits are the header comment ("No `sorry` in this file") and the
  four `#print axioms` lines.
- `wc -l ExplicitFormulaCore/ZetaZeroSum.lean` — 718 lines.
- `git status` (branch `3core-2/zeta-rectangle`): this burner's files are
  `?? ExplicitFormulaCore/ZetaZeroSum.lean` and
  `?? research/E-TRACE-ZZSUM.md`, both uncommitted.
  `ExplicitFormulaCore/LeftHalfPlane.lean` (parallel burner — it appeared
  during this session, replacing `ProbeLHP.lean` in the untracked list)
  untouched. No git checkout/branch/commit/push commands run. No other
  file modified.
