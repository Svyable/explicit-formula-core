# E-TRACE-ZRES — ζ residue gap (3CORE-2 ZRES burner)

Date: Wed 2026-12-09. Branch: `3core-2/zeta-zerosum` (commit `bb37efa`).
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561. `lake` via `export PATH="$HOME/.elan/bin:$PATH"`.

## Target

`zetaResidueGapCorrected` (def in `ZetaRectangle.lean`, line ~129):

```
∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
  Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
    zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
  ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
      + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
        zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖
    ≤ C * (Real.log x + 1)
```

When proved, `zetaSmoothedAssemblyGapCorrected_of_gaps` (already proved in
`ZetaRectangle.lean`) plus the already-proved
`zetaZeroSumMultiplicityBoundGapCorrected_of_GRH` gives the corrected ζ
assembly `‖ψ_smooth(1,x) − x/2‖ ≤ C·√x·(log x + 1)²` under GRH.

## Deliverable

`ExplicitFormulaCore/ZetaResidue.lean` (1112 lines) — the **conditional reduction**
`zetaResidueGapCorrected_of_identities`, proved exit 0, standard axioms only:

```
zetaResidueGapCorrected_of_identities
  (hGRH : GRHZerosOnLine) (hR : zetaRectangleResidueIdentity)
  (hG : zetaLogDerivLeftHalfPlaneBound) : zetaResidueGapCorrected
```

The two inputs are stated exactly as `Prop` defs in the file, mirroring
`Residue.lean`'s `rectangleResidueIdentity` + `logDerivLeftHalfPlaneBound`.
(Rζ) and (Gζ) themselves are **not** proved in this session (see §"What remains").

## Route — two findings that changed the plan

### 1. The task's suggested `[1/2+ε, 2] × [−T, T]` rectangle route does NOT give this gap

Under GRH that rectangle contains no zero (all nontrivial zeros are on
`Re s = 1/2`), so it only yields `ψ − x/2 = O(x^{1/2+ε})` — the zero sum never
appears and the `O(log x + 1)` form is unreachable that way (the vertical
integral at `1/2+ε` is `O(x^{1/2+ε}·(1/ε)·log²)` and blows up as `ε → 0`).
The §3 estimates of `ZetaRectangle.lean` are the vertical/horizontal inputs
for the `[1/2+ε, 2]` rectangle, not for this route. **The residue gap needs
the shift to `Re s → −∞` (the `Residue.lean` (R)+(G) route)**, which is what
was implemented. Documented in the new file's header comment.

### 2. `Residue.lean`'s `logDerivLeftHalfPlaneBound` (G) is FALSE as stated

Discovered by the parallel LHP burner (recorded in the `LeftHalfPlane.lean`
header, Dec 9, 2026): the `M`-independent vertical bound
`‖(L'/L)(-(M+1/2)+it)‖ ≤ C·(log (N(|t|+2)))²` cannot hold because
`(ζ'/ζ)(-(M+1/2)) ~ -log M` (functional equation + digamma reflection;
mpmath values `1.74, 2.99, -0.74, 1.62, -2.13, -3.66, -5.04` for
`M = 0, 1, 2, 5, 10, 50, 200`). **Therefore the (Gζ) def in this file uses
the CORRECTED form with `M` inside the logarithm**
(`≤ C·(log (M+|t|+2))²`), matching the LHP burner's corrected def described
in its header. The LHP file itself is mid-flight: its corrected defs
(`logDerivLeftHalfPlaneBoundCorrected`, `zeroAvoidingSequence`) are described
in its header but not yet present in the file (only lemmas through
`logDeriv_bound_of_three_halves_le_re` at line 654 exist); I stated my own
corrected (Gζ) def rather than mirroring a nonexistent one. The horizontal
clause is stated with `log²(Tₙ+2)`; it follows from the natural
functional-equation bound `log²(n+Tₙ+2)` up to a constant, since `Tₙ ≥ n`
gives `log(n+Tₙ+2) ≤ log 2 + log(Tₙ+2)` and `log(Tₙ+2) ≥ log 2`.

### 3. The corrected (Gζ) breaks `Residue.lean`'s dominated-convergence far-left vanishing

The majorant `log²(M+|t|+2)/(1+t²)` is `M`-dependent. The vanishing is
instead proved by **splitting at `|t| = M`**: the `|t| ≤ M` piece uses a new
`M²/2` denominator bound (`‖s‖‖s+1‖ ≥ (M+1/2)(M-1/2) ≥ M²/2`, giving
`O(log²(M+|t|+2)/M²)`, integrated over length `2M` → `4C·log²(2M+2)/M → 0`);
the `|t| > M` piece is the tail of the `M`-independent majorant
`log²(2(|t|+2))/(1+t²)`, vanishing by the reused
`majorantTailIntegral_tendsto_zero` at `N = 2`. Works even at `x = 1`, where
the `x^{-(M+1/2)}` decay does not help.

## File contents

- **Defs**: `zetaLogDerivLeftHalfPlaneBound` (Gζ, corrected form);
  `zetaArchimedeanResidue x M`
  (`−(ζ'/ζ)(0) + (ζ'/ζ)(−1)/x + ∑ k ∈ range (M/2+1), trivialZeroTerm 1 x k`);
  `zetaArchimedeanLimit x` (same with `∑'`);
  `zetaRectangleResidueIdentity` (Rζ, four-term boundary form exactly as
  `Residue.lean`'s `rectangleResidueIdentity`, RHS
  `2πi·((x:ℂ)/2 + zetaArchimedeanResidue x M − ∑ ρ ∈ zerosInRect 1 T, zeroSumMultTerm 1 x ρ)`).
- **§1**: `differentiableAt_perronIntegrand_zeta` (via Mathlib
  `differentiableAt_riemannZeta` + `AnalyticAt.deriv`);
  `continuous_perronIntegrand_zeta_re_two`;
  `perronIntegrand_zeta_integrable_re_two`;
  `continuous_perronIntegrand_zeta_re_neg` (needs `s ≠ 1` from
  `Re s = −(M+1/2) < 0`, plus `s ≠ 0`, `s+1 ≠ 0` via the integrality/`omega`
  argument copied from Residue).
- **§2**: `zetaPerronIntegrand_norm_le_re_neg` (pointwise, denominator
  `(1/4)(1+t²)`, copied from Residue's `perronIntegrand_norm_le_re_neg` with
  corrected log); `zetaPerronIntegrand_norm_le_re_neg_decayM` (pointwise
  `≤ 2C·log²(M+|t|+2)/M²` for `M ≥ 1`, denominator `M²/2`).
- **§3**: `zetaPerronIntegrand_integrable_re_neg` (fixed-`M` majorant via
  `log(M+|t|+2) ≤ log(M+2) + log(|t|+2)`).
- **§4**: `tendsto_four_mul_log_sq_two_mul_add_two_div`
  (`4C·log²(2M+2)/M → 0` from `tendsto_log_sq_div_atTop` at `N = 1` composed
  with `T = 2M`); `zetaFarLeftIntegral_tendsto_zero` (split argument);
  `zetaFarLeftTruncIntegral_tendsto_zero` (mirrors Residue's
  `farLeftTruncIntegral_tendsto_zero`).
- **§5**: `zetaArchimedeanResidue_bound` (`O(log x + 1)` uniformly in `M`,
  constant `‖(ζ'/ζ)(0)‖ + ‖(ζ'/ζ)(−1)‖ + 2`);
  `zetaArchimedeanResidue_tendsto_limit`; `zetaArchimedeanLimit_bound`.
- **§6**: `zetaResidueGapCorrected_of_identities` — mirrors
  `smoothedExplicitResidueGapCorrected_of_identities`; horizontal vanishing
  reuses `horizontalIntegral_tendsto_zero_left` at `N = 1`; summability from
  `zetaZeroSumMultiplicityBoundGapCorrected_of_GRH`.
- **Axiom audit** `#print axioms` lines for: `zetaResidueGapCorrected_of_identities`,
  `zetaFarLeftIntegral_tendsto_zero`, `zetaFarLeftTruncIntegral_tendsto_zero`,
  `zetaArchimedeanLimit_bound`, `perronIntegrand_zeta_integrable_re_two`,
  `zetaPerronIntegrand_integrable_re_neg`, `differentiableAt_perronIntegrand_zeta`.

Notes on the (Rζ) statement: the `s = 1` pole term `x/2` is justified by the
already-proved limit `perronIntegrand_residue_one` in `ZetaBound.lean`
(`(s−1)·perronIntegrand → x/2` as `s → 1`, punctured). Unlike even `χ ≠ 1`
there is no double pole at `s = 0` (`ζ(0) = −1/2 ≠ 0`, Mathlib
`riemannZeta_zero`): the `s = 0` residue is the constant `−(ζ'/ζ)(0)`, the
`s = −1` residue is `(ζ'/ζ)(−1)/x`, and trivial zeros `−2k` contribute the
`trivialZeroTerm` sum (same values as the even-`χ` case).

## Probes (verified before writing the file)

Probe file `/tmp/zres_probe1.lean`, run with `lake env lean` from the repo
root; final run `/tmp/zres_probe1b.log` = **exit 0**, no errors. It verified
signatures via `#check` and three proof fragments (P1–P3). Fix learned:
`analyticOn_riemannZeta` takes the point explicitly:
`analyticOn_riemannZeta s (Set.mem_compl_singleton_iff.mpr hs)` — the bare
`analyticOn_riemannZeta hs` errors with "Application type mismatch: argument
hs has type s ≠ 1 but is expected to have type ℂ". Also confirmed:
`tendsto_natCast_atTop_atTop` is **root-namespace** (declared in
`Mathlib/Order/Filter/AtTopBot/Archimedean.lean` before `namespace Filter`),
so `Filter.tendsto_natCast_atTop_atTop` is an unknown constant.

## Check history — every Lean error verbatim with fix

### Check 1 (`/tmp/zres1.log`, exit 1, 14 errors)

**E1. `430:45: error(lean.unknownIdentifier): Unknown identifier 'hG'`**
(in `zetaPerronIntegrand_integrable_re_neg`, the `refine ... mono'` line).
Cause: `obtain ⟨...⟩ := hG` clears its scrutinee (rcases clears the major
premise), so `hG` is gone by the `refine`. Fix: `have hG' := hG` before the
obtain, obtain from the copy — and (see E15) use the **original** `hG`
afterwards, not the copy.

**E2. `457:4: error: linarith failed to find a contradiction`** (in `hlog2`).
Goal (negated): `2 * log (↑M + 2) ^ 2 + 2 * log (|t| + 2) ^ 2 < log (↑M + |t| + 2) ^ 2`.
Cause: `nlinarith [hlog1, hb, hc, sq_nonneg ...]` lacked `0 ≤ log(M+|t|+2)`
— without `a ≥ 0`, `a ≤ b + c` does not give `a² ≤ (b+c)²`. Fix: add
`ha : 0 ≤ log(M+|t|+2)` via `Real.log_nonneg` and pass it to nlinarith.

**E3. `460:8: error: Tactic 'apply' failed: could not unify the type of
'mul_le_mul_of_nonneg_right ?m.1168 ?m.1169' ... with the goal
‖perronIntegrand ...‖ ≤ C * log ... ^ 2 * 1 * (4 * (1 + t ^ 2)⁻¹)`**
Cause: the goal LHS `‖f‖` is not a product, so `mul_le_mul_of_nonneg_right`
cannot unify — the `hA` transitivity step was missing. Fix: wrap in
`le_trans hA (by apply mul_le_mul_of_nonneg_right _ (by positivity); exact ...)`.
Same fix applied at the two other calc sites (full-vanishing `htail`,
truncated `htailF`).

**E4. `478:6: error(lean.unknownIdentifier): Unknown constant
'Filter.tendsto_natCast_atTop_atTop'`** and **`507:7`** (same, in `htail0`).
Cause: root-namespace name (see Probes). Fix: drop the `Filter.` prefix.

**E5. `476:28: error: unsolved goals`** (`Tendsto (fun M => 4 * C * log (2 * ↑M + 2) ^ 2 / ↑M) atTop (𝓝 0)`).
Consequence of E4 (`hcomp` was sorry). Resolved by the E4 fix.

**E6. `516:57: error(lean.unknownIdentifier): Unknown identifier 'hG'`**
(in `zetaFarLeftIntegral_tendsto_zero`, the `hdecomp` hint). Same cause as
E1. Fix: same copy pattern (see E15 for the correct final form).

**E7. `620:14` / `743:10`: `mul_le_mul_of_nonneg_right` apply failures.**
Same as E3. Fix: `le_trans hA` wrapper at both sites.

**E8. `627:8: error: No goals to be solved`** (the `positivity` after
`rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]`).
Cause: the `rw` already closed the goal (`0 ≤ 0` via auto-rfl). Fix: delete
the `positivity` line.

**E9. `638:4: error: Type mismatch ... Tendsto ... (𝓝 (0 + 0)) but is
expected to have type Tendsto ... (𝓝 0)`** (`.add` of the two tendsto
pieces). Fix: `exact (by simpa using (tendsto_four_mul_log_sq_two_mul_add_two_div hC).add htail0)`.

**E10. `666:4: error: Type mismatch: After simplification, term h has type
@Tendsto ℕ ℝ ((fun T => ...) ∘ T) atTop (𝓝 0) but is expected to have type
@Tendsto ℕ ℝ (fun n => ...) atTop (𝓝 0)`** (truncated `htail` simpa).
Cause: `simpa only [Nat.cast_ofNat, Function.comp_apply]` cannot unfold an
*unapplied* composition. Fix: `refine h.congr (fun n => ?_); simp` (see E17).

**E11. `687:4: error: ring failed, ring expressions not equal`** (truncated
`hdecomp`, `linear_combination -h1`). Cause: wrong sign — goal diff equals
`+h1` diff here (goal `∫Ioc = ∫ − ∫Iocᶜ`, `h1 : ∫Iocᶜ = ∫ − ∫Ioc`),
not `−h1` as in the full-vanishing `hdecomp` (goal `∫ = ∫Ioc + ∫Iocᶜ`).
Fix: `linear_combination h1` (the full-vanishing one keeps `-h1`).

**E12. `824:34: error: Tactic 'rewrite' failed: Did not find an occurrence
of the pattern ‖↑x‖`** (archimedean `h1` calc step, `rw [norm_neg, norm_div, hnormx]`).
Cause: `rw [norm_div]` rewrites only the first matched instantiation
(`‖deriv 0 / L 0‖`), not the second (`‖(deriv/L) / ↑x‖`). Fix:
`rw [norm_neg, norm_div, norm_div, hnormx]`.

**E13. `829:10: error: Tactic 'apply' failed: could not unify the type of
'add_le_add_left ?m.659 ?m.660' ... ?m.654 + ?m.660 ≤ ?m.655 + ?m.660 with
the goal ‖A‖ + ‖B‖/x ≤ ‖A‖ + ‖B‖`**. Cause: in this Mathlib rev
`add_le_add_left h c : a + c ≤ b + c` (adds on the right); the goal's common
part `‖A‖` is on the left, so unification conflicts on the shared addend.
Fix: prove `hle : ‖B‖/x ≤ ‖B‖` by the existing div calc, then `linarith [hle]`.

**E14. `push_neg` deprecation warnings** (4 sites, lines 592/597/709/714).
Fix: `push_neg at ht` → `push Not at ht`, `push_neg at h1` → `push Not at h1`.

### Check 2 (`/tmp/zres2.log`, exit 1, 6 errors)

**E15. `431:45` / `523:57: error(lean.unknownIdentifier): Unknown identifier 'hG''`.**
Cause (the subtle one): the check-1 fix used the *copy* `hG'` in the
refine/hint — but `obtain ... := hG'` clears `hG'` too. The copy must be
the scrutinee only; the original `hG` survives and is what later steps use
(the truncated proof already had this pattern right). Fix: refine/hint use
`hG`, not `hG'`.

**E16. `486:9: error: Application type mismatch: The argument hmul has type
Tendsto (fun x => 8 * C * ((fun T => log (↑1 * (T + 2)) ^ 2 / T) ∘ fun x => 2 * ↑x) x)
atTop (𝓝 (8 * C * 0)) but is expected to have type Tendsto ?m.123 atTop (𝓝 0)`**
(in `tendsto_four_mul_log_sq_two_mul_add_two_div`, `hmul.congr`).
Cause: `hmul`'s limit is `𝓝 (8*C*0)`, not defeq to `𝓝 0`, and `Tendsto.congr`
needs the same target. Fix: intermediate
`hmul0 : Tendsto (fun M => (8*C) * (log (2*↑M+2)^2 / (2*↑M))) atTop (𝓝 0)`
via `simpa only [Nat.cast_one, one_mul, mul_zero, Function.comp_apply] using hmul`,
then `refine hmul0.congr (fun M => ?_)` with the existing `by_cases`/`field_simp`/`ring`
(no `rw [Nat.cast_one, one_mul]` needed any more).

**E17. `515:4` / `673:4: error: Type mismatch: After simplification, term h
has type @Tendsto ℕ ℝ ((fun T => ...) ∘ Nat.cast) atTop (𝓝 0) ...`**
(`htail0` and truncated `htail`). Same cause as E10. Fix:
`refine h.congr (fun M => ?_); simp` (resp. `fun n`). The other two
`simpa only [Nat.cast_ofNat, Function.comp_apply] using h` sites (lines
~586, ~705) were fine and are unchanged.

**E18. `750:10`: `mul_le_mul_of_nonneg_right` apply failure** (truncated
`htailF` calc). Same as E3 — this was the third calc site, missed in the
check-1 batch because `muse.edit` replaces the first occurrence only. Fix:
`le_trans hA` wrapper.

### Check 3 (`/tmp/zres3.log`, exit 0, 1 linter warning)

All 7 `#print axioms` lines show standard axioms only; 0 `sorryAx`.
Remaining: `480:53: warning: Variable name 'hC' is not explicitly referenced`
in `tendsto_four_mul_log_sq_two_mul_add_two_div` (the hypothesis is
mathematically unnecessary there). Fix: rename binder to `_hC` (callers
pass it positionally, unaffected).

### Check 4 (`/tmp/zres4.log`, exit 0, clean)

```
lake env lean ExplicitFormulaCore/ZetaResidue.lean   # from repo root, PATH with $HOME/.elan/bin
```
Output: only the pre-existing `manifest out of date` lake warning; all 7
audited theorems depend on axioms `[propext, Classical.choice, Quot.sound]`;
`grep -c sorryAx /tmp/zres4.log` = 0; `grep -n "sorry\|admit\|axiom"` on the
file hits only the header comment and the `#print axioms` lines. **Exit 0.**

## What IS proved in this file (all exit 0, standard axioms only)

- `zetaResidueGapCorrected_of_identities` — the conditional reduction.
- `zetaFarLeftIntegral_tendsto_zero`, `zetaFarLeftTruncIntegral_tendsto_zero`
  — the far-left vanishing, conditional on (Gζ).
- `zetaArchimedeanLimit_bound` — the archimedean `O(log x + 1)` bound.
- `perronIntegrand_zeta_integrable_re_two`, `zetaPerronIntegrand_integrable_re_neg`,
  `differentiableAt_perronIntegrand_zeta` — the §1/§3 infrastructure.

## What remains (NOT proved, honest status)

- **(Rζ) `zetaRectangleResidueIdentity`** — open. Needs rectangle Cauchy +
  principal-part subtraction + trivial-zero classification for ζ
  (multi-session work; the Residue burner likewise did not attempt (R)).
- **(Gζ) `zetaLogDerivLeftHalfPlaneBound`** (corrected form) — open; it is the
  parallel LHP burner's job (`ExplicitFormulaCore/LeftHalfPlane.lean` — do not
  touch; that burner is still running in this same working tree).
- Once (Rζ) + (Gζ) are proved, `zetaResidueGapCorrected` follows from
  `zetaResidueGapCorrected_of_identities` + `hGRH`, and the corrected ζ
  assembly follows via `zetaSmoothedAssemblyGapCorrected_of_gaps` +
  `zetaZeroSumMultiplicityBoundGapCorrected_of_GRH` (both already proved).

## Coordinator's verification addendum (Dec 9, ~13:30 CST)

The burner's "exit 0, standard axioms only" claim was checked with
`lake env lean ExplicitFormulaCore/ZetaResidue.lean` — which does NOT
apply the lakefile's leanOptions. `lakefile.toml:26` sets
`autoImplicit = false`, and under `lake build` (what CI runs) the file
FAILED: 4 errors, `Unknown identifier C` at lines 480–487
(`tendsto_four_mul_log_sq_two_mul_add_two_div` used `C` with no binder),
plus a synthetic-sorry cascade (`declaration uses sorry` at line 505,
`sorryAx` in the axiom audit of the main theorem and both far-left
vanishing theorems). There is no literal `sorry` in the source; the
sorry was Lean's error recovery. Root cause: one missing binder.
Coordinator fix: `{C : ℝ}` added to the theorem binder (line 480);
call site at line 649 (`tendsto_four_mul_log_sq_two_mul_add_two_div hC`)
is unchanged and elaborates. After the fix:
`lake build ExplicitFormulaCore.ZetaResidue` exit 0; axiom probe of all
14 theorems: standard axioms only, 0 sorryAx, 0 errors; the only sorry
warnings in the build are the 4 by-design ones in `Spec.lean`.
**Process lesson: `lake env lean` is NOT the authoritative check —
`lake build` is.** Every burner check from now on must end with
`lake build <Module>` (or the full root-module build), never `lake env lean` alone.

## Constraints observed

- Worked only in `ExplicitFormulaCore/ZetaResidue.lean` +
  `research/E-TRACE-ZRES.md`. No other file modified; no git commands run;
  `ExplicitFormulaCore/LeftHalfPlane.lean` untouched.
- No `sorry`/`admit`/`axiom` in the proved file. GRH enters only as the
  explicit Prop hypothesis `GRHZerosOnLine`. Nothing here is claimed
  ZFC-unconditional.
- One Lean job at a time, detached; checks took ~2–7 min wall each.
