# E-TRACE-ZRECT — the ζ contour-shift assembly (3CORE-2, ZRECT burner, Dec 9, 2026)

Trace for the ZRECT burner. Deliverable: `ExplicitFormulaCore/ZetaRectangle.lean`
(new file only; nothing else touched) + this trace. Branch `3core-2/zeta-assembly`
(commit 4108357). Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.

## 0. Target (read character-for-character in `SmoothedBound.lean` ~205–245)

`zetaSmoothedAssemblyGap : Prop` —
`zetaLogDerivOffLineBound → ∃ C ≥ 0, ∀ x ≥ 1,
‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖
≤ C * Real.sqrt x * (Real.log x) ^ 2`.

## 1. Verdict — the target as stated is FALSE (proved in Lean, §2)

At `x = 1` the left side is `‖0 - 1/2‖ = 1/2` and the right side is
`C * √1 * (log 1)² = 0` for every `C`. The smoothed sum at `x = 1` is `0`:
the only summand is `n = 1`, with `Λ 1 = 0` and weight `1 - 1/1 = 0`
(`chebPsiSmooth_one_eq_zero_at_one`, proved by `unfold` + `norm_num`).
So the existential bound the gap would deliver is unconditionally false
(`not_zetaSmoothedAssemblyBound`), and the gap cannot follow from the
pole-subtracted bound (`not_zetaSmoothedAssemblyGap_of_bound`:
`zetaLogDerivOffLineBound → ¬ zetaSmoothedAssemblyGap`). The same flaw
hits the level-1 `Spec.smoothed_explicit_bound` instance
(`not_smoothedExplicitBound_one_level_one` — its conclusion, as
delivered by `smoothed_explicit_bound_one_of_zeta_gaps`, is the same
false existential). The combination theorem itself is unaffected as an
implication (its hypothesis is the false gap), but it can never be
applied to a true conclusion at level 1.

The E-TRACE-ZETA §1 sanity claim that the gap is "TRUE as stated"
confused it with Bach part 3 (`‖ψ_smooth(1,x) - x/2‖ ≤ √x/20 + 3`),
whose `+ 3` constant is exactly what saves the `x → 1` regime. The
`χ ≠ 1` analogue is fine (main term `0`, sum `0` at `x = 1`), which is
presumably why the flaw was missed. LESSON (same family as the 786
stale-page lesson): a `∀ x ≥ 1, … ≤ C·√x·(log x)²` bound with a
nonzero main term must be checked at `x = 1` before any assembly work
— `log 1 = 0` kills every such statement whose left side is nonzero
at `x = 1`.

The fix is the corrected form with `(log x + 1)²` in place of
`(log x)²` (equivalently `log (2x)`, or an additive constant): the
`+ 1` is `1` at `x = 1`, where the left side is `1/2`.

## 2. Per-piece status (all in `ExplicitFormulaCore/ZetaRectangle.lean`, exit 0)

- **(§1) Negation — PROVED.**
  `chebPsiSmooth_one_eq_zero_at_one`,
  `not_zetaSmoothedAssemblyBound`,
  `not_zetaSmoothedAssemblyGap_of_bound`,
  `not_smoothedExplicitBound_one_level_one`. Standard axioms only.
- **(§2) Corrected gaps + combination — PROVED.**
  Defs `zetaResidueGapCorrected` (residue identity, error
  `O(log x + 1)`), `zetaZeroSumMultiplicityBoundGapCorrected`
  (multiplicity-weighted zero sum `≪ √x·(log x + 1)²`),
  `zetaSmoothedAssemblyGapCorrected` (the true assembly form).
  Theorem `zetaSmoothedAssemblyGapCorrected_of_gaps`: the two gaps
  imply the corrected assembly, constant `C₂ + C₁`, via
  `log x + 1 ≤ √x·(log x + 1)²` for `x ≥ 1`
  (`1 ≤ √x·(log x + 1)`). Standard axioms only.
  Note on the residue-gap sign: `ψ_smooth = x/2 − ∑' ρ, m_ρ·x^ρ/(ρ(ρ+1))
  + O(log x + 1)`, so the stated form is `‖ψ_smooth − x/2 + ∑'‖`.
  For ζ the `O(1)` form is plausibly true too (`ζ(0) = −1/2 ≠ 0`, so
  unlike even `χ ≠ 1` there is no double pole at `s = 0`); the
  `O(log x + 1)` form is stated to be safe at `x = 1`.
  Note on the zero-sum gap: the uncorrected
  `zeroSumMultiplicityBoundGap (1 : DirichletCharacter ℂ 1)` is false
  at `x = 1` for the same reason (its left side at `x = 1` is the
  constant `‖∑_ρ m_ρ/(ρ(ρ+1))‖` — nonzero in the classical explicit
  formula, though that nonvanishing is NOT proved here; the corrected
  def is what is used, and its truth does not depend on it).
- **(§3) Pole-subtracted estimates — PROVED** (the estimates the
  rectangle route needs, conditional on the pole-subtracted bound
  as a hypothesis `hbound`, exactly as the `χ ≠ 1` off-line lemmas
  in `ExplicitFormula.lean` take theirs).
  * `perronIntegrand_zeta_norm_le_of_re_half_eps` (vertical,
    `ε ≤ 1/4`): `‖perronIntegrand 1 x ((1/2+ε) + t·i)‖
    ≤ ((C₀/ε)·(log (|t|+2))² + 4)·x^(1/2+ε)·(2·(1+t²)⁻¹)`.
    Route: `(ζ'/ζ) = ((ζ'/ζ) + 1/(s−1)) − 1/(s−1)`; the first piece
    is `≤ (C₀/ε)·log²` by `hbound`, the polar piece is
    `‖1/(s−1)‖ ≤ 1/(1/2−ε) ≤ 4` from `‖s−1‖² = (1/2−ε)² + t²`;
    the kernel estimate is copied from
    `perronIntegrand_norm_le_of_re_half_eps_offLine`.
  * `perronIntegrand_zeta_norm_le_horizontal` (height `T ≥ 1`):
    `‖perronIntegrand 1 x s‖
    ≤ ((C₀/ε)·(log (T+2))² + 1)·x²/T²` for `1/2+ε ≤ Re s ≤ 2`,
    `|Im s| = T`. Route: same decomposition; on `|Im s| = T`,
    `‖1/(s−1)‖ ≤ 1/T ≤ 1` since `|s−1| ≥ |Im s|`; kernel `x²/T²`
    as in `perronIntegrand_norm_le_horizontal_of_offLine`.

## 3. What remains (not attempted here)

1. **`zetaResidueGapCorrected`** — the ζ rectangle residue identity:
   the finite-rectangle identity on `[1/2+ε, 2] × [−T, T]` with the
   `s = 1` pole term (residue `x/2`, proved as
   `perronIntegrand_residue_one` in `ZetaBound.lean`) plus the
   §3 estimates, taking `T → ∞` (horizontal vanishing from the
   horizontal estimate) and `ε → 0` (or the zero-sum route at fixed
   `ε`). This is the exact analogue of the Residue burner's
   `rectangleResidueIdentity` (R) + `logDerivLeftHalfPlaneBound` (G)
   reduction for `χ ≠ 1`, with the extra `s = 1` pole and without the
   `s = 0` double pole. The §3 estimates are its vertical/horizontal
   inputs; the identity itself needs the rectangle Cauchy theorem
   applied to the pole-subtracted integrand.
2. **`zetaZeroSumMultiplicityBoundGapCorrected`** — the ζ
   multiplicity-weighted zero-sum bound under GRH. Route: multiplicity
   bound `m_ρ ≪ log (|γ| + 2)` from the proved sharp interval count
   `zetaPoleRemoved_interval_zero_count` (via the divisor of the
   entire `zetaPoleRemoved`, whose divisor at `ρ` in the strip equals
   the ζ-multiplicity), then the dyadic-block replay of
   `Multiplicity.lean` at level 1 with `(log x + 1)` in place of
   `log (N·x)` (the `χ ≠ 1` proof's `log (N·x) ≥ log 2` step, which
   uses `N ≥ 2`, must be re-derived from `log x + 1 ≥ 1`). The
   general-level dyadic machinery (`zeroBlockGen`,
   `zeroTerm_norm_gen`) is already `χ`-general; only the multiplicity
   lemmas (`LZeroMultiplicity_nonneg`, `zeroMultiplicity_bound`)
   are `χ ≠ 1`-specific and need ζ versions.
3. **Consequence for the Spec target:** `Spec.smoothed_explicit_bound`
   at `χ = 1`, `N = 1` is false as stated (same `x = 1` flaw,
   `not_smoothedExplicitBound_one_level_one`). It needs the same
   correction (`(log x + 1)²`, or `x ≥ 2`, or an additive constant)
   before any assembly can close it. The corrected assembly
   (`zetaSmoothedAssemblyGapCorrected`) is the true level-1 target.

## 4. Lean errors and fixes

- `sq_le_sq₀` in this Mathlib rev is the iff
  `a ^ 2 ≤ b ^ 2 ↔ a ≤ b` (given `0 ≤ a`, `0 ≤ b`): use `.mp` to go
  from squared to plain. Exact error (first attempt, `apply`):
  `could not unify ... (1/2 − ε)^2 ≤ ‖?‖^2 ↔ 1/2 − ε ≤ ‖?‖ with the
  goal 1/2 − ε ≤ ‖s − 1‖`; and with `.mpr`: `could not unify the
  conclusion of ... .mpr (1/2 − ε)^2 ≤ ‖?‖^2 with the goal
  1/2 − ε ≤ ‖s − 1‖`. Fix: `apply (sq_le_sq₀ …).mp`.
- `rw [hdecomp]` in a calc step rewrites the `deriv/L` pattern on
  BOTH sides of the equation (the RHS contains it too), producing a
  doubled term. Fix: `congrArg norm hdecomp` as the calc step.
- `div_le_div₀` takes nonnegativity of the RHS numerator `b`, not of
  `a`: first argument is `0 ≤ b`. Exact error: `argument norm_nonneg
  has type 0 ≤ ‖?‖ but is expected to have type
  0 ≤ C₀/ε * log² + 4`. Fix: `mul_nonneg hcoeff0 (rpow_nonneg …)`.
- `chebPsiSmooth_one_eq_zero_at_one`: `unfold chebPsiSmooth; norm_num`
  closes it directly (the `n = 1` term vanishes both via `Λ 1 = 0`
  and via the weight `1 − 1/1 = 0`).
- `‖(0 : ℂ) − ((1 : ℝ) : ℂ) / 2‖ = 1/2`: `norm_num` closes it.
- Probe file `/tmp/probe1.lean` (three examples) passed exit 0 before
  the main file was written.

## 5. Final verification (Dec 9, 2026)

- `lake env lean ExplicitFormulaCore/ZetaRectangle.lean`
  (`/tmp/zrect4.log`): **exit 0**.
- `lake build ExplicitFormulaCore.ZetaRectangle`
  (`/tmp/zrect5.log`): **exit 0**, "Build completed successfully
  (3746 jobs)".
- `#print axioms` output verbatim (also in the file, lines ~389–395):

```
'ExplicitFormulaCore.chebPsiSmooth_one_eq_zero_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.not_zetaSmoothedAssemblyBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.not_zetaSmoothedAssemblyGap_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.not_smoothedExplicitBound_one_level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaSmoothedAssemblyGapCorrected_of_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.perronIntegrand_zeta_norm_le_of_re_half_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.perronIntegrand_zeta_norm_le_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `grep -n "sorry" ExplicitFormulaCore/ZetaRectangle.lean`: only hit
  is the header comment ("No `sorry` in this file").
- `wc -l ExplicitFormulaCore/ZetaRectangle.lean` — 395 lines.
- `git status` (branch `3core-2/zeta-assembly`): this burner's files
  are `?? ExplicitFormulaCore/ZetaRectangle.lean` and
  `?? research/E-TRACE-ZRECT.md`, both uncommitted.
  `ExplicitFormulaCore/Residue.lean` and `research/E-TRACE-RES.md`
  (parallel burner) untouched. No git checkout/branch/commit/push
  commands run. No other file modified.
