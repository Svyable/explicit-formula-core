# E-TRACE-3CORE3-ZLHP — the ζ left-half-plane log-derivative bound (3CORE-3, burner B1)

Burner B1 (3CORE-3). Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
Working tree: `~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`.
Deliverable: `ExplicitFormulaCore/ZetaLeftHalfPlane.lean` + this trace.
No other file modified; no git commands run.

Target: first two clauses of `zetaLogDerivLeftHalfPlaneBound` (Gζ) in
`ZetaResidue.lean` (~97-115): the vertical bound with `M` INSIDE the
logarithm (`‖(ζ'/ζ)(-(M+1/2)+it)‖ ≤ C·(log (M+|t|+2))²`) plus
nonvanishing on those lines. The third clause (horizontal, `Tₙ`
sequence) is another burner's job.

## 1. Route (mirror of LeftHalfPlane.lean at χ = 1, N = 1)

All of Stage A/B of `LeftHalfPlane.lean` is χ-general (`NeZero N` only)
and is imported, not copied: digamma reflection, `norm_cot_pi_eq_one`,
the `line_*_ne_neg_nat` lemmas, `Gammaℝ_logDeriv_eq_of_ne`,
`gammaFactor_logDeriv_eq_of_*_of_ne`, `differentiableAt_gammaFactor_of_ne`,
`logDeriv_transfer`, `gammaFactor_ne_zero_of_line`,
`gammaFactor_ne_zero_of_pos_re`, `ne_neg_nat_of_pos_re`,
`summable_vonMangoldt_div_rpow`. Only the pieces that genuinely need
`χ ≠ 1` or `2 ≤ N` are re-proved for ζ:

* Dirichlet-series bound at `Re ≥ 3/2` (`zeta_logDeriv_bound_of_three_halves_le_re`):
  copy of `logDeriv_bound_of_three_halves_le_re` with χ := 1, dropping
  `hχ` (it was UNUSED in the original — linter warning in E-TRACE-LHP
  §4). `neg_logDeriv_LFunction_eq` (Basic.lean) is χ-general.
* Gamma-factor bound (`zetaGammaFactor_logDeriv_bound_of_line`): copy of
  `gammaFactor_logDeriv_bound_of_line` with the log taken at the literal
  `2`, i.e. `L := log (2*(M+|t|+2))`, so `1 ≤ L`, `log π ≤ L` hold
  (`4 ≤ 2*(M+|t|+2)`). The `2 ≤ N` hypothesis is what fails at N = 1;
  the `key` step's `2*(M+|t|+2) ≤ N*(M+|t|+2)` becomes `le_rfl`.
  Final conversion `L = log 2 + L₀ ≤ 2*L₀` (with `L₀ = log (M+|t|+2) ≥ log 2`)
  costs a factor 4 in the final constant.
* FE log-derivative (`zetaCompletedLogDeriv_FE`): NOT a copy of
  `completedLFunction_logDeriv_FE` (which needs `differentiable_completedLFunction`,
  i.e. χ ≠ 1). Instead, differentiate the identity
  `ξ(1-s) = ξ(s)` — from `completedLFunction_modOne_eq` +
  `completedRiemannZeta_one_sub` — at `s = 1-u`, using the pointwise
  `DirichletCharacter.differentiableAt_completedLFunction` (needs only
  `s ≠ 0` and `s ≠ 1` at N = 1, χ = 1). Gives
  `(ξ'/ξ)(u) = -(ξ'/ξ)(1-u)` with no `log N` term (`log 1 = 0`).
* Nonvanishing (`zetaLFunction_ne_zero_of_line`): mirror of
  `LFunction_ne_zero_of_line`, with `W(1) = 1` avoided entirely — use
  `ξ(u) = ξ(1-u)` directly (FE identity above), `L(v) ≠ 0` from
  `DirichletCharacter.LFunction_ne_zero_of_one_le_re` with the `Or.inr`
  branch (`v ≠ 1`, since `v.re = M+3/2`), `γ(v) ≠ 0` from
  `gammaFactor_ne_zero_of_pos_re`, `γ(u) ≠ 0` from
  `gammaFactor_ne_zero_of_line`. No use of `rootNumber_ne_zero_of_primitive`
  or `LFunction_ne_zero_of_re_nonpos_of_not_trivial_even` (both need χ ≠ 1).
* Transfer (`zetaLogDeriv_FE`): mirror of `logDeriv_FE` via
  `logDeriv_transfer` at `u` and at `1-u`, with `differentiableAt_LFunction`
  (`Or.inl`, `s ≠ 1`) in place of `differentiable_LFunction` (χ ≠ 1).
  `linear_combination hTu + hFE + hTv` as in the original.
* Assembly (`zetaLogDerivLeftHalfPlaneVerticalBound`): mirror of
  `logDerivLeftHalfPlaneVerticalBound_of_primitive` with `C := 4*(C₃+1+2*Kg)`.

GRH enters nowhere. Unconditional (FE + Dirichlet series).

## 2. Lean errors, verbatim with fixes

Checks run as (one at a time, detached):
`cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
export PATH="$HOME/.elan/bin:$PATH" &&
timeout 1200 lake env lean ExplicitFormulaCore/ZetaLeftHalfPlane.lean`

### Round 1 — Stage 1 (log helpers + Dirichlet-series bound), exit 0 (~10s)
No errors. The `χ = 1` copy of `logDeriv_bound_of_three_halves_le_re`
elaborated first try (the dropped `hχ` was genuinely unused).

### Round 2 — Stage 2 (gamma-factor bound), exit 0 (~23s)
No errors. The `N := 2` log copy elaborated first try.

### Round 3 — Stage 3 (FE + nonvanishing + transfer + assembly), exit 1 (~61s), 4 errors
1. `zetaCompletedLogDeriv_FE`, `hdiff.hasDerivAt.comp (1 - u)`:
   "Application type mismatch: ... expected to have type
   `HasDerivAt ?m ?m (1 - id (1 - u))`". The `.comp` expects the outer
   `HasDerivAt` at the literal point `1 - (1 - u)`; `hdiff` was stated
   at `u`, and `1 - (1 - u)` is not definitionally `u`. Fix: state
   `hdiff` at `1 - (1 - u)` and `rw [show (1:ℂ) - (1 - u) = u by ring]`
   first — exactly as in `completedLFunction_logDeriv_FE`.
2./3. `zetaLFunction_ne_zero_of_line` (line 514) and the main theorem
   (line 664): `DirichletCharacter.LFunction_ne_zero_of_one_le_re`
   takes `χ` as an EXPLICIT first argument
   (`... (Or.inr hv1)` was elaborated as the character argument).
   Fix: `DirichletCharacter.LFunction_ne_zero_of_one_le_re
   (1 : DirichletCharacter ℂ 1) (Or.inr hv1) (by linarith)`.
   (The accompanying `linarith failed to find a contradiction / ⊢ False`
   errors were cascades of the misapplication.)
4. `#print axioms` showed `sorryAx` — cascade of the above errors.

### Round 4 — exit 0 (~49s), 4 linter warnings, axioms standard-only
Warnings: `hξu`, `hξv`, `hv0`, `hv1` unused in `zetaCompletedLogDeriv_FE`.
Real finding: the FE log-derivative needs NO nonvanishing hypotheses —
after rewriting with `ξ(u) = ξ(1-u)` and the derivative relation, the
two sides of the goal are the same term. Fix: drop `hξu`, `hξv`,
`hv0`, `hv1` from `zetaCompletedLogDeriv_FE` (now only `hu0`, `hu1`),
and drop the now-dead `hξu`/`hξv` blocks in `zetaLogDeriv_FE`.

### Round 5 — exit 0 (~60s), NO warnings, axioms standard-only
```
'ExplicitFormulaCore.zetaLogDerivLeftHalfPlaneVerticalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`/`admit`/`axiom` in the file (grep clean apart from the
header comment and the `#print axioms` line itself).

## 3. Final verification

Authoritative check (what CI runs):
```
cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
export PATH="$HOME/.elan/bin:$PATH"
timeout 1500 lake build ExplicitFormulaCore.ZetaLeftHalfPlane
exit=0 — "Build completed successfully (3746 jobs)"
info: ExplicitFormulaCore/ZetaLeftHalfPlane.lean:746:0:
  'ExplicitFormulaCore.zetaLogDerivLeftHalfPlaneVerticalBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
(All warnings in the build output are from pre-existing files
(`Spec.lean` sorries, `LeftHalfPlane`/`ZeroCounting` unused section
variables); none from `ZetaLeftHalfPlane.lean`.)

Declarations in `ExplicitFormulaCore/ZetaLeftHalfPlane.lean`
(`grep -n "^lemma \|^theorem "`):
- `four_le_two_mul_M_add_two`, `one_le_log_two_M_add_two`,
  `log_pi_le_log_two_M_add_two`
- `zeta_logDeriv_bound_of_three_halves_le_re`
- `zetaGammaFactor_logDeriv_bound_of_line`
- `zetaCompletedFE`, `zetaCompletedLogDeriv_FE`
- `zetaLFunction_ne_zero_of_line`, `zetaLogDeriv_FE`
- `zetaLogDerivLeftHalfPlaneVerticalBound` (the target theorem)

Constant produced: `C = 4 * (C₃ + 1 + 2*Kg)` where
`C₃ = ∑' n, Λ(n)/n^{3/2}` and `Kg = (1 + Cq + π)/2` with `Cq` from
`digamma_norm_le_of_quarter_re`. The factor 4 comes from the final
conversion `log(2*(M+|t|+2)) = log 2 + log(M+|t|+2) ≤ 2*log(M+|t|+2)`.
