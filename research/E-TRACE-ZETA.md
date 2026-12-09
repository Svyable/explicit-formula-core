# E-TRACE-ZETA — the χ = 1 gaps (3CORE-2, ζ burner, Dec 9, 2026)

Trace for the ζ burner. Deliverable: `ExplicitFormulaCore/ZetaBound.lean`
(new file only; nothing else touched). Branch `3core-2/smoothed-exp3`.
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.

## 0. Targets (read character-for-character in `ExplicitFormulaCore/SmoothedBound.lean` ~205–245)

- `zetaLogDerivOffLineBound : Prop` — `∃ C₀ ≥ 0, ∀ ε ∈ (0,1], ∀ s,
  1/2+ε ≤ Re s ≤ 2 → ‖deriv (LFunction (1 : DirichletCharacter ℂ 1)) s
  / LFunction (1 : DirichletCharacter ℂ 1) s + 1/(s−1)‖
  ≤ (C₀/ε)·(log(|s.im|+2))²`.
  The plain off-line bound is FALSE for χ = 1 (the pole at s = 1 makes
  (ζ′/ζ)(s) ~ −1/(s−1)); the bound is for the pole-subtracted function.
- `zetaSmoothedAssemblyGap : Prop` — `zetaLogDerivOffLineBound →
  ∃ C ≥ 0, ∀ x ≥ 1, ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x − x/2‖
  ≤ C·√x·(log x)²`.
  Together they give the χ = 1 instance of the Spec exponent-2 statement at
  level 1 via the proved combination theorem
  `smoothed_explicit_bound_one_of_zeta_gaps` (not touched).
  The sharp form is `Spec.bach_lemma1_part3`
  (`‖ψ_smooth(1,x) − x/2‖ ≤ √x/20 + 3`); the assembly gap is the level-1,
  O(√x·log²x) form, not the sharp constants.

## 1. Sanity checks (both defs TRUE as stated)

- `zetaLogDerivOffLineBound` is TRUE under GRH (classical (C₀/ε)·log²
  shape for the pole-subtracted function).
- `zetaSmoothedAssemblyGap` is TRUE as stated (Bach part 3 is even
  sharper), BUT it is **not** a corollary of the off-line bound by the
  existing contour-shift route: the χ ≠ 1 exponent-3 assembly
  (`smoothed_explicit_bound_of_logDeriv_bound_offLine`,
  `ExplicitFormula.lean` ~2350, taking ε = 1/log x) loses a log, giving
  exponent 3, not 2. Any ε gives (1/ε)·x^ε·log², minimized at
  ε ~ 1/log x → log³. So the assembly gap's proof needs the
  residue/zero-sum route, not the fixed-ε contour shift.
- Main term is exactly x/2 at level 1, no extra constant:
  `mainTermSmooth_eq_of_one` is proved in `SmoothedBound.lean`, and the
  Perron-integrand residue at s = 1 is x/2 — now PROVED here as (Z7)
  `perronIntegrand_residue_one`.
- s = 1 wrinkle (verified firsthand in Mathlib, Dec 9, 2026):
  `riemannZeta 1 ≠ 0` (Mathlib defines ζ(1) as the constant term −γ,
  nonzero) and `1/(s−1) = 0` by `inv_zero` at s = 1, so the LHS at s = 1
  is the finite constant ‖deriv ζ 1 / ζ 1‖. Handled as a separate case
  in the reduction theorem (constant absorbed into C₀).

## 2. Route decision

Do NOT copy the χ ≠ 1 (B) machinery in `LogDeriv.lean` (~6545 lines,
specialized to `LFunction χ` with χ ≠ 1: `differentiable_LFunction hχ`,
convexity bound `LFunctionConvexityBound_of_ne_one` which is FALSE for
χ = 1 per `not_LFunctionConvexityBound_one`, `circle_bound` needing
primitivity, etc.).

Instead work through `zetaXi` (entire, defined in `ZetaZeroCounting.lean`
as `s * (s - 1) * completedRiemannZeta₀ s + 1`, equal to
`s * (s - 1) * completedRiemannZeta s` for s ≠ 0, 1; zeros in the strip
are exactly the ζ-zeros). Key identity:
(ζ′/ζ)(s) + 1/(s−1) = (zetaXi′/zetaXi)(s) − 1/s − (Γℝ′/Γℝ)(s).
The generic differentiated Poisson–Jensen
(`differentiatedPoissonJensen_proof`, `LogDeriv.lean` ~3439) is available
for a future assembly, but the full small-disc + big-disc assembly for
zetaXi was NOT attempted in this session.

## 3. Per-stage status

All items below are in `ExplicitFormulaCore/ZetaBound.lean`, exit 0,
standard axioms only (see §5).

- **(Z1) `gamma_norm_le_poly_of_re_le_three` — PROVED.**
  `∀ w, 1 ≤ w.re → w.re ≤ 3 → ‖Complex.Gamma w‖ ≤ 2 * (‖w‖ + 2)^2`.
  Point: the repo's `gamma_norm_le_of_one_le_re` gives `2 * (3R)^R`
  (exponential in R), useless for a polynomial sup bound; for bounded
  Re w only `⌊Re w − 1⌋₊ ≤ 2` shifts are needed, so the shift product has
  at most two factors, each ≤ ‖w‖ + 2. Proof adapts the shift argument
  from `ZeroCounting.lean` ~667–735.
- **(Z2a) `completedRiemannZeta₀_norm_le_wide` — PROVED.**
  `∀ z, 2 ≤ z.re → z.re ≤ 9/2 → ‖completedRiemannZeta₀ z‖ ≤ 30 * (|z.im| + 2)^2`.
  Via `completed = Γℝ · ζ`, `‖ζ‖ ≤ π²/6` (Dirichlet series,
  `LFunction_norm_le_of_two_le_re` at level 1 + `LFunction_modOne_eq`),
  (Z1), plus `|1/z| ≤ 1/2`, `|1/(1−z)| ≤ 1`.
- **(Z2) `zetaXi_norm_le_wide` — PROVED.**
  `∀ z, −1 ≤ z.re → z.re ≤ 9/2 → ‖zetaXi z‖ ≤ 200 * (|z.im| + 2)^4`.
  On the strip: proved `completedRiemannZeta₀_norm_le_strip`
  (constant π²/3 + 3/2 ≤ 5) times polynomial prefactor z(z−1); for
  Re z > 2: (Z2a). This is the ζ analogue of the convexity bound (B2)
  for zetaXi.
- **(Z3a) `divisor_sum_zetaXi_le_of_sup_bound` — PROVED.**
  Conditional Jensen divisor count mirroring `divisor_sum_le_of_sup_bound`
  (C3) for L — centre `2 + t·I`, r = 2, R = 5/2, sup bound M ≥ 1 on the
  sphere, plus hypothesis `zetaXi (2 + t·I) ≠ 0`, concluding the finsum
  ≤ `log (M / ‖zetaXi (2+it)‖) / log (5/4)`. Centre value is kept in the
  bound (not absorbed) because `‖zetaXi (2+it)‖` is exponentially small
  (the Γℝ factor), so this alone does not give O(log).
- **(Z3b) `zeta_interval_zero_count_weak` — PROVED.**
  Unconditional WEAK interval count — number of ζ-zeros with
  `|Im ρ − t| ≤ 1` (as a filtered `zetaZerosUpTo (|t|+1)` card) is
  `≤ C * (|t| + 2) * log (|t| + 2)`, from total count
  `zeroCount_bound_zeta`. This is O(T log T), not the O(log T) the
  Poisson–Jensen zero sum needs.
- **(Z3c) `zetaIntervalZeroCountBound : Prop` — BLOCKER DEF (not proved).**
  `∃ K ≥ 0, ∀ t, ((∑ᶠ u, divisor zetaXi (closedBall (2 + t·I) 2) u : ℤ) : ℝ)
  ≤ K * log (|t| + 2)`. The sharp interval count; does NOT follow from
  (Z2) + Jensen alone because `‖zetaXi (2+it)‖ ≈ exp(−(π/4)|t|)` loses
  (π/4)|t| (same loss noted in `E-TRACE.md` §11.6 for ξ). It needs
  either the pole-removed function (s−1)ζ(s) (analytic after filling the
  removable singularity at s = 1) with a polynomial sup bound, or the
  ζ-convexity bound for (s−1)ζ(s) in the strip.
- **(Z5) `gammaR_logDeriv_bound` — PROVED.**
  `∃ C ≥ 0, ∀ s, 1/2 ≤ s.re → s.re ≤ 2 →
  ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ ≤ C * log (|s.im| + 2)`,
  from `Gammaℝ_logDeriv_eq` and `digamma_norm_le_of_quarter_re`
  (constant C = Cd + 1).
- **(Z4) `zetaXi_logDeriv_eq` — PROVED.**
  Transfer identity, for `0 < s.re`, `s ≠ 0`, `s ≠ 1`,
  `riemannZeta s ≠ 0`:
  `deriv zetaXi s / zetaXi s = 1/s + 1/(s−1) + deriv Gammaℝ s / Gammaℝ s
  + deriv riemannZeta s / riemannZeta s`.
  (The `hξ : zetaXi s ≠ 0` hypothesis was REMOVED — it was unused,
  flagged by the unused-variable linter; nonvanishing follows from the
  factorisation.) Proof via eventually-equality
  `zetaXi =ᶠ[𝓝 s] fun z => z*(z−1)*(Γℝ z * ζ z)` on a ball of radius
  `min (min ‖s‖ ‖s−1‖) s.re / 2`, `Filter.EventuallyEq.deriv_eq`,
  `deriv_mul`, `field_simp` + `ring`.
- **(Z6) `zetaXiLogDerivOffLineBound : Prop` — BLOCKER DEF (not proved).**
  Same-shaped off-line bound for `(zetaXi′/zetaXi)`, i.e.
  `∃ C₀ ≥ 0, ∀ ε ∈ (0,1], ∀ s, 1/2+ε ≤ Re s ≤ 2 →
  ‖deriv zetaXi s / zetaXi s‖ ≤ (C₀/ε)·(log(|s.im|+2))²`.
- **(Z6) `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound` — PROVED.**
  `GRHZerosOnLine → zetaXiLogDerivOffLineBound →
  zetaLogDerivOffLineBound`. Constant
  `C₀ = Cξ + 2*Cγ + 10 + D/(log 2)²` where
  `D = ‖deriv (LFunction 1) 1 / LFunction 1 1‖`. GRH gives `ζ s ≠ 0` off
  the line (Re s ≥ 1 case via `LFunction_ne_zero_of_one_le_re` with
  `Or.inr hs1'`; Re s < 1 case via `hGRH` forcing Re s = 1/2,
  contradicting Re s ≥ 1/2+ε). Absorbs `‖1/s‖ ≤ 2` and
  `‖Γℝ′/Γℝ‖ ≤ Cγ·log ≤ 2Cγ·log²` using `log(|t|+2) ≥ log 2 > 0.693`
  and `1 ≤ 5·log²`.
- **(Z7) `perronIntegrand_residue_one` — PROVED.**
  For `x > 0`: `Tendsto (fun s => (s − 1) * perronIntegrand (1 : DirichletCharacter ℂ 1) x s)
  (𝓝[≠] 1) (𝓝 ((x : ℂ)/2))`. The residue of the Perron integrand at
  the s = 1 pole — the first step of the ζ assembly (the x/2 main term).
  Route: the regularized function
  `zetaReg s := (completedRiemannZeta₀ s - 1/s) / Complex.Gammaℝ s`
  equals `ζ(s) − 1/((s−1)Γℝ s)` for `Re s > 0`, `s ≠ 1`
  (`zetaReg_eq`, via `riemannZeta_eq_completedRiemannZeta₀` and
  `−1/(1−s) = 1/(s−1)`), and is analytic on `ball 1 1`
  (`zetaReg_analyticOnNhd_ball_one`, via `DifferentiableOn.analyticOnNhd`),
  so `deriv zetaReg` is continuous at 1
  (`continuousAt_deriv_zetaReg_one`, via `AnalyticOnNhd.deriv` +
  `AnalyticOnNhd.continuousOn`); likewise `deriv Gammaℝ` is continuous
  at 1 (`continuousAt_deriv_gammaR_one`). Then for `s ≠ 1`, `Re s > 0`:
  `deriv ζ s = deriv zetaReg s + deriv (fun u => 1/((u−1)Γℝ u)) s`
  (`deriv_riemannZeta_eq_of_ne_one`, via `Filter.EventuallyEq.deriv_eq`
  on a ball of radius `min ‖s−1‖ s.re / 2`), and the reciprocal's
  derivative is `−(Γℝ s + (s−1)Γℝ′ s) / ((s−1)Γℝ s)²`
  (`deriv_one_div_mul_gammaR`, via `HasDerivAt.inv`). Hence
  `(s−1)(ζ′/ζ)(s) = deriv zetaReg s · ((s−1)/ζ s)
  − (Γℝ s + (s−1)Γℝ′ s) / ((Γℝ s)² · ((s−1)ζ s))`, and the pieces tend
  to `0` and `−1` respectively: `(s−1)/ζ s → 0` (since
  `(s−1)ζ s → 1` by `riemannZeta_residue_one`), `Γℝ s → Γℝ 1 = 1`,
  `(s−1)Γℝ′ s → 0`; with `x^s → x` (`continuousAt_const_cpow`) and
  `s(s+1) → 2`, the whole `(s−1)·perronIntegrand → −(0 − 1)·(x/2) = x/2`.
  The eventually-equality to the good function is taken on the set
  `s ≠ 1 ∧ ‖s−1‖ < 1/2 ∧ ζ s ≠ 0`, which is eventually true in `𝓝[≠] 1`
  because `(s−1)ζ s → 1` forces `ζ s ≠ 0` near 1.

## 4. What remains

1. **Pole-subtracted bound NOT proved:** only reduced to
   `zetaXiLogDerivOffLineBound` (Z6). Discharging it needs the
   differentiated Poisson–Jensen assembly for zetaXi (small disc + big
   disc as in `LogDeriv.lean` for L) from (Z2) + (Z3c); (Z3c) is the
   missing analytic input.
2. **Assembly gap NOT proved:** the χ = 1 contour-shift rectangle
   identity needs a residue term: `contourShift_rect_smooth`
   (`ExplicitFormula.lean` ~361) requires χ ≠ 1 and gives boundary
   integral = 0; for χ = 1 the pole at s = 1 inside the rectangle
   contributes x/2. Proving the ζ assembly (even at exponent 3) requires
   a new rectangle identity with the pole plus the pole-subtracted
   vertical/horizontal estimates; exponent 2 additionally needs the
   residue/zero-sum route. (Z7) is the residue step; the rectangle
   identity with the pole is the next piece.
3. No def's statement was changed; only doc comments may be edited.
   No commits/pushes/PRs were made.

## 5. Final verification (Dec 9, 2026)

- `lake build ExplicitFormulaCore.ZetaBound`: exit 0 (~27 s).
- `lake env lean ExplicitFormulaCore/ZetaBound.lean`: exit 0 (~27 s).
- `#print axioms` output verbatim (also in the file, lines ~1029–1045):

```
'ExplicitFormulaCore.gamma_norm_le_poly_of_re_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.completedRiemannZeta₀_norm_le_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaXi_norm_le_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.divisor_sum_zetaXi_le_of_sup_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zeta_interval_zero_count_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.gammaR_logDeriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaXi_logDeriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaLogDerivOffLineBound_of_zetaXiLogDerivBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.differentiableAt_zetaReg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaReg_analyticOnNhd_ball_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.continuousAt_deriv_zetaReg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.gammaR_analyticOnNhd_ball_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.continuousAt_deriv_gammaR_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zetaReg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.deriv_riemannZeta_eq_of_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.deriv_one_div_mul_gammaR' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.perronIntegrand_residue_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `grep -n "sorry\|admit" ExplicitFormulaCore/ZetaBound.lean`: only hit is
  the word in the header comment ("Nothing here is a `sorry`").
- `git status` (branch `3core-2/smoothed-exp3`): this burner's files are
  `?? ExplicitFormulaCore/ZetaBound.lean` and `?? research/E-TRACE-ZETA.md`,
  both uncommitted. The other modified/untracked entries
  (`.github/workflows/verify.yml`, `ExplicitFormulaCore.lean`, `README.md`,
  `comparator.json`, `formalization.yaml`, `ExplicitFormulaCore/Multiplicity.lean`,
  `research/E-TRACE-2MUL.md`) belong to the parallel burner — not touched.

## 6. Verified Mathlib / repo facts (firsthand, Dec 9, 2026)

- `riemannZeta_residue_one`, `riemannZeta_one_ne_zero` (ζ(1) is the
  constant term, ≠ 0), `completedRiemannZeta_eq`,
  `riemannZeta_def_of_ne_zero`, `riemannZeta_eq_completedRiemannZeta₀`,
  `Gammaℝ_logDeriv_eq`, `hasDerivAt_Gammaℝ`, `digamma_norm_le_of_quarter_re`,
  `differentiableAt_riemannZeta (hs : s ≠ 1)`, `zetaXi_two_ne_zero`
  (zetaXi 2 = π/3), `zetaXi_analyticOnNhd` (centre (2:ℂ), implicit radius
  R — must supply centre via
  `intro x _; exact Differentiable.analyticAt differentiable_zetaXi x`
  for other centres), `completedRiemannZeta₀_norm_le_strip`,
  `LFunction_norm_le_of_two_le_re`, `LFunction_ne_zero_of_one_le_re`
  (second arg is `χ ≠ 1 ∨ s ≠ 1`),
  `DirichletCharacter.LFunction_modOne_eq` (rewrites both values and, via
  `congr 1`, the function under `deriv`), `AnalyticOnNhd.sum_divisor_le`,
  `zeroCount_bound_zeta`, `zetaZerosUpTo_mem`, `logDeriv` API
  (`logDeriv_apply`, `logDeriv_mul`, `logDeriv_id'`).
- `Complex.Gammaℝ_def`: `Gammaℝ z = π^(−z/2) * Gamma (z/2)`;
  `Complex.Gammaℝ_ne_zero_of_re_pos`; `Complex.Gammaℝ_one : Gammaℝ 1 = 1`;
  `gamma_norm_le_two_of_re` (Euler-integral bound, 1 ≤ Re w ≤ 2 → ‖Γ w‖ ≤ 2).
- `perronIntegrand` def and `contourShift_rect_smooth` (χ ≠ 1 only);
  `smoothedPerron` is unconditional (in `Perron.lean`).
- Z7 facts: `AnalyticOnNhd.deriv` (analyticity of `deriv f`),
  `DifferentiableOn.analyticOnNhd`, `AnalyticOnNhd.continuousOn`,
  `ContinuousOn.continuousAt`, `continuousAt_const_cpow`,
  `Complex.cpow_one`, `Filter.Tendsto.div`, `Filter.Tendsto.pow`,
  `Filter.Tendsto.add_const`, `Filter.Tendsto.sub_const`,
  `Filter.Tendsto.mono_left`, `nhdsWithin_le_nhds`,
  `Metric.ball_mem_nhds`, `eventually_nhdsWithin_iff`,
  `HasDerivAt.inv`, `DifferentiableAt.div`, `DifferentiableAt.inv`.

## 7. Lean traps hit and fixed (exact errors for the hard ones)

Earlier stages (logs `/tmp/zeta1.log`–`/tmp/zeta6.log`):

- `add_le_add_left` / `add_le_add_right` are swapped vs intuition in
  this Mathlib rev — use `add_le_add le_rfl h` or named `have`s +
  `linarith` instead.
- `le_or_lt` does NOT exist — use `by_cases hle : z.re ≤ 2` / `lt_or_ge`.
- `Metric.eventually_nhds_iff_ball` does not `rw` an `=ᶠ[𝓝 s]` goal
  (EventuallyEq is a def): first `show ∀ᶠ z in 𝓝 s, ...`, then `rw`.
- `deriv_mul` is about Pi-mul `(f * g)`; a lambda `fun z => f z * g z`
  needs `show deriv ((fun z => ...) * (fun z => ...)) s = _` first (defeq).
- `ring` fails on `↑(n − k)` Nat-subtraction casts — `rw [Nat.cast_sub hkn]` first.
- `ring` fails on `(u+2)^2 * (u+2)^2 = (u+2)^4` in that calc position —
  use `pow_le_pow_right₀` instead.
- `mul_le_mul` argument order: `(h₁ : a ≤ b) (h₂ : c ≤ d) (hc : 0 ≤ c)
  (hd : 0 ≤ b)` — the nonneg side goals are easy to misassign; pass
  named haves.
- `Filter.EventuallyEq.deriv_eq` and `.eq_of_nhds` work for the transfer
  identity; `norm_sub_rev : ‖a − b‖ = ‖b − a‖` for the ball-radius
  nonvanishing arguments.
- `simp only [sub_self, div_zero, add_zero]` discharges the `1/(1−1)`
  term at s = 1.
- `Real.log_two_gt_d9` (0.6931471803 < log 2) and `Real.pi_lt_d2`
  (π < 3.15) are the numeric facts used for constants.

Z7 stage (log `/tmp/z7check.log`):

- `DifferentiableAt.inv` produces Pi-inv `(fun u => u)⁻¹`, not the
  pointwise `fun u => u⁻¹`; `simpa only [one_div, Pi.inv_apply]` does NOT
  fix it (Pi.inv_apply only fires under an application). Exact error:
  `Type mismatch: After simplification, term DifferentiableAt.inv
  differentiableAt_id hs0 has type ... (fun u => u)⁻¹ s but is expected
  to have type ... (fun u => u⁻¹) s`. Fix: use
  `(differentiableAt_const 1).div differentiableAt_id hs0` /
  `(differentiableAt_const 1).div hu hune` — `DifferentiableAt.div`
  gives the `1 / ·` form directly.
- `deriv_inv` in this Mathlib is the plain
  `deriv (fun x => x⁻¹) x = -(x ^ 2)⁻¹`, NOT the chain-rule form — use
  `HasDerivAt.inv` instead.
- `deriv_add` is about Pi-add, same trap as `deriv_mul`; exact error:
  `Tactic 'rewrite' failed: Did not find an occurrence of the pattern
  deriv (zetaReg + fun u => 1 / ((u - 1) * u.Gammaℝ)) s in the target
  expression`. Fix: `show deriv (zetaReg + fun u => ...) s = _` first.
- `continuousAt_id.sub_const` resolves (dot notation) to
  `Filter.Tendsto.sub_const`, which ALREADY gives a `Tendsto` — appending
  `.tendsto` fails with `Invalid field 'tendsto': The environment does
  not contain 'Function.tendsto'`. Fix: drop `.tendsto`; the sub_const
  result is the Tendsto, then `simpa only [id_eq, sub_self]`/`rw [sub_self]`.
- `tendsto_id` is an unknown identifier in this rev — use
  `continuousAt_id`.
- `simpa` does NOT close Pi-mul/Pi-div vs pointwise-lambda mismatches,
  and does not simplify `(1:ℂ) + 1` to `2` in a Tendsto limit. Exact
  error: `Type mismatch: After simplification, term h has type
  Filter.Tendsto (fun x => x * (x + 1)) (𝓝[≠] 1) (𝓝 (1 + 1)) but is
  expected to have type Filter.Tendsto (fun s => s * (s + 1)) (𝓝[≠] 1)
  (𝓝 2)`. Fix: prove the limit value by `norm_num` (`hlim`), `rw [hlim]
  at h`, then `exact h` (full defeq unifies Pi-op with the lambda).
- `nhdsWithin_le_nhds` implicit set `s` is not inferred when
  `.mono_left` is used inside a `by` block with `exact` (leaves
  "unsolved goals"). Fix: pin it —
  `(nhdsWithin_le_nhds (a := (1 : ℂ)) (s := ({1} : Set ℂ)ᶜ))`.
  (Term-mode ascriptions with the expected type known upfront do infer it.)
- `eventually_nhdsWithin_of_eventually_nhds` has the same un-inferable
  implicit set: `don't know how to synthesize implicit argument 's'`.
  Fix: build the `𝓝`-eventually from `Metric.ball_mem_nhds` as a set
  membership, then `.filter_mono nhdsWithin_le_nhds`.
- `continuousAt_const_cpow`'s implicit point `b` is not inferable from
  `hxne` alone. Fix: named args
  `(continuousAt_const_cpow (a := (x : ℂ)) (b := (1 : ℂ)) hxne)`.
- A `/-- ... -/` doc comment before `#print axioms` fails the build:
  `ExplicitFormulaCore/ZetaBound.lean:1028:56: unexpected token '#print';
  expected 'lemma'`. Fix: plain `--` comment.
- `LFunction` unqualified is unknown in this file — use
  `DirichletCharacter.LFunction` (as in the rest of `ZetaBound.lean`).
