# E-TRACE-LHP — the left-half-plane log-derivative bound (3CORE-2, LHP burner)

Burner 3CORE-2 (LHP). Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
Working tree: `~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`.
Deliverable: `ExplicitFormulaCore/LeftHalfPlane.lean` (1530 lines, 41 declarations)
+ this trace. No other file was modified; no git commands were run
(the tree has since moved from branch `3core-2/residue` to
`3core-2/zeta-zerosum` by other hands; `ZetaResidue.lean` is another
burner's untracked file, left alone).

## 1. Verdict: the target def (G) is FALSE as stated; the corrected form is proved

`Residue.lean`'s `logDerivLeftHalfPlaneBound χ` asks for `C ≥ 0`,
independent of `M`, with
`‖(L′/L)(-(M+1/2)+it)‖ ≤ C·(log (N(|t|+2)))²` for all `M`, `t`.
**This is false.** Via the functional equation,
`(L′/L)(s) = -(L′/L)(1-s, χ̄) - log N - [(γ′/γ)(s)+(γ′/γ)(1-s)]`,
and the gamma-factor sum is `ψ(s) + O(1) ~ log(M+|t|)` (digamma
reflection + Stirling; the naive "shift the digamma bound" route needs
`O(M)` recurrence steps and still leaves `log M`).

Numerics (mpmath, 2026-12-09): `(ζ′/ζ)(-(M+1/2))` for
`M = 0,1,2,5,10,50,200` is `1.736, 2.994, -0.736, 1.624, -2.131,
-3.665, -5.036` (grows like `−log M`; `ψ(M+3/2) ≈ log(M+3/2)`
confirmed). Hand checks match: `(ζ′/ζ)(-1/2) ≈ 1.74`,
`(ζ′/ζ)(-3/2) ≈ 2.99` (via the exact FE identity with
`ψ(5/4) ≈ -0.227`, `ψ(-3/4) ≈ -2.894`, `ψ(3/4) ≈ -1.086`,
`ψ(-1/4) ≈ 2.914`). On the half-integer lines `|cot(πs)| = 1`
(`cot(πs) = -i·tanh(πt)` exactly). So no `M`-independent bound exists;
the obstruction is real analysis, not a formalization gap.

**What is proved instead** (all exit 0, standard axioms only — see §6):

* `logDerivLeftHalfPlaneVerticalBound` (corrected def): `∃ C ≥ 0`,
  (i) `‖(L′/L)(-(M+1/2)+it)‖ ≤ C·(log (N·(M+|t|+2)))²` — `M`
  *inside* the logarithm — and (ii) `L(-(M+1/2)+it) ≠ 0`.
  Proved for primitive `χ ≠ 1`
  (`logDerivLeftHalfPlaneVerticalBound_of_primitive`), unconditionally
  (no GRH anywhere).
* `zeroAvoidingSequence` — for every `χ`, `∃ T : ℕ → ℝ`, `Tₙ → ∞`,
  `n ≤ Tₙ`, `|Im ρ| ≠ Tₙ` for all zeros `ρ` (discreteness of zeros).
* `logDerivLeftHalfPlaneBoundCorrected` — the corrected def ((i) with
  `M` in the log; (ii) and (iii) *exactly* as in `Residue.lean`'s (G)),
  proved conditional on the single remaining analytic input
  `logDerivHorizontalBound` (the horizontal bound on the `Tₙ`-segments)
  via `logDerivLeftHalfPlaneBoundCorrected_of_horizontal`.

The Lean negation of (G) (digamma duplication + a `ψ` lower bound) was
not attempted: the corrected bound supersedes it, and the numerics
above already settle the mathematics.

## 2. Proof route

### Stage A — digamma reflection + trig norms on the half-integer lines
* `digamma_sub_digamma_one_sub`: `ψ(z) - ψ(1-z) = -π·cot(πz)`, by
  logarithmic differentiation of `Γ(z)Γ(1-z) = π/sin(πz)`.
* `digamma_reflection`: `ψ(1-z) - ψ(z) = π·cot(πz)`.
* `norm_sin_pi_sq`, `norm_cos_pi_sq`: `‖sin(πz)‖² = ‖cos(πz)‖² =
  1/2 + sinh²(π·Im z)` when `sin²(π·Re z) = 1/2`.
* `norm_cot_pi_eq_one`: `‖cot(πz)‖ = 1` on those lines.
* `sin_sq_pi_of_cos_two_mul_re_eq_zero`,
  `cos_two_pi_re_div_two_of_line`,
  `cos_two_pi_re_add_one_div_two_of_line`: the `sin² = 1/2` facts at
  `z = u/2` and `z = (u+1)/2` for `u = -(M+1/2)+it`.

### Stage B — gamma-factor log-derivative off the positive half-line
* `Gammaℝ_ne_zero_of_ne`, `hasDerivAt_Gammaℝ_of_ne`,
  `Gammaℝ_logDeriv_eq_of_ne`: the `LogDeriv.lean` `Gammaℝ` machinery
  with the positivity hypothesis `0 < w.re` replaced by pole avoidance
  `∀ m, w/2 ≠ -m` (same proofs, `differentiableAt_Gamma` /
  `Gamma_ne_zero` used directly).
* `gammaFactor_logDeriv_eq_of_even/odd_of_ne`,
  `differentiableAt_gammaFactor_of_ne`.
* `logDeriv_transfer`: `(L′/L) = (ξ′/ξ) - (γ′/γ)` wherever `L` and
  `γ` are differentiable and nonzero and `s ≠ 0` (the completed
  function equals `L·γ` in a neighbourhood by continuity of `γ`).
* `line_div_two_ne_neg_nat`, `line_add_one_div_two_ne_neg_nat`:
  `u/2` and `(u+1)/2` avoid the non-positive integers (real parts
  `-(M+1/2)/2` and `-M/2+1/4`, at distance `≥ 1/4` from every integer;
  the obstruction is `2M+1 = 4m` / `2M = 4m+1`, killed by `omega`).
* `gammaFactor_ne_zero_of_line`.

### Stage C — FE log-derivative + Dirichlet-series bound
* `rootNumber_ne_zero_of_primitive`: apply the FE twice (at `s = -1`
  and `s = 2`) and cancel `ξ_χ(2) ≠ 0` (`completedLFunction_two_ne_zero`);
  the conductor powers multiply to `N^0 = 1`, leaving
  `W(χ)·W(χ⁻¹) = 1`. Uses `conductor_inv` for `IsPrimitive χ⁻¹`.
* `completedLFunction_logDeriv_FE`: differentiate
  `ξ_χ(1-s) = N^(s-1/2)·W(χ)·ξ_{χ⁻¹}(s)` at `s = 1-u` (chain rule +
  `HasDerivAt.const_cpow` + product rule) and divide by `ξ_χ(u) ≠ 0`:
  `(ξ′/ξ)_χ(u) = -log N - (ξ′/ξ)_{χ⁻¹}(1-u)`.
* `summable_vonMangoldt_div_rpow`: `Λ(n) ≤ log n ≤ 4·n^{1/4}`, so
  `Λ(n)/n^{3/2} ≤ 4/n^{5/4}`, summable.
* `logDeriv_bound_of_three_halves_le_re`: `‖(L′/L)(v)‖ ≤ ∑' n,
  Λ(n)/n^{3/2}` for `Re v ≥ 3/2`, via `neg_logDeriv_LFunction_eq`
  (`Basic.lean`) + `norm_tsum_le_tsum_norm`. The RHS is a fixed finite
  constant; no numerical evaluation is needed.

### Stage D — assembly
* Log helpers: `four_le_N_mul_M_add_two`, `one_le_log_N_M_add_two`
  (`1 ≤ L`), `log_pi_le_log_N_M_add_two`, `log_N_le_log_N_M_add_two`
  (every `O(log)` term is absorbed by `L = log(N(M+|t|+2))`).
* `ne_neg_nat_of_pos_re`, `gammaFactor_ne_zero_of_pos_re`,
  `sin_pi_div_two_ne_zero_of_line`,
  `sin_pi_add_one_div_two_ne_zero_of_line`.
* `LFunction_ne_zero_of_line` (primitive `χ ≠ 1`): `ξ_χ(u) =
  N^{1/2-u}·W(χ)·ξ_{χ⁻¹}(1-u)` is nonzero (`L_{χ⁻¹}` and
  `γ_{χ⁻¹}` nonzero at `Re ≥ 3/2`, `W ≠ 0`), and
  `ξ_χ(u) = L_χ(u)·γ_χ(u)` with `γ_χ(u) ≠ 0`.
* `logDeriv_FE`: `(L′/L)_χ(u) = -(L′/L)_{χ⁻¹}(1-u) - log N -
  (γ′/γ)_χ(u) - (γ′/γ)_{χ⁻¹}(1-u)` (FE log-derivative + transfer at
  `u` and at `1-u`; `linear_combination hTu + hFE + hTv`).
* `gammaFactor_inv`: `γ_{χ⁻¹} = γ_χ` (parity only), via
  `MulChar.inv_apply_eq_inv'`.
* `gammaFactor_logDeriv_bound_of_line`: both `(γ′/γ)` factors are
  `O(L)` with `K = (1+Cq+π)/2`, `Cq` from
  `digamma_norm_le_of_quarter_re` (`LogDeriv.lean`). The `u`-side
  digamma (`ψ(u/2)`, `ψ((u+1)/2)`) goes through reflection
  (`ψ(z) = ψ(1-z) - π·cot(πz)`, `‖cot‖ = 1`); the `v`-side
  (`ψ(v/2)`, `ψ((v+1)/2)`) is directly in the quarter-plane range.
  Norms: `‖u‖ ≤ M+|t|+1/2`, `‖v‖ ≤ M+|t|+3/2`, so
  `log(2+‖w‖) ≤ L` for every digamma point `w`.
* `logDerivLeftHalfPlaneVerticalBound_of_primitive`: with
  `C₃ = ∑' Λ(n)/n^{3/2}` and `Kg = (1+Cq+π)/2`,
  `‖(L′/L)(u)‖ ≤ C₃ + L + 2·Kg·L ≤ (C₃+1+2·Kg)·L ≤ (C₃+1+2·Kg)·L²`
  (using `1 ≤ L ≤ L²` and `C₃ ≤ C₃·L`).
* `exists_height_avoiding_zeros` + `zeroAvoidingSequence`: for each
  `n`, `T ∈ [n, n+1]` avoiding every `|Im ρ|` — the zeros with
  `|Im ρ| ≤ n+1` are finitely many (`zerosUpToN` for `χ ≠ 1`,
  `zetaZerosUpTo` + `LZeros_one_eq` for `χ = 1`), and `[n, n+1]` is
  infinite (`Set.Infinite.sdiff` + `Set.Infinite.nonempty`);
  `Tₙ → ∞` by `tendsto_atTop_mono` against `n → ∞`.

## 3. Lean errors, verbatim with fixes

Checks run as (one at a time, detached, never concurrent):
`cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
export PATH="$HOME/.elan/bin:$PATH" &&
timeout 1200 lake env lean ExplicitFormulaCore/LeftHalfPlane.lean`

### Round 1 — Stage A, first check (exit 1, ~123s), 10 errors
1. `HasDerivAt.const_mul (↑Real.pi) (hasDerivAt_id z)` … `.sin`
   fails to unify (`fun y => ↑π * id y`, the `id` blocks
   higher-order unification). Fix: build the linear map as
   `HasDerivAt (fun w => π * w)` via `simpa`, then use
   `(Complex.hasDerivAt_sin _).comp _ hlin` instead of `.sin`.
2. `digamma_sub_digamma_one_sub` `key`: after `field_simp` the goal
   has `sin (z * ↑π)` atoms while `hderiv` has `sin (↑π * z)` —
   `linear_combination hderiv` fails ("ring expressions not equal").
   Fix: restructure — prove the fraction identity by
   `field_simp; ring`, rewrite `Gamma_mul_Gamma_one_sub` and `hderiv`
   into it, then `field_simp` (which now closes the goal).
3./4. `norm_sin_pi_sq` / `norm_cos_pi_sq`: `simp [Complex.sin_eq, …]`
   loops — "Possibly looping simp theorem: `Complex.sin_eq`, caused by
   `Complex.ofReal_re`". Fix: never put `sin_eq`/`cos_eq` in a simp
   set; `rw [Complex.sin_eq]` once, then `simp only` with an explicit
   re/im lemma list (plus `← Complex.ofReal_sin/cos/sinh/cosh`, since
   `sin_eq` is stated with `Complex.sin ↑z.re`, not `↑(Real.sin z.re)`).
5. "No goals to be solved" — trailing `ring` after an `rw` that already
   closed the goal (four `e1`/`e2` blocks). Fix: drop those `ring`s.
6. `pow_left_injective₀` unknown identifier. Fix: `sq_eq_sq_iff_eq_or_eq_neg`
   + `linarith` on the negative branch.
7. `Real.sin_sq_eq_half_sub` leaves `2 * (π * z.re)` vs `h`'s
   `2 * π * z.re` — `rw [h]` fails. Fix: rewrite the association
   first (`show (2:ℝ) * (Real.pi * z.re) = 2 * Real.pi * z.re from by ring`).
8. `rw [Complex.div_ofReal_re]` fails — the divisor is the literal
   `(2:ℂ)`, not a real cast. Fix: `rw [show (2:ℂ) = ((2:ℝ):ℂ) by
   norm_cast, Complex.div_ofReal_re]`.
9. Sign error in the cos computation: `2 * (π * (-(M+1/2)/2)) =
   -π(M+1/2)`, not `+Mπ + π/2`. Fix: state `e` with the minus sign
   and use `Real.cos_neg` before `Real.cos_add`; also state `e` in
   the left-associated form `2 * π * (...)` matching the goal.
10. Same left-association fix in the second cos lemma.

### Round 2 (exit 1, ~19s), 8 errors
* `hsin'`: `simpa using h` fails — after simplification the term's
  type uses `NormedAlgebra.toNormedSpace ℂ).toModule` where the
  ascription uses `Semiring.toModule` (instance diamond exposed by
  `simpa`'s re-elaboration). Fix: `exact h` (direct ascription of the
  `.comp` term, as in `hF`, works).
* `hfrac`'s `ring` and the final `ring` after `field_simp`: "No goals
  to be solved" — `field_simp` closed both goals. Fix: drop those `ring`s.
* `hsinre/hsinim/hcosre/hcosim`: `simpa only` leaves
  `(Complex.sin ↑(π·z.re)).re` etc. unsimplified — the `← ofReal_*`
  rewrites were missing, and the `.re` of a product needs `mul_re`
  while its `.im` needs `mul_im` (and vice versa). Fix: add
  `← Complex.ofReal_sin/cos/sinh/cosh` and both `mul_re`/`mul_im` to
  every set.
* `sq_eq_sq_iff_abs_eq_abs` unknown. Fix: `sq_eq_sq_iff_eq_or_eq_neg`.
* First/second `hre`: `(-↑(↑M+1/2)).re` unsimplified — `Complex.neg_re`
  was missing from the simp set (the negation sits outside the cast).
  Fix: add `Complex.neg_re`, `Complex.neg_im`, `zero_mul`, `one_mul`.
  (The second `hre`'s trailing `ring` then failed on the unreduced
  `.re` term — same root cause.)

### Round 3 (exit 1, ~24s), 4 errors
* The four re/im lemmas each leave one cross term:
  `‖(↑c * ↑sh).im * 1‖` in the `.re` proofs, `(↑c * ↑sh).re` in the
  `.im` proofs. Fix: include *both* `Complex.mul_re` and
  `Complex.mul_im` in all four simp sets.

### Round 4 (exit 1, ~10s), 2 errors
* `hsinim`/`hcosim` leave `cos·sinh - 0` / `-(sin·sinh - 0)`:
  the `.re` of the inner product (reached via `mul_re`) leaves `x - 0`.
  Fix: add `sub_zero` to both `.im` sets.

### Round 5 (exit 0) — Stage A green.
### Round 6 (exit 0) — Stage B green (2 unused-section-variable warnings).

### Round 7 — Stage C (exit 1, ~28s), 11 errors
* `IsPrimitive` unknown identifier (×2, in `rootNumber_ne_zero_of_primitive`
  and `completedLFunction_logDeriv_FE`): the file is inside
  `namespace ExplicitFormulaCore`, so the bare name doesn't resolve.
  Fix: `DirichletCharacter.IsPrimitive`.
* `omit [NeZero N] in` before `gammaFactor_ne_zero_of_line` errors with
  "cannot omit referenced section variable" — the `omit` had been
  attached to the wrong lemma (see §5). Fix: drop that `omit`
  (the linter warning it was silencing is harmless).
* `hpow`'s `congr_deriv`: `HasDerivAt.sub_const` produces
  `fun x => ↑N ^ (id x - 1/2)`; `ring` normalises the exponents to
  `-1/2 + id (1-u)` vs `1/2 - u` (different atoms — `id` not unfolded).
  Fix: prove the linear map as a standalone `have` via `simpa`
  (which removes the `id`), then `.const_cpow` it.
* `hA` and `h1`: `rw [← neg_div]` fails — "Did not find an occurrence
  of the pattern `-(?b / ?a)`". In this Mathlib, `neg_div (a b) :
  -b / a = -(b / a)` is oriented the other way from what was assumed.
  Fix: use forward `rw [neg_div]` in both places.
* `Real.log_rpow (LT.lt.le hnpos)` — argument mismatch: `Real.log_rpow`
  takes `0 < x`, not `0 ≤ x`. Fix: `Real.log_rpow hnpos`.
* `div_le_div_iff` unknown identifier. Fix: `div_le_div_iff₀`.
* `ArithmeticFunction.vonMangoldt_nonneg n` (×3) — "Function expected":
  the `n` is implicit. Fix: drop the argument.
* `Summable.of_norm_bounded` in `logDeriv_bound_of_three_halves_le_re`:
  expected `‖‖term‖‖` (double norm) — the ascribed `hsumterm` was the
  summability of the *norms*, but `of_norm_bounded` proves summability
  of the terms themselves. Fix: prove `Summable (term …)` first, then
  take `.norm`.

### Round 8 (exit 1, ~45s), 3 errors
* `IsPrimitive` missed in one more place: `have hχinv : IsPrimitive χ⁻¹`.
  Fix: qualify it. (Cascade: unsolved main goal.)
* `hχn`: after `Complex.norm_real` the goal still has
  `‖ArithmeticFunction.vonMangoldt n‖` — `Complex.norm_real` gives a
  *real norm*, not an abs. Fix: insert `Real.norm_eq_abs` before
  `abs_of_nonneg` (the pattern used in `LogDeriv.lean`).

### Round 9 (exit 1, ~12s), 1 error
* `DirichletCharacter.isPrimitive_def.mp` — "Unknown constant":
  dot-notation `.mp` on a constant is parsed as a constant path.
  Fix: `(DirichletCharacter.isPrimitive_def _).mp hχ` (as used in
  `Mathlib` itself).

### Round 10 (exit 0) — Stage C green.
### Round 11 (exit 0) — Stage D part 1 green (helpers + nonvanishing + `logDeriv_FE`).

### Round 12 — gamma lemma (exit 1, ~44s), 8 errors
* `gammaFactor_inv`: `have h1 : (χ⁻¹) (-1) = (χ (-1))⁻¹ := by simp` —
  "`simp` made no progress". Fix: use the lemma
  `MulChar.inv_apply_eq_inv'` (see round 13).
* `key`'s calc: `2 + (M+|t|+2) = 2 * (M+|t|+2)` is false
  (`4+M+|t| ≠ 4+2M+2|t|`). Fix: `2 + ‖w‖ ≤ M+|t|+4 ≤ 2*(M+|t|+2)`.
* `hψu2`/`hψu1` final step: `linarith` fails on
  `Cq*L + π ≤ (Cq+π)*L` with only `0 ≤ π*L` in context — that gives
  `π*L ≥ 0`, but the goal needs `π ≤ π*L` (i.e. `π*(L-1) ≥ 0`).
  Fix: `have h1 : Real.pi ≤ Real.pi * L` (via
  `mul_le_mul_of_nonneg_left hL1`), then `linarith`.
* Assembly `congr` bullets (×4): `abs_of_pos Real.pi_pos` fails —
  the goal has `|Real.log Real.pi|`, not `|Real.pi|`. Fix: use
  `abs_of_pos hlogpi_pos` with
  `hlogpi_pos : 0 < Real.log Real.pi` (from `Real.pi_gt_three`).
* Three unused-`Complex.ofReal_re` linter warnings in the
  `((v+1)/2).re` simp sets. Fix: drop it from those sets.

### Round 13 (exit 1, ~25s), 2 errors
* `MulChar.inv_apply χ (-1)` has type `χ⁻¹ (-1) = χ (Ring.inverse (-1))`
  — `inv_apply` puts the inverse on the *argument* (via `Ring.inverse`).
  Fix: `MulChar.inv_apply_eq_inv' χ (-1) : χ⁻¹ (-1) = (χ (-1))⁻¹`.

### Round 14 (exit 0) — gamma lemma green.
### Round 15 (exit 1, ~40s), 2 errors — both self-inflicted (see §5)
* Gamma lemma's odd-`(v)`-case final calc step missing: "unsolved goals
  `L / 2 + Cq * L / 2 ≤ (1 + Cq + Real.pi) / 2 * L`".
* `logDeriv_FE` unknown identifier — dropped by an earlier append edit.

### Round 16 (exit 1, ~27s), 1 error — self-inflicted (§5)
* `logDeriv_bound_of_three_halves_le_re` unknown identifier — dropped
  by the Stage D part 1 append edit.

### Round 17 (exit 0) — vertical bound green.
### Round 18 (exit 1, ~33s), 2 errors
* `Set.Infinite.nonempty_sdiff` unknown constant. Fix: use
  `Set.Infinite.sdiff` + `.nonempty` (see round 19/20).
* `rw [zetaZerosUpTo_mem, ← LZeros_one_eq]` leaves a side goal
  `⊢ NeZero N` — the rewrite couldn't infer the level `N` of
  `LZeros_one_eq`. Fix: `← LZeros_one_eq (N := N)`.

### Round 19 (exit 1, ~27s), 2 errors
* `Set.Infinite.exists_not_mem_finset` is also unknown (plus an
  `rcases` cascade). Fix: `Set.Infinite.sdiff` (found by grepping
  `Mathlib/Data/Set/Finite/Basic.lean:871`).

### Round 20 (exit 0) — FULL FILE GREEN, axioms standard-only (§6).

## 4. Final verification

```
cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
export PATH="$HOME/.elan/bin:$PATH"
timeout 1200 lake env lean ExplicitFormulaCore/LeftHalfPlane.lean
exit=0
```
Output (only linter warnings — unused section variables in
`gammaFactor_ne_zero_of_line`, `four_le_N_mul_M_add_two`,
`gammaFactor_ne_zero_of_pos_re`, `gammaFactor_inv`, and one unused
`hχ` in `logDeriv_bound_of_three_halves_le_re`):
```
'ExplicitFormulaCore.logDerivLeftHalfPlaneVerticalBound_of_primitive'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDerivLeftHalfPlaneBoundCorrected_of_horizontal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.zeroAvoidingSequence'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDeriv_FE'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDerivLeftHalfPlaneBoundCorrected'
  depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`/`admit`/`axiom` in the file (grep clean apart from the
header comment and the `#print axioms` lines themselves). The def
`logDerivLeftHalfPlaneBoundCorrected` itself is a `Prop` def, so its
"axioms" line is just the def's (empty) dependency check.

## 5. Process notes / lessons (for the next burner)

* **Append edits anchored on the last lemma + `end` must re-include the
  anchored lemma in `new_text`.** Three lemmas were silently dropped
  this way and only surfaced later as unknown identifiers:
  `gammaFactor_ne_zero_of_line` (restored in the Stage C fix round),
  `logDeriv_FE` (restored round 15), `logDeriv_bound_of_three_halves_le_re`
  (restored round 16), plus the gamma lemma's odd-`(v)`-case final calc
  step (restored round 15). After every append, grep the declaration
  list (`grep -n "^lemma \|^theorem \|^def "`) and diff it against
  the expected list.
* **`omit [NeZero N] in` attaches to the *next* declaration.** An
  `omit` meant for `gammaFactor_ne_zero_of_line` ended up attached to
  `rootNumber_ne_zero_of_primitive` (which genuinely needs `NeZero N`),
  producing "cannot omit referenced section variable". Verify the
  attachment by reading the file, not by the edit's success message.
* **Lean checks take 10–45s wall under cell load** (not the 2–15 min
  feared); one check at a time, detached, is the right discipline.
  The parallel `ZetaRectangle.lean` burner was never touched.
* **API facts that had to be looked up, not guessed** (all verified
  against Mathlib rev 0653561 or the repo): `neg_div` is oriented
  `-b / a = -(b / a)`; `Real.log_rpow` takes `0 < x`;
  `div_le_div_iff₀` (not `div_le_div_iff`); `vonMangoldt_nonneg` /
  `vonMangoldt_le_log` take `n` implicitly; `Complex.norm_real` gives
  a real *norm* (needs `Real.norm_eq_abs` after it);
  `MulChar.inv_apply_eq_inv'` (not `inv_apply`) gives
  `χ⁻¹ a = (χ a)⁻¹`; `Set.Infinite.sdiff` (not `nonempty_sdiff` /
  `exists_not_mem_finset`); `LZeros_one_eq` needs `(N := N)` in a
  right-to-left rewrite; `isPrimitive_def` must be applied as
  `(isPrimitive_def _).mp`; `HasDerivAt.const_cpow` is dot-notation
  on the `HasDerivAt` term; `Complex.cpow_add` takes `(y z)` before
  `(hx : x ≠ 0)`.

## 6. What remains

* **`logDerivHorizontalBound χ`** — the single remaining analytic
  input, stated as a `Prop` def in `LeftHalfPlane.lean`. It needs the
  partial-fraction / Hadamard machinery: a `Tₙ` avoiding ordinates
  *quantitatively* (mere `≠`, as in `zeroAvoidingSequence`, does not
  suffice for the bound on the `Tₙ`-segments). Once it is proved,
  `logDerivLeftHalfPlaneBoundCorrected_of_horizontal` gives the
  corrected def unconditionally for primitive `χ ≠ 1`.
* **`Residue.lean` rework** (for whoever wires the corrected def in —
  `Residue.lean` itself was NOT modified, per the task constraints):
  - Its assembly `smoothedExplicitResidueGapCorrected_of_identities`
    consumes the *uncorrected* def `logDerivLeftHalfPlaneBound` and
    cannot be applied as written.
  - The far-left majorant must be reworked for the corrected
    `(log (N(M+|t|+2)))²` shape: the extra `log M` is paid for by the
    `1/M` from `‖s‖‖s+1‖ ≥ (M+1/2)²` on the far-left segment
    (that is exactly why the corrected bound still suffices there).
  - The horizontal clause must take its `Tₙ` from
    `logDerivHorizontalBound`, not from the uncorrected def's
    existential.
  - The corrected def differs from (G) *only* in clause (i) (the `M`
    inside the log); (ii) and (iii) are textually identical, so the
    rest of the assembly should carry over unchanged.
* **Lean negation of (G)** (digamma duplication + a `ψ` lower bound):
  not attempted; the corrected bound + the numerics in §1 already
  settle the mathematics, and the negation is no longer needed for
  the residue identity.
* **Linter warnings** (cosmetic, do not affect exit 0): unused
  `[NeZero N]` section variables in four lemmas, one unused `hχ`
  hypothesis in `logDeriv_bound_of_three_halves_le_re`.
