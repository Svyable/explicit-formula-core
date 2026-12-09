# E-TRACE-3CORE3-ZGH — the ζ good-height bound (3CORE-3, B3 burner, Dec 9, 2026)

Burner B3 of the 3CORE-3 wave. Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
Working tree: `~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`,
HEAD ea09cd8 (branch 3core-2/exp2-assembly).
Deliverable: `ExplicitFormulaCore/ZetaGoodHeight.lean` (new file only) + this trace.
No existing file touched; no git commands run.

## 0. Target

`zetaLogDerivBoundAtGoodHeight`, stated EXACTLY as in the task: for every
`K ≥ 0` there is `C ≥ 0` with, for all `T ≥ 1`, ordinate gap
`1/((K+1)·log(T+2))` against every `ρ : LZeros (1 : DirichletCharacter ℂ 1)`,
and all `σ ∈ [-(T+1/2), 2]`,
`‖(L'/L)(σ ± iT)‖ ≤ C·(log(T+2))²` for `L = LFunction 1` (i.e. ζ).

## 1. Route (mirrors GoodHeight.lean for χ primitive ≠ 1, with g = zetaPoleRemoved in place of L)

- (A) Nonvanishing: ζ in the left half-plane via `completedRiemannZeta_one_sub`
  (Γℝ(u) ≠ 0 by `Gammaℝ_ne_zero_of_ne`, ζ(1-u) ≠ 0 by the Dirichlet series);
  at a good height in the strip by the gap trichotomy (Re ≥ 1 Dirichlet,
  0 < Re < 1 the point itself is in `LZeros 1`, Re ≤ 0 the FE nonvanishing).
  `LFunction_ne_zero_of_one_le_re` takes `χ ≠ 1 ∨ s ≠ 1`, so for χ = 1 the
  `Or.inr (s ≠ 1)` branch is used.
- (B) Radius-5/2 interval count for g (`zetaPoleRemoved_interval_zero_count_five_halves`,
  Jensen factor log(6/5), outer radius 3, sup M = 2808·X³ — same M as the
  radius-2 count, since the radius-3 sphere sup bound is the same proof
  with |z.im| ≤ |t|+3).
- (C) Sup bounds for log‖g‖ with a single constant CsupG = 15 (log 2 ≥ 0.693
  only, no log ≥ 1): five-halves circle (factor 9/4, log(9/4) ≤ 1 via e > 9/4)
  and small circle (factor 5/4). Both are near-verbatim copies of
  `g_log_le_of_convexity` / `g_log_le_of_convexity_small` (ZetaAssembly),
  the small one with `1/2 ≤ s.re` weakened to `0 ≤ s.re`.
- (D) `integral_abs_log_g_le_five_halves`, `log_g_ge_of_poisson_gap`
  (Blaschke factors ≥ 2δ/9, zero sum ≥ -log(9/(2δ))·O(log T)), and
  `integral_abs_log_g_small_gap` — verbatim mirrors of GoodHeight Stages 4–6
  with L ↦ g, N ↦ 1, X = |t|+2, Csup ↦ 15, Kint ↦ (log 11232/log 2 + 3)/log(6/5).
  The zero trichotomy for g: Re ≥ 1 impossible (ζ ≠ 0 there), 0 < Re < 1 the
  point is in `LZeros 1` (gap applies), Re ≤ 0 forces Im = 0 (else the FE
  nonvanishing contradicts g u = 0).
- (E) `logDeriv_gap_small_disc_g`: differentiated Poisson–Jensen on the
  radius-1/2 disc, mirror of GoodHeight Stage 7; then transfer
  `(g'/g) = (ζ'/ζ) + 1/(s-1)` (`zetaPoleRemoved_logDeriv_eq`) with
  ‖1/(s-1)‖ ≤ 1 (‖s-1‖ ≥ |Im s| = T ≥ 1) to get `zeta_logDeriv_gap_small_disc`
  for σ ∈ [0, 2].
- (F) FE part: `zetaXi_logDeriv_eq` generalised to Im ≠ 0
  (`zetaXi_logDeriv_eq_of_im_ne_zero`, ball radius min(‖s‖,‖s-1‖,|Im s|)/2,
  Γℝ via `hasDerivAt_Gammaℝ_of_ne`); `zetaXi_logDeriv_FE`
  ((ξ'/ξ)(u) = -(ξ'/ξ)(1-u), from `zetaXi (1-s) = zetaXi s` +
  `differentiable_zetaXi`, mirroring `completedLFunction_logDeriv_FE` with
  no N-factor); the pole terms cancel, giving
  (ζ'/ζ)(u) = -(ζ'/ζ)(1-u) - (Γℝ'/Γℝ)(u) - (Γℝ'/Γℝ)(1-u).
  `gammaR_logDeriv_bound_gap`: (Γℝ'/Γℝ)(w) = -(log π)/2 + ψ(w/2)/2 via
  `Gammaℝ_logDeriv_eq_of_ne`, ψ bounded by the GoodHeight reflection pattern
  (`digamma_norm_le_of_quarter_re` + `digamma_reflection` +
  `norm_cot_pi_le_two`); note log π ≰ log(T+2) (log π ≈ 1.1447 > log 3),
  so (log π)/2 ≤ log(T+2) is used instead (log π ≤ 2·log 3).
  The (1-u) side: Re ∈ [1, T+3/2], Dirichlet bound at Re ≥ 3/2
  (`zeta_logDeriv_bound_of_three_halves_le_re`, copied from
  `logDeriv_bound_of_three_halves_le_re` with χ := 1 — `neg_logDeriv_LFunction_eq`
  needs no χ ≠ 1), part (E) at Re ∈ [1, 3/2].
- (G) Main theorem: max of the two constants, σ ≥ 0 vs σ < 0, both signs;
  `LFunction 1 = riemannZeta` via `DirichletCharacter.LFunction_modOne_eq`.

No GRH anywhere (the gap controls |s−ρ| through |Im(s−ρ)| regardless of Re ρ).
One log fact used throughout: `1 ≤ log(T+2)` for T ≥ 1, from log 3 > 1
(exp 1 < 3); this replaces `one_le_log_N_add_two` (which needs N ≥ 2).

## 2. Attempts / Lean errors (verbatim + fixes)

All stages checked incrementally with `lake env lean ExplicitFormulaCore/ZetaGoodHeight.lean`
(exit 0 each time); final authoritative `lake build ExplicitFormulaCore.ZetaGoodHeight`
exit 0, "Build completed successfully (3751 jobs)", every `#print axioms` in the
file `[propext, Classical.choice, Quot.sound]` only. No `sorry`/`admit`/`axiom`
in the file (grep hits are only the header comment and `#print axioms` lines).

### Stages 1–8 (small-disc part, σ ∈ [0, 2])

- `one_le_log_add_two`: first attempt used `calc` with `<` in the middle
  step (`Real.log 3 > 1` via `Real.exp_one_lt_d9`); Lean demanded `≤` in a
  `calc` chain ending in `≤`. Fix: restructure to `1 < Real.log 3 ≤ Real.log (T+2)`
  then `le_of_lt`-style, i.e. prove `1 < Real.log (T+2)` and take `.le`.
- `zeta_ne_zero_of_left_half_plane`: `(1 - u) ≠ 1` first attempted from
  `u.re ≤ 0` by `sub_ne_zero` reasoning — wrong direction. Fix:
  `sub_eq_self.mp` (from `1 - u = 1` get `u = 0`, contradicting `u.im ≠ 0`).
- `log_g_ge_of_poisson_gap` zero trichotomy: original attempt derived
  `u ≠ 1` from `u.re ≥ 1` — false (u = 1 is consistent with Re ≥ 1);
  Lean failed with `hle1: True ⊢ False`. Fix: discharge the `u = 1` case
  FIRST (`g 1 = 1` via `zetaPoleRemoved_one`, `norm_num at hfu`), then
  derive `ζ u = 0` from `g u = 0` for `u ≠ 1`.
- `zeta_logDeriv_bound_of_three_halves_le_re` (stage 10): the literal
  `(1 : DirichletCharacter ℂ 1) n` inside `‖…‖` mis-parsed as an ENNReal
  enorm term `‖…‖ₑ`. Fix: local `set χ₁ : DirichletCharacter ℂ 1 := 1 with hχ₁def`,
  `rw [hχ₁def] at hL` at the end, then `rwa [LFunction_one_logDeriv_eq] at hL`.
  Also: a line break before `*` inside `‖…‖` caused a parse error
  ("unexpected token '‖'") — the `‖(χ₁ n : ℂ) * …‖` term must be on ONE line.
  Also: `add_le_add_left hL2ge _` was wrong here — use `add_le_add (le_refl _) hL2ge`.

### Stage 9a–c (zetaXi transfer identity + FE)

- `zetaXi_logDeriv_eq_of_im_ne_zero`, `hzim` sub-proof: after
  `rw [hre, h0, sub_zero] at h` the hypothesis came out as
  `|0 - s.im| ≤ ‖z - s‖` — `sub_zero` does not apply to `0 - s.im`.
  Fix: `rw [hre, h0, zero_sub, abs_neg] at h` (gives `|s.im| ≤ ‖z - s‖`,
  contradicting `hδim` and `|s.im| > 0` by `linarith`).
- `zetaXi_logDeriv_FE`: linter warnings "Variable name `hξu`/`hξv` is not
  explicitly referenced" — the differentiated FE needs no nonvanishing
  (it is pure differentiation of `zetaXi (1-s) = zetaXi s`). Fix: rename
  binders to `_hξu` / `_hξv` (hypotheses kept to mirror
  `completedLFunction_logDeriv_FE`'s signature shape).
- `zetaXi_one` / `zetaXi_one_sub_eq`: `zetaXi` is `ExplicitFormulaCore.zetaXi`
  (defined in ZetaZeroCounting as `s*(s-1)*completedRiemannZeta₀ s + 1`),
  so `zetaXi 1 = 1` is `unfold zetaXi; simp`; the FE identity for `s = 0, 1`
  uses `zetaXi_zero` (ZetaInterval) and `zetaXi_one`; the generic case uses
  `zetaXi_eq_mul_completedRiemannZeta` at `s` and `1-s` +
  `completedRiemannZeta_one_sub`, closed by `ring`.

### Stage 9d (`gammaR_logDeriv_bound_gap`)

- `hlogpi` calc: `pow_le_pow_left₀ (by norm_num) hT2 2` with
  `hT2 : 3 ≤ T + 2` produced `3 ^ 2 ≤ (T + 2) ^ 2` but the calc step needed
  `2 ^ 2 ≤ (T + 2) ^ 2`. Fix: use `(by linarith : (2 : ℝ) ≤ T + 2)` as the
  base bound. (This was the only error in 9d; the `2L` absorption in `key`
  — `log(2+‖z‖) ≤ log(3*(T+2)) = log 3 + L ≤ 2L` — and the
  `log π ≤ 2L` step via `Real.log_pow` compiled first try.)

### Stage 9e (`zeta_logDeriv_gap_left_half_plane`) + main theorem

- `hC30`: `div_nonneg (Nat.cast_nonneg _)` failed —
  `ArithmeticFunction.vonMangoldt n` is already ℝ-valued, so the numerator
  needs `ArithmeticFunction.vonMangoldt_nonneg`, not a Nat cast:
  `div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)`.
- Final calc step: `apply add_le_add_left _ _` failed to unify —
  in this Mathlib revision `add_le_add_left (h : a ≤ b) (c) : a + c ≤ b + c`
  (added constant on the RIGHT), while the goal has the shared term on the
  left. Fix: avoid the lemma entirely — prove
  `hKgL : 2 * Kg * L ≤ 2 * Kg * L ^ 2` by
  `mul_le_mul_of_nonneg_left (L ≤ L ^ 2) (0 ≤ 2 * Kg)` and close the step
  with `linarith [hKgL]`.

### Final verification (firsthand)

- `lake env lean ExplicitFormulaCore/ZetaGoodHeight.lean` — exit 0, no errors,
  `#print axioms zetaLogDerivBoundAtGoodHeight`:
  `[propext, Classical.choice, Quot.sound]`.
- `lake build ExplicitFormulaCore.ZetaGoodHeight` — exit 0,
  "Build completed successfully (3751 jobs)", same `#print axioms` output
  for the main theorem (info lines at 2601:0).
- `grep -n "sorry\|admit\|axiom"` on the file: only the header comment
  ("No `sorry`/`admit`/`axiom` in this file") and `#print axioms` lines.

## 3. Result

`zetaLogDerivBoundAtGoodHeight` proved UNCONDITIONALLY (no GRH, no extra
hypothesis), statement exactly as tasked. Constants: small-disc `C7`
(= `C6 + Kcnt*(K+3)` with `C6 = 4π·15 + 2π·C4`,
`C4 = 9·32 + Kcnt·(log(9/2) + log(K+1) + 1)`); left-half-plane
`C9 = (C3 + C7u) + 2·Kg` with `C3 = ∑' n, Λ(n)/n^(3/2)`,
`Kg = 1 + Cq + π`; main constant `C = max C7 C9`. File is 2603 lines.

## Coordinator note (Dec 9, ~16:20 CST)

Name collision found at assembly time: this file and `ZetaLeftHalfPlane.lean`
both defined `zeta_logDeriv_bound_of_three_halves_le_re` (B1: `LFunction 1`
form; here: `riemannZeta` form). Coordinator renamed this file's copy to
`riemannZeta_logDeriv_bound_of_three_halves_le_re` (def + use + `#print
axioms` line only, 3 occurrences); no proof changed. Rebuild below re-verifies.

## Coordinator note (Dec 9, ~16:25 CST)

Second collision at assembly time: this file and `ZetaZeroAvoiding.lean`
both defined `divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves`
(textually IDENTICAL statements) and
`zetaPoleRemoved_interval_zero_count_five_halves` (different statements:
B2 explicit-constant per `t`; here the `∃ K` form). Coordinator fix:
deleted this file's duplicate divisor-sum lemma and imported
`ExplicitFormulaCore.ZetaZeroAvoiding` (the single use site resolves to
B2's lemma unchanged); renamed this file's interval-count theorem to
`zetaPoleRemoved_interval_zero_count_five_halves_exists` (def + use sites
+ `#print axioms` line). No proof changed otherwise. Rebuild below
re-verifies.
