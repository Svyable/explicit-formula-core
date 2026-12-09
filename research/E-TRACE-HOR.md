# E-TRACE-HOR — the horizontal log-derivative bound (3CORE-2, HOR burner)

Burner 3CORE-2 (HOR). Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561.
Working tree: `~/workspace/erdos-cook/grh-conditional/explicit-formula-core/`.
Deliverable: `ExplicitFormulaCore/HorizontalBound.lean` (~800 lines, 11 declarations)
+ this trace. No other file was modified; no git commands were run.
`ExplicitFormulaCore/ZetaResidue.lean` (the parallel burner's untracked file)
was left alone.

## 1. Verdict: conditional reduction PROVED; one exact analytic input remains

`logDerivHorizontalBound χ` (stated in `LeftHalfPlane.lean`, line ~1460)
is **not** proved outright. What is proved, all exit 0, standard axioms only
(see §6):

* `quantitativeZeroAvoidingSequence` — for χ ≠ 1, `∃ K ≥ 0`, `∃ T : ℕ → ℝ`,
  `Tₙ → ∞`, `Tₙ ∈ [n+1, n+2]`, and for every zero `ρ`,
  `|Tₙ - |Im ρ|| ≥ 1 / ((K+1)·log (N·(Tₙ+2)))`.
  This is the quantitative gap the trace flagged as the hard point: mere
  `≠` (as in `zeroAvoidingSequence`) does not suffice for the bound on the
  `Tₙ`-segments, because the Poisson–Jensen zero sum needs `1/|s-ρ| ≤ 1/δ`
  per term with `δ ≳ 1/log T`. Unconditional (no GRH anywhere).
* `logDerivHorizontalBound_of_goodHeightBound` — for χ ≠ 1,
  `logDerivBoundAtGoodHeight χ → logDerivHorizontalBound χ`.
  The reduction is proved in Lean: the sequence plugs into the
  good-height estimate, and the avoidance clause `|Im ρ| ≠ Tₙ` follows
  because the gap lower bound is strictly positive.
* `logDerivBoundAtGoodHeight` — stated as a `Prop` def (no sorry): the
  log-derivative bound at one fixed good height `T ≥ 1` with ordinate
  gap `≥ 1/((K+1)·log (N(T+2)))`, for all `σ ∈ [-(T+1/2), 2]`, at both
  `σ ± iT`. This is the **single remaining analytic input**. Once it is
  proved, `logDerivLeftHalfPlaneBoundCorrected_of_horizontal` (already
  proved in `LeftHalfPlane.lean`) gives the corrected left-half-plane
  bound for primitive χ ≠ 1, unconditionally — and then the `Residue.lean`
  rework (a separate task) gives the corrected residue identity.

No weakening was done silently: the target def is untouched, the missing
piece is stated exactly, and nothing is claimed proved without Lean exit 0
+ standard axioms.

## 2. Proof route

### Stage A — radius-`5/2` Jensen count
* `divisor_sum_le_of_sup_bound_five_halves`: the `divisor_sum_le_of_sup_bound`
  proof with `r = 5/2`, `R = 3` (Jensen factor `log(6/5)` instead of
  `log(5/4)`). Radius `5/2` is forced: the disc about `2+it` must contain
  every zero with `|Im ρ - t| ≤ 3/2`, and `(2-Re ρ)² ≤ 4` for `Re ρ ∈ (0,1)`
  gives distance `≤ √(4 + 9/4) = 5/2` exactly. Radius `2` (the existing
  lemma) misses zeros with small `Re ρ` and ordinate near the window edge.
* `divisor_ge_one_of_mem_LZeros`: every nontrivial zero contributes `≥ 1`
  to the divisor of `LFunction χ` on the disc — adapted from
  `divisor_ge_one_of_mem_zerosUpToN` (which is for the completed function).
  Finiteness of the analytic order uses the identity principle on all of
  `ℂ` (order `⊤` would make `L` vanish everywhere, contradicting
  `|L(2+it)| ≥ 1/4`).
* `interval_zero_count_five_halves`: the sharp interval count at radius
  `5/2`, same proof as `interval_zero_count_two_explicit` (sup bound from
  convexity on `Re ≤ 2`, Dirichlet-series bound on `Re > 2`), constant
  `(log(4(2+C)) + A·log(5/2) + A)/log(6/5)`.

### Stage B — ordinate count in a window
* `mem_closedBall_two_of_mem_LZeros`: a zero with `|Im ρ - t| ≤ 3/2`
  lies in the radius-`5/2` disc, via `‖z‖² = Re² + Im² ≤ 4 + 9/4`.
* `window_card_le_divisor_finsum`: a finset of zeros all within `3/2` of
  `t` in ordinate has card `≤` the divisor finsum (same pattern as
  `zeroCountN_le_divisor_finsum`).
* `finsum_divisor_intCast`: the inner-cast finsum equals the cast of the
  integer finsum (to match `interval_zero_count_five_halves`, whose count
  is stated with the outer cast).
* `ordinate_window_card_le`: the number of *distinct* ordinates in
  `[n, n+3]` is `≤ 2·Kint·log (N(n+7/2))`. Two discs are needed: a zero
  with `Im ρ ∈ [n, n+3]` is counted in the `+t` disc, one with
  `Im ρ ∈ [-(n+3), -n]` in the `-t` disc (`t = n+3/2`); there is no
  conjugate-zero shortcut (conjugating a zero of `L_χ` gives a zero of
  `L_{χ̄}`, not of `L_χ`).

### Stage C — discrete pigeonhole
* `exists_grid_point_avoiding_finset`: among the `K+2` grid points
  `(n+1) + j/(K+1)`, `j = 0, …, K+1`, one is at distance `≥ 1/(4(K+1))`
  from every point of a finset `S` with `card S ≤ K`. Each `s ∈ S`
  forbids at most one grid point (two grid points are `1/(K+1)` apart,
  `> 2δ = 1/(2(K+1))`), so at most `K` of the `K+2` points are forbidden;
  the injection `φ` (chosen point ↦ its nearby `s`) gives
  `K+2 ≤ card S ≤ K`, contradiction. Pure real analysis; no `L`-function
  input.

### Stage D — assembly
* `quantitativeZeroAvoidingSequence`: `K := 16·Kint + 3`. The log
  conversion `log (N(n+7/2)) ≤ 2·log (N(Tₙ+2))` uses
  `N(n+7/2) ≤ (7/6)·N(Tₙ+2)` (since `Tₙ ≥ n+1`), `log(7/6) ≤ 1/6`
  (`Real.log_le_sub_one_of_pos`), and `1 ≤ log (N(Tₙ+2))`
  (`one_le_log_N_add_two`). Then `4·(card S + 1) ≤ (16·Kint+4)·log`
  gives the gap in the required `1/((K+1)·log)` form. Ordinates
  outside `[n, n+3]` are at distance `> 1` from `Tₙ ∈ [n+1, n+2]`,
  which dominates `1/((K+1)·log) ≤ 1`.
* `logDerivBoundAtGoodHeight` + `logDerivHorizontalBound_of_goodHeightBound`:
  the def (see §1) and the two-line reduction.

## 3. Why the remaining def is the right split (analysis)

The classical proof of the horizontal bound is the partial-fraction /
Hadamard route, and the repo has no Hadamard product for `L`
(`LogDeriv.lean` header: "no Hadamard product"). The def isolates exactly
the estimate that route needs, in a form the proved Poisson–Jensen
machinery can attack:

* For `σ ∈ [0, 2]`, `s = σ ± iT`: differentiated Poisson–Jensen
  (`differentiatedPoissonJensen_proof`) on the radius-`1/2` disc centred
  at `s`. The disc stays in `Re ∈ [-1/2, 5/2]`, where `∫|log|L‖` is
  `O(log T)` by convexity (`LFunction_log_le_of_convexity_small` is the
  pattern; its GRH use — locating zeros at `Re = 1/2` — is not needed
  here, since the Jensen lower bound for `log|L(s)|` only needs
  `log|Blaschke| ≥ log(δ/R)` per zero in the disc, and there are
  `O(log T)` of them by the interval count). Zero sum: zeros in the disc
  have `|Im ρ - T| ≤ 1/2` hence are `O(log T)` in number
  (`interval_zero_count_five_halves`); each Blaschke term is
  `≤ 1/|s-ρ| + O(1) ≤ 1/δ + O(1)` because `|s-ρ| ≥ |Im(s-ρ)| ≥ δ`.
  Total `O(log T / δ) = O(log² T)` with `δ ≳ 1/log T`. `L(s) ≠ 0`
  follows from the gap (nontrivial zeros have `Im ρ ≠ ±T`; trivial zeros
  have `Im = 0 ≠ T ≥ 1`).
* For `σ ∈ [-(T+1/2), 0]`: the functional equation
  (`logDeriv_FE` in `LeftHalfPlane.lean`, currently stated only for the
  half-integer lines — it needs generalising to all `σ ≤ 0`, `|t| ≥ 1`).
  Then `1-s` has `Re ∈ [1, T+3/2]`: `Re ≥ 3/2` is the Dirichlet-series
  bound (`logDeriv_bound_of_three_halves_le_re`, constant), `Re ∈ [1, 3/2]`
  is the `σ ∈ [0, 2]` estimate above at the point `1-s` (its ordinate is
  still `±T`, so the same gap applies). The two gamma-factor terms are
  `O(log T)` via digamma reflection (`digamma_reflection`): the
  `ψ(1-z)` terms are in the quarter-plane range
  (`digamma_norm_le_of_quarter_re`), and `‖cot(πz)‖` is bounded for
  `|Im z| ≥ 1/2` (`‖cot‖² ≤ coth²(π·Im z)`, from `norm_sin_pi_sq` /
  `norm_cos_pi_sq` — the half-integer-line computation generalises).
* The crude `∫|log|L‖` bound FAILS on the left half-plane by the
  kernel-zero-mean trick's absence: `log|L(ζ)|` itself is `O(M log M)`
  at `Re ζ ~ -M` (functional equation + Stirling), so the Poisson
  integral must use that the differentiated kernel integrates to `0`
  against constants and bound the *variation* of `log|L|` around the
  circle — via the FE bound on `(L′/L)` along the circle, which is
  `O(log² T)` and hence acceptable. A follow-up burner that bounds
  `∫|log|L‖` crudely on the left half-plane will get `O(M log M)` and
  fail; this is the main trap (see §5).
* No GRH is needed anywhere in the def's proof: the ordinate gap controls
  `|s-ρ|` from below through `|Im(s-ρ)|` regardless of `Re ρ`, and the
  interval count is unconditional. The existing `logDeriv_offLine_small_disc`
  is NOT a shortcut: it needs GRH (to locate zeros at `Re = 1/2`) and its
  `1/ε` blows up at `σ → 1/2`; the gap version replaces `1/ε` by `1/δ`
  with `δ ≳ 1/log T`.

## 4. What remains

* **`logDerivBoundAtGoodHeight χ`** — the single remaining analytic input,
  stated exactly as a `Prop` def in `HorizontalBound.lean`. Route in §3.
  Estimated shape: generalise `logDeriv_FE` to all `σ ≤ 0` + a
  gap-version of `logDeriv_offLine_small_disc` (radius-`1/2` disc,
  `δ`-gap in place of GRH + `ε`) + the kernel-zero-mean variation bound.
  This is the largest remaining chunk of the horizontal bound; it is
  real analysis, not a formalisation gap.
* **χ = 1 (zeta) gap sequence** — not proved here. Same pigeonhole, with
  a radius-`5/2` variant of `zetaPoleRemoved_interval_zero_count`
  (`ZetaInterval.lean`, currently radius `2`) and a `divisor ≥ 1` lemma
  for `zetaPoleRemoved`/`zetaXi` at ζ-zeros. The consumer
  (`logDerivLeftHalfPlaneBoundCorrected_of_horizontal`) only needs
  primitive χ ≠ 1, so this is not on the critical path.
* **`Residue.lean` rework** (separate task, per E-TRACE-LHP §6): consume
  the corrected def + the horizontal bound once `logDerivBoundAtGoodHeight`
  is proved.

## 5. Lean errors, verbatim with fixes

Checks run as (one at a time, detached, never concurrent):
`cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core &&
export PATH="$HOME/.elan/bin:$PATH" &&
timeout 1200 lake env lean ExplicitFormulaCore/HorizontalBound.lean`
(Checks took ~9–31s wall; the manifest-out-of-date warning about Mathlib
is pre-existing and harmless.)

### Round 1 — Stage A (exit 1), 3 errors
* `𝓝` unknown identifier in `divisor_ge_one_of_mem_LZeros`
  (`∃ᶠ z in 𝓝[≠] ρ, …`). Fix: `open scoped Topology` at the top of the
  file (the `𝓝` notation lives there; `LogDeriv.lean` opens it too).
* `HMul ℝ ℂ ?m` in the identity-principle step: `hEq (2 + t * Complex.I)`
  elaborates `t * Complex.I` before the expected type `ℂ` propagates.
  Fix: pass the point with an explicit cast and named argument,
  `hEq (x := (2 : ℂ) + (t : ℂ) * Complex.I) (Set.mem_univ _)` — note
  `Set.EqOn` takes the point *implicitly* and the membership proof
  explicitly (the first attempt passed the point as the proof argument:
  "Type mismatch … expected `?m ∈ Set.univ`").

### Round 2 — Stage B, pigeonhole (exit 1), 6 errors
* `|T n - |ρ.1.im||` does not parse (nested abs with adjacent `||`):
  "unexpected token ':='; expected term" reported at the *previous* line.
  Isolated in a scratch file: `≤ |T n|` parses, `≤ |T n - |ρ.1.im||`
  does not, `≤ |T n - (|ρ.1.im|)|` does. Fix: parenthesise the inner abs
  everywhere (`|T - (|ρ.1.im|)|`). This error is positional-misleading —
  it is reported far from the actual `||`.
* `div_left_injective₀` unknown identifier. Fix: `div_eq_div_iff` +
  `mul_right_cancel₀`.
* `choose` on `∀ j ∈ Finset.range, ∃ s, …` gives `φ` the dependent type
  `(j : ℕ) → j ∈ range → ℝ`, which `Set.InjOn φ` rejects. Fix: first
  build the unconditional version `∀ j, ∃ s, j ∈ range → …` (junk value
  `0` off the grid), then `choose`.
* `Set.InjOn φ ↑(Finset.range …)` fails to elaborate the coercion
  ("expected `Set ?m`"). Fix: ascribe the set explicitly,
  `Set.InjOn φ (Finset.range (K + 2) : Set ℕ)`.
* `Finset.card_image_of_injOn` used as a bare `rw` leaves the InjOn
  hypothesis as a *later* goal, so the following `intro` block targeted
  the wrong goal. Fix: prove the InjOn as a standalone `have` first,
  then `rw [Finset.card_image_of_injOn hGinj, Finset.card_range]`.
* `Int.cast_finsum` unknown constant. Fix: `AddMonoidHom.map_finsum`
  with `(Int.castRingHom ℝ).toAddMonoidHom` and an explicit
  `Function.HasFiniteSupport` proof (the lemma takes the finite-support
  proof as an argument; the function itself is implicit).

### Round 3 — Stage B/C (exit 1), 5 errors
* `Finset.filter_card_add_filter_neg_card_eq_card` unknown constant, and
  `Finset.filter_union_filter_neg_eq` / `Finset.disjoint_filter_filter_neg`
  also unknown. Fix: prove the split by hand (`ext` + `Finset.disjoint_left`
  + `Finset.card_union_of_disjoint`).
* `field_simp` on `2 * δ = 1 / (2 * (↑K + 1))` leaves the residual goal
  `⊢ 2 ^ 2 = 4`. Fix: avoid `field_simp`; use `mul_one_div` +
  `div_eq_div_iff` + `ring`.
* `h2` in the `hhalf` proof had the same `field_simp` residue. Fix:
  `div_lt_div_of_pos_left` directly.
* `push_neg` is deprecated (warning only). Fix: `push Not at …`.
* `Real.log_mul` takes `x ≠ 0` / `y ≠ 0`, not `0 < y`. Fix: pass
  `hNTpos.ne'`.

### Round 4 — Stage D (exit 1), 4 errors
* `push Not at hmem` on `¬(A ∧ B)` gives `A → ¬B`, not a disjunction,
  so `rcases hmem with hlt | hgt` fails ("not an inductive datatype").
  Fix: `by_cases hle : (n:ℝ) ≤ |ρ.1.im|` and derive
  `(n:ℝ)+3 < |ρ.1.im|` via `not_le.mp (fun h => hmem ⟨hle, h⟩)`.
* `lt_of_not_le` unknown identifier (the fix above uses `not_le.mp`).
* `lt_of_le_of_lt hone hbig` has type `<` but the goal is `≤`.
  Fix: `(lt_of_le_of_lt hone hbig).le`.
* `tendsto_atTop_mono` unknown identifier (this file does not inherit
  the `open Filter` that makes it resolve in `LeftHalfPlane.lean`).
  Fix: `Filter.tendsto_atTop_mono`.
* `positivity` cannot prove `0 < (N:ℝ) * (T + 2)` (it does not know
  `T ≥ 1`). Fix: explicit `hNTpos` via `mul_pos` + `Nat.cast_pos` +
  `linarith`.

### Round 5 — pigeonhole tail (exit 1), 2 errors
* `|φ b - g b|` vs `|g b - φ b|` in `add_lt_add`. Fix: `abs_sub_comm`
  rewrite for the second term.
* The `hcast` proof (`((|↑a - ↑b| : ℤ) : ℝ) = |↑a - ↑b|`): after
  `push_cast` + `rw [Int.cast_abs, Int.cast_sub]` the goal is
  `|↑a - ↑b| = |↑a - ↑b|` with the two sides differing by a
  `ℕ → ℤ → ℝ` vs `ℕ → ℝ` cast, which `rw`'s auto-`rfl` does not close.
  Fix: prove it by `simp`.

### Round 6 (exit 0) — full file green, axioms standard-only (§6).

## 6. Final verification

```
cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
export PATH="$HOME/.elan/bin:$PATH"
timeout 1200 lake env lean ExplicitFormulaCore/HorizontalBound.lean
exit=0
```
Output (only the pre-existing manifest warning):
```
'ExplicitFormulaCore.divisor_sum_le_of_sup_bound_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.divisor_ge_one_of_mem_LZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.interval_zero_count_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.exists_grid_point_avoiding_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.mem_closedBall_two_of_mem_LZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.window_card_le_divisor_finsum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.finsum_divisor_intCast' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.ordinate_window_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.quantitativeZeroAvoidingSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExplicitFormulaCore.logDerivHorizontalBound_of_goodHeightBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`/`admit`/`axiom` in the file (grep clean apart from the header
comment, which mentions the words only to forbid them). Declaration list
verified after every append (`grep -n "^lemma \|^theorem \|^def "`):
11 declarations, none dropped.

## 7. Process notes / lessons (for the next burner)

* **Nested abs `|x - |y||` does not parse** — the error is reported at an
  unrelated earlier line ("unexpected token ':='"). Always write
  `|x - (|y|)|`. If a parse error points at a healthy-looking line, look
  for a `||` later in the same declaration.
* **`choose` on a bounded `∀ j ∈ s, ∃ …` gives a dependent function.**
  Build the unconditional version first (junk value off the finset).
* **`rw` with a conditional lemma reorders goals**: the hypothesis becomes
  a later goal; prove it as a standalone `have` before rewriting.
* **Append edits anchored on the last lemma + `end`** (E-TRACE-LHP §5):
  after every append, grep the declaration list and diff it against the
  expected list. No lemmas were dropped in this file.
* **API facts that had to be looked up, not guessed** (all verified
  against Mathlib rev 0653561 or the repo): `𝓝` needs
  `open scoped Topology`; `Set.EqOn` takes its point implicitly;
  `Real.log_mul` takes `≠ 0` hypotheses; `Real.log_le_sub_one_of_pos`
  gives `log x ≤ x - 1`; `div_lt_div_of_pos_left` is the right form for
  `1/(2x) < 1/x`; `AddMonoidHom.map_finsum` needs a
  `HasFiniteSupport` argument; `push Not` replaces deprecated `push_neg`;
  `Filter.tendsto_atTop_mono` must be qualified here (no `open Filter`
  in this file); `tendsto_natCast_atTop_atTop` is root-namespace.
