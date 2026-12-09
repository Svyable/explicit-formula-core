# E-TRACE-GOODHEIGHT — the good-height bound (3CORE-2 GOODHEIGHT burner)

Target: prove `logDerivBoundAtGoodHeight` (the exact `Prop` def in
`ExplicitFormulaCore/HorizontalBound.lean`, lines 735–748) as a standalone
theorem in a NEW file `ExplicitFormulaCore/GoodHeight.lean` (do NOT edit
`HorizontalBound.lean` itself). Once proved, `logDerivHorizontalBound`
follows via the already-proved reduction
`logDerivHorizontalBound_of_goodHeightBound`, hence the corrected
left-half-plane bound for primitive `χ ≠ 1` unconditionally, hence the
Residue rework can proceed. No GRH is needed anywhere in this proof.

**Status: DONE.** The main theorem
`logDerivBoundAtGoodHeight_of_primitive` is Lean-green via
`lake build ExplicitFormulaCore.GoodHeight` (exit 0), `#print axioms`
shows only `[propext, Classical.choice, Quot.sound]` for every new
theorem, zero sorryAx. Final verification: build 22 (`/tmp/gh-build22.log`).

## 0. Target (read firsthand from HorizontalBound.lean:735–748)

```lean
def logDerivBoundAtGoodHeight (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
    (∀ ρ : LZeros χ,
      (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2))) ≤ |T - (|ρ.1.im|)|) →
    ∀ σ : ℝ, -(T + 1 / 2) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2
```

Final theorem (in `GoodHeight.lean`, proves the def itself, so the
statement match is by construction):

```lean
theorem logDerivBoundAtGoodHeight_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) :
    logDerivBoundAtGoodHeight χ
```

## 1. Why primitivity is a hypothesis (not a weakening)

The def as stated is FALSE for imprimitive `χ ≠ 1`: Euler factors at
`p ∣ N` put zeros of `L(χ,·)` on the imaginary axis (`Re s = 0`,
`Im s = (2πk − arg χ*(p))/log p`), which the `LZeros` gap hypothesis
does not control; `(L′/L)(σ + iT)` then blows up like `1/σ` as
`σ → 0⁺` at such a height. The consumers
(`logDerivHorizontalBound_of_goodHeightBound`,
`logDerivLeftHalfPlaneBoundCorrected_of_horizontal`) only ever apply
the def at primitive `χ ≠ 1`. `χ = 1` (zeta) needs its own functional
equation and is not attempted.

## 2. Route (from E-TRACE-HOR §3, verified firsthand)

(i) Generalise `logDeriv_FE` from half-integer lines to all `σ ≤ 0`,
`|t| ≥ 1` (already stated for general `u`; only hypotheses need
discharging). (ii) A gap-version of `logDeriv_offLine_small_disc`
(radius-1/2 disc, `δ`-gap in place of GRH + `ε` — the existing lemma
is NOT a shortcut: it needs GRH and its `1/ε` blows up at `σ → 1/2`).
(iii) The kernel-zero-mean variation bound on the left half-plane —
the main trap: crude `∫|log|L‖|` is `O(M log M)` there, so the Poisson
integral must use that the differentiated kernel integrates to 0
against constants. **Design decision:** the FE transfer route avoids
Poisson–Jensen on the left half-plane entirely, so (iii) is discharged
by the FE transfer (Stage 9), not by a left-half-plane
Poisson–Jensen estimate.

Notation in the proofs: `L := Real.log ((N:ℝ) * (T + 2)) ≥ 1`,
`δ := 1 / ((K+1) * L)`, `Csup := max (Real.log C) 0 + 2*A + 1`,
`Kint := (Real.log (4*(2+C)) + A*Real.log (5/2) + A) / Real.log (6/5)`,
`t := s.im` with `|t| = T`. Convexity witnesses `(C, A, hC, hA, hbound)`
come from `LFunctionConvexityBound_of_ne_one`.

## 3. What is proved (all Lean-green, standard axioms only)

File: `ExplicitFormulaCore/GoodHeight.lean` (2632 lines). Imports
`ExplicitFormulaCore.HorizontalBound`. Namespace `ExplicitFormulaCore`,
`variable {N: ℕ} [NeZero N]`, `open scoped Topology`,
`open scoped ComplexConjugate`.

| Stage | Theorem | What it is | `#print axioms` line |
|---|---|---|---|
| 1 | `ne_neg_nat_of_im_ne_zero` | `w.im ≠ 0 → w ≠ -(m:ℂ)` | 256 |
| 1 | `gammaFactor_ne_zero_of_im_ne_zero` | `γ` nonvanishing at `Im ≠ 0` (`omit [NeZero N] in`) | 257 |
| 1 | `LFunction_ne_zero_of_left_half_plane` | FE nonvanishing, `Re u ≤ 0`, `Im u ≠ 0` | 258 |
| 1 | `LFunction_ne_zero_of_good_height` | nonvanishing at good height in the strip | 259 |
| 1 | `gap_inv_of_gap` | gap transfers `χ → χ⁻¹` via `ρ ↦ 1−ρ` | 260 |
| 2 | `divisor_sum_le_small_gap` | small-disc divisor count `≤ Kint·L` | 349 |
| 3 | `LFunction_log_le_of_convexity_small_gap` | convexity sup bound, radius 1/2, `0 ≤ s.re` | 636 |
| 3 | `LFunction_log_le_of_convexity_five_halves` | convexity sup bound, radius 5/2, factor 9/4 | 637 |
| 4 | `integral_abs_log_LFunction_le_five_halves` | `∫\|log‖L‖\|` on 5/2-circle `≤ 2π·(2·Csup + log 4)·L` | 845 |
| 5 | `log_LFunction_ge_of_poisson_gap` | **Lemma 4:** `-log‖L χ s‖ ≤ C4·L²`, `C4 = 9·(2·Csup + log 4) + Kint·(log(9/2) + log(K+1) + 1)` | 1307 |
| 6 | `integral_abs_log_LFunction_small_gap` | **Lemma 6:** small-circle `∫\|log‖L‖\| ≤ (4π·Csup + 2π·C4)·L²` | 1532 |
| 7 | `logDeriv_gap_small_disc` | **Lemma 7:** `‖(L′/L)(s)‖ ≤ C7·L²`, `C7 = C6 + Kint·(K+3)`, `0 ≤ s.re ≤ 2` | 1966 |
| 8 | `gammaFactor_logDeriv_bound_gap` | **Lemma 8:** `‖(γ′/γ)(w)‖ ≤ Kg·L`, `Kg = (1+Cq+2π)/2`, `\|w.im\| = T`, `-(T+1/2) ≤ w.re ≤ T+3/2` | 2370 |
| 8 | `norm_sin_pi_sq_general`, `norm_cos_pi_sq_general`, `sinh_le_sinh_of_le`, `abs_sinh_eq`, `sinh_pi_div_two_ge_one`, `one_le_sinh_sq_pi_im`, `sin_pi_ne_zero_of_half_im`, `norm_cot_pi_le_two` | supporting lemmas (`‖cot(πz)‖ ≤ 2` for `\|Im z\| ≥ 1/2`) | — |
| 9 | `logDeriv_gap_left_half_plane` | **Lemma 9:** FE transfer, `‖(L′/L)(u)‖ ≤ C9·L²`, `-(T+1/2) ≤ u.re ≤ 0` | 2578 |
| — | `logDerivBoundAtGoodHeight_of_primitive` | **Main theorem:** the def for primitive `χ ≠ 1` | 2630 |

Every `#print axioms` line above reports
`[propext, Classical.choice, Quot.sound]` and zero sorryAx.

### The uniformity restructure (the key formalisation move)

The def has `∃ C` BEFORE `∀ T ∀ σ`, so the final theorem needs ONE
constant for all `T`, `σ`. The constants `C4, C6, C7, C9` depend only
on `K` and the convexity data — never on `T` or `σ` — but the
pointwise `∃`-form of Lemmas 4/6/7 hides that: two applications give
two unrelated opaque witnesses. Fix (builds 18–19): restate Lemmas 4,
6, 7, 9 with the `∃` moved BEFORE the `∀ T` and `∀ s/u` (the `∀`
inside the `∃`), i.e. `∃ C, 0 ≤ C ∧ ∀ {T}, 1 ≤ T → gap → ∀ {s}, …`.
The proofs are restructured so the `refine ⟨explicit, nonneg, ?_⟩`
happens before the `intro T … s …`, and the `T`/`s`-dependent setup
moves inside the second bullet. Lemma 8 already had this form.
The final theorem then obtains the two uniform constants (`C7u`,
`C9u`) once and takes `C := max C7u C9u`.

## 4. Verification (final, authoritative)

```sh
cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
export PATH="$HOME/.elan/bin:$PATH"
lake build ExplicitFormulaCore.GoodHeight
```

Build 22 (`/tmp/gh-build22.log`): `lake exit=0`, `0` lines matching
`^error`, `Build completed successfully (3747 jobs)`, no `sorryAx`
anywhere in the log. The 4 `sorry` mentions in the log are the
pre-existing `Spec.lean` warnings (lines 167, 179, 189, 199) — not in
`GoodHeight.lean`. `GoodHeight.lean` itself contains no `sorry` /
`admit` / `axiom` (only the header comment stating that fact and the
`#print axioms` probes). `lake env lean <file>` is NOT authoritative
(it does not apply the lakefile's `autoImplicit = false`); only
`lake build` counts, and it is what is reported here.

## 5. Every Lean error, verbatim, with its fix

### Builds 5–8 (Stage 5, Lemma 4)

- `conj` unknown identifier everywhere — fix: add
  `open scoped ComplexConjugate` at file top.
- `differentiable_LFunction hχ` type mismatch —
  `DirichletCharacter.differentiable_LFunction` takes `χ ≠ 1`, not
  `IsPrimitive`; fix: pass `hχ1` (3 sites).
- `one_le_log_N_add_two hN2` has `|?m|` vs expected `T` — fix:
  `(t := T)` + `abs_of_nonneg`.
- `le_of_not_ge h0` where `h0: u.re ≤ 0` after `push Not` — fix: pass
  `h0` directly to `LFunction_ne_zero_of_left_half_plane`.
- `Int.cast_sum` rewrite direction wrong in `h3` — fix:
  `rw [← Int.cast_sum]` + `congr 1`.
- `Real.log_mul` pattern mismatch in `hlogδ` — fix: rewrite
  `9/(2δ) = (9/2) * ((K+1) * L)` (parenthesised), `field_simp` alone
  (no trailing `ring`).
- `add_le_add_left` is `b ≤ c → ∀ a, b + a ≤ c + a` (adds on the right
  in this Mathlib version) — fix: use `add_le_add_right` /
  `add_le_add_left hbound2 _` with explicit arguments, and restructure
  the final `L²` absorption as a separate `h2` with `hbound2` proved
  by nested `mul_le_mul_of_nonneg_left`.

### Builds 6–7

- `calc` step after `rw [hstep]` — a `rw` inside a `calc` block breaks
  the step chain; fix: fold the rewrite into the first `calc` equality
  (`... = ... := by ring`, next step `≤ ... := add_le_add_left hbound2 _`).
- `hsum_eq.symm` type mismatch (multiplication order) — fix:
  `rw [mul_comm (Real.log (2*δ/9)) _]` before `exact hsum_eq.symm`.
- `ring` after `rw [hlog_inv]` — `rw` already closed the goal,
  trailing `ring` errors "No goals"; fix: delete it.

### Build 8

- `calc` indentation — the `ring` proof of a `calc` equality step must
  be indented under the `=` line, not at the step level; fix: re-indent.

### Builds 11–13 (Stage 7)

- `rw [div_eq_mul_one_div, mul_comm...]` — `div_eq_mul_one_div` with
  underscores leaves a stuck `CommMagma ?m` typeclass problem; fix:
  `rw [mul_comm (1 / (2 * Real.pi)) _]; exact (div_eq_mul_one_div _ _).symm`.

### Build 14 (Stage 8)

- `Real.sinh_strictMono.monotone` / `Real.abs_sinh` unknown constants
  (in `DerivHyp`, not imported) — fix: prove `sinh_le_sinh_of_le` and
  `abs_sinh_eq` locally from `Real.exp_le_exp` and `Real.sinh_eq`.
- `Real.exp_one_gt_d9: 2.7182818283 < Real.exp 1` — fix literal to
  `2.7182818283`.
- `rw [h1, hwT,...]` in `him2`/`him1` — `|w.im|` occurs only after
  `abs_div`; fix: `rw [h1, abs_div, hwT, abs_of_pos...]`.

### Build 16 (baseline re-check after the HorizontalBound swap-back)

```
error: ExplicitFormulaCore/GoodHeight.lean:2175:65: unexpected token 'omit'; expected 'lemma'
```
The doc comment `/-- … -/` was placed BEFORE `omit [NeZero N] in`,
which the parser rejects (it expects a declaration keyword after a
doc comment). Fix: move `omit [NeZero N] in` BEFORE the doc comment
(the pattern already used at lines 83–86 for
`gammaFactor_ne_zero_of_im_ne_zero`). Also fixed the harmless
`ring` info at (then) line 2084:6 in `abs_sinh_eq` (`Try this: ring_nf`
— `ring` failed on `Real.exp (- -x)` vs `Real.exp x` as atoms) by
adding `neg_neg` to the rewrite:
`rw [Real.sinh_eq, Real.sinh_eq, neg_neg]; ring`.

### Build 18 (after the uniformity restructure of Lemmas 4/6/7)

```
error: ExplicitFormulaCore/GoodHeight.lean:1478:6: No goals to be solved
error: ExplicitFormulaCore/GoodHeight.lean:1515:34: Unknown identifier `hlow`
error: ExplicitFormulaCore/GoodHeight.lean:1951:57: Application type mismatch: The argument
  hC6
has type
  1 ≤ ?m.7347 → ... → ∫ (θ : ℝ) in 0..2 * Real.pi, |Real.log ‖…‖| ≤ C6 * Real.log (↑N * (?m.7347 + 2)) ^ 2
but is expected to have type
  0 ≤ C6
in the application
  mul_nonneg hC6
```
Causes/fixes:
- 1478 + 1515 (Stage 6): the `have hlow := hC4 hT hgap hs1 hs2 hstT'`
  line was passed through the `+2`-indenting block move, landing at
  indent 6 inside the `hsplit` calc's `by` block instead of indent 4
  in the bullet-2 body. Fix: dedent it to 4 spaces.
- 1951 (Stage 7): the old obtain gave `hC6 : 0 ≤ C6`; the new obtain
  gives `⟨C6, hC60, hC6⟩` with `hC60 : 0 ≤ C6` and `hC6` the
  `∀`-statement, but the final calc still used `hC6` as the nonneg.
  Fix: `mul_nonneg hC6 (sq_nonneg L)` →
  `mul_nonneg hC60 (sq_nonneg L)`.

### Build 20 (first Lemma 9 + final theorem)

```
error: ExplicitFormulaCore/GoodHeight.lean:2576:26: unexpected token '#print'; expected ':='
error: ExplicitFormulaCore/GoodHeight.lean:2511:10: Application type mismatch: The argument
  u
has type
  ℂ
of sort `Type` but is expected to have type
  |Complex.im ?m.952| = T
of sort `Prop` in the application
  hG hT u
error: ExplicitFormulaCore/GoodHeight.lean:2562:2: 'calc' expression has type
  ‖deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u‖ ≤ (C3 + C7u + 1 + 2 * Kg) * L ^ 2
of sort `Prop` but is expected to have type
  Sort ?u.335
of sort `Type ?u.335`
error: ExplicitFormulaCore/GoodHeight.lean:2515:24: Application type mismatch: The argument
  hvT
has type
  |(1 - u).im| = T
but is expected to have type
  -(T + 1 / 2) ≤ Complex.re ?m.1974
in the application
  hG hT ?m.1981 hvT
error: ExplicitFormulaCore/GoodHeight.lean:2560:16: Unknown identifier `hlogN`
error: ExplicitFormulaCore/GoodHeight.lean:2615:36: Application type mismatch: The argument
  le_max_right ?m.387 ?m.388
has type
  ?m.388 ≤ max ?m.387 ?m.388
but is expected to have type
  C7u ≤ max C7u C9u
in the application
  mul_le_mul_of_nonneg_right (le_max_right ?m.387 ?m.388)
```
Causes/fixes:
- 2511 + 2515: Lean does NOT fill an implicit binder (`{w}` of `hG`)
  with a positional argument — it inserts a metavariable and expects
  the next argument to be the following explicit hypothesis. Fix: use
  named arguments `hG hT (w := u) …` and `hG hT (w := 1 - u) …`.
- 2615: `C7u ≤ max C7u C9u` is `le_max_left`, not `le_max_right`.
  Fix: `le_max_right _ _` → `le_max_left _ _` in the `h7m` bullet
  (the `C9u ≤ max C7u C9u` uses of `le_max_right` are correct).
- 2560/2562/2576: cascades of the above (see build 21).

### Build 21 (after the named-arg + `le_max_left` fixes)

```
error: ExplicitFormulaCore/GoodHeight.lean:2577:26: unexpected token '#print'; expected ':='
error: ExplicitFormulaCore/GoodHeight.lean:2563:2: 'calc' expression has type
  ‖deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u‖ ≤ (C3 + C7u + 1 + 2 * Kg) * L ^ 2
of sort `Prop` but is expected to have type
  Sort ?u.335
of sort `Type ?u.335`
error: ExplicitFormulaCore/GoodHeight.lean:2521:10: Unknown identifier `hlogN`
error: ExplicitFormulaCore/GoodHeight.lean:2391:55: unsolved goals
```
The `?_` hole in hnorm's calc step was restructured into an explicit
`have hlogNnorm` before the calc, but `hlogN` was STILL unknown at
its `exact hlogN` — while the unsolved-goals dump showed `hlogN` IS
in the final context and the goal is the expected
`‖(L′/L)(u)‖ ≤ (C3 + C7u + 1 + 2 * Kg) * L ^ 2`. Root cause: the
single-step `calc` inside `hlogN`'s proof
(`calc (N:ℝ) ≤ (N:ℝ)*(T+2) := by apply …; linarith`) silently broke
the `have` (no error was ever reported at its own lines, but the
identifier never entered scope). Fix (build 22): drop the calc,
prove `hlogN` by the apply chain
`rw [hLdef]; apply Real.log_le_log (by positivity);
apply le_mul_of_one_le_right (by positivity); linarith`.
**Lesson: never use a single-step `calc … := by` as the last step of
a `have` proof in this file; use the apply chain instead.**

### Build 22 — GREEN

`lake exit=0`, `0` `^error` lines, `Build completed successfully
(3747 jobs)`, no `sorryAx`. `#print axioms` for
`logDeriv_gap_left_half_plane` (line 2578) and
`logDerivBoundAtGoodHeight_of_primitive` (line 2630) both report
`[propext, Classical.choice, Quot.sound]`.

## 6. Tree state notes

- `ExplicitFormulaCore/HorizontalBound.lean` and
  `research/E-TRACE-HOR.md` were deleted from the working tree
  between 19:41 and 19:44 UTC on Dec 9, 2026, after this burner had
  read both in full; the coordinator later restored both files. This
  burner then did the swap-back in `GoodHeight.lean`: import changed
  from `ExplicitFormulaCore.LeftHalfPlane` to
  `ExplicitFormulaCore.HorizontalBound`; the AUX inlines
  (`divisor_sum_le_of_sup_bound_five_halves_aux`,
  `interval_zero_count_five_halves_aux`) were deleted and the original
  names restored at the call sites. The proof is unchanged by the
  swap-back; the final theorem is stated against the def name itself,
  not an expanded statement.
- No git commands were run by this burner (forbidden by task). No
  `lake update`. Only `ExplicitFormulaCore/GoodHeight.lean` and this
  trace file were created/modified by this burner.
- Cell note: Lean starves under load; builds took ~55–210s each.
  One Lean job at a time; a parallel (R) burner runs in the same tree.

## 7. What remains

- **Nothing remains for this target.** `logDerivBoundAtGoodHeight`
  is proved (for primitive `χ ≠ 1`, unconditionally, no GRH).
- Downstream (not this burner): `logDerivHorizontalBound` via
  `logDerivHorizontalBound_of_goodHeightBound`; the corrected
  left-half-plane bound via
  `logDerivLeftHalfPlaneBoundCorrected_of_horizontal`; the Residue
  rework can proceed.
- Out of scope by design: `χ = 1` (zeta — needs its own functional
  equation); imprimitive `χ ≠ 1` (the def is false there, §1);
  explicit numerical values for the constants (they are existential,
  not computed).
- The 4 `Spec.lean` sorry warnings (lines 167, 179, 189, 199) are
  pre-existing work-list items, untouched by this burner.

## 8. Key API facts verified firsthand (do not re-derive)

- `LZeros χ := {ρ | LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}`
  (Basic.lean). `one_le_log_N_add_two hN2: 1 ≤ Real.log ((N:ℝ) * (|t| + 2))`
  — implicit `t` must be supplied, e.g. `(t := T)`, then
  `abs_of_nonneg` to remove `|T|`.
- `poissonJensen_value`, `re_poissonIntegralHol`,
  `Real.circleAverage_mono`, `circleIntegrable_re_kernel_mul`,
  Mathlib `le_re_herglotzRieszKernel` / `re_herglotzRieszKernel_le`
  (Poisson kernel bounds `(R−‖w−c‖)/(R+‖w−c‖) ≤ P ≤ (R+‖w−c‖)/(R−‖w−c‖)`).
- `logDeriv_FE (hχ : IsPrimitive χ) (hχ1 : χ ≠ 1) {u} (hLu) (hLv)
  (hγu) (hγv) (hu0 : u ≠ 0) (hv0 : (1 - u) ≠ 0) (hγdiffu) (hγdiffv)`:
  `(L′/L)_χ(u) = -(L′/L)_{χ⁻¹}(1-u) - ↑(Real.log (N:ℝ)) - (γ′/γ)_χ(u)
  - (γ′/γ)_{χ⁻¹}(1-u)` (LeftHalfPlane.lean:1189).
- `gammaFactor_ne_zero_of_pos_re (hw : 0 < w.re)`,
  `gammaFactor_inv : gammaFactor χ⁻¹ = gammaFactor χ`,
  `differentiableAt_gammaFactor_of_ne (hne : ∀ m, s/2 ≠ -(m:ℂ))
  (hne1 : ∀ m, (s+1)/2 ≠ -(m:ℂ))`,
  `ne_neg_nat_of_pos_re (hw : 0 < w.re) (m : ℕ) : w ≠ -(m:ℂ)`,
  `logDeriv_bound_of_three_halves_le_re (hχ : χ ≠ 1) (hv : 3/2 ≤ v.re)`:
  bound is `∑' n, Λ(n)/n^(3/2)`.
- `LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge1`,
  `LFunctionConvexityBound_of_ne_one (hχ : χ ≠ 1)` returning
  `∃ C A, 0 ≤ C ∧ 0 ≤ A ∧ ∀ z, -1 ≤ z.re → z.re ≤ 2 →
  ‖L χ z‖ ≤ C * ((N:ℝ) * (|z.im| + 2)) ^ A`.
- Primitivity of the inverse (LeftHalfPlane.lean:503–504 pattern):
  `rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]`.
- `Complex.div_ofReal_im (z : ℂ) (x : ℝ) : (z / x).im = z.im / x`
  and `Complex.div_ofReal_re` (Mathlib Basic/Complex/Basic.lean:769–770,
  both `@[simp]`).
- `Real.log_le_log (hx : 0 < x) (hxy : x ≤ y)`,
  `le_mul_of_one_le_right (ha : 0 ≤ a) (h : 1 ≤ b) : a ≤ a * b`.
- Nested abs `|x − |y||` does not parse — always write `|x − (|y|)|`.
- A doc comment `/-- … -/` must NOT precede `omit [NeZero N] in`;
  put `omit` first, then the doc comment, then the lemma.
- Lean does NOT fill an implicit binder with a positional argument:
  use named arguments `(w := u)`, `(s := …)`, `(t := …)` for implicit
  binders of a `∀`-inside-`∃` lemma.
- `lake build` prints a pre-existing manifest-out-of-date warning
  about Mathlib (harmless); `lake env lean` is not authoritative.
- `Real.pi_gt_three: 3 < π`, `Real.pi_lt_four`, `Real.pi_lt_d2`,
  `one_div_one_div: 1 / (1 / a) = a`,
  `sq_le_sq₀ (ha: 0 ≤ a) (hb: 0 ≤ b): a^2 ≤ b^2 ↔ a ≤ b`.
