# E-trace 2MUL (3CORE-2, multiplicity-weighted zero sum) — Dec 9, 2026

Burner log for the multiplicity burner. Parent brief: prove the two
exponent-2 gaps in `SmoothedBound.lean` — `zeroSumMultiplicityBoundGap`
and `smoothedExplicitResidueGap` — in a NEW file
`ExplicitFormulaCore/Multiplicity.lean` (the parallel burner uses
`E-TRACE.md`'s sibling file; this is `research/E-TRACE-2MUL.md`).
Repo: `Svyable/explicit-formula-core`, branch
`3core-2/smoothed-exp3`, head `dc2700f` at start. Toolchain
leanprover/lean4:v4.35.0-rc2, Mathlib rev 0653561.
**No commit/push** (coordinator handles wiring and commit).

## 0. Verdicts

1. **`zeroSumMultiplicityBoundGap χ` — PROVED (under GRH, `χ ≠ 1`).**
   `zeroSumMultiplicityBoundGap_of_GRH` in `Multiplicity.lean`, exit 0,
   standard axioms only. The multiplicity bound
   `m_ρ ≤ K·log (N(|γ|+2))` is proved as `zeroMultiplicity_bound`,
   and the dyadic summation is a general-level replay of
   `ZeroSum.zeroSum_tsum_bound_aux` with the weights inserted.
2. **`smoothedExplicitResidueGap χ` — FALSE as stated for even `χ ≠ 1`
   (mathematical falsity, §3).** The `O(1)` error is wrong: for even
   `χ`, `L(s, χ)` has a trivial zero at `s = 0`, the Perron integrand
   has a double pole there with residue `log x - 1 + a₀`, and
   `‖ψ_smooth + ∑_ρ‖ = log x + O(1)`, unbounded. The corrected form
   (error `O(log Nx)`) is stated exactly as the unproved `Prop` def
   `smoothedExplicitResidueGapCorrected`, and the combination theorem
   `smoothed_explicit_bound_exp2_of_corrected_gaps` (proved) shows the
   corrected gap + the sum bound imply the Spec exponent-2 statement
   for `χ ≠ 1`. So exponent 2 now needs ONLY the corrected residue
   identity.
3. **No `SmoothedBound.lean` / `Spec.lean` statement was changed.**
   The original (false) def is left untouched; the correction lives
   as a new def in `Multiplicity.lean` (the brief allows editing only
   the defs' doc comments in `SmoothedBound.lean`; nothing there
   needed editing).

## 1. Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/Multiplicity.lean` → **exit 0**
  (~37 s). Only output: the benign manifest warning
  (`manifest out of date: git revision of dependency 'mathlib' changed`).
  No errors, no warnings.
* `lake build ExplicitFormulaCore.Multiplicity` → **exit 0** (see §7).
* `#print axioms` (verbatim):
  ```
  'ExplicitFormulaCore.LZeroMultiplicity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroMultiplicity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroMultTerm_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroSumMultiplicityBoundGap_of_GRH' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_corrected_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
* Zero `sorry`/`admit`/`axiom` in `Multiplicity.lean` (grep, §7).
  GRH enters only as the explicit hypotheses `hχ : χ ≠ 1` and
  `hGRH : GRHZerosOnLine` of `zeroSumMultiplicityBoundGap_of_GRH`;
  nothing is claimed ZFC-unconditional.

## 2. What IS proved (all exit 0, standard axioms)

In `ExplicitFormulaCore/Multiplicity.lean` (new file, ~1000 lines):

* `LZeroMultiplicity_nonneg` — `0 ≤ LZeroMultiplicity χ ρ` for
  `χ ≠ 1` (divisor of the analytic `LFunction χ` on `Set.univ`,
  via `divisor_nonneg_of_analyticOnNhd`).
* `LZeroMultiplicity_eq_divisor_ball` — the divisor at `ρ` is the
  same on `Set.univ` and on any closed ball containing `ρ` (both are
  `(meromorphicOrderAt …).untop₀`, via
  `MeromorphicOn.AnalyticOnNhd.divisor_apply`).
* `divisor_single_le_finsum` — one divisor term is at most the whole
  finsum on a closed ball (all terms nonnegative; finsum rewritten
  as a Finset sum over the finite support, `Finset.single_le_sum`).
  Note the `ρ ∈ ball` hypothesis turned out to be unnecessary and
  was dropped (the divisor is `0` off the ball, and the finsum is
  nonnegative), which also silenced a linter warning.
* `zeroMultiplicity_bound` — the multiplicity bound (1):
  ```lean
  ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ ∈ LZeros χ →
    (LZeroMultiplicity χ ρ : ℝ) ≤ K * Real.log ((N : ℝ) * (|ρ.im| + 2))
  ```
  with `K = (log (4(2+C)) + A·log (5/2) + A) / log (5/4)` where
  `C, A` are the proved convexity constants
  (`LFunctionConvexityBound_of_ne_one`). Route: `ρ` lies in the
  closed ball of radius `2` about `2 + iγ` (`‖ρ - (2+iγ)‖ = 2 - Re ρ
  ≤ 2`), so `m_ρ` is at most the divisor sum on that ball, which is
  bounded by `divisor_sum_le_of_sup_bound` + the convexity sup bound
  on the sphere of radius `5/2` + the `log (4M)` chain. This replays
  the proof of `interval_zero_count_of_convexity` with the
  `t`-independent `K` made explicit — that theorem's `K` is stated
  per-`t` (`∃ K` inside `{t : ℝ}`), so it cannot be reused for a
  uniform bound over all `ρ`; the replay was necessary.
* Dyadic machinery at **general level** (the `ZeroSum.lean` blocks
  are prime-level only, `[Fact p.Prime]`):
  `zeroBlockIdxGen` / `zeroBlockGen` + `zeroBlockIdxGen_im_lt_two` /
  `zeroBlockIdxGen_im_bounds` / `zeroBlockGen_im_lt` (copies of the
  `ZeroSum` proofs), `zeroBlockGen_finite` (via
  `Spec.zeros_finite_of_isCompact` on `closedBall 0 (1 + 2^(k+1))`),
  `zeroBlockGen_card_le` (via the general (N) bound
  `Spec.zeroCount_bound` + `zerosUpTo`, no primitive-character
  bridging needed), `zeroTerm_norm_gen` / `zeroTerm_norm_le_gen`
  (general-level copies of the `ZeroSum` per-term norms, using
  `GRHZerosOnLine` as a `∀`-statement by type ascription),
  `zeroMultTerm_norm` / `zeroMultTerm_norm_le` (norm of the
  multiplicity-weighted summand; `‖((m : ℤ) : ℂ)‖ = (m : ℝ)` for
  `m ≥ 0` via the `((m : ℤ) : ℂ) = (((m : ℝ)) : ℂ)` cast + 
  `Complex.norm_real` + `Real.norm_eq_abs`).
* `zeroSumMultiplicityBoundGap_of_GRH` — the main theorem:
  ```lean
  theorem zeroSumMultiplicityBoundGap_of_GRH (χ : DirichletCharacter ℂ N)
      (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) : zeroSumMultiplicityBoundGap χ
  ```
  Constant `C = 56·CN·KM + (2·S₀)/(log 2)²`, where `CN` is the (N)
  constant, `KM` the multiplicity constant, `S₀` the finite low-block
  sum `∑_{block 0} m_ρ/(‖ρ‖·‖ρ+1‖)`. Block `k ≥ 1` contributes
  `√x·CN·KM·2·(Lx+(k+1)a)(Lx+(k+2)a)·(1/2)^k` with
  `Lx = log (Nx)`, `a = log 2` (count `≤ CN·2^(k+1)·(Lx+(k+1)a)`,
  multiplicity `≤ KM·(Lx+(k+2)a)`, per-term `≤ √x/4^k`); the
  majorant's tsum uses `∑ (1/2)^k = 2`, `∑ k(1/2)^k = 2`
  (`tsum_coe_mul_geometric_of_norm_lt_one`), `∑ k²(1/2)^k = 6`
  (`tsum_sq_mul_geometric_of_norm_lt_one`), giving
  `√x·(2S₀ + CN·KM·(4Lx²+20Lx·a+32a²))`, absorbed into
  `C·√x·Lx²` since `a ≤ Lx` (so `Lx·a ≤ Lx²`, `a² ≤ Lx²`) and
  `2S₀ ≤ (2S₀/a²)·Lx²`.
* `smoothedExplicitResidueGapCorrected` (def, NOT proved) + 
  `smoothed_explicit_bound_exp2_of_corrected_gaps` (proved) — see §0
  and §6.

## 3. The residue gap is FALSE as stated for even χ (sanity check)

### 3.1 The computation

`L(s, χ)` for nonprincipal even `χ` has a **trivial zero at `s = 0`**:
the trivial zeros are at `s = -2n` (`n ≥ 0`, so `0, -2, -4, …`) if
`χ(-1) = 1`, and at `s = -(2n+1)` (`-1, -3, …`) if `χ(-1) = -1`
(standard; e.g. Davenport Ch. 10 / Iwaniec–Kowalski §5.2). In
particular `L(0, χ) = 0` for even `χ ≠ 1` (also visible from
`L(0, χ) = -B_{1,χ}` with `B_{1,χ} = (1/q)∑ a·χ(a) = 0` by the
`a ↔ q-a` pairing for even `χ`), and `L(0, χ) ≠ 0` for odd `χ`.

Near `s = 0`, for even `χ`, `(L'/L)(s) = 1/s + a₀ + O(s)` with `a₀`
finite (simple zero), while the smoothed kernel is
`x^s/(s(s+1)) = 1/s + (log x - 1) + O(s)` (since
`x^s = 1 + s·log x + …` and `1/(s+1) = 1 - s + …`). Hence the
Perron integrand `-(L'/L)(s)·x^s/(s(s+1))` has a **double pole** at
`s = 0` with residue `-(log x - 1 + a₀)`. Shifting the Perron contour
left, the `s = 0` residue contributes `∓(log x - 1 + a₀)` to
`ψ_smooth(x, χ)`, so
```
‖chebPsiSmooth χ x + ∑' ρ, zeroSumMultTerm χ x ρ‖ = log x + O(1)
```
for even `χ ≠ 1` — unbounded as `x → ∞`, contradicting the claimed
uniform bound `≤ C`. For odd `χ` the `O(1)` form is correct:
`(L'/L)` is analytic at `0` (residue `-(L'/L)(0)`, constant), the
trivial zero at `s = -1` gives a double-pole residue `O((log x)/x)`,
and the other trivial zeros give `O(x^{-2})` or smaller.

### 3.2 Status of the falsity claim

The falsity is established at the **mathematical** level (the
computation above + the standard trivial-zero classification). A
Lean proof of `¬ smoothedExplicitResidueGap χ` for an even `χ`
would need the lower bound `‖ψ_smooth + ∑_ρ‖ ≥ log x - O(1)`,
which needs the corrected residue identity itself — so the formal
refutation is out of reach this session and is NOT claimed in Lean.
What is delivered instead, as a first-class correction: the exact
corrected def `smoothedExplicitResidueGapCorrected` (error
`C·log (Nx)`, which absorbs the `log x` term for even `χ` and the
`O(1)` terms for odd `χ`, since `log (Nx) ≥ log 2` and
`log x ≤ log (Nx)`), plus the proved combination theorem showing
the correction is sufficient for exponent 2. No def in
`SmoothedBound.lean` was edited.

## 4. Route notes (for the next burner)

* The multiplicity bound is the only genuinely new analytic input;
  everything else is dyadic bookkeeping copied from `ZeroSum.lean`
  at general level. The general-level (N) bound
  `Spec.zeroCount_bound` made the card bound *simpler* than the
  prime-level one (no primitive-character bridging).
* `tsum_sq_mul_geometric_of_norm_lt_one` exists in this Mathlib rev
  (`∑' n, n^2 * r^n = r(1+r)/(1-r)^3`), so the `k²` tsum needs no
  polynomial-vs-exponential comparison lemma.
* `summable_partition` + `Set.sigmaEquiv` + `Summable.tsum_sigma`
  replay exactly as in `ZeroSum.lean`; the `rfl` step in the fibre
  identification (`hfib`) works for `zeroSumMultTerm` too.

## 5. Errors and fixes

Chronological; each fix re-checked with
`lake env lean ExplicitFormulaCore/Multiplicity.lean` (one job at a
time, detached, never concurrent; ~12–37 s per check).

1. `hA.divisor_apply` — `AnalyticOnNhd` is a def (`∀ x ∈ U, …`), so
   dot notation resolves to `Function.divisor_apply` (nonexistent):
   ```
   error(lean.invalidField): Invalid field `divisor_apply`: The environment
   does not contain `Function.divisor_apply`
   ```
   Fix: full name `MeromorphicOn.AnalyticOnNhd.divisor_apply hA …`
   (as in `ZeroCounting.lean`).
2. `finsum_eq_sum_of_support_subset` takes the hypothesis as a
   **subset** (`Function.support f ⊆ ↑s`), not `∀ x ∉ s, f x = 0`:
   after `rw`, the goal is `support ⊆ ↑toFinset`, so `intro x hx`
   gives `hx : x ∈ support` and the proof is
   `(Set.Finite.mem_toFinset hfin).mpr hx`. My first attempt
   (`by_contra hne; exact hx (… (Function.mem_support.mpr hne))`)
   failed with `hne` having type `x ∉ ↑hfin.toFinset`.
3. `Finset.single_le_sum` takes `∀ i ∈ s, 0 ≤ f i` (two binders);
   my lambda `(fun u hu _ => …)` had a spurious third binder.
   Fix: `(fun u hu => by exact_mod_cast hnn u hu)`.
4. `ext` finds no extensionality theorem for `ℂ` in this rev.
   Fix: `rw [Complex.ext_iff]; constructor <;> simp [htdef]`.
5. `hρ.2.2.1` / `hρ.2.2.2` are wrong for `hρ : ρ ∈ LZeros χ`
   (a plain `And`, not a subtype membership): the components are
   `hρ.2.1 : 0 < ρ.re` and `hρ.2.2 : ρ.re < 1`. Error:
   ```
   error: Invalid projection: … The expression hρ.right.right has type
   `Real.lt✝ ρ.re 1` which is not a one-constructor inductive type.
   ```
6. `Complex.norm_real : ‖(r : ℂ)‖ = ‖r‖` (real norm, not `|r|`).
   Fix: `rw [hdiff, Complex.norm_real, Real.norm_eq_abs]` before
   `rw [h2]`.
7. `zeroMultiplicity_bound` takes `χ` **implicitly**:
   `obtain ⟨KM, hKM, hmult⟩ := zeroMultiplicity_bound hχ`
   (not `zeroMultiplicity_bound χ hχ`).
8. In `zeroMultTerm_norm`, the term is
   `‖↑m * ↑x ^ ↑ρ / (↑ρ * (↑ρ + 1))‖` — top-level division, so
   `norm_mul` fails (`Did not find ‖?a * ?b‖`). Fix:
   `rw [mul_div_assoc, norm_mul, zeroTerm_norm_gen …, hnorm]`.
   Also `abs_of_nonneg hm` with `hm : 0 ≤ (m : ℤ)` does not match
   `|↑m|` (real abs); fix with an explicit real cast
   `hmR : (0 : ℝ) ≤ (m : ℝ)`.
9. `add_le_add_right` vs `add_le_add_left` are **swapped** relative
   to the usual naming in this Mathlib rev: `add_le_add_right hlogN`
   has type `?m + Real.log ↑N ≤ ?m + Real.log (↑N * x)` (adds on the
   left). For `log ↑N + c ≤ log (↑N * x) + c` use
   `add_le_add_left hlogN _`. (Two sites: `hcard`, `hlogγ`.)
10. `le_trans h1' hlogγ` mismatches: `h1'` ends at
    `KM * Real.log (…)` while `hlogγ` starts at `Real.log (…)`:
    fix `le_trans h1' (mul_le_mul_of_nonneg_left hlogγ hKM)`.
11. `hg0` bullet misalignment: `apply mul_nonneg` on
    `0 ≤ √x*CN*KM*2` gives goals `0 ≤ √x*CN*KM` and `0 ≤ 2`; the
    log-factor proof belongs to the *outer* second goal. Restructured
    to split the `√x*CN*KM*2` factor first, then the log factors.
12. `le_add_of_nonneg_right` in this rev is
    `(hb : 0 ≤ b) : a ≤ a + b` (one argument), not
    `(h : a ≤ b) → (h' : 0 ≤ c) → a ≤ b + c`:
    ```
    error: Function expected at le_add_of_nonneg_right le_rfl
    ```
    Fix: `apply le_add_of_nonneg_right; simpa using hg0 0`.
13. The `∑'` body trap (E-TRACE §4): `∑' k, A + B` parses as
    `(∑' k, A) + B`. In `hform`'s calc the first line needed the body
    parenthesised: `(∑' k : ℕ, (A * (1/2)^k + B * (k * (1/2)^k) +
    C * (k^2 * (1/2)^k)))`, else `k` is unbound in `B, C`
    (`error(lean.unknownIdentifier): Unknown identifier 'k'`).
14. `field_simp` in `hS` closed the goal, so a trailing `ring`
    errored `No goals to be solved`. Fix: drop `ring` (contrast
    `ZeroSum`'s `field_simp; ring`, which needed the `ring` there).
15. Linter: `Nat.cast_one` unused in `hlog2`'s
    `simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]`
    (for `↑(k+2)` only `cast_add` + `cast_ofNat` are needed).
    Fix: drop `Nat.cast_one` there (`hlog1` still needs it for
    `↑(k+1)`).

## 6. What remains

Exactly one piece: the corrected residue identity
`smoothedExplicitResidueGapCorrected χ` (unproved `Prop` def in
`Multiplicity.lean`). Its proof needs the contour shift of the
smoothed Perron integral (proved `smoothedPerron` at `Re s = 2`) to
`Re s → -∞`, collecting:

* the nontrivial-zero residues (multiplicity-weighted — the zero sum
  in the def; summability is already proved by
  `zeroSumMultiplicityBoundGap_of_GRH`);
* the `s = 0` residue: `-(L'/L)(0)` (constant) for odd `χ`, and the
  double-pole residue `-(log x - 1 + a₀)` for even `χ` — this is the
  term that makes the original `O(1)` def false and the `O(log Nx)`
  correction necessary;
* the trivial-zero residues (`O((log x)/x)` at `s = -1` for odd `χ`,
  `O(x^{-2k})` elsewhere — all bounded);
* vanishing of the far-left vertical integral as the left edge
  `→ -∞` (needs `(L'/L)` growth bounds on the left half-plane, from
  the functional equation + the proved digamma bound — the
  `LogDeriv` machinery for the right half-plane does not cover it).

Once that identity is proved, exponent 2 for `χ ≠ 1` follows from
`smoothed_explicit_bound_exp2_of_corrected_gaps` +
`zeroSumMultiplicityBoundGap_of_GRH` (both proved here). The `χ = 1`
case is untouched (separate gaps in `SmoothedBound.lean`).

## 7. Files

* `ExplicitFormulaCore/Multiplicity.lean` — the only code file
  changed (NEW, uncommitted). `SmoothedBound.lean`, `Spec.lean`,
  the root module, workflows, `formalization.yaml`,
  `comparator.json`, and every other proved file are untouched.
* `research/E-TRACE-2MUL.md` — this file.
* No scratch files were created in the repo. Logs in
  `/tmp/mstage1.log`, `/tmp/mstage1b.log`, `/tmp/mstage2.log`,
  `/tmp/mstage2b.log`, `/tmp/mstage3.log`, `/tmp/mstage3b.log`,
  `/tmp/mstage3c.log`, `/tmp/mstage3d.log`, `/tmp/mfinal.log`
  (ephemeral).
