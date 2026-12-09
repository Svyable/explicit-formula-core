# N5 trace — crude growth bound for `completedLFunction χ` in the strip (3CORE-2)

Burner 3CORE-2 / N5-finish (Dec 8, 2026). Mathlib rev `0653561`,
toolchain `leanprover/lean4:v4.35.0-rc2`. Scope doc:
`research/GROWTH-BOUND-SCOPE.md`. Nothing below is claimed proved
unless a Lean check with exit 0 is recorded.

## 0. What the previous N5 agent actually left (inventory, verified firsthand)

`ExplicitFormulaCore/CompletedGrowth.lean` (356 lines) as found:

| # | Lemma | Scope step | Status at handover |
|---|---|---|---|
| 1 | `exists_bound_atTop_of_isBigO_rpow_neg` | Step 1 (A∞) | Written; Lean check below: **no error reported** |
| 2 | `exists_bound_nhdsGT_zero_of_isBigO_rpow` | Step 1 (A0) | Written; **no error reported** |
| 3 | `mellin_norm_le_of_bounds` | Step 2 (generic Mellin bound) | Written; **no error reported** |
| 4 | `norm_indicator_le` | helper | Written; **no error reported** |
| 5 | `bddAbove_norm_image_of_continuousOn_Ioi` | helper | Written; **no error reported** |
| 6 | `bddAbove_fmodif_norm_image` | Step 1 input (even) | Written; **2 ERRORS** (lines 272–273, see §1) |
| 7 | `completedHurwitzZetaEven₀_norm_le_of_mem_strip` | Step 3 (even) | Written; **no error reported** (but depends on #6) |
| 8 | `completedHurwitzZetaOdd_norm_le_of_mem_strip` | Step 3 (odd) | Written; **no error reported** |

**MISSING at handover** (the gap to `circle_bound`'s PL hypothesis):

* Step 4 `completedLFunction_norm_le_of_mem_strip` — the constant bound
  on `‖completedLFunction χ z‖` itself for `-1 ≤ Re z ≤ 2`. **Not present.**
* Step 5 `completedLFunction_isBigO_strip` — the `IsBigO` form
  `PhragmenLindelof.vertical_strip` consumes. **Not present.**
* No `variable {N : ℕ} [NeZero N]` line in the file (needed by Steps 4–5).
* `research/N5-TRACE.md` did not exist (this file creates it).

`grep sorry|admit|axiom` on the file as found: **no matches**.

## 1. First Lean check of the file as found

Command (from the core dir, `export PATH="$HOME/.elan/bin:$PATH"`):
`lake env lean ExplicitFormulaCore/CompletedGrowth.lean`

* Ran detached; completed in ~5.4 min (322 s, cell load-starved).
* Exit code **1**. Only output besides the benign manifest warning:
  two errors, both in `bddAbove_fmodif_norm_image` (`hcont2`):

```
ExplicitFormulaCore/CompletedGrowth.lean:272:6: error: Type mismatch
  ContinuousOn.comp (Continuous.continuousOn Complex.continuous_ofReal) hrpow
    (Set.mapsTo_univ (fun t => t ^ (-(1 / 2))) (Set.Ioi 0))
has type
  ContinuousOn (Complex.ofReal ∘ fun t => t ^ (-(1 / 2))) (Set.Ioi 0)
but is expected to have type
  ContinuousOn (fun t => t ^ (-(1 / 2))) (Set.Ioi 0)
ExplicitFormulaCore/CompletedGrowth.lean:273:21: error: Application type mismatch: The argument
  ContinuousOn.smul (ContinuousOn.mul continuousOn_const hof) continuousOn_const
has type
  ContinuousOn (((fun x => ?m.220) * fun t => t ^ (-(1 / 2))) • fun x => ?m.246) (Set.Ioi 0)
but is expected to have type
  ContinuousOn (fun t => ((hurwitzEvenFEPair a).ε * ↑(t ^ (-(hurwitzEvenFEPair a).k))) • (hurwitzEvenFEPair a).g₀)
    (Set.Ioi 0)
```

Diagnosis: the `↑` in `hof`'s type ascription
`fun t : ℝ => ↑((t : ℝ) ^ (-(1 / 2 : ℝ)))` has an ambiguous coercion
target; the elaborator pinned it to ℝ → ℝ (no coercion), so `hof`
came out ℝ-valued and the `.mul`/`.smul` chain at line 273 then
failed to unify (unresolved metavariables `?m.220`, `?m.246`).
Everything else in the file — Steps 1, 2, 3 (both Hurwitz bounds)
— elaborated with **no errors**. The two Step-3 lemmas therefore
depend only on this one fix.

Fix (§2): pin the coercion target explicitly in `hof`:
`fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)`.

## 2. Fixes + additions (N5-finish)

* `hof` coercion-target fix (see §1).
* Added `variable {N : ℕ} [NeZero N]` after `namespace ExplicitFormulaCore`.
* Added Step 4 `completedLFunction_norm_le_of_mem_strip`:
  `completedLFunction χ s = completedLFunction₀ χ s` via
  `ZMod.completedLFunction_eq` + `χ.map_zero'` (needs `N ≠ 1` from
  `hχ ∘ DirichletCharacter.level_one' χ`) + `χ.sum_eq_zero_of_ne_one`;
  `‖(N:ℂ)^(-s)‖ ≤ (N:ℝ)` via `Complex.norm_cpow_eq_rpow_re_of_pos`
  (after `← Complex.ofReal_natCast`) and
  `Real.rpow_le_rpow_of_exponent_le`; per-`j` constants chosen from
  Step 3 with `choose`; finite sums bounded with `norm_sum_le` and
  `DirichletCharacter.norm_le_one`.
* Added Step 5 `completedLFunction_isBigO_strip`: `c = 1`, `B = 1`
  (`1 < π/3` from `Real.pi_gt_three`), via `Asymptotics.isBigO_iff`
  + `Filter.eventually_inf_principal` + the Step-4 constant bound
  (`K ≤ max K 0 * exp (exp |z.im|)`, `exp (exp _) ≥ 1`).

Mathlib names re-verified firsthand in the core dir's
`.lake/packages/mathlib` checkout before writing Steps 4–5:
`ZMod.completedLFunction_eq` (`ZMod.lean:346`),
`DirichletCharacter.completedLFunction` def (`DirichletContinuation.lean:224`),
`DirichletCharacter.level_one'` (`DirichletCharacter/Basic.lean:206`,
`(hn : n = 1) : χ = 1`),
`DirichletCharacter.map_zero'` (`Basic.lean:217`),
`MulChar.sum_eq_zero_of_ne_one` (`MulChar/Basic.lean:608`),
`DirichletCharacter.norm_le_one` (`DirichletCharacter/Bounds.lean:37`),
`ZMod.toAddCircle : ZMod N →+ UnitAddCircle`
(`Topology/Instances/AddCircle/Real.lean:61`),
`PhragmenLindelof.vertical_strip` (`PhragmenLindelof.lean:275`,
`expR` is local notation for `Real.exp`, line 52),
`Filter.eventually_inf_principal` (`Order/Filter/Basic.lean:757`),
`Real.pi_gt_three` (`Analysis/Real/Pi/Bounds.lean:151`).

## 3. Lean checks (N5-finish)

All run from the core dir with `export PATH="$HOME/.elan/bin:$PATH"`,
`lake env lean ExplicitFormulaCore/CompletedGrowth.lean`.

* **Check 1 — file as found** (see §1): exit 1, 2 errors only, both in
  `bddAbove_fmodif_norm_image` lines 272–273 (ambiguous `↑` in `hof`).
  Steps 1, 2, 3 elaborated with no errors. (~5.4 min, cell load-starved.)
* **Check 2 — after `hof` fix + Steps 4–5 added**: exit 1, 3 errors only,
  all in the new Step 4/5 code:
  `hKeven j` / `hKodd j` passed a `ZMod N` argument where `UnitAddCircle`
  was expected (2×, in `hsum0`/`hsum1` and in the `Finset.sum_le_sum`
  steps — the `choose`d constants are indexed by `a = toAddCircle j`);
  `Real.pi_gt_three` unknown — `Mathlib.Analysis.Real.Pi.Bounds` was not
  transitively imported. Fixes: `hKeven (ZMod.toAddCircle j)` /
  `hKodd (ZMod.toAddCircle j)` at all four sites; added
  `import Mathlib.Analysis.Real.Pi.Bounds`. (~9 s; oleans cached.)
* **Check 3 — after the three fixes**: **exit 0**, only the benign
  manifest warning (`manifest out of date: git revision of dependency
  'mathlib' changed`). No errors, no warnings. (~9 s.)
* **Check 4 — `#print axioms`** (temporarily appended, then removed):
  exit 0, output:
  ```
  'ExplicitFormulaCore.completedLFunction_norm_le_of_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.completedLFunction_isBigO_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.completedHurwitzZetaEven₀_norm_le_of_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.completedHurwitzZetaOdd_norm_le_of_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Standard axioms only. The `#print` lines were removed afterwards.
* **Check 5 — final as-shipped file** (after `#print` removal + header
  status update): **exit 0**, only the benign manifest warning.
* `grep -n "sorry|admit|axiom"` on the final file: **no matches**.

## 4. Final inventory (all proved, Lean exit 0, standard axioms)

| # | Lemma | Scope step | Status |
|---|---|---|---|
| 1 | `exists_bound_atTop_of_isBigO_rpow_neg` | Step 1 (A∞) | **proved** |
| 2 | `exists_bound_nhdsGT_zero_of_isBigO_rpow` | Step 1 (A0) | **proved** |
| 3 | `mellin_norm_le_of_bounds` | Step 2 (generic Mellin bound) | **proved** |
| 4 | `norm_indicator_le` | helper | **proved** |
| 5 | `bddAbove_norm_image_of_continuousOn_Ioi` | helper | **proved** |
| 6 | `bddAbove_fmodif_norm_image` | Step 1 input (even) | **proved** (after `hof` fix) |
| 7 | `completedHurwitzZetaEven₀_norm_le_of_mem_strip` | Step 3 (even) | **proved** |
| 8 | `completedHurwitzZetaOdd_norm_le_of_mem_strip` | Step 3 (odd) | **proved** |
| 9 | `completedLFunction_norm_le_of_mem_strip` | Step 4 (final constant bound) | **proved** (added by N5-finish) |
| 10 | `completedLFunction_isBigO_strip` | Step 5 (PL-consumable `IsBigO`) | **proved** (added by N5-finish) |

The constant bound is the strong form the scope doc predicted:
`‖completedLFunction χ z‖ ≤ K` for `-1 ≤ Re z ≤ 2`, `K` depending on
`χ` (via the finite sum over `ZMod N` of the per-`a` Hurwitz constants).
No polynomial form was needed; no step resisted.

## 5. What remains for `circle_bound` (next bottleneck)

The PL growth input is now in hand (`completedLFunction_isBigO_strip`,
`c = 1 < π/3`, `B = 1`). What `circle_bound` still needs, all inside
`ZeroCounting.lean` (untouched by this burner):

1. Apply `PhragmenLindelof.vertical_strip` with `a = -1`, `b = 2`,
   `C = N²·π²/3`, using the boundary bounds already written there
   (`completedLFunction_norm_le_on_re_two`,
   `completedLFunction_norm_le_on_re_neg_one`) and
   `differentiable_completedLFunction` for `DiffContOnCl`, to get
   `‖completed χ z‖ ≤ N²·π²/3` throughout the strip.
2. FE reflection for the part of the circle with `Re z < -1`
   (reflect to `Re (1-z) > 2`, `Re s = 2` bound + conductor factor
   `N^{1/2 - Re z}`, contributing `O(T log N)`).
3. Assembly to the stated `exp (K * T * log (N*T))` form (`K = 3`
   per the audit's numerology).

Notes for the `circle_bound` burner: the Step-5 `IsBigO` is stated
with the filter `comap (fun z => |z.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1) 2)`
and RHS `fun z => Real.exp (B * Real.exp (c * |z.im|))`, matching
`vertical_strip`'s `comap (_root_.abs ∘ im)` / `expR` form up to
defeq (`expR` is local notation for `Real.exp` in
`PhragmenLindelof.lean`); `exact`/`apply` should unify them, but if
it balks, restate Step 5 with `(_root_.abs ∘ Complex.im)` literally.

Files changed by this burner (uncommitted, as instructed):
`ExplicitFormulaCore/CompletedGrowth.lean` (was untracked; fixed + Steps
4–5 added, 476 lines) and `research/N5-TRACE.md` (created, this file).
`Spec.lean`, `ZeroCounting.lean`, `Basic.lean`, `Chebyshev.lean`,
`Continuity.lean` untouched.
