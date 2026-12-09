# E-TRACE-3CORE3-ZASM — (Gζ) assembly + ζ corollaries (3CORE-3 coordinator, Dec 9, 2026)

Assembly of (Gζ) `zetaLogDerivLeftHalfPlaneBound` from the three proved
3CORE-3 pieces, plus the two GRH corollaries. Deliverable:
`ExplicitFormulaCore/ZetaLeftHalfPlaneAssembly.lean` (new file only) +
this trace. Branch `3core-3/zeta`. Toolchain: Lean v4.35.0-rc2, Mathlib
rev 0653561.

## 0. What was assembled

* `zetaLogDerivLeftHalfPlaneBound_of_goodHeight : zetaLogDerivLeftHalfPlaneBound`
  — UNCONDITIONAL. Constant `max C₁ C₂` (B1 vertical constant, B3
  good-height constant). Vertical clause: B1's bound weakened by
  `le_max_left`; nonvanishing: B1's clause verbatim; sequence: B2's
  `T` (`Tₙ ∈ [n+1, n+2]`, so `n ≤ Tₙ`); avoidance: B2's gap is
  strictly positive (`log (Tₙ+2) > 0` since `Tₙ ≥ 1`), so
  `|Tₙ − |Im ρ|| > 0` and `|Im ρ| ≠ Tₙ`; horizontal clause: B3's
  bound at height `Tₙ` (`-(Tₙ+1/2) ≤ σ` from `-(n+1/2) ≤ σ` and
  `Tₙ ≥ n`), weakened by `le_max_right`. Mirrors
  `logDerivHorizontalBound_of_goodHeightBound` (`HorizontalBound.lean`).
* `zetaResidueGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
  zetaResidueGapCorrected` — one-line application of
  `zetaResidueGapCorrected_of_identities` to (Rζ)
  (`zetaRectangleResidueIdentity_of_zetaPoleData`, B4) + (Gζ).
* `zetaSmoothedAssemblyGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
  zetaSmoothedAssemblyGapCorrected` — one-line application of
  `zetaSmoothedAssemblyGapCorrected_of_gaps` to the residue gap +
  `zetaZeroSumMultiplicityBoundGapCorrected_of_GRH` (already proved,
  `ZetaZeroSum.lean`).

## 1. Collision fixes (coordinator, at assembly time)

Parallel burners independently proved the same helper lemmas twice.
Both collisions surfaced only when the assembly file imported all four
burner files together (each file built clean standalone). Fixes are
mechanical renames/deletions only; no proof changed:

1. `zeta_logDeriv_bound_of_three_halves_le_re` — B1 (`ZetaLeftHalfPlane.lean`,
   `LFunction 1` form) and B3 (`ZetaGoodHeight.lean`, `riemannZeta` form).
   Renamed B3's copy to `riemannZeta_logDeriv_bound_of_three_halves_le_re`
   (def + single use + `#print axioms` line). Noted in `E-TRACE-3CORE3-ZGH.md`.
2. `divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves` — B2 and B3,
   TEXTUALLY IDENTICAL statements. Deleted B3's copy; `ZetaGoodHeight.lean`
   now imports `ZetaZeroAvoiding` and its single use site resolves to B2's
   lemma unchanged.
3. `zetaPoleRemoved_interval_zero_count_five_halves` — B2 (explicit
   constant per `t`) vs B3 (`∃ K` form). Renamed B3's copy to
   `zetaPoleRemoved_interval_zero_count_five_halves_exists` (def + 2 use
   sites + `#print axioms` line). Noted in `E-TRACE-3CORE3-ZGH.md`.

Lesson for future waves: when two burners are assigned overlapping
mirrors, pin the shared helper-lemma names and statements in the briefs
(or assign the shared helpers to exactly one burner).

## 2. Verification (coordinator, firsthand)

* `lake build ExplicitFormulaCore.ZetaGoodHeight` after fixes — exit 0
  (3752 jobs); `zetaLogDerivBoundAtGoodHeight` standard axioms only.
* `lake build ExplicitFormulaCore.ZetaLeftHalfPlaneAssembly` — exit 0
  (3762 jobs).
* Axiom probe (`/tmp/zprobe_asm.lean`, `lake env lean`, exit 0):
  `zetaLogDerivLeftHalfPlaneBound_of_goodHeight`,
  `zetaResidueGapCorrected_of_GRH`,
  `zetaSmoothedAssemblyGapCorrected_of_GRH` — all depend only on
  `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`.
* `grep -c sorry` on the assembly file = 0; no `sorry`/`admit`/`axiom`
  text. `Spec.lean` untouched.
* Root module `ExplicitFormulaCore.lean`: imports added for the five new
  files; full `lake build ExplicitFormulaCore` — see §3.

## 3. Root build

`lake build ExplicitFormulaCore` (coordinator, after wiring the imports)
— **exit 0**, "Build completed successfully (3766 jobs)". The three
assembly theorems print standard axioms only; no `sorry`/`admit`/`axiom`
text in any of the five new files. New declarations in this wave: 77
theorems/lemmas (B1: 10, B2: 8, B3: 24, B4: 32, assembly: 3) + 5 defs
(all in `ZetaPoleData.lean`).

## 4. What remains (next bottleneck, in leverage order)

1. **Imprimitive-χ extension** of the corrected (G) (Euler-factor terms)
   + the imprimitive `perronPoleData` analogue — together these close
   `Spec.smoothed_explicit_bound` for all χ ≠ 1. (Note: `perronPoleData`
   as stated is FALSE for imprimitive χ — Euler-factor zeros on the
   imaginary axis; the extension needs a corrected statement, same as
   the χ = 1 case needed here.)
2. **Truncated formula** (needs truncated Perron + multiplicity decision)
   and **Bach (3)/(4)** — the remaining 2 of the 4 `Spec.lean` sorries.
3. `Spec.lean` χ = 1 statement correction (Lean-proved false as stated)
   — a parent/Sven decision, not a proof task. Do NOT edit `Spec.lean`.
