# E-TRACE-EXP2 — exponent-2 smoothed bound for primitive χ ≠ 1 (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (assembly). Status: **assembly written; verification pending**.

## Target

`smoothed_explicit_bound_exp2_of_primitive` in
`ExplicitFormulaCore/Exp2Assembly.lean`: for primitive `χ ≠ 1`, GRH
implies `∃ C ≥ 0, ∀ x ≥ 1, ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
C * √x * (log (N·x))²` — the exact conclusion shape of
`smoothed_explicit_bound_exp2_of_corrected_gaps` (Multiplicity.lean).
This is the first end-to-end (E) payoff of the core. GRH-conditional:
GRH enters only as the explicit hypothesis `hGRH : GRHZerosOnLine`.

## Composition (all inputs read firsthand, HEAD `498ab8f`, branch `3core-2/residue-corrected`)

1. `hSum : zeroSumMultiplicityBoundGap χ` — from
   `zeroSumMultiplicityBoundGap_of_GRH χ hχ hGRH` (Multiplicity.lean,
   proved, exit 0, standard axioms per its `#print axioms`).
2. `hR : rectangleResidueIdentity χ` — from
   `rectangleResidueIdentity_of_poleData χ hdata` (RectanglePoles.lean:690),
   where `hdata x hx M hM T hT havoid :=
   perronPoleData_of_primitive hχ hprim hx hM hT havoid`
   (PoleData.lean:880). `perronPoleData χ x M T` is definitionally
   `(∀ ρ, |ρ.1.im| ≠ T) → ∃ g, …` (RectanglePoles.lean:128), and
   `perronPoleData_of_primitive` takes the avoidance hypothesis as an
   intro, so any `T` works — no quantitative sequence needed here.
   This matches the existing call pattern inside
   `rectangleResidueIdentity_of_poleData` itself (`hdata … havoid havoid`).
3. `hRes : smoothedExplicitResidueGapCorrected χ` — from
   `smoothedExplicitResidueGapCorrected_of_corrected_identities χ hprim hχ hGRH hR`
   (ResidueCorrected.lean:595).
4. Conclusion — `smoothed_explicit_bound_exp2_of_corrected_gaps χ hχ hRes hSum`
   (Multiplicity.lean).

No existing file touched. Only new files: `ExplicitFormulaCore/Exp2Assembly.lean`
+ this trace. No git commands run; no `lake update`.

## Verification — DONE Dec 9, ~15:32 CT

- `lake build ExplicitFormulaCore.Exp2Assembly` — **exit 0**
  ("Build completed successfully (3753 jobs)"), run from repo root with
  `export PATH="$HOME/.elan/bin:$PATH"`.
- `#print axioms smoothed_explicit_bound_exp2_of_primitive` (file line 44):
  **depends on axioms: [propext, Classical.choice, Quot.sound]** — standard
  axioms only, zero `sorryAx`.
- No `sorry` in the file. No existing file touched; no git commands run.

One fix during assembly: first draft passed the avoidance hypothesis
`havoid` into `perronPoleData_of_primitive`, which unfolded
`perronPoleData` to its `∃ g, …` body and mismatched the expected
`perronPoleData χ x M T` type. Fix: return
`perronPoleData_of_primitive hχ hprim hx hM hT` directly (its type IS
`perronPoleData χ x M T`); the avoidance argument of `hdata` is unused
(`_havoid`) — `rectangleResidueIdentity_of_poleData` applies the
`perronPoleData` term to the avoidance hypothesis itself.

## Log

- Dec 9, ~15:30 CT: trace written; assembly file written (single theorem,
  `exact` composition, no new proof work). Build run detached next.
- Dec 9, ~15:32 CT: **PROVED** — lake build exit 0 + standard axioms only.
  First end-to-end (E) payoff of the core: exponent-2 smoothed bound for
  primitive `χ ≠ 1` under GRH.
