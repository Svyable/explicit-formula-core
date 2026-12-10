# E-TRACE-3CORE4-SPEC — `explicitFormula_truncated` multiplicity-weighted (3CORE-4 burner B3, Dec 9, 2026)

Burner B3 (Spec.lean multiplicities fix). Status: **statement correction
done; `lake build ExplicitFormulaCore` exit 0; sorry count unchanged (4)**.
SVEN-AUTHORIZED — this change overrides the standing no-edit rule for
`Spec.lean` for THIS change only. PR only, no merge (merge is the
coordinator's/parent's tap).

## Target

`explicitFormula_truncated` in `ExplicitFormulaCore/Spec.lean` summed
DISTINCT zeros:

```
+ ∑ ρ ∈ zerosUpTo χ T, (x : ℂ) ^ ρ / ρ
```

The residue theorem weights each zero by its multiplicity, so the
statement is corrected to count zeros WITH multiplicities.

## Import-cycle check (done first)

`Spec.lean` imports `Basic`, `ZeroCounting`, `ZetaZeroCounting`,
`ZeroSum` — NOT `SmoothedBound`. But `SmoothedBound.lean:4` imports
`Spec.lean` (the file's own header note calls this the one exception
to the "lanes never import Spec" convention). So `Spec.lean` importing
`SmoothedBound` would create a cycle. Decision taken: **move the
`LZeroMultiplicity` definition itself to `Basic.lean`** (bottom of the
library, no cycle risk), same def text, same name, same namespace
`ExplicitFormulaCore`, same `variable {N : ℕ} [NeZero N]` context.
This follows the repo's existing precedent (Dec 9 moves of `LZeros`,
`GRHNonvanishing`, `GRHZerosOnLine` from `Spec.lean` to `Basic.lean`
for the same reason).

## Changes (3 files)

1. `ExplicitFormulaCore/Basic.lean`
   - Added import `Mathlib.Analysis.Meromorphic.Divisor` (home of
     `MeromorphicOn.divisor`).
   - Added `LZeroMultiplicity` (moved verbatim from
     `SmoothedBound.lean`), with a move note in its docstring.
2. `ExplicitFormulaCore/SmoothedBound.lean`
   - Removed the `LZeroMultiplicity` def + docstring; left a plain
     `/- ... -/` comment pointing at `Basic.lean`. (First attempt used
     a `/--` doc comment with no following declaration — Lean rejects
     that: `unexpected token '/--'; expected 'lemma'` at 115:60.
     Fixed to a plain block comment; no other change.)
   - `zeroSumMultTerm` and everything else untouched; it resolves
     `LZeroMultiplicity` via `Basic` transitively.
3. `ExplicitFormulaCore/Spec.lean` — ONLY `explicitFormula_truncated`
   touched. No other Spec.lean statement changed; in particular the
   χ = 1 statements (`bach_lemma1_part3` area) are untouched, no
   hypothesis changed, error term unchanged. The theorem stays
   sorry-marked (statement correction only, not a proof).

## Exact new statement text

```lean
/-- (E) Truncated explicit formula (LLS Lemma 2.1 shape). Under GRH, the
unsmoothed sum equals the main term minus the zero sum truncated at
height `T`, with an explicit error term. The error's `x·log²/T` piece is
the tail of the zero sum; the `log` piece is the archimedean terms.
The zero sum is multiplicity-weighted: each zero `ρ` contributes
`(LZeroMultiplicity χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ`, counting `ρ` with
its order of vanishing as a zero of `L(s, χ)` (the residue theorem's
weighting), not once per distinct zero. These multiplicities are
unchanged in the open critical strip when passing to the inducing
primitive character, so this form is compatible with the imprimitive
extension (Sven, Dec 9, 2026).
TARGET — needs (P) + (N) + (Z). -/
theorem explicitFormula_truncated (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ T : ℝ, 1 ≤ x → 1 ≤ T →
      ‖chebPsi χ x - mainTerm χ x
        + ∑ ρ ∈ zerosUpTo χ T, (LZeroMultiplicity χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * (x * (Real.log (N * x)) ^ 2 / T + Real.log (N * x)) := by
  sorry
```

## Gate evidence

- `lake build ExplicitFormulaCore` (Lean rc2, Mathlib rev 0653561,
  toolchain `leanprover--lean4---v4.35.0-rc2`): **exit 0**,
  `✔ [3765/3766] Built ExplicitFormulaCore`, `Build completed
  successfully (3766 jobs)`. First full build after the edit failed
  only on the `/--`-without-declaration parse error above; fixed and
  rebuilt green.
- Sorry count in `Spec.lean`: **unchanged, still 4** —
  `grep -n "^  sorry$" ExplicitFormulaCore/Spec.lean` returns lines
  180, 191, 199, 210 (`explicitFormula_truncated`,
  `smoothed_explicit_bound`, `bach_lemma1_part3/4`). Build warnings
  confirm exactly 4 `declaration uses 'sorry'` warnings in Spec.lean.
- Axioms: no new axioms. The statement change adds none (it is still
  sorry-marked, so it still depends on `sorryAx` exactly as before);
  all `#print axioms` lines in the build output list only the standard
  `[propext, Classical.choice, Quot.sound]`. Single definition site
  for `LZeroMultiplicity` verified: only `Basic.lean:112`.
- Uses of `LZeroMultiplicity` elsewhere (`Multiplicity.lean`,
  `TrivialZeros.lean`, `ZetaZeroSum.lean`, `ZetaPoleData.lean` —
  including `unfold LZeroMultiplicity` proofs) all still resolve: the
  full-library build passing covers them.

## Branch / commit

Branch `3core-4/imprimitive` (base `ab3f8e5`, main at branch creation;
`git fetch origin` before pushing showed no remote movement, nothing
to pull). Commit contains ONLY this burner's files:
`ExplicitFormulaCore/Basic.lean`, `ExplicitFormulaCore/SmoothedBound.lean`,
`ExplicitFormulaCore/Spec.lean`, `research/E-TRACE-3CORE4-SPEC.md`.
Note: the working tree also holds another burner's uncommitted work
(`ExplicitFormulaCore.lean` +1 line, untracked
`ExplicitFormulaCore/Imprimitive.lean`) — deliberately NOT committed.
