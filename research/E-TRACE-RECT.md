
---

## Stage E — continuation burner (Dec 9, 2026, session 1321cf43)

New file `ExplicitFormulaCore/RectanglePoles.lean` (imports `Rectangle`;
`Rectangle.lean`, `Residue.lean`, etc. untouched). Plan, in small chunks:

### E1 — pole data defs (planned)
- `perronTrivialPoles χ M : Finset ℂ` — trivial zeros in the rectangle,
  excluding `0, -1` (handled as separate poles with combined residues):
  even `χ`: `{-(2k : ℂ) | k ∈ Icc 1 (M/2)}`; odd `χ`:
  `{-(2k+1 : ℂ) | k ∈ Icc 1 ((M-1)/2)}`.
- `perronPoles χ M T : Finset ℂ` — `(zerosInRect χ T).image Subtype.val ∪
  perronTrivialPoles χ M ∪ {0, -1}`. Three pieces pairwise disjoint
  (nontrivial zeros have `0 < Re < 1`; trivial poles have `Re ≤ -2`).
- `perronDoubleCoeff χ x ρ : ℂ` — the `(z-ρ)⁻²` coefficient: `-1` at
  `ρ = 0` for even `χ` (double pole: `(L'/L) ~ 1/z`, kernel `~ 1/z`);
  `(x : ℂ)⁻¹` at `ρ = -1` for odd `χ` (double pole: `(L'/L) ~ 1/(z+1)`,
  kernel `~ -x⁻¹/(z+1)` with the outer minus giving `+x⁻¹/(z+1)²`);
  `0` elsewhere. Checked against `E-TRACE-2MUL.md` §3 and
  `archimedeanResidue` firsthand.
- `perronResidue χ x T ρ : ℂ` — by cases: `ρ = 0` / `ρ = -1` take the
  two fixed terms of `archimedeanResidue`; a nontrivial zero takes
  `-zeroSumMultTerm χ x ρ₀` (via `Classical.choose` on
  `∃ ρ₀ : LZeros χ, ρ₀.1 = ρ` — well-defined since
  `zeroSumMultTerm` depends only on `ρ₀.1`); anything else takes the
  uniform trivial-zero formula `-(x^ρ)/(ρ(ρ+1))`, which equals
  `trivialZeroTerm χ x k` at `ρ = -2k` / `-(2k+1)`.
- `perronPrincipalPart χ x T ρ z : ℂ` —
  `perronResidue χ x T ρ * (z - ρ)^(-1:ℤ) + perronDoubleCoeff χ x ρ * (z - ρ)^(-2:ℤ)`.
- `perronPoleData χ x M T : Prop` — the exact remaining analytic input:
  `(∀ ρ : LZeros χ, |ρ.1.im| ≠ T) → ∃ g, ContinuousOn g rect ∧
  DifferentiableAt g off poles in the open rect ∧ f = g + Σ pp off
  poles on the closed rect`. The avoidance is an antecedent: with a
  zero on the horizontal boundary no such `g` need exist (Stage C
  needs pointwise agreement on the closed rectangle).

### E2 — proved pieces (planned)
- `perronPoles_interior` — every pole is strictly interior (`M ≥ 1`,
  `T ≥ 1`): nontrivial zeros from `LZeros` (`0 < Re < 1`, `|Im| < T`);
  trivial poles `Re ≤ -2`, `Im = 0`; `0, -1` likewise.
- `perronPrincipalPart_continuousOn` — `pp ρ` continuous on
  `rect \ {ρ}` (zpow continuity away from `ρ`).
- `perronPrincipalPart_boundary_integral` — boundary integral of
  `pp ρ` is `2πi * perronResidue χ x T ρ`, from
  `boundary_rect_inv_sub_eq_two_pi_I` (the `(-1:ℤ)` piece) plus
  Stage B `boundary_rect_zpow_eq_zero` (the `(-2:ℤ)` piece vanishes).
- `perronResidue_at_nontrivialZero`, `perronResidue_at_trivialZero` —
  the residue values at each pole kind.
- `perronResidue_sum` — `Σ ρ ∈ perronPoles, perronResidue χ x T ρ =
  archimedeanResidue χ x M - Σ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ`
  (split the disjoint union; the trivial-zero piece is the
  `Finset.range (M/2+1)` / `((M-1)/2+1)` sum of `archimedeanResidue`,
  using `trivialZeroTerm χ x 0 = 0`).
- `rectangleResidueIdentity_of_poleData` — Stage C + the two lemmas
  above ⇒ `(R)`, conditional on `perronPoleData` only.

### E3 — what remains after Stage E
- `perronPoleData` itself: the trivial-zero classification for
  Dirichlet `L` (not in Mathlib rev 0653561) + local factorizations
  at `s = 0, -1` and the trivial zeros (Stage D covers nontrivial
  zeros). Route: functional equation + `completedLFunction` /
  gamma-factor nonvanishing (`LeftHalfPlane.lean`).
- Root module `ExplicitFormulaCore.lean` does NOT yet import
  `RectanglePoles` (burner may not touch existing files); the
  coordinator wires it in.

### Status log
- (E1 skeleton) — pending.

### BLOCKER (Dec 9, ~13:58 CST) — Rectangle.lean deleted from disk
- The continuation burner read all 613 lines of
  `ExplicitFormulaCore/Rectangle.lean` at ~13:56, then the
  `lake build ExplicitFormulaCore.RectanglePoles` at ~13:58 failed:
  `error: no such file or directory ... ExplicitFormulaCore/Rectangle.lean`,
  `bad import 'ExplicitFormulaCore.Rectangle'`.
- `git status -sb` (read-only): branch `3core-2/left-half-plane`,
  head `3fccef9`; `Rectangle.lean` was untracked (never committed)
  and is now absent, as is `ExplicitFormulaCore/ZetaResidue.lean`.
  No `Rectangle*.olean` in `.lake/build/lib/ExplicitFormulaCore/`.
  The burner's files survive: `RectanglePoles.lean` (E1 defs only,
  unbuilt) and this trace appendix.
- The burner did NOT recreate `Rectangle.lean` (task forbids touching
  it; recreating 613 lines from context risks a corrupted copy) and
  ran no git commands. The coordinator must restore `Rectangle.lean`
  (and `ZetaResidue.lean`) before Stage E can be built or verified.
  The full text was read in session 1321cf43 if a rewrite is
  authorized.
- Stage E status at blocker: E1 defs written, NOT Lean-checked
  (no build possible without `Rectangle`). Nothing in this file is
  claimed proved.

## Coordinator's resolution (Dec 9, ~14:00 CST)

The "blocker" was a coordinator-side branch artifact, not a deletion:
after committing Stages A–D on branch `3core-2/rectangle` (`0e7dce8`),
the coordinator switched HEAD back to `3core-2/left-half-plane`
(`3fccef9`), which predates `Rectangle.lean` and `ZetaResidue.lean` —
both were safe in git the whole time. Restored by checking out
`3core-2/rectangle` (untracked `GoodHeight.lean` and
`RectanglePoles.lean` survive checkout; the trace collided with the
tracked version, so the working copy was saved to `/tmp` first and
restored after). **Lesson: do not switch HEAD back after a landing
while another burner still needs the landed files in the tree.**
- The E1 defs then FAILED `lake build` with one error:
  `Decidable (∃ ρ₀, ↑ρ₀ = ρ)` cannot be synthesized at line 102
  (`perronResidue`'s `if h : ∃ ρ₀ : LZeros χ, ρ₀.1 = ρ` branch —
  the existential over a subtype is not decidable). Coordinator fix:
  rewrote `perronResidue` in tactic mode with `classical` +
  `exact` (same branches, no statement change).
- Also fixed the file header, which listed the E2 lemmas under
  "What is proved here" although only E1 defs exist — it now says
  "E1 defs only ... The E2 lemmas below are PLANNED, not yet proved".
- After the fix: `lake build ExplicitFormulaCore.RectanglePoles`
  exit 0, 0 sorryAx. E1 defs elaborate; no theorems yet, so the
  certified count is unchanged (232). The file is committed on
  branch `3core-2/rectangle-poles` (stacked on `0e7dce8`); HEAD is
  left on that branch so the next Stage E burner has `Rectangle.lean`
  in the tree.
