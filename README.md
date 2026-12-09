# Explicit-formula core — shared analytic foundation

Lean 4 library: the explicit formula for `ψ(x, χ)` under GRH plus zero
counting `N(T, χ)`, with Perron/Mellin pieces. The bottleneck for Erdős
**770, 985, 695, 820** and Goldbach short intervals — whoever closes this
unblocks all of them at once.

Target (Sven, Dec 8): the **COMPLETE core, sorry-free, axiom-clean**, as a
reusable library. Not "the largest provable fragment". A few thousand
lines is nothing; we have done millions.

## Status (Dec 8, 2026)

- **Proved, sorry-free, Lean green (exit 0):**
  `ExplicitFormulaCore/Basic.lean` (definitions `chebPsi`, `chebPsiSmooth`;
  `zero_abs_pow` with `|x^ρ| = √x`; `neg_logDeriv_LFunction_eq`),
  `Chebyshev.lean` (`‖ψ(x, χ)‖ ≤ x·log x`, the P2 Mellin-convergence
  input), `Continuity.lean` (smoothed `ψ` is continuous, the P4 Mellin
  inversion input), `Perron.lean` (Dec 9: smoothed Perron formula
  `smoothedPerron` proved unconditionally — P1′ Mellin identity at
  `Re s < -1`, P3′ vertical integrability at `σ = -2`, P2′ Mellin
  convergence at `σ = -2`, assembly by Mellin inversion at `σ = -2`
  plus the `t ↦ -t` substitution), `CompletedGrowth.lean` (Dec 9:
  constant bound `‖completedLFunction χ z‖ ≤ K` on the strip
  `-1 ≤ Re z ≤ 2`, plus the `IsBigO` form — the growth-bound input
  for the Jensen circle bound; stronger than the polynomial form
  asked for), `ZeroCounting.lean` (Dec 9: zero counting (N) proved
  for primitive non-principal characters — `zeroCount_bound_nonprincipal`,
  via Jensen + the `circle_bound` (K = 30) + the strip bound; 0 sorries),
  `ZetaZeroCounting.lean` (Dec 9: the ζ case — `zeroCount_bound_zeta`
  via Jensen on the entire `zetaXi` function — plus the imprimitive
  reduction and the χ = 1 finiteness case; 0 sorries). **(N) is now
  complete for ALL characters**: `Spec.zeroCount_bound` and
  `Spec.zeros_finite_of_isCompact` are proved, standard axioms only),
  `ZeroSum.lean` (Dec 9: the zero-sum bound (Z), Bach (4) — dyadic
  blocks from (N) + `|x^ρ| = √x` under GRH; 0 sorries),
  `ExplicitFormula.lean` (Dec 9: (E) reduction —
  `smoothed_explicit_bound_of_logDeriv_bound`, the smoothed bound
  for χ ≠ 1 conditional on the (L′/L) strip bound
  `logDerivStripBound`; 0 sorries. CORRECTION Dec 9: that strip
  bound is FALSE as stated — `not_logDerivStripBound_of_zero`
  proves the conditional negation in Lean — so the assembly can
  never be applied as written. CORRECTION Dec 9 (2): the sharp
  line bound `logDerivLineBound` is ALSO FALSE as stated
  (`not_logDerivLineBound_of_zero`). Live target:
  `logDerivStripBoundOffLine` (stated, not proved; (B) reduced
  Dec 9 in `LogDeriv.lean` — gamma-factor log-derivative bound
  (C1), (L′/L) = (ξ′/ξ) − (γ′/γ) (C2), Jensen disc count (C3),
  |L| ≥ 1/4 at Re = 2 (C4), conditional (B)-for-L-from-ξ-bound
  proved; remaining (B1) differentiated Poisson–Jensen + (B2)
  convexity bound), with an exponent-3 conditional assembly
  already proved).
- **Spec, sorry-marked:** `ExplicitFormulaCore/Spec.lean` — the target
  theorems (zero counting, truncated + smoothed
  explicit formula, Bach Lemma 1 parts (3)(4)), each with its exact
  hypotheses. 4 `sorry`s, all in `Spec` by design. When a theorem is
  proved it moves to a proved file and the `sorry` disappears.
- **Next, in order:** (N) zero counting is DONE in full for all
  characters (`Spec.zeroCount_bound`, `Spec.zeros_finite_of_isCompact`;
  `LZeros` now lives in `Basic.lean`, breaking the old import cycle)
  and (Z) the zero-sum bound is DONE (`Spec.zeroSum_tsum_bound`;
  `GRHNonvanishing`/`GRHZerosOnLine` now live in `Basic.lean`).
  (E) is REDUCED, not proved — and both of the reduction's
  hypotheses are FALSE: the (L′/L) strip bound `logDerivStripBound`
  cannot hold on any 2-D region containing a zero, and the sharp
  line bound `logDerivLineBound` cannot hold either (the 1/ε pole
  beats log(1/ε)) — both conditional negations proved in Lean,
  Dec 9. The live target is the off-line bound
  `logDerivStripBoundOffLine` (stated in `ExplicitFormula.lean`,
  not proved; (B) reduced Dec 9 in `LogDeriv.lean` to (B1)
  differentiated Poisson–Jensen + (B2) convexity bound — (B2)
  is DONE Dec 9: proved for χ ≠ 1 (C = 8·∏_{p|N}(1+p), A = 7/2,
  via the reflection formula + three-lines) and proved FALSE
  for χ = 1 (pole at s = 1), so (D1) short-interval zero count
  is now unconditional for χ ≠ 1, and (B1) is DONE Dec 9
  (differentiated Poisson–Jensen proved, def statement
  unchanged). **(B) is DONE Dec 9**: full `logDerivOffLineBound`
  proved for χ ≠ 1 + GRH via Poisson–Jensen on the big disc
  (the previous full-ε burner died mid-flight; a repair burner
  fixed its 13 localized errors, no statements changed).
  Next: the horizontal bound `logDerivHorizontalBound` (the
  single remaining input for the corrected (G); the vertical
  bound is PROVED Dec 9 in `LeftHalfPlane.lean` for primitive
  χ ≠ 1, unconditional — the original (G) is FALSE as stated,
  M-independent C cannot exist, see the trace) + the
  `Residue.lean` rework to consume the corrected def + (R)
  `rectangleResidueIdentity`, then the zeta gaps (χ = 1 — Dec 9:
  the pole-subtracted off-line bound is REDUCED to the zetaXi
  bound in `ZetaBound.lean` (reduction proved); the sharp
  interval count `zetaIntervalZeroCountBound` is PROVED in
  `ZetaInterval.lean`; and the differentiated Poisson–Jensen
  assembly is PROVED in `ZetaAssembly.lean` — **zeta gap part 1
  CLOSED Dec 9**; the s = 1 pole term (residue x/2) is proved as
  `perronIntegrand_residue_one`, first step of part 2),
  then Bach (3)/(4). CORRECTION Dec 9: the zeta assembly gap
  `zetaSmoothedAssemblyGap` is FALSE as stated (Lean-proved in
  `ZetaRectangle.lean`: at x = 1, LHS = 1/2, RHS = 0), and so is
  the level-1 instance of `Spec.smoothed_explicit_bound` at χ = 1
  — Spec needs a statement correction at χ = 1 before the
  corrected assembly (log x + 1)² can be wired back in; the
  corrected assembly is reduced to two gaps in
  `ZetaRectangle.lean`, with pole-subtracted vertical/horizontal
  estimates proved; the zero-sum gap is PROVED Dec 9 in
  `ZetaZeroSum.lean`, so the corrected assembly now needs only
  `zetaResidueGapCorrected`. CORRECTION Dec 9 (11): the corrected
  zeta residue gap is CONDITIONALLY proved in `ZetaResidue.lean`
  (`zetaResidueGapCorrected_of_identities`, GRH + (Rζ) + (Gζ),
  standard axioms) — the corrected assembly now needs only the
  two exact defs (Rζ) `zetaRectangleResidueIdentity` and (Gζ)
  `zetaLogDerivLeftHalfPlaneBound`. Route findings: the
  [1/2+ε, 2] rectangle cannot give this gap (under GRH it
  contains no zero), so the shift to Re s → −∞ was used; (Gζ)
  uses the corrected form with M inside the log. Coordinator
  verification note: the burner's `lake env lean` exit-0 check
  missed an unbound `C` (lakefile sets autoImplicit = false;
  `lake build` is the authoritative check) — fixed with a
  one-line binder, then `lake build` exit 0, 14/14 standard
  axioms. Certified theorems 194 → 208. CORRECTION Dec 9 (12):
  the horizontal bound is CONDITIONALLY proved in
  `HorizontalBound.lean`
  (`logDerivHorizontalBound_of_goodHeightBound`, χ ≠ 1,
  standard axioms) — the hard point
  `quantitativeZeroAvoidingSequence` is proved (Tₙ ∈ [n+1, n+2],
  gap ≥ 1/((K+1)·log(N(Tₙ+2))) for every zero, via the
  radius-5/2 Jensen count + pigeonhole), and the single
  remaining analytic input `logDerivBoundAtGoodHeight` is stated
  exactly as a Prop def. Once it is proved, the corrected (G)
  follows unconditionally for primitive χ ≠ 1 and the Residue
  rework can proceed. Certified theorems 208 → 218. CORRECTION
  Dec 9 (13): the rectangle-residue machinery is PROVED in
  `Rectangle.lean` (14 theorems, Stages A–D for (R), standard
  axioms) — FTC for integer powers, vanishing of (z−ρ)ⁿ boundary
  integrals for n ≤ −2, the general finite-rectangle residue
  theorem, and the log-derivative local lemma. (R) itself is NOT
  proved: Stage E (pole data + conditional reduction) is
  unwritten, and its input `perronPoleData` needs the
  trivial-zero classification for Dirichlet L-functions (not in
  this Mathlib rev). The RECT burner errored mid-session (output
  token cap) with no report; the coordinator verified the file
  firsthand and reconstructed the trace. Certified theorems
  218 → 232. CORRECTION Dec 9 (14): Stage E is complete except
  for `perronPoleData` — 10 theorems in `RectanglePoles.lean`
  (standard axioms), including the conditional reduction
  `rectangleResidueIdentity_of_poleData` ((R) from `perronPoleData`
  alone, via Stage C). The ONLY remaining input for (R) is
  `perronPoleData` itself: existence of the corrected function
  `g` — needs the trivial-zero classification for Dirichlet L
  (not in this Mathlib rev) plus local factorizations at s = 0,
  −1 and the trivial zeros. Certified theorems 232 → 242.
  CORRECTION Dec 9 (15): `logDerivBoundAtGoodHeight` is PROVED
  in `GoodHeight.lean` (`logDerivBoundAtGoodHeight_of_primitive`,
  primitive χ ≠ 1, UNCONDITIONAL, no GRH, standard axioms) —
  the last analytic input for the corrected (G). The corrected
  (G) now follows unconditionally for primitive χ ≠ 1, and the
  Residue rework can proceed. Scope: primitive χ ≠ 1 only — the
  def is false for imprimitive χ ≠ 1 (Euler-factor zeros on the
  imaginary axis) and χ = 1 needs its own FE. Certified theorems
  242 → 265. CORRECTION Dec 9 (16): the trivial-zero
  classification (F1) is PROVED in `TrivialZeros.lean` (20
  theorems, primitive χ ≠ 1, standard axioms) — `L(s,χ) = 0`
  on Re s ≤ 0 iff s is a trivial zero of the right parity,
  all simple (order exactly 1), plus the F2 bridge
  (`analyticOrderAt_LFunction_nontrivialZero`: order m > 0
  with `LZeroMultiplicity = m`). Full `perronPoleData` still
  open: F2 per-pole factorizations + F3 assembly. Certified
  theorems 265 → 285. CORRECTION Dec 9 (17): the Residue
  rework is PROVED in `ResidueCorrected.lean`
  (`smoothedExplicitResidueGapCorrected_of_corrected_identities`,
  primitive χ ≠ 1 + GRH + (R), standard axioms) — the corrected
  residue gap with the corrected (G) discharged inside the
  proof (no (G) hypothesis taken, no dominated convergence:
  the far-left integral vanishes by splitting at ±n, using
  the sharp ‖s‖‖s+1‖ ≥ M²/2 decay). Exactly one input
  remains: (R). Imprimitive extension NOT proved. Certified
  theorems 285 → 292. CORRECTION Dec 9 (18): `perronPoleData`
  is PROVED in `PoleData.lean` (`perronPoleData_of_primitive`,
  primitive χ ≠ 1, standard axioms, no GRH) — 25 theorems:
  F2 per-pole factorizations for all kinds + F3 assembly of
  `g`. CONSEQUENCE: (R) is now PROVED for primitive χ ≠ 1,
  hence the corrected residue gap is proved, and the
  exponent-2 smoothed bound for primitive χ ≠ 1 under GRH is
  one short assembly away
  (`smoothed_explicit_bound_exp2_of_corrected_gaps`). Certified
  theorems 292 → 317. CORRECTION Dec 9 (19): FIRST END-TO-END
  (E) PAYOFF — `smoothed_explicit_bound_exp2_of_primitive` in
  `Exp2Assembly.lean` (primitive χ ≠ 1, GRH, standard axioms):
  `‖ψ_smooth(χ,x) − mainTerm‖ ≤ C·√x·(log Nx)²`. Pure assembly
  of the proved pieces. This closes
  `Spec.smoothed_explicit_bound` for primitive χ ≠ 1 under
  GRH. Remaining for the full Spec statement: imprimitive χ
  and χ = 1 (zeta: (Rζ)+(Gζ) open). Certified theorems
  317 → 318.
  with an exponent-3
  conditional assembly already proved — and the unconditional
  exponent-3 theorem for χ ≠ 1 proved Dec 9 in
  `SmoothedBound.lean`, plus Dec 9 in `Multiplicity.lean`: the
  multiplicity-weighted zero sum (2-gap part 2) PROVED for χ ≠ 1
  under GRH (`zeroSumMultiplicityBoundGap_of_GRH`, via
  `zeroMultiplicity_bound`, m_ρ ≤ K·log(N(|γ|+2)), + dyadic blocks
  replayed at general level; 0 sorries). CORRECTION Dec 9: the
  residue gap (2-gap part 1) is FALSE as stated for even χ ≠ 1 —
  the trivial zero at s = 0 makes the Perron integrand's double
  pole contribute log x + O(1), unbounded; the corrected form with
  error O(log Nx) is stated exactly as
  `smoothedExplicitResidueGapCorrected` with
  `smoothed_explicit_bound_exp2_of_corrected_gaps` proved sufficient
  for the exponent-2 Spec statement — so exponent 2 for χ ≠ 1 now
  needs ONLY the corrected residue identity (contour shift to
  Re s → −∞; see `research/E-TRACE-2MUL.md`).
  The `(log Nx)²` exponent
  via the line-bound route is dead; recovering it needs the
  residue-sum route (the multiplicity half is proved; the residue
  identity is the remaining piece) or a Spec weakening to
  `(log Nx)³` (decision open — now with evidence: the ² route is
  one lemma away). The truncated
  formula additionally needs a truncated Perron for ψ + a
  multiplicity decision, and χ = 1 needs the pole subtraction.
  Then Bach / LLS / Fan–Pollack inputs. (P1′), (P2′), (P3′) and the
  smoothed Perron assembly are DONE and proved in `Perron.lean` — the
  `Re s > 1` / `s(s+1)` / `σ = 2` forms in the old decomposition doc
  are false for Mathlib's `mellin`; the corrected forms live at
  `σ = -2`, see `research/PERRON-ASSEMBLY-NOTES.md`.
  See `research/` for the decompositions.
- **No Palomar submission, no formal-conjectures PRs from this repo.**
  It is a library: downstream lanes import the proved files.
- **Repo layout (Dec 9, 2026, burner 3CORE-2):** `lakefile.toml`
  (Mathlib pinned to rev `0653561`, toolchain `v4.35.0-rc2`),
  `lean-toolchain`, `lake-manifest.json` (copy of erdos-517's manifest,
  same rev + toolchain; see the comment in `lakefile.toml`),
  `formalization.yaml`, `comparator.json`,
  `.github/workflows/verify.yml` (build + sorry gate: 0 sorries in the
  proved files, 7 by-design sorries in `Spec.lean`), and
  `.github/ISSUE_TEMPLATE/batch.md`. Files prepared, manifest pending
  regeneration where Lake works; no Lean build has been run from this
  layout yet.
- **ChatGPT intake:** tracked in `research/CHATGPT-BATCHES.md`. Batch 1
  (smoothed Perron, P1 + P3 + assembly) is AWAITING — no batch has
  arrived yet. A ChatGPT sketch is never treated as proved until Lean
  certifies it.

## Layout

- `ExplicitFormulaCore/Basic.lean` — definitions + proved lemmas
- `ExplicitFormulaCore/Chebyshev.lean` — Chebyshev bound (P2)
- `ExplicitFormulaCore/Continuity.lean` — continuity (P4)
- `ExplicitFormulaCore/Perron.lean` — smoothed Perron formula (P1′ + P2′ + P3′ + assembly)
- `ExplicitFormulaCore/Spec.lean` — specification, sorry-marked work list
- `ExplicitFormulaCore.lean` — root module (proved files only)
- `research/CORE-INVENTORY.md` — what Mathlib has vs what is missing,
  checked firsthand against Mathlib rev `0653561` (rc2)
- `research/PERRON-DECOMPOSITION.md` — pieces P1–P4 + assembly
- `research/ZERO-COUNTING-DECOMPOSITION.md` — pieces N1–N4

## Import path

```lean
import ExplicitFormulaCore       -- proved core
import ExplicitFormulaCore.Basic -- definitions + proved lemmas
```

Lanes import `Basic` (and later, the proved core files). They do **NOT**
import `Spec` — the spec is the work list, not a dependency.

## GRH honesty

The core takes GRH as explicit `Prop` hypotheses (`GRHNonvanishing`,
`GRHZerosOnLine` in `Spec.lean`), restated in Mathlib terms from
grh-compact's `Statements.lean`. The import (Alpöge's archive,
independently compiled by Sutherland) proves both; wiring it in is a
separate step. **Never claim ZFC-unconditional.** Perron at `Re s = 2`
and zero counting are unconditional and carry no GRH hypothesis.

## How batches work

Work is batched: **one GitHub issue = ~10 lemmas = one coherent
assembly**, assembly last. ChatGPT cooks batches (ideas, drafts, proof
sketches, lemma statements); Muse formalizes them in Lean and opens the
PRs. Batches land as issues in this repo — see the issue template.
Lean is the only arbiter: exit 0 + standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Nothing merges without
green CI and Sven's tap.

## Toolchain

Lean `v4.35.0-rc2`, Mathlib rev `0653561`. `lake-manifest.json` is
committed deliberately (lean-action requires it); regenerate it with
`lake update` where Lake materialization works, never by hand-editing
the rev.
