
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

### Status log — continuation burner, Stage E2 (Dec 9, ~14:05 CST)
- `perronPoles_interior` PROVED (exit 0, standard axioms — see axiom
  probe below). `perronPrincipalPart_continuousOn` PROVED (exit 0).
  Both in `ExplicitFormulaCore/RectanglePoles.lean`, appended in a
  second `namespace ExplicitFormulaCore` block (no existing lines
  touched). Two deprecation warnings only (`if_pos`/`if_neg` →
  `ite_eq_left`/`ite_eq_right`, lines 170/181); build succeeds.
- Next: `perronPrincipalPart_boundary_integral` (single-pole
  `boundary_rect_inv_sub_eq_two_pi_I` + Stage B vanishing of the
  `(-2:ℤ)` piece), then the two `perronResidue_at_*` values,
  `perronResidue_sum`, then `rectangleResidueIdentity_of_poleData`.
- `perronPrincipalPart_boundary_integral` PROVED (exit 0). `#print
  axioms` (all three E2 lemmas so far): only [propext,
  Classical.choice, Quot.sound], zero sorryAx. Lesson: keep cast
  forms identical to what the library lemmas produce (`↑(-T)`,
  `↑(-(M+1/2))`, negation INSIDE the cast); `^(-1:ℤ)` vs `⁻¹`
  must be converted explicitly (`zpow_neg_one`) before
  `linear_combination` sees the atoms.
- Next: `perronResidue_at_nontrivialZero` /
  `perronResidue_of_mem_trivialPoles` + trivialZeroTerm
  identifications, then `perronResidue_sum`, then
  `rectangleResidueIdentity_of_poleData`.
- `perronResidue_at_nontrivialZero`,
  `perronResidue_of_mem_trivialPoles`,
  `perronResidue_trivialZeroTerm_even/odd` PROVED (exit 0,
  standard axioms — probe2). Lessons: the first two `if`s in
  `perronResidue` are plain `ite` (use `ite_eq_right`), only the
  existential branch is `dite` (`dif_pos`/`dif_neg`);
  `Complex.cpow_neg (x y : ℂ)` takes no side condition;
  `-(A)/B` vs `-(A/B)` needs `neg_div` at the end.
- Next: `perronResidue_sum`, then
  `rectangleResidueIdentity_of_poleData`.
- `perronTrivialPoles_re_le` and `perronResidue_sum` PROVED (exit
  0, standard axioms — probe3). Lessons: `rcases ... with rfl`
  fails when the equation is about a projection (`↑ρ₀ = 0`) —
  `rw` the equation into the hypothesis instead;
  `Finset.sum_neg_distrib` needs `rw`, not `exact`, in a calc step.
- Next (last E2 piece): `rectangleResidueIdentity_of_poleData`.
- `rectangleResidueIdentity_of_poleData` PROVED (exit 0). **Stage E
  is now complete except for `perronPoleData` itself.** All 10 E2
  items Lean-green, standard axioms only, zero sorryAx (probe5,
  Dec 9 ~14:30 CST):
  `perronPoles_interior`, `perronPrincipalPart_continuousOn`,
  `perronPrincipalPart_boundary_integral`,
  `perronResidue_at_nontrivialZero`,
  `perronResidue_of_mem_trivialPoles`,
  `perronResidue_trivialZeroTerm_even/odd`,
  `perronTrivialPoles_re_le`, `perronResidue_sum`,
  `rectangleResidueIdentity_of_poleData`.
  Final `lake build ExplicitFormulaCore.RectanglePoles` exit 0
  (~14s); file is 751 lines; no `sorry`/`admit`/`axiom` text.
  Two cosmetic linter warnings remain (pre-existing E1 `T`
  unused, line 93; auto-included section var in
  `perronTrivialPoles_re_le`). Lessons: `congr 1` on a
  `perronIntegrand` application unfolds the def and times out —
  rewrite the argument instead (`rw [harg]` after a `show` to
  beta-reduce the `integral_congr` goal); `rw` cannot find
  patterns under unapplied lambdas.
- REMAINING INPUT, exact: `perronPoleData` — existence of the
  corrected function `g` (trivial-zero classification for
  Dirichlet `L`, not in Mathlib rev 0653561, + local
  factorizations at `s = 0, -1` and the trivial zeros; Stage D
  covers the nontrivial-zero case). Nothing else is missing for
  (R): `rectangleResidueIdentity_of_poleData` + `perronPoleData`
  is the full (R). (Coordinator: the root-module import of
  `RectanglePoles` was already wired in commit `ec3d0fb` — the
  note above is stale.) No git commands
  were run; no existing file was touched.

### Stage F — `perronPoleData` burner (Dec 9, ~14:25 CST, session 3c3c693d)

New file `ExplicitFormulaCore/TrivialZeros.lean` (imports
`RectanglePoles` + `LeftHalfPlane`).

#### F0 — SCOPE: `perronPoleData` is FALSE for χ = 1 and for imprimitive χ
(verified mathematically, Dec 9; this bounds the target)

- **χ = 1 (ζ):** `ζ(0) = -1/2 ≠ 0`, so the Perron integrand has only
  a simple pole at `s = 0` (kernel pole), residue `-(ζ'/ζ)(0)` —
  but `archimedeanResidue`'s even branch claims
  `-(log x - 1 + a₀)`. Also `ζ` has a pole at `s = 1`, inside the
  rectangle, not in `perronPoles`. So `perronPoleData` for `χ = 1`
  is unprovable (and `(R)` false there).
- **Imprimitive χ (conductor q < N):** `L(s,χ) = L(s,χ*)·∏_{p|N,
  p∤q}(1-χ*(p)p^{-s})`, and each factor `(1-χ*(p)p^{-s})` vanishes
  at `s = (log χ*(p) + 2πik)/log p`, `Re s = 0` — infinitely many
  zeros on the imaginary axis, inside the rectangle for large `T`,
  none of them in `perronPoles` (not `LZeros`, not trivial poles,
  not `0`/`-1`). E.g. principal χ mod 4: `L(s,χ₀) = ζ(s)(1-2^{-s})`
  has zeros at `s = 2πik/log 2`. So `perronPoleData` is unprovable
  for imprimitive χ.
- **Target scope: primitive χ ≠ 1 only.** The consumer
  `smoothedExplicitResidueGapCorrected_of_identities` takes
  `(hχ : χ ≠ 1)` + `(hR : rectangleResidueIdentity χ)`; the
  coordinator must apply `(R)` at primitive χ ≠ 1 (the LHP bound
  `(G)` is likewise only proved for primitive χ ≠ 1, in corrected
  form). `perronPoleData` below is stated/proved with hypotheses
  `(hχ : χ ≠ 1) (hprim : χ.IsPrimitive)`.

#### F1 — plan (small chunks; trace updated after each proved lemma)
- **F1a (gamma factor):** `γ_χ(s) = 0 ↔ s` is a negative integer of
  the right parity (even: `-2n`; odd: `-(2n+1)`), from
  `Complex.Gamma_eq_zero_iff` + `gammaFactor_def`. `γ_χ(s) ≠ 0`
  elsewhere, in particular for `Re s > 0` (already
  `gammaFactor_ne_zero_of_pos_re` in LHP).
- **F1b (ξ nonvanishing, Re s ≤ 0):** for primitive χ ≠ 1,
  `ξ_χ(s) ≠ 0` when `Re s ≤ 0`, via FE
  (`completedLFunction_one_sub`: `ξ_χ(s) = N^{1/2-s}·W·ξ_{χ⁻¹}(1-s)`)
  + `LFunction_ne_zero_of_one_le_re` at `Re(1-s) ≥ 1` (covers
  `Re = 1` — Mathlib `Nonvanishing.lean:400`) + `γ_{χ⁻¹}(1-s) ≠ 0`
  + `rootNumber_ne_zero_of_primitive` (LHP).
- **F1c (L classification):** for primitive χ ≠ 1 and `Re s ≤ 0`:
  `L(s,χ) = 0 ↔ s` is a trivial-zero point of the right parity.
  `←`: limit argument — `L = ξ/γ` off the point, `1/γ → 0`,
  `L` continuous. `→`: `ξ(s) = L(s)γ(s)` (ZeroCounting's
  `completedLFunction_eq_mul_gammaFactor`, needs `s ≠ 0 ∨ N ≠ 1`
  + `γ ≠ 0`) with `ξ(s) ≠ 0`, `γ(s) ≠ 0`. Plus `Re s ≥ 1`:
  `L ≠ 0` (Mathlib); `0 < Re < 1`: zeros are `LZeros` by def.
- **F1d (simple zeros):** `analyticOrderAt (LFunction χ) s₀ = 1`
  at each trivial zero, via `1/Γ` local form:
  `Γ(w) = Γ(w+n+1)/∏_{j=0}^n (w+j)` off `{0,…,-n}` (induction from
  `Complex.Gamma_add_one`), so `ψ(s) := 1/γ(s)` is analytic at
  `s₀` with `ψ(s) = (s-s₀)·θ(s)`, `θ(s₀) ≠ 0`; then
  `L = ξ·ψ` near `s₀` (eventuallyEq off `s₀` + continuity) and
  `analyticOrderAt_eq_natCast` gives order 1. This feeds Stage D
  (`logDeriv_corrected_differentiableAt`) at trivial zeros.
- **F2 (local factorizations):** at each pole ρ, `f - pp ρ` agrees
  near ρ (off ρ) with a differentiable function: nontrivial zeros
  via Stage D + kernel analyticity; `s = 0` (even) / `s = -1`
  (odd) double poles via Stage D (m = 1) + kernel Laurent
  coefficients (`A(z) = x^z/(z+1)`, `A'(0) = log x - 1`;
  `B(z) = x^z/z`, `B'(-1)/B(-1) = log x + 1`) matched against
  `perronResidue`/`perronDoubleCoeff` and the `logDerivConstTerm*`
  defs; trivial zeros via Stage D (m = 1) + kernel analytic.
  F2 bridge (needed first): at a nontrivial zero `ρ₀ : LZeros χ`,
  `analyticOrderAt (LFunction χ) ρ₀.1 = (m : ℕ∞)` with
  `m = (LZeroMultiplicity χ ρ₀.1).toNat > 0` — via
  `MeromorphicOn.AnalyticOnNhd.divisor_apply`
  (`divisor = ((analyticOrderAt).map ↑).untop₀`) + order `≠ 0`
  (`AnalyticAt.analyticOrderAt_ne_zero`, `L ρ₀.1 = 0`) + order
  `≠ ⊤` (identity principle on a closed ball about `2`, against
  `LFunction_ne_zero_of_one_le_re` at `s = 2`). Then Stage D
  (`logDeriv_corrected_differentiableAt`) fires at `ρ₀` with that
  `m`, and the residue matches `perronResidue` via E2
  `perronResidue_at_nontrivialZero` (`-zeroSumMultTerm`, already
  proved) since `zeroSumMultTerm = m·x^ρ/(ρ(ρ+1))`.
  F2 per-pole shape (to prove): `∃ h, DifferentiableAt ℂ h ρ ∧
  (f - pp ρ) =ᶠ[𝓝[≠] ρ] h` for each pole kind; the analytic
  extension across ρ then follows from
  `DifferentiableAt` + agreement (no separate removable-singularity
  lemma needed if `g` is built from the `h`s — see F3).
- **F3 (assembly):** define `g` as `f - Σ pp` off poles and the
  regularized value at each pole; continuity/differentiability
  from F2 + finiteness of the pole set. Then
  `perronPoleData_of_primitive` (primitive χ ≠ 1). Assembly
  sketch: for `z₀` in the open rectangle, if `z₀ ∉ poles`,
  `g = f - Σ pp` near `z₀` with every piece differentiable
  there (`differentiableAt_perronIntegrand` + principal parts
  differentiable off their pole); if `z₀ = ρ ∈ poles`,
  `g = h_ρ - Σ_{σ≠ρ} pp σ` near `ρ` where `h_ρ` is the F2
  function and each `pp σ` (`σ ≠ ρ`) is differentiable at `ρ`.
  So `g` is differentiable at every point of the open rectangle
  (hence continuous on the closed rectangle), and the defining
  identity holds off the poles by construction.
- If F2/F3 do not land this session, the proved deliverable is
  F1 (classification + orders) + a proved conditional reduction
  `perronPoleData` from the exact remaining local-factorization
  input, stated as a `Prop` def.

#### Status log — Stage F
- **F1a+F1b+F1c PROVED (Dec 9, ~14:40 CST).** `lake build
  ExplicitFormulaCore.TrivialZeros` exit 0; `#print axioms` for all
  12 theorems: only [propext, Classical.choice, Quot.sound], zero
  sorryAx. Proved: `gammaFactor_eq_zero_iff_of_even/odd`,
  `gammaFactor_ne_zero_of_even/odd`, `completedLFunction_ne_zero_of_re_nonpos`
  (ξ ≠ 0 for Re ≤ 0, primitive χ ≠ 1, via FE + Re ≥ 1 nonvanishing),
  `level_ne_one_of_ne_one` (χ ≠ 1 → N ≠ 1; the `ext` gives a unit
  `a : (ZMod 1)ˣ`, use the coercion `(a : ZMod 1) = 1` via `0 = 1`),
  `LFunction_eq_zero_of_trivial_even/odd` (via Mathlib's
  `LFunction_eq_completed_div_gammaFactor`, stated to hold at γ-poles),
  `LFunction_ne_zero_of_re_nonpos_of_not_trivial_even/odd`,
  `LFunction_eq_zero_iff_of_re_nonpos`, `LFunction_ne_zero_of_re_le_two`
  (Re ≤ 2 off trivial zeros + off `LZeros`). Lessons: `le_or_lt` /
  `le_of_not_lt` are unknown in this rev — use `by_cases` +
  `lt_of_not_ge` / `not_lt.mp`; `push_neg` is deprecated, use
  `push Not`. Two cosmetic linter warnings remain (unused `[NeZero N]`
  in the F1a iff lemmas).
- Next: F1d (analyticOrderAt = 1 at trivial zeros, via the
  `Γ(w) = Γ(w+n+1)/∏(w+j)` local form), then F2/F3.
- **F1d part 1 + part 2 PROVED (Dec 9, ~14:50 CST).** `lake build
  ExplicitFormulaCore.TrivialZeros` exit 0 (log `/tmp/tz8.log`),
  `#print axioms` for all 5 new theorems: only [propext,
  Classical.choice, Quot.sound], zero sorryAx. Proved:
  `Gamma_add_natCast` (Γ recurrence), `analyticAt_prod_linear`
  (finite products of linear factors are analytic),
  `Gamma_inv_eventuallyEq_mul` (`(Γ w)⁻¹ = (w - w₀)·θ(w)` near
  `w₀ = -n`, θ analytic, θ(w₀) ≠ 0), and
  `gammaFactor_inv_eventuallyEq_mul_even/odd` (`ψ(s) = 1/γ(s) =
  (s - s₀)·η(s)` near `s₀ = -2n` / `-(2n+1)`, η analytic,
  η(s₀) ≠ 0, with `η(s) = π^{s/2}·(1/2)·θ(s/2)` resp.
  `π^{(s+1)/2}·(1/2)·θ((s+1)/2)`). Lessons: `AnalyticAt.div_const`
  takes the constant implicitly (drop the explicit arg);
  `AnalyticAt.comp` unifies `?g (?f ?x)` badly against a
  beta-reduced application — pass `(g := …) (f := …) (x := …)`
  explicitly; `AnalyticAt.mul_const` does not exist — use
  `.mul analyticAt_const`; `Complex.cpow_neg` needs the exponent
  as a genuine negation (`-s/2` is `(-s)/2`, rewrite to `-(s/2)`
  first); `s/2 - -n` is NOT defeq to `s/2 + n` (keep the
  `w - -n` form from the `Γ`-identity); un-beta-reduced
  `hball` equalities need a beta-reduced type ascription to `rw`
  with them. Next: F1d order theorems
  (`analyticOrderAt (LFunction χ) s₀ = 1` at trivial zeros, via
  `AnalyticAt.analyticOrderAt_eq_natCast` with `g = ξ·η`).
- **F1d COMPLETE (Dec 9, ~14:55 CST).** `lake build
  ExplicitFormulaCore.TrivialZeros` exit 0 (log `/tmp/tz11.log`),
  `#print axioms` for both: only [propext, Classical.choice,
  Quot.sound], zero sorryAx. Proved:
  `analyticOrderAt_LFunction_trivial_even/odd`
  (`analyticOrderAt (LFunction χ) s₀ = ((1:ℕ):ℕ∞)` at
  `s₀ = -2n` / `-(2n+1)`, primitive χ ≠ 1, via
  `analyticOrderAt_eq_natCast` with `g = ξ·η`; the local identity
  `L z = (z - s₀)·(ξ z·η z)` uses `ξ = L·γ` off `s₀` plus the
  distance argument `‖z - s₀‖ = 2|n - m| ≥ 2` for a distinct
  trivial zero, via `Complex.abs_re_le_norm`). Lessons: new
  theorems must go BEFORE `end ExplicitFormulaCore` (line 561
  closes the namespace; appending after it loses `N` and all
  section variables); in the distance argument, `hz` gives
  `‖z - s₀‖ < min ε 1`, so extract `< 1` via
  `lt_of_lt_of_le hz (min_le_right ε 1)` first. **F1 DONE.**
  Next: F2 local factorizations (Stage D + kernel Laurent
  coefficients at `s = 0` / `s = -1`), then F3 assembly.
- **F2 bridge PROVED (Dec 9, ~15:00 CST).** `lake build
  ExplicitFormulaCore.TrivialZeros` exit 0 (log `/tmp/tz14.log`),
  `#print axioms`: only [propext, Classical.choice, Quot.sound],
  zero sorryAx. Proved:
  `analyticOrderAt_LFunction_nontrivialZero` — at `ρ₀ : LZeros χ`
  (χ ≠ 1), `∃ m > 0, analyticOrderAt (LFunction χ) ρ₀.1 = (m:ℕ∞)
  ∧ LZeroMultiplicity χ ρ₀.1 = (m:ℤ)`. Proof: order `≠ 0` via
  `AnalyticAt.analyticOrderAt_ne_zero` (`L ρ₀.1 = 0`); order `≠ ⊤`
  via the identity principle (`analyticOrderAt_eq_top` +
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`
  on `closedBall 2 (‖ρ₀.1 - 2‖ + 1)`) against
  `LFunction_ne_zero_of_one_le_re` at `s = 2`; then
  `WithTop.ne_top_iff_exists` + `MeromorphicOn.AnalyticOnNhd.divisor_apply`.
  Lessons: `WithTop.ne_top_iff_exists.mp` gives `↑m = order`
  (NOT `order = ↑m`) — use `hm.symm` / `rw [← hm]`;
  `LFunction_ne_zero_of_one_le_re` takes `χ` explicitly first;
  the divisor computation closes with
  `simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]`
  (plain `simp` leaves `(ENat.map Nat.cast ↑m).untop₀ = ↑m`);
  after `rw [← hm, h]` the goal `↑(0:ℕ) = 0` closes with
  `exact Nat.cast_zero` (plain `simp` leaves `0 = 0` unsolved).
  **F1 + F2 bridge DONE.** Remaining: F2 per-pole local
  factorizations (`∃ h, DifferentiableAt ℂ h ρ ∧
  (f - pp ρ) =ᶠ[𝓝[≠] ρ] h` for each pole kind — nontrivial zeros
  now unlocked via Stage D + this bridge + kernel analyticity;
  `s = 0`/`s = -1` double poles need the kernel Laurent
  coefficients; trivial zeros via Stage D (m = 1) + kernel
  analytic) and F3 assembly (`g` from the F2 `h`s as sketched
  above) → `perronPoleData_of_primitive`.

### Stage F — continuation burner 3CORE-2 (Dec 9, ~15:00 CST, session 251a87eb)

New file `ExplicitFormulaCore/PoleData.lean` (imports `TrivialZeros`).

- **F2 simple poles PROVED (Dec 9, ~15:06 CST).** `lake build
  ExplicitFormulaCore.PoleData` exit 0 (log `/tmp/pd8.log`), 0 sorry
  text. Proved: `analyticAt_dslope` (slope of an analytic function
  is analytic, via `HasFPowerSeriesAt.has_fpower_series_dslope_fslope`),
  `dslope_eq_div`, `logDeriv_corrected_analyticAt` (Stage D in analytic
  form: `deriv g / g` with `g` analytic, `g ρ ≠ 0`),
  `analyticAt_perronKernel`, `perronIntegrand_eq_neg_mul_kernel`,
  `poleFactor_simple` (unified: order-`m` zero at `ρ ≠ 0, -1`,
  residue `-m·K ρ`, double coeff `0` ⇒ `f - pp ρ =ᶠ[≠] h`,
  `h` differentiable at `ρ`, via `h₁` + `dslope K ρ`),
  `poleFactor_nontrivialZero` (bridge `m` + E2 residue),
  `poleFactor_trivial_even/odd` (F1d order 1 + E2 uniform residue).
  Lessons: `has_fpower_series_dslope_fslope` lives in the
  `HasFPowerSeriesAt` namespace; `slope` uses `-ᵥ` (`vsub_eq_sub`);
  `-(a) * b` parses as `-(a * b)` (use `ring` for the kernel factor);
  `filter_upwards` on `𝓝[≠]` needs `self_mem_nhdsWithin` for the
  `z ≠ ρ` hypothesis; `χ.Even`/`χ.Odd` are defs (`χ(-1) = 1` /
  `= -1`) — extract the equation before `ite_eq_left/right`;
  `perronDoubleCoeff` unfolds to conjunctions — use `if_neg`
  with `h.1`, not `simp [hρ0, hρ1]` (simp rewrites the point
  equations into arithmetic); the trivial-zero order statements
  use `-((2k:ℕ):ℂ)` while the pole points are `-(2*(k:ℤ):ℂ)` —
  rewrite with the cast identity `hρeq` first.
- Next: F2 at `s = 0` / `s = -1` (four cases: double poles
  even-0 / odd-(-1) via two dslope steps + `h₁(0) = a₀` /
  `h₁(-1) = b₀` identifications; simple kernel poles odd-0 /
  even-(-1) via one dslope step), then F3 assembly.

- **F2 double + simple kernel poles PROVED (Dec 9, ~15:15 CST).**
  `lake build ExplicitFormulaCore.PoleData` exit 0 (logs `/tmp/pd14.log`,
  `/tmp/pd17.log`, `/tmp/pd20.log`, `/tmp/pd22.log`), 0 sorry text.
  Proved: `LFunction_ne_zero_zero_of_odd`,
  `LFunction_ne_zero_neg_one_of_even`, `analyticAt_logDeriv`,
  `poleFactor_zero_of_odd` (`f - pp 0 = -dslope (H·A) 0`,
  `A(z) = x^z/(z+1)`), `poleFactor_neg_one_of_even`
  (`f - pp (-1) = -dslope (H·B) (-1)`, `B(z) = x^z/z`,
  `B(-1) = -(x:ℂ)⁻¹` via `Complex.cpow_neg_one`, `div_neg`, `div_one`;
  `div_neg_one` does NOT exist in this rev),
  `correctedLogDeriv_zero_of_even` (∃ `h₁` analytic at 0,
  `h₁ 0 = logDerivConstTermZero χ`,
  `(L'/L - 1/(·-0)) =ᶠ[𝓝[≠] 0] h₁`; regularized function agrees near 0
  with `1 + s·h₁ s`; derivative via `HasDerivAt`
  (`hasDerivAt_id.mul`, `hasDerivAt_const.add`, Pi-add equality by
  `funext fun s => rfl`, `zero_add`),
  `deriv_kernelA_zero` (`deriv (x^z/(z+1)) 0 = log x - 1`, via
  `HasDerivAt.const_cpow` + `HasDerivAt.div`;
  `Complex.ofReal_log` direction is `.symm`),
  `poleFactor_zero_of_even` (double pole at 0 for even χ;
  `N(z) = dslope A 0 z + h₁ z·A z + R`, `N(0) = 0` since
  `A'(0) = log x - 1`, `h₁(0) = a₀`; `f - pp 0 = -dslope N 0`),
  `correctedLogDeriv_neg_one_of_odd`, `deriv_kernelB_neg_one`
  (`deriv (x^z/z) (-1) = -(x:ℂ)⁻¹·(log x + 1)`),
  `poleFactor_neg_one_of_odd` (mirror at -1; the `z = 0` point inside
  `𝓝[≠] (-1)` needed a case split, `z = 0` branch closed by
  `simp [hB1, dslope_eq_div, hB0] <;> ring` with `hB0 : B 0 = 0`).
  F2 is now COMPLETE: every pole kind has a proved factorization.
  Lessons: `Metric.eventually_nhdsWithin_iff` does NOT exist — use
  `eventually_nhdsWithin_iff` + `Metric.eventually_nhds_iff_ball`;
  `rw` cannot find patterns under unapplied lambdas; `set`-defined
  functions are not unfolded by `show` — use `rw [hNdef]` then
  `simp only []` to beta-reduce; `field_simp` sometimes closes the
  goal alone (a following `ring` then errors "no goals"), and can
  leave compound inverses `ring` cannot factor — case-split on the
  vanishing denominator point instead; `Nat.cast_one` may be needed
  at `h₁eq` (`↑1` vs literal `1`).
- **F3a PROVED (Dec 9, ~15:20 CST).** `lake build` exit 0
  (log `/tmp/pd24.log`). `LFunction_ne_zero_of_rect_not_pole`
  (L ≠ 0 at a point of the closed rectangle not in `perronPoles`,
  needs `havoid`, rect bounds, `z ∉ perronPoles`; cases: Re ≤ 0 via
  F1c — trivial zeros in the rect are exactly trivial poles or 0/-1,
  integer bounds `2n ≤ M` / `2n+1 ≤ M` from `Re ≥ -(M+1/2)` via
  real-cast + `exact_mod_cast` + omega; 0 < Re < 1 via LZeros +
  `havoid` (gives `|z.im| < T`, hence in `zerosInRect`); Re ≥ 1 via
  `LFunction_ne_zero_of_one_le_re`) and `poleFactor_of_mem`
  (per-pole factorization at every `ρ ∈ perronPoles χ M T`, by case
  split: nontrivial image / trivial poles even-odd / {0,-1} ×
  even-odd). Lessons: `perronPoles = (image ∪ trivial) ∪ {0,-1}`,
  so trivial-pole membership is
  `mem_union_left _ (mem_union_right _ hmem)`; `Complex.neg_zero`
  / `Complex.neg_one` do NOT exist — use `neg_zero` / drop;
  `zerosInRect` membership is `(⟨z, hLZ⟩ : LZeros χ) ∈ zerosInRect χ T`.
- **F3b assembly PROVED — `perronPoleData_of_primitive` (Dec 9,
  ~15:27 CST).** `lake build ExplicitFormulaCore.PoleData` exit 0
  (log `/tmp/pd32.log`), 0 sorry text in the file
  (`grep -c sorry` = 0). Assembled `g z = if hz : z ∈ S then
  f z hz z - ∑ σ ∈ S.erase z, pp σ z else f z - ∑ ρ ∈ S, pp ρ z`
  (`S = perronPoles χ M T`, `f` the per-pole `F2` function chosen by
  `Classical.choose` via a `let` + `have hf`), and proved the three
  `perronPoleData` components: continuity on the closed rectangle
  (at a pole, `g =ᶠ[𝓝 ρ] (f_ρ - Σ_{σ≠ρ} pp σ)` via a ball avoiding
  `S.erase ρ` + the F2 eventuallyEq + `Finset.add_sum_erase` +
  `linear_combination -hFw - hsum`; off poles, `g =ᶠ f - Σ pp` and
  `f` differentiable via the classification lemma),
  differentiability on the open rectangle minus poles (same local
  identity + `differentiableAt_perronIntegrand` +
  `differentiableAt_sum_perronPrincipalPart`), and the identity
  `f z = g z + Σ pp z` off poles (`sub_add_cancel`).
  Helpers proved: `differentiableAt_perronPrincipalPart` (pp σ
  differentiable at `z ≠ σ`, via `DifferentiableAt.zpow` with the
  exponent implicit — do NOT pass it explicitly),
  `differentiableAt_sum_perronPrincipalPart` (via
  `DifferentiableAt.fun_sum`, NOT `DifferentiableAt.sum` — the
  latter's Pi-sum form does not unify with the lambda form).
  Axiom probe (`/tmp/probe2.log`, `lake env lean /tmp/probe2.lean`,
  exit 0): ALL 25 theorems in `PoleData.lean` depend only on
  `[propext, Classical.choice, Quot.sound]`, zero sorryAx —
  including `perronPoleData_of_primitive`.
  Lessons: `choose` introduces the function as an inaccessible
  fvar (`f✝`) that does NOT match source references to the name —
  use an explicit `let f := fun ρ hρ => Classical.choose ...` +
  `have hf := Classical.choose_spec ...` instead; `set` does NOT
  abstract occurrences hidden inside an unfolded def
  (`perronPoleData χ x M T` contains no syntactic `perronPoles`),
  but after `refine` unfolds the def the goal already shows `S`;
  `ContinuousAt`/`DifferentiableAt` `.sub` in term mode produce the
  Pi-sub form, which does not match the lambda form — use
  `refine ContinuousAt.sub ?_ ?_` / `DifferentiableAt.sub ?_ ?_`
  in tactic mode so `?f`/`?g` unify from the goal;
  `DifferentiableAt.congr` does not exist — use
  `DifferentiableAt.congr_of_eventuallyEq` (note the eventuallyEq
  direction: `f₁ =ᶠ f`); `ContinuousAt.congr` exists;
  `subst h` with `h : w = z₀` eliminates `z₀`, not `w` — use
  `subst w`; `Metric.eventually_nhds_iff_ball` gives
  `∀ y, y ∈ ball → p y` with `y` EXPLICIT;
  `Finset.add_sum_erase` takes the Finset first
  (`Finset.add_sum_erase S f h`);
  `dif_neg`/`dif_pos`/`Set.mem_diff` are deprecated — use
  `dite_eq_right`/`dite_eq_left`/`Set.mem_sdiff`.
  **Stage F DONE. `perronPoleData` is now proved for primitive
  `χ ≠ 1` (scope: primitive only; false for χ = 1 / imprimitive).**
  Downstream: `rectangleResidueIdentity_of_poleData` (already in
  `RectanglePoles.lean`) now applies unconditionally for primitive
  `χ ≠ 1` given `havoid`; the remaining explicit-formula work is
  the Perron assembly in `ExplicitFormula.lean` / `Residue.lean`
  (parallel burner).
