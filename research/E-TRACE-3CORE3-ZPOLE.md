# E-TRACE-3CORE3-ZPOLE — burner B4, (Rζ) `zetaRectangleResidueIdentity` (Dec 9, 2026)

Repo `~/workspace/erdos-cook/grh-conditional/explicit-formula-core`, HEAD ea09cd8,
branch `3core-2/exp2-assembly`. Toolchain Lean v4.35.0-rc2, Mathlib rev 0653561.
New file only: `ExplicitFormulaCore/ZetaPoleData.lean` (+ this trace). No existing
file touched, no git commands.

## Plan (mirrors Stage E/F at χ = 1, ζ-specific pole data)

Defs: `zetaPerronTrivialPoles`, `zetaPerronPoles` (nontrivial image ∪
trivial ∪ {0,-1,1}), `zetaPerronResidue` (1: x/2; 0: -(ζ'/ζ)(0); -1:
(ζ'/ζ)(-1)/x; nontrivial: -zeroSumMultTerm; else uniform trivial formula),
`zetaPerronPrincipalPart` (simple pole only — no double coeff at ζ),
`zetaPerronPoleData` (mirror of `perronPoleData`).

Pieces:
- E2-ζ: interior, pp continuity, pp boundary integral (single-pole
  `boundary_rect_inv_sub_eq_two_pi_I`), residue values, residue sum
  (= x/2 + `zetaArchimedeanResidue` − zero sum), rectangle identity via
  `rectBoundaryIntegral_eq_two_pi_I_of_principalParts` (Rectangle.lean ~348).
- F2-ζ pole factors (∃ h differentiable, f − pp =ᶠ[≠] h):
  * s=1 via `zetaPoleRemoved` (entire, value 1 at 1): H = g'/g analytic at 1,
    (ζ'/ζ) = H − 1/(·−1) off 1 (ζ≠0 near 1 from `riemannZeta_residue_one`),
    f − pp₁ = dslope K 1 − H·K.
  * s=0 via `poleFactor_zero_of_odd` mirror (ζ(0)=-1/2≠0, Mathlib
    `riemannZeta_zero`); s=-1 via `poleFactor_neg_one_of_even` mirror
    (ζ(-1)≠0 from the ζ classification below, not a value lemma — no
    Mathlib `riemannZeta_neg_one` found).
  * trivial -2k (k≥1): order 1 adapting TrivialZeros F1d — reuses
    `gammaFactor_inv_eventuallyEq_mul_even` (χ.Even only), ξ≠0 at s₀ via
    `completedRiemannZeta_one_sub` + Re≥1 nonvanishing, ζ(-2n)=0 via
    `LFunction_eq_completed_div_gammaFactor` with Or.inl (s₀≠0).
  * nontrivial: bridge adapting TrivialZeros F2 — order≠⊤ via
    `zetaPoleRemoved` (entire) identity principle + ζ(2)=π²/6≠0
    (the χ≠1 ball argument fails: the ball about 2 contains s=1 where
    ζ is not analytic); multiplicity via `zetaLZeroMultiplicity_eq_divisor_ball`.
- F3-ζ assembly mirroring `perronPoleData_of_primitive` (choose/let,
  `Finset.add_sum_erase`), with ζ classification for Re≤0
  (ξ≠0 via FE as above; γ≠0 off trivial points).

## Status log
- (chunk 1) E2-ζ PROVED: defs, `zetaPerronPoles_interior`,
  `zetaPerronPrincipalPart_continuousOn`,
  `zetaPerronPrincipalPart_boundary_integral`, residue values
  (at 1 / 0 / -1 / nontrivial / trivial), `zetaPerronResidue_sum`.
  `lake env lean` exit 0. Fixes: `{0,-1,1}` sum-insert side goals
  (explicit `∉` proofs + `add_assoc`); `T` linter warning at line 65
  (cosmetic, in `zetaPerronResidue` — `T` unused there? check later).
- (chunk 3) F2-ζ PROVED: `analyticAt_logDeriv_zeta`, `zeta_ne_zero_zero`,
  `zeta_ne_zero_neg_one` (via the Re≤0 classification — no value lemma
  needed), `poleFactor_simple_zeta` (ζ version of `poleFactor_simple`),
  `poleFactor_nontrivialZero_zeta`, `poleFactor_trivial_zeta`,
  `poleFactor_zero_zeta`, `poleFactor_neg_one_zeta`,
  `poleFactor_one_zeta` (via `zetaPoleRemoved`, H = g'/g analytic at 1,
  ζ≠0 near 1 from `riemannZeta_residue_one`; the task's suggested
  zetaReg factorisation was NOT used — the pole-removed route is the
  correct one, since (ζ'/ζ) = H − 1/(·−1)), `poleFactor_of_mem_zeta`.
  `lake env lean` exit 0. Fixes: trivial-zero `hρone` via real parts
  (the cast-equality attempt was wrong); `EventuallyEq` goals need a
  `show ∀ᶠ …` before `Metric.eventually_nhds_iff_ball`.
- (chunk 4) F3-ζ + (Rζ) PROVED: `LFunction_one_ne_zero_of_rect_not_pole`,
  `differentiableAt_zetaPerronPrincipalPart` /
  `differentiableAt_sum_zetaPerronPrincipalPart`,
  `zetaPerronPoleData_of`, and the main theorem
  `zetaRectangleResidueIdentity_of_zetaPoleData : zetaRectangleResidueIdentity`.
  AUTHORITATIVE CHECK: `lake build ExplicitFormulaCore.ZetaPoleData`
  exit 0 ("Build completed successfully (3756 jobs)"), no lock contention.
  `#print axioms` (probe `/tmp/zprobe_axioms.lean`, exit 0): all 11 probed
  theorems — including the main theorem and `zetaPerronPoleData_of` —
  depend only on [propext, Classical.choice, Quot.sound], zero sorryAx.
  `grep -c sorry|admit` in the file = 0; no `axiom` text. GRH nowhere.
- Cosmetic only: two unused-variable linter warnings (`T` in
  `zetaPerronResidue` — genuinely unused there, kept for interface
  uniformity with `perronResidue`; `hM` in `zetaPerronPoleData_of`).
  No git commands run; no existing file touched.

## Verdict

(Rζ) PROVED, unconditionally given the avoidance hypothesis.
`ExplicitFormulaCore/ZetaPoleData.lean` (~1500 lines) proves
`zetaRectangleResidueIdentity` exactly as stated in `ZetaResidue.lean`,
via ζ-specific pole data (poles {nontrivial zeros} ∪ {-2k} ∪ {0,-1,1},
all simple; residues x/2 at 1, -(ζ'/ζ)(0) at 0, (ζ'/ζ)(-1)/x at -1,
-trivialZeroTerm/-zeroSumMultTerm elsewhere). The root module does NOT
yet import `ZetaPoleData` (burner may not touch existing files) — the
coordinator wires it in. Nothing is blocked; no fragment was shipped.
- (chunk 2) F1-ζ + bridges PROVED: `completedLFunction_one_ne_zero_of_re_nonpos`
  (FE `completedRiemannZeta_one_sub` + Re≥1 nonvanishing),
  `riemannZeta_ne_zero_of_re_nonpos_of_not_trivial`,
  `riemannZeta_eq_zero_of_trivial`, `analyticOrderAt_LFunction_one_trivial`
  (order 1 at -2n, n≥1), `analyticOrderAt_LFunction_one_nontrivialZero`
  (bridge via `zetaPoleRemoved` + ζ(2)=π²/6). `lake env lean` exit 0.
  Fixes: no `DifferentiableAt.analyticAt` in this Mathlib rev — `hξA` via
  `DifferentiableOn.analyticAt` on a ball of radius 1 about s₀ (avoids 0,1);
  `analyticOn_riemannZeta s hs` already *is* `AnalyticAt` (no `.analyticAt`);
  `ρ₀.2.1` is the `LFunction = 0` conjunct — `0 < Re` is `ρ₀.2.2.1`,
  `Re < 1` is `ρ₀.2.2.2`; `norm_num` alone closed `zetaPoleRemoved 2 ≠ 0`.
