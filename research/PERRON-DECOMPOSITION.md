# Piece (3): smoothed Perron via Mellin inversion — decomposition

Burner 3CORE (Dec 8, 2026). Target theorem: `smoothedPerron` in
`ExplicitFormulaCore/Spec.lean` — for `x ≥ 1`,
`chebPsiSmooth χ x = (1/2π) ∫ t, -(L'/L)(2+it) · x^(2+it) / ((2+it)(3+it))`.

This is the first hard piece of the core. It is decomposed below into
sub-lemmas, each with its exact Mathlib ingredients. No residue theorem
is needed anywhere: the route is Mellin inversion, and both ingredients
already exist in Mathlib.

**Status Dec 8:** (P2) proved in `ExplicitFormulaCore/Chebyshev.lean`
(`chebPsi_norm_le`, `chebPsiSmooth_norm_le`) and (P4) proved in
`ExplicitFormulaCore/Continuity.lean` (`continuous_chebPsiSmooth`) —
both Lean green, exit 0, zero warnings. Remaining: (P1), (P3),
then the assembly.

## Why the smoothed sum (not the unsmoothed one)

`mellinInv_mellin_eq` needs `ContinuousAt f x`. The unsmoothed sum
`ψ(x, χ)` is a step function (jumps at integers), so Mellin inversion
at a jump point would give an average of one-sided limits, not the
value. The smoothed sum `∑ Λχ(n)(1 - n/x)` is continuous in `x`
(each term vanishes exactly where the term-count jumps), so inversion
applies directly. This is why Bach (and the core) use the smoothed sum.

## Sub-lemmas, in dependency order

### (P1) Mellin transform of the smoothed sum

Statement: for `Re s > 1`,
`mellin (chebPsiSmooth χ) s = -(deriv (LFunction χ) s / LFunction χ s) / (s * (s + 1))`.

Ingredients (all in Mathlib):
- `Complex.hasSum_mellin` (`NumberTheory/LSeries/MellinEqDirichlet.lean`):
  if `F t = ∑_i a i * rexp (-p i * t)` then
  `mellin F s = ∑_i Gamma s * a i / p i ^ s`.
  The smoothed sum is NOT in exponential-kernel form, so (P1) needs one
  interchange computation first: for fixed `n`,
  `∫_{t=n}^∞ (1 - n/t) * t^(s-1) dt = n^s / (s * (s+1))` for `Re s < 0`
  (elementary calculus, `t = n·u` substitution), and the sum/integral
  interchange justified by absolute convergence at `Re s > 1`
  (`LSeriesSummable_twist_vonMangoldt`).
  Alternatively: write the smoothed sum as an integral of the step
  function and apply `hasSum_mellin` to the step function's Dirichlet
  series — either way, one interchange lemma, not a new theory.
- `neg_logDeriv_LFunction_eq` (proved in `Basic.lean` this burn):
  `-(L'/L)(s) = LSeries (Λχ) s` for `Re s > 1`.

### (P2) `MellinConvergent (chebPsiSmooth χ) 2`

Statement: the smoothed sum, as a function of `t`, is Mellin-convergent
at `σ = 2`.

Proof sketch (elementary, no number theory beyond `Λ(n) ≤ log n`):
- `|chebPsiSmooth χ x| ≤ ∑_{n ≤ x} Λ(n) ≤ ∑_{n ≤ x} log n ≤ x * log x`
  for `x ≥ 1`, using `vonMangoldt_le_log` (in Mathlib, used at
  `Dirichlet.lean:386`) and `log n ≤ log x` for `n ≤ x`.
- Hence `t^(σ-1) * |chebPsiSmooth χ t|` is integrable on `(0, ∞)` at
  `σ = 2` (behaves like `t * log t` near `0` after the change of
  variables in `MellinConvergent` — check the definition in
  `Analysis/MellinTransform.lean:45`).
- This is the only place a Chebyshev-type bound is needed, and the
  crude `ψ(x) ≤ x log x` suffices — no PNT, no sharp Chebyshev.

### (P3) `VerticalIntegrable (mellin (chebPsiSmooth χ)) 2`

Statement: `t ↦ mellin (chebPsiSmooth χ) (2 + t·i)` is integrable on `ℝ`.

Proof sketch:
- By (P1), on `Re s = 2` the Mellin transform is
  `-(L'/L)(s) / (s(s+1))`.
- `|L'/L(2 + it)| ≤ ∑_n Λ(n)/n^2 < ∞` uniformly in `t`, from
  `LSeriesSummable_twist_vonMangoldt` + summability of norms
  (absolute convergence at `Re s = 2`).
- `1/|(2+it)(3+it)| ≤ C / (1 + t^2)`, integrable on `ℝ`.
- Product of a bounded function with an integrable one is integrable.

### (P4) `ContinuousAt (chebPsiSmooth χ) x` for `x ≥ 1`

Statement: the smoothed sum is continuous in `x`.

Proof sketch: for `x` in a neighbourhood avoiding integers, the sum has
a fixed finite index set and each term `(1 - n/x)` is continuous. At an
integer `x = m`, the terms with `n = m` vanish (`1 - m/m = 0`) and the
terms with `n > m` are absent on both sides near `m` — more precisely,
write the sum as `∑_{n ≤ m} ... + ∑_{m < n ≤ x} ...` and note the second
sum is `0` at `x = m` and small nearby. A short `Finset.sum` continuity
argument; no analysis beyond continuity of `x ↦ 1 - n/x`.

### Assembly

`smoothedPerron` follows from `mellinInv_mellin_eq` at `σ = 2` applied
to `f = chebPsiSmooth χ`, using (P1) to identify `mellin f`, (P2) for
`MellinConvergent`, (P3) for `VerticalIntegrable`, (P4) for
`ContinuousAt`, plus the identity
`mellinInv 2 g x = (1/2π) ∫ t, g (2 + t·i)` (from `mellinInv_eq_fourierInv`
+ Fourier inversion, or directly from the definition of `mellinInv` in
`Analysis/MellinTransform.lean:96` — check which form is most convenient
when writing the proof).

## What is NOT needed for (3)

- No residue theorem, no contour shifting (the shift to `Re s = 1/2`
  is piece (5), and it uses (3)'s output + the functional equation +
  zero counting, not a fresh contour argument).
- No GRH (Perron at `Re s = 2` is unconditional — absolute convergence).
- No zero counting, no `N(T, χ)`.
- No sharp Chebyshev bound (`ψ(x) ≤ x log x` suffices).
