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

**CORRECTION Dec 9 (assembly burner, Lean-green): the `σ = 2` forms
below are FALSE for Mathlib's `mellin`.** `MellinConvergent f σ`
means `t ^ (σ - 1) • f t` integrable on `(0, ∞)`; for the smoothed sum
`‖f t‖ ~ t`, so at `σ = 2` the integrand is `~ t ^ 2` and is NOT
integrable, and for `Re s > 1` the Bochner integral is the junk value
`0`. The true forms are at **negative** `s`: P1′ identifies
`mellin (chebPsiSmooth χ) s` for `Re s < -1` (kernel
`n ^ s / (s * (s - 1))`, Dirichlet series at `-s`), P2′ is
`MellinConvergent` at `σ = -2` (PROVED in
`ExplicitFormulaCore/PerronAssembly.lean`), P3′ is
`VerticalIntegrable` at `σ = -2` (`L'/L` evaluated at `2 - it`), and
the assembly inverts at `σ = -2` then substitutes `t ↦ -t`, landing
exactly on `Spec.smoothedPerron` (whose statement needs no change).
The P1/P2/P3/Assembly sections below are corrected to these forms;
see `ExplicitFormulaCore/PerronAssembly.lean` (module docstring) and
`research/PERRON-ASSEMBLY-NOTES.md` §4–5.

## Why the smoothed sum (not the unsmoothed one)

`mellinInv_mellin_eq` needs `ContinuousAt f x`. The unsmoothed sum
`ψ(x, χ)` is a step function (jumps at integers), so Mellin inversion
at a jump point would give an average of one-sided limits, not the
value. The smoothed sum `∑ Λχ(n)(1 - n/x)` is continuous in `x`
(each term vanishes exactly where the term-count jumps), so inversion
applies directly. This is why Bach (and the core) use the smoothed sum.

## Sub-lemmas, in dependency order

### (P1) Mellin transform of the smoothed sum — CORRECTED FORM (P1′)

Statement: for `Re s < -1`,
`mellin (chebPsiSmooth χ) s = -(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`.

Ingredients (all in Mathlib):
- `Complex.hasSum_mellin` (`NumberTheory/LSeries/MellinEqDirichlet.lean`):
  if `F t = ∑_i a i * rexp (-p i * t)` then
  `mellin F s = ∑_i Gamma s * a i / p i ^ s`.
  The smoothed sum is NOT in exponential-kernel form, so (P1) needs one
  interchange computation first: for fixed `n`,
  `∫_{t=n}^∞ (1 - n/t) * t^(s-1) dt = n^s / (s * (s-1))` for `Re s < 0`
  (elementary calculus, `t = n·u` substitution), and the sum/integral
  interchange justified by absolute convergence at `Re s < -1`
  (`LSeriesSummable_twist_vonMangoldt` applied at `-s`, where
  `Re (-s) > 1`).
  Alternatively: write the smoothed sum as an integral of the step
  function and apply `hasSum_mellin` to the step function's Dirichlet
  series — either way, one interchange lemma, not a new theory.
- `neg_logDeriv_LFunction_eq` (proved in `Basic.lean` this burn):
  `-(L'/L)(-s) = LSeries (Λχ) (-s)` for `Re (-s) > 1`, i.e. `Re s < -1`.

CORRECTION (Dec 9): the earlier draft stated this at `Re s > 1` with
kernel `n^s / (s * (s + 1))` and `-(L'/L)(s)`. That identity is false
for Mathlib's `mellin` — the integral does not converge absolutely
there (see the status note above). The `σ = 2` classical formula is
recovered from P1′ by the change of variables `s ↦ -s`, which the
assembly performs as `t ↦ -t` in the inversion integral.

### (P2) `MellinConvergent (chebPsiSmooth χ) (-2)` — CORRECTED FORM (P2′), PROVED

Statement: the smoothed sum, as a function of `t`, is Mellin-convergent
at `σ = -2` — i.e. `t ^ (-3) • chebPsiSmooth χ t` is integrable on
`(0, ∞)`. PROVED Dec 9 in `ExplicitFormulaCore/PerronAssembly.lean`
(`mellinConvergent_chebPsiSmooth_neg_two`, via
`mellinConvergent_of_isBigO_rpow`), Lean green, exit 0, standard
axioms.

Proof sketch (elementary, no number theory beyond `Λ(n) ≤ log n`):
- `|chebPsiSmooth χ x| ≤ ∑_{n ≤ x} Λ(n) ≤ ∑_{n ≤ x} log n ≤ x * log x`
  for `x ≥ 1`, using `vonMangoldt_le_log` (in Mathlib, used at
  `Dirichlet.lean:386`) and `log n ≤ log x` for `n ≤ x`.
- Hence `t ^ (-3) * |chebPsiSmooth χ t| ≤ t ^ (-2) * log t` on
  `(1, ∞)`, integrable; near `0` the sum is `0` (proved in
  `Basic.lean`), and local integrability is P4 (continuity).
- This is the only place a Chebyshev-type bound is needed, and the
  crude `ψ(x) ≤ x log x` suffices — no PNT, no sharp Chebyshev.

CORRECTION (Dec 9): the earlier draft stated this at `σ = 2`. That is
false — at `σ = 2` the integrand is `~ t ^ 2` at `∞` (the smoothed sum
is `~ t / 2` for `χ = 1`). The convergence holds at `σ = -2`, and
that is what the assembly uses.

### (P3) `VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2)` — CORRECTED FORM (P3′)

Statement: `t ↦ mellin (chebPsiSmooth χ) (-2 + t·i)` is integrable on `ℝ`.

Proof sketch:
- By (P1′), on `Re s = -2` the Mellin transform is
  `-(L'/L)(-s) / (s(s-1))`, i.e. at `s = -2 + it` it is
  `-(L'/L)(2 - it) / ((-2 + it)(-3 + it))`.
- `|L'/L(2 - it)| ≤ ∑_n Λ(n)/n^2 < ∞` uniformly in `t`, from
  `LSeriesSummable_twist_vonMangoldt` + summability of norms
  (absolute convergence at `Re s = 2`).
- `1/|(-2+it)(-3+it)| ≤ C / (1 + t^2)`, integrable on `ℝ`.
- Product of a bounded function with an integrable one is integrable.

CORRECTION (Dec 9): the earlier draft stated this at `σ = 2` with
`-(L'/L)(s) / (s(s+1))`. The `σ = 2` form is false (same convergence
failure as P1/P2); the correct form is at `σ = -2` with `L'/L`
evaluated at `2 - it`.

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

`smoothedPerron` follows from `mellinInv_mellin_eq` at `σ = -2` applied
to `f = chebPsiSmooth χ`, using (P1′) to identify `mellin f`, (P2′)
(proved) for `MellinConvergent`, (P3′) for `VerticalIntegrable`, (P4)
for `ContinuousAt`, plus the substitution `t ↦ -t` in the inversion
integral, which turns the `σ = -2` form into the classical
`Re s = 2` formula in `Spec.smoothedPerron` (see
`ExplicitFormulaCore/PerronAssembly.lean`, `smoothedPerron_conditional`
— Lean green, exit 0, standard axioms). Note
`mellinInv_mellin_eq` lives in the ROOT namespace (there is no
`namespace` in `Mathlib/Analysis/MellinInversion.lean`); the
`Complex.mellinInv_mellin_eq` cited in the `Spec.lean` docstring does
not exist under that name. `mellinInv σ g x =
(1/2π) • ∫ y, x ^ (-(σ + y·i)) • g (σ + y·i)` — used directly via
`unfold mellinInv`, no Fourier route needed.

CORRECTION (Dec 9): the earlier draft said inversion at `σ = 2`.
That is false (see the status note); the assembly inverts at
`σ = -2`.

## What is NOT needed for (3)

- No residue theorem, no contour shifting (the shift to `Re s = 1/2`
  is piece (5), and it uses (3)'s output + the functional equation +
  zero counting, not a fresh contour argument).
- No GRH (Perron at `Re s = 2` is unconditional — absolute convergence).
- No zero counting, no `N(T, χ)`.
- No sharp Chebyshev bound (`ψ(x) ≤ x log x` suffices).
