# Explicit-formula core — Mathlib inventory (Burner 3CORE, Dec 8, 2026)

Checked firsthand against Mathlib rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`
(the rev pinned by the erdos-820 scaffold's lakefile; toolchain
`leanprover/lean4:v4.35.0-rc2`). All paths are under
`.lake/packages/mathlib/Mathlib/` in the erdos-514 project checkout.

**Direction change (Sven, Dec 8): "A few thousand lines is nothing we have
done millions."** The scale cap is dropped: the target is the COMPLETE core,
not "the largest provable fragment". This inventory corrects the two earlier
specs (`ExplicitFormulaGap.md`, `BACH-DECOMPOSITION.md`) in several places —
Mathlib has MORE than those specs recorded.

## 1. What Mathlib HAS (verified by grep + reading the statements)

| Item | Location | Exact content |
|---|---|---|
| Dirichlet characters | `NumberTheory/DirichletCharacter/Basic.lean` (+ `Bounds`, `GaussSum`, `Orthogonality`) | `DirichletCharacter ℂ N`, `IsPrimitive`, `Even`/`Odd`, orthogonality, Gauss sums |
| `LFunction χ s` | `NumberTheory/LSeries/DirichletContinuation.lean:61` | `DirichletCharacter.LFunction χ s := ZMod.LFunction χ s`; `LFunction_eq_LSeries` for `1 < re s`; `deriv_LFunction_eq_deriv_LSeries`; `differentiableAt_LFunction` (except `s = 1, χ = 1`); `differentiable_LFunction` for `χ ≠ 1` |
| Functional equation | `DirichletContinuation.lean:284` | `completedLFunction_one_sub` for primitive `χ`: `completedLFunction χ (1 - s) = ...` (via `rootNumber`, `gammaFactor`); `completedLFunction` differentiable everywhere (`differentiable_completedLFunction` for `χ ≠ 1`); `LFunction_eq_completed_div_gammaFactor` |
| Nonvanishing at `Re s = 1` | `NumberTheory/LSeries/Nonvanishing.lean:387,400` | `LFunction_ne_zero_of_re_eq_one`, `LFunction_ne_zero_of_one_le_re` |
| `-L'/L` as a Dirichlet series | `NumberTheory/LSeries/Dirichlet.lean:407` | `LSeries_twist_vonMangoldt_eq : L (↗χ * ↗Λ) s = -deriv (L ↗χ) s / L ↗χ s` for `1 < s.re`; also `LSeries_vonMangoldt_eq` for ζ; `LSeriesSummable_twist_vonMangoldt` |
| `L`-series differentiation | `NumberTheory/LSeries/Deriv.lean` | `LSeries_deriv`, `LSeriesSummable_logMul_of_lt_re`, `LSeries_iteratedDeriv`, `LSeries_analyticOnNhd` |
| Mellin transform + inversion | `Analysis/MellinTransform.lean`, `Analysis/MellinInversion.lean` | `mellin`, `mellinInv`, `MellinConvergent`, `mellinInv_mellin_eq` (Mellin inversion, proved via Fourier inversion), `mellin_eq_fourier`; plus `NumberTheory/LSeries/MellinEqDirichlet.lean` (`hasSum_mellin` — Dirichlet series as Mellin transforms) |
| Jensen's formula | `Analysis/Complex/JensenFormula.lean` | `AnalyticOnNhd.circleAverage_log_norm`, `MeromorphicOn.circleAverage_log_norm`, `AnalyticOnNhd.sum_divisor_le`, counting-function finsum identities — the foundation for zero counting |
| Zeros of ζ: discreteness | `NumberTheory/LSeries/ZetaZeros.lean` | `isDiscrete_riemannZetaZeros`, `IsCompact.inter_riemannZetaZeros_finite` (ζ only) |
| Zeros of analytic functions: isolated | `Analysis/Analytic/IsolatedZeros.lean` | `eventually_eq_zero_or_eventually_ne_zero` (analytic ⇒ zeros isolated or identically zero) |
| Log-derivative of ζ as a zero sum | `NumberTheory/LSeries/RiemannZetaLogDeriv.lean:32` | `logDeriv_riemannZeta_one_sub` (partial-fractions form for ζ) |
| Dirichlet's theorem / PNT for APs | `NumberTheory/LSeries/PrimesInAP.lean` | `LSeries_residueClass_eq`, Dirichlet's theorem on primes in APs |
| `‖x^ρ‖ = x^{Re ρ}` | `Analysis/SpecialFunctions/Pow/Real.lean:338` | `Complex.norm_cpow_eq_rpow_re_of_pos : 0 < x → ‖(x : ℂ) ^ y‖ = x ^ y.re` (the 985 docstring cited the wrong name `abs_cpow_eq_rpow_re_of_pos` — it does not exist at this rev) |
| `√x = x^{1/2}` | `Analysis/SpecialFunctions/Pow/Real.lean:986` | `Real.sqrt_eq_rpow` |

## 2. What Mathlib does NOT have (verified by grep: zero hits)

| Item | Status | Consequence |
|---|---|---|
| `chebyshevPsi` / `ψ(x, χ)` | **MISSING** — no `chebyshevPsi` anywhere in `NumberTheory/` | The core must define `ψ(x, χ)` itself (finite sum over `Λ(n)χ(n)`); see `ExplicitFormulaCore/Basic.lean` |
| Perron formula | **MISSING** — no Perron formula in Mathlib | Must be built. Route: Mellin inversion (`mellinInv_mellin_eq`, exists) + `hasSum_mellin` (exists) — no residue theorem needed for this route |
| Residue theorem | **MISSING** — no `residue` theorem in `Analysis/` or `MeasureTheory/Integral/` | The contour-shift route (shift to `Re s = 1/2`, pick up residues) cannot start from a residue theorem; it must be built from Cauchy's integral formula, or avoided via the Mellin route |
| Zero counting `N(T, χ)` | **MISSING** — no counting function for `L`-zeros (ζ or Dirichlet); `ZetaZeros.lean` has only discreteness/finiteness-in-compacts for ζ | Must be built from Jensen's formula (`circleAverage_log_norm`, exists) + a bound on `log|L|` on the circle; the argument-principle step is the work |
| Argument principle (as a counting tool) | **MISSING** as a ready lemma | The Jensen route gives zero counts directly (Jensen's formula IS a counting identity), so this is not a separate blocker |
| Explicit formula for `ψ(x, χ)` | **MISSING** | The target of the whole core |
| Zero-density / `N(T, χ) ≪ T log (qT)` | **MISSING** | Target theorem of the core (unconditional — needs no GRH) |
| `L`-function log-derivative as a zero sum (Dirichlet case) | **MISSING** (ζ case exists: `logDeriv_riemannZeta_one_sub`) | Needed for the Hadamard-product route to the explicit formula; the Mellin route avoids it |

## 3. Corrections to the earlier specs

1. **Functional equation: EXISTS in usable form.** `ExplicitFormulaGap.md` said
   "functional equation in usable form (VERIFY — not checked)". Verified:
   `completedLFunction_one_sub` + `differentiable_completedLFunction` +
   `LFunction_eq_completed_div_gammaFactor` are all in
   `DirichletContinuation.lean`.
2. **Mellin inversion: EXISTS.** `BACH-DECOMPOSITION.md` said "no Perron
   formula in `Mathlib/NumberTheory/`; only the `MellinEqDirichlet`
   identity". True for Perron, but `Analysis/MellinInversion.lean` has the
   full Mellin inversion theorem — the Perron formula is now a
   Mellin-inversion application away, not a from-scratch contour project.
3. **Jensen's formula: EXISTS.** Neither spec listed it. It is the foundation
   for zero counting.
4. **`‖x^ρ‖` lemma name corrected:** `Complex.norm_cpow_eq_rpow_re_of_pos`
   (not `abs_cpow_eq_rpow_re_of_pos`).
5. **`-L'/L` Dirichlet series: EXISTS.** `LSeries_twist_vonMangoldt_eq` —
   the log-derivative piece is already in Mathlib; the core needs only the
   `LFunction` (vs `LSeries`) wrapper, proved in `Basic.lean` this burn.

## 4. The GRH import (what the core takes as hypothesis)

The core does NOT depend on the `lsernau/grh-lean` package (different
toolchain: grh-compact pins `v4.35.0`, this core `v4.35.0-rc2`). Instead the
core takes the GRH content as explicit `Prop` hypotheses, restated in
Mathlib terms, copied verbatim from grh-compact's `src/Statements.lean`
(verified firsthand):

- `DirichletLNonvanishingRightOfHalf`: `∀ (N : ℕ) [NeZero N]
  (χ : DirichletCharacter ℂ N) (s : ℂ), 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
  DirichletCharacter.LFunction χ s ≠ 0`
- `DirichletLZerosOnLine`: `∀ (N : ℕ) [NeZero N]
  (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
  DirichletCharacter.LFunction χ s = 0 → s.re = 1/2`

The import itself (`grh-compact/src/Main.lean`) proves both from
`New.grh` (Alpöge's archive, independently compiled by Sutherland). The
wiring (import the package, discharge the hypotheses) is a separate step,
after the core is proved — the core's theorems are all stated as
`hypothesis → conclusion` so they are true regardless of how the hypothesis
is discharged. **Never claim ZFC-unconditional**: every core theorem using
GRH carries the hypothesis explicitly.

## 5. Dependency order for the build (revised)

```
(0) definitions: ψ(x,χ), smoothed ψ, zero set, N(T,χ)   [DONE this burn, Basic.lean]
(1) -L'/L = LSeries(Λχ) for LFunction                    [DONE this burn, Basic.lean]
(2) (C1) |x^ρ| = √x from zeros-on-line                   [DONE this burn, Basic.lean]
(3) smoothed Perron via Mellin inversion                 [SPEC, next: hasSum_mellin + mellinInv_mellin_eq]
(4) zero counting N(T,χ) ≪ T log(qT) via Jensen          [SPEC, next: circleAverage_log_norm + log|L| bound on circle]
(5) contour shift to Re s = 1/2 + zero-sum bound         [SPEC: needs (3)+(4)+GRH]
(6) truncated + full explicit formula for ψ(x,χ)          [SPEC: needs (3)+(5)]
(7) Bach Lemma 1 (3)(4), LLS input, Fan–Pollack input    [SPEC: needs (6)]
```

The two hard pieces are (3) and (4). (3) has both ingredients in Mathlib
already (Mellin inversion + Dirichlet-series-as-Mellin); the work is the
assembly + the `MellinConvergent` side conditions. (4) has Jensen in
Mathlib; the work is the circle bound on `log|LFunction χ|` (needs the
functional equation + Stirling-type gamma bounds — gamma bounds are the
unwritten part) and the Jensen-to-counting assembly.
