# Perron assembly notes (3CORE-2)

Burner 3CORE-2, Dec 8–9, 2026. Assembly file:
`ExplicitFormulaCore/PerronAssembly.lean`
(`smoothedPerron_conditional`, sorry-free, conditional on P1'/P2'/P3').

## 1. `mellinInv_mellin_eq` — exact signature used (firsthand)

From `Mathlib/Analysis/MellinInversion.lean` (Mathlib rev `0653561`),
ROOT namespace — there is no `namespace` in that file, so the
`Complex.mellinInv_mellin_eq` cited in the `Spec.lean` docstring does
not exist under that name:

```lean
theorem mellinInv_mellin_eq (σ : ℝ) (f : ℝ → E) {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f σ) (hFf : VerticalIntegrable (mellin f) σ)
    (hfx : ContinuousAt f x) :
    mellinInv σ (mellin f) x = f x
```

with `E` a `NormedAddCommGroup` + `NormedSpace ℂ E` + `CompleteSpace E`
(`E = ℂ` here). Note the arguments are `σ : ℝ` (coerced to `ℂ` inside
`MellinConvergent` / `VerticalIntegrable`), and the conclusion is the
plain equality `mellinInv σ (mellin f) x = f x` — no `1/(2π)` factor
visible at this level; it lives inside the definition of `mellinInv`.

## 2. `mellinInv` — identity form used

From `Mathlib/Analysis/MellinTransform.lean`:

```lean
def mellinInv (σ : ℝ) (f : ℂ → E) (x : ℝ) : E :=
  (1 / (2 * π)) • ∫ y : ℝ, (x : ℂ) ^ (-(σ + y * I)) • f (σ + y * I)
```

So `mellinInv σ g x = (1/(2π)) • ∫ y, x ^ (-(σ + y·i)) • g (σ + y·i)`
with a REAL scalar `(1/(2π)) •` (converted to complex multiplication
in the assembly via `Complex.real_smul`). The assembly uses the
definition directly (`unfold mellinInv`), NOT `mellinInv_eq_fourierInv`
— the Fourier route is unnecessary; the definition already has the
`(1/2π) ∫` shape, and the only extra step is the `t ↦ -t`
substitution (`MeasureTheory.Measure.integral_comp_mul_left` at
`a = -1`). Note the NEGATIVE exponent `x ^ (-(σ + y·i))`: the classical
`x ^ s` in the Perron formula appears only after that substitution.

## 3. P2 bridging status — NEEDS BRIDGING LEMMA (and a σ correction)

`chebPsiSmooth_norm_le` (`‖chebPsiSmooth χ x‖ ≤ x * log x` for `x ≥ 1`)
does NOT directly give `MellinConvergent (chebPsiSmooth χ) 2` — and
that statement is in fact FALSE (see §5). What it does give, together
with `chebPsiSmooth_eq_zero_of_lt_one` (`f = 0` for `x < 1`), is
`MellinConvergent` at `σ = -2`. The exact bridging lemma needed:

```lean
theorem mellinConvergent_chebPsiSmooth_neg_two (χ : DirichletCharacter ℂ N) :
    MellinConvergent (chebPsiSmooth χ) ((-2 : ℝ) : ℂ)
```

Proof sketch (elementary; no number theory beyond the two proved
inputs): `MellinConvergent` at `σ = -2` is integrability of
`t ^ (-3) • f t` on `(0, ∞)`. Split `(0, ∞) = (0, 1) ∪ (1, ∞)`:
on `(0, 1)` the integrand is `0` (`f = 0` there); on `(1, ∞)`,
`‖t ^ (-3) • f t‖ = t ^ (-3) * ‖f t‖ ≤ t ^ (-2) * log t ≤ t ^ (-3/2)`,
using `chebPsiSmooth_norm_le` and `log t ≤ √t` for `t ≥ 1`
(`log t = 2 log √t ≤ 2 (√t - 1)`, from `Real.log_sqrt` +
`Real.log_le_sub_one_of_pos`), and `t ^ (-3/2)` is integrable on
`(1, ∞)` (`integrableOn_Ioi_rpow_of_lt`). Cleanest Mathlib route:
`mellinConvergent_of_isBigO_rpow` with `a = -3/2`, `b = -3`,
`s = ((-2 : ℝ) : ℂ)`, local integrability from P4
(`ContinuousOn.locallyIntegrableOn` from `continuous_chebPsiSmooth`).
Status: **PROVED in `PerronAssembly.lean`** as
`mellinConvergent_chebPsiSmooth_neg_two` (plus helper
`log_le_two_mul_sqrt`); `lake env lean` exit 0, 8.2s, no warnings;
axioms `[propext, Classical.choice, Quot.sound]` only. The conditional
theorem therefore takes only the TWO hypotheses P1' and P3'.

## 4. Mismatch: what the assembly needs vs what P1/P3 target

**LOUD MISMATCH — the brief's P1/P3 forms are false for Mathlib's
`mellin` and must be corrected before the P1/P3 burners start.**
The decomposition doc (`research/PERRON-DECOMPOSITION.md`, Assembly
section) and the brief state:

* P1: `mellin (chebPsiSmooth χ) s = -(L'/L)(s) / (s * (s + 1))` for
  `1 < s.re`;
* P3: `VerticalIntegrable (mellin (chebPsiSmooth χ)) 2`;
* P2: `MellinConvergent (chebPsiSmooth χ) 2`.

All three are wrong, for one reason: with Mathlib's convention
`mellin f s = ∫ t ^ (s - 1) • f t` over `(0, ∞)` and
`‖chebPsiSmooth χ t‖ ~ t`, the Mellin integral converges absolutely
only for `Re s < -1`. At `σ = 2` the integrand is `~ t ^ 2` at `∞`,
so `MellinConvergent ... 2` is false; and for `Re s > 1` the Bochner
integral is the junk value `0` while the claimed right-hand side is
nonzero, so the P1 identity is false as an identity of the integral.

What the assembly actually needs (and what `PerronAssembly.lean`
takes as hypotheses):

* **P1'**: `∀ s : ℂ, s.re < -1 → mellin (chebPsiSmooth χ) s =
  -(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`.
  Kernel check: `∫_n^∞ t ^ (s-1) (1 - n/t) dt = n ^ s / (s * (s - 1))`
  for `Re s < 0`; summing with absolute convergence at `Re s < -1`
  gives `∑ Λχ(n) n ^ s / (s (s-1)) = (-(L'/L)(-s)) / (s (s-1))`.
* **P3'**: `Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ)`.
  (Same proof shape as the brief's P3 sketch — uniform `|L'/L|`
  bound at `Re = 2` plus `1/|(2+it)(3+it)| ≲ 1/(1+t²)` — but applied
  to the P1' formula at `s = -2 + it`, where `-(L'/L)` is evaluated
  at `2 - it`.)
* **P2'**: `MellinConvergent (chebPsiSmooth χ) ((-2 : ℝ) : ℂ)` (see §3).

The assembly inverts at `σ = -2` and substitutes `t ↦ -t`, which
recovers EXACTLY the `Spec.smoothedPerron` statement — the spec
statement itself needs no change; it is the correct classical formula.
Only the side conditions in the decomposition doc are wrong.

Consequences for the P1 burner: the `hasSum_mellin` interchange must
be done at `Re s < -1` (kernel integral `n ^ s / (s (s-1))`), NOT at
`Re s > 1`. For the P3 burner: the vertical line is `Re s = -2` for
`mellin f`, with `L'/L` evaluated on `Re s = 2` (conjugated).
P4 (`continuous_chebPsiSmooth`) is used exactly as proved — no change.

## 5. Why σ = 2 fails, in one line

`ψ_smooth(t) ~ t/2` for `χ = 1`, so `t ^ (σ-1) • ψ_smooth(t) ~ t ^ σ`
at `∞`; integrable iff `σ < -1`. The decomposition doc's P2 sketch
("behaves like `t * log t` near `0`") looked only at the `t → 0` end,
where the function is identically `0` anyway; the `t → ∞` end is the
binding constraint, and it forces `σ < -1`.

## 6. Lean check status

- `lake env lean ExplicitFormulaCore/PerronAssembly.lean`: **EXIT 0**,
  8.2s, no errors, no warnings (final form with the P2' bridge folded
  in; earlier conditional-only form also exit 0, 8.3s).
- `lake build ExplicitFormulaCore.PerronAssembly`: exit 0 (olean built).
- Axiom audit (`#print axioms`): `mellinConvergent_chebPsiSmooth_neg_two`
  and `smoothedPerron_conditional` both depend only on
  `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no custom axioms.
- No `sorry` / `admit` / custom axioms anywhere in the file
  (verified by grep; the only conditionality is the two hypotheses
  `hP1`, `hP3` as arguments).
- Setup note: the project's own oleans had to be built first
  (`lake build`, 55.8s); `lake env lean` on the file alone fails with
  `unknown module prefix 'ExplicitFormulaCore'` until then. The
  manifest-out-of-date warning is benign; `lake update` was NOT run.
- Nothing committed or pushed, per the brief update; files are in the
  working tree for the coordinator.
