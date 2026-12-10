import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Meromorphic.Divisor

/-!
# Explicit-formula core — basic definitions and first proved pieces

Burner 3CORE (Dec 8, 2026). Status: **proved pieces, sorry-free**.

This file is the bottom of the core library: the definitions every lane
imports (`ψ(x, χ)`, the smoothed sum, the zero set) and the first proved
lemmas. The target theorems that are NOT proved yet live in `Spec.lean`
(sorry-marked, honestly labeled) — never in this file.

Direction (Sven, Dec 8): "A few thousand lines is nothing we have done
millions." The target is the COMPLETE core, not the largest provable
fragment. See `research/CORE-INVENTORY.md` for the Mathlib inventory and
the dependency order.

GRH honesty: nothing in this file assumes GRH. The GRH hypotheses are
stated here (as `Prop` definitions, moved verbatim from `Spec.lean` Dec 9,
2026, so that `ZeroSum.lean` can use them without an import cycle) and
enter only as explicit hypotheses in `Spec.lean`.
-/

open ArithmeticFunction in
/-- The Chebyshev function for a Dirichlet character: `ψ(x, χ) =
∑_{n ≤ x} Λ(n) χ(n)`. Mathlib has no `chebyshevPsi` (verified Dec 8), so
the core defines it. -/
noncomputable def chebPsi {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)

open ArithmeticFunction in
/-- The smoothed Chebyshev function, weight `(1 - n/x)` (Bach's
smoothing, MTT16 Lemma 1). The explicit formula is cleanest for this
smoothing: its Mellin kernel is `1/(s(s+1))`. -/
noncomputable def chebPsiSmooth {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- The nontrivial zeros of `L(s, χ)`: zeros in the critical strip.
(Moved verbatim from `Spec.lean`, Dec 9, 2026, to break the import cycle:
`ZeroCounting.lean` needs `LZeros` but `Spec.lean` needs `ZeroCounting`.
Same name, same namespace, same statement text.) -/
def LZeros (χ : DirichletCharacter ℂ N) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- GRH, nonvanishing form (grh-compact `DirichletLNonvanishingRightOfHalf`).
No zero of any Dirichlet `L`-function with `Re s > 1/2` (except the pole
of the principal character at `s = 1`).
(Moved verbatim from `Spec.lean`, Dec 9, 2026, to break the import cycle:
`ZeroSum.lean` needs `GRHZerosOnLine` but `Spec.lean` needs `ZeroSum`.
Same name, same namespace, same statement text.) -/
def GRHNonvanishing : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- GRH, zero-location form (grh-compact `DirichletLZerosOnLine`). Every
zero in the critical strip lies on `Re s = 1/2`. Follows from
`GRHNonvanishing` + the functional equation (proved in grh-compact's
`New.zeros_on_line`).
(Moved verbatim from `Spec.lean`, Dec 9, 2026 — see `GRHNonvanishing`
above.) -/
def GRHZerosOnLine : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

omit [NeZero N] in
/-- `ψ(x, χ) = 0` for `x < 1`: the sum is empty. -/
theorem chebPsi_eq_zero_of_lt_one (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : x < 1) :
    chebPsi χ x = 0 := by
  unfold chebPsi
  have h : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [h]
  simp

omit [NeZero N] in
/-- The smoothed sum is `0` for `x < 1`. -/
theorem chebPsiSmooth_eq_zero_of_lt_one (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : x < 1) :
    chebPsiSmooth χ x = 0 := by
  unfold chebPsiSmooth
  have h : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [h]
  simp

/-- (C1) from the Bach decomposition: if `ρ` lies on the critical line,
`|x^ρ| = √x` for `x > 0`. Pure complex arithmetic — the only place the
GRH import enters the zero-sum estimate, and it enters only through the
hypothesis `ρ.re = 1/2` (discharged by `LFunction_eq_zero_re` from the
import). The 985 file `ZeroAbsPow.lean` states the same lemma
(written-only); this is the proved copy for the shared core. -/
theorem zero_abs_pow {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ, Real.sqrt_eq_rpow]

/-- Multiplicity of `ρ` as a zero of `L(s, χ)`: the divisor of
`LFunction χ` at `ρ` (the order of vanishing; `0` off the zero set).
The residue theorem weights each zero by this multiplicity, while
the proved (Z) bound `zeroSum_tsum_bound_aux` sums each distinct
zero once — the gap between the two is the multiplicity lemma.
(Moved verbatim from `SmoothedBound.lean`, Dec 9, 2026, to break the
import cycle: `Spec.lean` needs `LZeroMultiplicity` for the
multiplicity-weighted `explicitFormula_truncated`, but
`SmoothedBound.lean` imports `Spec.lean`. Same name, same namespace,
same statement text.) -/
noncomputable def LZeroMultiplicity (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℤ :=
  MeromorphicOn.divisor (DirichletCharacter.LFunction χ) Set.univ ρ

/-- The negative logarithmic derivative of `LFunction χ` is the Dirichlet
series of `Λ` twisted by `χ`, for `Re s > 1`. This is Mathlib's
`LSeries_twist_vonMangoldt_eq` transported from `LSeries` to `LFunction`
via `LFunction_eq_LSeries` / `deriv_LFunction_eq_deriv_LSeries`. The
statement is written in exactly the twist lemma's form (`-deriv / L`
and the pointwise product of the two coefficient functions) so the
transport is a rewrite plus `exact`. -/
theorem neg_logDeriv_LFunction_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = LSeries ((fun n : ℕ => (χ n : ℂ)) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm

end ExplicitFormulaCore
