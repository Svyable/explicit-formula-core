import ExplicitFormulaCore.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit-formula core — the residue identity (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (residue). Status: **CONDITIONAL REDUCTION, not a full
proof** — see `research/E-TRACE-RES.md` for the trace and the exact
verdict. The corrected residue gap
`smoothedExplicitResidueGapCorrected χ` (the last remaining piece of
the exponent-2 smoothed bound for `χ ≠ 1`) is reduced here to two
exact analytic inputs, both stated as `Prop` defs below:

* `logDerivLeftHalfPlaneBound χ` (G) — the `(L'/L)` growth bound on
  the left half-plane: `O(log²(N(|t|+2)))` on the vertical lines
  `Re s = -(M+1/2)` and on horizontal segments at heights `±Tₙ` for a
  sequence `Tₙ → ∞` avoiding zero ordinates. Route to (G):
  functional equation (`completedLFunction_one_sub`, exists in
  Mathlib) + the proved digamma bound (`digamma_bound`, `C = 10`) +
  the proved `(L'/L)` bound at `Re s ≥ 2` (`logDeriv_bound_re_two`
  pattern). Not attempted here.
* `rectangleResidueIdentity χ` (R) — the finite-rectangle residue
  identity for the Perron integrand on `[-(M+1/2), 2] × [-T, T]`:
  the four-term boundary integral equals `2πi` times (the
  archimedean residues − the multiplicity-weighted finite zero sum).
  Route to (R): subtract the principal parts at the finitely many
  poles in the rectangle (nontrivial zeros, `s = 0`, the trivial
  zeros, `s = -1`), apply the rectangle Cauchy theorem
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
  exists in Mathlib) to the corrected function, and add back the
  single-pole computation `boundary_rect_inv_sub_eq_two_pi_I`
  (proved in `ExplicitFormula.lean`). The trivial-zero classification
  (`L(0, χ) = 0` for even `χ`, etc.) and the residue values are part
  of (R); the residue values are stated here explicitly as
  `archimedeanResidue`. Not attempted here.

What IS proved in this file (all exit 0, standard axioms only):

* The kernel estimate `perronKernel_norm_le` and the integrand
  estimate `perronIntegrand_norm_le_of_logDeriv_le`.
* `archimedeanResidue_bound` — the archimedean residue term is
  `O(log Nx)`, uniformly in `M` (elementary: the `s = 0` term is
  `log x + O(1)`, every other term is `O(1)` or `O((log x)/x)`).
* `archimedeanLimit` and `archimedeanResidue_tendsto_limit` — the
  archimedean term converges as `M → ∞`, with the same `O(log Nx)`
  bound (`archimedeanLimit_bound`).
* `finiteZeroSum_tendsto_tsum` — the finite rectangle zero sums
  converge to the `tsum` (from the proved summability).
* The far-left vertical integral: integrability
  (`perronIntegrand_integrable_re_neg`), the integral bound
  (`perron_integral_bound_re_neg`), and vanishing
  (`farLeftIntegral_tendsto_zero`), all conditional on (G).
* The horizontal vanishing (`horizontalIntegral_tendsto_zero_left`),
  conditional on (G).
* The assembly `smoothedExplicitResidueGapCorrected_of_identities`:
  (R) + (G) + GRH + `χ ≠ 1` imply
  `smoothedExplicitResidueGapCorrected χ`.

No other file is modified. `Spec.lean`, `SmoothedBound.lean`,
`Multiplicity.lean` and the root module are untouched.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## The two exact missing inputs -/

/-- (G) The `(L'/L)` growth bound on the left half-plane, in the exact
form the contour shift consumes. The vertical clause is the bound on
the lines `Re s = -(M+1/2)` (half-integers, so the line meets no
trivial zero — those sit at integers — and no nontrivial zero);
the horizontal clause is the bound on the segments at heights `±Tₙ`
for a sequence `Tₙ → ∞` with `Tₙ ≥ n` (so the rectangle width
`n + 5/2` is controlled by `Tₙ`) avoiding every zero ordinate.
The standard proof is the functional equation + digamma bounds:
`(L'/L)(s)` for `Re s ≤ 2` is `(L'/L)(1-s)` (bounded, `Re (1-s) ≥ 2`)
plus gamma-factor terms `O(log (N(|t|+2)))` (digamma bound). -/
def logDerivLeftHalfPlaneBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2) ∧
    (∀ M : ℕ, ∀ t : ℝ,
      DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0) ∧
    ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) ≤ T n) ∧
      (∀ n : ℕ, ∀ ρ : LZeros χ, |ρ.1.im| ≠ T n) ∧
      ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
          / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
          ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
          / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
          ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2

/-- The constant term `a₀` of `(L'/L)(s)` at `s = 0` for even `χ`:
`(L'/L)(s) = 1/s + a₀ + O(s)`, so `s·(L'/L)(s) = 1 + a₀·s + O(s²)`
and `a₀` is the derivative at `0` of the regularized function
(`1` at `s = 0`). Only its existence as a fixed complex number is
used here (the bound lemma needs `‖a₀‖ < ∞`, which is trivial);
the identification with the classical constant is part of (R). -/
noncomputable def logDerivConstTermZero (χ : DirichletCharacter ℂ N) : ℂ :=
  deriv (fun s : ℂ => if s = 0 then (1 : ℂ)
    else s * (deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s)) 0

/-- The constant term `b₀` of `(L'/L)(s)` at `s = -1` for odd `χ`:
`(L'/L)(s) = 1/(s+1) + b₀ + O(s+1)`, so `b₀` is the derivative at
`-1` of the regularized function (`1` at `s = -1`). Same status as
`logDerivConstTermZero`. -/
noncomputable def logDerivConstTermMinusOne (χ : DirichletCharacter ℂ N) : ℂ :=
  deriv (fun s : ℂ => if s = -1 then (1 : ℂ)
    else (s + 1) * (deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s)) (-1)

/-- The residue of the Perron integrand at one trivial zero:
`-x^{-2k}/(2k(2k-1))` for even `χ` (zero at `s = -2k`), and
`-x^{-(2k+1)}/(2k(2k+1))` for odd `χ` (zero at `s = -(2k+1)`),
`k ≥ 1` (the `k = 0` term is `0`; the `s = -1` pole for odd `χ`
is a double pole and lives in the fixed part of
`archimedeanResidue`). Written with `((x:ℂ)^(2k))⁻¹` so the norm
is `(x^(2k))⁻¹ ≤ 1` for `x ≥ 1`. -/
noncomputable def trivialZeroTerm (χ : DirichletCharacter ℂ N) (x : ℝ) (k : ℕ) : ℂ :=
  if χ (-1) = 1 then
    if k = 0 then 0
    else -(((x : ℂ) ^ (2 * k))⁻¹ / ((2 * (k : ℝ) * (2 * (k : ℝ) - 1) : ℝ) : ℂ))
  else
    if k = 0 then 0
    else -(((x : ℂ) ^ (2 * k + 1))⁻¹ / ((2 * (k : ℝ) * (2 * (k : ℝ) + 1) : ℝ) : ℂ))

/-- The archimedean residue contribution inside the rectangle
`[-(M+1/2), 2] × [-T, T]`: the residues of the Perron integrand at
`s = 0` and at the trivial zeros (and the kernel pole at `s = -1`
for even `χ`). For even `χ` (`χ(-1) = 1`): `L` has a simple zero
at `s = 0`, so the integrand has a double pole there with residue
`-(log x - 1 + a₀)`; the kernel pole at `s = -1` contributes
`(L'/L)(-1)/x`; the trivial zeros `-2k ≤ M` contribute the
`trivialZeroTerm` sum. For odd `χ`: `L` is analytic and nonzero at
`s = 0`, so the integrand has a simple pole with residue
`-(L'/L)(0)`; at `s = -1` (a trivial zero) the integrand has a
double pole with residue `(log x + 1 + b₀)/x`; the trivial zeros
`-(2k+1) ≤ M`, `k ≥ 1`, contribute the `trivialZeroTerm` sum. -/
noncomputable def archimedeanResidue (χ : DirichletCharacter ℂ N) (x : ℝ) (M : ℕ) : ℂ :=
  if χ (-1) = 1 then
    -((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
      + (deriv (DirichletCharacter.LFunction χ) (-1)
          / DirichletCharacter.LFunction χ (-1)) / (x : ℂ)
      + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k
  else
    -(deriv (DirichletCharacter.LFunction χ) 0 / DirichletCharacter.LFunction χ 0)
      + ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ)
      + ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k

/-- The limit of `archimedeanResidue χ x M` as `M → ∞`: the fixed
`s = 0` / `s = -1` terms plus the full trivial-zero series. -/
noncomputable def archimedeanLimit (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  (if χ (-1) = 1 then
    -((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
      + (deriv (DirichletCharacter.LFunction χ) (-1)
          / DirichletCharacter.LFunction χ (-1)) / (x : ℂ)
   else
    -(deriv (DirichletCharacter.LFunction χ) 0 / DirichletCharacter.LFunction χ 0)
      + ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ))
  + ∑' k : ℕ, trivialZeroTerm χ x k

/-- Finiteness of the zeros with `|Im ρ| < T` (as a set of `LZeros χ`):
their image under `Subtype.val` lies in `zerosUpTo χ T`. -/
theorem zerosInRect_finite (χ : DirichletCharacter ℂ N) (T : ℝ) :
    ({ρ : LZeros χ | |ρ.1.im| < T} : Set (LZeros χ)).Finite := by
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  apply Set.Finite.subset (Finset.finite_toSet (zerosUpTo χ T))
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := hz
  rw [Finset.mem_coe, zerosUpTo_mem]
  exact ⟨ρ.2, hρ.le⟩

/-- The nontrivial zeros inside the rectangle
`[-(M+1/2), 2] × [-T, T]`: those with `|Im ρ| < T` (the real part
is automatic: `0 < Re ρ < 1`). The strict inequality keeps every
zero off the horizontal boundary. -/
noncomputable def zerosInRect (χ : DirichletCharacter ℂ N) (T : ℝ) : Finset (LZeros χ) :=
  (zerosInRect_finite χ T).toFinset

/-- Membership in `zerosInRect`. -/
theorem zerosInRect_mem (χ : DirichletCharacter ℂ N) (T : ℝ) (ρ : LZeros χ) :
    ρ ∈ zerosInRect χ T ↔ |ρ.1.im| < T := by
  simp [zerosInRect, Set.Finite.mem_toFinset]

/-- (R) The finite-rectangle residue identity for the Perron
integrand on `[-(M+1/2), 2] × [-T, T]`, in exactly the four-term
boundary form of `contourShift_rect_smooth` (so the assembly can
consume it directly): the boundary integral equals `2πi` times
(the archimedean residues − the multiplicity-weighted finite zero
sum). The residue of the integrand at a nontrivial zero `ρ` is
`-zeroSumMultTerm χ x ρ` (the `(L'/L)` residue is the multiplicity
`m_ρ`, the kernel contributes `x^ρ/(ρ(ρ+1))`); the archimedean
residues are `archimedeanResidue χ x M`. `T` must avoid every zero
ordinate so that no zero lies on the horizontal boundary. -/
def rectangleResidueIdentity (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ M : ℕ, 1 ≤ M → ∀ T : ℝ, 1 ≤ T →
    (∀ ρ : LZeros χ, |ρ.1.im| ≠ T) →
    (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T * Complex.I))
      - (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T * Complex.I))
      + Complex.I • (∫ t : ℝ in -T..T, perronIntegrand χ x (2 + t * Complex.I))
      - Complex.I • (∫ t : ℝ in -T..T,
          perronIntegrand χ x ((-(M + 1 / 2 : ℝ)) + t * Complex.I))
      = 2 * Real.pi * Complex.I *
          (archimedeanResidue χ x M
            - ∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ)

/-! ## Stage 1: kernel estimates and the archimedean bound -/

/-- The Mellin kernel is small off the real axis: `‖x^s/(s(s+1))‖ ≤
x^{Re s}/|Im s|²` for `Im s ≠ 0` (`‖s‖, ‖s+1‖ ≥ |Im s|`). -/
theorem perronKernel_norm_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (him : s.im ≠ 0) :
    ‖(x : ℂ) ^ s / (s * (s + 1))‖ ≤ x ^ s.re / |s.im| ^ 2 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hx0 s
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by
    have h := Complex.abs_im_le_norm (s + 1)
    rwa [Complex.add_im, Complex.one_im, add_zero] at h
  have hpos : (0 : ℝ) < |s.im| := abs_pos.mpr him
  rw [norm_div, norm_mul, hpow]
  calc x ^ s.re / (‖s‖ * ‖s + 1‖)
      ≤ x ^ s.re / (|s.im| * |s.im|) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _)
          (mul_pos hpos hpos)
          (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
    _ = x ^ s.re / |s.im| ^ 2 := by rw [pow_two]

/-- The Perron integrand is bounded by the `(L'/L)` bound times the
kernel bound. -/
theorem perronIntegrand_norm_le_of_logDeriv_le {χ : DirichletCharacter ℂ N}
    {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (him : s.im ≠ 0) {B : ℝ}
    (hL : ‖deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s‖ ≤ B) :
    ‖perronIntegrand χ x s‖ ≤ B * x ^ s.re / |s.im| ^ 2 := by
  have hker := perronKernel_norm_le hx him
  have hB : (0 : ℝ) ≤ B := le_trans (norm_nonneg _) hL
  unfold perronIntegrand
  rw [mul_div_assoc, norm_mul, norm_neg]
  calc ‖deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s‖ * ‖(x : ℂ) ^ s / (s * (s + 1))‖
      ≤ B * (x ^ s.re / |s.im| ^ 2) :=
        mul_le_mul hL hker (norm_nonneg _) hB
    _ = B * x ^ s.re / |s.im| ^ 2 := by rw [mul_div_assoc]

/-- The `1/k²` series is bounded by `2` on every finite range
(telescoping comparison `1/k² ≤ 1/(k-1) - 1/k` for `k ≥ 2`,
proved by induction with the sharp form `≤ 2 - 1/n`). -/
theorem sum_range_one_div_sq_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have key : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num [Finset.sum_range_succ]
    | succ m hm ih =>
      have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [Finset.sum_range_succ, hcast]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
      have hm1ne : ((m : ℝ) + 1) ≠ 0 := ne_of_gt (by linarith)
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2
          ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [hmpos]
        have h2 : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)
            = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp
          ring
        rw [h2]
        exact h1
      linarith [ih, hstep]
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rcases eq_or_ne K' 0 with rfl | hK'
    · simp
    · have h := key K' (Nat.one_le_iff_ne_zero.mpr hK')
      have h2 : (2 : ℝ) - 1 / (K' : ℝ) ≤ 2 := by
        have : (0 : ℝ) ≤ 1 / (K' : ℝ) := by positivity
        linarith
      exact le_trans h h2

omit [NeZero N] in
/-- One trivial-zero residue term is at most `1/k²` (the `x`-power is
`≤ 1` for `x ≥ 1`, the denominator is `≥ k²`). The `k = 0` case is
`0 ≤ 1/0 = 0`. -/
theorem trivialZeroTerm_norm_le {χ : DirichletCharacter ℂ N} {x : ℝ} (hx : 1 ≤ x)
    (k : ℕ) : ‖trivialZeroTerm χ x k‖ ≤ 1 / (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [trivialZeroTerm]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hx0 : (0 : ℝ) < x := by linarith
    by_cases hpar : χ (-1) = 1
    · unfold trivialZeroTerm
      rw [ite_eq_left hpar, ite_eq_right hk]
      have hd : (0 : ℝ) < 2 * (k : ℝ) * (2 * (k : ℝ) - 1) := by
        have h1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
        positivity
      have hnorm : ‖-(((x : ℂ) ^ (2 * k))⁻¹
          / ((2 * (k : ℝ) * (2 * (k : ℝ) - 1) : ℝ) : ℂ))‖
          = ((x : ℝ) ^ (2 * k))⁻¹ / (2 * (k : ℝ) * (2 * (k : ℝ) - 1)) := by
        rw [norm_neg, norm_div, norm_inv, norm_pow]
        congr 1
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.le]
      rw [hnorm]
      have hpow1 : ((x : ℝ) ^ (2 * k))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hx)
      have hden : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) - 1) := by nlinarith [hk1]
      calc ((x : ℝ) ^ (2 * k))⁻¹ / (2 * (k : ℝ) * (2 * (k : ℝ) - 1))
          ≤ 1 / (2 * (k : ℝ) * (2 * (k : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hpow1 hd.le
        _ ≤ 1 / (k : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hden
    · unfold trivialZeroTerm
      rw [ite_eq_right hpar, ite_eq_right hk]
      have hd : (0 : ℝ) < 2 * (k : ℝ) * (2 * (k : ℝ) + 1) := by positivity
      have hnorm : ‖-(((x : ℂ) ^ (2 * k + 1))⁻¹
          / ((2 * (k : ℝ) * (2 * (k : ℝ) + 1) : ℝ) : ℂ))‖
          = ((x : ℝ) ^ (2 * k + 1))⁻¹ / (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) := by
        rw [norm_neg, norm_div, norm_inv, norm_pow]
        congr 1
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.le]
      rw [hnorm]
      have hpow1 : ((x : ℝ) ^ (2 * k + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hx)
      have hden : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (2 * (k : ℝ) + 1) := by nlinarith [hk1]
      calc ((x : ℝ) ^ (2 * k + 1))⁻¹ / (2 * (k : ℝ) * (2 * (k : ℝ) + 1))
          ≤ 1 / (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hpow1 hd.le
        _ ≤ 1 / (k : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hden

omit [NeZero N] in
/-- The whole trivial-zero sum is at most `2`, uniformly in the
cutoff. -/
theorem trivialZeroSum_norm_le {χ : DirichletCharacter ℂ N} {x : ℝ} (hx : 1 ≤ x)
    (K : ℕ) : ‖∑ k ∈ Finset.range K, trivialZeroTerm χ x k‖ ≤ 2 := by
  calc ‖∑ k ∈ Finset.range K, trivialZeroTerm χ x k‖
      ≤ ∑ k ∈ Finset.range K, ‖trivialZeroTerm χ x k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun k _ => trivialZeroTerm_norm_le hx k)
    _ ≤ 2 := sum_range_one_div_sq_le K

/-- (A) The archimedean residue term is `O(log Nx)`, uniformly in
`M`: the `s = 0` term is `log x + O(1)`, the `s = -1` term is
`O((log x)/x)`, and the trivial-zero sum is `≤ 2`. Needs `N ≥ 2`
(from `χ ≠ 1`) so that `log (Nx) ≥ log 2 > 0`. -/
theorem archimedeanResidue_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ M : ℕ, 1 ≤ M →
      ‖archimedeanResidue χ x M‖ ≤ C * Real.log ((N : ℝ) * x) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set a₀ : ℂ := logDerivConstTermZero χ with ha₀
  set b₀ : ℂ := logDerivConstTermMinusOne χ with hb₀
  set c₀ : ℂ := deriv (DirichletCharacter.LFunction χ) 0
    / DirichletCharacter.LFunction χ 0 with hc₀
  set c₁ : ℂ := deriv (DirichletCharacter.LFunction χ) (-1)
    / DirichletCharacter.LFunction χ (-1) with hc₁
  refine ⟨1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2,
    by positivity, ?_⟩
  intro x hx M hM
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogNx : Real.log 2 ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log (by norm_num)
    calc (2 : ℝ) = 2 * 1 := by norm_num
      _ ≤ (N : ℝ) * x := mul_le_mul hN2r hx (by norm_num) (by linarith)
  have hlogx : Real.log x ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log hx0
    calc x = 1 * x := by ring
      _ ≤ (N : ℝ) * x := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hq : (1 : ℝ) ≤ Real.log ((N : ℝ) * x) / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    simpa using hlogNx
  have hCge : (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖)
      ≤ (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2 * Real.log ((N : ℝ) * x) := by
    have h1 : (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) * 1
        ≤ (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖)
          * (Real.log ((N : ℝ) * x) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    rw [mul_one] at h1
    calc (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖)
        ≤ (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖)
            * (Real.log ((N : ℝ) * x) / Real.log 2) := h1
      _ = (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2 * Real.log ((N : ℝ) * x) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
  have hlogxC : Real.log x + 1 + ‖a₀‖ + ‖c₁‖ + 2
      ≤ (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
        * Real.log ((N : ℝ) * x) := by
    have h2 : (1 : ℝ) + ‖a₀‖ + ‖c₁‖ + 2 ≤ 4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖ := by
      have h1 : (0:ℝ) ≤ ‖b₀‖ := norm_nonneg _
      have h2 : (0:ℝ) ≤ ‖c₀‖ := norm_nonneg _
      linarith
    calc Real.log x + 1 + ‖a₀‖ + ‖c₁‖ + 2
        = Real.log x + (1 + ‖a₀‖ + ‖c₁‖ + 2) := by ring
      _ ≤ Real.log ((N : ℝ) * x) + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) := by
          linarith [hlogx, h2]
      _ ≤ Real.log ((N : ℝ) * x)
            + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2
              * Real.log ((N : ℝ) * x) := by linarith [hCge]
      _ = (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
            * Real.log ((N : ℝ) * x) := by ring
  have hlogxC' : Real.log x + 1 + ‖b₀‖ + ‖c₀‖ + 2
      ≤ (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
        * Real.log ((N : ℝ) * x) := by
    have h2 : (1 : ℝ) + ‖b₀‖ + ‖c₀‖ + 2 ≤ 4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖ := by
      have h1 : (0:ℝ) ≤ ‖a₀‖ := norm_nonneg _
      have h2 : (0:ℝ) ≤ ‖c₁‖ := norm_nonneg _
      linarith
    calc Real.log x + 1 + ‖b₀‖ + ‖c₀‖ + 2
        = Real.log x + (1 + ‖b₀‖ + ‖c₀‖ + 2) := by ring
      _ ≤ Real.log ((N : ℝ) * x) + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) := by
          linarith [hlogx, h2]
      _ ≤ Real.log ((N : ℝ) * x)
            + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2
              * Real.log ((N : ℝ) * x) := by linarith [hCge]
      _ = (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
            * Real.log ((N : ℝ) * x) := by ring
  have hnormlog : ‖(Real.log x : ℂ)‖ = Real.log x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx)]
  have hnormx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  by_cases hpar : χ (-1) = 1
  · unfold archimedeanResidue
    rw [ite_eq_left hpar]
    have hsum := trivialZeroSum_norm_le (χ := χ) hx (M / 2 + 1)
    have h1 : ‖-((Real.log x : ℂ) - 1 + a₀)‖ ≤ Real.log x + 1 + ‖a₀‖ := by
      rw [norm_neg]
      calc ‖(Real.log x : ℂ) - 1 + a₀‖
          ≤ ‖(Real.log x : ℂ) - 1‖ + ‖a₀‖ := norm_add_le _ _
        _ ≤ (‖(Real.log x : ℂ)‖ + ‖(1 : ℂ)‖) + ‖a₀‖ := by
            apply add_le_add_left (norm_sub_le _ _) _
        _ = Real.log x + 1 + ‖a₀‖ := by
            rw [hnormlog]; norm_num
    have h2 : ‖c₁ / (x : ℂ)‖ ≤ ‖c₁‖ := by
      rw [norm_div, hnormx]
      calc ‖c₁‖ / x ≤ ‖c₁‖ / 1 := by
            apply div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hx
        _ = ‖c₁‖ := div_one _
    calc ‖-((Real.log x : ℂ) - 1 + a₀) + c₁ / (x : ℂ)
            + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k‖
        ≤ ‖-((Real.log x : ℂ) - 1 + a₀)‖ + ‖c₁ / (x : ℂ)‖
            + ‖∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k‖ := by
          calc ‖-((Real.log x : ℂ) - 1 + a₀) + c₁ / (x : ℂ)
                + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k‖
              ≤ ‖-((Real.log x : ℂ) - 1 + a₀) + c₁ / (x : ℂ)‖
                  + ‖∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k‖ :=
                norm_add_le _ _
            _ ≤ (‖-((Real.log x : ℂ) - 1 + a₀)‖ + ‖c₁ / (x : ℂ)‖)
                  + ‖∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k‖ :=
                add_le_add_left (norm_add_le _ _) _
      _ ≤ (Real.log x + 1 + ‖a₀‖) + ‖c₁‖ + 2 :=
          add_le_add (add_le_add h1 h2) hsum
      _ = Real.log x + 1 + ‖a₀‖ + ‖c₁‖ + 2 := by ring
      _ ≤ (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
            * Real.log ((N : ℝ) * x) := hlogxC
  · unfold archimedeanResidue
    rw [ite_eq_right hpar]
    have hsum := trivialZeroSum_norm_le (χ := χ) hx ((M - 1) / 2 + 1)
    have h1 : ‖((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)‖
        ≤ Real.log x + 1 + ‖b₀‖ := by
      rw [norm_div, hnormx]
      have hnum : ‖(Real.log x : ℂ) + 1 + b₀‖ ≤ Real.log x + 1 + ‖b₀‖ := by
        calc ‖(Real.log x : ℂ) + 1 + b₀‖
            ≤ ‖(Real.log x : ℂ) + 1‖ + ‖b₀‖ := norm_add_le _ _
          _ ≤ (‖(Real.log x : ℂ)‖ + ‖(1 : ℂ)‖) + ‖b₀‖ := by
              apply add_le_add_left (norm_add_le _ _) _
          _ = Real.log x + 1 + ‖b₀‖ := by
              rw [hnormlog]; norm_num
      calc ‖(Real.log x : ℂ) + 1 + b₀‖ / x
          ≤ (Real.log x + 1 + ‖b₀‖) / x :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (Real.log x + 1 + ‖b₀‖) / 1 :=
            div_le_div_of_nonneg_left
              (by linarith [Real.log_nonneg hx, norm_nonneg b₀]) one_pos hx
        _ = Real.log x + 1 + ‖b₀‖ := div_one _
    calc ‖-c₀ + ((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)
            + ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k‖
        ≤ ‖-c₀‖ + ‖((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)‖
            + ‖∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k‖ := by
          calc ‖-c₀ + ((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)
                + ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k‖
              ≤ ‖-c₀ + ((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)‖
                  + ‖∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k‖ :=
                norm_add_le _ _
            _ ≤ (‖-c₀‖ + ‖((Real.log x : ℂ) + 1 + b₀) / (x : ℂ)‖)
                  + ‖∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k‖ :=
                add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖c₀‖ + (Real.log x + 1 + ‖b₀‖) + 2 := by
          rw [norm_neg]
          exact add_le_add (add_le_add le_rfl h1) hsum
      _ = Real.log x + 1 + ‖b₀‖ + ‖c₀‖ + 2 := by ring
      _ ≤ (1 + (4 + ‖a₀‖ + ‖b₀‖ + ‖c₀‖ + ‖c₁‖) / Real.log 2)
            * Real.log ((N : ℝ) * x) := hlogxC'

/-! ## Stage 2: the archimedean limit and the finite zero-sum convergence -/

omit [NeZero N] in
/-- The trivial-zero series is summable (dominated by `∑ 1/k²`). -/
theorem trivialZeroTerm_summable {χ : DirichletCharacter ℂ N} {x : ℝ} (hx : 1 ≤ x) :
    Summable (trivialZeroTerm χ x) :=
  Summable.of_norm_bounded (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    (fun k => trivialZeroTerm_norm_le hx k)

/-- The archimedean residue term converges as `M → ∞` to
`archimedeanLimit` (the partial sums are the range sums of a
summable series). -/
theorem archimedeanResidue_tendsto_limit {χ : DirichletCharacter ℂ N} {x : ℝ}
    (hx : 1 ≤ x) :
    Filter.Tendsto (fun M : ℕ => archimedeanResidue χ x M) Filter.atTop
      (𝓝 (archimedeanLimit χ x)) := by
  have hsumm := trivialZeroTerm_summable (χ := χ) hx
  have hK : ∀ K : ℕ → ℕ, Filter.Tendsto (fun M : ℕ => K M + 1) Filter.atTop Filter.atTop →
      Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (K M + 1), trivialZeroTerm χ x k)
        Filter.atTop (𝓝 (∑' k : ℕ, trivialZeroTerm χ x k)) := by
    intro K hK
    exact (hsumm.tendsto_sum_tsum_nat).comp hK
  have hdiv : Filter.Tendsto (fun M : ℕ => M / 2 + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨2 * B, fun M hM => ?_⟩
    have h1 : B ≤ M / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega
    omega
  have hdiv' : Filter.Tendsto (fun M : ℕ => (M - 1) / 2 + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨2 * B + 1, fun M hM => ?_⟩
    have h1 : B ≤ (M - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega
    omega
  by_cases hpar : χ (-1) = 1
  · have hsum := hK (fun M => M / 2) hdiv
    have heq : (fun M : ℕ => archimedeanResidue χ x M)
        = fun M : ℕ => (-((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
            + (deriv (DirichletCharacter.LFunction χ) (-1)
                / DirichletCharacter.LFunction χ (-1)) / (x : ℂ))
            + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k := by
      funext M
      unfold archimedeanResidue
      simp only [hpar, ite_true]
    have heq2 : archimedeanLimit χ x
        = (-((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
            + (deriv (DirichletCharacter.LFunction χ) (-1)
                / DirichletCharacter.LFunction χ (-1)) / (x : ℂ))
            + ∑' k : ℕ, trivialZeroTerm χ x k := by
      unfold archimedeanLimit
      simp only [hpar, ite_true]
    rw [heq, heq2]
    exact tendsto_const_nhds.add hsum
  · have hsum := hK (fun M => (M - 1) / 2) hdiv'
    have heq : (fun M : ℕ => archimedeanResidue χ x M)
        = fun M : ℕ => (-(deriv (DirichletCharacter.LFunction χ) 0
            / DirichletCharacter.LFunction χ 0)
            + ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ))
            + ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k := by
      funext M
      unfold archimedeanResidue
      simp only [hpar, ite_false]
    have heq2 : archimedeanLimit χ x
        = (-(deriv (DirichletCharacter.LFunction χ) 0
            / DirichletCharacter.LFunction χ 0)
            + ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ))
            + ∑' k : ℕ, trivialZeroTerm χ x k := by
      unfold archimedeanLimit
      simp only [hpar, ite_false]
    rw [heq, heq2]
    exact tendsto_const_nhds.add hsum

/-- The archimedean limit obeys the same `O(log Nx)` bound as the
partial sums (norm is continuous; the bound passes to the limit). -/
theorem archimedeanLimit_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖archimedeanLimit χ x‖ ≤ C * Real.log ((N : ℝ) * x) := by
  obtain ⟨C, hC, hbound⟩ := archimedeanResidue_bound χ hχ
  refine ⟨C, hC, fun x hx => ?_⟩
  have hlim := archimedeanResidue_tendsto_limit (χ := χ) (x := x) hx
  have hnorm : Filter.Tendsto (fun M : ℕ => ‖archimedeanResidue χ x M‖) Filter.atTop
      (𝓝 ‖archimedeanLimit χ x‖) := hlim.norm
  have hev : (fun M : ℕ => ‖archimedeanResidue χ x M‖) ≤ᶠ[Filter.atTop]
      (fun _ => C * Real.log ((N : ℝ) * x)) :=
    (Filter.eventually_ge_atTop 1).mono (fun M hM => hbound x hx M hM)
  exact le_of_tendsto_of_tendsto hnorm tendsto_const_nhds hev

/-- The finite rectangle zero sums converge to the `tsum` as
`T → ∞` (the rectangles exhaust the zero set; summability is the
proved multiplicity-weighted bound). -/
theorem finiteZeroSum_tendsto_tsum (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hsumm : Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ)) :
    Filter.Tendsto (fun T : ℝ => ∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ)
      Filter.atTop (𝓝 (∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ)) := by
  have hT : Filter.Tendsto (fun T : ℝ => zerosInRect χ T) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨∑ ρ ∈ s, |ρ.1.im| + 1, fun T hT => ?_⟩
    intro ρ hρ
    rw [zerosInRect_mem]
    have hle : |ρ.1.im| ≤ ∑ ρ' ∈ s, |ρ'.1.im| :=
      Finset.single_le_sum (f := fun ρ : LZeros χ => |ρ.1.im|)
        (fun ρ' _ => abs_nonneg _) hρ
    linarith [hle, hT]
  exact hsumm.hasSum.comp hT

/-- Pointwise bound for the smoothed Perron integrand on the far-left
vertical line `Re s = -(M+1/2)`, conditional on the left-half-plane
`(L'/L)` bound `(G)`. The denominator bound
`‖s‖·‖s+1‖ ≥ (1/4)(1+t²)` gives the integrable majorant
`4·log²(N(|t|+2))/(1+t²)`. -/
theorem perronIntegrand_norm_le_re_neg (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} {t : ℝ} :
    ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 := hG M t
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (-(M + 1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x) s, hsre]
  have hden : (1/4 : ℝ) * (1 + t ^ 2) ≤ ‖s * (s + 1)‖ := by
    have hsq1 : ‖s‖ ^ 2 = (M + 1 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hsq2 : ‖s + 1‖ ^ 2 = (M - 1 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hsqMp : (1/4 : ℝ) ≤ (M + 1 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (M : ℝ), hM0]
    have hsqMm : (1/4 : ℝ) ≤ (M - 1 / 2 : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · subst h0; norm_num
      · have h1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hpos
        nlinarith [mul_nonneg (show (0:ℝ) ≤ (M : ℝ) - 1 by linarith) hM0]
    have h1 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s‖ := by
      have h1a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq1]
        nlinarith [sq_nonneg t, hsqMp]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1a
    have h2 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ := by
      have h2a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s + 1‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq2]
        nlinarith [sq_nonneg t, hsqMm]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h2a
    have hsqrt : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2))
        * ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) = (1/4) * (1 + t ^ 2) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
      ring
    calc (1/4 : ℝ) * (1 + t ^ 2)
        = ((1/2) * Real.sqrt (1 + t ^ 2)) * ((1/2) * Real.sqrt (1 + t ^ 2)) :=
          hsqrt.symm
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * x ^ (-(M + 1 / 2 : ℝ))
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/4) * (1 + t ^ 2) := by positivity
  have htarget : C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
        / ((1/4) * (1 + t ^ 2))
      = C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _))
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden

/-- The `M`-independent integrable majorant for the far-left integrand
(the `x^(-(M+1/2)) ≤ 1` factor is dropped). -/
theorem perronIntegrand_norm_le_re_neg_majorant (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} {t : ℝ} :
    ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
  have h := perronIntegrand_norm_le_re_neg χ hC hG hx (M := M) (t := t)
  have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hx
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hlog : 0 ≤ (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 := sq_nonneg _
  calc ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := h
    _ ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * 1
          * (4 * (1 + t ^ 2)⁻¹) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 4 * (1 + t ^ 2)⁻¹)
        exact mul_le_mul_of_nonneg_left hxpow (mul_nonneg hC hlog)
    _ = (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by ring

/-- Continuity of the smoothed Perron integrand on the far-left vertical
line `Re s = -(M+1/2)`, conditional on the nonvanishing clause of `(G)`.
The points `s = 0` and `s = -1` are not on this line (`M : ℕ` forces
`Re s = -(M+1/2)`, a half-integer). -/
theorem continuous_perronIntegrand_re_neg (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} :
    Continuous (fun t : ℝ => perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)) := by
  have hx0 : (0:ℝ) < x := by linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hL : DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0 :=
    hG M t
  have hs0 : (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re = 0 := by rw [h]; simp
    have hre2 : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re
        = -((M : ℝ) + 1 / 2) := by simp
    rw [hre2] at hre
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hs1 : (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1 ≠ 0 := by
    intro h
    have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1).re = 0 := by rw [h]; simp
    have hre2 : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1).re
        = 1 / 2 - (M : ℝ) := by simp; ring
    rw [hre2] at hre
    have hcast : (M : ℝ) = 1 / 2 := by linarith
    have h2r : ((2 * M : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 2 * M = 1 := by exact_mod_cast h2r
    omega
  have hinner : ContinuousAt
      (fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)) t := by
    fun_prop
  have hcomp : ContinuousAt
      (perronIntegrand χ x ∘ (fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ))) t :=
    ContinuousAt.comp (f := fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ))
      ((differentiableAt_perronIntegrand hχ hx0 hL hs0 hs1).continuousAt) hinner
  simpa [Function.comp_def] using hcomp

/-- Integrability of the smoothed Perron integrand on the far-left vertical
line, conditional on `(G)`. -/
theorem perronIntegrand_integrable_re_neg (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    (hG : logDerivLeftHalfPlaneBound χ)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.Integrable
      (fun t : ℝ => perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)) := by
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG
  have hdom : MeasureTheory.Integrable (fun t : ℝ => (C * 4)
      * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq hN).const_mul _
  refine MeasureTheory.Integrable.mono' hdom
    ((continuous_perronIntegrand_re_neg χ hχ hnonvan hx).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t =>
      perronIntegrand_norm_le_re_neg_majorant χ hC hbound hx (t := t))

/-- Integral bound for the far-left vertical integral, conditional on `(G)`.
The `x^(-(M+1/2))` factor is `≤ 1`, so it is dropped in the majorant. -/
theorem perron_integral_bound_re_neg (χ : DirichletCharacter ℂ N)
    (hG : logDerivLeftHalfPlaneBound χ)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ‖∫ t : ℝ, perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) := by
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG
  refine ⟨C * 4, by positivity, ?_⟩
  have hdom : MeasureTheory.Integrable (fun t : ℝ => (C * 4)
      * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq (by omega : 1 ≤ N)).const_mul _
  have hpt : ∀ t : ℝ, ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro t
    exact perronIntegrand_norm_le_re_neg_majorant χ hC hbound hx (t := t)
  calc ‖∫ t : ℝ, perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ ∫ t : ℝ, (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hpt)
    _ = (C * 4) * ∫ t : ℝ, (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹ := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (C * 4) * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) :=
        mul_le_mul_of_nonneg_left (integral_log_sq_N_le hN) (by positivity)

/-- Pointwise decay of the far-left integrand in `M`: the denominator
`‖s‖·‖s+1‖ ≥ (M+1/2)(M-1/2) ≥ M/2` (via `|Re s| ≤ ‖s‖`) gives the
`O(1/M)` bound. -/
theorem perronIntegrand_norm_le_re_neg_decay (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} :
    ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ (2 * C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2) / (M : ℝ) := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 := hG M t
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (-(M + 1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x) s, hsre]
  have hM1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hden : (M : ℝ) / 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : (M + 1 / 2 : ℝ) ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hsre, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (M : ℝ) + 1 / 2)] at h
      exact h
    have h2 : (M - 1 / 2 : ℝ) ≤ ‖s + 1‖ := by
      have h := Complex.abs_re_le_norm (s + 1)
      have hre : (s + 1).re = -((M : ℝ) - 1 / 2) := by simp [hs]; ring
      rw [hre, abs_neg] at h
      exact le_trans (le_abs_self _) h
    have hprod : (M : ℝ) / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (M : ℝ) - 1 by linarith) hM0]
    calc (M : ℝ) / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := hprod
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * x ^ (-(M + 1 / 2 : ℝ))
      ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 := by
    calc ‖deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s‖ * x ^ (-(M + 1 / 2 : ℝ))
        ≤ C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * 1 :=
          mul_le_mul hLbound hxpow (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
            (mul_nonneg hC (sq_nonneg _))
      _ = C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2 := mul_one _
  have htarget : (2 * C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2) / (M : ℝ)
      = (C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2) / ((M : ℝ) / 2) := by
    field_simp
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg, htarget]
  exact div_le_div₀ (mul_nonneg hC (sq_nonneg _)) hnum (by positivity) hden

/-- The far-left vertical integral vanishes as `M → ∞`, conditional on
`(G)`, by dominated convergence (pointwise `O(1/M)` decay, majorant
`4·C·log²(N(|t|+2))/(1+t²)`). -/
theorem farLeftIntegral_tendsto_zero (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    (hG : logDerivLeftHalfPlaneBound χ)
    {x : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) :
    Filter.Tendsto (fun M : ℕ => ∫ t : ℝ,
        perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG
  have hdom : MeasureTheory.Integrable (fun t : ℝ => (C * 4)
      * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq hN).const_mul _
  have hmeas : ∀ M : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I))
      MeasureTheory.volume :=
    fun M => (continuous_perronIntegrand_re_neg χ hχ hnonvan hx (M := M)).aestronglyMeasurable
  have hbound' : ∀ M : ℕ, ∀ᵐ (t : ℝ) ∂(MeasureTheory.volume),
      ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
    fun M => Filter.Eventually.of_forall fun t =>
      perronIntegrand_norm_le_re_neg_majorant χ hC hbound hx (t := t)
  have hlim : ∀ᵐ (t : ℝ) ∂(MeasureTheory.volume),
      Filter.Tendsto (fun M : ℕ =>
          perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I))
        Filter.atTop (𝓝 0) := by
    filter_upwards with t
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat
        (2 * C * (Real.log ((N : ℝ) * (|t| + 2))) ^ 2)) ?_ ?_
    · exact Filter.Eventually.of_forall fun M => norm_nonneg _
    · exact Filter.eventually_atTop.mpr ⟨1, fun M hM =>
        perronIntegrand_norm_le_re_neg_decay χ hC hbound hx hM (t := t)⟩
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun M : ℕ => fun t : ℝ =>
      perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I))
    (f := fun _ : ℝ => (0 : ℂ))
    (fun t : ℝ => (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
    hmeas hdom hbound' hlim
  simpa using hDCT

set_option linter.unusedSectionVars false in
/-- The tail of the integrable majorant vanishes as `T → ∞`, by dominated
convergence for filters (the indicator of the complement of `Ioc (-T) T`
is eventually `0` at each fixed `t`). -/
theorem majorantTailIntegral_tendsto_zero {C : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) :
    Filter.Tendsto (fun T : ℝ => ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ,
        (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
      Filter.atTop (𝓝 0) := by
  set g : ℝ → ℝ := fun t => (C * 4)
      * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) with hg
  have hgint : MeasureTheory.Integrable g :=
    (integrable_log_sq_N_div_one_add_sq hN).const_mul _
  have hgmeas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume :=
    hgint.aestronglyMeasurable
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    apply mul_nonneg (mul_nonneg hC (by norm_num : (0:ℝ) ≤ 4))
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (l := Filter.atTop)
    (F := fun T : ℝ => Set.indicator (Set.Ioc (-T) T)ᶜ g)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := g)
    (Filter.Eventually.of_forall fun T =>
      hgmeas.indicator measurableSet_Ioc.compl)
    (Filter.Eventually.of_forall fun T => Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ (Set.Ioc (-T) T)ᶜ
      · rw [Set.indicator_of_mem ht]
        exact le_of_eq (norm_of_nonneg (hg_nonneg t))
      · rw [Set.indicator_of_notMem ht]
        simp [hg_nonneg t])
    hgint
    (Filter.Eventually.of_forall fun t => by
      have hev : ∀ᶠ T in Filter.atTop,
          (Set.Ioc (-T) T)ᶜ.indicator g t = 0 := by
        apply Filter.eventually_atTop.mpr
        refine ⟨|t| + 1, fun T hT => ?_⟩
        apply Set.indicator_of_notMem
        apply Set.notMem_compl_iff.mpr
        refine ⟨?_, ?_⟩
        · have h1 : -|t| ≤ t := neg_abs_le t
          linarith
        · exact le_trans (le_abs_self t) (by linarith : |t| ≤ T)
      exact (tendsto_const_nhds (x := (0:ℝ))).congr'
        (hev.mono fun T hT => hT.symm))
  have hfin : Filter.Tendsto (fun T : ℝ => ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, g t)
      Filter.atTop (𝓝 0) := by
    have h := hDCT
    simp only [MeasureTheory.integral_zero] at h
    exact h.congr' (Filter.Eventually.of_forall fun T =>
      MeasureTheory.integral_indicator measurableSet_Ioc.compl)
  exact hfin

/-- The truncated far-left integral along the `(G)`-sequence `Tₙ` vanishes
as `n → ∞`, conditional on `(G)`: split into the full integral (vanishes
by dominated convergence) and the tail (vanishes by the majorant tail). -/
theorem farLeftTruncIntegral_tendsto_zero (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hG : logDerivLeftHalfPlaneBound χ)
    {x : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N)
    (T : ℕ → ℝ) (hTlim : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTn : ∀ n : ℕ, (n : ℝ) ≤ T n) :
    Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) := by
  have hG' := hG
  obtain ⟨C, hC, hbound, _hnonvan, _T, _hTlim, _hTn, _hTavoid, _hTbound⟩ := hG'
  have hfull : Filter.Tendsto (fun n : ℕ => ∫ t : ℝ,
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) :=
    farLeftIntegral_tendsto_zero χ hχ hG hx hN
  have hfullnorm : Filter.Tendsto (fun n : ℕ => ‖∫ t : ℝ,
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
      Filter.atTop (𝓝 0) := by
    simpa using hfull.norm
  have htail : Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
      (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
      Filter.atTop (𝓝 0) :=
    (majorantTailIntegral_tendsto_zero hC hN).comp hTlim
  have hdecomp : ∀ n : ℕ, ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)
      = (∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        - ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
            perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I) := by
    intro n
    have hTn0 : (0:ℝ) ≤ T n := le_trans (Nat.cast_nonneg n) (hTn n)
    have hint := perronIntegrand_integrable_re_neg χ hχ hG hx hN (M := n)
    have h1 : ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)
        = (∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          - ∫ t : ℝ in Set.Ioc (-(T n)) (T n),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I) :=
      MeasureTheory.setIntegral_compl measurableSet_Ioc hint
    have h2 : ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)
        = ∫ t : ℝ in Set.Ioc (-(T n)) (T n),
            perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I) :=
      intervalIntegral.integral_of_le (by linarith)
    rw [h2, eq_sub_iff_add_eq]
    linear_combination h1
  have htailF : ∀ n : ℕ, ‖∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
          (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro n
    have hpt : ∀ t : ℝ, ‖perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
      fun t => perronIntegrand_norm_le_re_neg_majorant χ hC hbound hx (t := t)
    have hgOn : MeasureTheory.IntegrableOn
        (fun t : ℝ => (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
        (Set.Ioc (-(T n)) (T n))ᶜ MeasureTheory.volume :=
      ((integrable_log_sq_N_div_one_add_sq hN).const_mul _).integrableOn
    exact MeasureTheory.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume.restrict (Set.Ioc (-(T n)) (T n))ᶜ)
      hgOn (MeasureTheory.ae_restrict_of_ae (Filter.Eventually.of_forall hpt))
  have hbound_trunc : ∀ n : ℕ, ‖∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ ‖∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
            (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro n
    rw [hdecomp n]
    calc ‖(∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          - ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ ‖∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ‖∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ ‖∫ t : ℝ, perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
          add_le_add_right (htailF n) _
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n : ℕ => ‖∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => ‖∫ t : ℝ,
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
          (C * 4) * ((Real.log ((N : ℝ) * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
    tendsto_const_nhds
    (by simpa using hfullnorm.add htail)
    (Filter.Eventually.of_forall fun n => norm_nonneg _)
    (Filter.Eventually.of_forall fun n => hbound_trunc n)

/-! ## Stage 4: horizontal vanishing -/

set_option linter.unusedSectionVars false in
/-- Real-analysis input: `log²(N(T+2))/T → 0` as `T → ∞`. -/
theorem tendsto_log_sq_div_atTop (hN : 1 ≤ N) :
    Filter.Tendsto (fun T : ℝ => (Real.log ((N : ℝ) * (T + 2))) ^ 2 / T)
      Filter.atTop (𝓝 0) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hu : Filter.Tendsto (fun T : ℝ => (N : ℝ) * (T + 2)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hNpos
      (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
  have h1 : Filter.Tendsto
      (fun T : ℝ => (Real.log ((N : ℝ) * (T + 2))) ^ 2 / ((N : ℝ) * (T + 2)))
      Filter.atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1:ℝ) (0:ℝ) 2 one_ne_zero).comp hu
    exact h.congr (fun T => by simp only [Function.comp_apply, one_mul, add_zero])
  have h2 : Filter.Tendsto (fun T : ℝ => (N : ℝ) * (T + 2) / T) Filter.atTop (𝓝 (N : ℝ)) := by
    have h2a : Filter.Tendsto (fun T : ℝ => (2 * (N : ℝ)) * T⁻¹) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * (N : ℝ))
    have h2b : Filter.Tendsto (fun T : ℝ => (N : ℝ) + (2 * (N : ℝ)) * T⁻¹)
        Filter.atTop (𝓝 ((N : ℝ) + 0)) :=
      tendsto_const_nhds.add h2a
    have heq : (fun T : ℝ => (N : ℝ) * (T + 2) / T) =ᶠ[Filter.atTop]
        (fun T : ℝ => (N : ℝ) + (2 * (N : ℝ)) * T⁻¹) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      field_simp
    simpa using h2b.congr' heq.symm
  have h3 := h1.mul h2
  have heq : (fun T : ℝ => (Real.log ((N : ℝ) * (T + 2))) ^ 2 / ((N : ℝ) * (T + 2))
        * ((N : ℝ) * (T + 2) / T))
      =ᶠ[Filter.atTop] (fun T : ℝ => (Real.log ((N : ℝ) * (T + 2))) ^ 2 / T) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hNu : (N : ℝ) * (T + 2) ≠ 0 := by positivity
    have hTne : T ≠ 0 := ne_of_gt hT
    field_simp
  simpa using h3.congr' heq

/-- Pointwise bound for the smoothed Perron integrand on a horizontal line
`|Im s| = T`, given the `(L'/L)` bound at that point. -/
theorem perronIntegrand_norm_le_horizontal_left (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    {x : ℝ} (hx : 1 ≤ x) {T : ℝ} (hT : 1 ≤ T)
    {s : ℂ}
    (hL : ‖deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2)
    (hsre2 : s.re ≤ 2) (hsim : |s.im| = T) :
    ‖perronIntegrand χ x s‖
      ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
    rwa [hsim] at hL
  have hpow : ‖(x : ℂ) ^ s‖ ≤ x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) hsre2
  have hden : (T:ℝ) ^ 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : T ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hsim] at h
      exact h
    have h2 : T ≤ ‖s + 1‖ := by
      have h := Complex.abs_im_le_norm (s + 1)
      have him : (s + 1).im = s.im := by simp
      rw [him, hsim] at h
      exact h
    calc (T:ℝ) ^ 2 = T * T := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith : (0:ℝ) ≤ T) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * ‖(x : ℂ) ^ s‖
      ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 :=
    mul_le_mul hLbound hpow (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))
    hnum (by positivity : (0:ℝ) < T ^ 2) hden

/-- Horizontal integral bound along a path of height `T`, over
`σ ∈ [-(n+1/2), 2]`, conditional on the `(G)` horizontal bound at height `T`. -/
theorem horizontalIntegral_bound_left (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    {x : ℝ} (hx : 1 ≤ x) {n : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hbound : ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2) :
    ‖∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T * Complex.I)‖
      ≤ ((n : ℝ) + 5 / 2) * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) ∧
    ‖∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T * Complex.I)‖
      ≤ ((n : ℝ) + 5 / 2) * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) := by
  have hle : (-(n + 1 / 2 : ℝ)) ≤ 2 := by
    have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hT0 : (0:ℝ) ≤ T := by linarith
  have hpt : ∀ σ ∈ Set.uIcc (-(n + 1 / 2 : ℝ)) 2,
      ‖perronIntegrand χ x (σ + T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le hle] at hσ
    have him : (σ + T * Complex.I).im = T := by simp
    have hre : (σ + T * Complex.I).re = σ := by simp
    exact perronIntegrand_norm_le_horizontal_left χ hC hx hT
      (s := σ + T * Complex.I)
      (by rw [him, abs_of_nonneg hT0]; exact (hbound σ hσ.1 hσ.2).1)
      (by rw [hre]; exact hσ.2)
      (by rw [him]; exact abs_of_nonneg hT0)
  have hpt' : ∀ σ ∈ Set.uIcc (-(n + 1 / 2 : ℝ)) 2,
      ‖perronIntegrand χ x (σ - T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le hle] at hσ
    have him : (σ - T * Complex.I).im = -T := by simp
    have hre : (σ - T * Complex.I).re = σ := by simp
    exact perronIntegrand_norm_le_horizontal_left χ hC hx hT
      (s := σ - T * Complex.I)
      (by rw [him, abs_neg, abs_of_nonneg hT0]; exact (hbound σ hσ.1 hσ.2).2)
      (by rw [hre]; exact hσ.2)
      (by rw [him, abs_neg]; exact abs_of_nonneg hT0)
  constructor
  · calc ‖∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T * Complex.I)‖
        ≤ (2 - (-(n + 1 / 2 : ℝ)))
            * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
          intervalIntegral_bound_of_pointwise hle hpt
      _ = ((n : ℝ) + 5 / 2) * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) := by
          ring
  · calc ‖∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T * Complex.I)‖
        ≤ (2 - (-(n + 1 / 2 : ℝ)))
            * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
          intervalIntegral_bound_of_pointwise hle hpt'
      _ = ((n : ℝ) + 5 / 2) * (C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) := by
          ring

/-- Both horizontal integrals in the contour shift vanish along the sequence
`Tₙ`, given the horizontal `(L'/L)` bound along `Tₙ` (the `(G)`-component
about that same sequence). The length grows like `n`, so the bound is
`O((n/Tₙ)·(log²(Tₙ)/Tₙ))` with `(n/Tₙ)` bounded and `log²(Tₙ)/Tₙ → 0`;
the shift `n ↦ n+1` keeps `Tₙ ≥ 1` throughout. -/
theorem horizontalIntegral_tendsto_zero_left (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    {x : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N)
    (T : ℕ → ℝ) (hTlim : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTn : ∀ n : ℕ, (n : ℝ) ≤ T n)
    (hTbound : ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2) :
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2,
        perronIntegrand χ x (σ + T n * Complex.I)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2,
        perronIntegrand χ x (σ - T n * Complex.I)) Filter.atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hT1 : ∀ n : ℕ, (1:ℝ) ≤ T (n + 1) := by
      intro n
      have h := hTn (n + 1)
      have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h
      have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hg0 : Filter.Tendsto (fun n : ℕ => (7 / 2) * C * x ^ 2
        * ((Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 / (T (n + 1))))
        Filter.atTop (𝓝 0) := by
      have hcomp := (tendsto_log_sq_div_atTop hN).comp
        (hTlim.comp (Filter.tendsto_add_atTop_nat 1))
      have hmul := hcomp.const_mul ((7 / 2) * C * x ^ 2)
      simpa using hmul
    apply squeeze_zero_norm _ hg0
    intro n
    have hb := (horizontalIntegral_bound_left χ hC hx (hT1 n)
      (fun σ hσ1 hσ2 => hTbound (n + 1) σ hσ1 hσ2)).1
    refine le_trans hb ?_
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hTpos : (0:ℝ) < T (n + 1) := by linarith [hT1 n]
    have hTn1 : (n : ℝ) + 1 ≤ T (n + 1) := by
      have h := hTn (n + 1)
      rwa [hcast] at h
    have hlog : (0:ℝ) ≤ (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 := sq_nonneg _
    have hx2 : (0:ℝ) ≤ x ^ 2 := by positivity
    have hrat : ((n : ℝ) + 1 + 5 / 2) / (T (n + 1)) ^ 2 ≤ (7 / 2) / (T (n + 1)) := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (T (n + 1)) ^ 2) hTpos]
      have h1 : ((n : ℝ) + 1 + 5 / 2) ≤ (7 / 2) * T (n + 1) := by
        have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hTn1, h0]
      calc ((n : ℝ) + 1 + 5 / 2) * T (n + 1)
          ≤ ((7 / 2) * T (n + 1)) * T (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hTpos)
        _ = (7 / 2) * (T (n + 1)) ^ 2 := by ring
    calc ((n : ℝ) + 1 + 5 / 2)
          * (C * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 * x ^ 2 / (T (n + 1)) ^ 2)
        = (C * x ^ 2 * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2)
            * (((n : ℝ) + 1 + 5 / 2) / (T (n + 1)) ^ 2) := by
          field_simp
      _ ≤ (C * x ^ 2 * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2)
            * ((7 / 2) / (T (n + 1))) :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (mul_nonneg hC hx2) hlog)
      _ = (7 / 2) * C * x ^ 2
            * ((Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 / (T (n + 1))) := by
          field_simp
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hT1 : ∀ n : ℕ, (1:ℝ) ≤ T (n + 1) := by
      intro n
      have h := hTn (n + 1)
      have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h
      have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hg0 : Filter.Tendsto (fun n : ℕ => (7 / 2) * C * x ^ 2
        * ((Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 / (T (n + 1))))
        Filter.atTop (𝓝 0) := by
      have hcomp := (tendsto_log_sq_div_atTop hN).comp
        (hTlim.comp (Filter.tendsto_add_atTop_nat 1))
      have hmul := hcomp.const_mul ((7 / 2) * C * x ^ 2)
      simpa using hmul
    apply squeeze_zero_norm _ hg0
    intro n
    have hb := (horizontalIntegral_bound_left χ hC hx (hT1 n)
      (fun σ hσ1 hσ2 => hTbound (n + 1) σ hσ1 hσ2)).2
    refine le_trans hb ?_
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hTpos : (0:ℝ) < T (n + 1) := by linarith [hT1 n]
    have hTn1 : (n : ℝ) + 1 ≤ T (n + 1) := by
      have h := hTn (n + 1)
      rwa [hcast] at h
    have hlog : (0:ℝ) ≤ (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 := sq_nonneg _
    have hx2 : (0:ℝ) ≤ x ^ 2 := by positivity
    have hrat : ((n : ℝ) + 1 + 5 / 2) / (T (n + 1)) ^ 2 ≤ (7 / 2) / (T (n + 1)) := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (T (n + 1)) ^ 2) hTpos]
      have h1 : ((n : ℝ) + 1 + 5 / 2) ≤ (7 / 2) * T (n + 1) := by
        have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hTn1, h0]
      calc ((n : ℝ) + 1 + 5 / 2) * T (n + 1)
          ≤ ((7 / 2) * T (n + 1)) * T (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hTpos)
        _ = (7 / 2) * (T (n + 1)) ^ 2 := by ring
    calc ((n : ℝ) + 1 + 5 / 2)
          * (C * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 * x ^ 2 / (T (n + 1)) ^ 2)
        = (C * x ^ 2 * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2)
            * (((n : ℝ) + 1 + 5 / 2) / (T (n + 1)) ^ 2) := by
          field_simp
      _ ≤ (C * x ^ 2 * (Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2)
            * ((7 / 2) / (T (n + 1))) :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (mul_nonneg hC hx2) hlog)
      _ = (7 / 2) * C * x ^ 2
            * ((Real.log ((N : ℝ) * (T (n + 1) + 2))) ^ 2 / (T (n + 1))) := by
          field_simp
/-- Real-height version of `intervalIntegral_trunc_tendsto_of_integrable`:
the truncated integrals `∫ t in (-T)..T, f t` converge to the full integral
as the *real* height `T → ∞`. Mirrors the `ℕ`-indexed proof, but the
dominated-convergence step uses the filter DCT (`T → ∞` directly) and the
set-integral conversion needs `T ≥ 0` (handled by an eventual equality). -/
theorem intervalIntegral_trunc_tendsto_of_integrable_real {f : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) :
    Filter.Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f t)
      Filter.atTop (𝓝 (∫ t : ℝ, f t)) := by
  have hbound : MeasureTheory.Integrable (fun t : ℝ => ‖f t‖) := hf.norm
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (l := Filter.atTop)
    (F := fun T : ℝ => fun t : ℝ => Set.indicator (Set.Icc (-T) T) f t)
    (f := f)
    (bound := fun t : ℝ => ‖f t‖)
    (Filter.Eventually.of_forall fun T =>
      (hf.aestronglyMeasurable.indicator measurableSet_Icc))
    (Filter.Eventually.of_forall fun T => Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Icc (-T) T
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
    hbound
    (Filter.Eventually.of_forall fun t => by
      apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := f t))
      filter_upwards [eventually_gt_atTop |t|] with T hT
      have ht : t ∈ Set.Icc (-T) T :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [Set.indicator_of_mem ht])
  have hEq : ∀ T : ℝ, 0 ≤ T → (∫ t : ℝ, Set.indicator (Set.Icc (-T) T) f t)
      = ∫ t : ℝ in (-T)..T, f t := by
    intro T hT
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  exact hDCT.congr' (Filter.eventually_atTop.mpr ⟨0, fun T hT => hEq T hT⟩)

/-- Stage 5 — the assembly: the corrected residue gap, conditional on the
rectangle identity `(R)` and the left-half-plane bound `(G)`, under GRH.
Apply `(R)` at `(M, T) = (n, Tₙ)` for `n ≥ 1`, and take `n → ∞`: the
horizontal integrals vanish (Stage 4), the left truncated vertical integral
vanishes (Stage 3), the right truncated vertical integral tends to the full
Perron integral (real-height truncation), the finite zero sums tend to the
`tsum` (Stage 2), and the archimedean residues tend to `archimedeanLimit`.
`tendsto_nhds_unique` identifies the two limits of the right vertical
integral, giving `ψ + ∑' ρ = archimedeanLimit`, whose norm is
`≤ C · log (N x)` (Stage 2). Summability is the proved
`zeroSumMultiplicityBoundGap_of_GRH`. -/
theorem smoothedExplicitResidueGapCorrected_of_identities (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine)
    (hR : rectangleResidueIdentity χ) (hG : logDerivLeftHalfPlaneBound χ) :
    smoothedExplicitResidueGapCorrected χ := by
  show ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) ∧
    ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ ≤
      C * Real.log ((N : ℝ) * x)
  obtain ⟨Carch, hCarch, harchbound⟩ := archimedeanLimit_bound χ hχ
  obtain ⟨Csum, hCsum, hsumbound⟩ := zeroSumMultiplicityBoundGap_of_GRH χ hχ hGRH
  refine ⟨Carch, hCarch, fun x hx => ?_⟩
  obtain ⟨hsumm, -⟩ := hsumbound x hx
  refine ⟨hsumm, ?_⟩
  have hG' := hG
  obtain ⟨CG, hCG, _hbound, _hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG'
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN1 : 1 ≤ N := by omega
  -- The per-`n` rectangle identity at `(M, T) = (n, Tₙ)`.
  have hrect : ∀ n : ℕ, 1 ≤ n →
      (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T n * Complex.I))
        - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T n * Complex.I))
        + Complex.I • (∫ t : ℝ in (-(T n))..(T n), perronIntegrand χ x (2 + t * Complex.I))
        - Complex.I • (∫ t : ℝ in (-(T n))..(T n),
            perronIntegrand χ x ((-(n + 1 / 2 : ℝ)) + t * Complex.I))
        = 2 * Real.pi * Complex.I *
            (archimedeanResidue χ x n
              - ∑ ρ ∈ zerosInRect χ (T n), zeroSumMultTerm χ x ρ) := by
    intro n hn
    have hT1 : (1:ℝ) ≤ T n := le_trans (by exact_mod_cast hn) (hTn n)
    exact hR x hx n hn (T n) hT1 (hTavoid n)
  -- The right truncated vertical integrals tend to the full Perron integral.
  have hP : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x (2 + t * Complex.I)) Filter.atTop
      (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))) :=
    ((intervalIntegral_trunc_tendsto_of_integrable_real
      (perronIntegrand_integrable_re_two χ hχ hx)).comp hTlim).const_smul Complex.I
  -- The left truncated vertical integrals vanish.
  have hL : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)) Filter.atTop (𝓝 0) := by
    have h0 := farLeftTruncIntegral_tendsto_zero χ hχ hG hx hN1 T hTlim hTn
    have h0' := h0.const_smul Complex.I
    simpa using h0'
  -- The horizontal difference vanishes.
  have hH : Filter.Tendsto (fun n : ℕ =>
      (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T n * Complex.I))
        - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T n * Complex.I)))
      Filter.atTop (𝓝 0) := by
    have htop := (horizontalIntegral_tendsto_zero_left χ hCG hx hN1 T hTlim hTn hTbound).1
    have hbot := (horizontalIntegral_tendsto_zero_left χ hCG hx hN1 T hTlim hTn hTbound).2
    simpa using hbot.sub htop
  -- The archimedean residues and finite zero sums converge.
  have hA : Filter.Tendsto (fun n : ℕ => archimedeanResidue χ x n) Filter.atTop
      (𝓝 (archimedeanLimit χ x)) :=
    archimedeanResidue_tendsto_limit (χ := χ) (x := x) hx
  have hS : Filter.Tendsto (fun n : ℕ => ∑ ρ ∈ zerosInRect χ (T n), zeroSumMultTerm χ x ρ)
      Filter.atTop (𝓝 (∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ)) :=
    (finiteZeroSum_tendsto_tsum χ hsumm).comp hTlim
  -- Rearranging `(R)`: `i·Pₙ = 2πi·(Aₙ − Sₙ) − (H₋ₙ − H₊ₙ) + i·Lₙ` eventually.
  have hEq : (fun n : ℕ => (2 * Real.pi * Complex.I *
          (archimedeanResidue χ x n - ∑ ρ ∈ zerosInRect χ (T n), zeroSumMultTerm χ x ρ))
          - ((∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T n * Complex.I))
            - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T n * Complex.I)))
          + Complex.I • (∫ t : ℝ in (-(T n))..(T n),
              perronIntegrand χ x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)))
        =ᶠ[Filter.atTop] (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
          perronIntegrand χ x (2 + t * Complex.I)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hr := hrect n hn
    linear_combination -hr
  have hRHS : Filter.Tendsto (fun n : ℕ => (2 * Real.pi * Complex.I *
          (archimedeanResidue χ x n - ∑ ρ ∈ zerosInRect χ (T n), zeroSumMultTerm χ x ρ))
          - ((∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T n * Complex.I))
            - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T n * Complex.I)))
          + Complex.I • (∫ t : ℝ in (-(T n))..(T n),
              perronIntegrand χ x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)))
        Filter.atTop (𝓝 (2 * Real.pi * Complex.I * (archimedeanLimit χ x
          - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ))) := by
    have h1 := (hA.sub hS).const_mul (2 * Real.pi * Complex.I)
    have h2 := h1.sub hH
    have h3 := h2.add hL
    simpa using h3
  have hlim := hRHS.congr' hEq
  have huniq := tendsto_nhds_unique hP hlim
  -- Cancel `i`: the full Perron integral is `2π·(archimedeanLimit − tsum)`.
  have hI : Complex.I * (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
      = Complex.I * (2 * (Real.pi : ℂ) * (archimedeanLimit χ x
        - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ)) := by
    have h := huniq
    simp only [smul_eq_mul] at h
    linear_combination h
  have hPeq : (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
      = 2 * (Real.pi : ℂ) * (archimedeanLimit χ x
        - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ) :=
    mul_left_cancel₀ Complex.I_ne_zero hI
  -- The smoothed Perron formula, in `perronIntegrand` form.
  have hperron : (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
      = ∫ t : ℝ, (-(deriv (DirichletCharacter.LFunction χ) (2 + t * Complex.I)
        / DirichletCharacter.LFunction χ (2 + t * Complex.I)))
        * (x : ℂ) ^ (2 + t * Complex.I) / ((2 + t * Complex.I) * (3 + t * Complex.I)) := by
    congr 1
    ext t
    unfold perronIntegrand
    congr 1
    ring
  have hpsi : chebPsiSmooth χ x
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I) := by
    rw [smoothedPerron χ hx, hperron]
  -- Hence `ψ + tsum = archimedeanLimit`, and the bound follows.
  have hfinal : chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ
      = archimedeanLimit χ x := by
    have hpi2 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
      have h : ((2 : ℝ) * Real.pi) ≠ 0 :=
        mul_ne_zero (by norm_num) Real.pi_ne_zero
      exact_mod_cast h
    have hmul : (1 / (2 * (Real.pi : ℂ))) *
          (2 * (Real.pi : ℂ) * (archimedeanLimit χ x
            - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ))
        = archimedeanLimit χ x - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ := by
      rw [← mul_assoc, one_div_mul_cancel hpi2, one_mul]
    rw [hpsi, hPeq, hmul]
    exact sub_add_cancel _ _
  rw [hfinal]
  exact harchbound x hx
/-! ### Axiom audit -/

#print axioms smoothedExplicitResidueGapCorrected_of_identities
#print axioms intervalIntegral_trunc_tendsto_of_integrable_real
#print axioms farLeftTruncIntegral_tendsto_zero
#print axioms horizontalIntegral_tendsto_zero_left

end ExplicitFormulaCore
