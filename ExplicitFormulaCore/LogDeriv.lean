import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Digamma
import ExplicitFormulaCore.ZeroCounting

open scoped Topology
open scoped ComplexConjugate

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-!
# Log-derivative off the critical line (3CORE-2, blocker (B))

Target (E-TRACE §9.3, verbatim up to the `GRHZerosOnLine` correction —
`GRHZerosOnLine` takes no character argument in `Basic.lean`):
`logDeriv_offLine_of_circle_bound` (PROVED Dec 9): GRH + the digamma bound (A, proved
as `digamma_bound`, C = 10) + `circle_bound` (proved, K = 30) imply
`∃ C₀ ≥ 0, ∀ ε ∈ (0,1], ∀ s, 1/2+ε ≤ s.re → s.re ≤ 2 →
‖(L'/L)(s)‖ ≤ (C₀/ε)·(log(N(|s.im|+2)))²`, for χ ≠ 1.

Status (Dec 9, 2026): REDUCTION, not the full proof. What is proved
here (all exit 0, standard axioms):

* (C4) `LFunction_norm_ge_quarter_of_re_eq_two` — `|L(χ, 2+it)| ≥ 1/4`.
* (C3) `divisor_sum_le_of_sup_bound` — Jensen disc zero count from a
  sup bound on the outer circle (the exact multiplicity-weighted count
  the differentiated Poisson–Jensen zero sum needs).
* (C1) `gammaFactor_logDeriv_bound` — the gamma-factor log-derivative
  is only `O(log (N(|t|+2)))`, from `digamma_bound` shifted to
  `Re w ≥ 1/4` (`digamma_norm_le_of_quarter_re`) plus the exact
  log-derivative identities `Gammaℝ_logDeriv_eq`,
  `gammaFactor_logDeriv_eq_of_even/odd`.
* (C2) `logDeriv_LFunction_eq_logDeriv_completed_sub_gamma` — the
  transfer `(L'/L) = (ξ'/ξ) - (γ'/γ)` where `L ≠ 0`, reducing (B) to a
  bound on `(ξ'/ξ)`.
* (D1) `interval_zero_count_of_convexity` — the short-interval zero
  count, conditional on the convexity bound (B2), now proved below for
  `χ ≠ 1`, so (D1) is unconditional for `χ ≠ 1` once fed the bound.
* (B2) `LFunctionConvexityBound_of_ne_one` — the convexity bound for `L`
  in the strip, for every `χ ≠ 1` (C = 8·∏_{p|N}(1+p), A = 7/2), via the
  sharp gamma ratio from the reflection formula, three-lines on
  `L·(z+2)^(-3/2)`, and the primitive-character reduction; the def is
  false for `χ = 1` (`not_LFunctionConvexityBound_one`, pole at `s = 1`).

Former blocker (B1), now proved (`differentiatedPoissonJensen_proof`,
Dec 9, 2026, exit 0, standard axioms only):

* (B1) `differentiatedPoissonJensen` — the differentiated
  Poisson–Jensen formula for analytic functions on a disc. Mathlib has
  Jensen's formula and the Poisson kernel, but no differentiated
  version and no Hadamard product.
(B2) is proved below (`LFunctionConvexityBound_of_ne_one`); the sharp gamma
ratio came from the reflection formula, not the digamma series (see §12 of
`research/E-TRACE.md`).

The assembly (B1) + (D1) + (C1) + (C2) + `circle_bound` ⟹ (B) is
sketched in `research/E-TRACE.md` §11. The target itself is stated as
the `Prop` def `logDerivOffLineBound` below (same shape as the
hypothesis the exponent-3 assembly
`smoothed_explicit_bound_of_logDeriv_bound_offLine` consumes).
-/

/-- (C4) Elementary lower bound for `|L(χ, 2+it)|`: the Dirichlet series
at `Re s = 2` is `1 + O(ζ(2) - 1 - 1/4)`, and `ζ(2) - 5/4 = π²/6 - 5/4 ≤ 3/4`
since `π < 3.15`. Hence `|L| ≥ 1/4`. -/
theorem LFunction_norm_ge_quarter_of_re_eq_two (χ : DirichletCharacter ℂ N) {t : ℝ} :
    (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ := by
  have hsre : (2 + t * Complex.I).re = 2 := by simp
  have hs1 : (1 : ℝ) < (2 + t * Complex.I).re := by rw [hsre]; norm_num
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (χ ·) (2 + t * Complex.I) n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_def]
    · simp only [LSeries.term_def, hn0, ite_false]
      have hnorm : ‖(n : ℂ) ^ (2 + t * Complex.I)‖ = (n : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _, hsre, Real.rpow_two]
      rw [norm_div, hnorm]
      gcongr
      exact DirichletCharacter.norm_le_one χ n
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsumf : Summable (LSeries.term (χ ·) (2 + t * Complex.I)) :=
    Summable.of_norm_bounded hsum2 hterm
  have hsplit := hsumf.sum_add_tsum_nat_add 2
  have h01 : ∑ n ∈ Finset.range 2, LSeries.term (χ ·) (2 + t * Complex.I) n = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [LSeries.term_def]
  have htail : ‖∑' n : ℕ, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)‖ ≤ 3 / 4 := by
    have hnormtail : Summable (fun n : ℕ => ‖LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)‖) :=
      (summable_nat_add_iff (f := fun n : ℕ => ‖LSeries.term (χ ·) (2 + t * Complex.I) n‖) 2).mpr
        hsumf.norm
    have hsumtail : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 2).mpr hsum2
    have htailval : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
      have hsplit2 := hsum2.sum_add_tsum_nat_add 2
      have hrange : ∑ n ∈ Finset.range 2, (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) n = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      rw [hrange, hasSum_zeta_two.tsum_eq] at hsplit2
      have hpi : Real.pi ^ 2 ≤ 21 / 2 := by
        have h := Real.pi_lt_d2
        have hpos := Real.pi_pos
        nlinarith [h, hpos]
      linarith [hsplit2, hpi]
    calc ‖∑' n : ℕ, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)‖ :=
          norm_tsum_le_tsum_norm hnormtail
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          Summable.tsum_le_tsum (fun n => hterm (n + 2)) hnormtail hsumtail
      _ ≤ 3 / 4 := htailval
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  show (1 : ℝ) / 4 ≤ ‖∑' n, LSeries.term (χ ·) (2 + t * Complex.I) n‖
  have hL : (∑' n, LSeries.term (χ ·) (2 + t * Complex.I) n)
      = 1 + ∑' n, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2) := by
    rw [← hsplit, h01]
  have hnorm1 : (1 : ℝ) ≤ ‖∑' n, LSeries.term (χ ·) (2 + t * Complex.I) n‖
      + ‖∑' n, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)‖ := by
    have heq : (1 : ℂ) = (∑' n, LSeries.term (χ ·) (2 + t * Complex.I) n)
        - (∑' n, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2)) := by
      rw [hL]; ring
    have h := norm_sub_le (∑' n, LSeries.term (χ ·) (2 + t * Complex.I) n)
      (∑' n, LSeries.term (χ ·) (2 + t * Complex.I) (n + 2))
    rw [← heq, norm_one] at h
    exact h
  linarith [htail, hnorm1]

/-- (C3) Disc zero count from a sup bound on the outer circle, via
`AnalyticOnNhd.sum_divisor_le` (Jensen) with centre `2+it`, inner radius
`2`, outer radius `5/2`. The count is multiplicity-weighted, exactly as
the differentiated Poisson–Jensen zero sum needs it. -/
theorem divisor_sum_le_of_sup_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M) :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (5 / 4) := by
  have hLne : DirichletCharacter.LFunction χ (2 + t * Complex.I) ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hbound' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(5 : ℝ) / 2|,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at hz
    exact hbound z hz
  have h := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 2) (R := 5 / 2)
    (f := DirichletCharacter.LFunction χ) (by norm_num) (by norm_num) hM hA hLne hbound'
  have h54 : (5 : ℝ) / 2 / 2 = 5 / 4 := by norm_num
  rw [h54, show |(2 : ℝ)| = 2 by norm_num] at h
  have hlog : Real.log (M / ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖)
      ≤ Real.log (4 * M) := by
    apply Real.log_le_log (by positivity)
    have hge := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    have hpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ :=
      norm_pos_iff.mpr hLne
    rw [div_le_iff₀ hpos]
    have h1 : (1 : ℝ) / 4 * (4 * M)
        ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have h2 : (1 : ℝ) / 4 * (4 * M) = M := by ring
    rw [h2] at h1
    calc M ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) := h1
      _ = 4 * M * ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ := by ring
  refine le_trans h ?_
  exact div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))



/-- Digamma bound shifted to `Re w ≥ 1/4`, via the recurrence
`ψ(w+2) = ψ(w) + 1/w + 1/(w+1)` and `digamma_bound` at `w+2`. The
constant is `(2 * max Cd 0 + 8)` where `Cd` is the constant from
`digamma_bound`. -/
lemma digamma_norm_le_of_quarter_re :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, (1 : ℝ) / 4 ≤ w.re →
      ‖Complex.digamma w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨Cd, hCd⟩ := digamma_bound
  refine ⟨2 * max Cd 0 + 8, by have h := le_max_right Cd 0; linarith, fun w hw => ?_⟩
  have hwne : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m h
    have hre : w.re = -((m : ℕ) : ℝ) := by
      have h2 := congrArg Complex.re h
      simpa using h2
    have hm : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
    linarith [hw]
  have hsum : ∑ k ∈ Finset.range 2, (w + (k : ℂ))⁻¹ = w⁻¹ + (w + 1)⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hrec : Complex.digamma (w + 2) = Complex.digamma w + w⁻¹ + (w + 1)⁻¹ := by
    have h := Complex.digamma_apply_add_nat hwne 2
    rw [hsum] at h
    rw [add_assoc]
    exact_mod_cast h
  have hw2re : (1 : ℝ) ≤ (w + 2).re := by
    have hre : (w + 2).re = w.re + 2 := by simp
    linarith
  have hdig2 := hCd (w + 2) hw2re
  have hnormw : (1 : ℝ) / 4 ≤ ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)] at h
    linarith
  have hinv1 : ‖w⁻¹‖ ≤ 4 := by
    rw [norm_inv, inv_eq_one_div]
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 / 4 by norm_num) hnormw
    rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num] at h
    exact h
  have hinv2 : ‖(w + 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_eq_one_div]
    have hnormw1 : (1 : ℝ) ≤ ‖w + 1‖ := by
      have h := Complex.abs_re_le_norm (w + 1)
      have hre : (w + 1).re = w.re + 1 := by simp
      rw [hre, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re + 1)] at h
      linarith
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hnormw1
    simpa using h
  have hlog : Real.log (2 + ‖w + 2‖) ≤ 2 * Real.log (2 + ‖w‖) := by
    have h2 : ‖w + 2‖ ≤ ‖w‖ + 2 := by
      calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + 2 := by simp
    have h1 : (2 : ℝ) + ‖w + 2‖ ≤ (2 + ‖w‖) ^ 2 := by nlinarith [h2, norm_nonneg w]
    calc Real.log (2 + ‖w + 2‖) ≤ Real.log ((2 + ‖w‖) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (2 + ‖w‖) := by rw [Real.log_pow]; ring
  have hCd0 : ‖Complex.digamma (w + 2)‖ ≤ max Cd 0 * Real.log (2 + ‖w + 2‖) :=
    le_trans hdig2 (mul_le_mul_of_nonneg_right (le_max_left Cd 0)
      (Real.log_nonneg (by linarith [norm_nonneg (w + 2)])))
  have hψ : Complex.digamma w = Complex.digamma (w + 2) - w⁻¹ - (w + 1)⁻¹ := by
    rw [hrec]; ring
  rw [hψ]
  calc ‖Complex.digamma (w + 2) - w⁻¹ - (w + 1)⁻¹‖
      ≤ ‖Complex.digamma (w + 2)‖ + ‖w⁻¹‖ + ‖(w + 1)⁻¹‖ := by
        calc ‖Complex.digamma (w + 2) - w⁻¹ - (w + 1)⁻¹‖
            ≤ ‖Complex.digamma (w + 2) - w⁻¹‖ + ‖(w + 1)⁻¹‖ := norm_sub_le _ _
          _ ≤ (‖Complex.digamma (w + 2)‖ + ‖w⁻¹‖) + ‖(w + 1)⁻¹‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ max Cd 0 * Real.log (2 + ‖w + 2‖) + 4 + 1 :=
        add_le_add (add_le_add hCd0 hinv1) hinv2
    _ ≤ max Cd 0 * (2 * Real.log (2 + ‖w‖)) + 5 := by
        have h := mul_le_mul_of_nonneg_left hlog (le_max_right Cd 0)
        linarith [h]
    _ = (2 * max Cd 0) * Real.log (2 + ‖w‖) + 5 := by ring
    _ ≤ (2 * max Cd 0 + 8) * Real.log (2 + ‖w‖) := by
        have h5 : (5 : ℝ) ≤ 8 * Real.log (2 + ‖w‖) := by
          have h2 := Real.log_two_gt_d9
          have hle : Real.log 2 ≤ Real.log (2 + ‖w‖) :=
            Real.log_le_log (by norm_num) (by linarith [norm_nonneg w])
          linarith
        have hL : (0 : ℝ) ≤ Real.log (2 + ‖w‖) :=
          Real.log_nonneg (by linarith [norm_nonneg w])
        have hnn : (0 : ℝ) ≤ 2 * max Cd 0 := by
          have h := le_max_right Cd 0; linarith
        nlinarith [h5, mul_nonneg hnn hL]

/-- The log-derivative of `Gammaℝ` as a `HasDerivAt` statement, for
`Re w > 0`: `Gammaℝ w = π^{-w/2} Γ(w/2)`, so
`(Gammaℝ)'/Gammaℝ = -(log π)/2 + ψ(w/2)/2`. -/
lemma hasDerivAt_Gammaℝ {w : ℂ} (hw : (0 : ℝ) < w.re) :
    HasDerivAt Complex.Gammaℝ
      (Complex.Gammaℝ w * (-(Real.log Real.pi) / 2 + Complex.digamma (w / 2) / 2)) w := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hAfun : (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2))
      = fun u => Complex.exp (↑(Real.log Real.pi) * (-u / 2)) := by
    funext u
    rw [Complex.cpow_def_of_ne_zero hpi, ← Complex.ofReal_log Real.pi_pos.le]
  have hlin : HasDerivAt (fun u : ℂ => (-u) / 2) ((-1 : ℂ) / 2) w := by
    exact ((hasDerivAt_id w).neg.div_const (2 : ℂ))
  have hmul : HasDerivAt (fun u : ℂ => ↑(Real.log Real.pi) * ((-u) / 2))
      (↑(Real.log Real.pi) * ((-1 : ℂ) / 2)) w :=
    hlin.const_mul (↑(Real.log Real.pi))
  have hAexp : HasDerivAt (fun u : ℂ => Complex.exp (↑(Real.log Real.pi) * ((-u) / 2)))
      (Complex.exp (↑(Real.log Real.pi) * ((-w) / 2))
        * (↑(Real.log Real.pi) * ((-1 : ℂ) / 2))) w :=
    HasDerivAt.cexp hmul
  have hsA : (Real.pi : ℂ) ^ (-w / 2)
      = Complex.exp (↑(Real.log Real.pi) * (-w / 2)) := by
    rw [Complex.cpow_def_of_ne_zero hpi, ← Complex.ofReal_log Real.pi_pos.le]
  have hA : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2))
      ((Real.pi : ℂ) ^ (-w / 2) * (↑(Real.log Real.pi) * ((-1 : ℂ) / 2))) w := by
    rw [hAfun]
    exact hAexp.congr_deriv (by rw [← hsA])
  have hG : DifferentiableAt ℂ Complex.Gamma (w / 2) :=
    Complex.differentiableAt_Gamma _ (by
      intro m h
      have hsre2 : (0 : ℝ) < (w / 2).re := by
        have h2 : (w / 2).re = w.re / 2 := by simp
        linarith
      have hre : (w / 2).re = (-((m : ℕ) : ℂ)).re := congrArg Complex.re h
      have hm : (-((m : ℕ) : ℂ)).re = -((m : ℕ) : ℝ) := by simp
      rw [hm] at hre
      have hmn : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      linarith)
  have hhalf : HasDerivAt (fun u : ℂ => u / 2) ((1 : ℂ) / 2) w :=
    (hasDerivAt_id w).div_const (2 : ℂ)
  have hcomp := hG.hasDerivAt.comp w hhalf
  have hneG : Complex.Gamma (w / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    have h2 : (w / 2).re = w.re / 2 := by simp
    linarith
  have hdig : Complex.digamma (w / 2)
      = deriv Complex.Gamma (w / 2) / Complex.Gamma (w / 2) := by
    rw [Complex.digamma_def, logDeriv_apply]
  have hderiv : deriv Complex.Gamma (w / 2)
      = Complex.digamma (w / 2) * Complex.Gamma (w / 2) := by
    rw [hdig, div_mul_cancel₀ _ hneG]
  have hB : HasDerivAt (fun u : ℂ => Complex.Gamma (u / 2))
      (Complex.digamma (w / 2) * Complex.Gamma (w / 2) * (1 / 2)) w := by
    refine hcomp.congr_deriv ?_
    rw [hderiv]
  have hprod : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2))
      ((Real.pi : ℂ) ^ (-w / 2) * (↑(Real.log Real.pi) * ((-1 : ℂ) / 2))
          * Complex.Gamma (w / 2)
        + (Real.pi : ℂ) ^ (-w / 2)
          * (Complex.digamma (w / 2) * Complex.Gamma (w / 2) * (1 / 2))) w :=
    hA.mul hB
  have hfun : Complex.Gammaℝ
      = fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2) := by
    funext u
    exact Complex.Gammaℝ_def u
  rw [hfun]
  exact hprod.congr_deriv (by ring)

/-- Log-derivative of `Gammaℝ`. -/
lemma Gammaℝ_logDeriv_eq {w : ℂ} (hw : (0 : ℝ) < w.re) :
    deriv Complex.Gammaℝ w / Complex.Gammaℝ w
      = -(Real.log Real.pi) / 2 + Complex.digamma (w / 2) / 2 := by
  have hne : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw
  rw [(hasDerivAt_Gammaℝ hw).deriv, mul_div_cancel_left₀ _ hne]

omit [NeZero N] in
/-- Log-derivative of the gamma factor, even case. -/
lemma gammaFactor_logDeriv_eq_of_even {χ : DirichletCharacter ℂ N} (hχe : χ.Even)
    {s : ℂ} (hs : (0 : ℝ) < s.re) :
    deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s
      = -(Real.log Real.pi) / 2 + Complex.digamma (s / 2) / 2 := by
  have hγfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
    funext u
    exact hχe.gammaFactor_def u
  rw [hγfun]
  exact Gammaℝ_logDeriv_eq hs

omit [NeZero N] in
/-- Log-derivative of the gamma factor, odd case. -/
lemma gammaFactor_logDeriv_eq_of_odd {χ : DirichletCharacter ℂ N} (hχo : χ.Odd)
    {s : ℂ} (hs : (0 : ℝ) < s.re) :
    deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s
      = -(Real.log Real.pi) / 2 + Complex.digamma ((s + 1) / 2) / 2 := by
  have hγfun : DirichletCharacter.gammaFactor χ
      = Complex.Gammaℝ ∘ (fun u => u + 1) := by
    funext u
    exact hχo.gammaFactor_def u
  have hs1 : (0 : ℝ) < (s + 1).re := by
    have hre : (s + 1).re = s.re + 1 := by simp
    linarith
  have hderiv : deriv (DirichletCharacter.gammaFactor χ) s
      = deriv Complex.Gammaℝ (s + 1) := by
    rw [hγfun]
    have hd : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) :=
      (hasDerivAt_Gammaℝ hs1).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => u + 1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).differentiableAt
    have h1 : deriv (fun u : ℂ => u + 1) s = 1 := by simp
    rw [deriv_comp s hd hd2, h1, mul_one]
  have hγs : DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + 1) := hχo.gammaFactor_def s
  rw [hderiv, hγs]
  exact Gammaℝ_logDeriv_eq hs1

/-- (C1) The gamma-factor log-derivative bound: on `1/2 ≤ Re s ≤ 2`,
`‖(γ'/γ)(s)‖ ≤ C * log (N * (|Im s| + 2))`, from the digamma bound
(shifted to `Re w ≥ 1/4`) plus the exact log-derivative identities
above. In particular the gamma part is only `O(log)`, far below the
`C₀/ε * log²` shape of the off-line bound. -/
theorem gammaFactor_logDeriv_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s‖
        ≤ C * Real.log (N * (|s.im| + 2)) := by
  obtain ⟨Cd, hCd0, hCd⟩ := digamma_norm_le_of_quarter_re
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine ⟨Cd + 2, by linarith, fun s hs1 hs2 => ?_⟩
  have hspos : (0 : ℝ) < s.re := by linarith
  have hnorms : ‖s‖ ≤ 2 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    have habs : |s.re| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hLpos : (0 : ℝ) < Real.log (N * (|s.im| + 2)) := by
    apply Real.log_pos
    calc (1 : ℝ) < 2 * 2 := by norm_num
      _ ≤ (N : ℝ) * (|s.im| + 2) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg s.im])
            (by norm_num) (by positivity)
  have hlogpi : Real.log Real.pi ≤ Real.log (N * (|s.im| + 2)) := by
    apply Real.log_le_log Real.pi_pos
    calc Real.pi ≤ 4 := Real.pi_lt_four.le
      _ ≤ (N : ℝ) * (|s.im| + 2) := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ ≤ (N : ℝ) * (|s.im| + 2) :=
                mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg s.im])
                  (by norm_num) (by positivity)
  have key : ∀ w : ℂ, (1 : ℝ) / 4 ≤ w.re → ‖w‖ ≤ 2 + |s.im| →
      ‖Complex.digamma w‖ ≤ Cd * Real.log (N * (|s.im| + 2)) := by
    intro w hw1 hw2
    calc ‖Complex.digamma w‖ ≤ Cd * Real.log (2 + ‖w‖) := hCd w hw1
      _ ≤ Cd * Real.log (N * (|s.im| + 2)) := by
          apply mul_le_mul_of_nonneg_left _ hCd0
          apply Real.log_le_log (by positivity)
          calc (2 : ℝ) + ‖w‖ ≤ 2 + (2 + |s.im|) := by linarith
            _ = 4 + |s.im| := by ring
            _ ≤ 2 * (|s.im| + 2) := by linarith [abs_nonneg s.im]
            _ ≤ (N : ℝ) * (|s.im| + 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hN2)
                  (by linarith [abs_nonneg s.im])
  have hlogpi_pos : (0 : ℝ) < Real.log Real.pi :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have fin : ∀ ψv : ℂ, ‖ψv‖ ≤ Cd * Real.log (N * (|s.im| + 2)) →
      ‖(-((Real.log Real.pi : ℂ))) / 2 + ψv / 2‖
        ≤ (Cd + 2) * Real.log (N * (|s.im| + 2)) := by
    intro ψv hψv
    calc ‖(-((Real.log Real.pi : ℂ))) / 2 + ψv / 2‖
        ≤ ‖(-((Real.log Real.pi : ℂ))) / 2‖ + ‖ψv / 2‖ := norm_add_le _ _
      _ = Real.log Real.pi / 2 + ‖ψv‖ / 2 := by
          congr 1
          · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hlogpi_pos, h2norm]
          · rw [norm_div, h2norm]
      _ ≤ Real.log (N * (|s.im| + 2)) / 2
            + Cd * Real.log (N * (|s.im| + 2)) / 2 := by
          apply add_le_add _ _
          · linarith [hlogpi]
          · linarith [hψv]
      _ = (Cd + 1) / 2 * Real.log (N * (|s.im| + 2)) := by ring
      _ ≤ (Cd + 2) * Real.log (N * (|s.im| + 2)) := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          linarith [hCd0]
  rcases χ.even_or_odd with hχe | hχo
  · rw [gammaFactor_logDeriv_eq_of_even hχe hspos]
    apply fin
    apply key
    · have h2 : (s / 2).re = s.re / 2 := by simp
      linarith
    · have h : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, h2norm]
      rw [h]
      linarith [hnorms, abs_nonneg s.im]
  · rw [gammaFactor_logDeriv_eq_of_odd hχo hspos]
    apply fin
    apply key
    · have h2 : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
      linarith
    · have h : ‖(s + 1) / 2‖ = ‖s + 1‖ / 2 := by rw [norm_div, h2norm]
      rw [h]
      have h3 : ‖s + 1‖ ≤ ‖s‖ + 1 := by
        calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ + 1 := by simp
      linarith [hnorms, h3, abs_nonneg s.im]

/-- (C2) Transfer: where `L(s) ≠ 0`, the log-derivative of `L` is the
log-derivative of the completed function minus the log-derivative of
the gamma factor. This reduces the off-line bound (B) to a bound on
`(ξ'/ξ)(s)` plus the proved gamma bound (C1). -/
theorem logDeriv_LFunction_eq_logDeriv_completed_sub_gamma
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re)
    (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s
        - deriv (DirichletCharacter.gammaFactor χ) s
          / DirichletCharacter.gammaFactor χ s := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hγne : DirichletCharacter.gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with hχe | hχo
    · rw [hχe.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [hχo.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]; linarith)
  have hξ : DirichletCharacter.completedLFunction χ s
      = DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s :=
    completedLFunction_eq_mul_gammaFactor χ (Or.inl hsne) hγne
  have hLdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hχ) s
  have hγdiff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
    rcases χ.even_or_odd with hχe | hχo
    · have hγfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
        funext u
        exact hχe.gammaFactor_def u
      rw [hγfun]
      exact (hasDerivAt_Gammaℝ (by linarith : (0 : ℝ) < s.re)).differentiableAt
    · have hγfun : DirichletCharacter.gammaFactor χ
          = Complex.Gammaℝ ∘ (fun u => u + 1) := by
        funext u
        exact hχo.gammaFactor_def u
      rw [hγfun]
      have hs1 : (0 : ℝ) < (s + 1).re := by
        have hre : (s + 1).re = s.re + 1 := by simp
        linarith
      exact ((hasDerivAt_Gammaℝ hs1).comp s
        ((hasDerivAt_id s).add_const (1 : ℂ))).differentiableAt
  have hderivξ : deriv (DirichletCharacter.completedLFunction χ) s
      = deriv (DirichletCharacter.LFunction χ) s * DirichletCharacter.gammaFactor χ s
        + DirichletCharacter.LFunction χ s
          * deriv (DirichletCharacter.gammaFactor χ) s := by
    have heq : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
        (fun z => DirichletCharacter.LFunction χ z
          * DirichletCharacter.gammaFactor χ z) := by
      show ∀ᶠ z in 𝓝 s, DirichletCharacter.completedLFunction χ z
          = DirichletCharacter.LFunction χ z * DirichletCharacter.gammaFactor χ z
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨1 / 4, by norm_num, fun z hz => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hzre : (0 : ℝ) < z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          have h := Complex.abs_re_le_norm (z - s)
          simpa using h
        have h2 : ‖z - s‖ < 1 / 4 := hz
        have h3 : s.re - 1 / 4 ≤ z.re := by
          have h4 := neg_abs_le (z.re - s.re)
          linarith [h1, h2, h4]
        linarith
      have hzne : z ≠ 0 := by
        intro h
        rw [h] at hzre
        simp at hzre
      have hγzne : DirichletCharacter.gammaFactor χ z ≠ 0 := by
        rcases χ.even_or_odd with hχe | hχo
        · rw [hχe.gammaFactor_def]
          exact Complex.Gammaℝ_ne_zero_of_re_pos hzre
        · rw [hχo.gammaFactor_def]
          exact Complex.Gammaℝ_ne_zero_of_re_pos (by
            simp only [Complex.add_re, Complex.one_re]; linarith)
      exact completedLFunction_eq_mul_gammaFactor χ (Or.inl hzne) hγzne
    rw [heq.deriv_eq]
    exact deriv_mul hLdiff hγdiff
  rw [hderivξ, hξ]
  field_simp
  ring


omit [NeZero N] in
/-- `log (N(|t|+2)) ≥ 1` for `N ≥ 2` (used to absorb `O(log)` terms
into `O(log²)` terms and constants into `log` multiples). -/
lemma one_le_log_N_add_two {t : ℝ} (hN2 : 2 ≤ N) :
    (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by
  have h1 : (4 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (N : ℝ) * (|t| + 2) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg t])
            (by norm_num) (by positivity)
  have h2 : Real.log 4 ≤ Real.log ((N : ℝ) * (|t| + 2)) :=
    Real.log_le_log (by norm_num) h1
  have h3 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- (B2) Convexity bound for `L` in the strip (PROVED for `χ ≠ 1` as
`LFunctionConvexityBound_of_ne_one`, C = 8·∏_{p|N}(1+p), A = 7/2; FALSE for
`χ = 1`, see `not_LFunctionConvexityBound_one`):
`‖L(χ, z)‖ ≤ C * (N(|Im z|+2))^A` for `-1 ≤ Re z ≤ 2`. The proof uses the
sharp gamma ratio (Stirling-grade) from the reflection formula, three-lines
on `L·(z+2)^(-3/2)`, and the primitive-character reduction; see the file
header and E-TRACE §12. -/
def LFunctionConvexityBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
    ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A

/-- (D1) Short-interval zero count from convexity: the
multiplicity-weighted number of zeros in the disc of radius `2` about
`2+it` is `O(log (N(|t|+2)))`. The disc contains every zero with
`|Im ρ - t| ≤ 1` (since `|ρ - (2+it)|² = (2-Re ρ)² + (Im ρ - t)² ≤
9/4 + 1 < 4`), so this is the shell count the differentiated
Poisson–Jensen zero sum needs. -/
theorem interval_zero_count_of_convexity {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hconv : LFunctionConvexityBound χ) {t : ℝ} :
    ∃ K : ℝ, 0 ≤ K ∧
      ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
        ≤ K * Real.log (N * (|t| + 2)) := by
  obtain ⟨C, A, hC, hA, hbound⟩ := hconv
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlogN : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set X : ℝ := (N : ℝ) * (|t| + 5) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    calc (1 : ℝ) ≤ 2 * 5 := by norm_num
      _ ≤ (N : ℝ) * (|t| + 5) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg t])
            (by norm_num) (by positivity)
  have hXrpow : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX1 hA
  set M : ℝ := max 2 (C * X ^ A) with hMdef
  have hM : (1 : ℝ) ≤ M := by
    rw [hMdef]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 5 / 2 := by
      have h := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).re = z.re - 2 := by simp
      rwa [h2] at h
    have him : |z.im - t| ≤ 5 / 2 := by
      have h := Complex.abs_im_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).im = z.im - t := by simp
      rwa [h2] at h
    have hre1 : (-1 : ℝ) ≤ z.re := by
      have h3 := neg_abs_le (z.re - 2)
      linarith
    have him2 : |z.im| ≤ |t| + 5 / 2 := by
      calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |z.im - t| + |t| := abs_add_le _ _
        _ ≤ 5 / 2 + |t| := by linarith [him]
        _ = |t| + 5 / 2 := by ring
    by_cases hz2 : z.re ≤ 2
    · have hb := hbound z hre1 hz2
      have hmono : (N : ℝ) * (|z.im| + 2) ≤ X := by
        rw [hXdef]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [him2, abs_nonneg t]
      have hrpow : ((N : ℝ) * (|z.im| + 2)) ^ A ≤ X ^ A :=
        Real.rpow_le_rpow (by positivity) hmono hA
      calc ‖DirichletCharacter.LFunction χ z‖
          ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A := hb
        _ ≤ C * X ^ A := mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
    · push Not at hz2
      have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ z.re)
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ Real.pi ^ 2 / 6 := hb
        _ ≤ 2 := by
            have hpi : Real.pi ^ 2 ≤ 12 := by
              have h := Real.pi_lt_d2
              have hpos := Real.pi_pos
              nlinarith [h, hpos]
            linarith
        _ ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hcount := divisor_sum_le_of_sup_bound hχ hM hsup
  have h4M : (4 : ℝ) * M ≤ 4 * (2 + C) * X ^ A := by
    rw [hMdef]
    have h1 : (2 : ℝ) ≤ (2 + C) * X ^ A := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * X ^ A :=
            mul_le_mul_of_nonneg_left hXrpow (by norm_num)
        _ ≤ (2 + C) * X ^ A :=
            mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h2 : C * X ^ A ≤ (2 + C) * X ^ A :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h3 := max_le h1 h2
    calc (4 : ℝ) * max 2 (C * X ^ A) ≤ 4 * ((2 + C) * X ^ A) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (2 + C) * X ^ A := by ring
  have hlog4M : Real.log (4 * M) ≤ Real.log (4 * (2 + C) * X ^ A) :=
    Real.log_le_log (by positivity) h4M
  have hlogX : Real.log X ≤ Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) := by
    have hle : X ≤ (5 / 2) * ((N : ℝ) * (|t| + 2)) := by
      rw [hXdef]
      have h1 : (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 := abs_nonneg t
        linarith
      calc (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := h1
        _ = (5 / 2) * ((N : ℝ) * (|t| + 2)) := by ring
    calc Real.log X ≤ Real.log ((5 / 2) * ((N : ℝ) * (|t| + 2))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) :=
          Real.log_mul (by norm_num) (by positivity)
  have hlog4M2 : Real.log (4 * (2 + C) * X ^ A)
      = Real.log (4 * (2 + C)) + A * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  refine ⟨(Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4), ?_, ?_⟩
  · apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  · calc ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
        ≤ Real.log (4 * M) / Real.log (5 / 4) := hcount
      _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
            * Real.log ((N : ℝ) * (|t| + 2)) / Real.log (5 / 4) := by
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
          calc Real.log (4 * M) ≤ Real.log (4 * (2 + C)) + A * Real.log X := by
                rw [← hlog4M2]; exact hlog4M
            _ ≤ Real.log (4 * (2 + C))
                  + A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2))) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogX hA)
            _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                  * Real.log ((N : ℝ) * (|t| + 2)) := by
                have hc1 : Real.log (4 * (2 + C))
                    ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) := by
                  have h0 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
                    apply Real.log_nonneg
                    have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
                    linarith
                  calc Real.log (4 * (2 + C)) = Real.log (4 * (2 + C)) * 1 := by ring
                    _ ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                        mul_le_mul_of_nonneg_left hlogN h0
                have hc2 : A * Real.log (5 / 2)
                    ≤ A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2)) := by
                  calc A * Real.log (5 / 2) = (A * Real.log (5 / 2)) * 1 := by ring
                    _ ≤ (A * Real.log (5 / 2)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                        mul_le_mul_of_nonneg_left hlogN
                          (mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2)))
                have hc3 : A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)))
                    = A * Real.log (5 / 2)
                      + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
                rw [hc3]
                have hexp : (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                      * Real.log ((N : ℝ) * (|t| + 2))
                    = Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2))
                      + A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2))
                      + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
                rw [hexp]
                linarith [hc1, hc2]
      _ = ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4))
            * Real.log ((N : ℝ) * (|t| + 2)) := by
          rw [div_mul_eq_mul_div]

/-! ## Stage A: real/complex helper lemmas for (B2) -/

/-- Norm of a complex power with real exponent: `‖w ^ (c : ℂ)‖ = ‖w‖ ^ c` (rpow). -/
lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ‖w ^ (c : ℂ)‖ = ‖w‖ ^ c := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  have h1 : (Complex.log w * (c : ℂ)).re = Real.log ‖w‖ * c := by
    rw [Complex.mul_re, Complex.log_re]
    simp
  rw [h1, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw) c]

/-- `sinh x ≥ 0` for `x ≥ 0`. -/
lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (0:ℝ) ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-x)]

/-- `sinh x ≤ 0` for `x ≤ 0`. -/
lemma sinh_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.sinh x ≤ 0 := by
  rw [Real.sinh_eq]
  have hle : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos x]

/-- `‖sin z‖ ≤ exp |Im z|`, from `Complex.sin_eq`. -/
lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin_eq]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  have hsin : |Real.sin z.re| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hcos : |Real.cos z.re| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcosh0 : (0:ℝ) ≤ Real.cosh z.im := by
    rw [Real.cosh_eq]; positivity
  calc ‖(Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ)
          + (Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I‖
      ≤ ‖(Real.sin z.re : ℂ) * (Real.cosh z.im : ℂ)‖
          + ‖(Real.cos z.re : ℂ) * (Real.sinh z.im : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |Real.sin z.re| * Real.cosh z.im + |Real.cos z.re| * |Real.sinh z.im| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one, abs_of_nonneg hcosh0]
    _ ≤ 1 * Real.cosh z.im + 1 * |Real.sinh z.im| := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hsin hcosh0
        · exact mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
    _ = Real.cosh z.im + |Real.sinh z.im| := by rw [one_mul, one_mul]
    _ = Real.exp |z.im| := by
        rcases le_total (0:ℝ) z.im with him | him
        · rw [abs_of_nonneg him, abs_of_nonneg (sinh_nonneg_of_nonneg him),
            Real.cosh_add_sinh]
        · rw [abs_of_nonpos him, abs_of_nonpos (sinh_nonpos_of_nonpos him),
            ← Real.cosh_sub_sinh, sub_eq_add_neg]

/-- `coth x ≤ 1 + 1/x` for `x > 0` (via `exp (2x) ≥ 1 + 2x`). -/
lemma cosh_div_sinh_le {x : ℝ} (hx : 0 < x) :
    Real.cosh x / Real.sinh x ≤ 1 + 1 / x := by
  have hexp : (1:ℝ) < Real.exp (2 * x) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hden : (0:ℝ) < Real.exp (2 * x) - 1 := by linarith
  have h2x : (2:ℝ) * x ≤ Real.exp (2 * x) - 1 := by
    have h := Real.add_one_le_exp (2 * x)
    linarith
  have hEgt : (1:ℝ) < Real.exp x := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hx
  have hE : Real.exp (-x) = (Real.exp x)⁻¹ := by rw [← Real.exp_neg]
  have hE2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [show (2:ℝ) * x = x + x by ring, Real.exp_add]; ring
  have hsub : (0:ℝ) < Real.exp x - (Real.exp x)⁻¹ := by
    rw [sub_pos]
    exact lt_trans (inv_lt_one_of_one_lt₀ hEgt) hEgt
  have hE2ne : Real.exp x ^ 2 - 1 ≠ 0 := by
    have : (1:ℝ) < Real.exp x ^ 2 := by
      calc (1:ℝ) = 1 ^ 2 := (one_pow 2).symm
        _ < Real.exp x ^ 2 := by
            apply pow_lt_pow_left₀ hEgt (by norm_num) (by norm_num)
    exact ne_of_gt (by linarith)
  have hform : Real.cosh x / Real.sinh x = 1 + 2 / (Real.exp (2 * x) - 1) := by
    rw [Real.cosh_eq, Real.sinh_eq, hE, hE2]
    field_simp
    ring
  rw [hform]
  have hle : 2 / (Real.exp (2 * x) - 1) ≤ 2 / (2 * x) := by
    apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by linarith) h2x
  calc 1 + 2 / (Real.exp (2 * x) - 1) ≤ 1 + 2 / (2 * x) := by linarith
    _ = 1 + 1 / x := by rw [← div_div, div_self (by norm_num : (2:ℝ) ≠ 0), one_div]

/-- `tanh x ≤ 1` for `x ≥ 0`. -/
lemma sinh_div_cosh_le_one {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x / Real.cosh x ≤ 1 := by
  have hcosh : (0:ℝ) < Real.cosh x := by
    rw [Real.cosh_eq]; positivity
  rw [div_le_one hcosh]
  have hpos : (0:ℝ) < Real.exp (-x) := Real.exp_pos _
  have h : Real.sinh x ≤ Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  exact h

/-! ## Stage B: Gamma norm-squared identities and the sharp gamma ratio -/

lemma conj_I_div_two (t : ℝ) :
    conj ((t : ℂ) * Complex.I / 2) = -((t : ℂ) * Complex.I / 2) := by
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma re_I_div_two (t : ℝ) : ((t : ℂ) * Complex.I / 2).re = 0 := by simp

lemma im_I_div_two (t : ℝ) : ((t : ℂ) * Complex.I / 2).im = t / 2 := by simp

lemma ne_zero_I_div_two {t : ℝ} (ht : t ≠ 0) : (t : ℂ) * Complex.I / 2 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [im_I_div_two, Complex.zero_im] at him
  exact ht (by linarith)

lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rw [Real.sinh_eq]
  intro h
  have hsub : Real.exp x - Real.exp (-x) = 0 := by linarith
  have h2 := Real.exp_injective (sub_eq_zero.mp hsub)
  exact hx (by linarith)

lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : (0:ℝ) < Real.sinh x := by
  rw [Real.sinh_eq]
  have hle : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith [Real.exp_pos (-x)]

lemma rpow_three_halves_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (3/2 : ℝ)) ^ 2 = x ^ 3 := by
  have h : (x ^ (3/2 : ℝ)) ^ 2 = x ^ ((3/2 : ℝ) * (2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]
    norm_num
  rw [h]
  rw [show (3/2 : ℝ) * 2 = (3 : ℝ) by norm_num,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma norm_sq_eq_mul_conj_re (w : ℂ) : (‖w‖ : ℝ) ^ 2 = (w * conj w).re := by
  have hmc := Complex.mul_conj w
  have hre := congrArg Complex.re hmc
  rw [Complex.ofReal_re] at hre
  rw [← Complex.normSq_eq_norm_sq]
  exact hre.symm

/-- `‖Γ(1 - it/2)‖² = π|t| / (2 sinh(π|t|/2))` for `t ≠ 0`
(reflection formula + `Γ(1+u) = u·Γ(u)`). -/
lemma gamma_one_sub_norm_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖ ^ 2
      = Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2)) := by
  have hu0 : (t : ℂ) * Complex.I / 2 ≠ 0 := ne_zero_I_div_two ht
  have hconj : conj (Complex.Gamma (1 - (t : ℂ) * Complex.I / 2))
      = Complex.Gamma (1 + (t : ℂ) * Complex.I / 2) := by
    rw [← Complex.Gamma_conj]
    congr 1
    apply Complex.ext <;> simp [map_ofNat]
    all_goals ring
  have hnorm : (‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖ : ℝ) ^ 2
      = (Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
          * Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)).re := by
    rw [norm_sq_eq_mul_conj_re, hconj]
  rw [hnorm]
  have h1 : Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)
      = ((t : ℂ) * Complex.I / 2) * Complex.Gamma ((t : ℂ) * Complex.I / 2) := by
    simpa [add_comm] using Complex.Gamma_add_one ((t : ℂ) * Complex.I / 2) hu0
  have h2 : Complex.Gamma ((t : ℂ) * Complex.I / 2)
        * Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
      = (Real.pi : ℂ) / Complex.sin (Real.pi * ((t : ℂ) * Complex.I / 2)) :=
    Complex.Gamma_mul_Gamma_one_sub _
  have hsin : Complex.sin (Real.pi * ((t : ℂ) * Complex.I / 2))
      = (Real.sinh (Real.pi * t / 2) : ℂ) * Complex.I := by
    have hpi : Real.pi * ((t : ℂ) * Complex.I / 2)
        = ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsh : Real.sinh (Real.pi * t / 2) ≠ 0 := by
    apply sinh_ne_zero_of_ne_zero
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    exact div_ne_zero (mul_ne_zero (ne_of_gt hpi) ht) (by norm_num)
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hprod : Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
        * Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)
      = ((Real.pi * t / (2 * Real.sinh (Real.pi * t / 2)) : ℝ) : ℂ) := by
    rw [h1]
    have h3 : Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
          * (((t : ℂ) * Complex.I / 2) * Complex.Gamma ((t : ℂ) * Complex.I / 2))
        = ((t : ℂ) * Complex.I / 2)
          * ((Real.pi : ℂ) / Complex.sin (Real.pi * ((t : ℂ) * Complex.I / 2))) := by
      rw [← h2]; ring
    rw [h3, hsin]
    push_cast
    field_simp
  rw [hprod]
  simp only [Complex.ofReal_re]
  rcases lt_or_gt_of_ne ht with htneg | htpos
  · rw [abs_of_neg htneg]
    have hsinh : Real.sinh (Real.pi * t / 2) = -Real.sinh (Real.pi * (-t) / 2) := by
      have harg : Real.pi * t / 2 = -(Real.pi * (-t) / 2) := by ring
      rw [harg, Real.sinh_neg]
    have hsh2 : Real.sinh (Real.pi * (-t) / 2) ≠ 0 := by
      apply sinh_ne_zero_of_ne_zero
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      exact div_ne_zero (mul_ne_zero (ne_of_gt hpi) (by linarith)) (by norm_num)
    rw [hsinh]
    field_simp
  · rw [abs_of_pos htpos]

/-- `‖Γ(1/2 + it/2)‖² = π / cosh(πt/2)` for all `t`
(reflection formula + `sin(π/2 + w) = cos w`). -/
lemma gamma_half_add_norm_sq (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2)‖ ^ 2
      = Real.pi / Real.cosh (Real.pi * t / 2) := by
  have hconj : conj (Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2))
      = Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I / 2) := by
    rw [← Complex.Gamma_conj]
    congr 1
    apply Complex.ext <;> simp [map_ofNat]
    all_goals ring
  have hnorm : (‖Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2)‖ : ℝ) ^ 2
      = (Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2)
          * Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I / 2)).re := by
    rw [norm_sq_eq_mul_conj_re, hconj]
  rw [hnorm]
  have h2 : Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2)
        * Complex.Gamma (1 - (1 / 2 + (t : ℂ) * Complex.I / 2))
      = (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / 2 + (t : ℂ) * Complex.I / 2)) :=
    Complex.Gamma_mul_Gamma_one_sub _
  rw [show (1 : ℂ) - (1 / 2 + (t : ℂ) * Complex.I / 2)
      = 1 / 2 - (t : ℂ) * Complex.I / 2 by ring] at h2
  have hsin : Complex.sin (Real.pi * (1 / 2 + (t : ℂ) * Complex.I / 2))
      = (Real.cosh (Real.pi * t / 2) : ℂ) := by
    have harg : Real.pi * (1 / 2 + (t : ℂ) * Complex.I / 2)
        = Real.pi / 2 + ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, ← Complex.ofReal_cosh]
    simp
  have hprod : Complex.Gamma (1 / 2 + (t : ℂ) * Complex.I / 2)
        * Complex.Gamma (1 / 2 - (t : ℂ) * Complex.I / 2)
      = ((Real.pi / Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) := by
    rw [h2, hsin]
    exact (Complex.ofReal_div _ _).symm
  rw [hprod]
  simp only [Complex.ofReal_re]

/-- Sharp gamma ratio, even case: `‖Γ(1-it/2)/Γ(-1/2+it/2)‖ ≤ (|t|+2)^{3/2}`.
The two `‖Γ‖²` are exponentially small, but their ratio is polynomial:
`‖Γ(1-it/2)‖²/‖Γ(1/2+it/2)‖² = (|t|/2)·coth(π|t|/2)`. -/
lemma gamma_ratio_even {t : ℝ} :
    ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
        / Complex.Gamma (-1/2 + (t : ℂ) * Complex.I / 2)‖ ≤ (|t| + 2) ^ (3/2 : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero, add_zero, abs_zero,
      zero_add]
    rw [Complex.Gamma_one]
    have hG : ‖Complex.Gamma (-1/2 : ℂ)‖ = 2 * Real.sqrt Real.pi := by
      have h := Complex.Gamma_add_one (-1/2 : ℂ) (by norm_num)
      rw [show (-1/2 : ℂ) + 1 = 1/2 by norm_num, Complex.Gamma_one_half_eq] at h
      have hnorm : ‖(Real.pi : ℂ) ^ (1/2 : ℂ)‖ = Real.sqrt Real.pi := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.sqrt_eq_rpow]
        simp
      have hcon := congrArg (fun w : ℂ => ‖w‖) h
      rw [norm_mul, hnorm] at hcon
      have h12 : ‖(-1/2 : ℂ)‖ = 1/2 := by
        rw [show (-1/2 : ℂ) = ((-1/2 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
          Real.norm_eq_abs]
        norm_num
      rw [h12] at hcon
      linarith
    rw [norm_div, norm_one, hG]
    have hpi : (1:ℝ) ≤ Real.sqrt Real.pi := by
      have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      rwa [Real.sqrt_one] at h
    have h23 : (1:ℝ) ≤ (2:ℝ) ^ (3/2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    calc 1 / (2 * Real.sqrt Real.pi) ≤ 1 / 2 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            linarith [hpi]
      _ ≤ (2:ℝ) ^ (3/2 : ℝ) := by linarith [h23]
  · have hu0 : (t : ℂ) * Complex.I / 2 ≠ 0 := ne_zero_I_div_two ht
    have hne : (-1/2 + (t : ℂ) * Complex.I / 2) ≠ 0 := by
      intro h0
      have hre := Complex.abs_re_le_norm (-1/2 + (t : ℂ) * Complex.I / 2)
      have hre2 : (-1/2 + (t : ℂ) * Complex.I / 2).re = -1/2 := by
        simp
      rw [hre2, abs_of_neg (by norm_num : (-1/2:ℝ) < 0)] at hre
      rw [h0, norm_zero] at hre
      norm_num at hre
    have hG1 : Complex.Gamma (-1/2 + (t : ℂ) * Complex.I / 2)
        = Complex.Gamma (1/2 + (t : ℂ) * Complex.I / 2)
          / (-1/2 + (t : ℂ) * Complex.I / 2) := by
      have h := Complex.Gamma_add_one (-1/2 + (t : ℂ) * Complex.I / 2) hne
      rw [show (-1/2 + (t : ℂ) * Complex.I / 2) + 1 = 1/2 + (t : ℂ) * Complex.I / 2
        by ring] at h
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact h.symm)
    have hratio : Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
          / Complex.Gamma (-1/2 + (t : ℂ) * Complex.I / 2)
        = Complex.Gamma (1 - (t : ℂ) * Complex.I / 2) * (-1/2 + (t : ℂ) * Complex.I / 2)
          / Complex.Gamma (1/2 + (t : ℂ) * Complex.I / 2) := by
      rw [hG1, div_div_eq_mul_div]
    have hnorm1 := gamma_one_sub_norm_sq ht
    have hnorm2 := gamma_half_add_norm_sq t
    have hmid : ‖-1/2 + (t : ℂ) * Complex.I / 2‖ ^ 2 = (1 + t^2) / 4 := by
      have hre : (-1/2 + (t : ℂ) * Complex.I / 2).re = -1/2 := by simp
      have him : (-1/2 + (t : ℂ) * Complex.I / 2).im = t / 2 := by simp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      ring
    have hsq : ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
          / Complex.Gamma (-1/2 + (t : ℂ) * Complex.I / 2)‖ ^ 2
        = (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2))) * ((1 + t^2) / 4)
            / (Real.pi / Real.cosh (Real.pi * t / 2)) := by
      rw [hratio, norm_div, div_pow, norm_mul, mul_pow, hnorm1, hnorm2, hmid]
    have htpos : (0:ℝ) < |t| := abs_pos.mpr ht
    have hxpos : (0:ℝ) < Real.pi * |t| / 2 := by
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      positivity
    have hsinh_pos : (0:ℝ) < Real.sinh (Real.pi * |t| / 2) := sinh_pos_of_pos hxpos
    have hcosh_pos : (0:ℝ) < Real.cosh (Real.pi * t / 2) := by
      rw [Real.cosh_eq]; positivity
    have hcosh_eq : Real.cosh (Real.pi * t / 2) = Real.cosh (Real.pi * |t| / 2) := by
      rcases le_total (0:ℝ) t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, show Real.pi * (-t) / 2 = -(Real.pi * t / 2) by ring,
          Real.cosh_neg]
    have hcoth : |t| * (Real.cosh (Real.pi * |t| / 2) / Real.sinh (Real.pi * |t| / 2))
        ≤ |t| + 1 := by
      have h1 := cosh_div_sinh_le hxpos
      have h2 : |t| * (1 + 1 / (Real.pi * |t| / 2)) = |t| + 2 / Real.pi := by
        field_simp
      have h3 : |t| * (Real.cosh (Real.pi * |t| / 2) / Real.sinh (Real.pi * |t| / 2))
          ≤ |t| * (1 + 1 / (Real.pi * |t| / 2)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt htpos)
      have h4 : (2:ℝ) / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        linarith [Real.pi_gt_three]
      linarith
    have hbound : (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2))) * ((1 + t^2) / 4)
            / (Real.pi / Real.cosh (Real.pi * t / 2)) ≤ (|t| + 2)^3 / 8 := by
      have hsinh_ne := ne_of_gt hsinh_pos
      have hcosh_ne := ne_of_gt hcosh_pos
      have hpi_ne := ne_of_gt Real.pi_pos
      have heq : (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2))) * ((1 + t^2) / 4)
              / (Real.pi / Real.cosh (Real.pi * t / 2))
          = (1 + t^2) / 8
              * (|t| * (Real.cosh (Real.pi * |t| / 2) / Real.sinh (Real.pi * |t| / 2))) := by
        rw [hcosh_eq]
        field_simp
        ring
      rw [heq]
      calc (1 + t^2) / 8
              * (|t| * (Real.cosh (Real.pi * |t| / 2) / Real.sinh (Real.pi * |t| / 2)))
          ≤ (1 + t^2) / 8 * (|t| + 1) :=
            mul_le_mul_of_nonneg_left hcoth (by positivity)
        _ ≤ ((|t| + 2)^2) / 8 * (|t| + 2) := by
            have h1 : (1:ℝ) + t^2 ≤ (|t| + 2)^2 := by
              have hsq2 : t^2 = |t|^2 := (sq_abs t).symm
              rw [hsq2]
              nlinarith [abs_nonneg t]
            have h2 : (1 + t^2) / 8 ≤ (|t| + 2)^2 / 8 := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            exact mul_le_mul h2 (by linarith) (by positivity) (by positivity)
        _ = (|t| + 2)^3 / 8 := by ring
    have hfin : ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)
          / Complex.Gamma (-1/2 + (t : ℂ) * Complex.I / 2)‖ ^ 2
        ≤ ((|t| + 2) ^ (3/2 : ℝ)) ^ 2 := by
      rw [hsq, rpow_three_halves_sq _ (by positivity)]
      exact le_trans hbound (div_le_self (by positivity) (by norm_num))
    have h2 := Real.sqrt_le_sqrt hfin
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2

/-- Sharp gamma ratio, odd case (for `t ≠ 0`): `‖Γ(3/2-it/2)/Γ(it/2)‖ ≤ (|t|+2)^{3/2}`.
Here `‖Γ(3/2-it/2)‖²/‖Γ(it/2)‖² = (1+t²)·|t|·tanh(π|t|/2)/8`. -/
lemma gamma_ratio_odd {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (3/2 - (t : ℂ) * Complex.I / 2)
        / Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ ≤ (|t| + 2) ^ (3/2 : ℝ) := by
  have hu0 : (t : ℂ) * Complex.I / 2 ≠ 0 := ne_zero_I_div_two ht
  have hne1 : (1/2 - (t : ℂ) * Complex.I / 2) ≠ 0 := by
    intro h0
    have hre := Complex.abs_re_le_norm (1/2 - (t : ℂ) * Complex.I / 2)
    have hre2 : (1/2 - (t : ℂ) * Complex.I / 2).re = 1/2 := by simp
    rw [hre2, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at hre
    rw [h0, norm_zero] at hre
    norm_num at hre
  have hG1 : Complex.Gamma (3/2 - (t : ℂ) * Complex.I / 2)
      = (1/2 - (t : ℂ) * Complex.I / 2) * Complex.Gamma (1/2 - (t : ℂ) * Complex.I / 2) := by
    have h := Complex.Gamma_add_one (1/2 - (t : ℂ) * Complex.I / 2) hne1
    rw [show (1/2 - (t : ℂ) * Complex.I / 2) + 1 = 3/2 - (t : ℂ) * Complex.I / 2
      by ring] at h
    exact h
  have hG2 : Complex.Gamma ((t : ℂ) * Complex.I / 2)
      = Complex.Gamma (1 + (t : ℂ) * Complex.I / 2) / ((t : ℂ) * Complex.I / 2) := by
    have h := Complex.Gamma_add_one ((t : ℂ) * Complex.I / 2) hu0
    rw [add_comm] at h
    exact (eq_div_iff hu0).mpr (by rw [mul_comm]; exact h.symm)
  have hratio : Complex.Gamma (3/2 - (t : ℂ) * Complex.I / 2)
        / Complex.Gamma ((t : ℂ) * Complex.I / 2)
      = (1/2 - (t : ℂ) * Complex.I / 2) * Complex.Gamma (1/2 - (t : ℂ) * Complex.I / 2)
          * ((t : ℂ) * Complex.I / 2) / Complex.Gamma (1 + (t : ℂ) * Complex.I / 2) := by
    rw [hG1, hG2, div_div_eq_mul_div]
  have hnorm1 : ‖Complex.Gamma (1/2 - (t : ℂ) * Complex.I / 2)‖ ^ 2
      = Real.pi / Real.cosh (Real.pi * t / 2) := by
    have hconj : Complex.Gamma (1/2 - (t : ℂ) * Complex.I / 2)
        = conj (Complex.Gamma (1/2 + (t : ℂ) * Complex.I / 2)) := by
      rw [← Complex.Gamma_conj]
      congr 1
      apply Complex.ext <;> simp [map_ofNat]
      all_goals ring
    rw [hconj, Complex.norm_conj]
    exact gamma_half_add_norm_sq t
  have hnorm2 : ‖Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)‖ ^ 2
      = Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2)) := by
    have hconj : Complex.Gamma (1 + (t : ℂ) * Complex.I / 2)
        = conj (Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)) := by
      rw [← Complex.Gamma_conj]
      congr 1
      apply Complex.ext <;> simp [map_ofNat]
      all_goals ring
    rw [hconj, Complex.norm_conj]
    exact gamma_one_sub_norm_sq ht
  have hmid1 : ‖1/2 - (t : ℂ) * Complex.I / 2‖ ^ 2 = (1 + t^2) / 4 := by
    have hre : (1/2 - (t : ℂ) * Complex.I / 2).re = 1/2 := by simp
    have him : (1/2 - (t : ℂ) * Complex.I / 2).im = -(t / 2) := by simp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have hmid2 : ‖(t : ℂ) * Complex.I / 2‖ ^ 2 = t^2 / 4 := by
    have hre : ((t : ℂ) * Complex.I / 2).re = 0 := re_I_div_two t
    have him : ((t : ℂ) * Complex.I / 2).im = t / 2 := im_I_div_two t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have hsq : ‖Complex.Gamma (3/2 - (t : ℂ) * Complex.I / 2)
        / Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ ^ 2
      = ((1 + t^2) / 4) * (Real.pi / Real.cosh (Real.pi * t / 2)) * (t^2 / 4)
          / (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2))) := by
    rw [hratio, norm_div, div_pow, norm_mul, norm_mul, mul_pow, mul_pow,
      hnorm1, hnorm2, hmid1, hmid2]
  have htpos : (0:ℝ) < |t| := abs_pos.mpr ht
  have hxpos : (0:ℝ) < Real.pi * |t| / 2 := by
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    positivity
  have hsinh_pos : (0:ℝ) < Real.sinh (Real.pi * |t| / 2) := sinh_pos_of_pos hxpos
  have hcosh_pos : (0:ℝ) < Real.cosh (Real.pi * t / 2) := by
    rw [Real.cosh_eq]; positivity
  have hcosh_eq : Real.cosh (Real.pi * t / 2) = Real.cosh (Real.pi * |t| / 2) := by
    rcases le_total (0:ℝ) t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show Real.pi * (-t) / 2 = -(Real.pi * t / 2) by ring,
        Real.cosh_neg]
  have hbound : ((1 + t^2) / 4) * (Real.pi / Real.cosh (Real.pi * t / 2)) * (t^2 / 4)
          / (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2))) ≤ (|t| + 2)^3 / 8 := by
    have hsinh_ne := ne_of_gt hsinh_pos
    have hcosh_ne := ne_of_gt hcosh_pos
    have hpi_ne := ne_of_gt Real.pi_pos
    have heq : ((1 + t^2) / 4) * (Real.pi / Real.cosh (Real.pi * t / 2)) * (t^2 / 4)
            / (Real.pi * |t| / (2 * Real.sinh (Real.pi * |t| / 2)))
        = (1 + t^2) / 8
            * (|t| * (Real.sinh (Real.pi * |t| / 2) / Real.cosh (Real.pi * |t| / 2))) := by
      rw [hcosh_eq, show t^2 = |t|^2 from (sq_abs t).symm]
      field_simp
      ring
    rw [heq]
    calc (1 + t^2) / 8
            * (|t| * (Real.sinh (Real.pi * |t| / 2) / Real.cosh (Real.pi * |t| / 2)))
        ≤ (1 + t^2) / 8 * |t| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have htanh := sinh_div_cosh_le_one (le_of_lt hxpos)
          calc |t| * (Real.sinh (Real.pi * |t| / 2) / Real.cosh (Real.pi * |t| / 2))
              ≤ |t| * 1 := mul_le_mul_of_nonneg_left htanh (le_of_lt htpos)
            _ = |t| := mul_one _
      _ ≤ ((|t| + 2)^2) / 8 * (|t| + 2) := by
          have h1 : (1:ℝ) + t^2 ≤ (|t| + 2)^2 := by
            have hsq2 : t^2 = |t|^2 := (sq_abs t).symm
            rw [hsq2]
            nlinarith [abs_nonneg t]
          have h2 : (1 + t^2) / 8 ≤ (|t| + 2)^2 / 8 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          exact mul_le_mul h2 (by linarith) (by positivity) (by positivity)
      _ = (|t| + 2)^3 / 8 := by ring
  have hfin : ‖Complex.Gamma (3/2 - (t : ℂ) * Complex.I / 2)
        / Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ ^ 2
      ≤ ((|t| + 2) ^ (3/2 : ℝ)) ^ 2 := by
    rw [hsq, rpow_three_halves_sq _ (by positivity)]
    exact le_trans hbound (div_le_self (by positivity) (by norm_num))
  have h2 := Real.sqrt_le_sqrt hfin
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2


/-- (C) Boundary bound on `Re z = -1` for primitive `χ ≠ 1`, via the functional
equation and the sharp gamma ratio. -/
theorem LFunction_norm_le_on_re_neg_one_of_primitive {χ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive χ)
    {z : ℂ} (hz : z.re = -1) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ (N : ℝ) ^ 2 / 3 * (|z.im| + 2) ^ (3 / 2 : ℝ) := by
  set t := z.im with ht
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hzform : z = -1 + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz, ht]
  have hz2 : z / 2 = -1 / 2 + (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have h12 : (1 - z) / 2 = 1 - (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have h21 : (z + 1) / 2 = (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have h22 : ((1 - z) + 1) / 2 = 3 / 2 - (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have h23 : -((1 - z) + 1) / 2 = -(2 - z) / 2 := by ring
  have hGz2 : Complex.Gamma (z / 2) ≠ 0 := by
    have hw : z / 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [hz] at hre
    have h1 := Complex.Gamma_add_one (z / 2) hw
    have h2 : Complex.Gamma (z / 2 + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hz]; norm_num)
    intro h0
    rw [h0, mul_zero] at h1
    exact h2 h1
  have hLinv : ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ ≤ Real.pi ^ 2 / 6 :=
    LFunction_norm_le_of_two_le_re χ⁻¹ (by simp [hz]; norm_num)
  have hNpow : ‖(N : ℂ) ^ ((1 - z) - 1 / 2 : ℂ)‖ = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    congr 1
    simp [hz]; norm_num
  have hFE : DirichletCharacter.completedLFunction χ z
      = (N : ℂ) ^ ((1 - z) - 1 / 2 : ℂ) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - z) := by
    have h := hprim.completedLFunction_one_sub (1 - z)
    rwa [sub_sub_cancel] at h
  have hpi1 : ‖(Real.pi : ℂ) ^ (-(1 - z) / 2 : ℂ)‖ = Real.pi ^ (-1 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp [hz]; norm_num
  have hpi2 : ‖(Real.pi : ℂ) ^ (-z / 2 : ℂ)‖ = Real.pi ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp [hz]
  have hpi3 : ‖(Real.pi : ℂ) ^ (-(2 - z) / 2 : ℂ)‖ = Real.pi ^ (-3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp [hz]; norm_num
  have hpi4 : ‖(Real.pi : ℂ) ^ (-(z + 1) / 2 : ℂ)‖ = Real.pi ^ (0 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp [hz]
  have hpi_eq : Real.pi ^ (-1 : ℝ) * (Real.pi ^ 2 / 6) / Real.pi ^ (1 / 2 : ℝ)
      = Real.sqrt Real.pi / 6 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_two (Real.pi : ℝ),
      ← mul_div_assoc, ← Real.rpow_add Real.pi_pos, div_mul_eq_mul_div,
      ← Real.rpow_add Real.pi_pos,
      show (-1 : ℝ) + 2 + -(1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hpi_eq_odd : Real.pi ^ (-3 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.sqrt Real.pi / 6 := by
    rw [← Real.rpow_two (Real.pi : ℝ), ← mul_div_assoc, ← Real.rpow_add Real.pi_pos,
      show (-3 / 2 : ℝ) + 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hN2 : (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos,
      show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hsqrt : Real.sqrt Real.pi ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])
  have hfin : ∀ a : ℝ, a ≤ (N : ℝ) ^ 2 * (Real.sqrt Real.pi / 6) * (|t| + 2) ^ (3 / 2 : ℝ) →
      a ≤ (N : ℝ) ^ 2 / 3 * (|t| + 2) ^ (3 / 2 : ℝ) := by
    intro a ha
    refine le_trans ha ?_
    have h1 : (N : ℝ) ^ 2 * (Real.sqrt Real.pi / 6) ≤ (N : ℝ) ^ 2 * (1 / 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hsqrt]
    calc (N : ℝ) ^ 2 * (Real.sqrt Real.pi / 6) * (|t| + 2) ^ (3 / 2 : ℝ)
        ≤ (N : ℝ) ^ 2 * (1 / 3) * (|t| + 2) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (N : ℝ) ^ 2 / 3 * (|t| + 2) ^ (3 / 2 : ℝ) := by ring
  rcases χ.even_or_odd with hχe | hχo
  · -- even
    have hχe' : χ⁻¹.Even := by
      show χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', hχe, inv_one]
    have hγ : DirichletCharacter.gammaFactor χ z = Complex.Gammaℝ z := hχe.gammaFactor_def z
    have hγinv : DirichletCharacter.gammaFactor χ⁻¹ (1 - z) = Complex.Gammaℝ (1 - z) :=
      hχe'.gammaFactor_def (1 - z)
    have hGℝz : Complex.Gammaℝ z ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))) hGz2
    have hGℝ1z : Complex.Gammaℝ (1 - z) ≠ 0 := by
      rw [Complex.Gammaℝ_def, h12]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
        (Complex.Gamma_ne_zero_of_re_pos (by
          have h1 : (1 - (t : ℂ) * Complex.I / 2).re = 1 := by simp
          rw [h1]; norm_num))
    have h1zne : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [hz] at hre
    have hγne : DirichletCharacter.gammaFactor χ⁻¹ (1 - z) ≠ 0 := by
      rw [hγinv]; exact hGℝ1z
    have hxi : DirichletCharacter.completedLFunction χ⁻¹ (1 - z)
        = DirichletCharacter.LFunction χ⁻¹ (1 - z) * DirichletCharacter.gammaFactor χ⁻¹ (1 - z) :=
      completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl h1zne) hγne
    have hΓden : ‖Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖ ≠ 0 := by
      rw [← hz2]
      exact norm_ne_zero_iff.mpr hGz2
    have hpi12 : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    have hratio := gamma_ratio_even (t := t)
    have hnorm : ‖DirichletCharacter.LFunction χ z‖
        = (N : ℝ) ^ (3 / 2 : ℝ) * ‖DirichletCharacter.rootNumber χ‖ *
          ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
          ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2) /
            Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖ *
          (Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ)) := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0),
        norm_div, hFE, hxi, hγ, hγinv, Complex.Gammaℝ_def, Complex.Gammaℝ_def, hz2, h12,
        norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hNpow, hpi1, hpi2, norm_div]
      field_simp
    apply hfin
    rw [hnorm]
    calc (N : ℝ) ^ (3 / 2 : ℝ) * ‖DirichletCharacter.rootNumber χ‖ *
            ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
            ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2) /
              Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖ *
            (Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ))
        ≤ (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.pi ^ 2 / 6) *
            (|t| + 2) ^ (3 / 2 : ℝ) * (Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ)) := by
          gcongr
          exact rootNumber_norm_le χ
      _ = (N : ℝ) ^ 2 * (Real.sqrt Real.pi / 6) * (|t| + 2) ^ (3 / 2 : ℝ) := by
          have e1 : (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.pi ^ 2 / 6) *
                (|t| + 2) ^ (3 / 2 : ℝ) * (Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ))
              = ((N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ)) *
                (Real.pi ^ (-1 : ℝ) * (Real.pi ^ 2 / 6) / Real.pi ^ (1 / 2 : ℝ)) *
                (|t| + 2) ^ (3 / 2 : ℝ) := by ring
          rw [e1, hN2, hpi_eq]
  · -- odd
    by_cases ht0 : t = 0
    · -- z = -1, L(χ, -1) = 0
      have hz1 : z = -1 := by rw [hzform, ht0]; simp
      rw [hz1]
      have h0 : DirichletCharacter.LFunction χ (-1 : ℂ) = 0 := by
        have h := hχo.LFunction_neg_two_mul_nat_sub_one 0
        simpa using h
      rw [h0, norm_zero]
      positivity
    · -- t ≠ 0
      have hχo' : χ⁻¹.Odd := by
        show χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', hχo, inv_neg_one]
      have hγ : DirichletCharacter.gammaFactor χ z = Complex.Gammaℝ (z + 1) :=
        hχo.gammaFactor_def z
      have hγinv : DirichletCharacter.gammaFactor χ⁻¹ (1 - z) = Complex.Gammaℝ ((1 - z) + 1) :=
        hχo'.gammaFactor_def (1 - z)
      have hGit : Complex.Gamma ((t : ℂ) * Complex.I / 2) ≠ 0 := by
        have hw : (t : ℂ) * Complex.I / 2 ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp at him
          exact ht0 him
        have h1 := Complex.Gamma_add_one ((t : ℂ) * Complex.I / 2) hw
        have h2 : Complex.Gamma ((t : ℂ) * Complex.I / 2 + 1) ≠ 0 :=
          Complex.Gamma_ne_zero_of_re_pos (by
            have h1 : ((t : ℂ) * Complex.I / 2 + 1).re = 1 := by simp
            rw [h1]; norm_num)
        intro h0
        rw [h0, mul_zero] at h1
        exact h2 h1
      have hGℝz : Complex.Gammaℝ (z + 1) ≠ 0 := by
        rw [Complex.Gammaℝ_def, h21]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))) hGit
      have hGℝ1z : Complex.Gammaℝ ((1 - z) + 1) ≠ 0 := by
        rw [Complex.Gammaℝ_def, h22]
        exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
          (Complex.Gamma_ne_zero_of_re_pos (by
            have h1 : (3 / 2 - (t : ℂ) * Complex.I / 2).re = 3 / 2 := by simp
            rw [h1]; norm_num))
      have h1zne : (1 : ℂ) - z ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp [hz] at hre
      have hγne : DirichletCharacter.gammaFactor χ⁻¹ (1 - z) ≠ 0 := by
        rw [hγinv]; exact hGℝ1z
      have hxi : DirichletCharacter.completedLFunction χ⁻¹ (1 - z)
          = DirichletCharacter.LFunction χ⁻¹ (1 - z) * DirichletCharacter.gammaFactor χ⁻¹ (1 - z) :=
        completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl h1zne) hγne
      have hΓden : ‖Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hGit
      have hpi32 : Real.pi ^ (-3 / 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have hratio := gamma_ratio_odd ht0
      have hnorm : ‖DirichletCharacter.LFunction χ z‖
          = (N : ℝ) ^ (3 / 2 : ℝ) * ‖DirichletCharacter.rootNumber χ‖ *
            ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
            ‖Complex.Gamma (3 / 2 - (t : ℂ) * Complex.I / 2) /
              Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ *
            (Real.pi ^ (-3 / 2 : ℝ) / Real.pi ^ (0 : ℝ)) := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0),
          norm_div, hFE, hxi, hγ, hγinv, Complex.Gammaℝ_def, Complex.Gammaℝ_def, h21, h22, h23,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hNpow, hpi3, hpi4, norm_div]
        field_simp
      apply hfin
      rw [hnorm]
      calc (N : ℝ) ^ (3 / 2 : ℝ) * ‖DirichletCharacter.rootNumber χ‖ *
              ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
              ‖Complex.Gamma (3 / 2 - (t : ℂ) * Complex.I / 2) /
                Complex.Gamma ((t : ℂ) * Complex.I / 2)‖ *
              (Real.pi ^ (-3 / 2 : ℝ) / Real.pi ^ (0 : ℝ))
          ≤ (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.pi ^ 2 / 6) *
              (|t| + 2) ^ (3 / 2 : ℝ) * (Real.pi ^ (-3 / 2 : ℝ) / Real.pi ^ (0 : ℝ)) := by
            gcongr
            exact rootNumber_norm_le χ
        _ = (N : ℝ) ^ 2 * (Real.sqrt Real.pi / 6) * (|t| + 2) ^ (3 / 2 : ℝ) := by
            have e1 : (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.pi ^ 2 / 6) *
                  (|t| + 2) ^ (3 / 2 : ℝ) * (Real.pi ^ (-3 / 2 : ℝ) / Real.pi ^ (0 : ℝ))
                = ((N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ)) *
                  (Real.pi ^ (-3 / 2 : ℝ) * (Real.pi ^ 2 / 6)) *
                  (|t| + 2) ^ (3 / 2 : ℝ) := by
                  rw [Real.rpow_zero]; ring
            rw [e1, hN2, hpi_eq_odd]

/-- (D1) Lower bound on `‖Γ u‖` for `u` in the strip `-1/2 < Re u < 3/2` with
`|Im u| ≥ 1/2`, via the reflection formula and a double shift. The `R` is any
number `≥ |Im u| + 5` (so `‖3 - u‖ ≤ R` and `1 ≤ R`). -/
lemma gamma_norm_ge_of_mem_strip {u : ℂ} (hu0 : -1 / 2 < u.re) (hu1 : u.re < 3 / 2)
    (him : 1 / 2 ≤ |u.im|) {R : ℝ} (hR : |u.im| + 5 ≤ R) :
    1 / (4 * Real.exp (Real.pi * |u.im|) * (3 * R) ^ R) ≤ ‖Complex.Gamma u‖ := by
  have hR1 : (1 : ℝ) ≤ R := by linarith [abs_nonneg u.im]
  have hRpos : (0 : ℝ) < R := by linarith
  have h1u : (1 : ℝ) / 2 ≤ ‖1 - u‖ := by
    have h := Complex.abs_im_le_norm (1 - u)
    have him1 : (1 - u).im = -u.im := by simp
    rw [him1, abs_neg] at h
    linarith [h]
  have h2u : (1 : ℝ) / 2 ≤ ‖2 - u‖ := by
    have h := Complex.abs_im_le_norm (2 - u)
    have him2 : (2 - u).im = -u.im := by simp
    rw [him2, abs_neg] at h
    linarith [h]
  have h1une : (1 : ℂ) - u ≠ 0 := by
    intro h0
    have h00 : ‖(1 : ℂ) - u‖ = 0 := by rw [h0]; simp
    rw [h00] at h1u
    norm_num at h1u
  have h2une : (2 : ℂ) - u ≠ 0 := by
    intro h0
    have h00 : ‖(2 : ℂ) - u‖ = 0 := by rw [h0]; simp
    rw [h00] at h2u
    norm_num at h2u
  have hsin : Complex.sin (Real.pi * u) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * u = (Real.pi : ℂ) * (k : ℂ) := by rw [hk]; ring
    have hu : u = (k : ℂ) := mul_left_cancel₀ hpi h2
    have him0 : u.im = 0 := by rw [hu]; simp
    rw [him0, abs_zero] at him
    norm_num at him
  have hprod : ‖Complex.Gamma u‖ * ‖Complex.Gamma (1 - u)‖
      = Real.pi / ‖Complex.sin (Real.pi * u)‖ := by
    have h := Complex.Gamma_mul_Gamma_one_sub u
    rw [← norm_mul, h, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hΓ1u_ne : Complex.Gamma (1 - u) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have him0 : (1 - u).im = 0 := by rw [hm]; simp
    have him1 : (1 - u).im = -u.im := by simp
    rw [him1] at him0
    have hu0' : u.im = 0 := by linarith [him0]
    rw [hu0', abs_zero] at him
    norm_num at him
  have hΓ1u_pos : (0 : ℝ) < ‖Complex.Gamma (1 - u)‖ := norm_pos_iff.mpr hΓ1u_ne
  have hΓu_eq : ‖Complex.Gamma u‖
      = Real.pi / (‖Complex.sin (Real.pi * u)‖ * ‖Complex.Gamma (1 - u)‖) := by
    rw [eq_div_iff (mul_ne_zero (ne_of_gt (norm_pos_iff.mpr hsin)) (ne_of_gt hΓ1u_pos))]
    calc ‖Complex.Gamma u‖ * (‖Complex.sin (Real.pi * u)‖ * ‖Complex.Gamma (1 - u)‖)
        = (‖Complex.Gamma u‖ * ‖Complex.Gamma (1 - u)‖) * ‖Complex.sin (Real.pi * u)‖ := by ring
      _ = (Real.pi / ‖Complex.sin (Real.pi * u)‖) * ‖Complex.sin (Real.pi * u)‖ := by rw [hprod]
      _ = Real.pi := div_mul_cancel₀ _ (ne_of_gt (norm_pos_iff.mpr hsin))
  have hsin_le : ‖Complex.sin (Real.pi * u)‖ ≤ Real.exp (Real.pi * |u.im|) := by
    have h := norm_sin_le_exp_abs_im (Real.pi * u)
    have him : (Real.pi * u).im = Real.pi * u.im := by simp
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at h
    exact h
  have hΓ3 : ‖Complex.Gamma (3 - u)‖ ≤ 2 * (3 * R) ^ R := by
    apply gamma_norm_le_of_one_le_re _ _ hR1
    · have hre : (3 - u).re = 3 - u.re := by simp
      rw [hre]
      linarith [hu1]
    · calc ‖(3 : ℂ) - u‖ ≤ 3 + ‖u‖ := by
            have h := norm_sub_le (3 : ℂ) u
            rwa [show ‖(3 : ℂ)‖ = 3 by norm_num] at h
        _ ≤ 3 + (|u.re| + |u.im|) := by
            have hnormu : ‖u‖ ≤ |u.re| + |u.im| := by
              rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
              have h : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                ring
              rw [h]
              nlinarith [sq_abs u.re, sq_abs u.im, abs_nonneg u.re, abs_nonneg u.im]
            linarith [hnormu]
        _ ≤ R := by
            have hre : |u.re| ≤ 3 / 2 := abs_lt.mpr ⟨by linarith [hu0], hu1⟩ |>.le
            linarith [hre]
  have hΓ1u_le : ‖Complex.Gamma (1 - u)‖ ≤ 8 * (3 * R) ^ R := by
    have hshift : Complex.Gamma (3 - u) = (2 - u) * (1 - u) * Complex.Gamma (1 - u) := by
      rw [show (3 : ℂ) - u = (2 - u) + 1 by ring, Complex.Gamma_add_one _ h2une,
        show (2 : ℂ) - u = (1 - u) + 1 by ring, Complex.Gamma_add_one _ h1une]
      ring
    have hnorm : ‖Complex.Gamma (3 - u)‖
        = ‖2 - u‖ * ‖1 - u‖ * ‖Complex.Gamma (1 - u)‖ := by
      rw [hshift, norm_mul, norm_mul]
    have hpos : (0 : ℝ) < ‖2 - u‖ * ‖1 - u‖ :=
      mul_pos (by linarith [h2u]) (by linarith [h1u])
    have hle : ‖Complex.Gamma (1 - u)‖
        ≤ (2 * (3 * R) ^ R) / (‖2 - u‖ * ‖1 - u‖) := by
      rw [le_div_iff₀ hpos]
      have e : ‖Complex.Gamma (1 - u)‖ * (‖2 - u‖ * ‖1 - u‖)
          = ‖Complex.Gamma (3 - u)‖ := by
        rw [hnorm]; ring
      rw [e]; exact hΓ3
    have h14 : (1 : ℝ) / 4 ≤ ‖2 - u‖ * ‖1 - u‖ := by
      calc (1 : ℝ) / 4 = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ ‖2 - u‖ * ‖1 - u‖ :=
            mul_le_mul h2u h1u (by norm_num) (by linarith [h1u])
    calc ‖Complex.Gamma (1 - u)‖ ≤ (2 * (3 * R) ^ R) / (‖2 - u‖ * ‖1 - u‖) := hle
      _ ≤ (2 * (3 * R) ^ R) / (1 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h14
      _ = 8 * (3 * R) ^ R := by ring
  rw [hΓu_eq]
  have hSB : ‖Complex.sin (Real.pi * u)‖ * ‖Complex.Gamma (1 - u)‖
      ≤ Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R) :=
    mul_le_mul hsin_le hΓ1u_le (norm_nonneg _) (by positivity)
  have h1 : Real.pi / (Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R))
      ≤ Real.pi / (‖Complex.sin (Real.pi * u)‖ * ‖Complex.Gamma (1 - u)‖) :=
    div_le_div_of_nonneg_left Real.pi_pos.le
      (mul_pos (norm_pos_iff.mpr hsin) hΓ1u_pos) hSB
  have h2 : (1 : ℝ) / (4 * Real.exp (Real.pi * |u.im|) * (3 * R) ^ R)
      ≤ Real.pi / (Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R)) := by
    have hEP : (0 : ℝ) < Real.exp (Real.pi * |u.im|) * (3 * R) ^ R := by positivity
    have e : (1 : ℝ) / (4 * Real.exp (Real.pi * |u.im|) * (3 * R) ^ R)
        * (Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R)) = 2 := by
      rw [show (4 : ℝ) * Real.exp (Real.pi * |u.im|) * (3 * R) ^ R
            = 4 * (Real.exp (Real.pi * |u.im|) * (3 * R) ^ R) by ring,
        show Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R)
            = 8 * (Real.exp (Real.pi * |u.im|) * (3 * R) ^ R) by ring,
        div_mul_eq_mul_div, one_mul, mul_div_mul_right _ _ (ne_of_gt hEP)]
      norm_num
    rw [le_div_iff₀ (by positivity :
      (0 : ℝ) < Real.exp (Real.pi * |u.im|) * (8 * (3 * R) ^ R)), e]
    linarith [Real.pi_gt_three]
  exact le_trans h2 h1

/-- (D2) Crude bound for `f(z) = L(χ,z)·(z+2)^(-3/2:ℂ)` on the strip when
`|Im z| ≥ 1`. The `K` is the completed-function strip bound from
`completedLFunction_norm_le_of_mem_strip`. -/
lemma LFunction_mul_cpow_norm_le_of_mem_strip {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1)
    {K : ℝ} (hK : ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 → ‖DirichletCharacter.completedLFunction χ s‖ ≤ K)
    {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 2) (ht : 1 ≤ |z.im|) :
    ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖
      ≤ (K + 1) * Real.exp (200 * Real.exp |z.im|) := by
  set t := z.im with htdef
  set R := |t| + 5 with hRdef
  have hRpos : (0 : ℝ) < R := by rw [hRdef]; positivity
  have hPpos : (0 : ℝ) < (3 * R) ^ R := Real.rpow_pos_of_pos (by linarith [hRpos]) _
  have hPnn : (0 : ℝ) ≤ (3 * R) ^ R := hPpos.le
  have hdenom : (0 : ℝ) ≤ 4 * Real.exp (Real.pi * |t|) * (3 * R) ^ R :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _)) hPnn
  have hdenom' : (0 : ℝ) ≤ 1 / (4 * Real.exp (Real.pi * |t|) * (3 * R) ^ R) :=
    div_nonneg zero_le_one hdenom
  have hXnn : (0 : ℝ) ≤ 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg Real.pi_pos.le _))
      (Real.exp_nonneg _)) hPnn
  have hN1 : N ≠ 1 := hχ ∘ DirichletCharacter.level_one' χ
  have hK0 : (0 : ℝ) ≤ K := by
    have h := hK (s := 0) (by simp) (by simp)
    exact le_trans (norm_nonneg _) h
  have hξ : ‖DirichletCharacter.completedLFunction χ z‖ ≤ K := hK hz0.le hz1.le
  have hz2ne : z + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [hz0]
  have hz2norm : (1 : ℝ) ≤ ‖z + 2‖ := by
    have h := Complex.abs_re_le_norm (z + 2)
    have hre : (z + 2).re = z.re + 2 := by simp
    rw [hre, abs_of_pos (by linarith [hz0] : (0 : ℝ) < z.re + 2)] at h
    linarith [h, hz0]
  have hcpow : ‖(z + 2) ^ (-3 / 2 : ℂ)‖ ≤ 1 := by
    have h := norm_cpow_ofReal hz2ne (-3 / 2 : ℝ)
    rw [show ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) by norm_cast] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hz2norm (by norm_num)
  have hexp : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) + x + x ^ 2 / 4 ≤ Real.exp x := by
    intro x hx
    have h1 : (1 : ℝ) + x / 2 ≤ Real.exp (x / 2) := by
      have h := Real.add_one_le_exp (x / 2)
      linarith [h]
    have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : (1 + x / 2) * (1 + x / 2) ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
      mul_le_mul h1 h1 (by linarith) (by positivity)
    rw [h2]
    nlinarith [h3]
  have hγmin : (1 : ℝ) / (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R)
      ≤ ‖DirichletCharacter.gammaFactor χ z‖ := by
    have hconv : Real.pi ^ (-(3 / 2 : ℝ)) * (1 / (4 * Real.exp (Real.pi * |t|) * (3 * R) ^ R))
        = 1 / (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R) := by
      rw [Real.rpow_neg Real.pi_pos.le, inv_eq_one_div, one_div_mul_one_div]
      congr 1
      ring
    rw [← hconv]
    rcases χ.even_or_odd with hχe | hχo
    · -- even: γ = Gammaℝ z, u = z/2
      have hγ : DirichletCharacter.gammaFactor χ z = Complex.Gammaℝ z := hχe.gammaFactor_def z
      have hpi3 : Real.pi ^ (-(3 / 2 : ℝ)) ≤ ‖(Real.pi : ℂ) ^ (-z / 2 : ℂ)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
        have hre : (-z / 2 : ℂ).re = -z.re / 2 := by simp
        rw [hre]
        linarith [hz1]
      have hΓu : (1 : ℝ) / (4 * Real.exp (Real.pi * |t|) * (3 * R) ^ R)
          ≤ ‖Complex.Gamma (z / 2)‖ := by
        have him2 : |(z / 2).im| = |t| / 2 := by
          have h2 : (z / 2).im = t / 2 := by simp [htdef]
          rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h := gamma_norm_ge_of_mem_strip (u := z / 2) (R := R)
          (by
            have h : (z / 2).re = z.re / 2 := by simp
            rw [h]
            linarith [hz0])
          (by
            have h : (z / 2).re = z.re / 2 := by simp
            rw [h]
            linarith [hz1])
          (by rw [him2]; linarith [ht])
          (by rw [him2, hRdef]; have := abs_nonneg t; linarith [this])
        rw [him2] at h
        refine le_trans ?_ h
        apply one_div_le_one_div_of_le
          (by exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hPpos)
        apply mul_le_mul_of_nonneg_right _ hPnn
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
        apply Real.exp_le_exp.mpr
        have hpi := Real.pi_pos
        have ht0 := abs_nonneg t
        nlinarith [hpi, ht0]
      rw [hγ, Complex.Gammaℝ_def, norm_mul]
      exact mul_le_mul hpi3 hΓu hdenom' (by positivity)
    · -- odd: γ = Gammaℝ (z+1), u = (z+1)/2
      have hγ : DirichletCharacter.gammaFactor χ z = Complex.Gammaℝ (z + 1) :=
        hχo.gammaFactor_def z
      have hpi3 : Real.pi ^ (-(3 / 2 : ℝ)) ≤ ‖(Real.pi : ℂ) ^ (-(z + 1) / 2 : ℂ)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
        have hre : (-(z + 1) / 2 : ℂ).re = -(z + 1).re / 2 := by simp
        rw [hre]
        have hre2 : (z + 1).re = z.re + 1 := by simp
        rw [hre2]
        linarith [hz1]
      have hΓu : (1 : ℝ) / (4 * Real.exp (Real.pi * |t|) * (3 * R) ^ R)
          ≤ ‖Complex.Gamma ((z + 1) / 2)‖ := by
        have him2 : |((z + 1) / 2).im| = |t| / 2 := by
          have h2 : ((z + 1) / 2).im = t / 2 := by simp [htdef]
          rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h := gamma_norm_ge_of_mem_strip (u := (z + 1) / 2) (R := R)
          (by
            have h : ((z + 1) / 2).re = (z.re + 1) / 2 := by simp
            rw [h]
            linarith [hz0])
          (by
            have h : ((z + 1) / 2).re = (z.re + 1) / 2 := by simp
            rw [h]
            linarith [hz1])
          (by rw [him2]; linarith [ht])
          (by rw [him2, hRdef]; have := abs_nonneg t; linarith [this])
        rw [him2] at h
        refine le_trans ?_ h
        apply one_div_le_one_div_of_le
          (by exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hPpos)
        apply mul_le_mul_of_nonneg_right _ hPnn
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
        apply Real.exp_le_exp.mpr
        have hpi := Real.pi_pos
        have ht0 := abs_nonneg t
        nlinarith [hpi, ht0]
      rw [hγ, Complex.Gammaℝ_def, norm_mul]
      exact mul_le_mul hpi3 hΓu hdenom' (by positivity)
  have hγpos : (0 : ℝ) < ‖DirichletCharacter.gammaFactor χ z‖ :=
    lt_of_lt_of_le (by positivity) hγmin
  have hL : DirichletCharacter.LFunction χ z
      = DirichletCharacter.completedLFunction χ z / DirichletCharacter.gammaFactor χ z :=
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN1)
  have hLbound : ‖DirichletCharacter.LFunction χ z‖
      ≤ K * (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R) := by
    rw [hL, norm_div, div_eq_mul_inv]
    apply mul_le_mul hξ _ (by positivity) hK0
    have h1 : ‖DirichletCharacter.gammaFactor χ z‖⁻¹
        ≤ (1 : ℝ) / ((1 : ℝ) / (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R)) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hγmin
    rwa [one_div_one_div] at h1
  have hnum : 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R
      ≤ Real.exp (200 * Real.exp |t|) := by
    have hsqrt : Real.sqrt Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])
    have hpi32 : Real.pi ^ (3 / 2 : ℝ) ≤ 8 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      calc Real.pi * Real.sqrt Real.pi ≤ 4 * 2 :=
            mul_le_mul hpi4 hsqrt (Real.sqrt_nonneg _) (by norm_num)
        _ = 8 := by norm_num
    have h32 : (4 : ℝ) * Real.pi ^ (3 / 2 : ℝ) ≤ 32 := by
      calc (4 : ℝ) * Real.pi ^ (3 / 2 : ℝ) ≤ 4 * 8 :=
            mul_le_mul_of_nonneg_left hpi32 (by norm_num)
        _ = 32 := by norm_num
    have h6 : (32 : ℝ) ≤ Real.exp 6 := by
      have he3 := hexp 3 (by norm_num)
      have h2 : Real.exp 6 = (Real.exp 3) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        norm_num
      rw [h2]
      nlinarith [he3]
    have hRlog : (3 * R) ^ R = Real.exp (Real.log (3 * R) * R) :=
      Real.rpow_def_of_pos (by positivity) _
    have hRlog2 : Real.log (3 * R) * R ≤ 3 * R ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * R by positivity)
      have hRpos : (0 : ℝ) ≤ R := by rw [hRdef]; positivity
      nlinarith [h, hRpos]
    have h1 : Real.exp (Real.pi * |t|) * (3 * R) ^ R ≤ Real.exp (Real.pi * |t| + 3 * R ^ 2) := by
      rw [hRlog, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hRlog2]
    calc 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R
        ≤ 32 * Real.exp (Real.pi * |t| + 3 * R ^ 2) := by
          rw [show 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R
              = (4 * Real.pi ^ (3 / 2 : ℝ)) * (Real.exp (Real.pi * |t|) * (3 * R) ^ R) by ring]
          exact mul_le_mul h32 h1 (mul_nonneg (Real.exp_nonneg _) hPnn) (by norm_num)
      _ ≤ Real.exp 6 * Real.exp (Real.pi * |t| + 3 * R ^ 2) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = Real.exp (6 + (Real.pi * |t| + 3 * R ^ 2)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (200 * Real.exp |t|) := by
          apply Real.exp_le_exp.mpr
          have he := hexp |t| (abs_nonneg _)
          nlinarith [he, Real.pi_lt_d2, abs_nonneg t, hRdef]
  calc ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖
      = ‖DirichletCharacter.LFunction χ z‖ * ‖(z + 2) ^ (-3 / 2 : ℂ)‖ := norm_mul _ _
    _ ≤ ‖DirichletCharacter.LFunction χ z‖ * 1 :=
        mul_le_mul_of_nonneg_left hcpow (norm_nonneg _)
    _ = ‖DirichletCharacter.LFunction χ z‖ := mul_one _
    _ ≤ K * (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R) := hLbound
    _ ≤ (K + 1) * (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (Real.pi * |t|) * (3 * R) ^ R) := by
        apply mul_le_mul_of_nonneg_right _ hXnn
        linarith [hK0]
    _ ≤ (K + 1) * Real.exp (200 * Real.exp |t|) :=
        mul_le_mul_of_nonneg_left hnum (by linarith [hK0])

/-- (D3) The `IsBigO` growth hypothesis for `f(z) = L(χ,z)·(z+2)^(-3/2:ℂ)` on the
strip, with `c = 1 < π/3` and `B = 200`. Follows (D2) via the atTop/comap
eventually pattern of `completedLFunction_isBigO_strip`. -/
lemma LFunction_mul_cpow_isBigO_strip {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (fun z : ℂ => DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)) =O[
      Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
      fun z : ℂ => Real.exp (200 * Real.exp (1 * |z.im|)) := by
  obtain ⟨K, hK0, hK⟩ := completedLFunction_norm_le_of_mem_strip χ hχ
  rw [Asymptotics.isBigO_iff]
  refine ⟨K + 1, ?_⟩
  rw [Filter.eventually_inf_principal, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨1, fun y hy z hzy hzstrip => ?_⟩
  have hz' : z.re ∈ Set.Ioo (-1 : ℝ) 2 := hzstrip
  have hz0 : -1 < z.re := (Set.mem_Ioo.mp hz').1
  have hz1 : z.re < 2 := (Set.mem_Ioo.mp hz').2
  have ht : 1 ≤ |z.im| := by rw [hzy]; exact hy
  have hnorm : ‖Real.exp (200 * Real.exp (1 * |z.im|))‖ = Real.exp (200 * Real.exp |z.im|) := by
    rw [show (1 : ℝ) * |z.im| = |z.im| by simp, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm]
  exact LFunction_mul_cpow_norm_le_of_mem_strip hχ hK hz0 hz1 ht

/-- (E) Convexity for primitive `χ ≠ 1`, via three-lines on
`f(z) = L(χ,z)·(z+2)^(-3/2:ℂ)` (boundary constant `2N²`: (C) on `Re z = -1`,
absolute convergence on `Re z = 2`), plus the growth input (D3).
Delivers `C = 8`, `A = 7/2` for the def. -/
theorem LFunctionConvexityBound_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : DirichletCharacter.IsPrimitive χ) :
    LFunctionConvexityBound χ := by
  have hN1 : N ≠ 1 := hχ ∘ DirichletCharacter.level_one' χ
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN2n : 2 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2n
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  -- (i) DiffContOnCl for f on the open strip
  have hslit : ∀ z : ℂ, z ∈ Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2 →
      z + 2 ∈ Complex.slitPlane := by
    intro z hz
    have hz' : z.re ∈ Set.Ioo (-1 : ℝ) 2 := hz
    have h1 : (0 : ℝ) < (z + 2).re := by
      have h2 : (z + 2).re = z.re + 2 := by simp
      rw [h2]; linarith [(Set.mem_Ioo.mp hz').1]
    exact Or.inl h1
  have hslit' : ∀ z : ℂ, z ∈ Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2 →
      z + 2 ∈ Complex.slitPlane := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (-1 : ℝ) 2 := hz
    have h1 : (0 : ℝ) < (z + 2).re := by
      have h2 : (z + 2).re = z.re + 2 := by simp
      rw [h2]; linarith [(Set.mem_Icc.mp hz').1]
    exact Or.inl h1
  have hdiff : DiffContOnCl ℂ
      (fun z : ℂ => DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ))
      (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) := by
    refine ⟨?_, ?_⟩
    · have hd1 : DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
          (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) :=
        (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
      have hd2 : DifferentiableOn ℂ (fun z : ℂ => (z + 2) ^ (-3 / 2 : ℂ))
          (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) :=
        (differentiableOn_id.add (differentiableOn_const (2 : ℂ))).cpow_const hslit
      exact hd1.mul hd2
    · have hclosure : closure (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)
          ⊆ Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2 :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      have hc1 : ContinuousOn (DirichletCharacter.LFunction χ)
          (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
        (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousOn
      have hc2 : ContinuousOn (fun z : ℂ => (z + 2) ^ (-3 / 2 : ℂ))
          (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
        (continuousOn_id.add (continuousOn_const (c := (2 : ℂ)))).cpow_const hslit'
      exact (hc1.mul hc2).mono hclosure
  -- (ii) boundary bound on Re z = 2
  have hle_b : ∀ z : ℂ, z.re = 2 →
      ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro z hz
    have hz2ne : z + 2 ≠ 0 := by
      intro h
      have h0 : (z + 2).re = 0 := by rw [h]; simp
      have h1 : (z + 2).re = z.re + 2 := by simp
      rw [h1, hz] at h0; norm_num at h0
    have hcpow : ‖(z + 2) ^ (-3 / 2 : ℂ)‖ ≤ 1 := by
      have h := norm_cpow_ofReal hz2ne (-3 / 2 : ℝ)
      rw [show ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) by norm_cast] at h
      rw [h]
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
      have h3 : |(z + 2).re| ≤ ‖z + 2‖ := Complex.abs_re_le_norm _
      have h4 : (z + 2).re = 4 := by
        have h5 : (z + 2).re = z.re + 2 := by simp
        rw [h5, hz]; norm_num
      rw [h4] at h3; norm_num at h3
      exact le_trans (by norm_num : (1 : ℝ) ≤ 4) h3
    calc ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖
        = ‖DirichletCharacter.LFunction χ z‖ * ‖(z + 2) ^ (-3 / 2 : ℂ)‖ := norm_mul _ _
      _ ≤ (Real.pi ^ 2 / 6) * 1 :=
          mul_le_mul (LFunction_norm_le_of_two_le_re χ (by linarith [hz])) hcpow
            (by positivity) (by positivity)
      _ ≤ 2 * (N : ℝ) ^ 2 := by
          have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
            have h := Real.pi_lt_d2
            have hpos := Real.pi_pos
            nlinarith [h, hpos]
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
            calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
              _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_one hN1r 2
          calc Real.pi ^ 2 / 6 * 1 = Real.pi ^ 2 / 6 := mul_one _
            _ ≤ 2 := hpi
            _ = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * (N : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
  -- (iii) boundary bound on Re z = -1
  have hle_a : ∀ z : ℂ, z.re = -1 →
      ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro z hz
    set t := z.im with htdef
    have hz2ne : z + 2 ≠ 0 := by
      intro h
      have h0 : (z + 2).re = 0 := by rw [h]; simp
      have h1 : (z + 2).re = z.re + 2 := by simp
      rw [h1, hz] at h0; norm_num at h0
    have hL : ‖DirichletCharacter.LFunction χ z‖
        ≤ (N : ℝ) ^ 2 / 3 * (|t| + 2) ^ (3 / 2 : ℝ) :=
      LFunction_norm_le_on_re_neg_one_of_primitive hprim hz
    have hcpow : ‖(z + 2) ^ (-3 / 2 : ℂ)‖ = ‖z + 2‖ ^ (-(3 / 2 : ℝ)) := by
      have h := norm_cpow_ofReal hz2ne (-3 / 2 : ℝ)
      rw [show ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) by norm_cast,
        show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num] at h
      exact h
    have hnorm2 : ‖z + 2‖ ^ 2 = 1 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h1 : (z + 2).re = 1 := by
        have h2 : (z + 2).re = z.re + 2 := by simp
        rw [h2, hz]; norm_num
      have h2 : (z + 2).im = t := by simp [htdef]
      rw [h1, h2]; ring
    have hratio : (|t| + 2) / ‖z + 2‖ ≤ 3 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ‖z + 2‖)]
      have hsq : (|t| + 2) ^ 2 ≤ (3 * ‖z + 2‖) ^ 2 := by
        rw [mul_pow, hnorm2]
        nlinarith [sq_nonneg (|t| - 1 / 4), sq_abs t]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hrpow : ((|t| + 2) / ‖z + 2‖) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hratio (by norm_num)
    have hprod : (|t| + 2) ^ (3 / 2 : ℝ) * ‖z + 2‖ ^ (-(3 / 2 : ℝ))
        = ((|t| + 2) / ‖z + 2‖) ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ |t| + 2)
        (by positivity : (0 : ℝ) ≤ ‖z + 2‖),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖z + 2‖)]
      exact (div_eq_mul_inv _ _).symm
    have h32 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
      have h : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h]
      have hsqrt : Real.sqrt 3 ≤ 2 := by
        calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc 3 * Real.sqrt 3 ≤ 3 * 2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
        _ = 6 := by norm_num
    calc ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖
        = ‖DirichletCharacter.LFunction χ z‖ * ‖(z + 2) ^ (-3 / 2 : ℂ)‖ := norm_mul _ _
      _ = ‖DirichletCharacter.LFunction χ z‖ * ‖z + 2‖ ^ (-(3 / 2 : ℝ)) := by rw [hcpow]
      _ ≤ ((N : ℝ) ^ 2 / 3 * (|t| + 2) ^ (3 / 2 : ℝ)) * ‖z + 2‖ ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
      _ = (N : ℝ) ^ 2 / 3 * (((|t| + 2) / ‖z + 2‖) ^ (3 / 2 : ℝ)) := by
          rw [mul_assoc, hprod]
      _ ≤ (N : ℝ) ^ 2 / 3 * (3 : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ ≤ (N : ℝ) ^ 2 / 3 * 6 := mul_le_mul_of_nonneg_left h32 (by positivity)
      _ = 2 * (N : ℝ) ^ 2 := by ring
  -- (iv) growth input, packaged for vertical_strip
  have hB : ∃ c < Real.pi / (2 - -1), ∃ B,
      (fun z : ℂ => DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)) =O[
        Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, ?_, 200, LFunction_mul_cpow_isBigO_strip hχ⟩
    rw [show (2 : ℝ) - -1 = 3 by norm_num]
    linarith [Real.pi_gt_three]
  -- (v) conclude with C = 8, A = 7/2
  refine ⟨8, 7 / 2, by norm_num, by norm_num, fun z hz0 hz1 => ?_⟩
  have hfz := PhragmenLindelof.vertical_strip hdiff hB hle_a hle_b hz0 hz1
  have hz2ne : z + 2 ≠ 0 := by
    intro h
    have h0 : (z + 2).re = 0 := by rw [h]; simp
    have h1 : (z + 2).re = z.re + 2 := by simp
    rw [h1] at h0; linarith [hz0]
  have hcpow3 : ‖(z + 2) ^ (3 / 2 : ℂ)‖ = ‖z + 2‖ ^ (3 / 2 : ℝ) := by
    have h := norm_cpow_ofReal hz2ne (3 / 2 : ℝ)
    rw [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by simp] at h
    exact h
  have hL_eq : DirichletCharacter.LFunction χ z
      = (DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)) * (z + 2) ^ (3 / 2 : ℂ) := by
    rw [mul_assoc, ← Complex.cpow_add _ _ hz2ne,
      show (-3 / 2 : ℂ) + (3 / 2 : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one]
  have hnormz2 : ‖z + 2‖ ≤ 2 * (|z.im| + 2) := by
    have hle : ‖z + 2‖ ≤ |(z + 2).re| + |(z + 2).im| := by
      have hsq : ‖z + 2‖ ^ 2 ≤ (|(z + 2).re| + |(z + 2).im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_abs (z + 2).re, sq_abs (z + 2).im, abs_nonneg (z + 2).re,
          abs_nonneg (z + 2).im,
          mul_nonneg (abs_nonneg (z + 2).re) (abs_nonneg (z + 2).im)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hre : |(z + 2).re| ≤ 4 := by
      have h1 : (z + 2).re = z.re + 2 := by simp
      rw [h1, abs_of_nonneg (by linarith [hz0])]; linarith [hz1]
    have him : |(z + 2).im| = |z.im| := by simp
    calc ‖z + 2‖ ≤ |(z + 2).re| + |(z + 2).im| := hle
      _ ≤ 4 + |z.im| := by rw [him]; exact add_le_add hre le_rfl
      _ ≤ 2 * (|z.im| + 2) := by linarith [abs_nonneg z.im]
  have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have h : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h]
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt 2 ≤ 2 * 2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = 4 := by norm_num
  have hNpow : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hN1r
    norm_num
  have htpow : (|z.im| + 2) ^ (3 / 2 : ℝ) ≤ (|z.im| + 2) ^ (7 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) (by norm_num)
  have hX : (N : ℝ) ^ 2 * (|z.im| + 2) ^ (3 / 2 : ℝ)
      ≤ ((N : ℝ) * (|z.im| + 2)) ^ (7 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (N : ℝ))
      (by positivity : (0 : ℝ) ≤ |z.im| + 2)]
    exact mul_le_mul hNpow htpow (by positivity) (by positivity)
  calc ‖DirichletCharacter.LFunction χ z‖
      = ‖(DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)) * (z + 2) ^ (3 / 2 : ℂ)‖ :=
        congrArg _ hL_eq
    _ = ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖ * ‖(z + 2) ^ (3 / 2 : ℂ)‖ :=
        norm_mul _ _
    _ = ‖DirichletCharacter.LFunction χ z * (z + 2) ^ (-3 / 2 : ℂ)‖ * ‖z + 2‖ ^ (3 / 2 : ℝ) := by
        rw [hcpow3]
    _ ≤ (2 * (N : ℝ) ^ 2) * (2 * (|z.im| + 2)) ^ (3 / 2 : ℝ) :=
        mul_le_mul hfz
          (Real.rpow_le_rpow (by positivity) hnormz2 (by norm_num))
          (by positivity) (by positivity)
    _ = (2 * (N : ℝ) ^ 2) * ((2 : ℝ) ^ (3 / 2 : ℝ) * (|z.im| + 2) ^ (3 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : (0 : ℝ) ≤ |z.im| + 2)]
    _ ≤ (2 * (N : ℝ) ^ 2) * (4 * (|z.im| + 2) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h23 (by positivity)) (by positivity)
    _ = 8 * ((N : ℝ) ^ 2 * (|z.im| + 2) ^ (3 / 2 : ℝ)) := by ring
    _ ≤ 8 * (((N : ℝ) * (|z.im| + 2)) ^ (7 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hX (by norm_num)

/-- (F) Convexity for every `χ ≠ 1`: reduce to the primitive character via
`LFunction_changeLevel`; the Euler-factor product over `N.primeFactors` is a
constant depending only on `N`, absorbed into `C`. -/
theorem LFunctionConvexityBound_of_ne_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    LFunctionConvexityBound χ := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  set χ₀ := χ.primitiveCharacter with hχ₀def
  have hχ₀ : χ₀ ≠ 1 := by
    intro h0
    apply hχ
    have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
    rw [← hχ₀def, h0, DirichletCharacter.changeLevel_one] at hch
    exact hch.symm
  have hprim₀ : χ₀.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  obtain ⟨C₀, A₀, hC₀, hA₀, hbound₀⟩ :=
    LFunctionConvexityBound_of_primitive (χ := χ₀) hχ₀ hprim₀
  set P : ℝ := ∏ p ∈ N.primeFactors, (1 + (p : ℝ)) with hPdef
  have hP0 : (0 : ℝ) ≤ P := by
    rw [hPdef]
    exact Finset.prod_nonneg (fun p _ => by positivity)
  have hMN : χ.conductor ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) χ.conductor_dvd_level
  have hMNr : (χ.conductor : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  refine ⟨P * C₀, A₀, by positivity, hA₀, fun z hz0 hz1 => ?_⟩
  have hchange : DirichletCharacter.LFunction χ z
      = DirichletCharacter.LFunction χ₀ z *
        ∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-z)) := by
    conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)]
    exact DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ₀ (Or.inl hχ₀)
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-z))‖ ≤ P := by
    calc ‖∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-z))‖
        ≤ ∏ p ∈ N.primeFactors, ‖1 - χ₀ p * (p : ℂ) ^ (-z)‖ :=
          Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ N.primeFactors, (1 + (p : ℝ)) := by
          apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
          intro p hp
          have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
          have hχnorm : ‖χ₀ (p : ZMod χ.conductor)‖ ≤ 1 :=
            DirichletCharacter.norm_le_one χ₀ _
          have hpow : ‖(p : ℂ) ^ (-z)‖ ≤ (p : ℝ) := by
            rw [← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (p : ℝ)) (-z)]
            have hre : (-z).re = -z.re := by simp
            rw [hre]
            calc (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hz0])
              _ = (p : ℝ) := Real.rpow_one _
          calc ‖1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)‖
              ≤ ‖(1 : ℂ)‖ + ‖χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)‖ :=
                norm_sub_le _ _
            _ = 1 + ‖χ₀ (p : ZMod χ.conductor)‖ * ‖(p : ℂ) ^ (-z)‖ := by
                rw [norm_one, norm_mul]
            _ ≤ 1 + 1 * (p : ℝ) := by
                have hmul := mul_le_mul hχnorm hpow (by positivity)
                  (by norm_num : (0 : ℝ) ≤ 1)
                linarith
            _ = 1 + (p : ℝ) := by rw [one_mul]
      _ = P := rfl
  calc ‖DirichletCharacter.LFunction χ z‖
      = ‖DirichletCharacter.LFunction χ₀ z‖ *
        ‖∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-z))‖ := by
        rw [hchange, norm_mul]
    _ ≤ (C₀ * ((χ.conductor : ℝ) * (|z.im| + 2)) ^ A₀) * P :=
        mul_le_mul (hbound₀ z hz0 hz1) hprod (norm_nonneg _)
          (mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _))
    _ = P * (C₀ * ((χ.conductor : ℝ) * (|z.im| + 2)) ^ A₀) := by ring
    _ ≤ P * (C₀ * ((N : ℝ) * (|z.im| + 2)) ^ A₀) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hC₀
        apply Real.rpow_le_rpow (by positivity) _ hA₀
        exact mul_le_mul_of_nonneg_right hMNr (by positivity)
    _ = (P * C₀) * ((N : ℝ) * (|z.im| + 2)) ^ A₀ := by ring

/-- (D1) unconditional for `χ ≠ 1`: the short-interval zero count, with the
convexity hypothesis discharged by `LFunctionConvexityBound_of_ne_one` (Dec 9). -/
theorem interval_zero_count_of_ne_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t : ℝ} :
    ∃ K : ℝ, 0 ≤ K ∧
      ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
        ≤ K * Real.log (N * (|t| + 2)) :=
  interval_zero_count_of_convexity hχ (LFunctionConvexityBound_of_ne_one hχ)

/-- (G) The def is FALSE for the trivial character: `L(1,·)` has a pole at
`s = 1` with nonzero residue, so it cannot satisfy any bound of the def's shape
near `s = 1`. -/
theorem not_LFunctionConvexityBound_one :
    ¬ LFunctionConvexityBound (1 : DirichletCharacter ℂ N) := by
  intro hconv
  obtain ⟨C, A, hC, hA, hbound⟩ := hconv
  -- the residue is nonzero
  have hRne : (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℕ) ≤ p := hpprime.two_le
    have hpc : (p : ℂ) ≠ 1 := by
      intro h
      have h2 : p = 1 := by exact_mod_cast h
      omega
    rw [sub_ne_zero]
    intro h
    have h2 : (p : ℂ)⁻¹ = 1 := h.symm
    have h3 : (p : ℂ) = 1 := by rw [← inv_inv (p : ℂ), h2, inv_one]
    exact hpc h3
  -- the path t ↦ 1 + t tends to 1 within {1}ᶜ
  have hpath : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 := h0.const_add (1 : ℂ)
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hcon
      have ht0 : (t : ℂ) ≠ 0 := by
        rw [ne_eq, Complex.ofReal_eq_zero]
        exact ne_of_gt ht
      have ht0' : (t : ℂ) = 0 := by linear_combination hcon
      exact ht0 ht0'
  set R : ℂ := ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) with hRdef
  have hres : Filter.Tendsto
      (fun s => (s - 1) * DirichletCharacter.LFunctionTrivChar N s) (𝓝[≠] 1) (𝓝 R) :=
    DirichletCharacter.LFunctionTrivChar_residue_one
  have htoR : Filter.Tendsto
      (fun t : ℝ => ((1 : ℂ) + (t : ℂ) - 1) *
        DirichletCharacter.LFunctionTrivChar N ((1 : ℂ) + (t : ℂ))) (𝓝[>] 0) (𝓝 R) :=
    hres.comp hpath
  -- but the same quantity tends to 0 by the assumed bound
  have hlim0 : Filter.Tendsto (fun t : ℝ => t * (C * ((N : ℝ) * 2) ^ A)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_id.mul_const (C * ((N : ℝ) * 2) ^ A)).tendsto (0 : ℝ)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hto0 : Filter.Tendsto
      (fun t : ℝ => ((1 : ℂ) + (t : ℂ) - 1) *
        DirichletCharacter.LFunctionTrivChar N ((1 : ℂ) + (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have ht1' : t < 1 := Set.mem_Iio.mp ht1
    have hzre : ((1 : ℂ) + (t : ℂ)).re = 1 + t := by simp
    have hzim : ((1 : ℂ) + (t : ℂ)).im = 0 := by simp
    have hb := hbound ((1 : ℂ) + (t : ℂ)) (by rw [hzre]; linarith [ht0]) (by rw [hzre]; linarith [ht1'])
    rw [hzim] at hb
    simp only [abs_zero, zero_add] at hb
    have hsub : (1 : ℂ) + (t : ℂ) - 1 = (t : ℂ) := by simp
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left hb (le_of_lt ht0)
  have hR0 : R = 0 := tendsto_nhds_unique htoR hto0
  exact hRne hR0



/-- Kernel identity (B1, step 1): the differentiated-Poisson kernel in the
`differentiatedPoissonJensen` def equals `2 * ζ / (ζ - v)^2`, the complex
derivative of the Herglotz–Riesz kernel in its second argument. -/
lemma diffPoissonKernel_eq {R : ℝ} (_hR : 0 < R) {ζ v : ℂ}
    (hζ : ‖ζ‖ = R) (hv : ‖v‖ < R) :
    2 * ((R : ℂ) ^ 2 - conj v * ζ) / ((ζ - v) ^ 2 * (conj ζ - conj v))
      = 2 * ζ / (ζ - v) ^ 2 := by
  have hζv : ζ - v ≠ 0 := by
    intro h
    have hzv : ζ = v := sub_eq_zero.mp h
    rw [hzv] at hζ
    linarith [norm_nonneg v, hv]
  have hζv' : conj ζ - conj v ≠ 0 := by
    rw [← map_sub]
    intro h
    apply hζv
    have hnorm : ‖conj (ζ - v)‖ = 0 := by rw [h, norm_zero]
    rw [Complex.norm_conj] at hnorm
    exact norm_eq_zero.mp hnorm
  have hζζ : ζ * conj ζ = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_cast
  field_simp
  rw [mul_sub, ← hζζ]
  ring

/-- Derivative of the Herglotz–Riesz kernel in its second argument. -/
lemma hasDerivAt_herglotzRieszKernel {c w z : ℂ} (hz : z ≠ w) :
    HasDerivAt (fun w => herglotzRieszKernel c w z) (2 * (z - c) / (z - w) ^ 2) w := by
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
  have hsub : (z - c) - (w - c) = z - w := by ring
  have hnum : HasDerivAt (fun w => (z - c) + (w - c)) 1 w := by
    refine ((hasDerivAt_const w (z - c)).add ((hasDerivAt_id w).sub_const c)).congr_deriv ?_
    simp
  have hden : HasDerivAt (fun w => (z - c) - (w - c)) (-1) w := by
    refine ((hasDerivAt_const w (z - c)).sub ((hasDerivAt_id w).sub_const c)).congr_deriv ?_
    simp
  have h := hnum.div hden (by rw [hsub]; exact hzw)
  show HasDerivAt (fun w => ((z - c) + (w - c)) / ((z - c) - (w - c)))
    (2 * (z - c) / (z - w) ^ 2) w
  refine h.congr_deriv ?_
  rw [hsub]
  rw [div_eq_div_iff (pow_ne_zero 2 hzw) (pow_ne_zero 2 hzw)]
  ring

/-- The holomorphic Poisson integral of `log |f|` on the circle: the
holomorphic function whose real part is the Poisson integral of `log |f|`. -/
noncomputable def poissonIntegralHol (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    (Real.log ‖f (circleMap c R θ)‖ : ℂ) * herglotzRieszKernel c w (circleMap c R θ)

/-- Differentiating the holomorphic Poisson integral under the integral sign
(B1, step 2): `poissonIntegralHol` is differentiable at every interior point,
with derivative the integral of `log |f|` against the differentiated kernel
`2 * (ζ - c) / (ζ - w)^2` (which equals the def's kernel by
`diffPoissonKernel_eq`). -/
lemma hasDerivAt_poissonIntegralHol {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball c R) :
    HasDerivAt (poissonIntegralHol f c R)
      ((1 / (2 * Real.pi) : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖f (circleMap c R θ)‖ : ℂ)
          * (2 * (circleMap c R θ - c) / (circleMap c R θ - w₀) ^ 2)) w₀ := by
  have hw₀n : ‖w₀ - c‖ < R := by
    rwa [Metric.mem_ball, dist_eq_norm] at hw₀
  set ρ : ℝ := (R - ‖w₀ - c‖) / 2 with hρ_def
  set r : ℝ := ‖w₀ - c‖ + ρ with hr_def
  have hρ : 0 < ρ := by rw [hρ_def]; linarith
  have hr : ‖w₀ - c‖ < r := by rw [hr_def]; linarith
  have hrR : r < R := by rw [hr_def, hρ_def]; linarith
  have hrpos : 0 < R - r := by linarith
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- the log term is interval-integrable on the circle
  have hmero : MeromorphicOn f (Metric.sphere c |R|) := by
    rw [abs_of_pos hR]
    exact (hf.mono Metric.sphere_subset_closedBall).meromorphicOn
  have hcirc : CircleIntegrable (fun x => Real.log ‖f x‖) c R :=
    hmero.circleIntegrable_log_norm
  have hlog_int : IntervalIntegrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
      MeasureTheory.volume 0 (2 * Real.pi) := hcirc
  have hlog_meas : MeasureTheory.AEStronglyMeasurable
      (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ))
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    have h1 : MeasureTheory.AEStronglyMeasurable (fun θ => Real.log ‖f (circleMap c R θ)‖)
        (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hlog_int).aestronglyMeasurable
    rw [Set.uIoc_of_le h2π]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable h1
  -- circle points have norm R from c
  have hζ : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  -- denominator nonvanishing for w inside the disc
  have hden : ∀ {w : ℂ}, ‖w - c‖ < R → ∀ θ : ℝ,
      (circleMap c R θ - c) - (w - c) ≠ 0 := by
    intro w hw θ h0
    have h2 : ‖w - c‖ = R := by
      have h3 : circleMap c R θ - c = w - c := sub_eq_zero.mp h0
      rw [← h3, hζ θ]
    linarith
  have hne : ∀ {w : ℂ}, ‖w - c‖ < R → ∀ θ : ℝ, circleMap c R θ ≠ w := by
    intro w hw θ h0
    have h2 : ‖w - c‖ = R := by
      have h3 : circleMap c R θ - c = w - c := by rw [h0]
      rw [← h3, hζ θ]
    linarith
  -- continuity of the kernel in θ
  have hK_cont : ∀ {w : ℂ}, ‖w - c‖ < R →
      Continuous (fun θ : ℝ => herglotzRieszKernel c w (circleMap c R θ)) := by
    intro w hw
    show Continuous (fun θ : ℝ =>
      ((circleMap c R θ - c) + (w - c)) / ((circleMap c R θ - c) - (w - c)))
    apply Continuous.div
    · exact ((continuous_circleMap c R).sub continuous_const).add continuous_const
    · exact ((continuous_circleMap c R).sub continuous_const).sub continuous_const
    · exact hden hw
  have hK'_cont : ∀ {w : ℂ}, ‖w - c‖ < R →
      Continuous (fun θ : ℝ =>
        2 * (circleMap c R θ - c) / (circleMap c R θ - w) ^ 2) := by
    intro w hw
    apply Continuous.div
    · exact continuous_const.mul ((continuous_circleMap c R).sub continuous_const)
    · exact ((continuous_circleMap c R).sub continuous_const).pow 2
    · intro θ
      exact pow_ne_zero 2 (sub_ne_zero.mpr (hne hw θ))
  -- the uniform derivative bound
  have hbound : ∀ θ : ℝ, ∀ w ∈ Metric.ball w₀ ρ,
      ‖(Real.log ‖f (circleMap c R θ)‖ : ℂ)
          * (2 * (circleMap c R θ - c) / (circleMap c R θ - w) ^ 2)‖
        ≤ (2 * R / (R - r) ^ 2) * |Real.log ‖f (circleMap c R θ)‖| := by
    intro θ w hw
    have hwn : ‖w - c‖ < r := by
      have h1 : ‖w - c‖ ≤ ‖w - w₀‖ + ‖w₀ - c‖ := by
        calc ‖w - c‖ = ‖(w - w₀) + (w₀ - c)‖ := by congr 1; ring
          _ ≤ ‖w - w₀‖ + ‖w₀ - c‖ := norm_add_le _ _
      have h2 : ‖w - w₀‖ < ρ := by
        rwa [Metric.mem_ball, dist_eq_norm] at hw
      rw [hr_def]
      linarith
    have hζw : R - r ≤ ‖circleMap c R θ - w‖ := by
      have h1 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      rw [hζ θ] at h1
      have h2 : circleMap c R θ - w = (circleMap c R θ - c) - (w - c) := by ring
      rw [h2]
      linarith
    have hζw2 : (R - r) ^ 2 ≤ ‖circleMap c R θ - w‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg (circleMap c R θ - w)]) hζw 2
    have hnormK : ‖2 * (circleMap c R θ - c) / (circleMap c R θ - w) ^ 2‖
        = 2 * R / ‖circleMap c R θ - w‖ ^ 2 := by
      rw [norm_div, norm_mul, hζ, norm_pow]
      norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnormK]
    calc |Real.log ‖f (circleMap c R θ)‖| * (2 * R / ‖circleMap c R θ - w‖ ^ 2)
        ≤ |Real.log ‖f (circleMap c R θ)‖| * (2 * R / (R - r) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2 * R)
              (by positivity : (0:ℝ) < (R - r) ^ 2) hζw2) (abs_nonneg _)
      _ = (2 * R / (R - r) ^ 2) * |Real.log ‖f (circleMap c R θ)‖| := mul_comm _ _
  -- apply differentiation under the integral sign
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun w θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
      * herglotzRieszKernel c w (circleMap c R θ))
    (F' := fun w θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
      * (2 * (circleMap c R θ - c) / (circleMap c R θ - w) ^ 2))
    (bound := fun θ => (2 * R / (R - r) ^ 2) * |Real.log ‖f (circleMap c R θ)‖|)
    (s := Metric.ball w₀ ρ)
    (Metric.ball_mem_nhds w₀ hρ)
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀] with w hw
      exact (hlog_meas.mul ((hK_cont (by rwa [Metric.mem_ball, dist_eq_norm] at hw)).aestronglyMeasurable)))
    (by
      -- IntervalIntegrable (F w₀)
      have hKmeas : MeasureTheory.AEStronglyMeasurable
          (fun θ => herglotzRieszKernel c w₀ (circleMap c R θ))
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        (hK_cont hw₀n).aestronglyMeasurable
      have hKbdd : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          ‖herglotzRieszKernel c w₀ (circleMap c R θ)‖
            ≤ (R + ‖w₀ - c‖) / (R - ‖w₀ - c‖) := by
        filter_upwards with θ
        show ‖((circleMap c R θ - c) + (w₀ - c)) / ((circleMap c R θ - c) - (w₀ - c))‖
          ≤ (R + ‖w₀ - c‖) / (R - ‖w₀ - c‖)
        rw [norm_div]
        have hnum : ‖(circleMap c R θ - c) + (w₀ - c)‖ ≤ R + ‖w₀ - c‖ := by
          calc ‖(circleMap c R θ - c) + (w₀ - c)‖
              ≤ ‖circleMap c R θ - c‖ + ‖w₀ - c‖ := norm_add_le _ _
            _ = R + ‖w₀ - c‖ := by rw [hζ θ]
        have hden' : R - ‖w₀ - c‖ ≤ ‖(circleMap c R θ - c) - (w₀ - c)‖ := by
          have h1 := norm_sub_norm_le (circleMap c R θ - c) (w₀ - c)
          rw [hζ θ] at h1
          exact h1
        have hpos : (0:ℝ) < ‖(circleMap c R θ - c) - (w₀ - c)‖ := by
          rw [norm_pos_iff]; exact hden hw₀n θ
        exact div_le_div₀ (by positivity) hnum (by linarith) hden'
      have hlogIoc : MeasureTheory.Integrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hlog_int
      have hprod : MeasureTheory.Integrable
          (fun θ => herglotzRieszKernel c w₀ (circleMap c R θ)
            * (Real.log ‖f (circleMap c R θ)‖ : ℂ))
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        apply MeasureTheory.Integrable.bdd_mul _ hKmeas hKbdd
        exact hlogIoc.ofReal
      have hprod' : MeasureTheory.Integrable
          (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
            * herglotzRieszKernel c w₀ (circleMap c R θ))
          (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        apply hprod.congr
        filter_upwards with θ
        exact mul_comm _ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hprod')
    (by
      exact hlog_meas.mul ((hK'_cont hw₀n).aestronglyMeasurable))
    (by
      filter_upwards with θ _ w hw
      exact hbound θ w hw)
    (by
      exact (hlog_int.abs).const_mul (2 * R / (R - r) ^ 2))
    (by
      filter_upwards with θ _ w hw
      have hwn : ‖w - c‖ < R := lt_trans (by
        have h1 : ‖w - c‖ ≤ ‖w - w₀‖ + ‖w₀ - c‖ := by
          calc ‖w - c‖ = ‖(w - w₀) + (w₀ - c)‖ := by congr 1; ring
            _ ≤ ‖w - w₀‖ + ‖w₀ - c‖ := norm_add_le _ _
        have h2 : ‖w - w₀‖ < ρ := by
          rwa [Metric.mem_ball, dist_eq_norm] at hw
        rw [hr_def]
        linarith) hrR
      exact (hasDerivAt_herglotzRieszKernel (hne hwn θ)).const_mul _)
  obtain ⟨-, hderiv⟩ := key
  have hΦ : HasDerivAt (poissonIntegralHol f c R)
      ((1 / (2 * Real.pi) : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖f (circleMap c R θ)‖ : ℂ)
          * (2 * (circleMap c R θ - c) / (circleMap c R θ - w₀) ^ 2)) w₀ :=
    hderiv.const_mul _
  exact hΦ

/-- Integrability of the holomorphic Poisson integrand (B1, step 2a). -/
lemma poissonIntegrand_integrable {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    IntervalIntegrable (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
      * herglotzRieszKernel c w (circleMap c R θ)) MeasureTheory.volume 0 (2 * Real.pi) := by
  have hw' : ‖w - c‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmero : MeromorphicOn f (Metric.sphere c |R|) := by
    rw [abs_of_pos hR]
    exact (hf.mono Metric.sphere_subset_closedBall).meromorphicOn
  have hlog_int : IntervalIntegrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
      MeasureTheory.volume 0 (2 * Real.pi) := hmero.circleIntegrable_log_norm
  have hζ : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hden : ∀ θ : ℝ, (circleMap c R θ - c) - (w - c) ≠ 0 := by
    intro θ h0
    have h2 : ‖w - c‖ = R := by
      have h3 : circleMap c R θ - c = w - c := sub_eq_zero.mp h0
      rw [← h3, hζ θ]
    linarith
  have hK_cont : Continuous (fun θ : ℝ => herglotzRieszKernel c w (circleMap c R θ)) := by
    show Continuous (fun θ : ℝ =>
      ((circleMap c R θ - c) + (w - c)) / ((circleMap c R θ - c) - (w - c)))
    apply Continuous.div
    · exact ((continuous_circleMap c R).sub continuous_const).add continuous_const
    · exact ((continuous_circleMap c R).sub continuous_const).sub continuous_const
    · exact hden
  have hKmeas : MeasureTheory.AEStronglyMeasurable
      (fun θ => herglotzRieszKernel c w (circleMap c R θ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hK_cont.aestronglyMeasurable
  have hKbdd : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ‖herglotzRieszKernel c w (circleMap c R θ)‖
        ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
    filter_upwards with θ
    show ‖((circleMap c R θ - c) + (w - c)) / ((circleMap c R θ - c) - (w - c))‖
      ≤ (R + ‖w - c‖) / (R - ‖w - c‖)
    rw [norm_div]
    have hnum : ‖(circleMap c R θ - c) + (w - c)‖ ≤ R + ‖w - c‖ := by
      calc ‖(circleMap c R θ - c) + (w - c)‖
          ≤ ‖circleMap c R θ - c‖ + ‖w - c‖ := norm_add_le _ _
        _ = R + ‖w - c‖ := by rw [hζ θ]
    have hden' : R - ‖w - c‖ ≤ ‖(circleMap c R θ - c) - (w - c)‖ := by
      have h1 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      rw [hζ θ] at h1
      exact h1
    have hpos : (0:ℝ) < ‖(circleMap c R θ - c) - (w - c)‖ := by
      rw [norm_pos_iff]; exact hden θ
    exact div_le_div₀ (by positivity) hnum (by linarith) hden'
  have hlogIoc : MeasureTheory.Integrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hlog_int
  have hprod : MeasureTheory.Integrable
      (fun θ => herglotzRieszKernel c w (circleMap c R θ)
        * (Real.log ‖f (circleMap c R θ)‖ : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    apply MeasureTheory.Integrable.bdd_mul _ hKmeas hKbdd
    exact hlogIoc.ofReal
  have hprod' : MeasureTheory.Integrable
      (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * herglotzRieszKernel c w (circleMap c R θ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    apply hprod.congr
    filter_upwards with θ
    exact mul_comm _ _
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hprod'

/-- Real part of the holomorphic Poisson integral (B1, step 2b): it is the
Poisson integral (circle average) of `log |f|` against the real part of the
Herglotz–Riesz kernel. -/
lemma re_poissonIntegralHol {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    {w : ℂ} (hw : w ∈ Metric.ball c R) :
    (poissonIntegralHol f c R w).re
      = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w)
          • (fun z => Real.log ‖f z‖)) c R := by
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint : MeasureTheory.Integrable (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * herglotzRieszKernel c w (circleMap c R θ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp
      (poissonIntegrand_integrable hR hf hw)
  have hre : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖f (circleMap c R θ)‖ : ℂ)
          * herglotzRieszKernel c w (circleMap c R θ)).re
      = ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖f (circleMap c R θ)‖
          * (herglotzRieszKernel c w (circleMap c R θ)).re := by
    rw [intervalIntegral.integral_of_le h2π, intervalIntegral.integral_of_le h2π]
    show (∫ θ in Set.Ioc 0 (2 * Real.pi),
        (Real.log ‖f (circleMap c R θ)‖ : ℂ)
          * herglotzRieszKernel c w (circleMap c R θ)).re
      = ∫ θ in Set.Ioc 0 (2 * Real.pi),
        Real.log ‖f (circleMap c R θ)‖
          * (herglotzRieszKernel c w (circleMap c R θ)).re
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with θ
    rw [Complex.reCLM_apply, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  show ((1 / (2 * Real.pi) : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * herglotzRieszKernel c w (circleMap c R θ)).re
    = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w)
        • (fun z => Real.log ‖f z‖)) c R
  have hcast : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.mul_re, hre]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.circleAverage_def, smul_eq_mul, one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact mul_comm _ _

/-- The meromorphic order of a non-identically-zero analytic function is
finite at every point of the closed disc (B1, step 4a): if the order were
`⊤`, `f` would vanish in a neighborhood of `u`, and the identity principle
on the connected closed disc would force `f c = 0`. -/
lemma meromorphicOrderAt_ne_top_of_analyticOnNhd {R : ℝ} (hR : 0 < R) {c : ℂ}
    {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hfc : f c ≠ 0)
    {u : ℂ} (hu : u ∈ Metric.closedBall c R) :
    meromorphicOrderAt f u ≠ ⊤ := by
  intro htop
  have hfa : AnalyticAt ℂ f u := hf u hu
  rw [hfa.meromorphicOrderAt_eq] at htop
  have htop' : analyticOrderAt f u = ⊤ := by
    cases h : analyticOrderAt f u with
    | top => rfl
    | coe n =>
      rw [h, ENat.map_natCast] at htop
      exact absurd htop WithTop.coe_ne_top
  rw [analyticOrderAt_eq_top] at htop'
  have hfreq : ∃ᶠ z in 𝓝[≠] u, f z = 0 :=
    (htop'.filter_mono nhdsWithin_le_nhds).frequently
  have hEq : Set.EqOn f 0 (Metric.closedBall c R) :=
    hf.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_closedBall c R).isPreconnected hu hfreq
  have hcu : f c = 0 :=
    hEq (Metric.mem_closedBall.mpr (by rw [dist_self]; exact hR.le))
  exact hfc hcu

/-- Pointwise factorization of an analytic function on the closed disc
(B1, step 4b): `f = (finite product over the divisor) • g` with `g`
analytic and zero-free on the closed disc. The codiscrete equality from
`extract_zeros_poles` is returned alongside, and is upgraded to a pointwise
equality at interior points via continuity (the closed ball is a
neighborhood of interior points, so the punctured-neighborhood agreement
applies). -/
lemma exists_factorization {R : ℝ} (hR : 0 < R) {c : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hfc : f c ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.closedBall c R)
      ∧ (∀ u ∈ Metric.closedBall c R, g u ≠ 0)
      ∧ f =ᶠ[Filter.codiscreteWithin (Metric.closedBall c R)]
          (∏ᶠ u, (· - u) ^
            (MeromorphicOn.divisor f (Metric.closedBall c R)) u) • g
      ∧ ∀ z ∈ Metric.ball c R,
          f z = ((∏ᶠ u, (· - u) ^
              (MeromorphicOn.divisor f (Metric.closedBall c R)) u) • g) z := by
  set CB := Metric.closedBall c R with hCB
  set D := MeromorphicOn.divisor f CB with hD
  have hmero : MeromorphicOn f CB := hf.meromorphicOn
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  have htop : ∀ u : CB, meromorphicOrderAt f (u : ℂ) ≠ ⊤ := by
    intro ⟨u, hu⟩
    exact meromorphicOrderAt_ne_top_of_analyticOnNhd hR hf hfc hu
  obtain ⟨g, hg, hg0, heq⟩ := hmero.extract_zeros_poles htop hfin
  refine ⟨g, hg, fun u hu => hg0 ⟨u, hu⟩, heq, ?_⟩
  intro z hz
  have hzCB : z ∈ CB := Metric.ball_subset_closedBall hz
  have hcont_f : ContinuousAt f z := (hf z hzCB).continuousAt
  -- The finite product function is continuous at `z`.
  have hFeq : (∏ᶠ u, (· - u) ^ D u) = ∏ u ∈ hfin.toFinset, (· - u) ^ D u := by
    apply finprod_eq_prod_of_mulSupport_subset
    rw [Function.FactorizedRational.mulSupport]
    exact fun u hu => hfin.mem_toFinset.mpr hu
  have hcontF : ContinuousAt (∏ᶠ u, (· - u) ^ D u) z := by
    rw [hFeq]
    apply Continuous.continuousAt
    have hFeq' : (∏ u ∈ hfin.toFinset, (· - u) ^ D u)
        = fun a => ∏ u ∈ hfin.toFinset, (a - u) ^ D u := by
      funext a
      exact Finset.prod_apply a _ _
    rw [hFeq']
    apply continuous_finsetProd
    intro u hu
    have huCB : u ∈ CB := by
      by_contra hnot
      have hDu0 : D u = 0 := by
        rw [hD, MeromorphicOn.divisor_def]
        simp [hnot]
      exact (Function.mem_support.mp (hfin.mem_toFinset.mp hu)) hDu0
    have hDu : 0 ≤ D u := divisor_nonneg_of_analyticOnNhd hf huCB
    have hfactor : (fun x : ℂ => (x - u) ^ D u)
        = (fun x : ℂ => (x - u) ^ (D u).toNat) := by
      funext x
      conv_lhs => rw [show D u = ((D u).toNat : ℤ) from (Int.toNat_of_nonneg hDu).symm]
      rw [zpow_natCast]
    show Continuous (fun x : ℂ => (x - u) ^ D u)
    rw [hfactor]
    exact (continuous_id.sub continuous_const).pow _
  have hcont_g : ContinuousAt g z := (hg z hzCB).continuousAt
  have hcont_R : ContinuousAt ((∏ᶠ u, (· - u) ^ D u) • g) z :=
    hcontF.mul hcont_g
  -- Upgrade the codiscrete equality to a punctured-neighborhood equality.
  have heqNE : ∀ᶠ y in 𝓝[≠] z,
      y ∈ CB → f y = ((∏ᶠ u, (· - u) ^ D u) • g) y :=
    (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq) z hzCB
  have hev : f =ᶠ[𝓝[≠] z] ((∏ᶠ u, (· - u) ^ D u) • g) := by
    filter_upwards [heqNE, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)]
      with y hy1 hy2
    exact hy1 (Metric.ball_subset_closedBall hy2)
  have hlim_f : Filter.Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
    hcont_f.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_R : Filter.Tendsto ((∏ᶠ u, (· - u) ^ D u) • g) (𝓝[≠] z) (𝓝 (f z)) :=
    hlim_f.congr' hev
  have hlim_R' : Filter.Tendsto ((∏ᶠ u, (· - u) ^ D u) • g) (𝓝[≠] z)
      (𝓝 (((∏ᶠ u, (· - u) ^ D u) • g) z)) :=
    hcont_R.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim_R hlim_R'

/-- The real part of a complex number divided by a positive real scalar:
`(w / R).re = w.re / R` (B1, step 4c helper). -/
lemma Complex.div_ofReal_re {R : ℝ} (w : ℂ) :
    (w / (R : ℂ)).re = w.re / R := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- Per-factor Poisson identity, interior zero (B1, step 4c): the Poisson
integral of `log ‖· − u‖` against the Herglotz–Riesz kernel equals
`log ‖(R² − conj (u−c)(w−c))/R‖`, proved by applying the Poisson formula
to the harmonic function `log ‖(R² − conj (u−c)(·−c))/R‖`. -/
lemma circleAverage_log_sub_of_interior {R : ℝ} (hR : 0 < R) {c u w : ℂ}
    (hu : ‖u - c‖ < R) (hw : w ∈ Metric.ball c R) :
    Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖z - u‖)) c R
      = Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
  -- The kernel factor `conj (u−c)(x−c)` is strictly smaller than `R²` on the disc.
  have hlt : ∀ x ∈ Metric.closedBall c R,
      ‖conj (u - c) * (x - c)‖ < R^2 := by
    intro x hx
    have hxc : ‖x - c‖ ≤ R := dist_eq_norm x c ▸ Metric.mem_closedBall.mp hx
    rw [norm_mul, Complex.norm_conj]
    calc ‖u - c‖ * ‖x - c‖ ≤ ‖u - c‖ * R :=
          mul_le_mul_of_nonneg_left hxc (norm_nonneg _)
      _ < R * R := mul_lt_mul_of_pos_right hu hR
      _ = R^2 := by ring
  -- Hence the real part of the affine function is positive on the disc.
  have hRe : ∀ x ∈ Metric.closedBall c R,
      0 < (((R:ℂ)^2 - conj (u - c) * (x - c)) / (R:ℂ)).re := by
    intro x hx
    have hle : (conj (u - c) * (x - c)).re ≤ ‖conj (u - c) * (x - c)‖ :=
      Complex.re_le_norm _
    have hnum : (((R:ℂ)^2 - conj (u - c) * (x - c)).re)
        = R^2 - (conj (u - c) * (x - c)).re := by
      rw [Complex.sub_re]
      congr 1
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.div_ofReal_re, hnum]
    exact div_pos (by linarith [hlt x hx, hle]) hR
  -- `log` of the affine function is analytic on the closed disc.
  have hlogA : ∀ x ∈ Metric.closedBall c R,
      AnalyticAt ℂ (fun z => Complex.log
        (((R:ℂ)^2 - conj (u - c) * (z - c)) / (R:ℂ))) x := by
    intro x hx
    refine AnalyticAt.clog
      (f := fun z => ((R:ℂ)^2 - conj (u - c) * (z - c)) / (R:ℂ)) ?_ ?_
    · apply AnalyticAt.div_const
      apply AnalyticAt.sub analyticAt_const
      apply AnalyticAt.mul analyticAt_const
      exact analyticAt_id.sub analyticAt_const
    · exact Or.inl (hRe x hx)
  -- The log-norm of the affine function is harmonic on the closed disc.
  have hHarm : InnerProductSpace.HarmonicOnNhd
      (fun x => Real.log ‖((R:ℂ)^2 - conj (u - c) * (x - c)) / (R:ℂ)‖)
      (Metric.closedBall c R) := by
    intro x hx
    have hHeq : (fun x => Real.log ‖((R:ℂ)^2 - conj (u - c) * (x - c)) / (R:ℂ)‖)
        = fun z => (Complex.log
          (((R:ℂ)^2 - conj (u - c) * (z - c)) / (R:ℂ))).re := by
      funext z
      exact (Complex.log_re _).symm
    rw [hHeq]
    exact (hlogA x hx).harmonicAt_re
  have hmain := InnerProductSpace.HarmonicOnNhd.circleAverage_re_herglotzRieszKernel_smul
    hHarm hw
  -- On the sphere, the affine log-norm agrees with `log ‖· − u‖`.
  have hEqOn : Set.EqOn
      ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun x => Real.log ‖((R:ℂ)^2 - conj (u - c) * (x - c)) / (R:ℂ)‖))
      ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖z - u‖))
      (Metric.sphere c R) := by
    intro ζ hζ
    have hζnorm : ‖ζ - c‖ = R := by
      rw [Metric.mem_sphere, dist_eq_norm] at hζ
      exact hζ
    have hfactor : (R:ℂ)^2 - conj (u - c) * (ζ - c) = (ζ - c) * conj (ζ - u) := by
      have hR2 : (R:ℂ)^2 = (ζ - c) * conj (ζ - c) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζnorm, Complex.ofReal_pow]
      rw [hR2]
      have hconj : conj (ζ - u) = conj (ζ - c) - conj (u - c) := by
        simp only [map_sub]
        ring
      rw [hconj]
      ring
    have hnorm : ‖((R:ℂ)^2 - conj (u - c) * (ζ - c)) / (R:ℂ)‖ = ‖ζ - u‖ := by
      rw [hfactor, norm_div, norm_mul, Complex.norm_conj, hζnorm,
        Complex.norm_real, Real.norm_of_nonneg hR.le,
        mul_div_cancel_left₀ _ (ne_of_gt hR)]
    show (Complex.re ∘ herglotzRieszKernel c w) ζ •
        Real.log ‖((R:ℂ)^2 - conj (u - c) * (ζ - c)) / (R:ℂ)‖
      = (Complex.re ∘ herglotzRieszKernel c w) ζ • Real.log ‖ζ - u‖
    rw [hnorm]
  have hEqOn' : Set.EqOn
      ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun x => Real.log ‖((R:ℂ)^2 - conj (u - c) * (x - c)) / (R:ℂ)‖))
      ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖z - u‖))
      (Metric.sphere c |R|) := by
    rwa [abs_of_pos hR]
  rw [Real.circleAverage_congr_sphere hEqOn'] at hmain
  exact hmain

/-- Per-factor Poisson identity, boundary zero (B1, step 4c): when
`‖u − c‖ = R`, the Poisson integral of `log ‖· − u‖` is `log ‖w − u‖`
(Mathlib's `circleAverage_re_herglotzRieszKernel_mul_log`), and the
right-hand side agrees with it since `R² − conj (u−c)(w−c)` is
`conj (u−c)(u−w)` of norm `R‖w − u‖`. -/
lemma circleAverage_log_sub_of_boundary {R : ℝ} (hR : 0 < R) {c u w : ℂ}
    (hu : ‖u - c‖ = R) (hw : w ∈ Metric.ball c R) :
    Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖z - u‖)) c R
      = Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
  have huS : u ∈ Metric.sphere c R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    exact hu
  have h1 := circleAverage_re_herglotzRieszKernel_mul_log huS hw
  have h2 : Real.log ‖w - u‖
      = Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
    congr 1
    have hcc : conj (u - c) * (u - c) = (R:ℂ)^2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu,
        Complex.ofReal_pow]
    have hfactor : (R:ℂ)^2 - conj (u - c) * (w - c) = conj (u - c) * (u - w) := by
      rw [← hcc]
      ring
    rw [hfactor, norm_div, norm_mul, Complex.norm_conj, hu, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ (ne_of_gt hR), norm_sub_rev]
  rw [← h2]
  exact h1

/-- Per-factor Poisson identity (B1, step 4c), either case. -/
lemma circleAverage_log_sub {R : ℝ} (hR : 0 < R) {c u w : ℂ}
    (hu : ‖u - c‖ ≤ R) (hw : w ∈ Metric.ball c R) :
    Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖z - u‖)) c R
      = Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
  rcases lt_or_eq_of_le hu with h | h
  · exact circleAverage_log_sub_of_interior hR h hw
  · exact circleAverage_log_sub_of_boundary hR h hw

/-- The real part of the Herglotz–Riesz kernel, composed with the circle
parametrization, is continuous (B1, step 4d helper). -/
lemma continuous_re_herglotzRieszKernel_circleMap {R : ℝ} {c w : ℂ}
    (hw : w ∈ Metric.ball c R) :
    Continuous (fun θ : ℝ =>
      (Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ)) := by
  have hw' : ‖w - c‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hw'
  have hζ : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hden : ∀ θ : ℝ, (circleMap c R θ - c) - (w - c) ≠ 0 := by
    intro θ h0
    have h2 : ‖w - c‖ = R := by
      have h3 : circleMap c R θ - c = w - c := sub_eq_zero.mp h0
      rw [← h3, hζ θ]
    linarith
  have hK_cont : Continuous (fun θ : ℝ => herglotzRieszKernel c w (circleMap c R θ)) := by
    show Continuous (fun θ : ℝ =>
      ((circleMap c R θ - c) + (w - c)) / ((circleMap c R θ - c) - (w - c)))
    apply Continuous.div
    · exact ((continuous_circleMap c R).sub continuous_const).add continuous_const
    · exact ((continuous_circleMap c R).sub continuous_const).sub continuous_const
    · exact hden
  exact Complex.continuous_re.comp hK_cont

/-- Integrability of the real Poisson integrand (B1, step 4d helper): the
(bounded, continuous) real Herglotz–Riesz kernel times any
circle-integrable factor is circle-integrable. -/
lemma circleIntegrable_re_kernel_mul {R : ℝ} (hR : 0 < R) {c w : ℂ}
    (hw : w ∈ Metric.ball c R) {F : ℂ → ℝ}
    (hF : CircleIntegrable F c R) :
    CircleIntegrable (fun z => (Complex.re ∘ herglotzRieszKernel c w) z * F z) c R := by
  show IntervalIntegrable (fun θ => (Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ) *
      F (circleMap c R θ)) MeasureTheory.volume 0 (2 * Real.pi)
  have hw' : ‖w - c‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hFint : IntervalIntegrable (fun θ => F (circleMap c R θ)) MeasureTheory.volume 0 (2 * Real.pi) := hF
  have hζ : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hden : ∀ θ : ℝ, (circleMap c R θ - c) - (w - c) ≠ 0 := by
    intro θ h0
    have h2 : ‖w - c‖ = R := by
      have h3 : circleMap c R θ - c = w - c := sub_eq_zero.mp h0
      rw [← h3, hζ θ]
    linarith
  have hKcont := continuous_re_herglotzRieszKernel_circleMap hw
  have hKbdd : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ‖(Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ)‖
        ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
    filter_upwards with θ
    calc ‖(Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ)‖
        = |(herglotzRieszKernel c w (circleMap c R θ)).re| := by
          rw [Function.comp_apply, Real.norm_eq_abs]
      _ ≤ ‖herglotzRieszKernel c w (circleMap c R θ)‖ := Complex.abs_re_le_norm _
      _ ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
          show ‖((circleMap c R θ - c) + (w - c)) / ((circleMap c R θ - c) - (w - c))‖
            ≤ (R + ‖w - c‖) / (R - ‖w - c‖)
          rw [norm_div]
          have hnum : ‖(circleMap c R θ - c) + (w - c)‖ ≤ R + ‖w - c‖ := by
            calc ‖(circleMap c R θ - c) + (w - c)‖
                ≤ ‖circleMap c R θ - c‖ + ‖w - c‖ := norm_add_le _ _
              _ = R + ‖w - c‖ := by rw [hζ θ]
          have hden' : R - ‖w - c‖ ≤ ‖(circleMap c R θ - c) - (w - c)‖ := by
            have h1 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
            rw [hζ θ] at h1
            exact h1
          have hpos : (0:ℝ) < ‖(circleMap c R θ - c) - (w - c)‖ := by
            rw [norm_pos_iff]; exact hden θ
          exact div_le_div₀ (by positivity) hnum (by linarith) hden'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2π]
  show MeasureTheory.Integrable (fun θ => (Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ) *
      F (circleMap c R θ)) (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))
  exact MeasureTheory.Integrable.bdd_mul
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hFint)
    hKcont.aestronglyMeasurable hKbdd

/-- Circle integrability is closed under finite sums (B1, step 4d helper). -/
lemma circleIntegrable_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {F : ι → ℂ → ℝ} {c : ℂ} {R : ℝ} (h : ∀ i ∈ s, CircleIntegrable (F i) c R) :
    CircleIntegrable (∑ i ∈ s, F i) c R := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    show IntervalIntegrable (fun θ => (0 : ℂ → ℝ) (circleMap c R θ)) MeasureTheory.volume 0 (2 * Real.pi)
    exact intervalIntegrable_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Evaluating the divisor product function at a point (B1, step 4b helper):
the finprod of functions, evaluated at `z`, is the finprod of the values. -/
lemma finprod_fun_apply {D : ℂ → ℤ} (hfin : D.support.Finite) (z : ℂ) :
    (∏ᶠ u, (· - u) ^ D u) z = ∏ᶠ u, (z - u) ^ D u := by
  have hFeq : (∏ᶠ u, (· - u) ^ D u) = ∏ u ∈ hfin.toFinset, (· - u) ^ D u := by
    apply finprod_eq_prod_of_mulSupport_subset
    rw [Function.FactorizedRational.mulSupport]
    exact fun u hu => hfin.mem_toFinset.mpr hu
  have hsupp : Function.mulSupport (fun u => (z - u) ^ D u) ⊆ ↑hfin.toFinset := by
    intro u hu
    rw [Function.mem_mulSupport] at hu
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    by_contra h0
    apply hu
    rw [h0]
    simp
  rw [hFeq, Finset.prod_apply, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  rfl

/-- Poisson–Jensen value formula (B1, step 4): for `w` in the open disc
with `f w ≠ 0`, `log ‖f w‖` is the Poisson integral of `log ‖f‖` plus the
finite Blaschke sum over the divisor. -/
lemma poissonJensen_value {R : ℝ} (hR : 0 < R) {c : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hfc : f c ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball c R) (hfw : f w ≠ 0) :
    Real.log ‖f w‖ = (poissonIntegralHol f c R w).re
      + ∑ᶠ u, ((MeromorphicOn.divisor f (Metric.closedBall c R)) u : ℝ)
          * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖ := by
  set CB := Metric.closedBall c R with hCB
  set D := MeromorphicOn.divisor f CB with hD
  have hmero : MeromorphicOn f CB := hf.meromorphicOn
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  set S := hfin.toFinset with hS
  have htop : ∀ u : CB, meromorphicOrderAt f (u : ℂ) ≠ ⊤ := by
    intro ⟨u, hu⟩
    exact meromorphicOrderAt_ne_top_of_analyticOnNhd hR hf hfc hu
  obtain ⟨g, hg, hg0, heq, hfac⟩ := exists_factorization hR hf hfc
  -- Support points lie in the closed disc.
  have huCB_of_mem : ∀ u ∈ S, u ∈ CB := by
    intro u hu
    by_contra hnot
    have hDu0 : D u = 0 := by
      rw [hD, MeromorphicOn.divisor_def]
      simp [hnot]
    exact (Function.mem_support.mp (hfin.mem_toFinset.mp hu)) hDu0
  -- A support point is never `w` (it is a zero of `f`, and `f w ≠ 0`).
  have hwu : ∀ u ∈ S, w ≠ u := by
    intro u hu hwu_eq
    have hDu : D u ≠ 0 := Function.mem_support.mp (hfin.mem_toFinset.mp hu)
    have hfu : f u = 0 := by
      by_contra hne
      have hord : analyticOrderAt f u = 0 :=
        (AnalyticAt.analyticOrderAt_eq_zero (hf u (huCB_of_mem u hu))).mpr hne
      have hD0 : D u = 0 := by
        have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hf (huCB_of_mem u hu)
        rw [hord] at h
        simpa using h
      exact hDu hD0
    have hfw0 : f w = 0 := by
      rw [hwu_eq]
      exact hfu
    exact hfw hfw0
  -- The log of `f` agrees, codiscretely on the sphere, with the divisor
  -- sum plus the log of the zero-free factor `g`.
  have heqlog := MeromorphicOn.extract_zeros_poles_log (fun ⟨u, hu⟩ => hg0 u hu) heq
  have heqlog_sph : (fun x => Real.log ‖f x‖) =ᶠ[Filter.codiscreteWithin (Metric.sphere c |R|)]
      ((∑ᶠ u, fun x => (D u : ℝ) * Real.log ‖x - u‖)
        + fun x => Real.log ‖g x‖) := by
    rw [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE]
    intro x hx
    have hxCB : x ∈ CB := by
      have h := Metric.sphere_subset_closedBall hx
      rwa [abs_of_pos hR] at h
    filter_upwards
      [(eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heqlog) x hxCB]
      with y hy hyS
    exact hy (by
      have h := Metric.sphere_subset_closedBall hyS
      rwa [abs_of_pos hR] at h)
  have havg0 : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) •
        (fun z => Real.log ‖f z‖)) c R
      = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c w) •
        ((∑ᶠ u, fun x => (D u : ℝ) * Real.log ‖x - u‖)
          + fun x => Real.log ‖g x‖)) c R := by
    apply Real.circleAverage_congr_codiscreteWithin _ (ne_of_gt hR)
    exact Filter.EventuallyEq.smul
      (Filter.EventuallyEq.refl _ (Complex.re ∘ herglotzRieszKernel c w)) heqlog_sph
  -- Replace the finsum by the Finset sum over the support.
  have hsum : (∑ᶠ u, fun x => (D u : ℝ) * Real.log ‖x - u‖)
      = ∑ u ∈ S, fun x => (D u : ℝ) * Real.log ‖x - u‖ := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    by_contra h0
    apply hu
    funext x
    simp [h0]
  rw [hsum] at havg0
  -- Integrability of the pieces.
  have hIntC : ∀ u ∈ S, CircleIntegrable (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
      ((D u : ℝ) * Real.log ‖z - u‖)) c R := by
    intro u hu
    have h0 := circleIntegrable_re_kernel_mul hR hw
      (F := fun z => Real.log ‖z - u‖)
      ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm)
    have hfun : (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
        ((D u : ℝ) * Real.log ‖z - u‖))
        = fun z => (D u : ℝ) * ((Complex.re ∘ herglotzRieszKernel c w) z *
          Real.log ‖z - u‖) := by
      funext z; ring
    rw [hfun]
    show IntervalIntegrable (fun θ => (D u : ℝ) *
        ((Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ) *
          Real.log ‖circleMap c R θ - u‖)) MeasureTheory.volume 0 (2 * Real.pi)
    exact (show IntervalIntegrable (fun θ => (Complex.re ∘ herglotzRieszKernel c w) (circleMap c R θ) *
        Real.log ‖circleMap c R θ - u‖) MeasureTheory.volume 0 (2 * Real.pi) from h0).const_mul _
  have hIntB : CircleIntegrable (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
      Real.log ‖g z‖) c R :=
    circleIntegrable_re_kernel_mul hR hw
      ((hg.mono (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm)
  have hIntA : CircleIntegrable (fun z => ∑ u ∈ S, (Complex.re ∘ herglotzRieszKernel c w) z *
      ((D u : ℝ) * Real.log ‖z - u‖)) c R := by
    have hfun : (fun z => ∑ u ∈ S, (Complex.re ∘ herglotzRieszKernel c w) z *
        ((D u : ℝ) * Real.log ‖z - u‖))
        = ∑ u ∈ S, (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
          ((D u : ℝ) * Real.log ‖z - u‖)) := by
      funext z
      exact (Finset.sum_apply z S (fun u => fun z =>
        (Complex.re ∘ herglotzRieszKernel c w) z *
          ((D u : ℝ) * Real.log ‖z - u‖))).symm
    rw [hfun]
    exact circleIntegrable_finset_sum (fun u hu => hIntC u hu)
  -- Distribute the kernel over the sum and the `g` term.
  have hlam : (Complex.re ∘ herglotzRieszKernel c w) •
        ((∑ u ∈ S, fun x => (D u : ℝ) * Real.log ‖x - u‖)
          + fun x => Real.log ‖g x‖)
      = fun z => (∑ u ∈ S, (Complex.re ∘ herglotzRieszKernel c w) z *
            ((D u : ℝ) * Real.log ‖z - u‖))
          + (Complex.re ∘ herglotzRieszKernel c w) z * Real.log ‖g z‖ := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum, mul_add, Pi.mul_apply]
  rw [hlam] at havg0
  rw [Real.circleAverage_fun_add hIntA hIntB, Real.circleAverage_fun_sum hIntC] at havg0
  -- Per-factor Poisson identity, with the `(D u)` factor pulled out.
  have hper : ∀ u ∈ S, Real.circleAverage
        (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
          ((D u : ℝ) * Real.log ‖z - u‖)) c R
      = (D u : ℝ) * Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
    intro u hu
    have hu_le : ‖u - c‖ ≤ R := dist_eq_norm u c ▸
      Metric.mem_closedBall.mp (huCB_of_mem u hu)
    have hfun : (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
          ((D u : ℝ) * Real.log ‖z - u‖))
        = fun z => (D u : ℝ) • (((Complex.re ∘ herglotzRieszKernel c w) •
          (fun x => Real.log ‖x - u‖)) z) := by
      funext z
      show (Complex.re ∘ herglotzRieszKernel c w) z * ((D u : ℝ) * Real.log ‖z - u‖)
        = (D u : ℝ) * ((Complex.re ∘ herglotzRieszKernel c w) z * Real.log ‖z - u‖)
      ring
    rw [hfun, Real.circleAverage_fun_smul, circleAverage_log_sub hR hu_le hw]
    rfl
  have hsumper : (∑ u ∈ S, Real.circleAverage
        (fun z => (Complex.re ∘ herglotzRieszKernel c w) z *
          ((D u : ℝ) * Real.log ‖z - u‖)) c R)
      = ∑ u ∈ S, (D u : ℝ) * Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ :=
    Finset.sum_congr rfl (fun u hu => hper u hu)
  rw [hsumper] at havg0
  -- The `g` term is the Poisson integral of a harmonic function.
  have hHarm_g : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖)
      (Metric.closedBall c R) := by
    intro x hx
    exact (hg x hx).harmonicAt_log_norm (hg0 x hx)
  have havg_g : Real.circleAverage
        (fun z => (Complex.re ∘ herglotzRieszKernel c w) z * Real.log ‖g z‖) c R
      = Real.log ‖g w‖ :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_re_herglotzRieszKernel_smul
      hHarm_g hw
  rw [havg_g] at havg0
  -- The log of the factorization at `w`.
  have hsupp : Function.mulSupport (fun u => (w - u) ^ D u) ⊆ ↑S := by
    intro u hu
    rw [Function.mem_mulSupport] at hu
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    by_contra h0
    apply hu
    rw [h0]
    simp
  have hprod_ne : (∏ᶠ u, (w - u) ^ D u) ≠ 0 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_ne_zero_iff]
    intro u hu
    exact zpow_ne_zero _ (sub_ne_zero.mpr (hwu u hu))
  have hlogf : Real.log ‖f w‖
      = (∑ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖) + Real.log ‖g w‖ := by
    have hfacw := hfac w hw
    have h1 : ((∏ᶠ u, (· - u) ^ D u) • g) w = (∏ᶠ u, (w - u) ^ D u) * g w := by
      have hsmul : ((∏ᶠ u, (· - u) ^ D u) • g) w
          = (∏ᶠ u, (· - u) ^ D u) w * g w := rfl
      rw [hsmul, finprod_fun_apply hfin w]
    rw [hfacw, h1, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hprod_ne)
      (norm_ne_zero_iff.mpr (hg0 w (Metric.ball_subset_closedBall hw)))]
    congr 1
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, norm_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [norm_zpow, Real.log_zpow]
    · intro u hu
      rw [norm_zpow]
      exact zpow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hwu u hu)))
  -- Per-factor Blaschke identity.
  have hC : ∀ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖
      = (D u : ℝ) * Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖
        + (D u : ℝ) * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖ := by
    intro u hu
    have hden : (R:ℂ)^2 - conj (u - c) * (w - c) ≠ 0 := by
      intro h0
      have hwc : ‖w - c‖ < R := dist_eq_norm w c ▸ Metric.mem_ball.mp hw
      have hu_le : ‖u - c‖ ≤ R := dist_eq_norm u c ▸
        Metric.mem_closedBall.mp (huCB_of_mem u hu)
      have hlt : ‖conj (u - c) * (w - c)‖ < R^2 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖u - c‖ * ‖w - c‖ ≤ R * ‖w - c‖ :=
              mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
          _ < R * R := mul_lt_mul_of_pos_left hwc hR
          _ = R^2 := by ring
      have heq : conj (u - c) * (w - c) = (R:ℂ)^2 := by
        rw [sub_eq_zero] at h0
        exact h0.symm
      have hnorm : ‖conj (u - c) * (w - c)‖ = R^2 := by
        rw [heq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      linarith [hlt, hnorm]
    have h1 : Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖
        = Real.log ‖w - u‖ - Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖ := by
      have hRne : (R:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR
      have hwu' : w - u ≠ 0 := sub_ne_zero.mpr (hwu u hu)
      have hRn : ‖(R:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hRne
      have hwn : ‖w - u‖ ≠ 0 := norm_ne_zero_iff.mpr hwu'
      have hden' : ‖(R:ℂ)^2 - conj (u - c) * (w - c)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hden
      simp only [norm_div, norm_mul]
      rw [Real.log_div (mul_ne_zero hRn hwn) hden', Real.log_mul hRn hwn,
        Real.log_div hden' hRn, Complex.norm_real, Real.norm_of_nonneg hR.le]
      ring
    rw [h1]
    ring
  have hCsum : (∑ u ∈ S, (D u : ℝ) * Real.log ‖w - u‖)
      = (∑ u ∈ S, (D u : ℝ) * Real.log ‖(R^2 - conj (u - c) * (w - c)) / R‖)
        + ∑ u ∈ S, (D u : ℝ) * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u hu => hC u hu)
  have htarget_sum : (∑ᶠ u, (D u : ℝ) * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖)
      = ∑ u ∈ S, (D u : ℝ) * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖ := by
    apply finsum_eq_sum_of_support_subset
    intro u hu
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    by_contra h0
    apply hu
    show (D u : ℝ) * Real.log ‖R * (w - u) / (R^2 - conj (u - c) * (w - c))‖ = 0
    rw [h0]
    simp
  have hre := re_poissonIntegralHol hR hf hw
  rw [htarget_sum, hlogf, hre, havg0, hCsum]
  ring

/-- Fréchet derivative of the log-norm (B1, step 5 helper): if `φ` is
complex-differentiable at `z` with `φ z ≠ 0`, then `w ↦ Real.log ‖φ w‖`
is real-differentiable at `z` with derivative `h ↦ Re ((φ' / φ z) * h)`.
The proof goes through `φ w * conj (φ w)`, whose real part is `‖φ w‖²`. -/
lemma hasFDerivAt_log_norm {φ : ℂ → ℂ} {φ' : ℂ} {z : ℂ}
    (hφ : HasDerivAt φ φ' z) (hφz : φ z ≠ 0) :
    HasFDerivAt (fun w => Real.log ‖φ w‖)
      (Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ (φ' / φ z)).restrictScalars ℝ)) z := by
  set Lm : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℂ ℂ φ').restrictScalars ℝ) with hLm
  set Lc : ℂ →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp Lm with hLc
  set Lψ : ℂ →L[ℝ] ℂ := φ z • Lc + conj (φ z) • Lm with hLψ
  -- Step 1: the real Fréchet derivative of `φ`.
  have hφR : HasFDerivAt φ Lm z := by
    have h := hφ.hasFDerivAt
    have hEq : ContinuousLinearMap.toSpanSingleton ℂ φ'
        = ContinuousLinearMap.mul ℂ ℂ φ' := by
      apply ContinuousLinearMap.ext
      intro x
      show x * φ' = φ' * x
      exact mul_comm _ _
    rw [hEq] at h
    exact HasFDerivAt.restrictScalars ℝ h
  -- Step 2: the real Fréchet derivative of `conj ∘ φ`.
  have hconjR : HasFDerivAt (fun w => conj (φ w)) Lc z := by
    apply HasFDerivAt.comp z _ hφR
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  -- Step 3: the product `ψ w = φ w * conj (φ w)`.
  have hψ : HasFDerivAt (fun w => φ w * conj (φ w)) Lψ z := hφR.mul hconjR
  -- Step 4: take real parts.
  have hψre : HasFDerivAt (fun w => (φ w * conj (φ w)).re) (Complex.reCLM.comp Lψ) z :=
    HasFDerivAt.comp z Complex.reCLM.hasFDerivAt hψ
  -- Step 5: the real logarithm.
  have hψre_ne : (φ z * conj (φ z)).re ≠ 0 := by
    have h1 : (φ z * conj (φ z)).re = ‖φ z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hφz)
  have hlogψ : HasFDerivAt (fun w => Real.log ((φ w * conj (φ w)).re))
      ((‖φ z‖ ^ 2)⁻¹ • (Complex.reCLM.comp Lψ)) z := by
    have h := hψre.log hψre_ne
    have h1 : (φ z * conj (φ z)).re = ‖φ z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1] at h
    exact h
  -- Step 6: `log ‖φ w‖ = (1/2) * log ((ψ w).re)`.
  have hlog_eq : (fun w => Real.log ‖φ w‖)
      = fun w => (1/2 : ℝ) * Real.log ((φ w * conj (φ w)).re) := by
    funext w
    have h1 : (φ w * conj (φ w)).re = ‖φ w‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, Real.log_pow]
    ring
  have hfinal : HasFDerivAt (fun w => Real.log ‖φ w‖)
      ((1/2 : ℝ) • ((‖φ z‖ ^ 2)⁻¹ • (Complex.reCLM.comp Lψ))) z := by
    rw [hlog_eq]
    exact hlogψ.const_smul (1/2 : ℝ)
  -- Step 7: identify the linear map.
  have hLψre : ∀ h : ℂ, (Lψ h).re = 2 * (φ z * conj (φ' * h)).re := by
    intro h
    have hLψh : Lψ h = φ z * conj (φ' * h) + conj (φ z) * (φ' * h) := rfl
    rw [hLψh, Complex.add_re]
    have hconjre : (conj (φ z) * (φ' * h)).re = (φ z * conj (φ' * h)).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [hconjre]
    ring
  have hmap : (1/2 : ℝ) • ((‖φ z‖ ^ 2)⁻¹ • (Complex.reCLM.comp Lψ))
      = Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ (φ' / φ z)).restrictScalars ℝ) := by
    ext h
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    show (1/2 : ℝ) * ((‖φ z‖ ^ 2)⁻¹ * (Lψ h).re) = ((φ' / φ z) * h).re
    rw [hLψre h]
    have hRHS : ((φ' / φ z) * h).re = (φ z * conj (φ' * h)).re / ‖φ z‖ ^ 2 := by
      rw [div_mul_eq_mul_div, Complex.div_re, Complex.normSq_eq_norm_sq,
        Complex.mul_re (φ z) (conj (φ' * h)), Complex.conj_re (φ' * h),
        Complex.conj_im (φ' * h)]
      ring
    rw [hRHS, div_eq_mul_inv]
    ring
  rw [hmap] at hfinal
  exact hfinal
/-- Real Fréchet derivative of the real part (B1, step 5 helper): if `φ` is
complex-differentiable at `z`, then `w ↦ (φ w).re` is real-differentiable at
`z` with derivative `h ↦ Re (φ' * h)`. -/
lemma hasFDerivAt_re_of_hasDerivAt {φ : ℂ → ℂ} {φ' : ℂ} {z : ℂ}
    (hφ : HasDerivAt φ φ' z) :
    HasFDerivAt (fun w => (φ w).re)
      (Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ φ').restrictScalars ℝ)) z := by
  have h := hφ.hasFDerivAt
  have hEq : ContinuousLinearMap.toSpanSingleton ℂ φ'
      = ContinuousLinearMap.mul ℂ ℂ φ' := by
    apply ContinuousLinearMap.ext
    intro x
    show x * φ' = φ' * x
    exact mul_comm _ _
  rw [hEq] at h
  have hR := HasFDerivAt.restrictScalars ℝ h
  exact HasFDerivAt.comp z Complex.reCLM.hasFDerivAt hR

/-- Fréchet derivative of a finite sum (B1, assembly helper). -/
lemma hasFDerivAt_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {F : ι → ℂ → ℝ} {F' : ι → ℂ →L[ℝ] ℝ} {z : ℂ}
    (hF : ∀ i ∈ s, HasFDerivAt (F i) (F' i) z) :
    HasFDerivAt (∑ i ∈ s, F i) (∑ i ∈ s, F' i) z := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasFDerivAt_const (0 : ℝ) z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

/-- A finite sum of continuous linear maps, applied to a vector (B1, assembly
helper). -/
lemma ContinuousLinearMap.finset_sum_apply {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {L : ι → ℂ →L[ℝ] ℝ} (h : ℂ) :
    (∑ i ∈ s, L i) h = ∑ i ∈ s, (L i) h := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Real part of a finite sum of complex numbers (B1, assembly helper). -/
lemma Complex.re_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℂ} :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

/-- Imaginary part of a finite sum of complex numbers (B1, assembly helper). -/
lemma Complex.im_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℂ} :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

/-- Integrability of the differentiated Poisson integrand (B1, assembly
helper): `log |f|` times the kernel `2·(circleMap − c)/(circleMap − z)²`
is integrable on `[0, 2π]`, since the kernel is continuous hence bounded
on the circle (the denominator stays away from `0` as `‖z − c‖ < R`). -/
lemma derivPoissonIntegrand_integrable {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    {z : ℂ} (hz : z ∈ Metric.ball c R) :
    IntervalIntegrable (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
      * (2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2)) MeasureTheory.volume 0 (2 * Real.pi) := by
  have hz' : ‖z - c‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmero : MeromorphicOn f (Metric.sphere c |R|) := by
    rw [abs_of_pos hR]
    exact (hf.mono Metric.sphere_subset_closedBall).meromorphicOn
  have hlog_int : IntervalIntegrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
      MeasureTheory.volume 0 (2 * Real.pi) := hmero.circleIntegrable_log_norm
  have hζ : ∀ θ : ℝ, ‖circleMap c R θ - c‖ = R := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
  have hden : ∀ θ : ℝ, circleMap c R θ - z ≠ 0 := by
    intro θ h0
    have h2 : ‖z - c‖ = R := by
      have h3 : circleMap c R θ - c = z - c := by
        have h4 : circleMap c R θ = z := sub_eq_zero.mp h0
        rw [h4]
      rw [← h3, hζ θ]
    linarith
  have hK_cont : Continuous (fun θ : ℝ =>
      2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2) := by
    apply Continuous.div
    · exact ((continuous_circleMap c R).sub continuous_const).const_mul 2
    · exact ((continuous_circleMap c R).sub continuous_const).pow 2
    · intro θ
      exact pow_ne_zero 2 (hden θ)
  have hKmeas : MeasureTheory.AEStronglyMeasurable
      (fun θ => 2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hK_cont.aestronglyMeasurable
  have hKbdd : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ‖2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2‖
        ≤ 2 * R / (R - ‖z - c‖) ^ 2 := by
    filter_upwards with θ
    rw [norm_div, norm_pow]
    have hnum : ‖2 * (circleMap c R θ - c)‖ = 2 * R := by
      rw [norm_mul, hζ θ]
      norm_num
    have hden' : (R - ‖z - c‖) ^ 2 ≤ ‖circleMap c R θ - z‖ ^ 2 := by
      have hle : R - ‖z - c‖ ≤ ‖circleMap c R θ - z‖ := by
        have h1 := norm_sub_norm_le (circleMap c R θ - c) (z - c)
        rw [hζ θ] at h1
        have h2 : (circleMap c R θ - c) - (z - c) = circleMap c R θ - z := by ring
        rw [h2] at h1
        exact h1
      exact pow_le_pow_left₀ (sub_nonneg.mpr hz'.le) hle 2
    exact div_le_div₀ (by positivity) (by rw [hnum])
      (pow_pos (sub_pos.mpr hz') 2) hden'
  have hlogIoc : MeasureTheory.Integrable (fun θ => Real.log ‖f (circleMap c R θ)‖)
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hlog_int
  have hprod : MeasureTheory.Integrable
      (fun θ => (2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2)
        * (Real.log ‖f (circleMap c R θ)‖ : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    apply MeasureTheory.Integrable.bdd_mul _ hKmeas hKbdd
    exact hlogIoc.ofReal
  have hprod' : MeasureTheory.Integrable
      (fun θ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * (2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    apply hprod.congr
    filter_upwards with θ
    exact mul_comm _ _
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hprod'

/-- (B1) Differentiated Poisson–Jensen formula (PROVED Dec 9, 2026, as
`differentiatedPoissonJensen_proof` below — exit 0, standard axioms only).
For `f` analytic on the closed disc of radius `R` about `c`, `f c ≠ 0`,
and `z` strictly inside the disc with `f z ≠ 0`, the logarithmic
derivative at `z` is the circle integral of `log|f|` against the
differentiated Poisson kernel plus the zero sum. The kernel is `2 ∂/∂z`
of the Poisson kernel `P(z,θ) = (R²-|z-c|²)/|R e^{iθ}-(z-c)|²`, namely
`2(R² - conj(z-c)·R·e^{iθ}) / ((R·e^{iθ}-(z-c))²·(R·e^{-iθ}-conj(z-c)))`;
the zero sum is over the divisor (with multiplicity), each zero `u`
contributing `1/(z-u) + conj(u-c)/(R²-conj(u-c)(z-c))`.
Note on the statement's parenthesization: the `+ ∑ᶠ` binds INSIDE the
circle integral (the `∫ θ, ... + ∑ᶠ` notation), so the def reads
`(1/2π) ∫ θ, (log|f| · kernel(θ) + ∑ᶠ u, (divisor) u · β_u)`. The sum is
constant in `θ`, so its integral over `[0, 2π]` divided by `2π` is the
sum itself, and the def is the usual differentiated Poisson–Jensen
formula (see `research/E-TRACE.md` §13). -/
def differentiatedPoissonJensen : Prop :=
  ∀ {R : ℝ} {c : ℂ} {f : ℂ → ℂ}, 0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall c R) → f c ≠ 0 →
    ∀ z : ℂ, z ∈ Metric.ball c R → f z ≠ 0 →
      deriv f z / f z
        = (1 / (2 * Real.pi) : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖f (c + R * Complex.exp (θ * Complex.I))‖ : ℂ)
              * (2 * (R ^ 2 - conj (z - c) * R * Complex.exp (θ * Complex.I))
                / ((R * Complex.exp (θ * Complex.I) - (z - c)) ^ 2
                  * (R * Complex.exp (-θ * Complex.I) - conj (z - c))))
          + ∑ᶠ u, ((MeromorphicOn.divisor f (Metric.closedBall c R)) u : ℂ)
              * (1 / (z - u) + conj (u - c) / (R ^ 2 - conj (u - c) * (z - c)))

/-- The differentiated Poisson–Jensen formula (B1): the logarithmic derivative
of an analytic function on a disc equals the differentiated Poisson integral
of `log |f|` on the circle plus the sum over the divisor of the differentiated
Blaschke terms. This proves the `differentiatedPoissonJensen` def. -/
theorem differentiatedPoissonJensen_proof : differentiatedPoissonJensen := by
  intro R c f hR hf hfc z hz hfz
  set CB := Metric.closedBall c R with hCB
  set D := MeromorphicOn.divisor f CB with hD
  have hmero : MeromorphicOn f CB := hf.meromorphicOn
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  set S := hfin.toFinset with hS
  set B : ℂ → ℂ → ℂ := fun u w =>
    (R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - conj (u - c) * (w - c)) with hB
  have hzCB : z ∈ CB := Metric.ball_subset_closedBall hz
  have hcont_f : ContinuousAt f z := (hf z hzCB).continuousAt
  have hne : ∀ᶠ w in 𝓝 z, f w ≠ 0 := hcont_f.eventually_ne hfz
  have hball : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball c R := Metric.isOpen_ball.mem_nhds hz
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR
  -- Support points lie in the closed disc.
  have huCB_of_mem : ∀ u ∈ S, u ∈ CB := by
    intro u hu
    by_contra hnot
    have hDu0 : D u = 0 := by
      rw [hD, MeromorphicOn.divisor_def]
      simp [hnot]
    exact (Function.mem_support.mp (hfin.mem_toFinset.mp hu)) hDu0
  -- A support point is never `z` (it is a zero of `f`, and `f z ≠ 0`).
  have hwu : ∀ u ∈ S, z ≠ u := by
    intro u hu hwu_eq
    have hDu : D u ≠ 0 := Function.mem_support.mp (hfin.mem_toFinset.mp hu)
    have hfu : f u = 0 := by
      by_contra hne'
      have hord : analyticOrderAt f u = 0 :=
        (AnalyticAt.analyticOrderAt_eq_zero (hf u (huCB_of_mem u hu))).mpr hne'
      have hD0 : D u = 0 := by
        have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hf (huCB_of_mem u hu)
        rw [hord] at h
        simpa using h
      exact hDu hD0
    have hfz0 : f z = 0 := by
      rw [hwu_eq]
      exact hfu
    exact hfz hfz0
  -- The Blaschke denominator is nonzero at `z` (and near `z`).
  have hden : ∀ u ∈ S, (R : ℂ) ^ 2 - conj (u - c) * (z - c) ≠ 0 := by
    intro u hu h0
    have hwc : ‖z - c‖ < R := dist_eq_norm z c ▸ Metric.mem_ball.mp hz
    have hu_le : ‖u - c‖ ≤ R := dist_eq_norm u c ▸
      Metric.mem_closedBall.mp (huCB_of_mem u hu)
    have hlt : ‖conj (u - c) * (z - c)‖ < R ^ 2 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖u - c‖ * ‖z - c‖ ≤ R * ‖z - c‖ :=
            mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
        _ < R * R := mul_lt_mul_of_pos_left hwc hR
        _ = R ^ 2 := by ring
    have heq : conj (u - c) * (z - c) = (R : ℂ) ^ 2 := by
      rw [sub_eq_zero] at h0
      exact h0.symm
    have hnorm : ‖conj (u - c) * (z - c)‖ = R ^ 2 := by
      rw [heq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    linarith [hlt, hnorm]
  -- The derivative of each Blaschke factor at `z`.
  have hB_deriv : ∀ u ∈ S, HasDerivAt (B u)
      (((R : ℂ) * ((R : ℂ) ^ 2 - conj (u - c) * (z - c))
        - (R : ℂ) * (z - u) * (-conj (u - c)))
        / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) ^ 2) z := by
    intro u hu
    have hnum : HasDerivAt (fun w => (R : ℂ) * (w - u)) (R : ℂ) z := by
      refine (((hasDerivAt_id z).sub_const u).const_mul (R : ℂ)).congr_deriv ?_
      simp
    have hden' : HasDerivAt (fun w => (R : ℂ) ^ 2 - conj (u - c) * (w - c))
        (-conj (u - c)) z := by
      have h := (hasDerivAt_const z ((R : ℂ) ^ 2)).sub
        (((hasDerivAt_id z).sub_const c).const_mul (conj (u - c)))
      refine h.congr_deriv ?_
      simp
    have h := hnum.div hden' (hden u hu)
    exact h
  have hBu_ne : ∀ u ∈ S, B u z ≠ 0 := by
    intro u hu
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hwu u hu)
    show (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) ≠ 0
    exact div_ne_zero (mul_ne_zero hRne hzu) (hden u hu)
  -- The log-derivative of each Blaschke factor is the def's zero term.
  have hbeta : ∀ u ∈ S, deriv (B u) z / B u z
      = 1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) := by
    intro u hu
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hwu u hu)
    have hDd : (R : ℂ) ^ 2 - conj (u - c) * (z - c) ≠ 0 := hden u hu
    rw [(hB_deriv u hu).deriv]
    show (((R : ℂ) * ((R : ℂ) ^ 2 - conj (u - c) * (z - c))
        - (R : ℂ) * (z - u) * (-conj (u - c)))
        / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) ^ 2)
        / ((R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))
      = 1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))
    field_simp
    ring
  -- The Fréchet derivative of each summand `(D u) * log |B u w|`.
  have hterm : ∀ u ∈ S, HasFDerivAt (fun w => (D u : ℝ) * Real.log ‖B u w‖)
      ((D u : ℝ) • (Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℂ ℂ (deriv (B u) z / B u z)).restrictScalars ℝ))) z := by
    intro u hu
    have h1 := hasFDerivAt_log_norm (hB_deriv u hu) (hBu_ne u hu)
    rw [← (hB_deriv u hu).deriv] at h1
    exact h1.const_smul (D u : ℝ)
  -- The Fréchet derivative of `log |f|` at `z`.
  have hf_FDeriv : HasFDerivAt (fun w => Real.log ‖f w‖)
      (Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ (deriv f z / f z)).restrictScalars ℝ)) z :=
    hasFDerivAt_log_norm ((hf z hzCB).differentiableAt.hasDerivAt) hfz
  -- The Fréchet derivative of the real part of the holomorphic Poisson integral.
  have hΦF : HasFDerivAt (fun w => (poissonIntegralHol f c R w).re)
      (Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℂ ℂ (deriv (poissonIntegralHol f c R) z)).restrictScalars ℝ)) z := by
    have h := hasFDerivAt_re_of_hasDerivAt (hasDerivAt_poissonIntegralHol hR hf hz)
    rw [← (hasDerivAt_poissonIntegralHol hR hf hz).deriv] at h
    exact h
  -- The Fréchet derivative of the sum side.
  have h2 : HasFDerivAt ((fun w => (poissonIntegralHol f c R w).re)
        + (∑ u ∈ S, fun w => (D u : ℝ) * Real.log ‖B u w‖))
      ((Complex.reCLM.comp
          ((ContinuousLinearMap.mul ℂ ℂ (deriv (poissonIntegralHol f c R) z)).restrictScalars ℝ))
        + (∑ u ∈ S, (D u : ℝ) • (Complex.reCLM.comp
            ((ContinuousLinearMap.mul ℂ ℂ (deriv (B u) z / B u z)).restrictScalars ℝ)))) z :=
    hΦF.add (hasFDerivAt_finset_sum (fun u hu => hterm u hu))
  -- The value formula near `z`: `log |f|` agrees with the sum side.
  have hEq : (fun w => Real.log ‖f w‖) =ᶠ[𝓝 z]
      ((fun w => (poissonIntegralHol f c R w).re)
        + (∑ u ∈ S, fun w => (D u : ℝ) * Real.log ‖B u w‖)) := by
    filter_upwards [hne, hball] with w hwf hwb
    have hval := poissonJensen_value hR hf hfc hwb hwf
    rw [finsum_eq_sum_of_support_subset
      (fun u => (D u : ℝ) * Real.log ‖R * (w - u) / (R ^ 2 - conj (u - c) * (w - c))‖)
      (s := S)] at hval
    · rw [hval]
      congr 1
      rw [Finset.sum_apply]
    · intro u hu
      rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
      by_contra h0
      apply hu
      show (D u : ℝ) * Real.log ‖R * (w - u) / (R ^ 2 - conj (u - c) * (w - c))‖ = 0
      rw [h0]
      simp
  -- Uniqueness of the Fréchet derivative: the linear maps agree.
  have hL_eq := hf_FDeriv.unique (h2.congr_of_eventuallyEq hEq)
  -- Evaluate the linear-map identity at an arbitrary direction.
  have hL_apply : ∀ h : ℂ, (deriv f z / f z * h).re
      = (deriv (poissonIntegralHol f c R) z * h).re
        + ∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z) * h).re := by
    intro h
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L h) hL_eq
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      add_apply] at h1
    rw [ContinuousLinearMap.finset_sum_apply] at h1
    have h2' : ∀ u ∈ S, ((D u : ℝ) • (Complex.reCLM.comp
        ((ContinuousLinearMap.mul ℂ ℂ (deriv (B u) z / B u z)).restrictScalars ℝ))) h
        = (D u : ℝ) * ((deriv (B u) z / B u z) * h).re := by
      intro u _
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      rfl
    rw [Finset.sum_congr rfl h2'] at h1
    exact h1
  -- The real part: evaluate at `h = 1`.
  have hL1 : (deriv f z / f z).re
      = (deriv (poissonIntegralHol f c R) z).re
        + ∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z)).re := by
    have h := hL_apply 1
    simpa only [mul_one] using h
  -- The imaginary part: evaluate at `h = I`.
  have hL2 : (deriv f z / f z).im
      = (deriv (poissonIntegralHol f c R) z).im
        + ∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z)).im := by
    have h := hL_apply Complex.I
    rw [Complex.mul_I_re, Complex.mul_I_re] at h
    have h3 : (∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z) * Complex.I).re)
        = -∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z)).im := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [Complex.mul_I_re, mul_neg]
    rw [h3] at h
    exact neg_inj.mp (by rw [h, neg_add] : -(deriv f z / f z).im
      = -((deriv (poissonIntegralHol f c R) z).im
        + ∑ u ∈ S, (D u : ℝ) * ((deriv (B u) z / B u z)).im))
  -- The complex identity: log-derivative = Poisson derivative + divisor sum.
  have hcomplex : deriv f z / f z
      = deriv (poissonIntegralHol f c R) z
        + ∑ᶠ u, ((D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))) := by
    have hT : (∑ᶠ u, (D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))))
        = ∑ u ∈ S, (D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))) := by
      apply finsum_eq_sum_of_support_subset
      intro u hu
      rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
      by_contra h0
      apply hu
      show (↑(D u) : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))) = 0
      rw [h0]
      simp
    apply Complex.ext
    · rw [Complex.add_re, hT, Complex.re_finset_sum, hL1]
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      rw [hbeta u hu]
      have h1 : ((D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))).re
          = (D u : ℝ)
            * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))).re := by
        simp [Complex.mul_re]
      exact h1.symm
    · rw [Complex.add_im, hT, Complex.im_finset_sum, hL2]
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      rw [hbeta u hu]
      have h1 : ((D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))).im
          = (D u : ℝ)
            * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))).im := by
        simp [Complex.mul_im]
      exact h1.symm
  -- Convert the derivative of the holomorphic Poisson integral to the def's
  -- integral, via the kernel identity. Note the def's divisor sum sits
  -- INSIDE the circle integral (the `∫ θ, ... + ∑ᶠ` notation binds the
  -- `+ ∑ᶠ` into the integrand); since the sum is constant in `θ`, its
  -- integral over `[0, 2π]` divided by `2π` is the sum itself, so the
  -- def is still the usual differentiated Poisson–Jensen formula.
  rw [hcomplex]
  have hKern : ∀ θ : ℝ,
      2 * ((R : ℂ) ^ 2 - conj (z - c) * (R : ℂ) * Complex.exp (θ * Complex.I))
        / (((R : ℂ) * Complex.exp (θ * Complex.I) - (z - c)) ^ 2
          * ((R : ℂ) * Complex.exp (-θ * Complex.I) - conj (z - c)))
      = 2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2 := by
    intro θ
    have hζ : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + (R : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    have hζnorm : ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
    have hv : ‖z - c‖ < R := by
      have h := Metric.mem_ball.mp hz
      rwa [dist_eq_norm] at h
    have hconj : conj ((R : ℂ) * Complex.exp (θ * Complex.I))
        = (R : ℂ) * Complex.exp (-θ * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have h2 : circleMap c R θ - z
        = (R : ℂ) * Complex.exp (θ * Complex.I) - (z - c) := by
      rw [show circleMap c R θ - z = (circleMap c R θ - c) - (z - c) by ring, hζ]
    rw [mul_assoc (conj (z - c)) (R : ℂ) (Complex.exp (θ * Complex.I)),
      ← hconj, diffPoissonKernel_eq hR hζnorm hv, hζ, h2]
  have hK : ∀ θ : ℝ,
      (Real.log ‖f (c + (R : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((R : ℂ) ^ 2 - conj (z - c) * (R : ℂ) * Complex.exp (θ * Complex.I))
          / (((R : ℂ) * Complex.exp (θ * Complex.I) - (z - c)) ^ 2
            * ((R : ℂ) * Complex.exp (-θ * Complex.I) - conj (z - c))))
      = (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * (2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖f (c + (R : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((R : ℂ) ^ 2 - conj (z - c) * (R : ℂ) * Complex.exp (θ * Complex.I))
          / (((R : ℂ) * Complex.exp (θ * Complex.I) - (z - c)) ^ 2
            * ((R : ℂ) * Complex.exp (-θ * Complex.I) - conj (z - c))))
        + ∑ᶠ u, ((D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))))
      (fun θ : ℝ => (Real.log ‖f (circleMap c R θ)‖ : ℂ)
        * (2 * (circleMap c R θ - c) / (circleMap c R θ - z) ^ 2)
        + ∑ᶠ u, ((D u : ℂ)
          * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c)))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [(hasDerivAt_poissonIntegralHol hR hf hz).deriv,
    intervalIntegral.integral_congr hEqOn,
    intervalIntegral.integral_add
      (derivPoissonIntegrand_integrable hR hf hz) intervalIntegrable_const,
    intervalIntegral.integral_const]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [sub_zero]
  rw [show ((2 * Real.pi : ℝ) • (∑ᶠ u, ((D u : ℂ)
      * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))))))
      = ((2 * Real.pi : ℝ) : ℂ) * (∑ᶠ u, ((D u : ℂ)
        * (1 / (z - u) + conj (u - c) / ((R : ℂ) ^ 2 - conj (u - c) * (z - c))))) from rfl]
  rw [mul_add]
  congr 1
  rw [← mul_assoc]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by simp,
    div_mul_cancel₀ 1 h2π, one_mul]



/-- Sup bound for `log ‖L‖` on the small circle `|ζ - (2+it)| = 3/2`, from
the convexity bound (for `Re ζ ≤ 2`) and the Dirichlet-series bound
(for `Re ζ > 2`). The constant depends on `χ` (through `C`, `A`) but not
on `t`. -/
lemma LFunction_log_le_of_convexity {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (2 + t * Complex.I) (3 / 2)) :
    Real.log ‖DirichletCharacter.LFunction χ ζ‖
      ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  have hXpos : (0 : ℝ) < (N : ℝ) * (|t| + 2) :=
    mul_pos (by linarith) (by linarith [abs_nonneg t])
  have hCsup : (0 : ℝ) ≤ max (Real.log C) 0 + 2 * A + 1 := by
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  rw [Metric.mem_sphere, dist_eq_norm] at hζ
  have hre : |ζ.re - 2| ≤ 3 / 2 := by
    have h := Complex.abs_re_le_norm (ζ - (2 + t * Complex.I))
    rw [hζ] at h
    have h2 : (ζ - (2 + t * Complex.I)).re = ζ.re - 2 := by simp
    rwa [h2] at h
  have him : |ζ.im - t| ≤ 3 / 2 := by
    have h := Complex.abs_im_le_norm (ζ - (2 + t * Complex.I))
    rw [hζ] at h
    have h2 : (ζ - (2 + t * Complex.I)).im = ζ.im - t := by simp
    rwa [h2] at h
  have him2 : |ζ.im| ≤ |t| + 3 / 2 := by
    calc |ζ.im| = |(ζ.im - t) + t| := by rw [sub_add_cancel]
      _ ≤ |ζ.im - t| + |t| := abs_add_le _ _
      _ ≤ 3 / 2 + |t| := by linarith [him]
      _ = |t| + 3 / 2 := by ring
  have hre1 : (1 : ℝ) / 2 ≤ ζ.re := by
    have h3 := neg_abs_le (ζ.re - 2)
    linarith
  have hre2 : ζ.re ≤ 7 / 2 := by
    have h3 := le_abs_self (ζ.re - 2)
    linarith
  by_cases hle : ζ.re ≤ 2
  · have hb := hbound ζ (by linarith) hle
    have hXle : (N : ℝ) * (|ζ.im| + 2) ≤ (7 / 4) * ((N : ℝ) * (|t| + 2)) := by
      have h1 : |ζ.im| + 2 ≤ (7 / 4) * (|t| + 2) := by
        have h2 := abs_nonneg t
        linarith [him2]
      calc (N : ℝ) * (|ζ.im| + 2) ≤ (N : ℝ) * ((7 / 4) * (|t| + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (7 / 4) * ((N : ℝ) * (|t| + 2)) := by ring
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      have hCpos : (0 : ℝ) < C := by
        by_contra hc
        push Not at hc
        have hC0 : C = 0 := le_antisymm hc hC
        rw [hC0] at hb
        simp only [zero_mul, norm_le_zero_iff] at hb
        rw [hb, norm_zero] at hLpos
        exact lt_irrefl _ hLpos
      have hrpow : ((N : ℝ) * (|ζ.im| + 2)) ^ A
          ≤ ((7 / 4) * ((N : ℝ) * (|t| + 2))) ^ A :=
        Real.rpow_le_rpow (by positivity) hXle hA
      have hle2 : ‖DirichletCharacter.LFunction χ ζ‖
          ≤ C * (((7 / 4) * ((N : ℝ) * (|t| + 2))) ^ A) :=
        le_trans hb (mul_le_mul_of_nonneg_left hrpow hC)
      have hlog : Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2))) := by
        have h1 := Real.log_le_log hLpos hle2
        rw [Real.log_mul hCpos.ne'
            (Real.rpow_pos_of_pos (show (0:ℝ) < (7/4) * ((N:ℝ) * (|t| + 2)) by positivity) A).ne',
          Real.log_rpow (show (0:ℝ) < (7/4) * ((N:ℝ) * (|t| + 2)) by positivity),
          Real.log_mul (by norm_num : (7/4:ℝ) ≠ 0) hXpos.ne'] at h1
        -- h1 : log ‖L‖ ≤ log (C * ...) -- after rw, RHS is log C + A * (log (7/4) + log X)?
        exact h1
      have h74 : Real.log (7 / 4) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 / 4 by norm_num)
        linarith
      have hlogC : Real.log C
          ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2)) := by
        calc Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
          _ = max (Real.log C) 0 * 1 := by ring
          _ ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (le_max_right _ _)
      have hAterm : A * (Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
          ≤ 2 * A * Real.log ((N : ℝ) * (|t| + 2)) := by
        have hle3 : Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2))
            ≤ 2 * Real.log ((N : ℝ) * (|t| + 2)) := by linarith [h74, hlog1]
        calc A * (Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
            ≤ A * (2 * Real.log ((N : ℝ) * (|t| + 2))) :=
              mul_le_mul_of_nonneg_left hle3 hA
          _ = 2 * A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2))) := hlog
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
            have h1 : Real.log C + A * (Real.log (7 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
                ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|t| + 2)) :=
              add_le_add hlogC hAterm
            have h2 : max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|t| + 2))
                ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
              have hlogX : (0:ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by linarith
              nlinarith [hlogX]
            exact le_trans h1 h2
  · push Not at hle
    have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ ζ.re)
    have hpi : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
      have h1 : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
        have ha := Real.pi_lt_d2
        have hb2 := Real.exp_one_gt_d9
        have hc := Real.pi_pos
        nlinarith [ha, hb2, hc, sq_nonneg (Real.pi - 3)]
      calc Real.log (Real.pi ^ 2 / 6) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by positivity) h1
        _ = 1 := Real.log_exp 1
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖ ≤ Real.log (Real.pi ^ 2 / 6) :=
            Real.log_le_log hLpos hb
        _ ≤ 1 := hpi
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) :=
                  mul_le_mul (by linarith [hA, le_max_right (Real.log C) 0]) hlog1
                    (by norm_num) (by linarith [hA, le_max_right (Real.log C) 0])

/-- Jensen average for `L` on the small disc: under GRH every zero of `L`
in the closed disc `|u - (2+it)| ≤ 3/2` lies on `Re u = 1/2`, hence on
the boundary circle at the single point `1/2 + it`, where the Jensen
weight `log (R * ‖c - u‖⁻¹)` vanishes. So the circle average of
`log ‖L‖` is exactly `log ‖L(2+it)‖`. -/
lemma circleAverage_log_LFunction_eq {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) {t : ℝ} :
    Real.circleAverage (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
        (2 + t * Complex.I) (3 / 2)
      = Real.log ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c |(3 : ℝ) / 2|) := by
    rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hLc : DirichletCharacter.LFunction χ c ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    intro h0
    rw [hcdef] at h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hjen := AnalyticOnNhd.circleAverage_log_norm (show (3 : ℝ) / 2 ≠ 0 by norm_num) hA hLc
  rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num] at hjen
  rw [hjen]
  have hterm : ∀ u : ℂ, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ((3 / 2) * ‖c - u‖⁻¹) = 0 := by
    intro u
    by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (3 / 2) := by
        have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))).support
            ⊆ Metric.closedBall c (3 / 2) :=
          (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hfu : DirichletCharacter.LFunction χ u = 0 := by
        by_contra hne'
        have hord : analyticOrderAt (DirichletCharacter.LFunction χ) u = 0 :=
          (AnalyticAt.analyticOrderAt_eq_zero (hA u (by
            rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]; exact huCB))).mpr hne'
        have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2)) u = 0 := by
          have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA
            (by rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]; exact huCB)
          rw [hord] at h
          rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num] at h
          simpa using h
        exact hDu hD0
      by_cases hle0 : u.re ≤ 0
      · exfalso
        have hge : (2 : ℝ) ≤ ‖c - u‖ := by
          have h := Complex.abs_re_le_norm (c - u)
          have hre : (c - u).re = 2 - u.re := by simp [hcdef]
          rw [hre] at h
          have h2 : (2 : ℝ) - u.re ≥ 2 := by linarith
          calc (2 : ℝ) ≤ |2 - u.re| := by
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 - u.re)]
                linarith
              _ ≤ ‖c - u‖ := h
        have hle : ‖c - u‖ ≤ 3 / 2 := by
          have hdist : dist u c ≤ 3 / 2 := Metric.mem_closedBall.mp huCB
          rw [dist_eq_norm, norm_sub_rev] at hdist
          exact hdist
        linarith
      · by_cases hge1 : (1 : ℝ) ≤ u.re
        · exfalso
          exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge1) hfu
        · push Not at hge1
          have h0 : (0 : ℝ) < u.re := lt_of_not_ge hle0
          have hGRHeq : u.re = 1 / 2 := hGRH N χ u h0 hge1 hfu
          have hnorm : ‖c - u‖ = 3 / 2 := by
            apply le_antisymm
            · have hdist : dist u c ≤ 3 / 2 := Metric.mem_closedBall.mp huCB
              rw [dist_eq_norm, norm_sub_rev] at hdist
              exact hdist
            · have h := Complex.abs_re_le_norm (c - u)
              have hre : (c - u).re = 2 - u.re := by simp [hcdef]
              rw [hre, hGRHeq] at h
              have h2 : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
              rw [h2] at h
              exact h
          rw [hnorm]
          simp
  have hsum : (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ((3 / 2) * ‖c - u‖⁻¹)) = 0 := by
    calc (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
          * Real.log ((3 / 2) * ‖c - u‖⁻¹))
        = ∑ᶠ _u, (0 : ℝ) := finsum_congr hterm
      _ = 0 := finsum_zero
  rw [hsum, zero_add]

/-- `∫ |log ‖L‖|` on the small circle, from the Jensen average
(`circleAverage_log_LFunction_eq`) and the sup bound
(`LFunction_log_le_of_convexity`): write `|g| = 2·max(g,0) - g`, bound
`∫ max(g,0)` by the sup bound, and use `∫ g = 2π·log ‖L(2+it)‖` with
`log ‖L(2+it)‖ ≥ -log 4`. -/
lemma integral_abs_log_LFunction_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖DirichletCharacter.LFunction χ
          (circleMap (2 + t * Complex.I) (3 / 2) θ)‖|
      ≤ 2 * Real.pi * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set c : ℂ := 2 + t * Complex.I with hcdef
  set g : ℝ → ℝ := fun θ => Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ with hgdef
  set X : ℝ := (N : ℝ) * (|t| + 2) with hXdef
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c |(3 : ℝ) / 2|) := by
    rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      c (3 / 2) :=
    (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hInt : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := hCirc
  have hAbs : IntervalIntegrable (fun θ => |g θ|) MeasureTheory.volume 0 (2 * Real.pi) :=
    CircleIntegrable.abs hCirc
  have hmax_eq : (fun θ => max (g θ) 0) = fun θ => (g θ + |g θ|) / 2 := by
    funext θ
    by_cases h : (0 : ℝ) ≤ g θ
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),
        abs_of_nonpos (le_of_lt (lt_of_not_ge h))]; ring
  have hpos : IntervalIntegrable (fun θ => max (g θ) 0) MeasureTheory.volume 0 (2 * Real.pi) := by
    rw [hmax_eq]
    exact (hInt.add hAbs).div_const 2
  have havg := circleAverage_log_LFunction_eq hχ hGRH (t := t)
  rw [Real.circleAverage_def] at havg
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖ := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ Csup * Real.log X := by
    intro θ _
    have h1 : g θ ≤ Csup * Real.log X := by
      have hmem : circleMap c (3 / 2) θ ∈ Metric.sphere c (3 / 2) :=
        circleMap_mem_sphere c (by norm_num : (0:ℝ) ≤ 3 / 2) θ
      have h2 := LFunction_log_le_of_convexity hχ hC hA hbound (t := t)
        (ζ := circleMap c (3 / 2) θ) (by rw [hcdef] at hmem ⊢; exact hmem)
      exact h2
    have h2 : (0 : ℝ) ≤ Csup * Real.log X := mul_nonneg hCsup0 (by linarith)
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (Csup * Real.log X) := by
    have h := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 2 * Real.pi by positivity)
      hpos intervalIntegrable_const hpos_le
    rw [intervalIntegral.integral_const] at h
    simpa using h
  have hsplit : (∫ θ in (0:ℝ)..(2 * Real.pi), |g θ|)
      = 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) := by
    have h2 : IntervalIntegrable (fun θ => 2 * max (g θ) 0) MeasureTheory.volume 0 (2 * Real.pi) :=
      hpos.const_mul 2
    calc (∫ θ in (0:ℝ)..(2 * Real.pi), |g θ|)
        = ∫ θ in (0:ℝ)..(2 * Real.pi), (2 * max (g θ) 0 - g θ) := by
          apply intervalIntegral.integral_congr
          intro θ _
          show |g θ| = 2 * max (g θ) 0 - g θ
          by_cases h : (0 : ℝ) ≤ g θ
          · rw [max_eq_left h, abs_of_nonneg h]; ring
          · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),
              abs_of_nonpos (le_of_lt (lt_of_not_ge h))]; ring
      _ = (∫ θ in (0:ℝ)..(2 * Real.pi), 2 * max (g θ) 0)
          - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) :=
          intervalIntegral.integral_sub h2 hInt
      _ = 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
          - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) := by
          rw [intervalIntegral.integral_const_mul]
  rw [hsplit, hIntg]
  have hLcge : - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤ Real.log 4 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    have hne : DirichletCharacter.LFunction χ c ≠ 0 := by
      intro h0
      rw [hcdef] at h0
      rw [h0, norm_zero] at h
      norm_num at h
    have hpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ c‖ := norm_pos_iff.mpr hne
    have hle : Real.log (1 / 4 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ c‖ :=
      Real.log_le_log (by norm_num) h
    rw [show Real.log (1 / 4 : ℝ) = - Real.log 4 by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]] at hle
    linarith
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖
      ≤ 2 * (2 * Real.pi * (Csup * Real.log X))
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hIntpos (by norm_num)) _
    _ ≤ 2 * Real.pi * (2 * Csup + Real.log 4) * Real.log X := by
          have h1 : - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖
              ≤ 2 * Real.pi * Real.log 4 * Real.log X := by
            have h2 : (0 : ℝ) ≤ Real.log X := by linarith
            have h3 : - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤ Real.log 4 :=
              hLcge
            calc - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖
                = (2 * Real.pi) * (- Real.log ‖DirichletCharacter.LFunction χ c‖) := by ring
              _ ≤ (2 * Real.pi) * Real.log 4 :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 2 * Real.pi * Real.log 4 := by ring
              _ ≤ 2 * Real.pi * Real.log 4 * Real.log X := by
                  have h4 : (0 : ℝ) ≤ 2 * Real.pi * Real.log 4 := by positivity
                  calc 2 * Real.pi * Real.log 4 = (2 * Real.pi * Real.log 4) * 1 := by ring
                    _ ≤ (2 * Real.pi * Real.log 4) * Real.log X :=
                        mul_le_mul_of_nonneg_left hlog1 h4
          have h5 : 2 * (2 * Real.pi * (Csup * Real.log X))
              = 2 * Real.pi * (2 * Csup) * Real.log X := by ring
          rw [h5]
          have h6 : 2 * Real.pi * (2 * Csup + Real.log 4) * Real.log X
              = 2 * Real.pi * (2 * Csup) * Real.log X
                + 2 * Real.pi * Real.log 4 * Real.log X := by ring
          rw [h6]
          linarith [h1]


/-- GRH trichotomy for a zero of `L` in the small disc: if `L χ u = 0`
with `|u - (2+it)| ≤ 3/2`, then `u.re = 1/2`. -/
lemma LFunction_zero_re_half_of_mem_ball {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) {t : ℝ} {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 + t * Complex.I) (3 / 2))
    (hfu : DirichletCharacter.LFunction χ u = 0) : u.re = 1 / 2 := by
  by_cases hle0 : u.re ≤ 0
  · exfalso
    have hge : (2 : ℝ) ≤ ‖(2 + t * Complex.I) - u‖ := by
      have h := Complex.abs_re_le_norm ((2 + t * Complex.I) - u)
      have hre : ((2 + t * Complex.I) - u).re = 2 - u.re := by simp
      rw [hre] at h
      calc (2 : ℝ) ≤ |2 - u.re| := by
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - u.re)]
            linarith
        _ ≤ ‖(2 + t * Complex.I) - u‖ := h
    have hle : ‖(2 + t * Complex.I) - u‖ ≤ 3 / 2 := by
      have hdist : dist u (2 + t * Complex.I) ≤ 3 / 2 := Metric.mem_closedBall.mp hu
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact hdist
    linarith
  · by_cases hge1 : (1 : ℝ) ≤ u.re
    · exfalso
      exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge1) hfu
    · push Not at hge1
      have h0 : (0 : ℝ) < u.re := lt_of_not_ge hle0
      exact hGRH N χ u h0 hge1 hfu

/-- A point of the small-disc divisor is a zero of `L`. -/
lemma LFunction_eq_zero_of_divisor_ne_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t : ℝ} {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 + t * Complex.I) (3 / 2))
    (hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u ≠ 0) :
    DirichletCharacter.LFunction χ u = 0 := by
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  by_contra hne'
  have hord : analyticOrderAt (DirichletCharacter.LFunction χ) u = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero (hA u hu)).mpr hne'
  have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u = 0 := by
    have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu
    rw [hord] at h
    simpa using h
  exact hDu hD0

/-- Radius-`3/2` disc zero count with an explicit constant in terms of the
convexity witnesses: the multiplicity-weighted number of zeros of `L` in
`|u - (2+it)| ≤ 3/2` is `≤ K * log (N(|t|+2))` with
`K = (log (4(2+C)) + A*log(5/2) + A) / log (5/3)`. This is the `(D1)`
proof (`interval_zero_count_of_convexity`) rerun at `r = 3/2` (so
`R/r = 5/3`) instead of `r = 2`. -/
lemma interval_zero_count_three_half {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlogN : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set X : ℝ := (N : ℝ) * (|t| + 5) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    calc (1 : ℝ) ≤ 2 * 5 := by norm_num
      _ ≤ (N : ℝ) * (|t| + 5) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg t])
            (by norm_num) (by positivity)
  have hXrpow : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX1 hA
  set M : ℝ := max 2 (C * X ^ A) with hMdef
  have hM : (1 : ℝ) ≤ M := by
    rw [hMdef]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 5 / 2 := by
      have h := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).re = z.re - 2 := by simp
      rwa [h2] at h
    have him : |z.im - t| ≤ 5 / 2 := by
      have h := Complex.abs_im_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).im = z.im - t := by simp
      rwa [h2] at h
    have hre1 : (-1 : ℝ) ≤ z.re := by
      have h3 := neg_abs_le (z.re - 2)
      linarith
    have him2 : |z.im| ≤ |t| + 5 / 2 := by
      calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |z.im - t| + |t| := abs_add_le _ _
        _ ≤ 5 / 2 + |t| := by linarith [him]
        _ = |t| + 5 / 2 := by ring
    by_cases hz2 : z.re ≤ 2
    · have hb := hbound z hre1 hz2
      have hmono : (N : ℝ) * (|z.im| + 2) ≤ X := by
        rw [hXdef]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [him2, abs_nonneg t]
      have hrpow : ((N : ℝ) * (|z.im| + 2)) ^ A ≤ X ^ A :=
        Real.rpow_le_rpow (by positivity) hmono hA
      calc ‖DirichletCharacter.LFunction χ z‖
          ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A := hb
        _ ≤ C * X ^ A := mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
    · push Not at hz2
      have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ z.re)
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ Real.pi ^ 2 / 6 := hb
        _ ≤ 2 := by
            have hpi : Real.pi ^ 2 ≤ 12 := by
              have h := Real.pi_lt_d2
              have hpos := Real.pi_pos
              nlinarith [h, hpos]
            linarith
        _ ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hsup' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(5 : ℝ) / 2|,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at hz
    exact hsup z hz
  have hAanalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hLcne : DirichletCharacter.LFunction χ (2 + t * Complex.I) ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hcount := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 3 / 2)
    (R := 5 / 2) (f := DirichletCharacter.LFunction χ) (by norm_num) (by norm_num)
    hM hAanalytic hLcne hsup'
  rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num,
    show (5 : ℝ) / 2 / (3 / 2) = 5 / 3 by norm_num] at hcount
  have hlog : Real.log (M / ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖)
      ≤ Real.log (4 * M) := by
    apply Real.log_le_log (by positivity)
    have hge := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    have hpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ :=
      norm_pos_iff.mpr hLcne
    rw [div_le_iff₀ hpos]
    have h1 : (1 : ℝ) / 4 * (4 * M)
        ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have h2 : (1 : ℝ) / 4 * (4 * M) = M := by ring
    rw [h2] at h1
    calc M ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) := h1
      _ = 4 * M * ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ := by ring
  have h4M : (4 : ℝ) * M ≤ 4 * (2 + C) * X ^ A := by
    rw [hMdef]
    have h1 : (2 : ℝ) ≤ (2 + C) * X ^ A := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * X ^ A :=
            mul_le_mul_of_nonneg_left hXrpow (by norm_num)
        _ ≤ (2 + C) * X ^ A :=
            mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h2 : C * X ^ A ≤ (2 + C) * X ^ A :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h3 := max_le h1 h2
    calc (4 : ℝ) * max 2 (C * X ^ A) ≤ 4 * ((2 + C) * X ^ A) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (2 + C) * X ^ A := by ring
  have hlog4M : Real.log (4 * M) ≤ Real.log (4 * (2 + C) * X ^ A) :=
    Real.log_le_log (by positivity) h4M
  have hlogX : Real.log X ≤ Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) := by
    have hle : X ≤ (5 / 2) * ((N : ℝ) * (|t| + 2)) := by
      rw [hXdef]
      have h1 : (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 := abs_nonneg t
        linarith
      calc (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := h1
        _ = (5 / 2) * ((N : ℝ) * (|t| + 2)) := by ring
    calc Real.log X ≤ Real.log ((5 / 2) * ((N : ℝ) * (|t| + 2))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) :=
          Real.log_mul (by norm_num) (by positivity)
  have hlog4M2 : Real.log (4 * (2 + C) * X ^ A)
      = Real.log (4 * (2 + C)) + A * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  calc ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (5 / 3) :=
        le_trans hcount
          (div_le_div_of_nonneg_right hlog
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 3)))
    _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
          * Real.log ((N : ℝ) * (|t| + 2)) / Real.log (5 / 3) := by
        apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 3))
        calc Real.log (4 * M) ≤ Real.log (4 * (2 + C)) + A * Real.log X := by
              rw [← hlog4M2]; exact hlog4M
          _ ≤ Real.log (4 * (2 + C))
                + A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogX hA)
          _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                * Real.log ((N : ℝ) * (|t| + 2)) := by
              have hc1 : Real.log (4 * (2 + C))
                  ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) := by
                have h0 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
                  apply Real.log_nonneg
                  have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
                  linarith
                calc Real.log (4 * (2 + C)) = Real.log (4 * (2 + C)) * 1 := by ring
                  _ ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN h0
              have hc2 : A * Real.log (5 / 2)
                  ≤ A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2)) := by
                calc A * Real.log (5 / 2) = (A * Real.log (5 / 2)) * 1 := by ring
                  _ ≤ (A * Real.log (5 / 2)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN
                        (mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2)))
              have hc3 : A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)))
                  = A * Real.log (5 / 2)
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hc3]
              have hexp : (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                    * Real.log ((N : ℝ) * (|t| + 2))
                  = Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hexp]
              linarith [hc1, hc2]
    _ = ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
        rw [div_mul_eq_mul_div]

/-- Pointwise bound for the (B1) kernel on the small disc: with
`ζ = circleMap (2+it) (3/2) θ` and `‖s - (2+it)‖ ≤ 3/2 - ε`, the kernel
`2(ζ - c)/(ζ - s)²` has norm `≤ 3/ε²`, since `‖ζ - c‖ = 3/2` and
`‖ζ - s‖ ≥ ε` by the triangle inequality. -/
lemma diffPoissonKernel_norm_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} {s : ℂ}
    (hs : ‖s - (2 + t * Complex.I)‖ ≤ 3 / 2 - ε) {θ : ℝ} :
    ‖2 * (circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I))
      / (circleMap (2 + t * Complex.I) (3 / 2) θ - s) ^ 2‖ ≤ 3 / ε ^ 2 := by
  have hζnorm : ‖circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I)‖ = 3 / 2 := by
    have hζ : circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I)
        = ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      show (2 + t * Complex.I) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)
          - (2 + t * Complex.I) = _
      ring
    rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hzv : ε ≤ ‖circleMap (2 + t * Complex.I) (3 / 2) θ - s‖ := by
    have htri := norm_sub_norm_le
      (circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I)) (s - (2 + t * Complex.I))
    have heq : (circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I))
        - (s - (2 + t * Complex.I))
        = circleMap (2 + t * Complex.I) (3 / 2) θ - s := by ring
    rw [heq, hζnorm] at htri
    have h1 : (3 / 2 : ℝ) - ‖s - (2 + t * Complex.I)‖
        ≤ ‖circleMap (2 + t * Complex.I) (3 / 2) θ - s‖ := by
      have h2 := le_abs_self ((3 / 2 : ℝ) - ‖s - (2 + t * Complex.I)‖)
      linarith [h2, htri]
    linarith [h1, hs]
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, norm_mul, hζnorm, norm_pow, h2n]
  have h3 : (2 : ℝ) * (3 / 2) = 3 := by norm_num
  rw [h3]
  apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
    (by positivity : (0 : ℝ) < ε ^ 2)
  exact pow_le_pow_left₀ (by linarith [hε]) hzv 2

/-- The (B1) zero sum on the small disc, under GRH: every contributing
zero has `Re u = 1/2`, so each Blaschke term is `≤ 2/ε` (the two
summands are each `≤ 1/ε`), and the multiplicity-weighted count is
`O(log (N(|t|+2)))` by `interval_zero_count_three_half`. -/
lemma zero_sum_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℂ)
        * (1 / (s - u) + conj (u - (2 + t * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + t * Complex.I))
            * (s - (2 + t * Complex.I))))‖
      ≤ (2 / ε) * (((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
          * Real.log ((N : ℝ) * (|t| + 2))) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  set D : Function.locallyFinsuppWithin (Metric.closedBall c (3 / 2)) ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall c (3 / 2)) with hDdef
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c (3 / 2))
  have hsupp : (fun u => ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - c)
        / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))).support
      ⊆ hfin.toFinset := by
    intro u hu
    have hu' : ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - c)
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))) ≠ 0 :=
      Function.mem_support.mp hu
    rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
    intro hDu0
    exact hu' (by simp [hDu0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hβbound : ∀ u ∈ hfin.toFinset,
      ‖1 / (s - u) + conj (u - c)
        / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))‖ ≤ 2 / ε := by
    intro u hu
    have huD : D u ≠ 0 := by
      have hmem : u ∈ D.support := hfin.mem_toFinset.mp hu
      exact Function.mem_support.mp hmem
    have huCB : u ∈ Metric.closedBall c (3 / 2) :=
      D.supportWithinDomain (hfin.mem_toFinset.mp hu)
    rw [hcdef] at huCB
    have hfu : DirichletCharacter.LFunction χ u = 0 :=
      LFunction_eq_zero_of_divisor_ne_zero hχ huCB (by rw [hDdef, hcdef] at huD; exact huD)
    have hre12 : u.re = 1 / 2 := LFunction_zero_re_half_of_mem_ball hχ hGRH huCB hfu
    have hsu : ε ≤ ‖s - u‖ := by
      have h := Complex.abs_re_le_norm (s - u)
      have hre : (s - u).re = s.re - u.re := by simp
      rw [hre, hre12] at h
      have habs : |s.re - 1 / 2| = s.re - 1 / 2 := abs_of_nonneg (by linarith)
      rw [habs] at h
      linarith
    have hb1 : ‖1 / (s - u)‖ ≤ 1 / ε := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hε hsu
    have hb2 : ‖conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))‖
        ≤ 1 / ε := by
      rw [norm_div]
      have hnum : ‖conj (u - c)‖ ≤ 3 / 2 := by
        rw [Complex.norm_conj]
        have hdist : dist u c ≤ 3 / 2 := Metric.mem_closedBall.mp huCB
        rw [dist_eq_norm] at hdist
        exact hdist
      have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
        calc ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |s.re - 2| + 0 := by
              have hre : (s - c).re = s.re - 2 := by simp [hcdef]
              have him : (s - c).im = 0 := by simp [hcdef, hst]
              rw [hre, him, abs_zero, add_zero]
          _ = 2 - s.re := by
              rw [abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]; ring
          _ ≤ 3 / 2 - ε := by linarith
      have hden : (3 / 2) * ε ≤ ‖(((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖ := by
        have ha : ‖(((3 / 2 : ℝ) : ℂ)) ^ 2‖ = (3 / 2 : ℝ) ^ 2 := by
          rw [norm_pow]
          have hnorm : ‖(((3 / 2 : ℝ) : ℂ))‖ = 3 / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          rw [hnorm]
        have hb : ‖conj (u - c) * (s - c)‖ ≤ (3 / 2) * (3 / 2 - ε) := by
          rw [norm_mul]
          exact mul_le_mul hnum hsc (norm_nonneg _) (by norm_num)
        have htri := norm_sub_norm_le ((((3 / 2 : ℝ) : ℂ)) ^ 2) (conj (u - c) * (s - c))
        rw [ha] at htri
        have h4 : (3 / 2 : ℝ) ^ 2 - (3 / 2) * (3 / 2 - ε) = (3 / 2) * ε := by ring
        linarith [htri, hb, h4]
      have hdenpos : (0 : ℝ) < ‖(((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖ := by
        have hpos : (0 : ℝ) < (3 / 2) * ε := by positivity
        linarith [hden, hpos]
      rw [div_le_iff₀ hdenpos]
      calc ‖conj (u - c)‖ ≤ 3 / 2 := hnum
        _ = (1 / ε) * ((3 / 2) * ε) := by field_simp
        _ ≤ (1 / ε) * ‖(((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    calc ‖1 / (s - u) + conj (u - c)
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))‖
      ≤ ‖1 / (s - u)‖ + ‖conj (u - c)
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))‖ := norm_add_le _ _
      _ ≤ 1 / ε + 1 / ε := add_le_add hb1 hb2
      _ = 2 / ε := by ring
  calc ‖∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - c)
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))‖
      ≤ ∑ u ∈ hfin.toFinset, ‖((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - c)
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))‖ := norm_sum_le _ _
    _ = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) * ‖1 / (s - u) + conj (u - c)
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))‖ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [norm_mul]
        congr 1
        have hnn : (0 : ℤ) ≤ D u := by
          by_cases huCB : u ∈ Metric.closedBall c (3 / 2)
          · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                (Metric.closedBall c (3 / 2)) := by
              intro x _
              exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
            rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
            simp
          · rw [hDdef, MeromorphicOn.divisor_def]
            simp [huCB]
        have hcast : (((D u : ℤ) : ℂ)) = (((D u : ℤ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by exact_mod_cast hnn)]
    _ ≤ ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) * (2 / ε) := by
        apply Finset.sum_le_sum
        intro u hu
        have hnn : (0 : ℤ) ≤ D u := by
          by_cases huCB : u ∈ Metric.closedBall c (3 / 2)
          · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                (Metric.closedBall c (3 / 2)) := by
              intro x _
              exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
            rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
            simp
          · rw [hDdef, MeromorphicOn.divisor_def]
            simp [huCB]
        exact mul_le_mul_of_nonneg_left (hβbound u hu) (by exact_mod_cast hnn)
    _ = (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ)) * (2 / ε) := by
        rw [Finset.sum_mul]
    _ = (∑ᶠ u, ((D u : ℤ) : ℝ)) * (2 / ε) := by
        have h1 : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) :=
          finsum_eq_sum_of_support_subset _ (by
            intro u hu
            have hDu0 : D u ≠ 0 := by
              intro h0
              exact (Function.mem_support.mp hu) (by simp [h0])
            exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
        have h2 : (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ))
            = ((∑ u ∈ hfin.toFinset, D u : ℤ) : ℝ) := by
          rw [Int.cast_sum]
        have h3 : (∑ u ∈ hfin.toFinset, D u : ℤ) = ∑ᶠ u, D u :=
          (finsum_eq_sum_of_support_subset D (by
            intro u hu
            exact hfin.mem_toFinset.mpr hu)).symm
        rw [h1, h2, h3]
    _ ≤ (((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
          * Real.log ((N : ℝ) * (|t| + 2))) * (2 / ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ))
            ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
                * Real.log ((N : ℝ) * (|t| + 2)) := by
          have h1 : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) :=
            finsum_eq_sum_of_support_subset _ (by
              intro u hu
              have hDu0 : D u ≠ 0 := by
                intro h0
                exact (Function.mem_support.mp hu) (by simp [h0])
              exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
          have h2 : (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ))
              = ((∑ u ∈ hfin.toFinset, D u : ℤ) : ℝ) := by
            rw [Int.cast_sum]
          have h3 : (∑ u ∈ hfin.toFinset, D u : ℤ) = ∑ᶠ u, D u :=
            (finsum_eq_sum_of_support_subset D (by
              intro u hu
              exact hfin.mem_toFinset.mpr hu)).symm
          rw [h1, h2, h3, hDdef]
          have hcnt := interval_zero_count_three_half hχ hC hA hbound (t := t)
          exact hcnt
        exact hcntR
    _ = (2 / ε) * (((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3))
          * Real.log ((N : ℝ) * (|t| + 2))) := by ring

/-- The (B) bound for `ε ∈ [1/2, 1]`, proved directly for `L` via (B1)
on the disc `centre 2 + s.im·I`, `R = 3/2`: the Jensen average
(`circleAverage_log_LFunction_eq`) plus the integral bound
(`integral_abs_log_LFunction_le`), the kernel bound
(`diffPoissonKernel_norm_le`) and the zero-sum bound
(`zero_sum_bound`). The kernel contributes `3/ε²`, absorbed as `6/ε`
using `ε ≥ 1/2`. The full `ε ∈ (0,1]` range is NOT claimed here: the
negative-part integral estimate loses a `log (1/ε)` factor (see
E-TRACE §14); the remaining blocker is stated separately as
`logDerivOffLineBound_full_eps_blocker` below. -/
theorem logDeriv_offLine_fixed_eps {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 1 / 2 ≤ ε → ε ≤ 1 → ∀ s : ℂ,
      1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ (C₀ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  set Kcount : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3)
    with hKcountdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 : (0 : ℝ) ≤ max (Real.log C) 0 := le_max_right _ _
    have h2 : (0 : ℝ) ≤ 2 * A := by linarith
    linarith
  have hKcount0 : (0 : ℝ) ≤ Kcount := by
    rw [hKcountdef]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 3))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨6 * (2 * Csup + Real.log 4) + 2 * Kcount, by linarith,
    fun ε hεhalf hε1 s hs1 hs2 => ?_⟩
  have hε0 : (0 : ℝ) < ε := by linarith
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  set c : ℂ := 2 + s.im * Complex.I with hcdef
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases h1 : (1 : ℝ) ≤ s.re
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1) h0
    · push Not at h1
      have h0' : (0 : ℝ) < s.re := by linarith
      have heq : s.re = 1 / 2 := hGRH N χ s h0' h1 h0
      linarith
  have hLcne : DirichletCharacter.LFunction χ c ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := s.im)
    rw [← hcdef] at h
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
    calc ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |s.re - 2| + 0 := by
          have hre : (s - c).re = s.re - 2 := by simp [hcdef]
          have him : (s - c).im = 0 := by simp [hcdef]
          rw [hre, him, abs_zero, add_zero]
      _ = 2 - s.re := by
          rw [abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]; ring
      _ ≤ 3 / 2 - ε := by linarith
  have hsball : s ∈ Metric.ball c (3 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hsc, hε0]
  have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hPJ := differentiatedPoissonJensen_proof (R := 3 / 2) (c := c)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hLcne s hsball hLsne
  have hKern : ∀ θ : ℝ,
      2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
          * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c)))
      = 2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2 := by
    intro θ
    have hζ : circleMap c (3 / 2) θ - c = ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    have hζnorm : ‖((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 3 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hv : ‖s - c‖ < 3 / 2 := by
      have h := Metric.mem_ball.mp hsball
      rwa [dist_eq_norm] at h
    have hconj : conj (((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        = ((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have h2 : circleMap c (3 / 2) θ - s
        = ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c) := by
      rw [show circleMap c (3 / 2) θ - s = (circleMap c (3 / 2) θ - c) - (s - c) by ring, hζ]
    rw [mul_assoc (conj (s - c)) ((3 / 2 : ℝ) : ℂ) (Complex.exp (θ * Complex.I)),
      ← hconj, diffPoissonKernel_eq (by norm_num : (0 : ℝ) < 3 / 2) hζnorm hv, hζ, h2]
  have hK : ∀ θ : ℝ,
      (Real.log ‖DirichletCharacter.LFunction χ (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
      = (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 3 / 2) (c := c)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  have hIntAbs := integral_abs_log_LFunction_le hχ hGRH hC hA hbound (t := s.im)
  rw [← hCsupdef] at hIntAbs
  have hZ := zero_sum_bound hχ hGRH hC hA hbound hε0 hs1 hs2 rfl
  rw [← hKcountdef] at hZ
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      c (3 / 2) := by
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall c |(3 : ℝ) / 2|) := by
      rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hAbsInt : IntervalIntegrable
      (fun θ => |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖|)
      MeasureTheory.volume 0 (2 * Real.pi) := CircleIntegrable.abs hCirc
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h2πne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hC0 : (0 : ℝ) ≤ (6 * (2 * Csup + Real.log 4) + 2 * Kcount) / ε := by
    apply div_nonneg _ (by linarith)
    linarith
  have h32le : (3 / ε ^ 2) * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|s.im| + 2))
      ≤ (6 / ε) * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
    have h32 : (3 : ℝ) / ε ^ 2 ≤ 6 / ε := by
      have h1 : (1 : ℝ) / ε ≤ 2 := by
        rw [div_le_iff₀ hε0]
        linarith
      calc (3 : ℝ) / ε ^ 2 = (3 / ε) * (1 / ε) := by
            rw [div_mul_div_comm, mul_one, ← pow_two]
        _ ≤ (3 / ε) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 / ε := by
            rw [div_mul_eq_mul_div]; norm_num
    have hCint0 : (0 : ℝ) ≤ 2 * Csup + Real.log 4 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hCint0) (by linarith)
  have hA_bound : ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
          * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
      ≤ (3 / ε ^ 2) * (2 * Real.pi * (2 * Csup + Real.log 4)
          * Real.log ((N : ℝ) * (|s.im| + 2))) := by
    have hnorm : ∀ θ : ℝ, θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) →
        ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
          * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
        ≤ (3 / ε ^ 2) * |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖| := by
      intro θ _
      have hk := diffPoissonKernel_norm_le hε0 (t := s.im) (s := s) hsc (θ := θ)
      calc ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
          = |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖|
            * ‖2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖| * (3 / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = (3 / ε ^ 2) * |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖| := by
            ring
    calc ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
        ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (3 / ε ^ 2) * |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖| := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _ _
          · apply Filter.Eventually.of_forall
            intro θ hθ
            exact hnorm θ (by
              rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              exact Set.Ioc_subset_Icc_self hθ)
          · exact hAbsInt.const_mul (3 / ε ^ 2)
      _ = (3 / ε ^ 2) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            |Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (3 / ε ^ 2) * (2 * Real.pi * (2 * Csup + Real.log 4)
            * Real.log ((N : ℝ) * (|s.im| + 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hIntAbs
  rw [hPJ]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall c (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * ((3 / ε ^ 2) * (2 * Real.pi * (2 * Csup + Real.log 4)
            * Real.log ((N : ℝ) * (|s.im| + 2)))
          + 2 * Real.pi * ((2 / ε) * (Kcount * Real.log ((N : ℝ) * (|s.im| + 2))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hA_bound _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = (3 / ε ^ 2) * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|s.im| + 2))
        + (2 / ε) * (Kcount * Real.log ((N : ℝ) * (|s.im| + 2))) := by
        field_simp
    _ ≤ (6 / ε) * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|s.im| + 2))
        + (2 / ε) * (Kcount * Real.log ((N : ℝ) * (|s.im| + 2))) := by
        linarith [h32le]
    _ = ((6 * (2 * Csup + Real.log 4) + 2 * Kcount) / ε)
        * Real.log ((N : ℝ) * (|s.im| + 2)) := by ring
    _ ≤ ((6 * (2 * Csup + Real.log 4) + 2 * Kcount) / ε)
        * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        calc Real.log ((N : ℝ) * (|s.im| + 2))
            = Real.log ((N : ℝ) * (|s.im| + 2)) * 1 := by ring
          _ ≤ Real.log ((N : ℝ) * (|s.im| + 2)) * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (by linarith)
          _ = (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by ring

/-- The exact remaining blocker for the full `ε ∈ (0,1]` off-line bound
(B): the integral term of (B1) on the small disc, with the kernel
estimated pointwise, is `O((log (1/ε))/ε)` rather than `O(1/ε)`,
because the negative part of `log ‖L‖` near the boundary zero
`1/2 + it` contributes `(1/ε)·log(1/ε)` under `|·|` estimates; the
true integral is `O(1/ε)` (Fourier computation), so closing the gap
needs a cancellation argument (Fourier/residue) for the near-boundary
zero, not a pointwise kernel bound. Concretely: with `C, A` the
convexity witnesses and `Csup = max (log C) 0 + 2*A + 1`, the
statement below is the `ε → 0` integral-term bound that would, together
with `logDeriv_offLine_fixed_eps` and `zero_sum_bound`, imply
`logDerivOffLineBound χ`. -/
def logDerivOffLineBound_full_eps_blocker {χ : DirichletCharacter ℂ N} (_hχ : χ ≠ 1)
    (_hGRH : GRHZerosOnLine) : Prop :=
  ∃ Cint : ℝ, 0 ≤ Cint ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖DirichletCharacter.LFunction χ
          (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
          * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
            / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
      ≤ (Cint / ε) * Real.log ((N : ℝ) * (|s.im| + 2))

/-- The off-line bound (B), the target of this file (not proved here):
the uniform `C₀/ε` bound the exponent-3 assembly
`smoothed_explicit_bound_of_logDeriv_bound_offLine` consumes. Note the
hypothesis shape differs from §9.3's `GRHZerosOnLine χ` (which does not
typecheck — `GRHZerosOnLine` takes no character argument in
`Basic.lean`): GRH enters as the global `GRHZerosOnLine`, and
`circle_bound` needs primitivity, so the full statement carries
`IsPrimitive χ` as well. -/
def logDerivOffLineBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ (C₀ / ε) * (Real.log (N * (|s.im| + 2))) ^ 2

/-- Proved reduction: the off-line bound (B) for `L` follows from the
same-shaped uniform bound for the completed function `ξ`, under GRH
(which gives `L(s) ≠ 0` for `Re s ≥ 1/2 + ε`, so the transfer (C2)
applies) plus the gamma bound (C1), whose `O(log)` contribution is
absorbed since `log (N(|t|+2)) ≥ 1 ≥ ε`. What remains is the `(ξ'/ξ)`
bound itself, i.e. (B1) + (D1) + `circle_bound` (see E-TRACE §11). -/
theorem logDeriv_offLine_of_completed_bound {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine)
    {Cξ : ℝ} (hCξ : 0 ≤ Cξ)
    (hξ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s‖
        ≤ (Cξ / ε) * (Real.log (N * (|s.im| + 2))) ^ 2) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
      1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ (C₀ / ε) * (Real.log (N * (|s.im| + 2))) ^ 2 := by
  obtain ⟨Cγ, hCγ, hγ⟩ := gammaFactor_logDeriv_bound hχ
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  refine ⟨Cξ + Cγ, by linarith, fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hL1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  have hLs : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases hslt : s.re < 1
    · have h := hGRH N χ s (by linarith) hslt h0
      linarith
    · push Not at hslt
      exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hslt) h0
  have hξs := hξ ε hε hε1 s hs1 hs2
  have hγs := hγ s (by linarith) hs2
  rw [logDeriv_LFunction_eq_logDeriv_completed_sub_gamma hχ (by linarith) hLs]
  calc ‖deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s
        - deriv (DirichletCharacter.gammaFactor χ) s
          / DirichletCharacter.gammaFactor χ s‖
      ≤ ‖deriv (DirichletCharacter.completedLFunction χ) s
            / DirichletCharacter.completedLFunction χ s‖
          + ‖deriv (DirichletCharacter.gammaFactor χ) s
            / DirichletCharacter.gammaFactor χ s‖ := norm_sub_le _ _
    _ ≤ (Cξ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2
          + Cγ * Real.log ((N : ℝ) * (|s.im| + 2)) := add_le_add hξs hγs
    _ ≤ (Cξ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2
          + (Cγ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
        have h1 : Cγ * Real.log ((N : ℝ) * (|s.im| + 2))
            ≤ Cγ * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hCγ
          calc Real.log ((N : ℝ) * (|s.im| + 2))
              = Real.log ((N : ℝ) * (|s.im| + 2)) * 1 := by ring
            _ ≤ Real.log ((N : ℝ) * (|s.im| + 2))
                  * Real.log ((N : ℝ) * (|s.im| + 2)) :=
                mul_le_mul_of_nonneg_left hL1 (by linarith)
            _ = (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by ring
        have h2 : Cγ * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2
            ≤ (Cγ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
          have he : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
          calc Cγ * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2
              = (Cγ * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2) * 1 := by ring
            _ ≤ (Cγ * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2) * (1 / ε) :=
                mul_le_mul_of_nonneg_left he
                  (mul_nonneg hCγ (by positivity))
            _ = (Cγ / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
                rw [mul_one_div, div_mul_eq_mul_div]
        exact add_le_add le_rfl (le_trans h1 h2)
    _ = ((Cξ + Cγ) / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
        rw [← add_mul, ← add_div]

/-- Stage 1: lower bound for `log ‖L χ s‖` via Poisson–Jensen on the big
disc. The zero sum vanishes (only the boundary zero `1/2 + it` can
contribute, and its Blaschke factor is `1`), and the Poisson kernel is
`≤ 3/ε` on the circle, so the negative part of the circle average is
controlled by the proved `∫ |log ‖L‖|` bound. -/
lemma log_LFunction_ge_of_poisson {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    - Real.log ‖DirichletCharacter.LFunction χ s‖
      ≤ (3 / ε) * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hδ : (0 : ℝ) < s.re - 1 / 2 := by linarith
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  have hsc_eq : s - c = (((s.re - 2 : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp [hcdef, hst]
  have hsc_norm : ‖s - c‖ = 2 - s.re := by
    rw [hsc_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
    ring
  have hRsub : (3 : ℝ) / 2 - ‖s - c‖ = s.re - 1 / 2 := by rw [hsc_norm]; ring
  have hRsub_ge : ε ≤ (3 : ℝ) / 2 - ‖s - c‖ := by rw [hRsub]; linarith
  have hRsub_pos : (0 : ℝ) < (3 : ℝ) / 2 - ‖s - c‖ := by linarith
  have hRadd_le : (3 : ℝ) / 2 + ‖s - c‖ ≤ 3 := by rw [hsc_norm]; linarith
  have hPle : ((3 : ℝ) / 2 + ‖s - c‖) / ((3 : ℝ) / 2 - ‖s - c‖) ≤ 3 / ε := by
    rw [div_le_iff₀ hRsub_pos]
    have h1 : (3 : ℝ) ≤ (3 / ε) * ((3 : ℝ) / 2 - ‖s - c‖) := by
      calc (3 : ℝ) = (3 / ε) * ε := (div_mul_cancel₀ 3 (ne_of_gt hε)).symm
        _ ≤ (3 / ε) * ((3 : ℝ) / 2 - ‖s - c‖) :=
            mul_le_mul_of_nonneg_left hRsub_ge (by positivity)
    linarith [h1, hRadd_le]
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases h1 : (1 : ℝ) ≤ s.re
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1) h0
    · push Not at h1
      have h0' : (0 : ℝ) < s.re := by linarith
      have heq : s.re = 1 / 2 := hGRH N χ s h0' h1 h0
      linarith
  have hLcne : DirichletCharacter.LFunction χ c ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    rw [← hcdef] at h
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hsball : s ∈ Metric.ball c (3 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, hsc_norm]
    linarith [hδ]
  have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      c (3 / 2) := by
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall c |(3 : ℝ) / 2|) := by
      rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  -- Poisson–Jensen value at `s`; the zero sum vanishes.
  have hval := poissonJensen_value (R := 3 / 2) (by norm_num) hAnalytic hLcne
    (w := s) hsball hLsne
  have hterm : ∀ u : ℂ, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖
        = 0 := by
    intro u
    by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (3 / 2) := by
        have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))).support
            ⊆ Metric.closedBall c (3 / 2) :=
          (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hfu : DirichletCharacter.LFunction χ u = 0 :=
        LFunction_eq_zero_of_divisor_ne_zero hχ huCB hDu
      have hre12 : u.re = 1 / 2 := LFunction_zero_re_half_of_mem_ball hχ hGRH huCB hfu
      have hnorm : ‖c - u‖ = 3 / 2 := by
        apply le_antisymm
        · have hdist : dist u c ≤ 3 / 2 := Metric.mem_closedBall.mp huCB
          rw [dist_eq_norm, norm_sub_rev] at hdist
          exact hdist
        · have h := Complex.abs_re_le_norm (c - u)
          have hre : (c - u).re = 2 - u.re := by simp [hcdef]
          rw [hre, hre12] at h
          have h2 : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
          rw [h2] at h
          exact h
      have him_t : u.im = t := by
        have h1 : (c - u).re = 3 / 2 := by
          simp [hcdef, hre12]
          norm_num
        have h2 : (c - u).im = t - u.im := by simp [hcdef]
        have h3 : ‖c - u‖ ^ 2 = (3 / 2) ^ 2 + (t - u.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
          ring
        rw [hnorm] at h3
        have h4 : (t - u.im) ^ 2 = 0 := by linarith [h3]
        have h5 : t - u.im = 0 := by rwa [sq_eq_zero_iff] at h4
        linarith
      have hu_eq : u = (1 / 2 : ℂ) + t * Complex.I := by
        apply Complex.ext <;> simp [hre12, him_t]
      have hs_u : s - u = (((s.re - 1 / 2 : ℝ)) : ℂ) := by
        rw [hu_eq]
        apply Complex.ext <;> simp [hst]
      have hu_c : u - c = (((-3 / 2 : ℝ)) : ℂ) := by
        rw [hu_eq]
        apply Complex.ext
        · simp [hcdef]
          norm_num
        · simp [hcdef]
      have hs_c : s - c = (((s.re - 2 : ℝ)) : ℂ) := by
        apply Complex.ext
        · simp [hcdef]
        · simp [hcdef, hst]
      have hden : ((3 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c) ≠ 0 := by
        rw [hu_c, hs_c, Complex.conj_ofReal]
        have hval2 : ((3 / 2 : ℝ) : ℂ) ^ 2 - ((-3 / 2 : ℝ) : ℂ) * ((s.re - 2 : ℝ) : ℂ)
            = (((3 / 2) * (s.re - 1 / 2) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hval2]
        exact_mod_cast mul_ne_zero (by norm_num : (3 : ℝ) / 2 ≠ 0) (ne_of_gt hδ)
      have hfactor : (3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c)) = 1 := by
        rw [div_eq_one_iff_eq hden, hs_u, hu_c, hs_c, Complex.conj_ofReal]
        push_cast
        ring
      rw [hfactor, norm_one, Real.log_one, mul_zero]
  have hsum0 : (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖)
        = 0 := by
    calc (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
          * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖)
        = ∑ᶠ _u, (0 : ℝ) := finsum_congr hterm
      _ = 0 := finsum_zero
  rw [hsum0, add_zero] at hval
  have hPhi := re_poissonIntegralHol (R := 3 / 2) (c := c)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic (w := s) hsball
  rw [hPhi] at hval
  -- Lower bound for the circle average: kernel `P` satisfies `0 ≤ P ≤ 3/ε`.
  have hInt1 : CircleIntegrable
      ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖))
      c (3 / 2) := circleIntegrable_re_kernel_mul (by norm_num) hsball hCirc
  have hInt2 : CircleIntegrable
      (fun z => -((3 / ε) * |Real.log ‖DirichletCharacter.LFunction χ z‖|))
      c (3 / 2) := ((CircleIntegrable.abs hCirc).const_smul (a := 3 / ε)).neg
  have hmono : Real.circleAverage
        (fun z => -((3 / ε) * |Real.log ‖DirichletCharacter.LFunction χ z‖|)) c (3 / 2)
      ≤ Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖))
        c (3 / 2) := by
    apply Real.circleAverage_mono hInt2 hInt1
    intro ζ hz
    rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num] at hz
    have hP0 : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ := by
      have hle := le_re_herglotzRieszKernel (c := c) (z := ζ) (w := s) hz hsball
      have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 2 - ‖s - c‖) / ((3 : ℝ) / 2 + ‖s - c‖) :=
        div_nonneg hRsub_pos.le (by rw [hsc_norm]; linarith)
      exact le_trans hnn hle
    have hPle : (Complex.re ∘ herglotzRieszKernel c s) ζ ≤ 3 / ε := by
      have hle := re_herglotzRieszKernel_le (c := c) (z := ζ) (w := s) hz hsball
      exact le_trans hle hPle
    show -((3 / ε) * |Real.log ‖DirichletCharacter.LFunction χ ζ‖|)
      ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ * Real.log ‖DirichletCharacter.LFunction χ ζ‖
    have h1' : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ
          * Real.log ‖DirichletCharacter.LFunction χ ζ‖
        + (Complex.re ∘ herglotzRieszKernel c s) ζ
          * |Real.log ‖DirichletCharacter.LFunction χ ζ‖| := by
      have h := mul_nonneg hP0 (show (0 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ ζ‖
          + |Real.log ‖DirichletCharacter.LFunction χ ζ‖| by
        linarith [neg_abs_le (Real.log ‖DirichletCharacter.LFunction χ ζ‖)])
      rwa [mul_add] at h
    have h2' : (0 : ℝ) ≤ (3 / ε) * |Real.log ‖DirichletCharacter.LFunction χ ζ‖|
        - (Complex.re ∘ herglotzRieszKernel c s) ζ
          * |Real.log ‖DirichletCharacter.LFunction χ ζ‖| := by
      have h := mul_nonneg (show (0 : ℝ) ≤ 3 / ε - (Complex.re ∘ herglotzRieszKernel c s) ζ by
        linarith) (abs_nonneg (Real.log ‖DirichletCharacter.LFunction χ ζ‖))
      rwa [sub_mul] at h
    linarith [h1', h2']
  have havg_abs : Real.circleAverage
        (fun z => |Real.log ‖DirichletCharacter.LFunction χ z‖|) c (3 / 2)
      ≤ (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2)) := by
    have hIntAbs := integral_abs_log_LFunction_le hχ hGRH hC hA hbound (t := t)
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have h := mul_le_mul_of_nonneg_left hIntAbs (inv_nonneg.mpr h2π.le)
    have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2)))
        = (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2)) := by
      rw [show (2 * Real.pi * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2)))
          = (2 * Real.pi) * ((2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2))) from by ring,
        inv_mul_cancel_left₀ (ne_of_gt h2π)]
    rw [h2] at h
    rw [Real.circleAverage_def]
    simp only [smul_eq_mul]
    exact h
  have havg2 : Real.circleAverage
        (fun z => -((3 / ε) * |Real.log ‖DirichletCharacter.LFunction χ z‖|)) c (3 / 2)
      = -((3 / ε) * Real.circleAverage
        (fun z => |Real.log ‖DirichletCharacter.LFunction χ z‖|) c (3 / 2)) := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    ring
  rw [← hval] at hmono
  rw [havg2] at hmono
  have hfin : - Real.log ‖DirichletCharacter.LFunction χ s‖
      ≤ (3 / ε) * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)) := by
    have h3 : (3 / ε) * ((2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)))
        = (3 / ε) * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)) := by ring
    have h4 : -((3 / ε) * ((2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2))))
        ≤ Real.log ‖DirichletCharacter.LFunction χ s‖ :=
      le_trans (neg_le_neg (mul_le_mul_of_nonneg_left havg_abs (by positivity : (0 : ℝ) ≤ 3 / ε))) hmono
    rw [h3] at h4
    linarith [h4]
  exact hfin

/-- Radius-`2` disc zero count with an explicit constant in terms of the
convexity witnesses: the multiplicity-weighted number of zeros of `L` in
`|u - (2+it)| ≤ 2` is `≤ K * log (N(|t|+2))` with
`K = (log (4(2+C)) + A*log(5/2) + A) / log (5/4)`. This is
`interval_zero_count_of_convexity` with the `∃ K` witness exposed, so the
constant is uniform in `t` (needed by the blocker, whose `Cint` must not
depend on `s`). Proof body copied from `interval_zero_count_of_convexity`.
(Stage 0.5.) -/
lemma interval_zero_count_two_explicit {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlogN : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set X : ℝ := (N : ℝ) * (|t| + 5) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    calc (1 : ℝ) ≤ 2 * 5 := by norm_num
      _ ≤ (N : ℝ) * (|t| + 5) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg t])
            (by norm_num) (by positivity)
  have hXrpow : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX1 hA
  set M : ℝ := max 2 (C * X ^ A) with hMdef
  have hM : (1 : ℝ) ≤ M := by
    rw [hMdef]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 5 / 2 := by
      have h := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).re = z.re - 2 := by simp
      rwa [h2] at h
    have him : |z.im - t| ≤ 5 / 2 := by
      have h := Complex.abs_im_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).im = z.im - t := by simp
      rwa [h2] at h
    have hre1 : (-1 : ℝ) ≤ z.re := by
      have h3 := neg_abs_le (z.re - 2)
      linarith
    have him2 : |z.im| ≤ |t| + 5 / 2 := by
      calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |z.im - t| + |t| := abs_add_le _ _
        _ ≤ 5 / 2 + |t| := by linarith [him]
        _ = |t| + 5 / 2 := by ring
    by_cases hz2 : z.re ≤ 2
    · have hb := hbound z hre1 hz2
      have hmono : (N : ℝ) * (|z.im| + 2) ≤ X := by
        rw [hXdef]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [him2, abs_nonneg t]
      have hrpow : ((N : ℝ) * (|z.im| + 2)) ^ A ≤ X ^ A :=
        Real.rpow_le_rpow (by positivity) hmono hA
      calc ‖DirichletCharacter.LFunction χ z‖
          ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A := hb
        _ ≤ C * X ^ A := mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
    · push Not at hz2
      have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ z.re)
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ Real.pi ^ 2 / 6 := hb
        _ ≤ 2 := by
            have hpi : Real.pi ^ 2 ≤ 12 := by
              have h := Real.pi_lt_d2
              have hpos := Real.pi_pos
              nlinarith [h, hpos]
            linarith
        _ ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hcount := divisor_sum_le_of_sup_bound hχ hM hsup
  have h4M : (4 : ℝ) * M ≤ 4 * (2 + C) * X ^ A := by
    rw [hMdef]
    have h1 : (2 : ℝ) ≤ (2 + C) * X ^ A := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * X ^ A :=
            mul_le_mul_of_nonneg_left hXrpow (by norm_num)
        _ ≤ (2 + C) * X ^ A :=
            mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h2 : C * X ^ A ≤ (2 + C) * X ^ A :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h3 := max_le h1 h2
    calc (4 : ℝ) * max 2 (C * X ^ A) ≤ 4 * ((2 + C) * X ^ A) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (2 + C) * X ^ A := by ring
  have hlog4M : Real.log (4 * M) ≤ Real.log (4 * (2 + C) * X ^ A) :=
    Real.log_le_log (by positivity) h4M
  have hlogX : Real.log X ≤ Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) := by
    have hle : X ≤ (5 / 2) * ((N : ℝ) * (|t| + 2)) := by
      rw [hXdef]
      have h1 : (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 := abs_nonneg t
        linarith
      calc (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := h1
        _ = (5 / 2) * ((N : ℝ) * (|t| + 2)) := by ring
    calc Real.log X ≤ Real.log ((5 / 2) * ((N : ℝ) * (|t| + 2))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) :=
          Real.log_mul (by norm_num) (by positivity)
  have hlog4M2 : Real.log (4 * (2 + C) * X ^ A)
      = Real.log (4 * (2 + C)) + A * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  calc ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (5 / 4) := hcount
    _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
          * Real.log ((N : ℝ) * (|t| + 2)) / Real.log (5 / 4) := by
        apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
        calc Real.log (4 * M) ≤ Real.log (4 * (2 + C)) + A * Real.log X := by
              rw [← hlog4M2]; exact hlog4M
          _ ≤ Real.log (4 * (2 + C))
                + A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogX hA)
          _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                * Real.log ((N : ℝ) * (|t| + 2)) := by
              have hc1 : Real.log (4 * (2 + C))
                  ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) := by
                have h0 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
                  apply Real.log_nonneg
                  have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
                  linarith
                calc Real.log (4 * (2 + C)) = Real.log (4 * (2 + C)) * 1 := by ring
                  _ ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN h0
              have hc2 : A * Real.log (5 / 2)
                  ≤ A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2)) := by
                calc A * Real.log (5 / 2) = (A * Real.log (5 / 2)) * 1 := by ring
                  _ ≤ (A * Real.log (5 / 2)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN
                        (mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2)))
              have hc3 : A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)))
                  = A * Real.log (5 / 2)
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hc3]
              have hexp : (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                    * Real.log ((N : ℝ) * (|t| + 2))
                  = Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hexp]
              linarith [hc1, hc2]
    _ = ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
        rw [div_mul_eq_mul_div]

/-- Sup bound for `log ‖L‖` on the small circle `|ζ - s| = 1/2`, from
convexity (for `Re ζ ≤ 2`) and the Dirichlet-series bound (for
`Re ζ > 2`). Points of the circle have `|Im ζ| ≤ |s.im| + 1/2`, so the
log factor grows by at most `log (5/4) ≤ 1`. (Stage 2.) -/
lemma LFunction_log_le_of_convexity_small {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {s : ℂ} (hs1 : (1 : ℝ) / 2 ≤ s.re) (hs2 : s.re ≤ 2)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere s (1 / 2)) :
    Real.log ‖DirichletCharacter.LFunction χ ζ‖
      ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hXpos : (0 : ℝ) < (N : ℝ) * (|s.im| + 2) :=
    mul_pos hNpos (by linarith [abs_nonneg s.im])
  have hCsup : (0 : ℝ) ≤ max (Real.log C) 0 + 2 * A + 1 := by
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  rw [Metric.mem_sphere, dist_eq_norm] at hζ
  have hre : |ζ.re - s.re| ≤ 1 / 2 := by
    have h := Complex.abs_re_le_norm (ζ - s)
    rw [hζ] at h
    have h2 : (ζ - s).re = ζ.re - s.re := by simp
    rwa [h2] at h
  have him : |ζ.im - s.im| ≤ 1 / 2 := by
    have h := Complex.abs_im_le_norm (ζ - s)
    rw [hζ] at h
    have h2 : (ζ - s).im = ζ.im - s.im := by simp
    rwa [h2] at h
  have him2 : |ζ.im| ≤ |s.im| + 1 / 2 := by
    calc |ζ.im| = |(ζ.im - s.im) + s.im| := by rw [sub_add_cancel]
      _ ≤ |ζ.im - s.im| + |s.im| := abs_add_le _ _
      _ ≤ 1 / 2 + |s.im| := by linarith [him]
      _ = |s.im| + 1 / 2 := by ring
  have hre1 : (0 : ℝ) ≤ ζ.re := by
    have h3 := neg_abs_le (ζ.re - s.re)
    linarith [hs1]
  have hre2 : ζ.re ≤ 5 / 2 := by
    have h3 := le_abs_self (ζ.re - s.re)
    linarith [hs2]
  by_cases hle : ζ.re ≤ 2
  · have hb := hbound ζ (by linarith) hle
    have hXle : (N : ℝ) * (|ζ.im| + 2) ≤ (5 / 4) * ((N : ℝ) * (|s.im| + 2)) := by
      have h1 : |ζ.im| + 2 ≤ (5 / 4) * (|s.im| + 2) := by
        have h2 := abs_nonneg s.im
        linarith [him2]
      calc (N : ℝ) * (|ζ.im| + 2) ≤ (N : ℝ) * ((5 / 4) * (|s.im| + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (5 / 4) * ((N : ℝ) * (|s.im| + 2)) := by ring
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      have hCpos : (0 : ℝ) < C := by
        by_contra hc
        push Not at hc
        have hC0 : C = 0 := le_antisymm hc hC
        rw [hC0] at hb
        simp only [zero_mul, norm_le_zero_iff] at hb
        rw [hb, norm_zero] at hLpos
        exact lt_irrefl _ hLpos
      have hrpow : ((N : ℝ) * (|ζ.im| + 2)) ^ A
          ≤ ((5 / 4) * ((N : ℝ) * (|s.im| + 2))) ^ A :=
        Real.rpow_le_rpow (by positivity) hXle hA
      have hle2 : ‖DirichletCharacter.LFunction χ ζ‖
          ≤ C * (((5 / 4) * ((N : ℝ) * (|s.im| + 2))) ^ A) :=
        le_trans hb (mul_le_mul_of_nonneg_left hrpow hC)
      have hlog : Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))) := by
        have h1 := Real.log_le_log hLpos hle2
        rw [Real.log_mul hCpos.ne'
            (Real.rpow_pos_of_pos (show (0:ℝ) < (5/4) * ((N:ℝ) * (|s.im| + 2)) by positivity) A).ne',
          Real.log_rpow (show (0:ℝ) < (5/4) * ((N:ℝ) * (|s.im| + 2)) by positivity),
          Real.log_mul (by norm_num : (5/4:ℝ) ≠ 0) hXpos.ne'] at h1
        exact h1
      have h54 : Real.log (5 / 4) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
        linarith
      have hlogC : Real.log C
          ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        calc Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
          _ = max (Real.log C) 0 * 1 := by ring
          _ ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (le_max_right _ _)
      have hAterm : A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
          ≤ 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        have hle3 : Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))
            ≤ 2 * Real.log ((N : ℝ) * (|s.im| + 2)) := by linarith [h54, hlog1]
        calc A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
            ≤ A * (2 * Real.log ((N : ℝ) * (|s.im| + 2))) :=
              mul_le_mul_of_nonneg_left hle3 hA
          _ = 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) := by ring
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))) := hlog
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
            have h1 : Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
                ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              add_le_add hlogC hAterm
            have h2 : max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|s.im| + 2))
                ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
              have hlogX : (0:ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := by linarith
              nlinarith [hlogX]
            exact le_trans h1 h2
  · push Not at hle
    have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ ζ.re)
    have hpi : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
      have h1 : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
        have ha := Real.pi_lt_d2
        have hb2 := Real.exp_one_gt_d9
        have hc := Real.pi_pos
        nlinarith [ha, hb2, hc, sq_nonneg (Real.pi - 3)]
      calc Real.log (Real.pi ^ 2 / 6) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by positivity) h1
        _ = 1 := Real.log_exp 1
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖ ≤ Real.log (Real.pi ^ 2 / 6) :=
            Real.log_le_log hLpos hb
        _ ≤ 1 := hpi
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) :=
                  mul_le_mul (by linarith [hA, le_max_right (Real.log C) 0]) hlog1
                    (by norm_num) (by linarith [hA, le_max_right (Real.log C) 0])

/-- `∫ |log ‖L‖|` on the small circle `|ζ - s| = 1/2`, from the Jensen
average at `s` (whose zero sum is nonnegative, so the average is at
least `log ‖L χ s‖`) and the lower bound `log_LFunction_ge_of_poisson`.
(Stage 3.) -/
lemma integral_abs_log_LFunction_small {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖DirichletCharacter.LFunction χ
          (circleMap s (1 / 2) θ)‖|
      ≤ (2 * Real.pi * (8 * (max (Real.log C) 0 + 2 * A + 1) + 3 * Real.log 4) / ε)
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases h1 : (1 : ℝ) ≤ s.re
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1) h0
    · push Not at h1
      have h0' : (0 : ℝ) < s.re := by linarith
      have heq : s.re = 1 / 2 := hGRH N χ s h0' h1 h0
      linarith
  have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall s |(1 : ℝ) / 2|) := by
    rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hAn2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  set g : ℝ → ℝ := fun θ => Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ with hgdef
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      s (1 / 2) :=
    (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hInt : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) := hCirc
  have hAbs : IntervalIntegrable (fun θ => |g θ|) MeasureTheory.volume 0 (2 * Real.pi) :=
    CircleIntegrable.abs hCirc
  have hmax_eq : (fun θ => max (g θ) 0) = fun θ => (g θ + |g θ|) / 2 := by
    funext θ
    by_cases h : (0 : ℝ) ≤ g θ
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),
        abs_of_nonpos (le_of_lt (lt_of_not_ge h))]; ring
  have hpos : IntervalIntegrable (fun θ => max (g θ) 0) MeasureTheory.volume 0 (2 * Real.pi) := by
    rw [hmax_eq]
    exact (hInt.add hAbs).div_const 2
  -- Jensen average at `s`.
  have havg := AnalyticOnNhd.circleAverage_log_norm (show (1 : ℝ) / 2 ≠ 0 by norm_num)
    (f := DirichletCharacter.LFunction χ) hAn hLsne
  rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at havg
  rw [Real.circleAverage_def] at havg
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
          * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
        + Real.log ‖DirichletCharacter.LFunction χ s‖) := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  -- The zero sum in the Jensen average is nonnegative.
  have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
        * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall s (1 / 2) := by
        have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))).support
            ⊆ Metric.closedBall s (1 / 2) :=
          (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 huCB]
        simp
      have hlognn : (0:ℝ) ≤ Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹) := by
        have hdist : ‖s - u‖ ≤ 1 / 2 := by
          have h := Metric.mem_closedBall.mp huCB
          rw [dist_eq_norm, norm_sub_rev] at h
          exact h
        have hpos : (0:ℝ) < ‖s - u‖ := by
          rcases eq_or_lt_of_le (norm_nonneg (s - u)) with h0 | hpos
          · exfalso
            have hsu : s = u := by
              have h1 : s - u = 0 := norm_eq_zero.mp h0.symm
              exact sub_eq_zero.mp h1
            have hDs : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall s (1 / 2)) s = 0 := by
              have hmem : s ∈ Metric.closedBall s (1 / 2) := by
                rw [Metric.mem_closedBall, dist_self]; norm_num
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
              have hord : analyticOrderAt (DirichletCharacter.LFunction χ) s = 0 :=
                (AnalyticAt.analyticOrderAt_eq_zero
                  (Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) s)).mpr hLsne
              rw [hord]
              simp
            exact hDu (by rw [← hsu]; exact hDs)
          · exact hpos
        have hle1 : (1:ℝ) ≤ (1 / 2 : ℝ) / ‖s - u‖ := (one_le_div hpos).mpr hdist
        rw [div_eq_mul_inv] at hle1
        exact Real.log_nonneg hle1
      exact mul_nonneg (by exact_mod_cast hDnn) hlognn
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := by
    intro θ _
    have h1 : g θ ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := by
      have hmem : circleMap s (1 / 2) θ ∈ Metric.sphere s (1 / 2) :=
        circleMap_mem_sphere s (by norm_num : (0:ℝ) ≤ 1 / 2) θ
      have h2 := LFunction_log_le_of_convexity_small hχ hC hA hbound
        (by linarith : (1:ℝ)/2 ≤ s.re) hs2 (ζ := circleMap s (1 / 2) θ) hmem
      rw [hst] at h2
      exact h2
    have h2 : (0 : ℝ) ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := mul_nonneg hCsup0 (by linarith)
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (Csup * Real.log ((N:ℝ) * (|t| + 2))) := by
    have h := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 2 * Real.pi by positivity)
      hpos intervalIntegrable_const hpos_le
    rw [intervalIntegral.integral_const] at h
    simpa using h
  have hsplit : (∫ θ in (0:ℝ)..(2 * Real.pi), |g θ|)
      = 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) := by
    have h2 : IntervalIntegrable (fun θ => 2 * max (g θ) 0) MeasureTheory.volume 0 (2 * Real.pi) :=
      hpos.const_mul 2
    calc (∫ θ in (0:ℝ)..(2 * Real.pi), |g θ|)
        = ∫ θ in (0:ℝ)..(2 * Real.pi), (2 * max (g θ) 0 - g θ) := by
          apply intervalIntegral.integral_congr
          intro θ _
          show |g θ| = 2 * max (g θ) 0 - g θ
          by_cases h : (0 : ℝ) ≤ g θ
          · rw [max_eq_left h, abs_of_nonneg h]; ring
          · rw [max_eq_right (le_of_lt (lt_of_not_ge h)),
              abs_of_nonpos (le_of_lt (lt_of_not_ge h))]; ring
      _ = (∫ θ in (0:ℝ)..(2 * Real.pi), 2 * max (g θ) 0)
          - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) :=
          intervalIntegral.integral_sub h2 hInt
      _ = 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
          - (∫ θ in (0:ℝ)..(2 * Real.pi), g θ) := by
          rw [intervalIntegral.integral_const_mul]
  have hlow := log_LFunction_ge_of_poisson hχ hGRH hC hA hbound hε hs1 hs2 hst
  rw [← hCsupdef] at hlow
  rw [hsplit, hIntg]
  have step1 : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖DirichletCharacter.LFunction χ s‖)
      ≤ 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖ := by
    have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
        * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)) :=
      mul_nonneg (by positivity) hsum_nonneg
    linarith [hIntpos, hπsum]
  have step2 : 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖
      ≤ (2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε) * Real.log ((N : ℝ) * (|t| + 2)) := by
    have hεinv : (1:ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have hA : 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
        ≤ (1 / ε) * (4 * Real.pi * Csup * Real.log ((N : ℝ) * (|t| + 2))) := by
      have hA0 : (0:ℝ) ≤ 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2)))) := by
        apply mul_nonneg (by norm_num)
        exact mul_nonneg (by positivity) (mul_nonneg hCsup0 (by linarith))
      calc 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
          = (2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))) * 1 := by ring
        _ ≤ (2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))) * (1 / ε) :=
            mul_le_mul_of_nonneg_left hεinv hA0
        _ = (1 / ε) * (4 * Real.pi * Csup * Real.log ((N : ℝ) * (|t| + 2))) := by ring
    have hB : -(2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖)
        ≤ (1 / ε) * (6 * Real.pi * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2))) := by
      have h := mul_le_mul_of_nonneg_left hlow (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      rw [show (2 * Real.pi) * (- Real.log ‖DirichletCharacter.LFunction χ s‖) = -(2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖) by ring] at h
      have h2 : (2 * Real.pi) * ((3 / ε) * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2)))
          = (1 / ε) * (6 * Real.pi * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2))) := by ring
      rwa [h2] at h
    calc 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
          - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖
        ≤ (1 / ε) * (4 * Real.pi * Csup * Real.log ((N : ℝ) * (|t| + 2)))
          + (1 / ε) * (6 * Real.pi * (2 * Csup + Real.log 4) * Real.log ((N : ℝ) * (|t| + 2))) :=
          add_le_add hA hB
      _ = (2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε) * Real.log ((N : ℝ) * (|t| + 2)) := by ring
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖DirichletCharacter.LFunction χ s‖)
      ≤ 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))))
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ s‖ := step1
    _ ≤ (2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε) * Real.log ((N : ℝ) * (|t| + 2)) := step2

/-- GRH trichotomy for a zero of `L` in the small disc `|u - s| ≤ 1/2`:
if `L χ u = 0` then `u.re = 1/2`. (Stage 4a.) -/
lemma LFunction_zero_re_half_of_mem_ball_small {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) {ε : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) {u : ℂ}
    (hu : u ∈ Metric.closedBall s (1 / 2))
    (hfu : DirichletCharacter.LFunction χ u = 0) : u.re = 1 / 2 := by
  by_cases hle0 : u.re ≤ 0
  · exfalso
    have hge : (1 / 2 + ε : ℝ) ≤ ‖s - u‖ := by
      have h := Complex.abs_re_le_norm (s - u)
      have hre : (s - u).re = s.re - u.re := by simp
      rw [hre] at h
      have habs : |s.re - u.re| = s.re - u.re := abs_of_nonneg (by linarith)
      rw [habs] at h
      linarith
    have hle : ‖s - u‖ ≤ 1 / 2 := by
      have hdist : dist u s ≤ 1 / 2 := Metric.mem_closedBall.mp hu
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact hdist
    linarith
  · by_cases hge1 : (1 : ℝ) ≤ u.re
    · exfalso
      exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge1) hfu
    · push Not at hge1
      have h0 : (0 : ℝ) < u.re := lt_of_not_ge hle0
      exact hGRH N χ u h0 hge1 hfu

/-- The multiplicity-weighted zero count in the small disc `|u - s| ≤ 1/2`
is bounded by the count in the big disc `|u - (2+it)| ≤ 2`, hence by the
explicit constant from `interval_zero_count_two_explicit`. (Stage 4b.) -/
lemma divisor_sum_le_small {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hmonoℤ : (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2) u) := by
    have hfin1 : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2))).support.Finite :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2))).finiteSupport (isCompact_closedBall s (1 / 2))
    have hfin2 : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2)).support.Finite :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2)).finiteSupport
        (isCompact_closedBall (2 + t * Complex.I) 2)
    apply finsum_le_finsum hfin1 hfin2
    intro u
    by_cases hu : u ∈ Metric.closedBall s (1 / 2)
    · have hu2 : u ∈ Metric.closedBall (2 + t * Complex.I) 2 := by
        have h1 : dist u s ≤ 1 / 2 := Metric.mem_closedBall.mp hu
        have h2 : dist s (2 + t * Complex.I) = 2 - s.re := by
          rw [dist_eq_norm]
          have hsc : s - (2 + t * Complex.I) = (((s.re - 2 : ℝ)) : ℂ) := by
            apply Complex.ext <;> simp [hst]
          rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
          ring
        have h3 : dist u (2 + t * Complex.I) ≤ 2 := by
          calc dist u (2 + t * Complex.I) ≤ dist u s + dist s (2 + t * Complex.I) := dist_triangle _ _ _
            _ ≤ 1 / 2 + (2 - s.re) := add_le_add h1 (le_of_eq h2)
            _ ≤ 2 := by linarith
        exact Metric.mem_closedBall.mpr h3
      have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) := by
        intro x _
        exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
      have hA2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) := by
        intro x _
        exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
      have hEq : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u
          = MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + t * Complex.I) 2) u := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu,
          MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
      exact le_of_eq hEq
    · have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u = 0 := by
        rw [MeromorphicOn.divisor_def]
        split_ifs with h
        · exact absurd h.2 hu
        · rfl
      rw [hD0]
      have hD2nn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) u := by
        by_cases hu2 : u ∈ Metric.closedBall (2 + t * Complex.I) 2
        · have hA2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + t * Complex.I) 2) := by
            intro x _
            exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
          simp
        · rw [MeromorphicOn.divisor_def]
          simp [hu2]
      exact hD2nn
  have hmono : ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ) := by
    exact_mod_cast hmonoℤ
  exact le_trans hmono (interval_zero_count_two_explicit hχ hC hA hbound (t := t))

/-- The off-line bound for `(L'/L)(s)` from (B1) on the small disc centred
at `s` itself, radius `1/2`: the kernel is the constant `4·e^{-iθ}`, so
the integral term is bounded by `∫ |log ‖L‖|` on that circle (Stage 3),
and the zero sum is bounded by the count in `|u - s| ≤ 1/2` (Stage 4b).
(Stage 4c, Lemma D.) -/
lemma logDeriv_offLine_small_disc {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ ((4 * (8 * (max (Real.log C) 0 + 2 * A + 1) + 3 * Real.log 4)
          + 3 * ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4)))
          / ε) * Real.log ((N : ℝ) * (|t| + 2)) := by
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  set K2 : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4)
    with hK2def
  have hεne : ε ≠ 0 := ne_of_gt hε
  have h2πne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases h1 : (1 : ℝ) ≤ s.re
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1) h0
    · push Not at h1
      have h0' : (0 : ℝ) < s.re := by linarith
      have heq : s.re = 1 / 2 := hGRH N χ s h0' h1 h0
      linarith
  have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hsball : s ∈ Metric.ball s (1 / 2) := by
    rw [Metric.mem_ball, dist_self]; norm_num
  have hPJ := differentiatedPoissonJensen_proof (R := 1 / 2) (c := s)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hLsne s hsball hLsne
  have hKern : ∀ θ : ℝ,
      2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
          * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s)))
      = 2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2 := by
    intro θ
    have hζ : circleMap s (1 / 2) θ - s = ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      show s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - s = _
      ring
    have hζnorm : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hv : ‖s - s‖ < 1 / 2 := by
      have h := Metric.mem_ball.mp hsball
      rwa [dist_eq_norm] at h
    have hconj : conj (((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        = ((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [mul_assoc (conj (s - s)) ((1 / 2 : ℝ) : ℂ) (Complex.exp (θ * Complex.I)),
      ← hconj, diffPoissonKernel_eq (by norm_num : (0 : ℝ) < 1 / 2) hζnorm hv, hζ]
    simp only [sub_self, sub_zero]
  have hK : ∀ θ : ℝ,
      (Real.log ‖DirichletCharacter.LFunction χ (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
      = (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 1 / 2) (c := s)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  have hIntAbs := integral_abs_log_LFunction_small hχ hGRH hC hA hbound hε hε1 hs1 hs2 hst
  -- Zero-sum bound on the small disc.
  have hZ : ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℂ)
      * (1 / (s - u) + conj (u - s)
        / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖
      ≤ (3 / ε) * (K2 * Real.log ((N : ℝ) * (|t| + 2))) := by
    set D : Function.locallyFinsuppWithin (Metric.closedBall s (1 / 2)) ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) with hDdef
    have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall s (1 / 2))
    have hsupp : (fun u => ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - s)
          / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))).support
        ⊆ hfin.toFinset := by
      intro u hu
      have hu' : ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - s)
            / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))) ≠ 0 :=
        Function.mem_support.mp hu
      rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
      intro hDu0
      exact hu' (by simp [hDu0])
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hβbound : ∀ u ∈ hfin.toFinset,
        ‖1 / (s - u) + conj (u - s)
          / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖ ≤ 3 / ε := by
      intro u hu
      have huD : D u ≠ 0 := by
        have hmem : u ∈ D.support := hfin.mem_toFinset.mp hu
        exact Function.mem_support.mp hmem
      have huCB : u ∈ Metric.closedBall s (1 / 2) :=
        D.supportWithinDomain (hfin.mem_toFinset.mp hu)
      have hfu : DirichletCharacter.LFunction χ u = 0 := by
        by_contra hne'
        have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) := by
          intro x _
          exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
        have hord : analyticOrderAt (DirichletCharacter.LFunction χ) u = 0 :=
          (AnalyticAt.analyticOrderAt_eq_zero (hA u huCB)).mpr hne'
        have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u = 0 := by
          have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB
          rw [hord] at h
          simpa using h
        exact huD (by rw [hDdef]; exact hD0)
      have hre12 : u.re = 1 / 2 :=
        LFunction_zero_re_half_of_mem_ball_small hχ hGRH hε hs1 huCB hfu
      have hsu : ε ≤ ‖s - u‖ := by
        have h := Complex.abs_re_le_norm (s - u)
        have hre : (s - u).re = s.re - u.re := by simp
        rw [hre, hre12] at h
        have habs : |s.re - 1 / 2| = s.re - 1 / 2 := abs_of_nonneg (by linarith)
        rw [habs] at h
        linarith
      have hb1 : ‖1 / (s - u)‖ ≤ 1 / ε := by
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le hε hsu
      have hb2 : ‖conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖
          ≤ 2 := by
        have hss : s - s = 0 := sub_self s
        rw [hss, mul_zero, sub_zero]
        rw [norm_div]
        have hnum : ‖conj (u - s)‖ ≤ 1 / 2 := by
          rw [Complex.norm_conj]
          have hdist : dist u s ≤ 1 / 2 := Metric.mem_closedBall.mp huCB
          rw [dist_eq_norm] at hdist
          exact hdist
        have hden : ‖(((1 / 2 : ℝ) : ℂ)) ^ 2‖ = 1 / 4 := by
          rw [norm_pow]
          have hnorm : ‖(((1 / 2 : ℝ) : ℂ))‖ = 1 / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          rw [hnorm]
          norm_num
        rw [hden]
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 / 4)]
        calc ‖conj (u - s)‖ ≤ 1 / 2 := hnum
          _ = 2 * (1 / 4) := by norm_num
      calc ‖1 / (s - u) + conj (u - s)
              / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖
          ≤ ‖1 / (s - u)‖ + ‖conj (u - s)
              / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖ := norm_add_le _ _
        _ ≤ 1 / ε + 2 := add_le_add hb1 hb2
        _ ≤ 3 / ε := by
            have h1 : (1:ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
            have h2 : (2:ℝ) ≤ 2 / ε := by
              rw [le_div_iff₀ hε]
              have h := mul_le_mul_of_nonneg_left hε1 (by norm_num : (0:ℝ) ≤ 2)
              linarith [h]
            have h3 : (3:ℝ) / ε = 1 / ε + 2 / ε := by
              rw [← add_div]
              norm_num
            rw [h3]
            linarith [h1, h2]
    calc ‖∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - s)
            / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖
        ≤ ∑ u ∈ hfin.toFinset, ‖((D u : ℤ) : ℂ) * (1 / (s - u) + conj (u - s)
            / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖ := norm_sum_le _ _
      _ = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) * ‖1 / (s - u) + conj (u - s)
            / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖ := by
          apply Finset.sum_congr rfl
          intro u _
          rw [norm_mul]
          congr 1
          have hnn : (0 : ℤ) ≤ D u := by
            by_cases huCB : u ∈ Metric.closedBall s (1 / 2)
            · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
              rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
              simp
            · rw [hDdef, MeromorphicOn.divisor_def]
              split_ifs with h
              · exact absurd h.2 huCB
              · exact le_refl 0
          have hcast : (((D u : ℤ) : ℂ)) = (((D u : ℤ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by exact_mod_cast hnn)]
      _ ≤ ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) * (3 / ε) := by
          apply Finset.sum_le_sum
          intro u hu
          have hnn : (0 : ℤ) ≤ D u := by
            by_cases huCB : u ∈ Metric.closedBall s (1 / 2)
            · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
              rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
              simp
            · rw [hDdef, MeromorphicOn.divisor_def]
              split_ifs with h
              · exact absurd h.2 huCB
              · exact le_refl 0
          exact mul_le_mul_of_nonneg_left (hβbound u hu) (by exact_mod_cast hnn)
      _ = (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ)) * (3 / ε) := by
          rw [Finset.sum_mul]
      _ = (∑ᶠ u, ((D u : ℤ) : ℝ)) * (3 / ε) := by
          have h1 : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) :=
            finsum_eq_sum_of_support_subset _ (by
              intro u hu
              have hDu0 : D u ≠ 0 := by
                intro h0
                exact (Function.mem_support.mp hu) (by simp [h0])
              exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
          have h2 : (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ))
              = ((∑ u ∈ hfin.toFinset, D u : ℤ) : ℝ) := by
            rw [Int.cast_sum]
          have h3 : (∑ u ∈ hfin.toFinset, D u : ℤ) = ∑ᶠ u, D u :=
            (finsum_eq_sum_of_support_subset D (by
              intro u hu
              exact hfin.mem_toFinset.mpr hu)).symm
          rw [h1, h2, h3]
      _ ≤ (K2 * Real.log ((N : ℝ) * (|t| + 2))) * (3 / ε) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ))
              ≤ K2 * Real.log ((N : ℝ) * (|t| + 2)) := by
            have h1 : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) :=
              finsum_eq_sum_of_support_subset _ (by
                intro u hu
                have hDu0 : D u ≠ 0 := by
                  intro h0
                  exact (Function.mem_support.mp hu) (by simp [h0])
                exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
            have h2 : (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ))
                = ((∑ u ∈ hfin.toFinset, D u : ℤ) : ℝ) := by
              rw [Int.cast_sum]
            have h3 : (∑ u ∈ hfin.toFinset, D u : ℤ) = ∑ᶠ u, D u :=
              (finsum_eq_sum_of_support_subset D (by
                intro u hu
                exact hfin.mem_toFinset.mpr hu)).symm
            rw [h1, h2, h3, hDdef]
            have hcnt := divisor_sum_le_small hχ hC hA hbound hε hs1 hs2 hst
            exact hcnt
          exact hcntR
      _ = (3 / ε) * (K2 * Real.log ((N : ℝ) * (|t| + 2))) := by ring
  -- Kernel norm on the small disc: `‖2(ζ-s)/(ζ-s)²‖ = 4`.
  have hKnorm : ∀ θ : ℝ, ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
    intro θ
    have hζnorm : ‖circleMap s (1 / 2) θ - s‖ = 1 / 2 := by
      have hζ : circleMap s (1 / 2) θ - s = ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        show s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - s = _
        ring
      rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        = |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖|
          * ‖2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| * 4 := by
          congr 1
          have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [norm_div, norm_mul, h2n, hζnorm, norm_pow, hζnorm]
          norm_num
      _ ≤ 4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| :=
          le_of_eq (by ring)
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      s (1 / 2) := by
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hAbsInt : IntervalIntegrable
      (fun θ => |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖|)
      MeasureTheory.volume 0 (2 * Real.pi) := CircleIntegrable.abs hCirc
  have hA_bound : ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * ((2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε)
          * Real.log ((N : ℝ) * (|t| + 2))) := by
    calc ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _ _
          · apply Filter.Eventually.of_forall
            intro θ _
            exact hKnorm θ
          · exact hAbsInt.const_mul 4
      _ = 4 * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ 4 * ((2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε)
            * Real.log ((N : ℝ) * (|t| + 2))) :=
          mul_le_mul_of_nonneg_left hIntAbs (by norm_num)
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hPJ]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall s (1 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * (4 * ((2 * Real.pi * (8 * Csup + 3 * Real.log 4) / ε)
            * Real.log ((N : ℝ) * (|t| + 2)))
          + 2 * Real.pi * ((3 / ε) * (K2 * Real.log ((N : ℝ) * (|t| + 2))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hA_bound _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) / ε) * Real.log ((N : ℝ) * (|t| + 2)) := by
        field_simp

/-- The (B1) identity on the big disc, in circleMap form: `(L'/L)(s)` is
`(1/2π)` times the big-disc integral plus the zero sum. (Extracted from
`logDeriv_offLine_fixed_eps`.) (Stage 5, helper.) -/
lemma logDeriv_eq_big_integral {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = (1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + t * Complex.I) (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I))
              / (circleMap (2 + t * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + t * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + t * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + t * Complex.I))
                * (s - (2 + t * Complex.I))))) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_contra h0
    by_cases h1 : (1 : ℝ) ≤ s.re
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1) h0
    · push Not at h1
      have h0' : (0 : ℝ) < s.re := by linarith
      have heq : s.re = 1 / 2 := hGRH N χ s h0' h1 h0
      linarith
  have hLcne : DirichletCharacter.LFunction χ c ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    rw [← hcdef] at h
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hsc : ‖s - c‖ ≤ 3 / 2 - ε := by
    calc ‖s - c‖ ≤ |(s - c).re| + |(s - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |s.re - 2| + 0 := by
          have hre : (s - c).re = s.re - 2 := by simp [hcdef]
          have him : (s - c).im = 0 := by simp [hcdef, hst]
          rw [hre, him, abs_zero, add_zero]
      _ = 2 - s.re := by
          rw [abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]; ring
      _ ≤ 3 / 2 - ε := by linarith
  have hsball : s ∈ Metric.ball c (3 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [hsc, hε]
  have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hPJ := differentiatedPoissonJensen_proof (R := 3 / 2) (c := c)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hLcne s hsball hLsne
  have hKern : ∀ θ : ℝ,
      2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
          * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c)))
      = 2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2 := by
    intro θ
    have hζ : circleMap c (3 / 2) θ - c = ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
      show c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - c = _
      ring
    have hζnorm : ‖((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 3 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hv : ‖s - c‖ < 3 / 2 := by
      have h := Metric.mem_ball.mp hsball
      rwa [dist_eq_norm] at h
    have hconj : conj (((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
        = ((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    have h2 : circleMap c (3 / 2) θ - s
        = ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c) := by
      rw [show circleMap c (3 / 2) θ - s = (circleMap c (3 / 2) θ - c) - (s - c) by ring, hζ]
    rw [mul_assoc (conj (s - c)) ((3 / 2 : ℝ) : ℂ) (Complex.exp (θ * Complex.I)),
      ← hconj, diffPoissonKernel_eq (by norm_num : (0 : ℝ) < 3 / 2) hζnorm hv, hζ, h2]
  have hK : ∀ θ : ℝ,
      (Real.log ‖DirichletCharacter.LFunction χ (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
      = (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 3 / 2) (c := c)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  exact hPJ

/-- The full-`ε` integral-term bound (the blocker): the big-disc integral
is `2π·((L'/L)(s) − S_big)` by the helper identity, and both pieces are
`O((1/ε)·log)` — `(L'/L)(s)` by the small-disc bound (Stage 4c) and the
zero sum by `zero_sum_bound`. (Stage 5.) -/
theorem logDerivOffLineBound_full_eps_blocker_proof {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    logDerivOffLineBound_full_eps_blocker hχ hGRH := by
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  set K2 : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4)
    with hK2def
  set Kcount : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3)
    with hKcountdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  have hK20 : (0 : ℝ) ≤ K2 := by
    rw [hK2def]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  have hKcount0 : (0 : ℝ) ≤ Kcount := by
    rw [hKcountdef]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 3))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨2 * Real.pi * (4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) + 4 * Real.pi * Kcount,
    by
      have h1 : (0:ℝ) ≤ 4 * (8 * Csup + 3 * Real.log 4) + 3 * K2 := by linarith [hCsup0, hlog4, hK20]
      have h2 : (0:ℝ) ≤ 2 * Real.pi * (4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) :=
        mul_nonneg (by positivity) h1
      have h3 : (0:ℝ) ≤ 4 * Real.pi * Kcount := mul_nonneg (by positivity) hKcount0
      linarith [h2, h3],
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  have hD := logDeriv_offLine_small_disc hχ hGRH hC hA hbound hε hε1 hs1 hs2 (t := s.im) rfl
  have hZ := zero_sum_bound hχ hGRH hC hA hbound hε hs1 hs2 (t := s.im) rfl
  have hhelp := logDeriv_eq_big_integral hχ hGRH hε hs1 hs2 (t := s.im) rfl
  have hnorm2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hI : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
          * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
            / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
      = (2 * Real.pi : ℂ) * (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
        - (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I)))) := by
    have h2πC : ((2 : ℂ) * Real.pi) ≠ 0 := by
      apply mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have hmul : (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℂ)
          * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
              (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
                * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                  / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))))
        = (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                * (s - (2 + s.im * Complex.I)))) := by
      rw [show (1 / (2 * Real.pi) : ℂ) = (2 * Real.pi : ℂ)⁻¹ from one_div _,
        ← mul_assoc, mul_inv_cancel₀ h2πC, one_mul]
    have h2 := congrArg (fun x : ℂ => (2 * Real.pi : ℂ) * x) hhelp
    rw [hmul] at h2
    exact eq_sub_iff_add_eq.mpr h2.symm
  rw [hI]
  calc ‖(2 * Real.pi : ℂ) * (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
        - (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖
      ≤ ‖(2 * Real.pi : ℂ) * (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)‖
        + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖ := norm_sub_le _ _
    _ = 2 * Real.pi * ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖ := by
        rw [norm_mul, hnorm2π, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (((4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) / ε)
            * Real.log ((N : ℝ) * (|s.im| + 2)))
        + 2 * Real.pi * ((2 / ε) * (Kcount * Real.log ((N : ℝ) * (|s.im| + 2)))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hD (by positivity)
        · exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((2 * Real.pi * (4 * (8 * Csup + 3 * Real.log 4) + 3 * K2) + 4 * Real.pi * Kcount) / ε)
        * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        field_simp
        ring

/-- Full (B): the off-line bound `logDerivOffLineBound χ` for all
`ε ∈ (0,1]`, from the blocker (Stage 5) plus the helper identity and
`zero_sum_bound`, upgrading `log` to `log²` via `log ≥ 1`. -/
theorem logDeriv_offLine_of_circle_bound {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    logDerivOffLineBound χ := by
  obtain ⟨Cint, hCint0, hCint⟩ := logDerivOffLineBound_full_eps_blocker_proof hχ hGRH
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ
  set Kcount : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 3)
    with hKcountdef
  have hKcount0 : (0 : ℝ) ≤ Kcount := by
    rw [hKcountdef]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 3))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  refine ⟨Cint / (2 * Real.pi) + 2 * Kcount,
    by
      have h1 : (0:ℝ) ≤ Cint / (2 * Real.pi) := div_nonneg hCint0 (by positivity)
      have h2 : (0:ℝ) ≤ 2 * Kcount := mul_nonneg (by norm_num) hKcount0
      linarith,
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε
  have h2πne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  have hhelp := logDeriv_eq_big_integral hχ hGRH hε hs1 hs2 (t := s.im) rfl
  have hI := hCint ε hε hε1 s hs1 hs2
  have hZ := zero_sum_bound hχ hGRH hC hA hbound hε hs1 hs2 (t := s.im) rfl
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hhelp]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
              / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                * (s - (2 + s.im * Complex.I)))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                * (s - (2 + s.im * Complex.I))))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                * (s - (2 + s.im * Complex.I))))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * ((Cint / ε) * Real.log ((N : ℝ) * (|s.im| + 2))
          + 2 * Real.pi * ((2 / ε) * (Kcount * Real.log ((N : ℝ) * (|s.im| + 2))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hI _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((Cint / (2 * Real.pi) + 2 * Kcount) / ε) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        field_simp
    _ ≤ ((Cint / (2 * Real.pi) + 2 * Kcount) / ε) * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by
          have h1 : (0:ℝ) ≤ Cint / (2 * Real.pi) := div_nonneg hCint0 (by positivity)
          have h2 : (0:ℝ) ≤ 2 * Kcount := mul_nonneg (by norm_num) hKcount0
          have h3 : (0:ℝ) ≤ (Cint / (2 * Real.pi) + 2 * Kcount) / ε := by
            apply div_nonneg _ (by linarith)
            linarith
          exact h3)
        calc Real.log ((N : ℝ) * (|s.im| + 2))
            = Real.log ((N : ℝ) * (|s.im| + 2)) * 1 := by ring
          _ ≤ Real.log ((N : ℝ) * (|s.im| + 2)) * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (by linarith)
          _ = (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by ring


#print axioms ExplicitFormulaCore.LFunction_norm_ge_quarter_of_re_eq_two
#print axioms ExplicitFormulaCore.divisor_sum_le_of_sup_bound
#print axioms ExplicitFormulaCore.digamma_norm_le_of_quarter_re
#print axioms ExplicitFormulaCore.hasDerivAt_Gammaℝ
#print axioms ExplicitFormulaCore.Gammaℝ_logDeriv_eq
#print axioms ExplicitFormulaCore.gammaFactor_logDeriv_eq_of_even
#print axioms ExplicitFormulaCore.gammaFactor_logDeriv_eq_of_odd
#print axioms ExplicitFormulaCore.gammaFactor_logDeriv_bound
#print axioms ExplicitFormulaCore.logDeriv_LFunction_eq_logDeriv_completed_sub_gamma
#print axioms ExplicitFormulaCore.one_le_log_N_add_two
#print axioms ExplicitFormulaCore.interval_zero_count_of_convexity
#print axioms ExplicitFormulaCore.logDeriv_offLine_of_completed_bound
#print axioms ExplicitFormulaCore.LFunction_log_le_of_convexity
#print axioms ExplicitFormulaCore.circleAverage_log_LFunction_eq
#print axioms ExplicitFormulaCore.integral_abs_log_LFunction_le
#print axioms ExplicitFormulaCore.LFunction_zero_re_half_of_mem_ball
#print axioms ExplicitFormulaCore.LFunction_eq_zero_of_divisor_ne_zero
#print axioms ExplicitFormulaCore.interval_zero_count_three_half
#print axioms ExplicitFormulaCore.diffPoissonKernel_norm_le
#print axioms ExplicitFormulaCore.zero_sum_bound
#print axioms ExplicitFormulaCore.logDeriv_offLine_fixed_eps
#print axioms ExplicitFormulaCore.log_LFunction_ge_of_poisson
#print axioms ExplicitFormulaCore.interval_zero_count_two_explicit
#print axioms ExplicitFormulaCore.LFunction_log_le_of_convexity_small
#print axioms ExplicitFormulaCore.integral_abs_log_LFunction_small
#print axioms ExplicitFormulaCore.LFunction_zero_re_half_of_mem_ball_small
#print axioms ExplicitFormulaCore.divisor_sum_le_small
#print axioms ExplicitFormulaCore.logDeriv_offLine_small_disc
#print axioms ExplicitFormulaCore.logDeriv_eq_big_integral
#print axioms ExplicitFormulaCore.logDerivOffLineBound_full_eps_blocker_proof
#print axioms ExplicitFormulaCore.logDeriv_offLine_of_circle_bound

end ExplicitFormulaCore
