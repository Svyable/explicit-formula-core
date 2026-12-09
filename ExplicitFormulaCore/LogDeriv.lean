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
`logDeriv_offLine_of_circle_bound`: GRH + the digamma bound (A, proved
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
  count, conditional on the convexity bound (B2) below.

Exact remaining blockers, stated as `Prop` definitions (not proved):

* (B1) `differentiatedPoissonJensen` — the differentiated
  Poisson–Jensen formula for analytic functions on a disc. Mathlib has
  Jensen's formula and the Poisson kernel, but no differentiated
  version and no Hadamard product.
* (B2) `LFunctionConvexityBound` — the convexity bound for `L` in the
  strip `-1 ≤ Re z ≤ 2`. Its proof needs the sharp gamma ratio
  (Stirling-grade: `|L(-1+it)| ≪ (N|t|)^{3/2}`), which does not follow
  from the crude digamma integral — the `log Γ` difference along the
  segment needs the cancellation in the digamma series (see §11 of
  `research/E-TRACE.md`). This is the deepest remaining analytic input:
  without it there is no short-interval zero count, and without the
  count the zero sum in (B1) cannot be bounded in the small shells.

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

/-- (B2) Convexity bound for `L` in the strip (BLOCKER, not proved):
`‖L(χ, z)‖ ≤ C * (N(|Im z|+2))^A` for `-1 ≤ Re z ≤ 2`. The proof needs
the sharp gamma ratio (Stirling-grade), which is the deepest remaining
analytic input; see the file header and E-TRACE §11. -/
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

/-- (B1) Differentiated Poisson–Jensen formula (BLOCKER, not proved).
For `f` analytic on the closed disc of radius `R` about `c`, `f c ≠ 0`,
and `z` strictly inside the disc with `f z ≠ 0`, the logarithmic
derivative at `z` is the circle integral of `log|f|` against the
differentiated Poisson kernel plus the zero sum. The kernel is `2 ∂/∂z`
of the Poisson kernel `P(z,θ) = (R²-|z-c|²)/|R e^{iθ}-(z-c)|²`, namely
`2(R² - conj(z-c)·R·e^{iθ}) / ((R·e^{iθ}-(z-c))²·(R·e^{-iθ}-conj(z-c)))`;
the zero sum is over the divisor (with multiplicity), each zero `u`
contributing `1/(z-u) + conj(u-c)/(R²-conj(u-c)(z-c))`. -/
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

end ExplicitFormulaCore
