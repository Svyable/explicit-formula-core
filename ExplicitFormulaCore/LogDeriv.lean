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
  count, conditional on the convexity bound (B2), now proved below for
  `χ ≠ 1`, so (D1) is unconditional for `χ ≠ 1` once fed the bound.
* (B2) `LFunctionConvexityBound_of_ne_one` — the convexity bound for `L`
  in the strip, for every `χ ≠ 1` (C = 8·∏_{p|N}(1+p), A = 7/2), via the
  sharp gamma ratio from the reflection formula, three-lines on
  `L·(z+2)^(-3/2)`, and the primitive-character reduction; the def is
  false for `χ = 1` (`not_LFunctionConvexityBound_one`, pole at `s = 1`).

Exact remaining blocker, stated as a `Prop` definition (not proved):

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
