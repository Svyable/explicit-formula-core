import ExplicitFormulaCore.LeftHalfPlane

/-!
# Explicit-formula core — the ζ left-half-plane log-derivative bound (3CORE-3, burner B1, Dec 9, 2026)

Status: see `research/E-TRACE-3CORE3-ZLHP.md`.

Target: the first two clauses of `zetaLogDerivLeftHalfPlaneBound` (Gζ)
in `ZetaResidue.lean`: the vertical bound with `M` INSIDE the logarithm,
`‖(ζ'/ζ)(-(M+1/2)+it)‖ ≤ C·(log (M+|t|+2))²`, plus nonvanishing of `ζ`
on those lines. The third clause (horizontal, `Tₙ` sequence) is another
burner's job.

Route: mirror `LeftHalfPlane.lean`'s
`logDerivLeftHalfPlaneVerticalBound_of_primitive` at `χ = 1`, `N = 1`.
All of Stage A/B there is χ-general (`NeZero N` only) and is imported,
not copied. The pieces that genuinely need `χ ≠ 1` or `2 ≤ N` are
re-proved for ζ here:

* `zeta_logDeriv_bound_of_three_halves_le_re` — the Dirichlet-series
  bound at `Re ≥ 3/2`; the `hχ : χ ≠ 1` hypothesis of the original was
  unused (linter warning in E-TRACE-LHP §4), so it is simply dropped.
* `zetaGammaFactor_logDeriv_bound_of_line` — the gamma-factor bound,
  with the log taken at the literal `2`, i.e. `L := log (2*(M+|t|+2))`,
  so `1 ≤ L` and `log π ≤ L` hold at `N = 1`. The final conversion
  `L = log 2 + L₀ ≤ 2*L₀` costs a factor 4 in the constant.
* `zetaCompletedLogDeriv_FE` — the FE log-derivative, proved by
  differentiating `ξ(1-s) = ξ(s)` (`completedLFunction_modOne_eq` +
  `completedRiemannZeta_one_sub`) at `s = 1-u`, using the pointwise
  `differentiableAt_completedLFunction` (needs only `s ≠ 0`, `s ≠ 1`).
* `zetaLFunction_ne_zero_of_line` — nonvanishing via `ξ(u) = ξ(1-u)`,
  `L(v) ≠ 0` at `Re ≥ 3/2` (`LFunction_ne_zero_of_one_le_re`, `Or.inr`
  branch), and gamma-factor nonvanishing. No root-number argument is
  needed (`W(1) = 1` is never used).

GRH enters nowhere: the vertical bound is unconditional (FE + Dirichlet
series). No `sorry` / `admit` / `axiom` in this file.
-/

namespace ExplicitFormulaCore

open Filter Topology

/-! ## Log helpers at N = 1 (log taken at the literal 2) -/

/-- `4 ≤ 2*(M+|t|+2)` (used to show the ζ log is `≥ 1`). -/
lemma four_le_two_mul_M_add_two {M : ℕ} {t : ℝ} :
    (4 : ℝ) ≤ 2 * ((M : ℝ) + |t| + 2) := by
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  linarith

/-- The ζ log is `≥ 1`. -/
lemma one_le_log_two_M_add_two {M : ℕ} {t : ℝ} :
    (1 : ℝ) ≤ Real.log (2 * ((M : ℝ) + |t| + 2)) := by
  have hlog4 := Real.log_le_log (show (0 : ℝ) < 4 by norm_num)
    (four_le_two_mul_M_add_two (M := M) (t := t))
  have h1 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- `log π` is absorbed by the ζ log. -/
lemma log_pi_le_log_two_M_add_two {M : ℕ} {t : ℝ} :
    Real.log Real.pi ≤ Real.log (2 * ((M : ℝ) + |t| + 2)) := by
  apply Real.log_le_log Real.pi_pos
  calc Real.pi ≤ 4 := Real.pi_lt_four.le
    _ ≤ 2 * ((M : ℝ) + |t| + 2) := four_le_two_mul_M_add_two

/-! ## Dirichlet-series bound at `Re ≥ 3/2` for ζ -/

/-- The `(ζ'/ζ)` bound at `Re v ≥ 3/2`, via the von Mangoldt Dirichlet
series: `‖(ζ'/ζ)(v)‖ ≤ ∑' n, Λ(n)/n^{3/2}`. Copy of
`logDeriv_bound_of_three_halves_le_re` at `χ = 1` with the (unused)
`hχ : χ ≠ 1` hypothesis dropped; `neg_logDeriv_LFunction_eq` is χ-general. -/
lemma zeta_logDeriv_bound_of_three_halves_le_re {v : ℂ} (hv : (3 : ℝ) / 2 ≤ v.re) :
    ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hv1 : (1 : ℝ) < v.re := by linarith
  have hneg := neg_logDeriv_LFunction_eq (1 : DirichletCharacter ℂ 1) hv1
  have h1 : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v
      = -LSeries ((fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v := by
    rw [neg_div] at hneg
    rw [← hneg, neg_neg]
  rw [h1, norm_neg]
  show ‖∑' n, LSeries.term ((fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ))
      * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖
    ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hterm : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [LSeries.term_def, Real.zero_rpow (show (3 : ℝ) / 2 ≠ 0 by norm_num)]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      simp only [LSeries.term_def, hn0, ite_false, Pi.mul_apply]
      rw [norm_div]
      have hnormpow : ‖(n : ℂ) ^ v‖ = (n : ℝ) ^ v.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      rw [hnormpow]
      have hχn : ‖((1 : DirichletCharacter ℂ 1) n : ℂ)
            * (ArithmeticFunction.vonMangoldt n : ℂ)‖
          ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ‖((1 : DirichletCharacter ℂ 1) n : ℂ)‖
              * (ArithmeticFunction.vonMangoldt n : ℝ)
            ≤ 1 * (ArithmeticFunction.vonMangoldt n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) n)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = (ArithmeticFunction.vonMangoldt n : ℝ) := one_mul _
      calc ‖((1 : DirichletCharacter ℂ 1) n : ℂ)
              * (ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ v.re
          ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ v.re :=
            div_le_div_of_nonneg_right hχn (Real.rpow_nonneg hnpos.le _)
        _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
            apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_pos_of_pos hnpos _)
            exact Real.rpow_le_rpow_of_exponent_le hn1 hv
  have hsumterm0 : Summable (fun n : ℕ => LSeries.term
        ((fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n) :=
    Summable.of_norm_bounded summable_vonMangoldt_div_rpow hterm
  have hsumterm : Summable (fun n : ℕ => ‖LSeries.term
        ((fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖) := hsumterm0.norm
  refine le_trans (norm_tsum_le_tsum_norm hsumterm) ?_
  exact Summable.tsum_le_tsum hterm hsumterm summable_vonMangoldt_div_rpow

/-! ## Gamma-factor log-derivative bound for ζ -/

/-- The gamma-factor log-derivative on the half-integer line and on its
functional-equation mirror, for `χ = 1`: both are
`O(log (2*(M+|t|+2)))`. Copy of `gammaFactor_logDeriv_bound_of_line`
with the log taken at the literal `2` (the `2 ≤ N` hypothesis of the
original fails at `N = 1`); every `O(log)` absorption is re-derived
with the `N = 1` constants. -/
lemma zetaGammaFactor_logDeriv_bound_of_line :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1))
          (-(M + 1 / 2 : ℝ) + t * Complex.I)
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)
            (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ K * Real.log (2 * ((M : ℝ) + |t| + 2)) ∧
      ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1))
          (1 - (-(M + 1 / 2 : ℝ) + t * Complex.I))
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)
            (1 - (-(M + 1 / 2 : ℝ) + t * Complex.I))‖
        ≤ K * Real.log (2 * ((M : ℝ) + |t| + 2)) := by
  obtain ⟨Cq, hCq0, hCq⟩ := digamma_norm_le_of_quarter_re
  refine ⟨(1 + Cq + Real.pi) / 2, by linarith [hCq0, Real.pi_pos], fun M t => ?_⟩
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  set u : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hu
  set v : ℂ := 1 - u with hv
  set L : ℝ := Real.log (2 * ((M : ℝ) + |t| + 2)) with hL
  have hL1 : (1 : ℝ) ≤ L := one_le_log_two_M_add_two
  have hlogpi : Real.log Real.pi ≤ L := log_pi_le_log_two_M_add_two
  have hlogpi_pos : (0 : ℝ) < Real.log Real.pi :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have hu_re : u.re = -(M + 1 / 2 : ℝ) := by
    rw [hu]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero]
  have hv_re : v.re = (M : ℝ) + 3 / 2 := by
    have h1 : v.re = 1 - u.re := by simp [hv]
    rw [h1, hu_re]; ring
  have hu_norm : ‖u‖ ≤ (M : ℝ) + |t| + 1 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im u
    rw [hu_re] at h
    have him : u.im = t := by simp [hu]
    rw [him] at h
    rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (M : ℝ) + 1 / 2)] at h
    linarith
  have hv_norm : ‖v‖ ≤ (M : ℝ) + |t| + 3 / 2 := by
    calc ‖v‖ = ‖1 - u‖ := by rw [hv]
      _ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ := by rw [norm_one]
      _ ≤ 1 + ((M : ℝ) + |t| + 1 / 2) := by linarith [hu_norm]
      _ = (M : ℝ) + |t| + 3 / 2 := by ring
  have key : ∀ w : ℂ, (1 : ℝ) / 4 ≤ w.re → ‖w‖ ≤ (M : ℝ) + |t| + 2 →
      ‖Complex.digamma w‖ ≤ Cq * L := by
    intro w hw1 hw2
    calc ‖Complex.digamma w‖ ≤ Cq * Real.log (2 + ‖w‖) := hCq w hw1
      _ ≤ Cq * L := mul_le_mul_of_nonneg_left (by
          apply Real.log_le_log (by positivity)
          calc (2 : ℝ) + ‖w‖ ≤ 2 + ((M : ℝ) + |t| + 2) := by linarith
            _ = (M : ℝ) + |t| + 4 := by ring
            _ ≤ 2 * ((M : ℝ) + |t| + 2) := by linarith) hCq0
  have h14 : (1 - u / 2).re = (M : ℝ) / 2 + 5 / 4 := by
    have h1 : (1 - u / 2).re = 1 - (u / 2).re := by simp
    have h2 : (u / 2).re = u.re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    rw [h1, h2, hu_re]; ring
  have h13 : (1 - (u + 1) / 2).re = (M : ℝ) / 2 + 3 / 4 := by
    have h1 : (1 - (u + 1) / 2).re = 1 - ((u + 1) / 2).re := by simp
    have h2 : ((u + 1) / 2).re = (u.re + 1) / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.one_re]
    rw [h1, h2, hu_re]; ring
  have hψu2 : ‖Complex.digamma (u / 2)‖ ≤ (Cq + Real.pi) * L := by
    have hne1 : ∀ m : ℕ, u / 2 ≠ -(m : ℂ) :=
      line_div_two_ne_neg_nat (M := M) (t := t)
    have hne2 : ∀ m : ℕ, (1 - u / 2) ≠ -(m : ℂ) := by
      intro m h
      have hre := congrArg Complex.re h
      have h3 : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
      rw [h3, h14] at hre
      have hm : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      linarith
    have hsin : Complex.sin (Real.pi * (u / 2)) ≠ 0 :=
      sin_pi_div_two_ne_zero_of_line (M := M) (t := t)
    have hrefl := digamma_reflection hne1 hne2 hsin
    have hψeq : Complex.digamma (u / 2)
        = Complex.digamma (1 - u / 2)
          - (Real.pi : ℂ) * Complex.cos (Real.pi * (u / 2))
            / Complex.sin (Real.pi * (u / 2)) := by
      linear_combination -hrefl
    have hψ1 : ‖Complex.digamma (1 - u / 2)‖ ≤ Cq * L := by
      apply key
      · rw [h14]; linarith
      · have h1 : (1 : ℂ) - u / 2 = (2 - u) / 2 := by ring
        have hnorm1 : ‖1 - u / 2‖ ≤ (M : ℝ) + |t| + 2 := by
          rw [h1]
          have h2 : ‖(2 - u) / 2‖ = ‖2 - u‖ / 2 := by rw [norm_div, h2n]
          rw [h2]
          have h3 : ‖(2 : ℂ) - u‖ ≤ ‖(2 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
          have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
          linarith [h3, h4, hu_norm]
        exact hnorm1
    have hcot : ‖(Real.pi : ℂ) * Complex.cos (Real.pi * (u / 2))
          / Complex.sin (Real.pi * (u / 2))‖ = Real.pi := by
      have h := norm_cot_pi_eq_one (sin_sq_pi_of_cos_two_mul_re_eq_zero
        (cos_two_pi_re_div_two_of_line (M := M) (t := t)))
      calc ‖(Real.pi : ℂ) * Complex.cos (Real.pi * (u / 2))
              / Complex.sin (Real.pi * (u / 2))‖
          = ‖(Real.pi : ℂ)‖ * ‖Complex.cos (Real.pi * (u / 2))
              / Complex.sin (Real.pi * (u / 2))‖ := by
            rw [mul_div_assoc, norm_mul]
        _ = Real.pi * 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, h]
        _ = Real.pi := mul_one _
    rw [hψeq]
    calc ‖Complex.digamma (1 - u / 2)
            - (Real.pi : ℂ) * Complex.cos (Real.pi * (u / 2))
              / Complex.sin (Real.pi * (u / 2))‖
        ≤ ‖Complex.digamma (1 - u / 2)‖
          + ‖(Real.pi : ℂ) * Complex.cos (Real.pi * (u / 2))
            / Complex.sin (Real.pi * (u / 2))‖ := norm_sub_le _ _
      _ ≤ Cq * L + Real.pi := add_le_add hψ1 (le_of_eq hcot)
      _ ≤ (Cq + Real.pi) * L := by
          have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
          have h1 : Real.pi ≤ Real.pi * L := by
            calc Real.pi = Real.pi * 1 := by ring
              _ ≤ Real.pi * L := mul_le_mul_of_nonneg_left hL1 hπ
          linarith
  have hψu1 : ‖Complex.digamma ((u + 1) / 2)‖ ≤ (Cq + Real.pi) * L := by
    have hne1 : ∀ m : ℕ, (u + 1) / 2 ≠ -(m : ℂ) :=
      line_add_one_div_two_ne_neg_nat (M := M) (t := t)
    have hne2 : ∀ m : ℕ, (1 - (u + 1) / 2) ≠ -(m : ℂ) := by
      intro m h
      have hre := congrArg Complex.re h
      have h3 : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
      rw [h3, h13] at hre
      have hm : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      linarith
    have hsin : Complex.sin (Real.pi * ((u + 1) / 2)) ≠ 0 :=
      sin_pi_add_one_div_two_ne_zero_of_line (M := M) (t := t)
    have hrefl := digamma_reflection hne1 hne2 hsin
    have hψeq : Complex.digamma ((u + 1) / 2)
        = Complex.digamma (1 - (u + 1) / 2)
          - (Real.pi : ℂ) * Complex.cos (Real.pi * ((u + 1) / 2))
            / Complex.sin (Real.pi * ((u + 1) / 2)) := by
      linear_combination -hrefl
    have hψ1 : ‖Complex.digamma (1 - (u + 1) / 2)‖ ≤ Cq * L := by
      apply key
      · rw [h13]; linarith
      · have h1 : (1 : ℂ) - (u + 1) / 2 = v / 2 := by rw [hv]; ring
        have hnorm1 : ‖1 - (u + 1) / 2‖ ≤ (M : ℝ) + |t| + 2 := by
          rw [h1]
          have h2 : ‖v / 2‖ = ‖v‖ / 2 := by rw [norm_div, h2n]
          rw [h2]
          linarith [hv_norm]
        exact hnorm1
    have hcot : ‖(Real.pi : ℂ) * Complex.cos (Real.pi * ((u + 1) / 2))
          / Complex.sin (Real.pi * ((u + 1) / 2))‖ = Real.pi := by
      have h := norm_cot_pi_eq_one (sin_sq_pi_of_cos_two_mul_re_eq_zero
        (cos_two_pi_re_add_one_div_two_of_line (M := M) (t := t)))
      calc ‖(Real.pi : ℂ) * Complex.cos (Real.pi * ((u + 1) / 2))
              / Complex.sin (Real.pi * ((u + 1) / 2))‖
          = ‖(Real.pi : ℂ)‖ * ‖Complex.cos (Real.pi * ((u + 1) / 2))
              / Complex.sin (Real.pi * ((u + 1) / 2))‖ := by
            rw [mul_div_assoc, norm_mul]
        _ = Real.pi * 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, h]
        _ = Real.pi := mul_one _
    rw [hψeq]
    calc ‖Complex.digamma (1 - (u + 1) / 2)
            - (Real.pi : ℂ) * Complex.cos (Real.pi * ((u + 1) / 2))
              / Complex.sin (Real.pi * ((u + 1) / 2))‖
        ≤ ‖Complex.digamma (1 - (u + 1) / 2)‖
          + ‖(Real.pi : ℂ) * Complex.cos (Real.pi * ((u + 1) / 2))
            / Complex.sin (Real.pi * ((u + 1) / 2))‖ := norm_sub_le _ _
      _ ≤ Cq * L + Real.pi := add_le_add hψ1 (le_of_eq hcot)
      _ ≤ (Cq + Real.pi) * L := by
          have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
          have h1 : Real.pi ≤ Real.pi * L := by
            calc Real.pi = Real.pi * 1 := by ring
              _ ≤ Real.pi * L := mul_le_mul_of_nonneg_left hL1 hπ
          linarith
  have hψv2 : ‖Complex.digamma (v / 2)‖ ≤ Cq * L := by
    apply key
    · have h1 : (v / 2).re = v.re / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
      rw [h1, hv_re]; linarith
    · have h1 : ‖v / 2‖ = ‖v‖ / 2 := by rw [norm_div, h2n]
      rw [h1]; linarith [hv_norm]
  have hψv1 : ‖Complex.digamma ((v + 1) / 2)‖ ≤ Cq * L := by
    apply key
    · have h1 : ((v + 1) / 2).re = (v.re + 1) / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
        simp only [Complex.add_re, Complex.one_re]
      rw [h1, hv_re]; linarith
    · have h1 : ‖(v + 1) / 2‖ ≤ (‖v‖ + 1) / 2 := by
        calc ‖(v + 1) / 2‖ = ‖v + 1‖ / 2 := by rw [norm_div, h2n]
          _ ≤ (‖v‖ + ‖(1 : ℂ)‖) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact norm_add_le _ _
          _ = (‖v‖ + 1) / 2 := by rw [norm_one]
      linarith [h1, hv_norm]
  refine ⟨?_, ?_⟩
  · rcases (1 : DirichletCharacter ℂ 1).even_or_odd with hχe | hχo
    · rw [gammaFactor_logDeriv_eq_of_even_of_ne hχe
        (line_div_two_ne_neg_nat (M := M) (t := t))]
      calc ‖-(Real.log Real.pi) / 2 + Complex.digamma (u / 2) / 2‖
          ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (u / 2) / 2‖ :=
            norm_add_le _ _
        _ = Real.log Real.pi / 2 + ‖Complex.digamma (u / 2)‖ / 2 := by
            congr 1
            · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hlogpi_pos, h2n]
            · rw [norm_div, h2n]
        _ ≤ L / 2 + (Cq + Real.pi) * L / 2 := by
            apply add_le_add _ _
            · linarith [hlogpi]
            · linarith [hψu2]
        _ = ((1 + Cq + Real.pi) / 2) * L := by ring
    · rw [gammaFactor_logDeriv_eq_of_odd_of_ne hχo
        (line_add_one_div_two_ne_neg_nat (M := M) (t := t))]
      calc ‖-(Real.log Real.pi) / 2 + Complex.digamma ((u + 1) / 2) / 2‖
          ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma ((u + 1) / 2) / 2‖ :=
            norm_add_le _ _
        _ = Real.log Real.pi / 2 + ‖Complex.digamma ((u + 1) / 2)‖ / 2 := by
            congr 1
            · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hlogpi_pos, h2n]
            · rw [norm_div, h2n]
        _ ≤ L / 2 + (Cq + Real.pi) * L / 2 := by
            apply add_le_add _ _
            · linarith [hlogpi]
            · linarith [hψu1]
        _ = ((1 + Cq + Real.pi) / 2) * L := by ring
  · rcases (1 : DirichletCharacter ℂ 1).even_or_odd with hχe | hχo
    · rw [gammaFactor_logDeriv_eq_of_even_of_ne hχe
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : (v / 2).re = v.re / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
          rw [h1, hv_re]; linarith) m)]
      calc ‖-(Real.log Real.pi) / 2 + Complex.digamma (v / 2) / 2‖
          ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (v / 2) / 2‖ :=
            norm_add_le _ _
        _ = Real.log Real.pi / 2 + ‖Complex.digamma (v / 2)‖ / 2 := by
            congr 1
            · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hlogpi_pos, h2n]
            · rw [norm_div, h2n]
        _ ≤ L / 2 + Cq * L / 2 := by
            apply add_le_add _ _
            · linarith [hlogpi]
            · linarith [hψv2]
        _ ≤ ((1 + Cq + Real.pi) / 2) * L := by
            have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
            have hL0 : (0 : ℝ) ≤ L := by linarith
            have h1 : (0 : ℝ) ≤ Real.pi * L / 2 :=
              div_nonneg (mul_nonneg hπ hL0) (by norm_num)
            linarith
    · rw [gammaFactor_logDeriv_eq_of_odd_of_ne hχo
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : ((v + 1) / 2).re = (v.re + 1) / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
            simp only [Complex.add_re, Complex.one_re]
          rw [h1, hv_re]; linarith) m)]
      calc ‖-(Real.log Real.pi) / 2 + Complex.digamma ((v + 1) / 2) / 2‖
          ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma ((v + 1) / 2) / 2‖ :=
            norm_add_le _ _
        _ = Real.log Real.pi / 2 + ‖Complex.digamma ((v + 1) / 2)‖ / 2 := by
            congr 1
            · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hlogpi_pos, h2n]
            · rw [norm_div, h2n]
        _ ≤ L / 2 + Cq * L / 2 := by
            apply add_le_add _ _
            · linarith [hlogpi]
            · linarith [hψv1]
        _ ≤ ((1 + Cq + Real.pi) / 2) * L := by
            have hπ : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
            have hL0 : (0 : ℝ) ≤ L := by linarith
            have h1 : (0 : ℝ) ≤ Real.pi * L / 2 :=
              div_nonneg (mul_nonneg hπ hL0) (by norm_num)
            linarith

/-! ## Functional-equation log-derivative for ζ -/

/-- The functional equation for the completed zeta function, in
`completedLFunction` form: `ξ(1-s) = ξ(s)`. From
`completedLFunction_modOne_eq` + `completedRiemannZeta_one_sub`.
No root-number argument is needed (`W(1) = 1` is never used). -/
lemma zetaCompletedFE (s : ℂ) :
    DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 - s)
      = DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s := by
  rw [DirichletCharacter.completedLFunction_modOne_eq]
  exact completedRiemannZeta_one_sub s

/-- The log-derivative form of the functional equation for ζ:
differentiating `ξ(1-s) = ξ(s)` at `s = 1-u` (chain rule, using the
pointwise `differentiableAt_completedLFunction`, which needs only
`s ≠ 0` and `s ≠ 1` at level 1) gives `(ξ'/ξ)(u) = -(ξ'/ξ)(1-u)`.
There is no `log N` term (`log 1 = 0`), and no nonvanishing hypothesis
is needed: after rewriting with `ξ(u) = ξ(1-u)` and the derivative
relation, the two sides are the same term. -/
lemma zetaCompletedLogDeriv_FE {u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    deriv (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1)) u
        / DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) u
      = -deriv (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1)) (1 - u)
        / DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 - u) := by
  have hF : HasDerivAt
      (fun s : ℂ => DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 - s))
      (-(deriv (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1)) u))
      (1 - u) := by
    have hdiff : DifferentiableAt ℂ
        (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1))
        (1 - (1 - u)) := by
      rw [show (1 : ℂ) - (1 - u) = u by ring]
      exact DirichletCharacter.differentiableAt_completedLFunction _ _
        (Or.inl hu0) (Or.inl hu1)
    have hcomp := hdiff.hasDerivAt.comp (1 - u)
      ((hasDerivAt_id (1 - u)).const_sub (1 : ℂ))
    refine hcomp.congr_deriv ?_
    rw [show (1 : ℂ) - (1 - u) = u by ring]
    ring
  have hderiv : -(deriv (DirichletCharacter.completedLFunction
        (1 : DirichletCharacter ℂ 1)) u)
      = deriv (DirichletCharacter.completedLFunction
        (1 : DirichletCharacter ℂ 1)) (1 - u) := by
    have h := congrArg (fun f : ℂ → ℂ => deriv f (1 - u)) (funext zetaCompletedFE)
    rw [hF.deriv] at h
    exact h
  have hξ : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) u
      = DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) (1 - u) := by
    have h := zetaCompletedFE (1 - u)
    rwa [show (1 : ℂ) - (1 - u) = u by ring] at h
  have hdu : deriv (DirichletCharacter.completedLFunction
        (1 : DirichletCharacter ℂ 1)) u
      = -deriv (DirichletCharacter.completedLFunction
        (1 : DirichletCharacter ℂ 1)) (1 - u) := by
    linear_combination -hderiv
  rw [hξ, hdu]

/-- Nonvanishing of `ζ` on the half-integer lines: via the functional
equation, `ξ(u) = ξ(1-u)` is nonzero (`ζ` and `γ` are nonzero at
`Re ≥ 3/2`, the former by `LFunction_ne_zero_of_one_le_re` with the
`Or.inr` branch since `v ≠ 1`), and `ξ(u) = ζ(u)·γ(u)` with
`γ(u) ≠ 0`. Mirror of `LFunction_ne_zero_of_line` at `χ = 1`. -/
lemma zetaLFunction_ne_zero_of_line {M : ℕ} {t : ℝ} :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
      (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0 := by
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set u : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hu
  set v : ℂ := 1 - u with hv
  have hu_re : u.re = -(M + 1 / 2 : ℝ) := by
    rw [hu]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero]
  have hv_re : v.re = (M : ℝ) + 3 / 2 := by
    have h1 : v.re = 1 - u.re := by simp [hv]
    rw [h1, hu_re]; ring
  have hu0 : u ≠ 0 := by
    intro h
    have hre : u.re = 0 := by rw [h]; simp
    rw [hu_re] at hre
    linarith
  have hv0 : v ≠ 0 := by
    intro h
    have hre : v.re = 0 := by rw [h]; simp
    rw [hv_re] at hre
    linarith
  have hv1 : v ≠ 1 := by
    intro h
    have hre : v.re = 1 := by rw [h]; simp
    rw [hv_re] at hre
    linarith
  have hLv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
      (Or.inr hv1) (by linarith)
  have hγv : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v ≠ 0 :=
    gammaFactor_ne_zero_of_pos_re (by linarith)
  have hξv : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) v ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor (1 : DirichletCharacter ℂ 1)
      (Or.inl hv0) hγv]
    exact mul_ne_zero hLv hγv
  have hξu : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) u ≠ 0 := by
    have hξ : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) u
        = DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) v := by
      have h := zetaCompletedFE (1 - u)
      rw [show (1 : ℂ) - (1 - u) = u by ring] at h
      exact h
    rw [hξ]
    exact hξv
  have hγu : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
    gammaFactor_ne_zero_of_line
  have hξu2 : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) u
      = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u
        * DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u :=
    completedLFunction_eq_mul_gammaFactor (1 : DirichletCharacter ℂ 1)
      (Or.inl hu0) hγu
  intro hL
  rw [hL, zero_mul] at hξu2
  exact hξu hξu2

/-- The `(ζ'/ζ)` form of the functional equation, from
`zetaCompletedLogDeriv_FE` and the transfer at `u` and at `1-u`:
`(ζ'/ζ)(u) = -(ζ'/ζ)(1-u) - (γ'/γ)(u) - (γ'/γ)(1-u)`.
Mirror of `logDeriv_FE` at `χ = 1` (with `differentiableAt_LFunction`,
`s ≠ 1`, in place of `differentiable_LFunction`, `χ ≠ 1`). -/
lemma zetaLogDeriv_FE {u : ℂ}
    (hLu : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u ≠ 0)
    (hLv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (1 - u) ≠ 0)
    (hγu : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u ≠ 0)
    (hγv : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) (1 - u) ≠ 0)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hv0 : (1 - u) ≠ 0) (hv1 : (1 - u) ≠ 1)
    (hγdiffu : DifferentiableAt ℂ
      (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u)
    (hγdiffv : DifferentiableAt ℂ
      (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) (1 - u)) :
    deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) u
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u
      = -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (1 - u)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (1 - u))
        - deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u
        - deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) (1 - u)
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) (1 - u) := by
  have hLdiffu : DifferentiableAt ℂ
      (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) u :=
    DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl hu1)
  have hLdiffv : DifferentiableAt ℂ
      (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (1 - u) :=
    DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl hv1)
  have hFE := zetaCompletedLogDeriv_FE hu0 hu1
  have hTu := logDeriv_transfer hLdiffu hγdiffu hu0 hγu hLu
  have hTv := logDeriv_transfer hLdiffv hγdiffv hv0 hγv hLv
  linear_combination hTu + hFE + hTv

/-! ## The vertical bound for ζ -/

/-- The vertical bound for ζ, with `M` inside the logarithm
(`‖(ζ'/ζ)(-(M+1/2)+it)‖ ≤ C·(log (M+|t|+2))²`), plus nonvanishing of
`ζ` on the lines: the first two clauses of
`zetaLogDerivLeftHalfPlaneBound` (Gζ). Proved unconditionally (no GRH):
functional equation (`zetaLogDeriv_FE`) + Dirichlet-series bound at
`Re ≥ 3/2` (`zeta_logDeriv_bound_of_three_halves_le_re`) + gamma-factor
bound (`zetaGammaFactor_logDeriv_bound_of_line`), absorbing every
`O(log)` term into the `log²` via `1 ≤ L ≤ L²` and the final conversion
`L = log(2*(M+|t|+2)) ≤ 2*log(M+|t|+2)`. -/
theorem zetaLogDerivLeftHalfPlaneVerticalBound :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ M : ℕ, ∀ t : ℝ,
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
            (-(M + 1 / 2 : ℝ) + t * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
            (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
          ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2) ∧
      (∀ M : ℕ, ∀ t : ℝ,
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
          (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0) := by
  set C3 : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ)
    / (n : ℝ) ^ ((3 : ℝ) / 2) with hC3
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    apply tsum_nonneg
    intro n
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨Kg, hKg0, hG⟩ := zetaGammaFactor_logDeriv_bound_of_line
  refine ⟨4 * (C3 + 1 + 2 * Kg), by linarith [hC30, hKg0], ?_, ?_⟩
  · intro M t
    set u : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hu
    set v : ℂ := 1 - u with hv
    set L : ℝ := Real.log (2 * ((M : ℝ) + |t| + 2)) with hL
    set L0 : ℝ := Real.log ((M : ℝ) + |t| + 2) with hL0
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
    have hL1 : (1 : ℝ) ≤ L := one_le_log_two_M_add_two
    have hL0ge : Real.log 2 ≤ L0 := by
      apply Real.log_le_log (by norm_num)
      linarith
    have hLle : L ≤ 2 * L0 := by
      have hpos : (0 : ℝ) < (M : ℝ) + |t| + 2 := by linarith
      have hlog2 : Real.log (2 * ((M : ℝ) + |t| + 2))
          = Real.log 2 + Real.log ((M : ℝ) + |t| + 2) :=
        Real.log_mul (by norm_num) (ne_of_gt hpos)
      rw [hL, hlog2]
      linarith [hL0ge]
    have hu_re : u.re = -(M + 1 / 2 : ℝ) := by
      rw [hu]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
        add_zero]
    have hv_re : v.re = (M : ℝ) + 3 / 2 := by
      have h1 : v.re = 1 - u.re := by simp [hv]
      rw [h1, hu_re]; ring
    have hu0 : u ≠ 0 := by
      intro h
      have hre : u.re = 0 := by rw [h]; simp
      rw [hu_re] at hre
      linarith
    have hu1 : u ≠ 1 := by
      intro h
      have hre : u.re = 1 := by rw [h]; simp
      rw [hu_re] at hre
      linarith
    have hv0 : v ≠ 0 := by
      intro h
      have hre : v.re = 0 := by rw [h]; simp
      rw [hv_re] at hre
      linarith
    have hv1 : v ≠ 1 := by
      intro h
      have hre : v.re = 1 := by rw [h]; simp
      rw [hv_re] at hre
      linarith
    have hLu : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
      zetaLFunction_ne_zero_of_line
    have hLv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
        (Or.inr hv1) (by linarith)
    have hγu : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
      gammaFactor_ne_zero_of_line
    have hγv : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v ≠ 0 :=
      gammaFactor_ne_zero_of_pos_re (by linarith)
    have hγdiffu : DifferentiableAt ℂ
        (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u :=
      differentiableAt_gammaFactor_of_ne
        (line_div_two_ne_neg_nat (M := M) (t := t))
        (line_add_one_div_two_ne_neg_nat (M := M) (t := t))
    have hγdiffv : DifferentiableAt ℂ
        (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) v :=
      differentiableAt_gammaFactor_of_ne
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : (v / 2).re = v.re / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
          rw [h1, hv_re]; linarith) m)
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : ((v + 1) / 2).re = (v.re + 1) / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
            simp only [Complex.add_re, Complex.one_re]
          rw [h1, hv_re]; linarith) m)
    have hFE := zetaLogDeriv_FE hLu hLv hγu hγv hu0 hu1 hv0 hv1 hγdiffu hγdiffv
    have hBv : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v‖ ≤ C3 :=
      zeta_logDeriv_bound_of_three_halves_le_re (by linarith)
    have hGu' : ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u‖ ≤ Kg * L :=
      (hG M t).1
    have hGv' : ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) v
          / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v‖ ≤ Kg * L :=
      (hG M t).2
    have hnorm : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) u
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u‖
        ≤ C3 + 2 * Kg * L := by
      rw [hFE]
      calc ‖-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v)
            - deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
              / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u
            - deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) v
              / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v‖
          ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v‖
            + ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
              / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u‖
            + ‖deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) v
              / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v‖ := by
            have e1 := norm_sub_le
              (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
                  / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v)
                - deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
                  / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u)
              (deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) v
                / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) v)
            have e2 := norm_sub_le
              (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) v
                  / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) v))
              (deriv (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)) u
                / DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) u)
            rw [norm_neg] at e2
            linarith [e1, e2]
        _ ≤ C3 + Kg * L + Kg * L := by
            apply add_le_add (add_le_add hBv hGu') hGv'
        _ = C3 + 2 * Kg * L := by ring
    calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) u
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u‖
        ≤ C3 + 2 * Kg * L := hnorm
      _ ≤ (C3 + 1 + 2 * Kg) * L := by
          have h1 : C3 ≤ C3 * L := by
            calc C3 = C3 * 1 := by ring
              _ ≤ C3 * L := mul_le_mul_of_nonneg_left hL1 hC30
          linarith
      _ ≤ (C3 + 1 + 2 * Kg) * L ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hC30, hKg0])
          calc L = L * 1 := by ring
            _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
            _ = L ^ 2 := by ring
      _ ≤ (C3 + 1 + 2 * Kg) * (4 * L0 ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hC30, hKg0])
          calc L ^ 2 ≤ (2 * L0) ^ 2 :=
                pow_le_pow_left₀ (by linarith) hLle 2
            _ = 4 * L0 ^ 2 := by ring
      _ = (4 * (C3 + 1 + 2 * Kg)) * L0 ^ 2 := by ring
  · intro M t
    exact zetaLFunction_ne_zero_of_line

#print axioms zetaLogDerivLeftHalfPlaneVerticalBound

end ExplicitFormulaCore
