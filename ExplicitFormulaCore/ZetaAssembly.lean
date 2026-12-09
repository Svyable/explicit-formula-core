import ExplicitFormulaCore.LogDeriv
import ExplicitFormulaCore.ZetaInterval

open scoped Topology
open scoped ComplexConjugate

namespace ExplicitFormulaCore

/-!
# The `zetaXi` off-line log-derivative bound (3CORE-2, ZASM burner, Dec 9, 2026)

Target: `zetaXiLogDerivOffLineBound` (def in `ZetaBound.lean`): the
same-shaped off-line bound for `(zetaXi'/zetaXi)`, which closes zeta gap
part 1 via the already-proved `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`.

## Route (see `research/E-TRACE-ZASM.md` §1 — the naive mirror is FALSE)

The (B) assembly of `LogDeriv.lean` cannot be mirrored for `zetaXi`
directly: `log ‖zetaXi‖ ≈ -(π/4)|t|` on the small circle (the `Γℝ`
factor), so the Poisson lower bound and the circle-integral bound are
`Θ(|t|)`, not `O(log)`. Instead mirror the whole (B) assembly for the
pole-removed function `g = zetaPoleRemoved` (entire, same zeros as `ζ`
in the strip, `‖g(2+it)‖ ≥ 1/4`, polynomial strip bound
`‖g‖ ≤ 216·(|Im|+2)^(5/2)`), then transfer to `zetaXi` via
`zetaXi_logDeriv_eq` + `gammaR_logDeriv_bound`.

Constants: here `X = |t| + 2` and `log X ≥ log 2` only (the L file has
`log (N·X) ≥ 1` from `N ≥ 2`), so the sup constant is the plain number
`Csup = 14` and every constant is re-derived from `log 2 > 0.693`.

No `sorry` in this file.
-/

/-- The sup constant for `log ‖g‖` on the circles: `14`. -/
private abbrev CsupZ : ℝ := 14

section NumericFacts

lemma log_two_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9

lemma log_two_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9

lemma log_216_le : Real.log 216 < (5.6 : ℝ) := by
  have h1 : Real.log 216 < Real.log (256 : ℝ) := by
    apply Real.log_lt_log (by norm_num)
    norm_num
  have h2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h3 := log_two_lt
  linarith [h1, h2]

lemma log_74_le : Real.log (7 / 4 : ℝ) ≤ (3 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 4 by norm_num)
  linarith

lemma log_54_le : Real.log (5 / 4 : ℝ) ≤ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  linarith

lemma log_pi_sq_div_six_le : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
  have h1 : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
    have ha := Real.pi_lt_d2
    have hb2 := Real.exp_one_gt_d9
    have hc := Real.pi_pos
    nlinarith [ha, hb2, hc, sq_nonneg (Real.pi - 3)]
  calc Real.log (Real.pi ^ 2 / 6) ≤ Real.log (Real.exp 1) :=
        Real.log_le_log (by positivity) h1
    _ = 1 := Real.log_exp 1

end NumericFacts

section SupBounds

/-- Sup bound for `g` at `Re z ≥ 2`: `‖g z‖ ≤ (π²/6)·‖z - 1‖`, from the
Dirichlet series for `ζ`. -/
theorem zetaPoleRemoved_norm_le_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    ‖zetaPoleRemoved z‖ ≤ (Real.pi ^ 2 / 6) * ‖z - 1‖ := by
  have hz1 : z ≠ 1 := by
    intro h
    have hre : z.re = 1 := by rw [h]; simp
    linarith
  have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
    have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1) hz
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  rw [zetaPoleRemoved_eq_of_ne_one hz1, norm_mul,
    mul_comm (‖z - 1‖ : ℝ) (‖riemannZeta z‖ : ℝ)]
  exact mul_le_mul_of_nonneg_right hζ (norm_nonneg _)

/-- `log ‖g‖` on the big circle `|ζ - (2+it)| = 3/2` is `≤ 14·log (|t|+2)`:
the strip case from `zetaPoleRemoved_norm_le_strip`, the `Re > 2` case
from the Dirichlet-series bound. -/
theorem g_log_le_of_convexity {t : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (2 + t * Complex.I) (3 / 2)) :
    Real.log ‖zetaPoleRemoved ζ‖ ≤ CsupZ * Real.log (|t| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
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
  have hXle : |ζ.im| + 2 ≤ (7 / 4) * (|t| + 2) := by
    have h2 := abs_nonneg t
    linarith [him2]
  by_cases hL0 : ‖zetaPoleRemoved ζ‖ = 0
  · rw [hL0, Real.log_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ CsupZ) hlogXpos.le
  · have hLpos : (0 : ℝ) < ‖zetaPoleRemoved ζ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
    by_cases hle : ζ.re ≤ 2
    · have hre1 : (-1 : ℝ) ≤ ζ.re := by
        have h3 := neg_abs_le (ζ.re - 2)
        linarith
      have hb := zetaPoleRemoved_norm_le_strip hre1 hle
      have hbase : (0:ℝ) < |ζ.im| + 2 := by linarith [abs_nonneg ζ.im]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log 216 + (5 / 2) * Real.log ((7 / 4) * (|t| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log (216 * (|ζ.im| + 2) ^ (5 / 2 : ℝ))
            = Real.log 216 + (5 / 2) * Real.log (|ζ.im| + 2) := by
          rw [Real.log_mul (by norm_num : (216:ℝ) ≠ 0)
            (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
        have h3 : Real.log (|ζ.im| + 2) ≤ Real.log ((7 / 4) * (|t| + 2)) :=
          Real.log_le_log hbase hXle
        linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5/2 by norm_num)]
      have h4 : Real.log ((7 / 4) * (|t| + 2))
          = Real.log (7 / 4) + Real.log (|t| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg t] : (0:ℝ) < |t| + 2).ne'
      have h216 := log_216_le
      have h74 := log_74_le
      have h2 := log_two_gt
      -- `14·log X - [log 216 + (5/2)(log(7/4) + log X)] ≥ 11.5·log 2 - 5.6 - 1.875 > 0`
      have key : (5.6 : ℝ) + (5 / 2) * ((3 / 4) + Real.log (|t| + 2))
          ≤ CsupZ * Real.log (|t| + 2) := by
        unfold CsupZ
        nlinarith [hlogX, h2]
      linarith [hlog, h4, key]
    · push Not at hle
      have hb := zetaPoleRemoved_norm_le_of_two_le_re (by linarith : (2 : ℝ) ≤ ζ.re)
      have hζ1 : ζ ≠ 1 := by
        intro h
        rw [h] at hle
        simp at hle
      have hnorm1 : ‖ζ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ1)
      have hnorm1pos : (0 : ℝ) < ‖ζ - 1‖ :=
        lt_of_le_of_ne (norm_nonneg _) hnorm1.symm
      have hpre : ‖ζ - 1‖ ≤ 2 * (|t| + 2) := by
        have hnorm := Complex.norm_le_abs_re_add_abs_im (ζ - 1)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at hnorm
        calc ‖ζ - 1‖ ≤ |ζ.re - 1| + |ζ.im| := hnorm
          _ ≤ 5 / 2 + (|t| + 3 / 2) := by
              have hre1 : ζ.re ≤ 7 / 2 := by
                have h3 := le_abs_self (ζ.re - 2)
                linarith
              have h1 : |ζ.re - 1| ≤ 5 / 2 := by
                rw [abs_le]
                constructor <;> linarith
              linarith [him2]
          _ ≤ 2 * (|t| + 2) := by linarith [abs_nonneg t]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log (Real.pi ^ 2 / 6) + Real.log (2 * (|t| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log ((Real.pi ^ 2 / 6) * ‖ζ - 1‖)
            = Real.log (Real.pi ^ 2 / 6) + Real.log ‖ζ - 1‖ :=
          Real.log_mul (by positivity) hnorm1
        have h3 : Real.log ‖ζ - 1‖ ≤ Real.log (2 * (|t| + 2)) :=
          Real.log_le_log hnorm1pos hpre
        linarith [h1, h2, h3]
      have h4 : Real.log (2 * (|t| + 2))
          = Real.log 2 + Real.log (|t| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg t] : (0:ℝ) < |t| + 2).ne'
      have hpi := log_pi_sq_div_six_le
      have h2 := log_two_gt
      have hlt := log_two_lt
      have key : (1 : ℝ) + Real.log 2 + Real.log (|t| + 2)
          ≤ CsupZ * Real.log (|t| + 2) := by
        unfold CsupZ
        nlinarith [hlogX, h2]
      linarith [hlog, h4, key]

/-- `log ‖g‖` on the small circle `|ζ - s| = 1/2` is `≤ 14·log (|s.im|+2)`,
for `1/2 ≤ Re s ≤ 2`. -/
theorem g_log_le_of_convexity_small {s : ℂ} (hs1 : (1 : ℝ) / 2 ≤ s.re)
    (hs2 : s.re ≤ 2) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere s (1 / 2)) :
    Real.log ‖zetaPoleRemoved ζ‖ ≤ CsupZ * Real.log (|s.im| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg s.im]
  have hlogXpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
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
  have hXle : |ζ.im| + 2 ≤ (5 / 4) * (|s.im| + 2) := by
    have h2 := abs_nonneg s.im
    linarith [him2]
  by_cases hL0 : ‖zetaPoleRemoved ζ‖ = 0
  · rw [hL0, Real.log_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ CsupZ) hlogXpos.le
  · have hLpos : (0 : ℝ) < ‖zetaPoleRemoved ζ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
    by_cases hle : ζ.re ≤ 2
    · have hre1 : (0 : ℝ) ≤ ζ.re := by
        have h3 := neg_abs_le (ζ.re - s.re)
        linarith
      have hb := zetaPoleRemoved_norm_le_strip (by linarith) hle
      have hbase : (0:ℝ) < |ζ.im| + 2 := by linarith [abs_nonneg ζ.im]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log 216 + (5 / 2) * Real.log ((5 / 4) * (|s.im| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log (216 * (|ζ.im| + 2) ^ (5 / 2 : ℝ))
            = Real.log 216 + (5 / 2) * Real.log (|ζ.im| + 2) := by
          rw [Real.log_mul (by norm_num : (216:ℝ) ≠ 0)
            (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
        have h3 : Real.log (|ζ.im| + 2) ≤ Real.log ((5 / 4) * (|s.im| + 2)) :=
          Real.log_le_log hbase hXle
        linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5/2 by norm_num)]
      have h4 : Real.log ((5 / 4) * (|s.im| + 2))
          = Real.log (5 / 4) + Real.log (|s.im| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg s.im] : (0:ℝ) < |s.im| + 2).ne'
      have h216 := log_216_le
      have h54 := log_54_le
      have h2 := log_two_gt
      have key : (5.6 : ℝ) + (5 / 2) * ((1 / 4) + Real.log (|s.im| + 2))
          ≤ CsupZ * Real.log (|s.im| + 2) := by
        unfold CsupZ
        nlinarith [hlogX, h2]
      linarith [hlog, h4, key]
    · push Not at hle
      have hb := zetaPoleRemoved_norm_le_of_two_le_re (by linarith : (2 : ℝ) ≤ ζ.re)
      have hζ1 : ζ ≠ 1 := by
        intro h
        rw [h] at hle
        simp at hle
      have hnorm1 : ‖ζ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ1)
      have hnorm1pos : (0 : ℝ) < ‖ζ - 1‖ :=
        lt_of_le_of_ne (norm_nonneg _) hnorm1.symm
      have hpre : ‖ζ - 1‖ ≤ |s.im| + 2 := by
        have hnorm := Complex.norm_le_abs_re_add_abs_im (ζ - 1)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at hnorm
        calc ‖ζ - 1‖ ≤ |ζ.re - 1| + |ζ.im| := hnorm
          _ ≤ 3 / 2 + (|s.im| + 1 / 2) := by
              have hre2 : ζ.re ≤ 5 / 2 := by
                have h3 := le_abs_self (ζ.re - s.re)
                linarith
              have h1 : |ζ.re - 1| ≤ 3 / 2 := by
                rw [abs_le]
                constructor <;> linarith
              linarith [him2]
          _ = |s.im| + 2 := by ring
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log (Real.pi ^ 2 / 6) + Real.log (|s.im| + 2) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log ((Real.pi ^ 2 / 6) * ‖ζ - 1‖)
            = Real.log (Real.pi ^ 2 / 6) + Real.log ‖ζ - 1‖ :=
          Real.log_mul (by positivity) hnorm1
        have h3 : Real.log ‖ζ - 1‖ ≤ Real.log (|s.im| + 2) :=
          Real.log_le_log hnorm1pos hpre
        linarith [h1, h2, h3]
      have hpi := log_pi_sq_div_six_le
      have h2 := log_two_gt
      have key : (1 : ℝ) + Real.log (|s.im| + 2)
          ≤ CsupZ * Real.log (|s.im| + 2) := by
        unfold CsupZ
        nlinarith [hlogX, h2]
      linarith [hlog, key]

end SupBounds

section ZeroLocation

/-- GRH trichotomy for a zero of `g` in the big disc: if `g u = 0` with
`|u - (2+it)| ≤ 3/2` then `u.re = 1/2`. -/
theorem zetaPoleRemoved_zero_re_half_of_mem_ball (hGRH : GRHZerosOnLine)
    {t : ℝ} {u : ℂ} (hu : u ∈ Metric.closedBall (2 + t * Complex.I) (3 / 2))
    (hfu : zetaPoleRemoved u = 0) : u.re = 1 / 2 := by
  by_cases hle0 : u.re ≤ 0
  · exfalso
    have hge : (2 : ℝ) ≤ ‖(2 + t * Complex.I) - u‖ := by
      have h := Complex.abs_re_le_norm ((2 + t * Complex.I) - u)
      have hre : ((2 + t * Complex.I) - u).re = 2 - u.re := by simp
      rw [hre] at h
      have h2 : (2 : ℝ) - u.re ≥ 2 := by linarith
      calc (2 : ℝ) ≤ |2 - u.re| := by
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 - u.re)]
            linarith
          _ ≤ ‖(2 + t * Complex.I) - u‖ := h
    have hle : ‖(2 + t * Complex.I) - u‖ ≤ 3 / 2 := by
      have hdist : dist u (2 + t * Complex.I) ≤ 3 / 2 := Metric.mem_closedBall.mp hu
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact hdist
    linarith
  · by_cases hge1 : (1 : ℝ) ≤ u.re
    · exfalso
      by_cases hu1 : u = 1
      · rw [hu1, zetaPoleRemoved_one] at hfu
        norm_num at hfu
      · have hζu : riemannZeta u = 0 := by
          have h := zetaPoleRemoved_eq_of_ne_one hu1
          rw [h] at hfu
          have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
          exact (mul_eq_zero.mp hfu).resolve_left hne
        have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr hu1) hge1
        rw [DirichletCharacter.LFunction_modOne_eq] at hL
        exact hL hζu
    · push Not at hge1
      have h0 : (0 : ℝ) < u.re := lt_of_not_ge hle0
      have hu1 : u ≠ 1 := by
        intro h
        rw [h] at hge1
        norm_num at hge1
      have hζu : riemannZeta u = 0 := by
        have h := zetaPoleRemoved_eq_of_ne_one hu1
        rw [h] at hfu
        have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        exact (mul_eq_zero.mp hfu).resolve_left hne
      have h := hGRH 1 (1 : DirichletCharacter ℂ 1) u h0 hge1
      rw [DirichletCharacter.LFunction_modOne_eq] at h
      exact h hζu

/-- A divisor point of `g` in the big disc is a zero of `g`. -/
theorem zetaPoleRemoved_eq_zero_of_divisor_ne_zero {t : ℝ} {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 + t * Complex.I) (3 / 2))
    (hDu : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u ≠ 0) :
    zetaPoleRemoved u = 0 := by
  by_contra hne'
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hord : analyticOrderAt zetaPoleRemoved u = 0 :=
    (AnalyticAt.analyticOrderAt_eq_zero (hA u hu)).mpr hne'
  have hD0 : MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u = 0 := by
    have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu
    rw [hord] at h
    simpa using h
  exact hDu hD0

/-- GRH trichotomy for a zero of `g` in the small disc `|u - s| ≤ 1/2`,
with `1/2 + ε ≤ Re s`: then `u.re = 1/2`. -/
theorem zetaPoleRemoved_zero_re_half_of_mem_ball_small (hGRH : GRHZerosOnLine)
    {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs1 : 1 / 2 + ε ≤ s.re) {u : ℂ}
    (hu : u ∈ Metric.closedBall s (1 / 2))
    (hfu : zetaPoleRemoved u = 0) : u.re = 1 / 2 := by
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
      by_cases hu1 : u = 1
      · rw [hu1, zetaPoleRemoved_one] at hfu
        norm_num at hfu
      · have hζu : riemannZeta u = 0 := by
          have h := zetaPoleRemoved_eq_of_ne_one hu1
          rw [h] at hfu
          have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
          exact (mul_eq_zero.mp hfu).resolve_left hne
        have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr hu1) hge1
        rw [DirichletCharacter.LFunction_modOne_eq] at hL
        exact hL hζu
    · push Not at hge1
      have h0 : (0 : ℝ) < u.re := lt_of_not_ge hle0
      have hu1 : u ≠ 1 := by
        intro h
        rw [h] at hge1
        norm_num at hge1
      have hζu : riemannZeta u = 0 := by
        have h := zetaPoleRemoved_eq_of_ne_one hu1
        rw [h] at hfu
        have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        exact (mul_eq_zero.mp hfu).resolve_left hne
      have h := hGRH 1 (1 : DirichletCharacter ℂ 1) u h0 hge1
      rw [DirichletCharacter.LFunction_modOne_eq] at h
      exact h hζu

end ZeroLocation

section CircleAverage

/-- Jensen average for `g` on the big circle: the circle average of
`log ‖g‖` equals `log ‖g(2+it)‖`, because every divisor point in the
disc is `1/2 + it` on the boundary (GRH), so each Jensen term vanishes. -/
theorem circleAverage_log_g_eq (hGRH : GRHZerosOnLine) {t : ℝ} :
    Real.circleAverage (fun z => Real.log ‖zetaPoleRemoved z‖)
        (2 + t * Complex.I) (3 / 2)
      = Real.log ‖zetaPoleRemoved (2 + t * Complex.I)‖ := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c |(3 : ℝ) / 2|) := by
    rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hLc : zetaPoleRemoved c ≠ 0 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    intro h0
    rw [hcdef] at h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hjen := AnalyticOnNhd.circleAverage_log_norm (show (3 : ℝ) / 2 ≠ 0 by norm_num) hA hLc
  rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num] at hjen
  rw [hjen]
  have hterm : ∀ u : ℂ, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ((3 / 2) * ‖c - u‖⁻¹) = 0 := by
    intro u
    by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (3 / 2) := by
        have hsup : (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))).support
            ⊆ Metric.closedBall c (3 / 2) :=
          (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hfu : zetaPoleRemoved u = 0 :=
        zetaPoleRemoved_eq_zero_of_divisor_ne_zero huCB hDu
      have hre12 : u.re = 1 / 2 :=
        zetaPoleRemoved_zero_re_half_of_mem_ball hGRH huCB hfu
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
      rw [hnorm]
      simp
  have hsum : (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ((3 / 2) * ‖c - u‖⁻¹)) = 0 := by
    calc (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
          * Real.log ((3 / 2) * ‖c - u‖⁻¹))
        = ∑ᶠ _u, (0 : ℝ) := finsum_congr hterm
      _ = 0 := finsum_zero
  rw [hsum, zero_add]

/-- `∫ |log ‖g‖|` on the big circle, from the Jensen average
(`circleAverage_log_g_eq`) and the sup bound (`g_log_le_of_convexity`):
write `|g| = 2·max(g,0) - g`, bound `∫ max(g,0)` by the sup bound, and
use `∫ g = 2π·log ‖g(2+it)‖` with `log ‖g(2+it)‖ ≥ -log 4`. -/
theorem integral_abs_log_g_le (hGRH : GRHZerosOnLine) {t : ℝ} :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖zetaPoleRemoved (circleMap (2 + t * Complex.I) (3 / 2) θ)‖|
      ≤ 2 * Real.pi * (2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  set c : ℂ := 2 + t * Complex.I with hcdef
  set g : ℝ → ℝ := fun θ => Real.log ‖zetaPoleRemoved (circleMap c (3 / 2) θ)‖ with hgdef
  set X : ℝ := |t| + 2 with hXdef
  have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c |(3 : ℝ) / 2|) := by
    rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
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
  have havg := circleAverage_log_g_eq hGRH (t := t)
  rw [Real.circleAverage_def] at havg
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖ := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ CsupZ * Real.log X := by
    intro θ _
    have h1 : g θ ≤ CsupZ * Real.log X := by
      have hmem : circleMap c (3 / 2) θ ∈ Metric.sphere c (3 / 2) :=
        circleMap_mem_sphere c (by norm_num : (0:ℝ) ≤ 3 / 2) θ
      have h2 := g_log_le_of_convexity (t := t)
        (ζ := circleMap c (3 / 2) θ) (by rw [hcdef] at hmem ⊢; exact hmem)
      exact h2
    have h2 : (0 : ℝ) ≤ CsupZ * Real.log X := mul_nonneg (by norm_num) hlogXpos.le
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (CsupZ * Real.log X) := by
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
  have hLcge : - Real.log ‖zetaPoleRemoved c‖ ≤ Real.log 4 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    have hne : zetaPoleRemoved c ≠ 0 := by
      intro h0
      rw [hcdef] at h0
      rw [h0, norm_zero] at h
      norm_num at h
    have hpos : (0 : ℝ) < ‖zetaPoleRemoved c‖ := norm_pos_iff.mpr hne
    have hle : Real.log (1 / 4 : ℝ) ≤ Real.log ‖zetaPoleRemoved c‖ := by
      apply Real.log_le_log (by norm_num)
      exact h
    rw [show Real.log (1 / 4 : ℝ) = - Real.log 4 by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]] at hle
    linarith
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖
      ≤ 2 * (2 * Real.pi * (CsupZ * Real.log X))
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hIntpos (by norm_num)) _
    _ ≤ 2 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log X := by
          have h1 : - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖
              ≤ 2 * Real.pi * Real.log 4 * (2 * Real.log X) := by
            have h3 : - Real.log ‖zetaPoleRemoved c‖ ≤ Real.log 4 := hLcge
            calc - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖
                = (2 * Real.pi) * (- Real.log ‖zetaPoleRemoved c‖) := by ring
              _ ≤ (2 * Real.pi) * Real.log 4 :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = (2 * Real.pi * Real.log 4) * 1 := by ring
              _ ≤ (2 * Real.pi * Real.log 4) * (2 * Real.log X) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have h2 := log_two_gt
                  linarith [hlogX]
          have h5 : 2 * (2 * Real.pi * (CsupZ * Real.log X))
              = 2 * Real.pi * (2 * CsupZ) * Real.log X := by ring
          rw [h5]
          have h6 : 2 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log X
              = 2 * Real.pi * (2 * CsupZ) * Real.log X
                + 2 * Real.pi * Real.log 4 * (2 * Real.log X) := by ring
          rw [h6]
          linarith [h1]

end CircleAverage

section PoissonLower

/-- `g` does not vanish off the line: for `1/2 + ε ≤ Re s ≤ 2`, `g s ≠ 0`
under GRH (the `Re ≥ 1` case is the Dirichlet series; the `Re < 1` case
is GRH). -/
theorem zetaPoleRemoved_ne_zero_of_off_line (hGRH : GRHZerosOnLine)
    {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs1 : 1 / 2 + ε ≤ s.re) (_hs2 : s.re ≤ 2) :
    zetaPoleRemoved s ≠ 0 := by
  intro h0
  by_cases h1 : (1 : ℝ) ≤ s.re
  · by_cases hs1' : s = 1
    · rw [hs1', zetaPoleRemoved_one] at h0
      norm_num at h0
    · have hζ : riemannZeta s = 0 := by
        have h := zetaPoleRemoved_eq_of_ne_one hs1'
        rw [h] at h0
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hs1')
      have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re
        (1 : DirichletCharacter ℂ 1) (Or.inr hs1') h1
      rw [DirichletCharacter.LFunction_modOne_eq] at hL
      exact hL hζ
  · push Not at h1
    have h0' : (0 : ℝ) < s.re := by linarith
    have hs1' : s ≠ 1 := by
      intro h
      rw [h] at h1
      norm_num at h1
    have hζ : riemannZeta s = 0 := by
      have h := zetaPoleRemoved_eq_of_ne_one hs1'
      rw [h] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hs1')
    have heq := hGRH 1 (1 : DirichletCharacter ℂ 1) s h0' h1
    rw [DirichletCharacter.LFunction_modOne_eq] at heq
    have h12 := heq hζ
    linarith

/-- Poisson lower bound for `g` at `s`: `-log ‖g s‖ ≤ (3/ε)·(2·14 +
2·log 4)·log (|t|+2)`. The Poisson–Jensen value formula on the big disc
has a vanishing zero sum: every divisor point is `1/2 + it` on the
boundary (GRH), and the Blaschke factor there is exactly `1`. -/
theorem log_g_ge_of_poisson (hGRH : GRHZerosOnLine)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    - Real.log ‖zetaPoleRemoved s‖
      ≤ (3 / ε) * (2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  have hδ : (0 : ℝ) < s.re - 1 / 2 := by linarith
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
  have hLsne : zetaPoleRemoved s ≠ 0 :=
    zetaPoleRemoved_ne_zero_of_off_line hGRH hε hs1 hs2
  have hLcne : zetaPoleRemoved c ≠ 0 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    intro h0
    rw [hcdef] at h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hsball : s ∈ Metric.ball c (3 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, hsc_norm]
    linarith [hδ]
  have hAnalytic : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
      c (3 / 2) := by
    have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall c |(3 : ℝ) / 2|) := by
      rw [show |(3 : ℝ) / 2| = 3 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  -- Poisson–Jensen value at `s`; the zero sum vanishes.
  have hval := poissonJensen_value (R := 3 / 2) (by norm_num) hAnalytic hLcne
    (w := s) hsball hLsne
  have hterm : ∀ u : ℂ, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖
        = 0 := by
    intro u
    by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (3 / 2) := by
        have hsup : (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))).support
            ⊆ Metric.closedBall c (3 / 2) :=
          (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hfu : zetaPoleRemoved u = 0 :=
        zetaPoleRemoved_eq_zero_of_divisor_ne_zero huCB hDu
      have hre12 : u.re = 1 / 2 :=
        zetaPoleRemoved_zero_re_half_of_mem_ball hGRH huCB hfu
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
  have hsum0 : (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
        * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖)
        = 0 := by
    calc (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (3 / 2)) u : ℤ) : ℝ)
          * Real.log ‖(3 / 2 : ℝ) * (s - u) / ((3 / 2 : ℝ) ^ 2 - conj (u - c) * (s - c))‖)
        = ∑ᶠ _u, (0 : ℝ) := finsum_congr hterm
      _ = 0 := finsum_zero
  rw [hsum0, add_zero] at hval
  have hPhi := re_poissonIntegralHol (R := 3 / 2) (c := c)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic (w := s) hsball
  rw [hPhi] at hval
  -- Lower bound for the circle average: kernel `P` satisfies `0 ≤ P ≤ 3/ε`.
  have hInt1 : CircleIntegrable
      ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖zetaPoleRemoved z‖))
      c (3 / 2) := circleIntegrable_re_kernel_mul (by norm_num) hsball hCirc
  have hInt2 : CircleIntegrable
      (fun z => -((3 / ε) * |Real.log ‖zetaPoleRemoved z‖|))
      c (3 / 2) := ((CircleIntegrable.abs hCirc).const_smul (a := 3 / ε)).neg
  have hmono : Real.circleAverage
        (fun z => -((3 / ε) * |Real.log ‖zetaPoleRemoved z‖|)) c (3 / 2)
      ≤ Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖zetaPoleRemoved z‖))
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
    show -((3 / ε) * |Real.log ‖zetaPoleRemoved ζ‖|)
      ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ * Real.log ‖zetaPoleRemoved ζ‖
    have h1' : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ
          * Real.log ‖zetaPoleRemoved ζ‖
        + (Complex.re ∘ herglotzRieszKernel c s) ζ
          * |Real.log ‖zetaPoleRemoved ζ‖| := by
      have h := mul_nonneg hP0 (show (0 : ℝ) ≤ Real.log ‖zetaPoleRemoved ζ‖
          + |Real.log ‖zetaPoleRemoved ζ‖| by
        linarith [neg_abs_le (Real.log ‖zetaPoleRemoved ζ‖)])
      rwa [mul_add] at h
    have h2' : (0 : ℝ) ≤ (3 / ε) * |Real.log ‖zetaPoleRemoved ζ‖|
        - (Complex.re ∘ herglotzRieszKernel c s) ζ
          * |Real.log ‖zetaPoleRemoved ζ‖| := by
      have h := mul_nonneg (show (0 : ℝ) ≤ 3 / ε - (Complex.re ∘ herglotzRieszKernel c s) ζ by
        linarith) (abs_nonneg (Real.log ‖zetaPoleRemoved ζ‖))
      rwa [sub_mul] at h
    linarith [h1', h2']
  have havg_abs : Real.circleAverage
        (fun z => |Real.log ‖zetaPoleRemoved z‖|) c (3 / 2)
      ≤ (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2) := by
    have hIntAbs := integral_abs_log_g_le hGRH (t := t)
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have h := mul_le_mul_of_nonneg_left hIntAbs (inv_nonneg.mpr h2π.le)
    have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2))
        = (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2) := by
      rw [show (2 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2))
          = (2 * Real.pi) * ((2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2)) from by ring,
        inv_mul_cancel_left₀ (ne_of_gt h2π)]
    rw [h2] at h
    rw [Real.circleAverage_def]
    simp only [smul_eq_mul]
    exact h
  have havg2 : Real.circleAverage
        (fun z => -((3 / ε) * |Real.log ‖zetaPoleRemoved z‖|)) c (3 / 2)
      = -((3 / ε) * Real.circleAverage
        (fun z => |Real.log ‖zetaPoleRemoved z‖|) c (3 / 2)) := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    ring
  rw [← hval] at hmono
  rw [havg2] at hmono
  have hfin : - Real.log ‖zetaPoleRemoved s‖
      ≤ (3 / ε) * (2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2) := by
    have h3 : (3 / ε) * ((2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2))
        = (3 / ε) * (2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2) := by ring
    have h4 : -((3 / ε) * ((2 * CsupZ + 2 * Real.log 4)
          * Real.log (|t| + 2)))
        ≤ Real.log ‖zetaPoleRemoved s‖ :=
      le_trans (neg_le_neg (mul_le_mul_of_nonneg_left havg_abs (by positivity : (0 : ℝ) ≤ 3 / ε))) hmono
    rw [h3] at h4
    linarith [h4]
  exact hfin

/-- `∫ |log ‖g‖|` on the small circle `|ζ - s| = 1/2`, from the Jensen
average at `s` (whose zero sum is nonnegative, so the average is at
least `log ‖g s‖`) and the lower bound `log_g_ge_of_poisson`. -/
theorem integral_abs_log_g_small (hGRH : GRHZerosOnLine)
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|
      ≤ (2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε)
          * Real.log (|t| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  have hLsne : zetaPoleRemoved s ≠ 0 :=
    zetaPoleRemoved_ne_zero_of_off_line hGRH hε hs1 hs2
  have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall s |(1 : ℝ) / 2|) := by
    rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hAn2 : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  set g : ℝ → ℝ := fun θ => Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ with hgdef
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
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
    (f := zetaPoleRemoved) hAn hLsne
  rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at havg
  rw [Real.circleAverage_def] at havg
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
          * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
        + Real.log ‖zetaPoleRemoved s‖) := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  -- The zero sum in the Jensen average is nonnegative.
  have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
        * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall s (1 / 2) := by
        have hsup : (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))).support
            ⊆ Metric.closedBall s (1 / 2) :=
          (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor zetaPoleRemoved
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
            have hDs : MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall s (1 / 2)) s = 0 := by
              have hmem : s ∈ Metric.closedBall s (1 / 2) := by
                rw [Metric.mem_closedBall, dist_self]; norm_num
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
              have hord : analyticOrderAt zetaPoleRemoved s = 0 :=
                (AnalyticAt.analyticOrderAt_eq_zero
                  (Differentiable.analyticAt differentiable_zetaPoleRemoved s)).mpr hLsne
              rw [hord]
              simp
            exact hDu (by rw [← hsu]; exact hDs)
          · exact hpos
        have hle1 : (1:ℝ) ≤ (1 / 2 : ℝ) / ‖s - u‖ := (one_le_div hpos).mpr hdist
        rw [div_eq_mul_inv] at hle1
        exact Real.log_nonneg hle1
      exact mul_nonneg (by exact_mod_cast hDnn) hlognn
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ CsupZ * Real.log (|t| + 2) := by
    intro θ _
    have h1 : g θ ≤ CsupZ * Real.log (|t| + 2) := by
      have hmem : circleMap s (1 / 2) θ ∈ Metric.sphere s (1 / 2) :=
        circleMap_mem_sphere s (by norm_num : (0:ℝ) ≤ 1 / 2) θ
      have h2 := g_log_le_of_convexity_small
        (by linarith : (1:ℝ)/2 ≤ s.re) hs2 (ζ := circleMap s (1 / 2) θ) hmem
      rw [hst] at h2
      exact h2
    have h2 : (0 : ℝ) ≤ CsupZ * Real.log (|t| + 2) :=
      mul_nonneg (by norm_num) hlogXpos.le
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (CsupZ * Real.log (|t| + 2)) := by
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
  have hlow := log_g_ge_of_poisson hGRH hε hs1 hs2 hst
  rw [hsplit, hIntg]
  have step1 : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖zetaPoleRemoved s‖)
      ≤ 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved s‖ := by
    have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
        * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)) :=
      mul_nonneg (by positivity) hsum_nonneg
    linarith [hIntpos, hπsum]
  have step2 : 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved s‖
      ≤ (2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε) * Real.log (|t| + 2) := by
    have hεinv : (1:ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have hA : 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
        ≤ (1 / ε) * (4 * Real.pi * CsupZ * Real.log (|t| + 2)) := by
      have hA0 : (0:ℝ) ≤ 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2))) := by
        apply mul_nonneg (by norm_num)
        exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) hlogXpos.le)
      calc 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
          = (2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))) * 1 := by ring
        _ ≤ (2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))) * (1 / ε) :=
            mul_le_mul_of_nonneg_left hεinv hA0
        _ = (1 / ε) * (4 * Real.pi * CsupZ * Real.log (|t| + 2)) := by ring
    have hB : -(2 * Real.pi * Real.log ‖zetaPoleRemoved s‖)
        ≤ (1 / ε) * (6 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2)) := by
      have h := mul_le_mul_of_nonneg_left hlow (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      rw [show (2 * Real.pi) * (- Real.log ‖zetaPoleRemoved s‖) = -(2 * Real.pi * Real.log ‖zetaPoleRemoved s‖) by ring] at h
      have h2 : (2 * Real.pi) * ((3 / ε) * (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2))
          = (1 / ε) * (6 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2)) := by ring
      rwa [h2] at h
    calc 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
          - 2 * Real.pi * Real.log ‖zetaPoleRemoved s‖
        ≤ (1 / ε) * (4 * Real.pi * CsupZ * Real.log (|t| + 2))
          + (1 / ε) * (6 * Real.pi * (2 * CsupZ + 2 * Real.log 4) * Real.log (|t| + 2)) :=
          add_le_add hA hB
      _ = (2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε) * Real.log (|t| + 2) := by ring
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖zetaPoleRemoved s‖)
      ≤ 2 * (2 * Real.pi * (CsupZ * Real.log (|t| + 2)))
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved s‖ := step1
    _ ≤ (2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε) * Real.log (|t| + 2) := step2

end PoissonLower

section Assembly

/-- Divisor finsums are monotone in the disc: if `D₁ ⊆ D₂` then the
multiplicity-weighted count in `D₁` is at most that in `D₂`. -/
theorem divisor_finsum_le_of_subset_g {D₁ D₂ : Set ℂ} (hsub : D₁ ⊆ D₂)
    (hfin1 : (MeromorphicOn.divisor zetaPoleRemoved D₁).support.Finite)
    (hfin2 : (MeromorphicOn.divisor zetaPoleRemoved D₂).support.Finite)
    (hA1 : AnalyticOnNhd ℂ zetaPoleRemoved D₁)
    (hA2 : AnalyticOnNhd ℂ zetaPoleRemoved D₂) :
    (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved D₁ u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved D₂ u) := by
  apply finsum_le_finsum hfin1 hfin2
  intro u
  by_cases hu : u ∈ D₁
  · have hu2 : u ∈ D₂ := hsub hu
    have hEq : MeromorphicOn.divisor zetaPoleRemoved D₁ u
        = MeromorphicOn.divisor zetaPoleRemoved D₂ u := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA1 hu,
        MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
    exact le_of_eq hEq
  · have hD0 : MeromorphicOn.divisor zetaPoleRemoved D₁ u = 0 := by
      rw [MeromorphicOn.divisor_def]
      split_ifs with h
      · exact absurd h.2 hu
      · rfl
    rw [hD0]
    by_cases hu2 : u ∈ D₂
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
      simp
    · rw [MeromorphicOn.divisor_def]
      simp [hu2]

/-- The multiplicity-weighted zero count in the small disc `|u - s| ≤ 1/2`
is bounded by the count in the big disc `|u - (2+it)| ≤ 2`, hence by
any constant bounding the radius-`2` count. -/
theorem divisor_sum_le_small_g {K : ℝ}
    (hcount : ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2))
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2) := by
  have hmonoℤ : (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u) := by
    have hfin1 : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2))).support.Finite :=
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2))).finiteSupport (isCompact_closedBall s (1 / 2))
    have hfin2 : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2)).support.Finite :=
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2)).finiteSupport
        (isCompact_closedBall (2 + t * Complex.I) 2)
    have hA1 : AnalyticOnNhd ℂ zetaPoleRemoved (Metric.closedBall s (1 / 2)) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hA2 : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hsub : Metric.closedBall s (1 / 2)
        ⊆ Metric.closedBall (2 + t * Complex.I) 2 := by
      intro u hu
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
    exact divisor_finsum_le_of_subset_g hsub hfin1 hfin2 hA1 hA2
  have hmono : ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ) := by
    exact_mod_cast hmonoℤ
  exact le_trans hmono (hcount t)

/-- The multiplicity-weighted zero count in the disc of radius `3/2`
about `2 + it` is `≤ K * log (|t|+2)`, by monotonicity from the
radius-`2` count. -/
theorem divisor_sum_le_three_half_g {K : ℝ}
    (hcount : ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2))
    {t : ℝ} :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2) := by
  have hfin1 : (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (3 / 2))).support.Finite :=
    (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (3 / 2))).finiteSupport
      (isCompact_closedBall (2 + t * Complex.I) (3 / 2))
  have hfin2 : (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) 2)).support.Finite :=
    (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) 2)).finiteSupport
      (isCompact_closedBall (2 + t * Complex.I) 2)
  have hA1 : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hA2 : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) 2) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hsub : Metric.closedBall (2 + t * Complex.I) (3 / 2)
      ⊆ Metric.closedBall (2 + t * Complex.I) 2 := by
    intro u hu
    rw [Metric.mem_closedBall] at hu ⊢
    exact le_trans hu (by norm_num)
  have hmonoℤ : (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u) :=
    divisor_finsum_le_of_subset_g hsub hfin1 hfin2 hA1 hA2
  have hmono : ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ) := by
    exact_mod_cast hmonoℤ
  exact le_trans hmono (hcount t)

/-- The big-disc zero sum for `g`, under GRH: every contributing zero
has `Re u = 1/2`, so each Blaschke term is `≤ 2/ε`, and the
multiplicity-weighted count is `O(log (|t|+2))` by
`divisor_sum_le_three_half_g`. -/
theorem zero_sum_bound_g (hGRH : GRHZerosOnLine) {K : ℝ}
    (hcount : ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2))
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (3 / 2)) u : ℤ) : ℂ)
        * (1 / (s - u) + conj (u - (2 + t * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + t * Complex.I))
            * (s - (2 + t * Complex.I))))‖
      ≤ (2 / ε) * (K * Real.log (|t| + 2)) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  set D : Function.locallyFinsuppWithin (Metric.closedBall c (3 / 2)) ℤ :=
    MeromorphicOn.divisor zetaPoleRemoved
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
    have hfu : zetaPoleRemoved u = 0 :=
      zetaPoleRemoved_eq_zero_of_divisor_ne_zero huCB (by rw [hDdef, hcdef] at huD; exact huD)
    have hre12 : u.re = 1 / 2 :=
      zetaPoleRemoved_zero_re_half_of_mem_ball hGRH huCB hfu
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
          · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                (Metric.closedBall c (3 / 2)) := by
              intro x _
              exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
            rw [hDdef, hcdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
            simp
          · rw [hDdef, hcdef, MeromorphicOn.divisor_def]
            split_ifs with h
            · exact absurd h.2 huCB
            · exact le_refl 0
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
          · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                (Metric.closedBall c (3 / 2)) := by
              intro x _
              exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
            rw [hDdef, hcdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
            simp
          · rw [hDdef, hcdef, MeromorphicOn.divisor_def]
            split_ifs with h
            · exact absurd h.2 huCB
            · exact le_refl 0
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
    _ ≤ (K * Real.log (|t| + 2)) * (2 / ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ))
            ≤ K * Real.log (|t| + 2) := by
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
          rw [h1, h2, h3, hDdef, hcdef]
          exact divisor_sum_le_three_half_g hcount (t := t)
        exact hcntR
    _ = (2 / ε) * (K * Real.log (|t| + 2)) := by ring

/-- The off-line bound for `(g'/g)(s)` from the small disc centred at
`s` itself, radius `1/2`: the kernel is the constant `4·e^{-iθ}`, so
the integral term is bounded by `∫ |log ‖g‖|` on that circle, and the
zero sum is bounded by the count in `|u - s| ≤ 1/2`. -/
theorem logDeriv_offLine_small_disc_g (hGRH : GRHZerosOnLine) {K : ℝ}
    (hcount : ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2))
    {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖
      ≤ ((4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) / ε) * Real.log (|t| + 2) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have h2πne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  have hLsne : zetaPoleRemoved s ≠ 0 :=
    zetaPoleRemoved_ne_zero_of_off_line hGRH hε hs1 hs2
  have hAnalytic : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hsball : s ∈ Metric.ball s (1 / 2) := by
    rw [Metric.mem_ball, dist_self]; norm_num
  have hPJ := differentiatedPoissonJensen_proof (R := 1 / 2) (c := s)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hLsne s hsball hLsne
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
      (Real.log ‖zetaPoleRemoved (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
      = (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 1 / 2) (c := s)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  have hIntAbs := integral_abs_log_g_small hGRH hε hε1 hs1 hs2 hst
  -- Zero-sum bound on the small disc.
  have hZ : ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℂ)
      * (1 / (s - u) + conj (u - s)
        / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖
      ≤ (3 / ε) * (K * Real.log (|t| + 2)) := by
    set D : Function.locallyFinsuppWithin (Metric.closedBall s (1 / 2)) ℤ :=
      MeromorphicOn.divisor zetaPoleRemoved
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
      have hfu : zetaPoleRemoved u = 0 := by
        by_contra hne'
        have hA : AnalyticOnNhd ℂ zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) := by
          intro x _
          exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
        have hord : analyticOrderAt zetaPoleRemoved u = 0 :=
          (AnalyticAt.analyticOrderAt_eq_zero (hA u huCB)).mpr hne'
        have hD0 : MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u = 0 := by
          have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB
          rw [hord] at h
          simpa using h
        exact huD (by rw [hDdef]; exact hD0)
      have hre12 : u.re = 1 / 2 :=
        zetaPoleRemoved_zero_re_half_of_mem_ball_small hGRH hε hs1 huCB hfu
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
            · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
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
            · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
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
      _ ≤ (K * Real.log (|t| + 2)) * (3 / ε) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ))
              ≤ K * Real.log (|t| + 2) := by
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
            exact divisor_sum_le_small_g hcount hε hs1 hs2 hst
          exact hcntR
      _ = (3 / ε) * (K * Real.log (|t| + 2)) := by ring
  -- Kernel norm on the small disc: `‖2(ζ-s)/(ζ-s)²‖ = 4`.
  have hKnorm : ∀ θ : ℝ, ‖(Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
    intro θ
    have hζnorm : ‖circleMap s (1 / 2) θ - s‖ = 1 / 2 := by
      have hζ : circleMap s (1 / 2) θ - s = ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        show s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - s = _
        ring
      rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc ‖(Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        = |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|
          * ‖2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| * 4 := by
          congr 1
          have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [norm_div, norm_mul, h2n, hζnorm, norm_pow, hζnorm]
          norm_num
      _ ≤ 4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| :=
          le_of_eq (by ring)
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
      s (1 / 2) := by
    have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hAbsInt : IntervalIntegrable
      (fun θ => |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|)
      MeasureTheory.volume 0 (2 * Real.pi) := CircleIntegrable.abs hCirc
  have hA_bound : ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * ((2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε)
          * Real.log (|t| + 2)) := by
    calc ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _ _
          · apply Filter.Eventually.of_forall
            intro θ _
            exact hKnorm θ
          · exact hAbsInt.const_mul 4
      _ = 4 * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ 4 * ((2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε)
            * Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hIntAbs (by norm_num)
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hPJ]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall s (1 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall s (1 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * (4 * ((2 * Real.pi * (8 * CsupZ + 6 * Real.log 4) / ε)
            * Real.log (|t| + 2))
          + 2 * Real.pi * ((3 / ε) * (K * Real.log (|t| + 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hA_bound _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) / ε) * Real.log (|t| + 2) := by
        field_simp

/-- The big-disc identity for `g`, in circleMap form: `(g'/g)(s)` is
`(1/2π)` times the big-disc integral plus the zero sum. -/
theorem logDeriv_eq_big_integral_g (hGRH : GRHZerosOnLine)
    {ε t : ℝ} (hε : 0 < ε) {s : ℂ}
    (hs1 : 1 / 2 + ε ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    deriv zetaPoleRemoved s / zetaPoleRemoved s
      = (1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap (2 + t * Complex.I) (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap (2 + t * Complex.I) (3 / 2) θ - (2 + t * Complex.I))
              / (circleMap (2 + t * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall (2 + t * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + t * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + t * Complex.I))
                * (s - (2 + t * Complex.I))))) := by
  set c : ℂ := 2 + t * Complex.I with hcdef
  have hLsne : zetaPoleRemoved s ≠ 0 :=
    zetaPoleRemoved_ne_zero_of_off_line hGRH hε hs1 hs2
  have hLcne : zetaPoleRemoved c ≠ 0 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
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
  have hAnalytic : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c (3 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hPJ := differentiatedPoissonJensen_proof (R := 3 / 2) (c := c)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hLcne s hsball hLsne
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
      (Real.log ‖zetaPoleRemoved (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
      = (Real.log ‖zetaPoleRemoved (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (c + ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - c) * ((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((3 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - c)) ^ 2
            * (((3 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - c))))
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (circleMap c (3 / 2) θ)‖ : ℂ)
        * (2 * (circleMap c (3 / 2) θ - c) / (circleMap c (3 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - c) / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 3 / 2) (c := c)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  exact hPJ

/-- The full-`ε` integral-term bound (the blocker): the big-disc integral
is `2π·((g'/g)(s) − S_big)` by the helper identity, and both pieces are
`O((1/ε)·log)` — `(g'/g)(s)` by the small-disc bound and the zero sum
by `zero_sum_bound_g`. -/
theorem logDeriv_g_blocker (hGRH : GRHZerosOnLine) {K : ℝ} (hK0 : 0 ≤ K)
    (hcount : ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2)) :
    ∃ Cint : ℝ, 0 ≤ Cint ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
      1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
              / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
        ≤ (Cint / ε) * Real.log (|s.im| + 2) := by
  refine ⟨2 * Real.pi * (4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) + 4 * Real.pi * K,
    by
      have h1 : (0:ℝ) ≤ 4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K := by
        have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hC : (0:ℝ) ≤ (8:ℝ) * CsupZ + 6 * Real.log 4 := by
          unfold CsupZ
          positivity
        linarith [hC, hK0]
      have h2 : (0:ℝ) ≤ 2 * Real.pi * (4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) :=
        mul_nonneg (by positivity) h1
      have h3 : (0:ℝ) ≤ 4 * Real.pi * K := mul_nonneg (by positivity) hK0
      linarith [h2, h3],
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlogX : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg s.im]
  have hlogXpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  have hD := logDeriv_offLine_small_disc_g hGRH hcount hε hε1 hs1 hs2 (t := s.im) rfl
  have hZ := zero_sum_bound_g hGRH hcount hε hs1 hs2 (t := s.im) rfl
  have hhelp := logDeriv_eq_big_integral_g hGRH hε hs1 hs2 (t := s.im) rfl
  have hnorm2π : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hI : (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
          * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
            / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
      = (2 * Real.pi : ℂ) * (deriv zetaPoleRemoved s / zetaPoleRemoved s)
        - (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I)))) := by
    have h2πC : ((2 : ℂ) * Real.pi) ≠ 0 := by
      apply mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have hmul : (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℂ)
          * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
              (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
                * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                  / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))))
        = (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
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
  calc ‖(2 * Real.pi : ℂ) * (deriv zetaPoleRemoved s / zetaPoleRemoved s)
        - (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖
      ≤ ‖(2 * Real.pi : ℂ) * (deriv zetaPoleRemoved s / zetaPoleRemoved s)‖
        + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖ := norm_sub_le _ _
    _ = 2 * Real.pi * ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖
        + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
            / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
              * (s - (2 + s.im * Complex.I))))‖ := by
        rw [norm_mul, hnorm2π, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (((4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) / ε)
            * Real.log (|s.im| + 2))
        + 2 * Real.pi * ((2 / ε) * (K * Real.log (|s.im| + 2))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hD (by positivity)
        · exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((2 * Real.pi * (4 * (8 * CsupZ + 6 * Real.log 4) + 3 * K) + 4 * Real.pi * K) / ε)
        * Real.log (|s.im| + 2) := by
        field_simp
        ring

/-- Full off-line bound for `(g'/g)`: from the blocker plus the helper
identity and `zero_sum_bound_g`, upgrading `log` to `log²` via
`log (|t|+2) ≥ log 2`. -/
theorem logDeriv_g_offLine (hGRH : GRHZerosOnLine) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
      1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖
        ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2 := by
  obtain ⟨K, hK0, hcount⟩ := zetaPoleRemoved_interval_zero_count
  obtain ⟨Cint, hCint0, hCint⟩ := logDeriv_g_blocker hGRH hK0 hcount
  refine ⟨(Cint / (2 * Real.pi) + 2 * K) / Real.log 2,
    by
      have h1 : (0:ℝ) ≤ Cint / (2 * Real.pi) := div_nonneg hCint0 (by positivity)
      have h2 : (0:ℝ) ≤ 2 * K := mul_nonneg (by norm_num) hK0
      have h3 : (0:ℝ) < Real.log 2 := by linarith [log_two_gt]
      exact div_nonneg (by linarith) h3.le,
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hεne : ε ≠ 0 := ne_of_gt hε
  have h2πne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hlogX : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg s.im]
  have hlogXpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  have hhelp := logDeriv_eq_big_integral_g hGRH hε hs1 hs2 (t := s.im) rfl
  have hI := hCint ε hε hε1 s hs1 hs2
  have hZ := zero_sum_bound_g hGRH hcount hε hs1 hs2 (t := s.im) rfl
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hhelp]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
            * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
              / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
              / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                * (s - (2 + s.im * Complex.I)))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap (2 + s.im * Complex.I) (3 / 2) θ)‖ : ℂ)
              * (2 * (circleMap (2 + s.im * Complex.I) (3 / 2) θ - (2 + s.im * Complex.I))
                / (circleMap (2 + s.im * Complex.I) (3 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall (2 + s.im * Complex.I) (3 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - (2 + s.im * Complex.I))
                / ((((3 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - (2 + s.im * Complex.I))
                  * (s - (2 + s.im * Complex.I))))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * ((Cint / ε) * Real.log (|s.im| + 2)
          + 2 * Real.pi * ((2 / ε) * (K * Real.log (|s.im| + 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hI _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = ((Cint / (2 * Real.pi) + 2 * K) / ε) * Real.log (|s.im| + 2) := by
        field_simp
    _ ≤ (((Cint / (2 * Real.pi) + 2 * K) / Real.log 2) / ε) * (Real.log (|s.im| + 2)) ^ 2 := by
        have hA0 : (0:ℝ) ≤ (Cint / (2 * Real.pi) + 2 * K) / ε := by
          apply div_nonneg _ (by linarith)
          have h1 : (0:ℝ) ≤ Cint / (2 * Real.pi) := div_nonneg hCint0 (by positivity)
          have h2 : (0:ℝ) ≤ 2 * K := mul_nonneg (by norm_num) hK0
          linarith
        have h1 : Real.log (|s.im| + 2) ≤ (Real.log (|s.im| + 2)) ^ 2 / Real.log 2 := by
          rw [le_div_iff₀ (by linarith [log_two_gt] : (0:ℝ) < Real.log 2)]
          calc Real.log (|s.im| + 2) * Real.log 2
              ≤ Real.log (|s.im| + 2) * Real.log (|s.im| + 2) :=
                mul_le_mul_of_nonneg_left hlogX hlogXpos.le
            _ = (Real.log (|s.im| + 2)) ^ 2 := by ring
        calc ((Cint / (2 * Real.pi) + 2 * K) / ε) * Real.log (|s.im| + 2)
            ≤ ((Cint / (2 * Real.pi) + 2 * K) / ε) * ((Real.log (|s.im| + 2)) ^ 2 / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1 hA0
          _ = (((Cint / (2 * Real.pi) + 2 * K) / Real.log 2) / ε) * (Real.log (|s.im| + 2)) ^ 2 := by
              ring

end Assembly

section Transfer

/-- `(g'/g)(s) = (ζ'/ζ)(s) + 1/(s-1)` for `s ≠ 1`, `ζ s ≠ 0`, since
`g = (z-1)·ζ` near `s`. -/
theorem zetaPoleRemoved_logDeriv_eq {s : ℂ} (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    deriv zetaPoleRemoved s / zetaPoleRemoved s
      = deriv riemannZeta s / riemannZeta s + 1 / (s - 1) := by
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hδ : (0 : ℝ) < ‖s - 1‖ / 2 :=
    div_pos (norm_pos_iff.mpr hs1ne) (by norm_num)
  have hEq : zetaPoleRemoved =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    show ∀ᶠ z in 𝓝 s, zetaPoleRemoved z = (z - 1) * riemannZeta z
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨‖s - 1‖ / 2, hδ, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz1 : z ≠ 1 := by
      intro h0
      have h2 : ‖z - s‖ = ‖s - 1‖ := by rw [h0]; exact norm_sub_rev _ _
      have hpos : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs1ne
      linarith [hz]
    exact zetaPoleRemoved_eq_of_ne_one hz1
  have hderiv : deriv zetaPoleRemoved s
      = deriv (fun z => (z - 1) * riemannZeta z) s :=
    Filter.EventuallyEq.deriv_eq hEq
  have hval : zetaPoleRemoved s = (s - 1) * riemannZeta s :=
    hEq.eq_of_nhds
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hd2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have e1 : deriv (fun z : ℂ => z - 1) s = 1 := by
    have hA : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    exact hA.deriv
  have e2 : deriv (fun z : ℂ => (z - 1) * riemannZeta z) s
      = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    show deriv ((fun z : ℂ => z - 1) * (fun z : ℂ => riemannZeta z)) s = _
    rw [deriv_mul hd1 hd2, e1]
  rw [hderiv, hval, e2]
  field_simp
  ring

/-- The target `zetaXiLogDerivOffLineBound`, under GRH: the off-line
bound for `(zetaXi'/zetaXi)`, from the `g`-bound via the transfer
identity `(zetaXi'/zetaXi) = (g'/g) + 1/s + (Γℝ'/Γℝ)`. Together with
the already-proved `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`
this closes zeta gap part 1. -/
theorem zetaXiLogDerivOffLineBound_of_GRH (hGRH : GRHZerosOnLine) :
    zetaXiLogDerivOffLineBound := by
  obtain ⟨Cg, hCg, hgb⟩ := logDeriv_g_offLine hGRH
  obtain ⟨Cγ, hCγ, hγb⟩ := gammaR_logDeriv_bound
  set Dξ : ℝ := ‖deriv zetaXi 1 / zetaXi 1‖ with hDξdef
  have hDξ0 : (0 : ℝ) ≤ Dξ := norm_nonneg _
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2sq : (0 : ℝ) < (Real.log 2) ^ 2 := by positivity
  refine ⟨Cg + 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2,
    add_nonneg (add_nonneg (add_nonneg hCg (mul_nonneg (by norm_num) hCγ)) (by norm_num))
      (div_nonneg hDξ0 hlog2sq.le),
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hlogt : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg s.im]
  have hlogt0 : (0 : ℝ) < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2pos hlogt
  have hlogle : Real.log (|s.im| + 2) ≤ 2 * (Real.log (|s.im| + 2)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log (|s.im| + 2) := by
      have h := Real.log_two_gt_d9
      linarith
    calc Real.log (|s.im| + 2) = Real.log (|s.im| + 2) * 1 := by ring
      _ ≤ Real.log (|s.im| + 2) * (2 * Real.log (|s.im| + 2)) :=
          mul_le_mul_of_nonneg_left h1 hlogt0.le
      _ = 2 * (Real.log (|s.im| + 2)) ^ 2 := by ring
  have hone : (1 : ℝ) ≤ 5 * (Real.log (|s.im| + 2)) ^ 2 := by
    have h1 : (Real.log 2) ^ 2 ≤ (Real.log (|s.im| + 2)) ^ 2 :=
      pow_le_pow_left₀ hlog2pos.le hlogt 2
    have h2 : (0.48 : ℝ) < (Real.log 2) ^ 2 := by
      have h := Real.log_two_gt_d9
      nlinarith
    nlinarith
  set C₀ : ℝ := Cg + 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2 with hC₀def
  have hX : (0 : ℝ) ≤ 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2 := by
    apply add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCγ) (by norm_num))
    exact div_nonneg hDξ0 hlog2sq.le
  have hXe : 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2
      ≤ (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) / ε := by
    rw [le_div_iff₀ hε]
    calc (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) * ε
        ≤ (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hε1 hX
      _ = 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2 := mul_one _
  have hC₀ge : Cg / ε + 2 * Cγ + 10 ≤ C₀ / ε := by
    have h1 : C₀ = Cg + (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) := by rw [hC₀def]; ring
    rw [h1, add_div]
    have h2 : (2 : ℝ) * Cγ + 10 ≤ (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) / ε := by
      calc 2 * Cγ + 10 ≤ 2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2 := by
            linarith [div_nonneg hDξ0 hlog2sq.le]
        _ ≤ (2 * Cγ + 10 + Dξ / (Real.log 2) ^ 2) / ε := hXe
    linarith [h2]
  by_cases hs1' : s = 1
  · subst hs1'
    rw [← hDξdef]
    have him : |(1 : ℂ).im| + 2 = 2 := by simp
    rw [him]
    calc Dξ ≤ C₀ * (Real.log 2) ^ 2 := by
          have h1 : Dξ / (Real.log 2) ^ 2 ≤ C₀ := by
            rw [hC₀def]
            have h2 : (0 : ℝ) ≤ Cg + 2 * Cγ + 10 := by
              apply add_nonneg (add_nonneg hCg (mul_nonneg (by norm_num) hCγ)) (by norm_num)
            linarith [div_nonneg hDξ0 hlog2sq.le]
          rw [div_le_iff₀ hlog2sq] at h1
          linarith [h1]
      _ ≤ (C₀ / ε) * (Real.log 2) ^ 2 := by
          have h2 : C₀ * (Real.log 2) ^ 2 ≤ (C₀ / ε) * (Real.log 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            rw [le_div_iff₀ hε]
            calc C₀ * ε ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hε1
                  (add_nonneg (add_nonneg (add_nonneg hCg (mul_nonneg (by norm_num) hCγ))
                    (by norm_num)) (div_nonneg hDξ0 hlog2sq.le))
              _ = C₀ := mul_one _
          exact h2
  · have hsre : (0 : ℝ) < s.re := by linarith
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hsre
      simp at hsre
    have hs12 : (1 : ℝ) / 2 ≤ s.re := by linarith
    have hζne : riemannZeta s ≠ 0 := by
      by_contra h0
      by_cases h1 : (1 : ℝ) ≤ s.re
      · have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re
          (1 : DirichletCharacter ℂ 1) (Or.inr hs1') h1
        rw [DirichletCharacter.LFunction_modOne_eq] at hL
        exact hL h0
      · push Not at h1
        have h0' : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
          rwa [DirichletCharacter.LFunction_modOne_eq]
        have heq : s.re = 1 / 2 := hGRH 1 (1 : DirichletCharacter ℂ 1) s hsre h1 h0'
        linarith
    have hident := zetaXi_logDeriv_eq hsre hs0 hs1' hζne
    have hgident := zetaPoleRemoved_logDeriv_eq hs1' hζne
    have hdecomp : deriv zetaXi s / zetaXi s
        = deriv zetaPoleRemoved s / zetaPoleRemoved s + 1 / s
          + deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
      rw [hident, hgident]
      ring
    rw [hdecomp]
    have hgb' := hgb ε hε hε1 s hs1 hs2
    have hγb' := hγb s hs12 hs2
    have hsinv : ‖(1 : ℂ) / s‖ ≤ 2 := by
      rw [norm_div, norm_one]
      have hsnorm : (1 : ℝ) / 2 ≤ ‖s‖ := by
        have h := Complex.abs_re_le_norm s
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.re)] at h
        linarith
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hsnorm
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
      exact h
    calc ‖deriv zetaPoleRemoved s / zetaPoleRemoved s + 1 / s
            + deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖
        ≤ ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ + ‖(1 : ℂ) / s‖
            + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := by
          calc ‖deriv zetaPoleRemoved s / zetaPoleRemoved s + 1 / s
                  + deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖
              ≤ ‖deriv zetaPoleRemoved s / zetaPoleRemoved s + 1 / s‖
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := norm_add_le _ _
            _ ≤ (‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ + ‖(1 : ℂ) / s‖)
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ + ‖(1 : ℂ) / s‖
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := by ring
      _ ≤ (Cg / ε) * (Real.log (|s.im| + 2)) ^ 2 + 2
            + Cγ * Real.log (|s.im| + 2) :=
          add_le_add (add_le_add hgb' hsinv) hγb'
      _ ≤ (Cg / ε) * (Real.log (|s.im| + 2)) ^ 2 + 10 * (Real.log (|s.im| + 2)) ^ 2
            + (2 * Cγ) * (Real.log (|s.im| + 2)) ^ 2 := by
          apply add_le_add _ _
          · apply add_le_add le_rfl _
            calc (2 : ℝ) = 2 * 1 := by ring
              _ ≤ 2 * (5 * (Real.log (|s.im| + 2)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hone (by norm_num)
              _ = 10 * (Real.log (|s.im| + 2)) ^ 2 := by ring
          · calc Cγ * Real.log (|s.im| + 2) ≤ Cγ * (2 * (Real.log (|s.im| + 2)) ^ 2) :=
                mul_le_mul_of_nonneg_left hlogle hCγ
              _ = (2 * Cγ) * (Real.log (|s.im| + 2)) ^ 2 := by ring
      _ = (Cg / ε + 2 * Cγ + 10) * (Real.log (|s.im| + 2)) ^ 2 := by ring
      _ ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hC₀ge (sq_nonneg _)

end Transfer

/-- Zeta gap part 1 CLOSES: the pole-subtracted off-line bound for `ζ`
under GRH, from `zetaXiLogDerivOffLineBound_of_GRH` plus the
already-proved reduction `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound`. -/
theorem zetaLogDerivOffLineBound_of_GRH (hGRH : GRHZerosOnLine) :
    zetaLogDerivOffLineBound :=
  zetaLogDerivOffLineBound_of_zetaXiLogDerivBound hGRH
    (zetaXiLogDerivOffLineBound_of_GRH hGRH)

#print axioms ExplicitFormulaCore.zetaXiLogDerivOffLineBound_of_GRH
#print axioms ExplicitFormulaCore.zetaLogDerivOffLineBound_of_GRH

end ExplicitFormulaCore
