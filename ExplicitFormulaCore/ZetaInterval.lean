import ExplicitFormulaCore.ZetaBound

/-!
# The sharp interval zero count for ζ (3CORE-2, ZINT burner, Dec 9, 2026)

Target: `zetaIntervalZeroCountBound` (stated in `ZetaBound.lean`): the
multiplicity-weighted number of `zetaXi`-zeros in the disc of radius `2`
about `2 + it` is `O(log (|t| + 2))`.

## Why `zetaXi` + Jensen alone loses

`‖zetaXi (2 + it)‖` is exponentially small (the `Γℝ` factor, `e^{-(π/4)|t|}`),
while the wide sup bound (Z2) is polynomial, so Jensen from (Z2) loses
`(π/4)|t|`. The fix, following the χ ≠ 1 convexity route in `LogDeriv.lean`
(B2 → D1), is to work with the **pole-removed zeta function**

  `g(s) = (s - 1) * ζ(s)`  (with `g(1) = 1`, the removable singularity filled),

which is entire, has the same zeros as `ζ` in the strip, has
`‖g(2 + it)‖ ≥ 1/4` (Dirichlet series, `LFunction_norm_ge_quarter_of_re_eq_two`),
and satisfies a **polynomial convexity bound** on `-1 ≤ Re z ≤ 2`
(`zetaPoleRemovedConvexityBound`, C = 216, A = 5/2), proved by three-lines
on `g(z) * (z + 2)^(-5/2)` exactly as in `LFunctionConvexityBound_of_primitive`:
the `Re z = -1` boundary comes from the functional equation for `Λ`
(`completedRiemannZeta_one_sub`) plus the sharp gamma ratio `gamma_ratio_even`,
the `Re z = 2` boundary from the Dirichlet series, and the growth input from
the completed-function strip bound plus the gamma lower bound
`gamma_norm_ge_of_mem_strip`.

Jensen for `g` then gives the interval count for `g`, and the divisor
transfer (`zetaXi_divisor_eq_zetaPoleRemoved_divisor`) moves it to `zetaXi`:
on the disc, `zetaXi = (s * Γℝ s) * g` up to the point `s = 0` (where both
functions are nonzero), and `s * Γℝ s` is analytic and nonzero at every
point of the disc except `0`.

No `sorry` in this file.
-/

open scoped Topology

namespace ExplicitFormulaCore

/-- The pole-removed zeta function: `(s - 1) * ζ(s)` for `s ≠ 1`, and `1`
at `s = 1` (the value of the removable singularity, since `(s-1)ζ(s) → 1`). -/
noncomputable def zetaPoleRemoved (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zetaPoleRemoved_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaPoleRemoved s = (s - 1) * riemannZeta s := by
  simp [zetaPoleRemoved, hs]

theorem zetaPoleRemoved_one : zetaPoleRemoved 1 = 1 := by
  simp [zetaPoleRemoved]

/-- The local model of `g` near `s = 1`: `(s-1) * zetaReg s + 1 / Γℝ s`,
analytic near `1` (via `zetaReg`, proved analytic on `ball 1 1` in
`ZetaBound.lean`), and equal to `g` on `ball 1 1`. -/
theorem differentiableAt_zetaPoleRemoved_of_eq_one :
    DifferentiableAt ℂ zetaPoleRemoved 1 := by
  have hEq : zetaPoleRemoved =ᶠ[𝓝 (1 : ℂ)]
      fun s => (s - 1) * zetaReg s + 1 / Complex.Gammaℝ s := by
    show ∀ᶠ s in 𝓝 (1 : ℂ),
      zetaPoleRemoved s = (s - 1) * zetaReg s + 1 / Complex.Gammaℝ s
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨1, one_pos, fun s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hsre : (0 : ℝ) < s.re := by
      have h := Complex.abs_re_le_norm (s - 1)
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre] at h
      rw [abs_le] at h
      linarith [h.1]
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
    by_cases hs1 : s = 1
    · subst hs1
      simp [zetaPoleRemoved, Complex.Gammaℝ_one]
    · rw [zetaPoleRemoved_eq_of_ne_one hs1, zetaReg_eq hsre hs1]
      field_simp
      ring
  have hdiff : DifferentiableAt ℂ
      (fun s => (s - 1) * zetaReg s + 1 / Complex.Gammaℝ s) 1 := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (s - 1) * zetaReg s) 1 := by
      apply DifferentiableAt.mul _ (differentiableAt_zetaReg (by simp))
      exact (differentiableAt_id.sub_const 1)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => 1 / Complex.Gammaℝ s) 1 := by
      apply DifferentiableAt.div (differentiableAt_const 1)
        (hasDerivAt_Gammaℝ (by simp : (0 : ℝ) < (1 : ℂ).re)).differentiableAt
      rw [Complex.Gammaℝ_one]
      norm_num
    exact h1.add h2
  exact (Filter.EventuallyEq.differentiableAt_iff hEq).mpr hdiff

theorem differentiableAt_zetaPoleRemoved_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleRemoved s := by
  have hEq : zetaPoleRemoved =ᶠ[𝓝 s] fun u => (u - 1) * riemannZeta u := by
    show ∀ᶠ u in 𝓝 s, zetaPoleRemoved u = (u - 1) * riemannZeta u
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨‖s - 1‖, norm_pos_iff.mpr (sub_ne_zero.mpr hs), fun u hu => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hu1 : u ≠ 1 := by
      intro h1
      have h2 : ‖u - s‖ = ‖s - 1‖ := by rw [h1]; exact norm_sub_rev _ _
      have hpos : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
      linarith
    exact zetaPoleRemoved_eq_of_ne_one hu1
  have hdiff : DifferentiableAt ℂ (fun u => (u - 1) * riemannZeta u) s := by
    apply DifferentiableAt.mul _ (differentiableAt_riemannZeta hs)
    exact (differentiableAt_id.sub_const 1)
  exact (Filter.EventuallyEq.differentiableAt_iff hEq).mpr hdiff

/-- `g` is entire. -/
theorem differentiable_zetaPoleRemoved : Differentiable ℂ zetaPoleRemoved := by
  intro s
  by_cases hs : s = 1
  · subst hs
    exact differentiableAt_zetaPoleRemoved_of_eq_one
  · exact differentiableAt_zetaPoleRemoved_of_ne_one hs

theorem zetaPoleRemoved_analyticOnNhd {R : ℝ} :
    AnalyticOnNhd ℂ zetaPoleRemoved (Metric.closedBall (2 : ℂ) R) := by
  intro x _
  exact Differentiable.analyticAt differentiable_zetaPoleRemoved x

theorem zetaPoleRemoved_zero : zetaPoleRemoved 0 = 1 / 2 := by
  rw [zetaPoleRemoved_eq_of_ne_one (by norm_num : (0 : ℂ) ≠ 1), riemannZeta_zero]
  norm_num

theorem zetaPoleRemoved_zero_ne_zero : zetaPoleRemoved 0 ≠ 0 := by
  rw [zetaPoleRemoved_zero]
  norm_num

/-! ## Boundary bounds for `g` -/

/-- `ζ` on `Re z = -1`, via the functional equation for `Λ` and the sharp
gamma ratio (even case): `‖ζ(z)‖ ≤ (π²/6) * π^(-3/2) * (|t|+2)^(3/2)`. -/
theorem riemannZeta_norm_le_on_re_neg_one {z : ℂ} (hz : z.re = -1) :
    ‖riemannZeta z‖ ≤ (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
      * (|z.im| + 2) ^ (3 / 2 : ℝ) := by
  set t := z.im with htdef
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have h1z : (1 - z) ≠ 0 := by
    intro h
    have hre : (1 - z).re = 2 := by
      simp only [Complex.sub_re, Complex.one_re, hz]
      norm_num
    rw [h] at hre
    simp at hre
  have hzform : z = -1 + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hz, htdef]
  have h12 : (1 - z) / 2 = 1 - (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have hz2 : z / 2 = -1 / 2 + (t : ℂ) * Complex.I / 2 := by rw [hzform]; ring
  have hΓz : Complex.Gammaℝ z ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    apply mul_ne_zero _ (Complex.Gamma_ne_zero _)
    · exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    · intro m
      rw [hz2]
      intro h0
      have hre : (-1 / 2 : ℝ) = -((m : ℕ) : ℝ) := by
        have h := congrArg Complex.re h0
        simpa using h
      have h2 : (2 * m : ℕ) = 1 := by
        have h3 : ((2 * m : ℕ) : ℝ) = 1 := by
          push_cast
          linarith [hre]
        exact_mod_cast h3
      omega
  have hFE : riemannZeta z
      = Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z * riemannZeta (1 - z) := by
    have hΛ : completedRiemannZeta (1 - z) = completedRiemannZeta z :=
      completedRiemannZeta_one_sub z
    have h1 : completedRiemannZeta (1 - z)
        = Complex.Gammaℝ (1 - z) * riemannZeta (1 - z) := by
      have h := riemannZeta_def_of_ne_zero h1z
      rw [eq_div_iff (Complex.Gammaℝ_ne_zero_of_re_pos (by
        have hre : (1 - z).re = 2 := by
          simp only [Complex.sub_re, Complex.one_re, hz]
          norm_num
        linarith))] at h
      rw [mul_comm] at h
      exact h.symm
    have h2 : completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
      have h := riemannZeta_def_of_ne_zero hz0
      rw [eq_div_iff hΓz] at h
      rw [mul_comm] at h
      exact h.symm
    rw [h1, h2] at hΛ
    have hΓ1z : Complex.Gammaℝ (1 - z) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
      have hre : (1 - z).re = 2 := by
        simp only [Complex.sub_re, Complex.one_re, hz]
        norm_num
      linarith)
    rw [div_mul_eq_mul_div, eq_div_iff hΓz, mul_comm (riemannZeta z)]
    exact hΛ.symm
  have hζ2 : ‖riemannZeta (1 - z)‖ ≤ Real.pi ^ 2 / 6 := by
    have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
      (show (2 : ℝ) ≤ (1 - z).re by
        simp only [Complex.sub_re, Complex.one_re, hz]
        norm_num)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hratio : ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖
      ≤ Real.pi ^ (-(3 / 2 : ℝ)) * (|t| + 2) ^ (3 / 2 : ℝ) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_div, norm_mul, norm_mul,
      h12, hz2]
    have hpi1 : ‖(Real.pi : ℂ) ^ (-(1 - z) / 2)‖ = Real.pi ^ (-1 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-(1 - z) / 2).re = -1 := by
        simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, hz]
        norm_num
      rw [hre]
    have hpi2 : ‖(Real.pi : ℂ) ^ (-z / 2)‖ = Real.pi ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-z / 2).re = 1 / 2 := by
        simp only [Complex.neg_re, Complex.div_ofNat_re, hz]
        norm_num
      rw [hre]
    rw [hpi1, hpi2]
    have hgr := gamma_ratio_even (t := t)
    have hpi32 : Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ)
        = Real.pi ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_sub Real.pi_pos]
      norm_num
    have hgr2 : ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
          / ‖Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖
        ≤ (|t| + 2) ^ (3 / 2 : ℝ) := by
      rw [← norm_div]
      exact hgr
    calc Real.pi ^ (-1 : ℝ) * ‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
            / (Real.pi ^ (1 / 2 : ℝ) * ‖Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖)
        = (Real.pi ^ (-1 : ℝ) / Real.pi ^ (1 / 2 : ℝ))
            * (‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
              / ‖Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖) := by ring
      _ = Real.pi ^ (-(3 / 2 : ℝ))
            * (‖Complex.Gamma (1 - (t : ℂ) * Complex.I / 2)‖
              / ‖Complex.Gamma (-1 / 2 + (t : ℂ) * Complex.I / 2)‖) := by rw [hpi32]
      _ ≤ Real.pi ^ (-(3 / 2 : ℝ)) * (|t| + 2) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hgr2 (Real.rpow_nonneg Real.pi_pos.le _)
  rw [hFE, norm_mul]
  calc ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖ * ‖riemannZeta (1 - z)‖
      ≤ (Real.pi ^ (-(3 / 2 : ℝ)) * (|t| + 2) ^ (3 / 2 : ℝ)) * (Real.pi ^ 2 / 6) :=
        mul_le_mul hratio hζ2 (norm_nonneg _) (by positivity)
    _ = (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ)) * (|t| + 2) ^ (3 / 2 : ℝ) := by
        ring

/-- `g` on `Re z = -1`: `‖g(z)‖ ≤ (π²/6) * π^(-3/2) * (|t|+2) * (|t|+2)^(3/2)`,
from the `ζ` bound and `‖z - 1‖ ≤ |t| + 2`. -/
theorem zetaPoleRemoved_norm_le_on_re_neg_one {z : ℂ} (hz : z.re = -1) :
    ‖zetaPoleRemoved z‖ ≤ (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
      * (|z.im| + 2) * (|z.im| + 2) ^ (3 / 2 : ℝ) := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  rw [zetaPoleRemoved_eq_of_ne_one hz1, norm_mul]
  have hζ := riemannZeta_norm_le_on_re_neg_one hz
  have hpre : ‖z - 1‖ ≤ |z.im| + 2 := by
    calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.im| + 2 := by
          have hre : (z - 1).re = -2 := by
            have h1 : (z - 1).re = z.re - 1 := by simp
            rw [h1, hz]
            norm_num
          have him : (z - 1).im = z.im := by simp
          rw [hre, him, show |(-2 : ℝ)| = 2 by norm_num]
          ring
  calc ‖z - 1‖ * ‖riemannZeta z‖
      ≤ (|z.im| + 2) * ((Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
          * (|z.im| + 2) ^ (3 / 2 : ℝ)) :=
        mul_le_mul hpre hζ (norm_nonneg _) (by positivity)
    _ = (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
          * (|z.im| + 2) * (|z.im| + 2) ^ (3 / 2 : ℝ) := by ring

/-- `g` on `Re z = 2`: `‖g(z)‖ ≤ (π²/6) * ‖z - 1‖`, from the Dirichlet
series bound for `ζ`. -/
theorem zetaPoleRemoved_norm_le_on_re_two {z : ℂ} (hz : z.re = 2) :
    ‖zetaPoleRemoved z‖ ≤ (Real.pi ^ 2 / 6) * ‖z - 1‖ := by
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  rw [zetaPoleRemoved_eq_of_ne_one hz1, norm_mul]
  have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
    have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
      (by linarith [hz] : (2 : ℝ) ≤ z.re)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z - 1‖ * (Real.pi ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hζ (norm_nonneg _)
    _ = (Real.pi ^ 2 / 6) * ‖z - 1‖ := by ring


/-! ## Convexity bound for `g` (three-lines) -/

/-- Crude bound for `f(z) = g(z) * (z+2)^(-5/2)` on the strip when
`|Im z| ≥ 1`, from the completed-function strip bound (`‖Λ‖ ≤ 7`) plus
the gamma lower bound `gamma_norm_ge_of_mem_strip`. -/
lemma zetaPoleRemoved_mul_cpow_norm_le_of_mem_strip {z : ℂ}
    (hz0 : -1 < z.re) (hz1 : z.re < 2) (ht : 1 ≤ |z.im|) :
    ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖
      ≤ 8 * Real.exp (200 * Real.exp |z.im|) := by
  set t := z.im with htdef
  set R := |t| + 5 with hRdef
  have hRpos : (0 : ℝ) < R := by rw [hRdef]; positivity
  have hPpos : (0 : ℝ) < (3 * R) ^ R := Real.rpow_pos_of_pos (by linarith [hRpos]) _
  have hPnn : (0 : ℝ) ≤ (3 * R) ^ R := hPpos.le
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
  have hcpow : ‖(z + 2) ^ (-5 / 2 : ℂ)‖ ≤ 1 := by
    have h := norm_cpow_ofReal hz2ne (-5 / 2 : ℝ)
    rw [show ((-5 / 2 : ℝ) : ℂ) = (-5 / 2 : ℂ) by norm_cast] at h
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
  -- `‖Λ z‖ ≤ 7` from the strip bound for `Λ₀`.
  have hΛbound : ‖completedRiemannZeta z‖ ≤ 7 := by
    have hstrip := completedRiemannZeta₀_norm_le_strip hz0.le hz1.le
    have hpi2 : Real.pi ^ 2 ≤ 10 := by
      have h := Real.pi_lt_d2
      have hpos := Real.pi_pos
      nlinarith [h, hpos]
    have hC0 : ‖completedRiemannZeta₀ z‖ ≤ 5 := by
      calc ‖completedRiemannZeta₀ z‖ ≤ Real.pi ^ 2 / 3 + 3 / 2 := hstrip
        _ ≤ 10 / 3 + 3 / 2 := by linarith [hpi2]
        _ ≤ 5 := by norm_num
    have h1z : ‖(1 : ℂ) / z‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hzn : (1 : ℝ) ≤ ‖z‖ := by
        calc (1 : ℝ) ≤ |z.im| := ht
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hzn
      simpa using h
    have h1mz : ‖(1 : ℂ) / (1 - z)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hzn : (1 : ℝ) ≤ ‖1 - z‖ := by
        calc (1 : ℝ) ≤ |z.im| := ht
          _ = |(1 - z).im| := by simp
          _ ≤ ‖1 - z‖ := Complex.abs_im_le_norm _
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hzn
      simpa using h
    have hΛeq : completedRiemannZeta z
        = completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) := by
      have h := completedRiemannZeta_eq z
      rw [h]
    rw [hΛeq]
    calc ‖completedRiemannZeta₀ z - 1 / z - 1 / (1 - z)‖
        ≤ ‖completedRiemannZeta₀ z‖ + ‖(1 : ℂ) / z‖ + ‖(1 : ℂ) / (1 - z)‖ := by
          calc ‖completedRiemannZeta₀ z - 1 / z - 1 / (1 - z)‖
              ≤ ‖completedRiemannZeta₀ z - 1 / z‖ + ‖(1 : ℂ) / (1 - z)‖ := norm_sub_le _ _
            _ ≤ (‖completedRiemannZeta₀ z‖ + ‖(1 : ℂ) / z‖) + ‖(1 : ℂ) / (1 - z)‖ :=
                add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 5 + 1 + 1 := add_le_add (add_le_add hC0 h1z) h1mz
      _ = 7 := by norm_num
  -- Gamma lower bound for `Γℝ z`.
  have hγmin : 1 / (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)
      ≤ ‖Complex.Gammaℝ z‖ := by
    have hΓu : 1 / (4 * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)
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
      have hpi2 : Real.pi * (|t| / 2) = Real.pi * |t| / 2 := by ring
      rw [hpi2] at h
      exact h
    have hpi : Real.pi ^ (-1 : ℝ) ≤ ‖(Real.pi : ℂ) ^ (-z / 2)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_rpow_of_exponent_le
        (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
      have hre : (-z / 2 : ℂ).re = -z.re / 2 := by simp
      rw [hre]
      linarith [hz1]
    rw [Complex.Gammaℝ_def, norm_mul]
    calc 1 / (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)
        = Real.pi ^ (-1 : ℝ) * (1 / (4 * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)) := by
          rw [Real.rpow_neg_one]
          field_simp
      _ ≤ ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖ :=
          mul_le_mul hpi hΓu (by positivity) (by positivity)
  have hγpos : (0 : ℝ) < ‖Complex.Gammaℝ z‖ :=
    lt_of_lt_of_le (by positivity) hγmin
  have hz0ne : z ≠ 0 := by
    intro h0
    have ht0 : (1 : ℝ) ≤ |z.im| := ht
    rw [h0] at ht0
    norm_num at ht0
  have hζ : ‖riemannZeta z‖
      ≤ 7 * (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R) := by
    have h := riemannZeta_def_of_ne_zero hz0ne
    have h1 : ‖Complex.Gammaℝ z‖⁻¹
        ≤ (1 : ℝ) / ((1 : ℝ) / (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hγmin
    rw [one_div_one_div] at h1
    rw [h, norm_div, div_eq_mul_inv]
    exact mul_le_mul hΛbound h1 (by positivity) (by norm_num)
  have hz1ne : z ≠ 1 := by
    intro h1
    have ht0 : (1 : ℝ) ≤ |z.im| := ht
    rw [h1] at ht0
    norm_num at ht0
  have hg : ‖zetaPoleRemoved z‖
      ≤ (3 * R) ^ R * (7 * (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)) := by
    rw [zetaPoleRemoved_eq_of_ne_one hz1ne, norm_mul]
    apply mul_le_mul _ hζ (norm_nonneg _) (by positivity)
    calc ‖z - 1‖ ≤ 3 + |t| := by
          calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
            _ ≤ 3 + |t| := by
                have hre : |(z - 1).re| ≤ 3 := by
                  rw [abs_le]
                  have h1 : (z - 1).re = z.re - 1 := by simp
                  rw [h1]
                  constructor <;> linarith [hz0, hz1]
                have him : |(z - 1).im| = |t| := by simp [htdef]
                linarith [hre, him]
      _ ≤ 3 * R := by rw [hRdef]; linarith [abs_nonneg t]
      _ ≤ (3 * R) ^ R := by
          have h : (3 * R) ^ R = (3 * R) ^ (1 : ℝ) * (3 * R) ^ (R - 1) := by
            rw [← Real.rpow_add (by linarith [hRpos] : (0 : ℝ) < 3 * R)]
            congr 1
            ring
          rw [h, Real.rpow_one]
          calc (3 * R) = (3 * R) * 1 := (mul_one _).symm
            _ ≤ (3 * R) * (3 * R) ^ (R - 1) := by
                apply mul_le_mul_of_nonneg_left _ (by linarith [hRpos])
                exact Real.one_le_rpow (by linarith [hRpos] : (1 : ℝ) ≤ 3 * R)
                  (by rw [hRdef]; linarith [abs_nonneg t] : (0 : ℝ) ≤ R - 1)
  have hnum : (3 * R) ^ R * (7 * (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R))
      ≤ Real.exp (200 * Real.exp |t|) := by
    have hRlog : (3 * R) ^ R = Real.exp (Real.log (3 * R) * R) :=
      Real.rpow_def_of_pos (by positivity) _
    have hRlog2 : Real.log (3 * R) * R ≤ 3 * R ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 * R by positivity)
      calc Real.log (3 * R) * R ≤ (3 * R - 1) * R :=
            mul_le_mul_of_nonneg_right h hRpos.le
        _ = 3 * R ^ 2 - R := by ring
        _ ≤ 3 * R ^ 2 := by linarith [hRpos.le]
    have hsq : ((3 * R) ^ R) ^ 2 ≤ Real.exp (6 * R ^ 2) := by
      calc ((3 * R) ^ R) ^ 2
          = Real.exp (Real.log (3 * R) * R) * Real.exp (Real.log (3 * R) * R) := by
            rw [hRlog, pow_two]
        _ = Real.exp (Real.log (3 * R) * R + Real.log (3 * R) * R) := by
            rw [← Real.exp_add]
        _ ≤ Real.exp (6 * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            linarith [hRlog2]
    have hpi28 : (28 : ℝ) * Real.pi ≤ Real.exp 10 := by
      have he5 : (12.25 : ℝ) ≤ Real.exp 5 := by
        have h := hexp 5 (by norm_num)
        nlinarith [h]
      have h10 : Real.exp 10 = (Real.exp 5) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        norm_num
      rw [h10]
      have hpi315 : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
      nlinarith [he5, hpi315]
    calc (3 * R) ^ R * (7 * (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R))
        = 28 * Real.pi * Real.exp (Real.pi * |t| / 2) * ((3 * R) ^ R) ^ 2 := by
          rw [pow_two]
          ring
      _ ≤ Real.exp 10 * Real.exp (Real.pi * |t| / 2) * Real.exp (6 * R ^ 2) := by
          apply mul_le_mul _ hsq (by positivity) (by positivity)
          apply mul_le_mul hpi28 (le_refl _) (by positivity) (by positivity)
      _ = Real.exp (10 + Real.pi * |t| / 2 + 6 * R ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (200 * Real.exp |t|) := by
          apply Real.exp_le_exp.mpr
          have he := hexp |t| (abs_nonneg _)
          have hpi315 : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
          rw [hRdef]
          nlinarith [he, hpi315, abs_nonneg t]
  calc ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖
      = ‖zetaPoleRemoved z‖ * ‖(z + 2) ^ (-5 / 2 : ℂ)‖ := norm_mul _ _
    _ ≤ ‖zetaPoleRemoved z‖ * 1 :=
        mul_le_mul_of_nonneg_left hcpow (norm_nonneg _)
    _ = ‖zetaPoleRemoved z‖ := mul_one _
    _ ≤ (3 * R) ^ R * (7 * (4 * Real.pi * Real.exp (Real.pi * |t| / 2) * (3 * R) ^ R)) := hg
    _ ≤ Real.exp (200 * Real.exp |t|) := hnum
    _ ≤ 8 * Real.exp (200 * Real.exp |t|) := by
        calc Real.exp (200 * Real.exp |t|)
            = 1 * Real.exp (200 * Real.exp |t|) := (one_mul _).symm
          _ ≤ 8 * Real.exp (200 * Real.exp |t|) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

/-- The `IsBigO` growth hypothesis for `f(z) = g(z) * (z+2)^(-5/2)` on the
strip, with `c = 1 < π/3` and `B = 200`. -/
lemma zetaPoleRemoved_mul_cpow_isBigO_strip :
    (fun z : ℂ => zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)) =O[
      Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
      fun z : ℂ => Real.exp (200 * Real.exp (1 * |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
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
  exact zetaPoleRemoved_mul_cpow_norm_le_of_mem_strip hz0 hz1 ht

/-- Convexity bound for the pole-removed zeta function: `‖g(z)‖ ≤ 216 *
(|Im z| + 2)^(5/2)` for `-1 ≤ Re z ≤ 2`. -/
def zetaPoleRemovedConvexityBound : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
    ‖zetaPoleRemoved z‖ ≤ C * (|z.im| + 2) ^ A

theorem zetaPoleRemoved_norm_le_strip {z : ℂ} (hz0 : -1 ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖zetaPoleRemoved z‖ ≤ 216 * (|z.im| + 2) ^ (5 / 2 : ℝ) := by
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
      (fun z : ℂ => zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ))
      (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) := by
    refine ⟨?_, ?_⟩
    · have hd1 : DifferentiableOn ℂ zetaPoleRemoved
          (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) :=
        differentiable_zetaPoleRemoved.differentiableOn
      have hd2 : DifferentiableOn ℂ (fun z : ℂ => (z + 2) ^ (-5 / 2 : ℂ))
          (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2) :=
        (differentiableOn_id.add (differentiableOn_const (2 : ℂ))).cpow_const hslit
      exact hd1.mul hd2
    · have hclosure : closure (Complex.re ⁻¹' Set.Ioo (-1 : ℝ) 2)
          ⊆ Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2 :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      have hc1 : ContinuousOn zetaPoleRemoved
          (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
        differentiable_zetaPoleRemoved.continuous.continuousOn
      have hc2 : ContinuousOn (fun z : ℂ => (z + 2) ^ (-5 / 2 : ℂ))
          (Complex.re ⁻¹' Set.Icc (-1 : ℝ) 2) :=
        (continuousOn_id.add (continuousOn_const (c := (2 : ℂ)))).cpow_const hslit'
      exact (hc1.mul hc2).mono hclosure
  -- (ii) boundary bound on Re z = 2
  have hle_b : ∀ z : ℂ, z.re = 2 →
      ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖ ≤ 36 := by
    intro z hz
    have hz2ne : z + 2 ≠ 0 := by
      intro h
      have h0 : (z + 2).re = 0 := by rw [h]; simp
      have h1 : (z + 2).re = z.re + 2 := by simp
      rw [h1, hz] at h0; norm_num at h0
    have hcpow : ‖(z + 2) ^ (-5 / 2 : ℂ)‖ = ‖z + 2‖ ^ (-(5 / 2 : ℝ)) := by
      have h := norm_cpow_ofReal hz2ne (-5 / 2 : ℝ)
      rw [show ((-5 / 2 : ℝ) : ℂ) = (-5 / 2 : ℂ) by norm_cast,
        show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num] at h
      exact h
    have hpre : ‖z - 1‖ ≤ ‖z + 2‖ := by
      have h1 : ‖z - 1‖ ^ 2 = 1 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z - 1).re = 1 := by
          have h2 : (z - 1).re = z.re - 1 := by simp
          rw [h2, hz]; norm_num
        have him : (z - 1).im = z.im := by simp
        rw [hre, him]; ring
      have h2 : ‖z + 2‖ ^ 2 = 16 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (z + 2).re = 4 := by
          have h3 : (z + 2).re = z.re + 2 := by simp
          rw [h3, hz]; norm_num
        have him : (z + 2).im = z.im := by simp
        rw [hre, him]; ring
      have hle : ‖z - 1‖ ^ 2 ≤ ‖z + 2‖ ^ 2 := by rw [h1, h2]; linarith [sq_nonneg z.im]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
    have hg := zetaPoleRemoved_norm_le_on_re_two hz
    have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
      have h := Real.pi_lt_d2
      have hpos := Real.pi_pos
      nlinarith [h, hpos]
    calc ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖
        = ‖zetaPoleRemoved z‖ * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) := by
          rw [norm_mul, hcpow]
      _ ≤ ((Real.pi ^ 2 / 6) * ‖z - 1‖) * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ ((Real.pi ^ 2 / 6) * ‖z + 2‖) * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpre (by positivity))
            (by positivity)
      _ = (Real.pi ^ 2 / 6) * (‖z + 2‖ * ‖z + 2‖ ^ (-(5 / 2 : ℝ))) := by ring
      _ = (Real.pi ^ 2 / 6) * ‖z + 2‖ ^ (-(3 / 2 : ℝ)) := by
          congr 1
          have e : ‖z + 2‖ * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) = ‖z + 2‖ ^ (-(3 / 2 : ℝ)) := by
            have h : ‖z + 2‖ ^ (-(5 / 2 : ℝ))
                = ‖z + 2‖ ^ (-(3 / 2 : ℝ)) * ‖z + 2‖ ^ (-1 : ℝ) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < ‖z + 2‖)]
              congr 1
              norm_num
            have hnn : ‖z + 2‖ ≠ 0 := norm_ne_zero_iff.mpr hz2ne
            rw [h, Real.rpow_neg_one]
            field_simp
          exact e
      _ ≤ (Real.pi ^ 2 / 6) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
          have h4 : (4 : ℝ) ≤ ‖z + 2‖ := by
            have h := Complex.abs_re_le_norm (z + 2)
            have hre : (z + 2).re = 4 := by
              have h3 : (z + 2).re = z.re + 2 := by simp
              rw [h3, hz]; norm_num
            rw [hre, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
            exact h
          linarith
      _ ≤ 36 := by linarith [hpi]
  -- (iii) boundary bound on Re z = -1
  have hle_a : ∀ z : ℂ, z.re = -1 →
      ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖ ≤ 36 := by
    intro z hz
    set t := z.im with htdef
    have hz2ne : z + 2 ≠ 0 := by
      intro h
      have h0 : (z + 2).re = 0 := by rw [h]; simp
      have h1 : (z + 2).re = z.re + 2 := by simp
      rw [h1, hz] at h0; norm_num at h0
    have hcpow : ‖(z + 2) ^ (-5 / 2 : ℂ)‖ = ‖z + 2‖ ^ (-(5 / 2 : ℝ)) := by
      have h := norm_cpow_ofReal hz2ne (-5 / 2 : ℝ)
      rw [show ((-5 / 2 : ℝ) : ℂ) = (-5 / 2 : ℂ) by norm_cast,
        show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num] at h
      exact h
    have hg := zetaPoleRemoved_norm_le_on_re_neg_one hz
    have hCneg : (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ)) ≤ 2 := by
      have h1 : Real.pi ^ 2 / 6 ≤ 2 := by
        have h := Real.pi_lt_d2
        have hpos := Real.pi_pos
        nlinarith [h, hpos]
      have h2 : Real.pi ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
          (by norm_num)
      calc (Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
          ≤ 2 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 := mul_one _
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
    have h52 : (3 : ℝ) ^ (5 / 2 : ℝ) ≤ 18 := by
      have h : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * Real.sqrt 3 := by
        rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          Real.rpow_two, ← Real.sqrt_eq_rpow]
        norm_num
      rw [h]
      have hsqrt : Real.sqrt 3 ≤ 2 := by
        calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc 9 * Real.sqrt 3 ≤ 9 * 2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
        _ = 18 := by norm_num
    have hpow : (|t| + 2) * (|t| + 2) ^ (3 / 2 : ℝ) * ‖z + 2‖ ^ (-(5 / 2 : ℝ))
        = ((|t| + 2) / ‖z + 2‖) ^ (5 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ |t| + 2)
        (by positivity : (0 : ℝ) ≤ ‖z + 2‖),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ ‖z + 2‖)]
      have e : (|t| + 2) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ (5 / 2 : ℝ) := by
        have h : (|t| + 2) ^ (5 / 2 : ℝ)
            = (|t| + 2) ^ (1 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < |t| + 2)]
          congr 1
          norm_num
        rw [h, Real.rpow_one]
      rw [e]
      exact (div_eq_mul_inv _ _).symm
    calc ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖
        = ‖zetaPoleRemoved z‖ * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) := by
          rw [norm_mul, hcpow]
      _ ≤ ((Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ))
            * (|t| + 2) * (|t| + 2) ^ (3 / 2 : ℝ)) * ‖z + 2‖ ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = ((Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ)))
            * ((|t| + 2) * (|t| + 2) ^ (3 / 2 : ℝ) * ‖z + 2‖ ^ (-(5 / 2 : ℝ))) := by
          ring
      _ = ((Real.pi ^ 2 / 6) * Real.pi ^ (-(3 / 2 : ℝ)))
            * (((|t| + 2) / ‖z + 2‖) ^ (5 / 2 : ℝ)) := by rw [hpow]
      _ ≤ 2 * (3 : ℝ) ^ (5 / 2 : ℝ) :=
          mul_le_mul hCneg (Real.rpow_le_rpow (by positivity) hratio (by norm_num))
            (by positivity) (by positivity)
      _ ≤ 2 * 18 := mul_le_mul_of_nonneg_left h52 (by norm_num)
      _ = 36 := by norm_num
  -- (iv) growth input, packaged for vertical_strip
  have hB : ∃ c < Real.pi / (2 - -1), ∃ B,
      (fun z : ℂ => zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)) =O[
        Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨1, ?_, 200, zetaPoleRemoved_mul_cpow_isBigO_strip⟩
    rw [show (2 : ℝ) - -1 = 3 by norm_num]
    linarith [Real.pi_gt_three]
  -- (v) conclude with C = 216, A = 5/2
  have hfz := PhragmenLindelof.vertical_strip hdiff hB hle_a hle_b hz0 hz1
  have hz2ne : z + 2 ≠ 0 := by
    intro h
    have h0 : (z + 2).re = 0 := by rw [h]; simp
    have h1 : (z + 2).re = z.re + 2 := by simp
    rw [h1] at h0; linarith [hz0]
  have hcpow5 : ‖(z + 2) ^ (5 / 2 : ℂ)‖ = ‖z + 2‖ ^ (5 / 2 : ℝ) := by
    have h := norm_cpow_ofReal hz2ne (5 / 2 : ℝ)
    rw [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by simp] at h
    exact h
  have hg_eq : zetaPoleRemoved z
      = (zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)) * (z + 2) ^ (5 / 2 : ℂ) := by
    rw [mul_assoc, ← Complex.cpow_add _ _ hz2ne,
      show (-5 / 2 : ℂ) + (5 / 2 : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one]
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
  have h25 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := by
    have h : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_two, ← Real.sqrt_eq_rpow]
      norm_num
    rw [h]
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := by
            rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    calc 4 * Real.sqrt 2 ≤ 4 * (3 / 2) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = 6 := by norm_num
  calc ‖zetaPoleRemoved z‖
      = ‖(zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)) * (z + 2) ^ (5 / 2 : ℂ)‖ :=
        congrArg _ hg_eq
    _ = ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖ * ‖(z + 2) ^ (5 / 2 : ℂ)‖ :=
        norm_mul _ _
    _ = ‖zetaPoleRemoved z * (z + 2) ^ (-5 / 2 : ℂ)‖ * ‖z + 2‖ ^ (5 / 2 : ℝ) := by
        rw [hcpow5]
    _ ≤ 36 * (2 * (|z.im| + 2)) ^ (5 / 2 : ℝ) :=
        mul_le_mul hfz
          (Real.rpow_le_rpow (by positivity) hnormz2 (by norm_num))
          (by positivity) (by positivity)
    _ = 36 * ((2 : ℝ) ^ (5 / 2 : ℝ) * (|z.im| + 2) ^ (5 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : (0 : ℝ) ≤ |z.im| + 2)]
    _ ≤ 36 * (6 * (|z.im| + 2) ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h25 (by positivity)) (by norm_num)
    _ = 216 * (|z.im| + 2) ^ (5 / 2 : ℝ) := by ring

/-- The convexity bound as a Prop def (for the record). -/
theorem zetaPoleRemovedConvexityBound_proved : zetaPoleRemovedConvexityBound :=
  ⟨216, 5 / 2, by norm_num, by norm_num, fun z hz0 hz1 =>
    zetaPoleRemoved_norm_le_strip hz0 hz1⟩


/-! ## Jensen for `g` and the interval count -/

/-- Centre lower bound for `g`: `‖g(2 + it)‖ ≥ 1/4`, from the Dirichlet
series (`LFunction_norm_ge_quarter_of_re_eq_two`) and `‖1 + it‖ ≥ 1`. -/
theorem zetaPoleRemoved_centre_norm_ge_quarter {t : ℝ} :
    (1 : ℝ) / 4 ≤ ‖zetaPoleRemoved (2 + t * Complex.I)‖ := by
  have hζ : (1 : ℝ) / 4 ≤ ‖riemannZeta (2 + t * Complex.I)‖ := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two (1 : DirichletCharacter ℂ 1) (t := t)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hpre : (1 : ℝ) ≤ ‖(2 + t * Complex.I) - 1‖ := by
    have h := Complex.abs_re_le_norm ((2 + t * Complex.I) - 1)
    have hre : ((2 + t * Complex.I) - 1).re = 1 := by
      rw [show (2 + t * Complex.I) - 1 = 1 + t * Complex.I by ring]
      simp
    rw [hre, abs_one] at h
    exact h
  have hne : (2 + t * Complex.I) ≠ 1 := by
    intro h
    have hre : (2 + t * Complex.I).re = 2 := by simp
    rw [h] at hre
    simp at hre
  rw [zetaPoleRemoved_eq_of_ne_one hne, norm_mul]
  calc (1 : ℝ) / 4 = (1 / 4) * 1 := by ring
    _ ≤ ‖riemannZeta (2 + t * Complex.I)‖ * ‖(2 + t * Complex.I) - 1‖ :=
        mul_le_mul hζ hpre (by norm_num) (norm_nonneg _)
    _ = ‖(2 + t * Complex.I) - 1‖ * ‖riemannZeta (2 + t * Complex.I)‖ := by ring

/-- Jensen divisor count for `g`, conditional on a sup bound — the exact
mirror of `divisor_sum_le_of_sup_bound` for `L`, with the centre value
`‖g(2+it)‖ ≥ 1/4` absorbed into the `4 * M`. -/
theorem divisor_sum_zetaPoleRemoved_le_of_sup_bound {t M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖zetaPoleRemoved z‖ ≤ M) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (5 / 4) := by
  have hgne : zetaPoleRemoved (2 + t * Complex.I) ≠ 0 := by
    intro h0
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    rw [h0, norm_zero] at h
    norm_num at h
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hbound' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(5 : ℝ) / 2|,
      ‖zetaPoleRemoved z‖ ≤ M := by
    intro z hz
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at hz
    exact hbound z hz
  have h := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 2) (R := 5 / 2)
    (f := zetaPoleRemoved) (by norm_num) (by norm_num) hM hA hgne hbound'
  have h54 : (5 : ℝ) / 2 / 2 = 5 / 4 := by norm_num
  rw [h54, show |(2 : ℝ)| = 2 by norm_num] at h
  have hlog : Real.log (M / ‖zetaPoleRemoved (2 + t * Complex.I)‖)
      ≤ Real.log (4 * M) := by
    apply Real.log_le_log (by positivity)
    have hge := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    have hpos : (0 : ℝ) < ‖zetaPoleRemoved (2 + t * Complex.I)‖ :=
      norm_pos_iff.mpr hgne
    rw [div_le_iff₀ hpos]
    have h1 : (1 : ℝ) / 4 * (4 * M)
        ≤ ‖zetaPoleRemoved (2 + t * Complex.I)‖ * (4 * M) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have h2 : (1 : ℝ) / 4 * (4 * M) = M := by ring
    rw [h2] at h1
    calc M ≤ ‖zetaPoleRemoved (2 + t * Complex.I)‖ * (4 * M) := h1
      _ = 4 * M * ‖zetaPoleRemoved (2 + t * Complex.I)‖ := by ring
  refine le_trans h ?_
  exact div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))

/-- The sharp interval zero count for `g`: the multiplicity-weighted number
of `g`-zeros in the disc of radius `2` about `2 + it` is `O(log (|t| + 2))`. -/
theorem zetaPoleRemoved_interval_zero_count :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
        ≤ K * Real.log (|t| + 2) := by
  refine ⟨(Real.log 11232 / Real.log 2 + 3) / Real.log (5 / 4), ?_, ?_⟩
  · apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
    have h1 : (0 : ℝ) ≤ Real.log 11232 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith [div_nonneg h1 h2.le]
  · intro t
    set X : ℝ := |t| + 2 with hXdef
    have hX2 : (2 : ℝ) ≤ X := by rw [hXdef]; linarith [abs_nonneg t]
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hlogX : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) hX2
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogXpos : (0 : ℝ) < Real.log X := lt_of_lt_of_le hlog2pos hlogX
    set M : ℝ := 2808 * X ^ 3 with hMdef
    have hM1 : (1 : ℝ) ≤ M := by
      rw [hMdef]
      calc (1 : ℝ) ≤ 2808 * 8 := by norm_num
        _ ≤ 2808 * X ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX2 3
    have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
        ‖zetaPoleRemoved z‖ ≤ M := by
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
      have hre2 : z.re ≤ 9 / 2 := by
        have h3 := le_abs_self (z.re - 2)
        linarith
      have him2 : |z.im| ≤ |t| + 5 / 2 := by
        calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
          _ ≤ |z.im - t| + |t| := abs_add_le _ _
          _ ≤ 5 / 2 + |t| := by linarith [him]
          _ = |t| + 5 / 2 := by ring
      have h52 : (5 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ 13 := by
        have h : (5 / 2 : ℝ) ^ (5 / 2 : ℝ) = (5 / 2) ^ 2 * Real.sqrt (5 / 2) := by
          have h1 : (5 / 2 : ℝ) ^ (5 / 2 : ℝ)
              = (5 / 2 : ℝ) ^ (2 : ℝ) * (5 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 2)]
            congr 1
            norm_num
          rw [h1, Real.rpow_two, ← Real.sqrt_eq_rpow]
        rw [h]
        have hsqrt : Real.sqrt (5 / 2) ≤ 2 := by
          calc Real.sqrt (5 / 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (5 / 2 : ℝ) ^ 2 * Real.sqrt (5 / 2)
            = (25 / 4) * Real.sqrt (5 / 2) := by norm_num
          _ ≤ (25 / 4) * 2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
          _ = 25 / 2 := by norm_num
          _ ≤ 13 := by norm_num
      by_cases hz2 : z.re ≤ 2
      · have hb := zetaPoleRemoved_norm_le_strip hre1 hz2
        have hbase : |z.im| + 2 ≤ (5 / 2) * X := by
          rw [hXdef]
          linarith [him2, abs_nonneg t]
        have hrpow : (|z.im| + 2) ^ (5 / 2 : ℝ) ≤ ((5 / 2) * X) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        have hXpow : X ^ (5 / 2 : ℝ) ≤ X ^ 3 := by
          rw [← Real.rpow_natCast X 3]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc ‖zetaPoleRemoved z‖ ≤ 216 * (|z.im| + 2) ^ (5 / 2 : ℝ) := hb
          _ ≤ 216 * (((5 / 2) * X) ^ (5 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by norm_num)
          _ = 216 * ((5 / 2 : ℝ) ^ (5 / 2 : ℝ) * X ^ (5 / 2 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 2) (by positivity : (0 : ℝ) ≤ X)]
          _ ≤ 216 * (13 * X ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul h52 hXpow (by positivity) (by positivity)
          _ = 2808 * X ^ 3 := by ring
          _ = M := rfl
      · push Not at hz2
        have hz1ne : z ≠ 1 := by
          intro h1
          rw [h1] at hz2
          norm_num at hz2
        have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
          have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
            (by linarith : (2 : ℝ) ≤ z.re)
          rwa [DirichletCharacter.LFunction_modOne_eq] at h
        have hpre : ‖z - 1‖ ≤ 4 * X := by
          calc ‖z - 1‖ ≤ ‖z‖ + 1 := by
                calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = ‖z‖ + 1 := by rw [norm_one]
            _ ≤ (9 / 2 + |z.im|) + 1 := by
                have hz : ‖z‖ ≤ 9 / 2 + |z.im| := by
                  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
                    _ ≤ 9 / 2 + |z.im| := by
                        have habs : |z.re| ≤ 9 / 2 := by
                          rw [abs_le]
                          constructor <;> linarith [hre1, hre2]
                        linarith
                linarith [hz]
            _ ≤ 4 * X := by rw [hXdef]; linarith [him2, abs_nonneg t]
        calc ‖zetaPoleRemoved z‖
            = ‖z - 1‖ * ‖riemannZeta z‖ := by
              rw [zetaPoleRemoved_eq_of_ne_one hz1ne, norm_mul]
          _ ≤ (4 * X) * (Real.pi ^ 2 / 6) :=
              mul_le_mul hpre hζ (norm_nonneg _) (by positivity)
          _ ≤ (4 * X) * 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
                have h := Real.pi_lt_d2
                have hpos := Real.pi_pos
                nlinarith [h, hpos]
              exact hpi
          _ = 8 * X := by ring
          _ ≤ 8 * X ^ 3 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc X = X ^ 1 := by rw [pow_one]
                _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
          _ ≤ 2808 * X ^ 3 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              norm_num
          _ = M := rfl
    have hcount := divisor_sum_zetaPoleRemoved_le_of_sup_bound (t := t) hM1 hsup
    have hlog4M : Real.log (4 * M) ≤ (Real.log 11232 / Real.log 2 + 3) * Real.log X := by
      have h4M : (4 : ℝ) * M = 11232 * X ^ 3 := by rw [hMdef]; ring
      rw [h4M, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      have h11232 : Real.log 11232 ≤ (Real.log 11232 / Real.log 2) * Real.log X := by
        have h1 : (0 : ℝ) ≤ Real.log 11232 / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by norm_num)) hlog2pos.le
        calc Real.log 11232 = (Real.log 11232 / Real.log 2) * Real.log 2 := by
              rw [div_mul_cancel₀ _ (ne_of_gt hlog2pos)]
          _ ≤ (Real.log 11232 / Real.log 2) * Real.log X :=
              mul_le_mul_of_nonneg_left hlogX h1
      calc Real.log 11232 + 3 * Real.log X
          ≤ (Real.log 11232 / Real.log 2) * Real.log X + 3 * Real.log X := by
            linarith [h11232]
        _ = (Real.log 11232 / Real.log 2 + 3) * Real.log X := by ring
    calc ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
        ≤ Real.log (4 * M) / Real.log (5 / 4) := hcount
      _ ≤ ((Real.log 11232 / Real.log 2 + 3) * Real.log X) / Real.log (5 / 4) :=
          div_le_div_of_nonneg_right hlog4M (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
      _ = ((Real.log 11232 / Real.log 2 + 3) / Real.log (5 / 4)) * Real.log X := by
          rw [div_mul_eq_mul_div]
      _ = ((Real.log 11232 / Real.log 2 + 3) / Real.log (5 / 4)) * Real.log (|t| + 2) := by
          rw [hXdef]

/-! ## Divisor transfer: `zetaXi` and `g` have the same divisor on the disc -/

/-- `zetaXi 0 = 1`. -/
theorem zetaXi_zero : zetaXi 0 = 1 := by
  unfold zetaXi
  simp

/-- At a point `u` of the disc, `Gammaℝ u ≠ 0` and `u / 2` is not a
nonpositive integer (the only bad points are `0, -2, -4, …`, all outside
the disc except `0`). -/
theorem gammaR_ne_zero_of_mem_closedBall_two {t : ℝ} {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 + t * Complex.I) 2) (hu0 : u ≠ 0) :
    Complex.Gammaℝ u ≠ 0 := by
  have hure : (0 : ℝ) ≤ u.re := by
    have h := Complex.abs_re_le_norm (u - (2 + t * Complex.I))
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h := le_trans h hu
    have h2 : (u - (2 + t * Complex.I)).re = u.re - 2 := by simp
    rw [h2] at h
    rw [abs_le] at h
    linarith [h.1]
  have hnotm : ∀ m : ℕ, u / 2 ≠ -((m : ℕ) : ℂ) := by
    intro m hm
    have hre : u.re / 2 = -((m : ℕ) : ℝ) := by
      have h := congrArg Complex.re hm
      simpa using h
    have hm0 : ((m : ℕ) : ℝ) = 0 := by
      have h1 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      linarith [hre, hure]
    have hm0' : m = 0 := by exact_mod_cast hm0
    subst hm0'
    simp at hm
    exact hu0 hm
  rw [Complex.Gammaℝ_def]
  apply mul_ne_zero _ (Complex.Gamma_ne_zero hnotm)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))

/-- `Gammaℝ` is differentiable at any `s` with `-1 < Re s` and `s ≠ 0`
(the only singularities in that half-plane are at `0`, excluded). -/
theorem differentiableAt_gammaR_of_re_gt_neg_one {s : ℂ} (hsre : -1 < s.re)
    (hs0 : s ≠ 0) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hnotm : ∀ m : ℕ, s / 2 ≠ -((m : ℕ) : ℂ) := by
    intro m hm
    have hre : s.re / 2 = -((m : ℕ) : ℝ) := by
      have h := congrArg Complex.re hm
      simpa using h
    have hm0 : m = 0 := by
      have hlt : ((m : ℕ) : ℝ) < 1 := by linarith [hre, hsre]
      exact Nat.cast_lt_one.mp hlt
    subst hm0
    simp at hm
    exact hs0 hm
  have hdef : Complex.Gammaℝ
      = fun s => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext fun s => Complex.Gammaℝ_def s
  rw [hdef]
  apply DifferentiableAt.mul _ _
  · have hd : DifferentiableAt ℂ (fun s : ℂ => -s / 2) s := by fun_prop
    exact hd.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  · have hd : DifferentiableAt ℂ (fun s : ℂ => s / 2) s := by fun_prop
    exact (Complex.differentiableAt_Gamma (s / 2) hnotm).comp s hd

/-- The order of `zetaXi` at a point of the disc equals the order of `g`:
`zetaXi = (s * Γℝ s) * g` near `u`, and `s * Γℝ s` is analytic and nonzero
at `u` (except at `u = 0`, where both functions are nonzero). -/
theorem zetaXi_analyticOrderAt_eq_zetaPoleRemoved {t : ℝ} {u : ℂ}
    (hu : u ∈ Metric.closedBall (2 + t * Complex.I) 2) :
    analyticOrderAt zetaXi u = analyticOrderAt zetaPoleRemoved u := by
  by_cases hu0 : u = 0
  · subst hu0
    have hAξ : AnalyticAt ℂ zetaXi 0 :=
      Differentiable.analyticAt differentiable_zetaXi 0
    have hAg : AnalyticAt ℂ zetaPoleRemoved 0 :=
      Differentiable.analyticAt differentiable_zetaPoleRemoved 0
    rw [(hAξ.analyticOrderAt_eq_zero).mpr (by rw [zetaXi_zero]; norm_num),
      (hAg.analyticOrderAt_eq_zero).mpr zetaPoleRemoved_zero_ne_zero]
  · have hure : (0 : ℝ) ≤ u.re := by
      have h := Complex.abs_re_le_norm (u - (2 + t * Complex.I))
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have h := le_trans h hu
      have h2 : (u - (2 + t * Complex.I)).re = u.re - 2 := by simp
      rw [h2] at h
      rw [abs_le] at h
      linarith [h.1]
    have hΓu : Complex.Gammaℝ u ≠ 0 := gammaR_ne_zero_of_mem_closedBall_two hu hu0
    have hfunAn : AnalyticAt ℂ (fun s : ℂ => s * Complex.Gammaℝ s) u := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨min (‖u‖ / 2) 1, lt_min (div_pos (norm_pos_iff.mpr hu0) (by norm_num))
        one_pos, fun s hs => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have hδ1 : ‖s - u‖ < ‖u‖ / 2 := by
        have h1 : min (‖u‖ / 2) 1 ≤ ‖u‖ / 2 := min_le_left _ _
        linarith
      have hδ2 : ‖s - u‖ < 1 := by
        have h1 : min (‖u‖ / 2) 1 ≤ 1 := min_le_right _ _
        linarith
      have hs0 : s ≠ 0 := by
        intro h0
        have h2 : ‖s - u‖ = ‖u‖ := by rw [h0, zero_sub, norm_neg]
        have hpos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
        linarith [hδ1]
      have hsre : (-1 : ℝ) < s.re := by
        have h := Complex.abs_re_le_norm (s - u)
        have hre : (s - u).re = s.re - u.re := by simp
        rw [hre] at h
        rw [abs_le] at h
        linarith [h.1, hure]
      exact differentiableAt_id.mul (differentiableAt_gammaR_of_re_gt_neg_one hsre hs0)
    have hfun_ne : (fun s : ℂ => s * Complex.Gammaℝ s) u ≠ 0 :=
      mul_ne_zero hu0 hΓu
    have hfunOrd : analyticOrderAt (fun s : ℂ => s * Complex.Gammaℝ s) u = 0 :=
      (hfunAn.analyticOrderAt_eq_zero).mpr hfun_ne
    have hEq : zetaXi =ᶠ[𝓝 u]
        (fun s : ℂ => s * Complex.Gammaℝ s) * zetaPoleRemoved := by
      show ∀ᶠ s in 𝓝 u, zetaXi s
          = s * Complex.Gammaℝ s * zetaPoleRemoved s
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨min (‖u‖ / 2) 1, lt_min (div_pos (norm_pos_iff.mpr hu0) (by norm_num))
        one_pos, fun s hs => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have hδ1 : ‖s - u‖ < ‖u‖ / 2 := by
        have h1 : min (‖u‖ / 2) 1 ≤ ‖u‖ / 2 := min_le_left _ _
        linarith
      have hδ2 : ‖s - u‖ < 1 := by
        have h1 : min (‖u‖ / 2) 1 ≤ 1 := min_le_right _ _
        linarith
      have hs0 : s ≠ 0 := by
        intro h0
        have h2 : ‖s - u‖ = ‖u‖ := by rw [h0, zero_sub, norm_neg]
        have hpos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
        linarith [hδ1]
      have hsre : (-1 : ℝ) < s.re := by
        have h := Complex.abs_re_le_norm (s - u)
        have hre : (s - u).re = s.re - u.re := by simp
        rw [hre] at h
        rw [abs_le] at h
        linarith [h.1, hure]
      have hΓs : Complex.Gammaℝ s ≠ 0 := by
        have hnotm : ∀ m : ℕ, s / 2 ≠ -((m : ℕ) : ℂ) := by
          intro m hm
          have hre : s.re / 2 = -((m : ℕ) : ℝ) := by
            have h := congrArg Complex.re hm
            simpa using h
          have hm0 : m = 0 := by
            have hlt : ((m : ℕ) : ℝ) < 1 := by linarith [hre, hsre]
            exact Nat.cast_lt_one.mp hlt
          subst hm0
          simp at hm
          exact hs0 hm
        rw [Complex.Gammaℝ_def]
        apply mul_ne_zero _ (Complex.Gamma_ne_zero hnotm)
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
      have hΛ : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
        have h := riemannZeta_def_of_ne_zero hs0
        rw [eq_div_iff hΓs] at h
        rw [mul_comm] at h
        exact h.symm
      by_cases hs1 : s = 1
      · subst hs1
        rw [zetaPoleRemoved_one]
        simp [zetaXi, Complex.Gammaℝ_one]
      · have hξ := zetaXi_eq_mul_completedRiemannZeta hs0 hs1
        rw [zetaPoleRemoved_eq_of_ne_one hs1, hξ, hΛ]
        ring
    have hgAn : AnalyticAt ℂ zetaPoleRemoved u :=
      Differentiable.analyticAt differentiable_zetaPoleRemoved u
    rw [analyticOrderAt_congr hEq, analyticOrderAt_mul hfunAn hgAn, hfunOrd, zero_add]

/-- The divisors of `zetaXi` and `g` agree at every point. -/
theorem zetaXi_divisor_eq_zetaPoleRemoved_divisor {t : ℝ} (u : ℂ) :
    MeromorphicOn.divisor zetaXi (Metric.closedBall (2 + t * Complex.I) 2) u
      = MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) 2) u := by
  by_cases hu : u ∈ Metric.closedBall (2 + t * Complex.I) 2
  · have hAξ : AnalyticOnNhd ℂ zetaXi (Metric.closedBall (2 + t * Complex.I) 2) :=
      fun x _ => Differentiable.analyticAt differentiable_zetaXi x
    have hAg : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) 2) :=
      fun x _ => Differentiable.analyticAt differentiable_zetaPoleRemoved x
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAξ hu,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hAg hu,
      zetaXi_analyticOrderAt_eq_zetaPoleRemoved hu]
  · rw [MeromorphicOn.divisor_def, MeromorphicOn.divisor_def]
    simp [hu]

/-- The sharp interval zero count for `zetaXi` — the target
`zetaIntervalZeroCountBound`. -/
theorem zetaIntervalZeroCountBound_proved : zetaIntervalZeroCountBound := by
  unfold zetaIntervalZeroCountBound
  obtain ⟨K, hK, hKbound⟩ := zetaPoleRemoved_interval_zero_count
  refine ⟨K, hK, fun t => ?_⟩
  have hfin : (∑ᶠ u, MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ)
      = (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) :=
    finsum_congr (fun u => zetaXi_divisor_eq_zetaPoleRemoved_divisor u)
  rw [hfin]
  exact hKbound t

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.zetaIntervalZeroCountBound_proved
