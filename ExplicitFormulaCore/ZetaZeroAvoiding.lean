import ExplicitFormulaCore.HorizontalBound
import ExplicitFormulaCore.ZetaInterval

open scoped Topology

/-!
# The ζ quantitative zero-avoiding sequence (3CORE-3, burner B2)

Target: `zetaQuantitativeZeroAvoidingSequence` — the ζ analogue of
`quantitativeZeroAvoidingSequence` (HorizontalBound.lean) for χ = 1:
`Tₙ ∈ [n+1, n+2]` with `|Tₙ - |Im ρ|| ≥ 1 / ((K+1)·log (Tₙ+2))`
for every zero `ρ ∈ LZeros (1 : DirichletCharacter ℂ 1)`. This is the
exact gap the horizontal clause of `zetaLogDerivLeftHalfPlaneBound`
(ZetaResidue.lean) needs.

Route: mirror research/E-TRACE-HOR.md Stages A–D at χ = 1, working
with the pole-removed zeta function `g = zetaPoleRemoved` (entire,
`‖g(2+it)‖ ≥ 1/4`, concrete convexity bound
`‖g z‖ ≤ 216 * (|z.im|+2)^(5/2)` on `-1 ≤ Re z ≤ 2`) instead of
`LFunction χ`. One genuine difference from HOR: the interval count's
log is `log (|t|+2)`, which can be `< 1` (at `t = 0`, `log 2 ≈ 0.69`),
whereas HOR had `log (N(|t|+2)) ≥ log 4 > 1`. The constants are
absorbed with `log 2 ≤ log (|t|+2)` instead, i.e. the interval
constant carries an extra `1 / log 2` factor. The assembly's
`1 ≤ log (Tₙ+2)` is fine (Tₙ ≥ 1 gives Tₙ+2 ≥ 3, `log 3 > 1`).

Stage C (`exists_grid_point_avoiding_finset`) is reused directly from
HorizontalBound.lean. No `sorry`/`admit`/`axiom` in this file.
Unconditional: no GRH anywhere.
-/

namespace ExplicitFormulaCore

/-- Jensen disc zero count for `g`, radius-`5/2` variant of
`divisor_sum_zetaPoleRemoved_le_of_sup_bound` (same proof, `r = 5/2`,
`R = 3`): the disc of radius `5/2` about `2+it` contains every zero
with `|Im ρ - t| ≤ 3/2`. -/
theorem divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves {t M : ℝ}
    (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (2 + t * Complex.I) 3,
      ‖zetaPoleRemoved z‖ ≤ M) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (6 / 5) := by
  have hgne : zetaPoleRemoved (2 + t * Complex.I) ≠ 0 := by
    intro h0
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    rw [h0, norm_zero] at h
    norm_num at h
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) |(3 : ℝ)|) := by
    rw [show |(3 : ℝ)| = 3 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hbound' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(3 : ℝ)|,
      ‖zetaPoleRemoved z‖ ≤ M := by
    intro z hz
    rw [show |(3 : ℝ)| = 3 by norm_num] at hz
    exact hbound z hz
  have h := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 5 / 2) (R := 3)
    (f := zetaPoleRemoved) (by norm_num) (by norm_num) hM hA hgne hbound'
  have h54 : (3 : ℝ) / (5 / 2) = 6 / 5 := by norm_num
  rw [h54, show |(5 / 2 : ℝ)| = 5 / 2 by norm_num] at h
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
  exact div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))

/-- Every ζ-zero contributes at least `1` to the divisor of `g` on the
radius-`5/2` disc: at a zero the analytic order is a positive finite
natural number. Finiteness uses the identity principle on all of `ℂ`
(order `⊤` would make `g` vanish everywhere, contradicting
`‖g(2+it)‖ ≥ 1/4`). Mirror of `divisor_ge_one_of_mem_LZeros`. -/
theorem zetaPoleRemoved_divisor_ge_one_of_mem {t : ℝ} (ρ : ℂ)
    (hρ : ρ ∈ LZeros (1 : DirichletCharacter ℂ 1))
    (hρball : ρ ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2)) :
    1 ≤ MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) ρ := by
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hzero : zetaPoleRemoved ρ = 0 := by
    have hρne : ρ ≠ 1 := by
      intro h
      have h1 := hρ.2.2
      rw [h, Complex.one_re] at h1
      exact lt_irrefl (1 : ℝ) h1
    have hζ : riemannZeta ρ = 0 := by
      have h0 := hρ.1
      rwa [DirichletCharacter.LFunction_modOne_eq] at h0
    rw [zetaPoleRemoved_eq_of_ne_one hρne, hζ, mul_zero]
  have hne : analyticOrderAt zetaPoleRemoved ρ ≠ 0 :=
    ((hA ρ hρball).analyticOrderAt_ne_zero).mpr hzero
  have htop : analyticOrderAt zetaPoleRemoved ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, zetaPoleRemoved z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hAuniv : AnalyticOnNhd ℂ zetaPoleRemoved (Set.univ : Set ℂ) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hEq : Set.EqOn zetaPoleRemoved 0 (Set.univ : Set ℂ) :=
      hAuniv.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ ρ) hfreq
    have h2 := hEq (x := (2 : ℂ) + (t : ℂ) * Complex.I) (Set.mem_univ _)
    simp only [Pi.zero_apply] at h2
    have hge := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    rw [h2, norm_zero] at hge
    norm_num at hge
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne hn.symm
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hρball, ← hn]
  simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- The sharp interval zero count for `g` at radius `5/2`: the
multiplicity-weighted number of `g`-zeros in the disc of radius `5/2`
about `2+it` is `O(log (|t|+2))`. Same proof as
`interval_zero_count_five_halves` (sup bound from the concrete
convexity bound on `Re ≤ 2` and the Dirichlet-series bound on
`Re > 2`), with `C = 216`, `A = 5/2` inlined. The constant carries an
extra `1 / log 2` because here `log (|t|+2)` can be `< 1` (unlike
HOR's `log (N(|t|+2)) ≥ 1`); the constants are absorbed with
`log 2 ≤ log (|t|+2)` instead. -/
theorem zetaPoleRemoved_interval_zero_count_five_halves (t : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
          / (Real.log (6 / 5) * Real.log 2)) * Real.log (|t| + 2) := by
  have hlog2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set X : ℝ := |t| + 5 with hXdef
  have hX1 : (1 : ℝ) ≤ X := by rw [hXdef]; linarith [abs_nonneg t]
  have hXrpow : (1 : ℝ) ≤ X ^ (5 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  set M : ℝ := max 2 (216 * X ^ (5 / 2 : ℝ)) with hMdef
  have hM : (1 : ℝ) ≤ M := by
    rw [hMdef]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) 3,
      ‖zetaPoleRemoved z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 3 := by
      have h := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).re = z.re - 2 := by simp
      rwa [h2] at h
    have him : |z.im - t| ≤ 3 := by
      have h := Complex.abs_im_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).im = z.im - t := by simp
      rwa [h2] at h
    have hre1 : (-1 : ℝ) ≤ z.re := by
      have h3 := neg_abs_le (z.re - 2)
      linarith
    have him2 : |z.im| ≤ |t| + 3 := by
      calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |z.im - t| + |t| := abs_add_le _ _
        _ ≤ 3 + |t| := by linarith [him]
        _ = |t| + 3 := by ring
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
      have hbase : |z.im| + 2 ≤ X := by
        rw [hXdef]
        linarith [him2, abs_nonneg t]
      have hrpow : (|z.im| + 2) ^ (5 / 2 : ℝ) ≤ X ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      calc ‖zetaPoleRemoved z‖ ≤ 216 * (|z.im| + 2) ^ (5 / 2 : ℝ) := hb
        _ ≤ 216 * X ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
    · push Not at hz2
      have hz1ne : z ≠ 1 := by
        intro h1
        rw [h1] at hz2
        norm_num at hz2
      have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
        have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
          (by linarith : (2 : ℝ) ≤ z.re)
        rwa [DirichletCharacter.LFunction_modOne_eq] at h
      have hpre : ‖z - 1‖ ≤ 2 * X := by
        calc ‖z - 1‖ ≤ ‖z‖ + 1 := by
              calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = ‖z‖ + 1 := by rw [norm_one]
          _ ≤ (5 + |z.im|) + 1 := by
              have hz : ‖z‖ ≤ 5 + |z.im| := by
                calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
                  _ ≤ 5 + |z.im| := by
                      have habs : |z.re| ≤ 5 := by
                        rw [abs_le]
                        have hre' := abs_le.mp hre
                        constructor <;> linarith [hre1, hre']
                      linarith
              linarith [hz]
          _ ≤ 2 * X := by rw [hXdef]; linarith [him2, abs_nonneg t]
      calc ‖zetaPoleRemoved z‖
          = ‖z - 1‖ * ‖riemannZeta z‖ := by
            rw [zetaPoleRemoved_eq_of_ne_one hz1ne, norm_mul]
        _ ≤ (2 * X) * (Real.pi ^ 2 / 6) :=
            mul_le_mul hpre hζ (norm_nonneg _) (by positivity)
        _ ≤ (2 * X) * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
              have h := Real.pi_lt_d2
              have hpos := Real.pi_pos
              nlinarith [h, hpos]
            exact hpi
        _ = 4 * X := by ring
        _ ≤ 4 * X ^ (5 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc X = X ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ ≤ X ^ (5 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ ≤ 216 * X ^ (5 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            norm_num
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hcount := divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves hM hsup
  have h4M : (4 : ℝ) * M ≤ 4 * (2 + 216) * X ^ (5 / 2 : ℝ) := by
    rw [hMdef]
    have h1 : (2 : ℝ) ≤ (2 + 216) * X ^ (5 / 2 : ℝ) := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * X ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hXrpow (by norm_num)
        _ ≤ (2 + 216) * X ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : 216 * X ^ (5 / 2 : ℝ) ≤ (2 + 216) * X ^ (5 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h3 := max_le h1 h2
    calc (4 : ℝ) * max 2 (216 * X ^ (5 / 2 : ℝ)) ≤ 4 * ((2 + 216) * X ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (2 + 216) * X ^ (5 / 2 : ℝ) := by ring
  have hlog4M : Real.log (4 * M) ≤ Real.log (4 * (2 + 216) * X ^ (5 / 2 : ℝ)) :=
    Real.log_le_log (by positivity) h4M
  have hlogX : Real.log X ≤ Real.log (5 / 2) + Real.log (|t| + 2) := by
    have hle : X ≤ (5 / 2) * (|t| + 2) := by
      rw [hXdef]
      have h2 := abs_nonneg t
      linarith
    calc Real.log X ≤ Real.log ((5 / 2) * (|t| + 2)) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (5 / 2) + Real.log (|t| + 2) :=
          Real.log_mul (by norm_num) (by positivity)
  have hlog4M2 : Real.log (4 * (2 + 216) * X ^ (5 / 2 : ℝ))
      = Real.log (4 * (2 + 216)) + (5 / 2) * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  have hlogL : (0 : ℝ) ≤ Real.log (|t| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg t])
  have hmain : Real.log (4 * M)
      ≤ (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
          * Real.log (|t| + 2) / Real.log 2 := by
    calc Real.log (4 * M)
        ≤ Real.log (4 * (2 + 216)) + (5 / 2) * Real.log X := by
          rw [← hlog4M2]; exact hlog4M
      _ ≤ Real.log (4 * (2 + 216))
            + (5 / 2) * (Real.log (5 / 2) + Real.log (|t| + 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogX (by norm_num))
      _ ≤ (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
            * Real.log (|t| + 2) / Real.log 2 := by
          have hc1 : Real.log (4 * (2 + 216))
              ≤ Real.log (4 * (2 + 216)) * Real.log (|t| + 2) / Real.log 2 := by
            have h0 : (0 : ℝ) ≤ Real.log (4 * (2 + 216)) := by
              apply Real.log_nonneg
              norm_num
            calc Real.log (4 * (2 + 216))
                = Real.log (4 * (2 + 216)) / Real.log 2 * Real.log 2 := by
                  rw [div_mul_cancel₀ _ (ne_of_gt hlog2pos)]
              _ ≤ Real.log (4 * (2 + 216)) / Real.log 2 * Real.log (|t| + 2) :=
                  mul_le_mul_of_nonneg_left hlog2 (div_nonneg h0 hlog2pos.le)
              _ = Real.log (4 * (2 + 216)) * Real.log (|t| + 2) / Real.log 2 := by
                  ring
          have hc2 : (5 / 2) * Real.log (5 / 2)
              ≤ (5 / 2) * Real.log (5 / 2) * Real.log (|t| + 2) / Real.log 2 := by
            have h0 : (0 : ℝ) ≤ (5 / 2) * Real.log (5 / 2) :=
              mul_nonneg (by norm_num)
                (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
            calc (5 / 2) * Real.log (5 / 2)
                = (5 / 2) * Real.log (5 / 2) / Real.log 2 * Real.log 2 := by
                  rw [div_mul_cancel₀ _ (ne_of_gt hlog2pos)]
              _ ≤ (5 / 2) * Real.log (5 / 2) / Real.log 2 * Real.log (|t| + 2) :=
                  mul_le_mul_of_nonneg_left hlog2 (div_nonneg h0 hlog2pos.le)
              _ = (5 / 2) * Real.log (5 / 2) * Real.log (|t| + 2) / Real.log 2 := by
                  ring
          have hc3 : (5 / 2) * (Real.log (5 / 2) + Real.log (|t| + 2))
              = (5 / 2) * Real.log (5 / 2)
                + (5 / 2) * Real.log (|t| + 2) := by ring
          rw [hc3]
          have hexp : (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
                * Real.log (|t| + 2) / Real.log 2
              = Real.log (4 * (2 + 216)) * Real.log (|t| + 2) / Real.log 2
                + (5 / 2) * Real.log (5 / 2) * Real.log (|t| + 2) / Real.log 2
                + (5 / 2) * Real.log (|t| + 2) / Real.log 2 := by ring
          rw [hexp]
          have hc4 : (5 / 2) * Real.log (|t| + 2)
              ≤ (5 / 2) * Real.log (|t| + 2) / Real.log 2 := by
            have h1 : Real.log 2 ≤ 1 := by
              have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
              linarith
            rw [le_div_iff₀ hlog2pos]
            calc (5 / 2) * Real.log (|t| + 2) * Real.log 2
                ≤ (5 / 2) * Real.log (|t| + 2) * 1 :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (5 / 2) * Real.log (|t| + 2) := by ring
          linarith [hc1, hc2, hc4]
  calc ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (6 / 5) := hcount
    _ ≤ ((Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
          * Real.log (|t| + 2) / Real.log 2) / Real.log (6 / 5) :=
        div_le_div_of_nonneg_right hmain
          (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
    _ = (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
          / (Real.log (6 / 5) * Real.log 2) * Real.log (|t| + 2) := by
        ring

/-- A ζ-zero whose ordinate is within `3/2` of `t` lies in the disc of
radius `5/2` about `2+it` (its real part is in `(0, 1)`). -/
lemma zeta_mem_closedBall_two_of_mem_LZeros {t : ℝ}
    (ρ : ℂ) (hρ : ρ ∈ LZeros (1 : DirichletCharacter ℂ 1)) (him : |ρ.im - t| ≤ 3 / 2) :
    ρ ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : (ρ - (2 + t * Complex.I)).re = ρ.re - 2 := by simp
  have him' : (ρ - (2 + t * Complex.I)).im = ρ.im - t := by simp
  have hsq : ‖ρ - (2 + t * Complex.I)‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him',
      ← pow_two (ρ.re - 2), ← pow_two (ρ.im - t)]
    have h1 : (ρ.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [abs_le]
      constructor <;> linarith [hρ.2.1, hρ.2.2]
    have h2 : (ρ.im - t) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact him
    linarith [h1, h2]
  have hle := abs_le_of_sq_le_sq hsq (by norm_num : (0 : ℝ) ≤ 5 / 2)
  rwa [abs_of_nonneg (norm_nonneg _)] at hle

/-- A finset of ζ-zeros, all of whose ordinates are within `3/2` of `t`,
has card at most the divisor finsum of `g` on the radius-`5/2` disc. -/
lemma zeta_window_card_le_divisor_finsum {t : ℝ} (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, ρ ∈ LZeros (1 : DirichletCharacter ℂ 1) ∧ |ρ.im - t| ≤ 3 / 2) :
    (F.card : ℝ) ≤
      ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
  classical
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hfin : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2))).support.Finite :=
    (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2))).finiteSupport
      (isCompact_closedBall _ _)
  have hsub : F ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have hρball := zeta_mem_closedBall_two_of_mem_LZeros ρ (hF ρ hρ).1 (hF ρ hρ).2
    exact ne_of_gt (zetaPoleRemoved_divisor_ge_one_of_mem ρ (hF ρ hρ).1 hρball)
  calc (F.card : ℝ) = ∑ _ρ ∈ F, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ ρ ∈ F, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) ρ : ℤ) : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hρball := zeta_mem_closedBall_two_of_mem_LZeros ρ (hF ρ hρ).1 (hF ρ hρ).2
        exact_mod_cast zetaPoleRemoved_divisor_ge_one_of_mem ρ (hF ρ hρ).1 hρball
    _ ≤ ∑ ρ ∈ hfin.toFinset, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) ρ : ℤ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro ρ hρt _
        exact_mod_cast divisor_nonneg_of_analyticOnNhd hA
          ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + t * Complex.I) (5 / 2))).supportWithinDomain
            ((Set.Finite.mem_toFinset hfin).mp hρt))
    _ = ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
        rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
        intro x hx
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        rw [Function.mem_support] at hx
        exact Int.cast_ne_zero.mp hx

/-- Cast of the divisor finsum for `g`: the inner-cast finsum equals the
cast of the integer finsum (used to match
`zetaPoleRemoved_interval_zero_count_five_halves`, whose count is stated
with the outer cast). -/
lemma zeta_finsum_divisor_intCast {t : ℝ} :
    (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ))
      = ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
  have hfin : Function.HasFiniteSupport (fun u => MeromorphicOn.divisor
      zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u) :=
    (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall (2 + t * Complex.I) (5 / 2))).finiteSupport
      (isCompact_closedBall _ _)
  simpa using (AddMonoidHom.map_finsum (Int.castRingHom ℝ).toAddMonoidHom hfin).symm

/-- The number of distinct ζ-zero ordinates in `[n, n+3]` is
`O(log (n+7/2))`: each ordinate is hit by a zero with
`Im ρ ∈ [n, n+3]` (counted in the `+t` disc) or `Im ρ ∈ [-(n+3), -n]`
(counted in the `-t` disc), `t = n+3/2`. Two discs are needed: there
is no shortcut from conjugation here (the count is by absolute
ordinate, and the `+t` disc only sees `Im ρ` near `+t`). -/
theorem zeta_ordinate_window_card_le (n : ℕ) :
    ((((zetaZerosUpTo ((n : ℝ) + 3)).filter
        (fun ρ => (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 3)).image
        (fun ρ => |ρ.im|)).card : ℝ)
      ≤ 2 * ((Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
          / (Real.log (6 / 5) * Real.log 2))
          * Real.log ((n : ℝ) + 7 / 2) := by
  set Kint' : ℝ := (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
      / (Real.log (6 / 5) * Real.log 2) with hKintdef
  set F : Finset ℂ := (zetaZerosUpTo ((n : ℝ) + 3)).filter
      (fun ρ => (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 3) with hFdef
  set S : Finset ℝ := F.image (fun ρ => |ρ.im|) with hSdef
  have hScard : (S.card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have hFsplit : (F.card : ℝ)
      = ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
        + ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ) := by
    have hunion : F.filter (fun ρ => 0 ≤ ρ.im)
        ∪ F.filter (fun ρ => ¬ 0 ≤ ρ.im) = F := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        by_cases hp : 0 ≤ ρ.im
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
    have hdisj : Disjoint (F.filter (fun ρ => 0 ≤ ρ.im))
        (F.filter (fun ρ => ¬ 0 ≤ ρ.im)) := by
      rw [Finset.disjoint_left]
      intro ρ hρ hmem
      rw [Finset.mem_filter] at hρ hmem
      exact hmem.2 hρ.2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcard
    exact_mod_cast hcard
  have hcount : ∀ t : ℝ, |t| = (n : ℝ) + 3 / 2 →
      (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ))
        ≤ Kint' * Real.log ((n : ℝ) + 7 / 2) := by
    intro t ht
    have h := zetaPoleRemoved_interval_zero_count_five_halves t
    rw [← zeta_finsum_divisor_intCast] at h
    rw [← hKintdef] at h
    rw [ht] at h
    have h2 : (n : ℝ) + 3 / 2 + 2 = (n : ℝ) + 7 / 2 := by ring
    rw [h2] at h
    exact h
  have hpos : ∀ ρ ∈ F.filter (fun ρ => 0 ≤ ρ.im),
      ρ ∈ LZeros (1 : DirichletCharacter ℂ 1) ∧ |ρ.im - ((n : ℝ) + 3 / 2)| ≤ 3 / 2 := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, hρim⟩ := hρ
    rw [hFdef, Finset.mem_filter, zetaZerosUpTo_mem] at hρF
    obtain ⟨⟨hρL, -⟩, hρabs⟩ := hρF
    have habs : |ρ.im| = ρ.im := abs_of_nonneg hρim
    refine ⟨hρL, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hρabs.1, hρabs.2, habs]
  have hneg : ∀ ρ ∈ F.filter (fun ρ => ¬ 0 ≤ ρ.im),
      ρ ∈ LZeros (1 : DirichletCharacter ℂ 1)
        ∧ |ρ.im - (-((n : ℝ) + 3 / 2))| ≤ 3 / 2 := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, hρim⟩ := hρ
    rw [hFdef, Finset.mem_filter, zetaZerosUpTo_mem] at hρF
    obtain ⟨⟨hρL, -⟩, hρabs⟩ := hρF
    push Not at hρim
    have habs : |ρ.im| = -ρ.im := abs_of_neg hρim
    refine ⟨hρL, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hρabs.1, hρabs.2, habs]
  have hcardpos : ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
      ≤ Kint' * Real.log ((n : ℝ) + 7 / 2) := by
    calc ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + ((n : ℝ) + 3 / 2 : ℝ) * Complex.I) (5 / 2))
            u : ℤ) : ℝ) := zeta_window_card_le_divisor_finsum _ hpos
      _ ≤ Kint' * Real.log ((n : ℝ) + 7 / 2) :=
          hcount ((n : ℝ) + 3 / 2) (by rw [abs_of_nonneg (by positivity)])
  have hcardneg : ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ)
      ≤ Kint' * Real.log ((n : ℝ) + 7 / 2) := by
    calc ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + ((-((n : ℝ) + 3 / 2)) : ℝ) * Complex.I) (5 / 2))
            u : ℤ) : ℝ) := zeta_window_card_le_divisor_finsum _ hneg
      _ ≤ Kint' * Real.log ((n : ℝ) + 7 / 2) :=
          hcount (-((n : ℝ) + 3 / 2)) (by rw [abs_neg, abs_of_nonneg (by positivity)])
  calc (S.card : ℝ) ≤ (F.card : ℝ) := hScard
    _ = ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
          + ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ) := hFsplit
    _ ≤ Kint' * Real.log ((n : ℝ) + 7 / 2)
          + Kint' * Real.log ((n : ℝ) + 7 / 2) :=
        add_le_add hcardpos hcardneg
    _ = 2 * Kint' * Real.log ((n : ℝ) + 7 / 2) := by ring

/-- The quantitative zero-avoiding sequence for ζ: `Tₙ ∈ [n+1, n+2]`
with `|Tₙ - |Im ρ|| ≥ 1 / ((K+1)·log (Tₙ+2))` for every ζ-zero `ρ`,
where `K` depends only on the interval-count constant. The gap is
`1/(4(card S + 1))` from the pigeonhole, and `card S ≤ 2·Kint·log`
with the log at `n+7/2` converted to the log at `Tₙ+2` (factor `2`,
using `log (7/6) ≤ 1/6` and `1 ≤ log (Tₙ+2)` since `Tₙ+2 ≥ 3`). -/
theorem zetaQuantitativeZeroAvoidingSequence :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ T n ∧ T n ≤ (n : ℝ) + 2) ∧
      ∀ n : ℕ, ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T n + 2)) ≤ |T n - (|ρ.1.im|)| := by
  set Kint : ℝ := (Real.log (4 * (2 + 216)) + (5 / 2) * Real.log (5 / 2) + 5 / 2)
      / (Real.log (6 / 5) * Real.log 2) with hKintdef
  have hKint0 : (0 : ℝ) ≤ Kint := by
    rw [hKintdef]
    apply div_nonneg
    · have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + 216)) := by
        apply Real.log_nonneg
        norm_num
      have h2 : (0 : ℝ) ≤ (5 / 2) * Real.log (5 / 2) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
      exact add_nonneg (add_nonneg h1 h2) (by norm_num)
    · exact mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  set K : ℝ := 16 * Kint + 3 with hKdef
  have hK0 : (0 : ℝ) ≤ K := by rw [hKdef]; linarith [hKint0]
  have key : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) + 1 ≤ T ∧ T ≤ (n : ℝ) + 2 ∧
      ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)| := by
    intro n
    set S : Finset ℝ := ((zetaZerosUpTo ((n : ℝ) + 3)).filter
        (fun ρ => (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 3)).image
        (fun ρ => |ρ.im|) with hSdef
    have hScard := zeta_ordinate_window_card_le n
    obtain ⟨T, hT1, hT2, hTgap⟩ :=
      exists_grid_point_avoiding_finset (S := S) (K := S.card) (le_refl _) n
    refine ⟨T, hT1, hT2, ?_⟩
    have hlogT : (1 : ℝ) ≤ Real.log (T + 2) := by
      have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
        have hexp : Real.exp 1 ≤ 3 := by
          have h := Real.exp_one_lt_d9
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := by rw [Real.log_exp]
          _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) hexp
      calc (1 : ℝ) ≤ Real.log 3 := hlog3
        _ ≤ Real.log (T + 2) :=
            Real.log_le_log (by norm_num) (by linarith [hT1])
    have hL2 : Real.log ((n : ℝ) + 7 / 2)
        ≤ 2 * Real.log (T + 2) := by
      have hle : (n : ℝ) + 7 / 2 ≤ (7 / 6) * (T + 2) := by
        have hT3 : (n : ℝ) + 3 ≤ T + 2 := by linarith [hT1]
        linarith [hT3]
      have hTpos : (0 : ℝ) < T + 2 := by linarith [hT1]
      have hlog2 : Real.log ((n : ℝ) + 7 / 2)
          ≤ Real.log (T + 2) + Real.log (7 / 6) := by
        calc Real.log ((n : ℝ) + 7 / 2)
            ≤ Real.log ((7 / 6) * (T + 2)) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log (7 / 6) + Real.log (T + 2) :=
              Real.log_mul (by norm_num) hTpos.ne'
          _ = Real.log (T + 2) + Real.log (7 / 6) := by ring
      have h76 : Real.log (7 / 6) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)
        linarith [h]
      linarith [hlog2, h76, hlogT]
    intro ρ
    by_cases hmem : (n : ℝ) ≤ |ρ.1.im| ∧ |ρ.1.im| ≤ (n : ℝ) + 3
    · have hSmem : |ρ.1.im| ∈ S := by
        rw [hSdef, Finset.mem_image]
        refine ⟨ρ.1, ?_, rfl⟩
        rw [Finset.mem_filter, zetaZerosUpTo_mem]
        exact ⟨⟨ρ.2, by linarith [hmem.2, abs_nonneg ρ.1.im]⟩, hmem⟩
      have hgap := hTgap |ρ.1.im| hSmem
      have hKnat : (S.card : ℝ)
          ≤ 2 * Kint * Real.log ((n : ℝ) + 7 / 2) := by
        rw [hKintdef]
        exact hScard
      have hmain : (4 : ℝ) * ((S.card : ℝ) + 1) ≤ (K + 1) * Real.log (T + 2) := by
        have h1 : (2 : ℝ) * Kint * Real.log ((n : ℝ) + 7 / 2)
            ≤ 2 * Kint * (2 * Real.log (T + 2)) :=
          mul_le_mul_of_nonneg_left hL2 (by linarith [hKint0])
        calc (4 : ℝ) * ((S.card : ℝ) + 1)
            ≤ 4 * (2 * Kint * Real.log ((n : ℝ) + 7 / 2) + 1) := by
              linarith [hKnat]
          _ ≤ 4 * (2 * Kint * (2 * Real.log (T + 2))
                + Real.log (T + 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              linarith [h1, hlogT]
          _ = (16 * Kint + 4) * Real.log (T + 2) := by ring
          _ = (K + 1) * Real.log (T + 2) := by rw [hKdef]; ring
      have hpos : (0 : ℝ) < 4 * ((S.card : ℝ) + 1) := by positivity
      calc (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ 1 / (4 * ((S.card : ℝ) + 1)) :=
            one_div_le_one_div_of_le hpos hmain
        _ ≤ |T - (|ρ.1.im|)| := hgap
    · have hone : (1 : ℝ) / ((K + 1) * Real.log (T + 2)) ≤ 1 := by
        have hposKT : (0 : ℝ) < (K + 1) * Real.log (T + 2) :=
          mul_pos (by linarith [hK0]) (by linarith [hlogT])
        rw [div_le_one hposKT]
        have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [hK0]
        exact one_le_mul_of_one_le_of_one_le hK1 hlogT
      by_cases hle : (n : ℝ) ≤ |ρ.1.im|
      · have hgt : (n : ℝ) + 3 < |ρ.1.im| :=
          not_le.mp (fun h => hmem ⟨hle, h⟩)
        have hbig : (1 : ℝ) < |T - (|ρ.1.im|)| := by
          rw [abs_sub_comm, abs_of_pos (by linarith : (0 : ℝ) < |ρ.1.im| - T)]
          linarith [hT2, hgt]
        exact (lt_of_le_of_lt hone hbig).le
      · push Not at hle
        have hbig : (1 : ℝ) < |T - (|ρ.1.im|)| := by
          rw [abs_of_pos (by linarith : (0 : ℝ) < T - |ρ.1.im|)]
          linarith [hT1, hle]
        exact (lt_of_le_of_lt hone hbig).le
  choose T hT using key
  refine ⟨K, hK0, T, ?_, fun n => ⟨?_, ?_⟩, fun n ρ => (hT n).2.2 ρ⟩
  · have hTge : ∀ n : ℕ, (n : ℝ) ≤ T n := fun n => by
      have h := (hT n).1
      linarith
    exact Filter.tendsto_atTop_mono hTge tendsto_natCast_atTop_atTop
  · exact (hT n).1
  · exact (hT n).2.1

#print axioms divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves
#print axioms zetaPoleRemoved_divisor_ge_one_of_mem
#print axioms zetaPoleRemoved_interval_zero_count_five_halves
#print axioms zeta_mem_closedBall_two_of_mem_LZeros
#print axioms zeta_window_card_le_divisor_finsum
#print axioms zeta_finsum_divisor_intCast
#print axioms zeta_ordinate_window_card_le
#print axioms zetaQuantitativeZeroAvoidingSequence

end ExplicitFormulaCore
