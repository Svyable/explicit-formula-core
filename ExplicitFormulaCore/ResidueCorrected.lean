import ExplicitFormulaCore.GoodHeight

/-!
# Explicit-formula core — the residue identity, corrected (G) version (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (residue-rework). Status: see `research/E-TRACE-RES-REWORK.md`.

This file reworks the assembly of `ExplicitFormulaCore/Residue.lean` to
consume the CORRECTED left-half-plane bound
`logDerivLeftHalfPlaneBoundCorrected` (LeftHalfPlane.lean), whose vertical
clause has `M` inside the logarithm
(`‖(L'/L)(-(M+1/2)+it)‖ ≤ C·(log (N(M+|t|+2)))²`) — the form that is
actually true (the uncorrected def is false; see E-TRACE-LHP §1).
For primitive `χ ≠ 1` the corrected (G) is discharged inside the proof
via the proved chain
`logDerivBoundAtGoodHeight_of_primitive` →
`logDerivHorizontalBound_of_goodHeightBound` →
`logDerivLeftHalfPlaneBoundCorrected_of_horizontal`, so it is NOT taken
as a hypothesis. The only remaining analytic input is the rectangle
residue identity `(R)` (`rectangleResidueIdentity χ`, kept as a
hypothesis), and the final gap is still GRH-conditional via the
zero-sum summability (`zeroSumMultiplicityBoundGap_of_GRH`).

The two rework points (LHP trace §5):

* (i) Far-left majorant: the old `M`-independent majorant is dead (the
  full far-left integral is `O(log² M)` under the corrected bound), so
  there is no DCT here. The *truncated* integral vanishes directly by
  splitting `(-Tₙ, Tₙ)` at `±n`: the inner piece uses the sharp
  denominator `‖s‖‖s+1‖ ≥ (M+1/2)(M-1/2) ≥ M²/2`, whose `1/M²` pays
  for the extra `log M`; the outer pieces use the `(1+t²)` denominator
  and have length `≤ 2` because the quantitative sequence has
  `Tₙ ≤ n+2`.
* (ii) Horizontal clause: the `Tₙ` comes from `logDerivHorizontalBound`
  (the quantitative sequence), with its upper bound `Tₙ ≤ n+2` carried
  alongside (see `logDerivHorizontalBound_of_goodHeightBound_upper`).

Scope: primitive `χ ≠ 1` only. The imprimitive extension (finitely many
bounded rational Euler-factor terms) is expected routine but NOT proved
here.

`Residue.lean` is untouched; everything reusable from it is imported.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## Corrected far-left pointwise bounds -/

/-- Pointwise bound for the smoothed Perron integrand on the far-left
vertical line `Re s = -(M+1/2)`, conditional on the CORRECTED
left-half-plane bound (with `M` inside the logarithm). The denominator
bound `‖s‖·‖s+1‖ ≥ (1/4)(1+t²)` is the same as in
`perronIntegrand_norm_le_re_neg`; only the log-derivative input changes. -/
theorem perronIntegrand_norm_le_re_neg_corrected (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} {t : ℝ} :
    ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 := hG M t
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
      ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 * x ^ (-(M + 1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/4) * (1 + t ^ 2) := by positivity
  have htarget : C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2
        * x ^ (-(M + 1 / 2 : ℝ)) / ((1/4) * (1 + t ^ 2))
      = C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2
          * x ^ (-(M + 1 / 2 : ℝ)) * (4 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _))
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden

/-- Pointwise decay of the far-left integrand in `M`, with the SHARP
denominator: `‖s‖·‖s+1‖ ≥ (M+1/2)(M-1/2) = M² - 1/4 ≥ M²/2` for
`M ≥ 1` (via `|Re s| ≤ ‖s‖`). This `1/M²` — not the `1/M` of
`perronIntegrand_norm_le_re_neg_decay` — is what pays for the extra
`log M` in the corrected vertical bound. -/
theorem perronIntegrand_norm_le_re_neg_decay_corrected (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} :
    ‖perronIntegrand χ x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ (2 * C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2) / (M : ℝ) ^ 2 := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 := hG M t
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (-(M + 1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x) s, hsre]
  have hM1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hden : (M : ℝ) ^ 2 / 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : (M + 1 / 2 : ℝ) ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hsre, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (M : ℝ) + 1 / 2)] at h
      exact h
    have h2 : (M - 1 / 2 : ℝ) ≤ ‖s + 1‖ := by
      have h := Complex.abs_re_le_norm (s + 1)
      have hre : (s + 1).re = -((M : ℝ) - 1 / 2) := by simp [hs]; ring
      rw [hre, abs_neg] at h
      exact le_trans (le_abs_self _) h
    have hprod : (M : ℝ) ^ 2 / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ (M : ℝ) - 1 by linarith) hM0]
    calc (M : ℝ) ^ 2 / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := hprod
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * x ^ (-(M + 1 / 2 : ℝ))
      ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 := by
    calc ‖deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s‖ * x ^ (-(M + 1 / 2 : ℝ))
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 * 1 :=
          mul_le_mul hLbound hxpow (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
            (mul_nonneg hC (sq_nonneg _))
      _ = C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 := mul_one _
  have htarget : (2 * C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2) / (M : ℝ) ^ 2
      = (C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2) / ((M : ℝ) ^ 2 / 2) := by
    field_simp
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg, htarget]
  exact div_le_div₀ (mul_nonneg hC (sq_nonneg _)) hnum (by positivity) hden

/-! ## Log-limit helpers -/

/-- `log²(N(2n+2))/n → 0`: from `tendsto_log_sq_div_atTop` composed with
`n ↦ 2n`, times 2. -/
theorem tendsto_log_sq_two_mul_div_atTop (hN : 1 ≤ N) :
    Filter.Tendsto (fun n : ℕ => (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 0) := by
  have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hcomp := (tendsto_log_sq_div_atTop hN).comp h2
  have hmul := hcomp.const_mul (2 : ℝ)
  rw [mul_zero] at hmul
  refine hmul.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [← mul_div_assoc, mul_div_mul_left _ _
      (show (2 : ℝ) ≠ 0 by norm_num)]

/-- `log²(N(2n+4))/n² → 0`: as a product of `log²(N(2n+4))/(2n+2) → 0`
(composition) and `(2n+2)/n² → 0` (squeezed by `4/n`). -/
theorem tendsto_log_sq_two_mul_div_sq_atTop (hN : 1 ≤ N) :
    Filter.Tendsto (fun n : ℕ => (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
  have hA : Filter.Tendsto
      (fun n : ℕ => (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2 + 2))) ^ 2 / (2 * (n : ℝ) + 2))
      Filter.atTop (𝓝 0) :=
    (tendsto_log_sq_div_atTop hN).comp
      (Filter.tendsto_atTop_mono (f := fun n : ℕ => ((n : ℝ)))
        (g := fun n : ℕ => (2 : ℝ) * (n : ℝ) + 2)
        (fun n => by
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith)
        (tendsto_natCast_atTop_atTop :
          Filter.Tendsto (fun n : ℕ => ((n : ℝ))) Filter.atTop Filter.atTop))
  have hB : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) + 2) / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun n : ℕ => (2 * (n : ℝ) + 2) / (n : ℝ) ^ 2)
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun n : ℕ => 4 / (n : ℝ))
      tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat 4)
      (Filter.Eventually.of_forall fun n => by positivity)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
      (by positivity : (0 : ℝ) < (n : ℝ))]
    nlinarith [hn1, mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
      (show (0 : ℝ) ≤ (n : ℝ) by linarith)]
  have hmul := hA.mul hB
  rw [mul_zero] at hmul
  refine hmul.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn
    have h2n : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have e : (2 : ℝ) * (n : ℝ) + 2 + 2 = 2 * (n : ℝ) + 4 := by ring
    rw [e, div_mul_div_comm, mul_comm ((2 : ℝ) * (n : ℝ) + 2) ((n : ℝ) ^ 2),
      mul_div_mul_right _ _ h2n]

/-- The horizontal bound with the quantitative sequence's upper bound
kept: `Tₙ ∈ [n+1, n+2]` from `quantitativeZeroAvoidingSequence`. Same
proof as `logDerivHorizontalBound_of_goodHeightBound`, plus the
`Tₙ ≤ n+2` component the far-left rework needs. -/
theorem logDerivHorizontalBound_of_goodHeightBound_upper {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGap : logDerivBoundAtGoodHeight χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) ≤ T n) ∧ (∀ n : ℕ, T n ≤ (n : ℝ) + 2) ∧
      (∀ n : ℕ, ∀ ρ : LZeros χ, |ρ.1.im| ≠ T n) ∧
      ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
          / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
          ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
          / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
          ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  obtain ⟨K, hK0, T, hTlim, hTb, hTgap⟩ := quantitativeZeroAvoidingSequence hχ
  obtain ⟨C, hC0, hCb⟩ := hGap K hK0
  refine ⟨C, hC0, T, hTlim, fun n => by have h := (hTb n).1; linarith,
    fun n => by have h := (hTb n).2; linarith, ?_, ?_⟩
  · intro n ρ hEq
    have h := hTgap n ρ
    rw [hEq] at h
    simp only [sub_self, abs_zero] at h
    have hpos : (0 : ℝ) < 1 / ((K + 1) * Real.log ((N : ℝ) * (T n + 2))) := by
      apply one_div_pos.mpr
      apply mul_pos (by linarith [hK0])
      have hlog : (1 : ℝ) ≤ Real.log ((N : ℝ) * (T n + 2)) := by
        have h1 := one_le_log_N_add_two (t := T n) hN2
        rwa [abs_of_nonneg (by have h2 := (hTb n).1; linarith : (0 : ℝ) ≤ T n)] at h1
      linarith [hlog]
    linarith [h, hpos]
  · intro n σ hσ1 hσ2
    have hT1 : (1 : ℝ) ≤ T n := by have h := (hTb n).1; linarith
    have hσ1' : -(T n + 1 / 2) ≤ σ := by
      have h := (hTb n).1
      linarith [hσ1]
    exact hCb (T n) hT1 (hTgap n) σ hσ1' hσ2

/-! ## The truncated far-left integral vanishes (corrected bound) -/

/-- The truncated far-left vertical integral vanishes as `n → ∞`,
conditional on the CORRECTED vertical bound. No DCT: split
`(-Tₙ, Tₙ)` at `±n`. The inner piece uses the sharp `1/M²` decay
(`O(log²n / n)`); the outer pieces use the `(1+t²)` bound and have
length `≤ 2` (since `Tₙ ≤ n+2`), giving `O(log²n / n²)`. -/
theorem farLeftTruncIntegral_tendsto_zero_corrected (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2)
    (hNV : ∀ M : ℕ, ∀ t : ℝ,
      DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0)
    {x : ℝ} (hx : 1 ≤ x)
    (T : ℕ → ℝ) (hTlim : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTn : ∀ n : ℕ, (n : ℝ) ≤ T n)
    (hTup : ∀ n : ℕ, T n ≤ (n : ℝ) + 2) :
    Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  -- Inner sup bound: sharp `1/M²` decay + `log` monotonicity in `|t|`.
  have hinner : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.uIcc (-(n : ℝ)) (n : ℝ),
      ‖perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 2 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ) ^ 2 := by
    intro n hn t ht
    rw [Set.uIcc_of_le (by
      have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)] at ht
    have habs : |t| ≤ (n : ℝ) := abs_le.mpr ⟨ht.1, ht.2⟩
    have hlogL : (Real.log ((N : ℝ) * ((n : ℝ) + |t| + 2))) ^ 2
        ≤ (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 := by
      apply pow_le_pow_left₀
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (N : ℝ) * 1 := by rw [mul_one]; exact hN1r
        have hnn : (1 : ℝ) ≤ (n : ℝ) + |t| + 2 := by
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs0 : (0 : ℝ) ≤ |t| := abs_nonneg t
          linarith
        have h2 : (N : ℝ) * 1 ≤ (N : ℝ) * ((n : ℝ) + |t| + 2) :=
          mul_le_mul_of_nonneg_left hnn (by positivity)
        exact le_trans h1 h2
      · apply Real.log_le_log (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (N : ℝ))
        linarith [habs]
    calc ‖perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ (2 * C * (Real.log ((N : ℝ) * ((n : ℝ) + |t| + 2))) ^ 2) / (n : ℝ) ^ 2 :=
          perronIntegrand_norm_le_re_neg_decay_corrected χ hC hV hx hn (t := t)
      _ = (2 * C * (Real.log ((N : ℝ) * ((n : ℝ) + |t| + 2))) ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
      _ ≤ (2 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2) * ((n : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogL (mul_nonneg (by norm_num) hC))
            (inv_nonneg.mpr (sq_nonneg _))
      _ = (2 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2) / (n : ℝ) ^ 2 := by
          rw [div_eq_mul_inv]
  -- Outer sup bound: `(1+t²)` denominator + `log` monotonicity, for `n ≤ |t| ≤ n+2`.
  have houter : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, (n : ℝ) ≤ |t| → |t| ≤ (n : ℝ) + 2 →
      ‖perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (1 + (n : ℝ) ^ 2) := by
    intro n hn t ht1 ht2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ht2sq : (n : ℝ) ^ 2 ≤ t ^ 2 := by
      have h : (n : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) ht1 2
      rwa [sq_abs] at h
    have hlogL : (Real.log ((N : ℝ) * ((n : ℝ) + |t| + 2))) ^ 2
        ≤ (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 := by
      apply pow_le_pow_left₀
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (N : ℝ) * 1 := by rw [mul_one]; exact hN1r
        have hnn : (1 : ℝ) ≤ (n : ℝ) + |t| + 2 := by
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs0 : (0 : ℝ) ≤ |t| := abs_nonneg t
          linarith
        have h2 : (N : ℝ) * 1 ≤ (N : ℝ) * ((n : ℝ) + |t| + 2) :=
          mul_le_mul_of_nonneg_left hnn (by positivity)
        exact le_trans h1 h2
      · apply Real.log_le_log (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (N : ℝ))
        linarith [ht2]
    have hxpow : x ^ (-(n + 1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    have h4inv : (4 : ℝ) * (1 + t ^ 2)⁻¹ ≤ 4 * (1 + (n : ℝ) ^ 2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + (n : ℝ) ^ 2)
        (by linarith [ht2sq])
    have hpt := perronIntegrand_norm_le_re_neg_corrected χ hC hV hx (M := n) (t := t)
    calc ‖perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((n : ℝ) + |t| + 2))) ^ 2 * x ^ (-(n + 1 / 2 : ℝ))
            * (4 * (1 + t ^ 2)⁻¹) := hpt
      _ ≤ C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 * 1
            * (4 * (1 + (n : ℝ) ^ 2)⁻¹) := by
          apply mul_le_mul
          · apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hlogL hC
            · exact hxpow
            · exact Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _
            · exact mul_nonneg hC (sq_nonneg _)
          · exact h4inv
          · positivity
          · exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) zero_le_one
      _ = 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (1 + (n : ℝ) ^ 2) := by
          rw [div_eq_mul_inv]; ring
  -- Decomposition of the truncated integral at `±n` (continuity gives
  -- interval integrability on each piece).
  have hcont : ∀ n : ℕ, Continuous
      (fun t : ℝ => perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)) :=
    fun n => continuous_perronIntegrand_re_neg χ hχ hNV hx (M := n)
  have hdecomp : ∀ n : ℕ, ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)
      = (∫ t : ℝ in (-(T n))..(-(n : ℝ)),
            perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        + (∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
            perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        + (∫ t : ℝ in (n : ℝ)..(T n),
            perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)) := by
    intro n
    have hI1 : IntervalIntegrable
        (fun t : ℝ => perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        volume (-(T n)) (-(n : ℝ)) := (hcont n).intervalIntegrable _ _
    have hI2 : IntervalIntegrable
        (fun t : ℝ => perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        volume (-(n : ℝ)) (n : ℝ) := (hcont n).intervalIntegrable _ _
    have hI3 : IntervalIntegrable
        (fun t : ℝ => perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        volume (n : ℝ) (T n) := (hcont n).intervalIntegrable _ _
    have hI4 : IntervalIntegrable
        (fun t : ℝ => perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        volume (-(T n)) (n : ℝ) := (hcont n).intervalIntegrable _ _
    have e1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have e2 := intervalIntegral.integral_add_adjacent_intervals hI4 hI3
    rw [← e2, ← e1]
  -- Per-`n` norm bound for `n ≥ 1`.
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖∫ t : ℝ in (-(T n))..(T n),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ)
          + 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2 := by
    intro n hn
    rw [hdecomp n]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0' : ((n : ℝ)) ≠ 0 := by positivity
    have hsup0 : (0 : ℝ) ≤ 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
        / (1 + (n : ℝ) ^ 2) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
    have hbi : ‖∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ ((n : ℝ) - -(n : ℝ)) * (2 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2
            / (n : ℝ) ^ 2) :=
      intervalIntegral_bound_of_pointwise (by linarith) (fun t ht => hinner n hn t ht)
    have hbi' : ‖∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ) := by
      refine le_trans hbi ?_
      have e : ((n : ℝ) - -(n : ℝ)) * (2 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2
          / (n : ℝ) ^ 2)
          = 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ) := by
        have h2n : ((n : ℝ) - -(n : ℝ)) = 2 * (n : ℝ) := by ring
        rw [h2n]
        field_simp
        ring
      rw [e]
    have hbo1 : ‖∫ t : ℝ in (n : ℝ)..(T n),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ (T n - (n : ℝ)) * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
            / (1 + (n : ℝ) ^ 2)) :=
      intervalIntegral_bound_of_pointwise (hTn n) (fun t ht => by
        rw [Set.uIcc_of_le (hTn n)] at ht
        have ht1 : (n : ℝ) ≤ t := ht.1
        have ht2 : t ≤ T n := ht.2
        exact houter n hn t
          (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]; exact ht1)
          (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]; linarith [ht2, hTup n]))
    have hbo1' : ‖∫ t : ℝ in (n : ℝ)..(T n),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 2 * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
            / (1 + (n : ℝ) ^ 2)) := by
      refine le_trans hbo1 ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hTup n]) hsup0
    have hbo2 : ‖∫ t : ℝ in (-(T n))..(-(n : ℝ)),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ ((-(n : ℝ)) - (-(T n))) * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
            / (1 + (n : ℝ) ^ 2)) :=
      intervalIntegral_bound_of_pointwise (by linarith [hTn n]) (fun t ht => by
        rw [Set.uIcc_of_le (by linarith [hTn n] : -(T n) ≤ -(n : ℝ))] at ht
        have ht1 : -(T n) ≤ t := ht.1
        have ht2 : t ≤ -(n : ℝ) := ht.2
        exact houter n hn t
          (by rw [abs_of_nonpos (by linarith : t ≤ 0)]; linarith [ht2])
          (by rw [abs_of_nonpos (by linarith : t ≤ 0)]; linarith [ht1, hTup n]))
    have hbo2' : ‖∫ t : ℝ in (-(T n))..(-(n : ℝ)),
          perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ 2 * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
            / (1 + (n : ℝ) ^ 2)) := by
      refine le_trans hbo2 ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hTup n]) hsup0
    have hsup' : 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2
        / (1 + (n : ℝ) ^ 2)
        ≤ 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
        (by nlinarith [hn1])
    calc ‖(∫ t : ℝ in (-(T n))..(-(n : ℝ)),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          + (∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          + (∫ t : ℝ in (n : ℝ)..(T n),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))‖
        ≤ ‖∫ t : ℝ in (-(T n))..(-(n : ℝ)),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ‖∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ‖∫ t : ℝ in (n : ℝ)..(T n),
              perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖ := by
          calc ‖(∫ t : ℝ in (-(T n))..(-(n : ℝ)),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
                + (∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
                + (∫ t : ℝ in (n : ℝ)..(T n),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))‖
              ≤ ‖(∫ t : ℝ in (-(T n))..(-(n : ℝ)),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))
                  + (∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
                      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I))‖
                + ‖∫ t : ℝ in (n : ℝ)..(T n),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖ :=
                  norm_add_le _ _
            _ ≤ (‖∫ t : ℝ in (-(T n))..(-(n : ℝ)),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
                  + ‖∫ t : ℝ in (-(n : ℝ))..(n : ℝ),
                      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
                + ‖∫ t : ℝ in (n : ℝ)..(T n),
                    perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖ :=
                  add_le_add_left (norm_add_le _ _) _
      _ ≤ 2 * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (1 + (n : ℝ) ^ 2))
          + 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ)
          + 2 * (4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (1 + (n : ℝ) ^ 2)) :=
          add_le_add (add_le_add hbo2' hbi') hbo1'
      _ = 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ)
          + 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (1 + (n : ℝ) ^ 2) := by
          ring
      _ ≤ 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ)
          + 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2 :=
          add_le_add_right hsup' _
  -- Squeeze: both pieces tend to 0.
  have hlim1 : Filter.Tendsto
      (fun n : ℕ => 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have h := (tendsto_log_sq_two_mul_div_atTop hN1).const_mul (4 * C)
    simpa [mul_div_assoc] using h
  have hlim2 : Filter.Tendsto
      (fun n : ℕ => 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 0) := by
    have h := (tendsto_log_sq_two_mul_div_sq_atTop hN1).const_mul (16 * C)
    simpa [mul_div_assoc] using h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n : ℕ => ‖∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => 4 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 2))) ^ 2 / (n : ℝ)
      + 16 * C * (Real.log ((N : ℝ) * (2 * (n : ℝ) + 4))) ^ 2 / (n : ℝ) ^ 2)
    tendsto_const_nhds
    (by simpa using hlim1.add hlim2)
    (Filter.Eventually.of_forall fun n => norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => hbound n hn⟩)

/-! ## Stage 5 (corrected): the assembly -/

/-- The corrected residue gap, conditional only on the rectangle identity
`(R)`, under GRH, for primitive `χ ≠ 1`. The corrected (G) is
discharged inside the proof: the vertical part is
`logDerivLeftHalfPlaneVerticalBound_of_primitive` (unconditional for
primitive `χ ≠ 1`), the horizontal part is
`logDerivHorizontalBound_of_goodHeightBound_upper` (via
`logDerivBoundAtGoodHeight_of_primitive`), with the constant taken to
be the max of the two. The contour-shift argument is the same as in
`smoothedExplicitResidueGapCorrected_of_identities`, with the far-left
truncated integral handled by
`farLeftTruncIntegral_tendsto_zero_corrected` and the horizontal
integrals by `horizontalIntegral_tendsto_zero_left` along the
quantitative sequence `Tₙ`. -/
theorem smoothedExplicitResidueGapCorrected_of_corrected_identities
    (χ : DirichletCharacter ℂ N)
    (hprim : DirichletCharacter.IsPrimitive χ) (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine)
    (hR : rectangleResidueIdentity χ) :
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
  -- The corrected (G), discharged: vertical part + quantitative horizontal part.
  obtain ⟨Cv, hCv0, hVb, hNV⟩ := logDerivLeftHalfPlaneVerticalBound_of_primitive hprim hχ
  obtain ⟨Ch, hCh0, T, hTlim, hTn, hTup, hTavoid, hTbound⟩ :=
    logDerivHorizontalBound_of_goodHeightBound_upper hχ
      (logDerivBoundAtGoodHeight_of_primitive hprim hχ)
  have hCG : 0 ≤ max Cv Ch := le_max_of_le_left hCv0
  have hV : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ max Cv Ch * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2 := by
    intro M t
    refine le_trans (hVb M t) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left Cv Ch) (sq_nonneg _)
  have hTb : ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
        ≤ max Cv Ch * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
        ≤ max Cv Ch * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 := by
    intro n σ hσ1 hσ2
    obtain ⟨h1, h2⟩ := hTbound n σ hσ1 hσ2
    constructor
    · exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right Cv Ch) (sq_nonneg _))
    · exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right Cv Ch) (sq_nonneg _))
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
  -- The left truncated vertical integrals vanish (corrected bound).
  have hL : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand χ x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)) Filter.atTop (𝓝 0) := by
    have h0 := farLeftTruncIntegral_tendsto_zero_corrected χ hχ hCG hV hNV hx T hTlim hTn hTup
    have h0' := h0.const_smul Complex.I
    simpa using h0'
  -- The horizontal difference vanishes.
  have hH : Filter.Tendsto (fun n : ℕ =>
      (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ - T n * Complex.I))
        - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand χ x (σ + T n * Complex.I)))
      Filter.atTop (𝓝 0) := by
    have htop := (horizontalIntegral_tendsto_zero_left χ hCG hx hN1 T hTlim hTn hTb).1
    have hbot := (horizontalIntegral_tendsto_zero_left χ hCG hx hN1 T hTlim hTn hTb).2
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

#print axioms perronIntegrand_norm_le_re_neg_corrected
#print axioms perronIntegrand_norm_le_re_neg_decay_corrected
#print axioms tendsto_log_sq_two_mul_div_atTop
#print axioms tendsto_log_sq_two_mul_div_sq_atTop
#print axioms logDerivHorizontalBound_of_goodHeightBound_upper
#print axioms farLeftTruncIntegral_tendsto_zero_corrected
#print axioms smoothedExplicitResidueGapCorrected_of_corrected_identities

end ExplicitFormulaCore
