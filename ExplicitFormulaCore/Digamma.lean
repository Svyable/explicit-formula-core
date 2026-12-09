import ExplicitFormulaCore.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Digamma bound

Burner 3CORE-2 (Dec 9, 2026). Status: **proved, sorry-free**.

Proves the digamma bound (blocker (A) in `research/E-TRACE.md` §9.3, on the
critical path to the off-line `(L'/L)` bound, which unblocks the smoothed
explicit formula):

`∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.re → ‖Complex.digamma w‖ ≤ C * Real.log (2 + ‖w‖)`,
with `C = 10`.

Route (no Binet/Stirling, no Gamma-integral oscillation estimates — the crude
integral bound fails for large `|Im w|`):
1. Real series: differentiate `Real.BohrMollerup.logGammaSeq` termwise
   (uniform convergence on balls), giving `ψ(x+1) = -γ + ∑' x/((n+1)(n+1+x))`
   for real `x > 0`.
2. Complex series: the same series is differentiable on `Re z > -1` (locally
   uniform convergence of the derivative series, M-test on balls); `ψ(·+1)`
   is analytic there (Gamma is); the identity theorem (`AnalyticOnNhd
   .eqOn_of_preconnected_of_frequently_eq`, agreement on real points
   accumulating at `2`) extends the identity to all `Re z > -1`.
3. Bound: for `w` with `Re w ≥ 1`, write `z = w - 1` (`Re z ≥ 0`), split the
   series at `N = ⌊‖z‖⌋₊ + 1`: head `≤ 2(1 + log (2 + ‖w‖))` (harmonic bound),
   tail `≤ ‖z‖/N ≤ 1` (telescoping `∑' 1/(n+N+1)² ≤ 1/N`); with `γ < 2/3`
   the total is `≤ 10 * log (2 + ‖w‖)`.

The series identity `digamma_series` is kept as a non-private lemma: burner (B)
(`logDeriv_offLine_of_circle_bound`) can consume it directly.
-/

open Complex Real Filter Topology
open scoped BigOperators

namespace ExplicitFormulaCore

/-- The `m`-th term (`m : ℕ`, i.e. `n = m + 1`) of the digamma series. -/
noncomputable def digTerm (x : ℝ) (m : ℕ) : ℝ :=
  x / (((m : ℝ) + 1) * ((m : ℝ) + 1 + x))

/-- The derivative of `logGammaSeq · n`: `log n - ∑_{m<n+1} 1/(x+m)`. -/
noncomputable def dseq (n : ℕ) (x : ℝ) : ℝ :=
  Real.log n - ∑ m ∈ Finset.range (n + 1), (x + (m : ℝ))⁻¹

/-- The limit of `dseq n x`: `-γ - 1/x + ∑' digTerm x`. -/
noncomputable def dlim (x : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - x⁻¹ + ∑' m : ℕ, digTerm x m

lemma summable_digTerm {x : ℝ} (hx : 0 < x) : Summable (digTerm x) := by
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h2
    simpa using h
  have hmul : Summable (fun m : ℕ => x / ((m : ℝ) + 1) ^ 2) := by
    have := hshift.mul_left x
    simpa [div_eq_mul_inv, mul_comm] using this
  apply Summable.of_norm_bounded hmul
  intro m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmx : (0 : ℝ) < (m : ℝ) + 1 + x := by linarith [hx]
  rw [digTerm, Real.norm_eq_abs,
    abs_of_pos (div_pos hx (mul_pos hm1 hmx))]
  have hle : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + x) := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    calc ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) * ((m : ℝ) + 1) := by ring
      _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + x) :=
          mul_le_mul_of_nonneg_left (by linarith [hx]) h1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hx.le
  rw [inv_le_inv₀ (mul_pos hm1 hmx) (by positivity : (0:ℝ) < ((m:ℝ)+1)^2)]
  exact hle

lemma harmonic_cast (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ := by
  rw [harmonic]
  push_cast
  rfl

lemma digTerm_eq (x : ℝ) (m : ℕ) (hx : 0 < x) :
    digTerm x m = ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 1 + x)⁻¹ := by
  rw [digTerm]
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hmx : ((m : ℝ) + 1 + x) ≠ 0 := by positivity
  field_simp
  ring

lemma dseq_eq {n : ℕ} {x : ℝ} (hx : 0 < x) :
    dseq n x = (Real.log n - ((harmonic n : ℚ) : ℝ)) - x⁻¹ +
      ∑ m ∈ Finset.range n, digTerm x m := by
  rw [dseq]
  have hsum : ∑ m ∈ Finset.range (n + 1), (x + (m : ℝ))⁻¹ =
      x⁻¹ + ∑ m ∈ Finset.range n, ((m : ℝ) + 1 + x)⁻¹ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [show (x + (((m + 1 : ℕ)) : ℝ)) = (m : ℝ) + 1 + x by push_cast; ring]
  rw [hsum, harmonic_cast]
  have hterm : ∑ m ∈ Finset.range n, digTerm x m =
      (∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹) -
        ∑ m ∈ Finset.range n, ((m : ℝ) + 1 + x)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    exact digTerm_eq x m hx
  rw [hterm]
  ring

lemma hasDerivAt_logGammaSeq (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => Real.BohrMollerup.logGammaSeq y n) (dseq n x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y * Real.log n) (Real.log n) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log n)
  have h2 : HasDerivAt (fun _ : ℝ => Real.log (↑(Nat.factorial n))) 0 x := hasDerivAt_const x _
  have h3 : ∀ m ∈ Finset.range (n + 1),
      HasDerivAt (fun y : ℝ => Real.log (y + (m : ℝ))) ((x + (m : ℝ))⁻¹) x := by
    intro m _
    have hm : (0 : ℝ) < x + (m : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hx]
    have h := ((hasDerivAt_id x).add_const (m : ℝ)).log (ne_of_gt hm)
    simpa [one_div] using h
  have h4 := HasDerivAt.sum h3
  have h5 := (h1.add h2).sub h4
  have hder : Real.log n + 0 - ∑ m ∈ Finset.range (n + 1), (x + (m : ℝ))⁻¹ = dseq n x := by
    rw [dseq, add_zero]
  have hfun : ((fun y : ℝ => y * Real.log n) + (fun _ : ℝ => Real.log (↑(Nat.factorial n)))) -
        (∑ i ∈ Finset.range (n + 1), fun y : ℝ => Real.log (y + (i : ℝ))) =
      (fun y => Real.BohrMollerup.logGammaSeq y n) := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rfl
  rw [hfun, hder] at h5
  exact h5

/-- Uniform convergence of `dseq` to `dlim` on a ball around `x₀` staying in `(0, ∞)`. -/
lemma tendstoUniformlyOn_dseq {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn dseq dlim atTop (Metric.ball x₀ (x₀ / 2)) := by
  set B : ℝ := 3 * x₀ / 2 with hB
  have hBpos : 0 < B := by positivity
  have hball : ∀ x ∈ Metric.ball x₀ (x₀ / 2), x₀ / 2 < x ∧ x < B := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    constructor
    · have := abs_lt.mp hx
      linarith
    · have := abs_lt.mp hx
      linarith
  -- The partial sums of `digTerm` converge uniformly on the ball (M-test).
  have hS : TendstoUniformlyOn (fun N : ℕ => fun x : ℝ => ∑ m ∈ Finset.range N, digTerm x m)
      (fun x : ℝ => ∑' m : ℕ, digTerm x m) atTop (Metric.ball x₀ (x₀ / 2)) := by
    apply tendstoUniformlyOn_tsum_nat
    · have h2 : Summable (fun m : ℕ => B / ((m : ℝ) + 1) ^ 2) := by
        have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          summable_one_div_nat_pow.mpr (by norm_num)
        have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
          have h := (summable_nat_add_iff
            (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hbase
          simpa using h
        have := hshift.mul_left B
        simpa [div_eq_mul_inv, mul_comm] using this
      exact h2
    · intro m x hx
      have hxpos : 0 < x := by have := (hball x hx).1; linarith [hx₀]
      have hxB : x ≤ B := by have := (hball x hx).2; linarith
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmx : (0 : ℝ) < (m : ℝ) + 1 + x := by linarith [hxpos]
      rw [digTerm, Real.norm_eq_abs, abs_of_pos (div_pos hxpos (mul_pos hm1 hmx))]
      have hle : x / (((m : ℝ) + 1) * ((m : ℝ) + 1 + x)) ≤ B / ((m : ℝ) + 1) ^ 2 := by
        have h1 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + x) := by
          calc ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) * ((m : ℝ) + 1) := by ring
            _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + x) :=
                mul_le_mul_of_nonneg_left (by linarith [hxpos]) hm1.le
        have h2 : x / (((m : ℝ) + 1) * ((m : ℝ) + 1 + x)) ≤
            B / (((m : ℝ) + 1) * ((m : ℝ) + 1 + x)) := by
          gcongr
        exact h2.trans (by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hBpos.le
          rw [inv_le_inv₀ (mul_pos hm1 hmx) (by positivity : (0:ℝ) < ((m:ℝ)+1)^2)]
          exact h1)
      exact hle
  -- The `log n - harmonic n` part converges (uniformly, since it is `x`-independent).
  have hA : Tendsto (fun n : ℕ => Real.log n - ((harmonic n : ℚ) : ℝ)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h := Real.tendsto_harmonic_sub_log.neg
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) - ((harmonic n : ℚ) : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) := by
      have h' : (fun n : ℕ => Real.log (n : ℝ) - ((harmonic n : ℚ) : ℝ)) =
          (fun n : ℕ => -(((harmonic n : ℚ) : ℝ) - Real.log (n : ℝ))) := by
        funext n; ring
      rw [h']
      exact h
    exact h2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hA' : ∀ᶠ n : ℕ in atTop, |Real.log (n : ℝ) - ((harmonic n : ℚ) : ℝ) -
      (-Real.eulerMascheroniConstant)| < ε / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hA) (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h := hN n hn
    rwa [Real.dist_eq] at h
  have hS' : ∀ᶠ n in atTop, ∀ x ∈ Metric.ball x₀ (x₀ / 2),
      dist (∑' m : ℕ, digTerm x m) (∑ m ∈ Finset.range n, digTerm x m) < ε / 2 :=
    (Metric.tendstoUniformlyOn_iff.mp hS) (ε / 2) (by positivity)
  filter_upwards [hA', hS'] with n hnA hnS
  intro x hx
  have hxpos : 0 < x := by have := (hball x hx).1; linarith [hx₀]
  rw [dseq_eq hxpos]
  unfold dlim
  rw [Real.dist_eq, abs_sub_comm]
  have hdiff : (Real.log n - ((harmonic n : ℚ) : ℝ)) - x⁻¹ +
        ∑ m ∈ Finset.range n, digTerm x m -
        (-Real.eulerMascheroniConstant - x⁻¹ + ∑' m : ℕ, digTerm x m) =
      (Real.log n - ((harmonic n : ℚ) : ℝ) - (-Real.eulerMascheroniConstant)) +
        (∑ m ∈ Finset.range n, digTerm x m - ∑' m : ℕ, digTerm x m) := by ring
  rw [hdiff]
  calc |(Real.log n - ((harmonic n : ℚ) : ℝ) - (-Real.eulerMascheroniConstant)) +
          (∑ m ∈ Finset.range n, digTerm x m - ∑' m : ℕ, digTerm x m)|
      ≤ |Real.log n - ((harmonic n : ℚ) : ℝ) - (-Real.eulerMascheroniConstant)| +
          |∑ m ∈ Finset.range n, digTerm x m - ∑' m : ℕ, digTerm x m| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add hnA
        rw [abs_sub_comm, ← Real.dist_eq]
        exact hnS x hx
    _ = ε := by ring

lemma hasDerivAt_logGamma (x₀ : ℝ) (hx₀ : 0 < x₀) :
    HasDerivAt (fun x => Real.log (Real.Gamma x)) (dlim x₀) x₀ := by
  apply hasDerivAt_of_tendstoUniformlyOn (s := Metric.ball x₀ (x₀ / 2)) Metric.isOpen_ball
    (tendstoUniformlyOn_dseq hx₀)
  · filter_upwards with n x hx
    exact hasDerivAt_logGammaSeq n x (by have := (Metric.mem_ball.mp hx); rw [Real.dist_eq] at this; have := abs_lt.mp this; linarith [hx₀])
  · intro x hx
    exact Real.BohrMollerup.tendsto_log_gamma
      (by have := (Metric.mem_ball.mp hx); rw [Real.dist_eq] at this; have := abs_lt.mp this; linarith [hx₀])
  · exact Metric.mem_ball_self (by positivity)

lemma deriv_logGamma_eq (x : ℝ) (hx : 0 < x) :
    deriv (fun x => Real.log (Real.Gamma x)) x = dlim x :=
  (hasDerivAt_logGamma x hx).deriv

lemma deriv_Gamma_complex_ofReal (x : ℝ) (hx : 0 < x) :
    deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have hneC : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    have hle : (-(m : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith [hx]
  have hneR : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m h
    have hle : (-(m : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith [hx]
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ hneC).hasDerivAt
  have hr : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma hneR).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ))
      (deriv Complex.Gamma (x : ℂ)) x := hc.comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ))
      ((deriv Real.Gamma x : ℝ) : ℂ) x := hr.ofReal_comp
  have hfun : (fun y : ℝ => Complex.Gamma (y : ℂ)) =
      (fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ)) :=
    funext fun y => Complex.Gamma_ofReal y
  rw [hfun] at h2
  exact h2.unique h3

lemma digamma_ofReal (x : ℝ) (hx : 0 < x) :
    Complex.digamma (x : ℂ) = (dlim x : ℂ) := by
  have hG : Complex.Gamma (x : ℂ) = ((Real.Gamma x : ℝ) : ℂ) := Complex.Gamma_ofReal x
  have hneR : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m h
    have hle : (-(m : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith [hx]
  have hlog : deriv (fun x => Real.log (Real.Gamma x)) x =
      deriv Real.Gamma x / Real.Gamma x := by
    have hd := (Real.differentiableAt_Gamma hneR).hasDerivAt.log
      (Real.Gamma_pos_of_pos hx).ne'
    exact hd.deriv
  rw [Complex.digamma_def, logDeriv_apply, deriv_Gamma_complex_ofReal x hx, hG,
    ← Complex.ofReal_div, ← hlog, deriv_logGamma_eq x hx]

lemma digamma_series_real (x : ℝ) (hx : 0 < x) :
    Complex.digamma ((x : ℂ) + 1) =
      -Real.eulerMascheroniConstant +
        ∑' m : ℕ, (x : ℂ) / (((m : ℂ) + 1) * (((m : ℂ) + 1) + (x : ℂ))) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    have hle : (-(m : ℝ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith [hx]
  rw [Complex.digamma_apply_add_one _ hne, digamma_ofReal x hx]
  have hsum : ((∑' m : ℕ, digTerm x m : ℝ) : ℂ) =
      ∑' m : ℕ, (x : ℂ) / (((m : ℂ) + 1) * (((m : ℂ) + 1) + (x : ℂ))) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    simp only [digTerm, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast]
  unfold dlim
  push_cast
  rw [← hsum, Complex.ofReal_tsum]
  ring

/-- Complex digamma series term. -/
noncomputable def digTermC (z : ℂ) (m : ℕ) : ℂ :=
  z / (((m : ℂ) + 1) * (((m : ℂ) + 1) + z))

/-- The digamma series function `-γ + ∑' z/((n+1)(n+1+z))`. -/
noncomputable def digSeries (z : ℂ) : ℂ :=
  -Real.eulerMascheroniConstant + ∑' m : ℕ, digTermC z m

lemma summable_digTermC {z : ℂ} (hz : -1 < z.re) : Summable (digTermC z) := by
  set C : ℝ := ‖z‖ / ‖(1 : ℂ) + z‖ + 2 * ‖z‖ with hC
  have hCnn : 0 ≤ C := by
    apply add_nonneg _ (by positivity)
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgsum : Summable (fun m : ℕ => C / ((m : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff
        (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hbase
      simpa using h
    have := hshift.mul_left C
    simpa [div_eq_mul_inv, mul_comm] using this
  apply Summable.of_norm_bounded hgsum
  intro m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnorm_m1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    have h : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm1]
  have hnorm_mz : (m : ℝ) ≤ ‖((m : ℂ) + 1) + z‖ := by
    have h := Complex.abs_re_le_norm (((m : ℂ) + 1) + z)
    have hre : (((m : ℂ) + 1) + z).re = (m : ℝ) + 1 + z.re := by simp
    rw [hre] at h
    have hnn : (0:ℝ) ≤ (m : ℝ) + 1 + z.re := by
      have : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hz]
    rw [abs_of_nonneg hnn] at h
    linarith [h]
  rw [digTermC, norm_div, norm_mul, hnorm_m1]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp only [Nat.cast_zero, zero_add, one_mul]
    have hle : ‖z‖ / ‖(1 : ℂ) + z‖ ≤ C / (1 : ℝ) ^ 2 := by
      have h1 : ‖z‖ / ‖(1 : ℂ) + z‖ ≤ C := by
        rw [hC]
        have hnn : (0:ℝ) ≤ ‖z‖ / ‖(1 : ℂ) + z‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        have h2z : (0:ℝ) ≤ 2 * ‖z‖ := by positivity
        linarith [hnn, h2z]
      simpa only [one_pow, div_one] using h1
    exact hle
  · have hmge : ((m : ℝ) + 1) / 2 ≤ ‖((m : ℂ) + 1) + z‖ := by
      have hmge' : (m : ℝ) ≤ ‖((m : ℂ) + 1) + z‖ := hnorm_mz
      have hm1' : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      linarith [hmge']
    have hB : ((m : ℝ) + 1) * (((m : ℝ) + 1) / 2) ≤
        ((m : ℝ) + 1) * ‖((m : ℂ) + 1) + z‖ :=
      mul_le_mul_of_nonneg_left hmge hm1.le
    have hEq : 2 * ‖z‖ / ((m : ℝ) + 1) ^ 2 =
        ‖z‖ / (((m : ℝ) + 1) * (((m : ℝ) + 1) / 2)) := by
      have hne : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hm1
      field_simp
    have hbound : ‖z‖ / (((m : ℝ) + 1) * ‖((m : ℂ) + 1) + z‖) ≤
        2 * ‖z‖ / ((m : ℝ) + 1) ^ 2 := by
      rw [hEq]
      exact div_le_div_of_nonneg_left (norm_nonneg _)
        (by positivity : (0:ℝ) < ((m:ℝ)+1) * (((m:ℝ)+1)/2)) hB
    have hC2 : 2 * ‖z‖ / ((m : ℝ) + 1) ^ 2 ≤ C / ((m : ℝ) + 1) ^ 2 := by
      gcongr
      rw [hC]
      have hnn : (0:ℝ) ≤ ‖z‖ / ‖(1 : ℂ) + z‖ :=
        div_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith [hnn]
    exact hbound.trans hC2

lemma hasDerivAt_digTermC (m : ℕ) {w : ℂ} (hw : -1 < w.re) :
    HasDerivAt (fun v : ℂ => digTermC v m)
      ((1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2) w := by
  have hc : ((m : ℂ) + 1) ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h2
    have hnn : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hcw : ((m : ℂ) + 1) + w ≠ 0 := by
    intro h
    have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h2
    have hnn : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [hw]
  have h1 : HasDerivAt (fun v : ℂ => ((m : ℂ) + 1) + v) (1 : ℂ) w :=
    (hasDerivAt_id w).const_add ((m : ℂ) + 1)
  have h2 := (hasDerivAt_const w ((m : ℂ) + 1)).mul h1
  have hdiv := (hasDerivAt_id w).div h2 (mul_ne_zero hc hcw)
  refine (hdiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with v
    rfl
  · simp only [id_eq, Pi.mul_apply]
    field_simp
    ring

lemma deriv_partialSum (N : ℕ) (w : ℂ) (hw : -1 < w.re) :
    deriv (fun v : ℂ => -Real.eulerMascheroniConstant +
      ∑ m ∈ Finset.range N, digTermC v m) w =
      ∑ m ∈ Finset.range N, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2 := by
  have hsum : HasDerivAt (fun y : ℂ => ∑ m ∈ Finset.range N, digTermC y m)
      (∑ m ∈ Finset.range N, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2) w :=
    HasDerivAt.fun_sum (fun m _ => hasDerivAt_digTermC m hw)
  have hconst : HasDerivAt (fun _ : ℂ => (-Real.eulerMascheroniConstant : ℂ)) 0 w :=
    hasDerivAt_const w _
  have h := hconst.add hsum
  have hfun2 : ((fun _ : ℂ => (-Real.eulerMascheroniConstant : ℂ)) +
        (fun y : ℂ => ∑ m ∈ Finset.range N, digTermC y m)) =
      (fun v : ℂ => -Real.eulerMascheroniConstant +
        ∑ m ∈ Finset.range N, digTermC v m) := by
    funext v
    simp only [Pi.add_apply]
  rw [hfun2, zero_add] at h
  exact h.deriv

lemma differentiableOn_partialSum (N : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ => -Real.eulerMascheroniConstant +
      ∑ m ∈ Finset.range N, digTermC w m) {z : ℂ | -1 < z.re} := by
  apply DifferentiableOn.add (differentiableOn_const _)
  have hsum : (fun w : ℂ => ∑ m ∈ Finset.range N, digTermC w m) =
      (∑ m ∈ Finset.range N, fun w : ℂ => digTermC w m) := by
    funext w
    simp only [Finset.sum_apply]
  rw [hsum]
  apply DifferentiableOn.sum
  intro m _
  show DifferentiableOn ℂ (fun w : ℂ => digTermC w m) {z : ℂ | -1 < z.re}
  unfold digTermC
  apply DifferentiableOn.div differentiableOn_id
  · apply DifferentiableOn.mul (differentiableOn_const _)
    exact (differentiableOn_const _).add differentiableOn_id
  · intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    apply mul_ne_zero
    · intro h
      have h2 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h2
      have hnn : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · intro h
      have h2 := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h2
      have hnn : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hw]

lemma hasDerivAt_digSeries {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt digSeries (∑' m : ℕ, (1 : ℂ) / (((m : ℂ) + 1) + z) ^ 2) z := by
  classical
  set U : Set ℂ := {z : ℂ | -1 < z.re} with hU
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  -- Locally uniform convergence of the derivatives, via uniform convergence on balls.
  have hU : TendstoLocallyUniformlyOn
      (deriv ∘ (fun N : ℕ => fun w : ℂ => -Real.eulerMascheroniConstant +
        ∑ m ∈ Finset.range N, digTermC w m))
      (fun w : ℂ => ∑' m : ℕ, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_filter]
    intro z₀ hz₀
    have hz₀' : -1 < z₀.re := hz₀
    rw [hopen.nhdsWithin_eq hz₀]
    -- Uniform convergence on the ball of radius `(z₀.re + 1) / 2` around `z₀`.
    set r : ℝ := (z₀.re + 1) / 2 with hr
    have hrpos : 0 < r := by linarith [hz₀']
    have hwlow : ∀ w ∈ Metric.ball z₀ r, -1 < w.re ∧ z₀.re - r < w.re := by
      intro w hw
      have hmem := Metric.mem_ball.mp hw
      rw [Complex.dist_eq] at hmem
      have hre : (w - z₀).re = w.re - z₀.re := by simp
      have hle := Complex.abs_re_le_norm (w - z₀)
      rw [hre] at hle
      have h2 := abs_lt.mp (lt_of_le_of_lt hle hmem)
      exact ⟨by linarith [hz₀', h2.1], by linarith [h2.1]⟩
    set c : ℝ := min r 1 with hc
    have hcpos : 0 < c := lt_min hrpos one_pos
    have hc1 : c ≤ 1 := min_le_right _ _
    have hS : TendstoUniformlyOn
        (fun N : ℕ => fun w : ℂ => ∑ m ∈ Finset.range N,
          (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2)
        (fun w : ℂ => ∑' m : ℕ, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2) atTop
        (Metric.ball z₀ r) := by
      apply tendstoUniformlyOn_tsum_nat
      · have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          summable_one_div_nat_pow.mpr (by norm_num)
        have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
          have h := (summable_nat_add_iff
            (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hbase
          simpa using h
        exact hshift.mul_left (c ^ 2)⁻¹
      · intro m w hw
        have hwre : -1 < w.re := (hwlow w hw).1
        have hwlow2 : z₀.re - r < w.re := (hwlow w hw).2
        have hD : c * ((m : ℝ) + 1) ≤ ‖((m : ℂ) + 1) + w‖ := by
          have h := Complex.abs_re_le_norm (((m : ℂ) + 1) + w)
          have hre : (((m : ℂ) + 1) + w).re = (m : ℝ) + 1 + w.re := by simp
          rw [hre] at h
          have hnn : (0:ℝ) ≤ (m : ℝ) + 1 + w.re := by
            have hnnm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith [hwre]
          rw [abs_of_nonneg hnn] at h
          have hmr : (m : ℝ) + r ≤ (m : ℝ) + 1 + w.re := by
            have hwr : w.re > r - 1 := by linarith [hz₀', hwlow2]
            linarith [hwr]
          have hcm : c * ((m : ℝ) + 1) ≤ (m : ℝ) + r := by
            rcases le_total r 1 with hr1 | hr1
            · have hcr : c = r := by rw [hc]; exact min_eq_left hr1
              rw [hcr]
              have hrm : r * (m : ℝ) ≤ (m : ℝ) :=
                mul_le_of_le_one_left (Nat.cast_nonneg m) hr1
              have hrr : r * ((m : ℝ) + 1) = r * (m : ℝ) + r := by ring
              linarith [hrm, hrr]
            · have hcr : c = 1 := by rw [hc]; exact min_eq_right hr1
              rw [hcr]
              simp only [one_mul]
              linarith [hr1]
          linarith [h, hcm, hmr]
        have hDpos : (0:ℝ) < c * ((m : ℝ) + 1) := by positivity
        have hDpos2 : (0:ℝ) < ‖((m : ℂ) + 1) + w‖ := lt_of_lt_of_le hDpos hD
        rw [norm_div, norm_one, norm_pow]
        have hle : (‖((m : ℂ) + 1) + w‖ ^ 2)⁻¹ ≤ ((c * ((m : ℝ) + 1)) ^ 2)⁻¹ := by
          rw [inv_le_inv₀ (pow_pos hDpos2 2) (pow_pos hDpos 2)]
          exact pow_le_pow_left₀ hDpos.le hD 2
        calc 1 / ‖((m : ℂ) + 1) + w‖ ^ 2
            = (‖((m : ℂ) + 1) + w‖ ^ 2)⁻¹ := one_div _
          _ ≤ ((c * ((m : ℝ) + 1)) ^ 2)⁻¹ := hle
          _ = (c ^ 2)⁻¹ * (1 / ((m : ℝ) + 1) ^ 2) := by
              rw [mul_pow, mul_inv, one_div]
    -- Convert to the `deriv ∘ f` form and restrict to the ball, which lies in `𝓝 z₀`.
    have hconv : ∀ N : ℕ, ∀ w ∈ Metric.ball z₀ r,
        (deriv ∘ (fun N : ℕ => fun w : ℂ => -Real.eulerMascheroniConstant +
          ∑ m ∈ Finset.range N, digTermC w m)) N w =
          ∑ m ∈ Finset.range N, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2 := by
      intro N w hw
      exact deriv_partialSum N w (hwlow w hw).1
    have hUball : TendstoUniformlyOn
        (deriv ∘ (fun N : ℕ => fun w : ℂ => -Real.eulerMascheroniConstant +
          ∑ m ∈ Finset.range N, digTermC w m))
        (fun w : ℂ => ∑' m : ℕ, (1 : ℂ) / (((m : ℂ) + 1) + w) ^ 2) atTop
        (Metric.ball z₀ r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hS' := (Metric.tendstoUniformlyOn_iff.mp hS) ε hε
      filter_upwards [hS'] with N hN w hw
      rw [hconv N w hw]
      exact hN w hw
    exact (tendstoUniformlyOnFilter_iff_tendsto.mp hUball.tendstoUniformlyOnFilter).mono_left
      (Filter.prod_mono le_rfl (le_principal_iff.mpr (Metric.ball_mem_nhds z₀ hrpos)))
  apply hasDerivAt_of_tendsto_locally_uniformly_on' hopen hU
  · filter_upwards with N
    exact differentiableOn_partialSum N
  · intro w hw
    have hw' : -1 < w.re := hw
    have hsum := (summable_digTermC hw').tendsto_sum_tsum_nat
    have h2 := hsum.const_add (-Real.eulerMascheroniConstant : ℂ)
    have hdig : digSeries w = -Real.eulerMascheroniConstant +
        ∑' m : ℕ, digTermC w m := rfl
    rw [hdig]
    exact h2
  · exact hz

lemma differentiableOn_digSeries :
    DifferentiableOn ℂ digSeries {z : ℂ | -1 < z.re} := by
  intro w hw
  exact (hasDerivAt_digSeries hw).differentiableAt.differentiableWithinAt

lemma analyticOnNhd_digSeries :
    AnalyticOnNhd ℂ digSeries {z : ℂ | -1 < z.re} :=
  differentiableOn_digSeries.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

lemma differentiableOn_digamma_shift :
    DifferentiableOn ℂ (fun z => Complex.digamma (z + 1)) {z : ℂ | -1 < z.re} := by
  intro w hw
  have hw' : -1 < w.re := hw
  have hw1 : 0 < (w + 1).re := by
    have hre : (w + 1).re = w.re + 1 := by simp
    linarith [hw']
  have hne : Complex.Gamma (w + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw1
  have hG : DifferentiableAt ℂ Complex.Gamma (w + 1) :=
    Complex.differentiableAt_Gamma (w + 1) (fun m => by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      have hnn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      linarith [hw'])
  have hΓan : AnalyticAt ℂ Complex.Gamma (w + 1) := by
    have hd : DifferentiableOn ℂ Complex.Gamma (Metric.ball (w + 1) (w + 1).re) := by
      intro s hs
      have hsre : 0 < s.re := by
        have hmem := Metric.mem_ball.mp hs
        rw [Complex.dist_eq] at hmem
        have hle := Complex.abs_re_le_norm (s - (w + 1))
        have hre : (s - (w + 1)).re = s.re - (w + 1).re := by simp
        rw [hre] at hle
        have h2 := abs_lt.mp (lt_of_le_of_lt hle hmem)
        linarith [h2.1, hw1]
      exact (Complex.differentiableAt_Gamma s (fun m => by
        intro h
        have hre2 := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at hre2
        have hnn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        linarith [hsre])).differentiableWithinAt
    exact hd.analyticAt (Metric.ball_mem_nhds (w + 1) hw1)
  have hdG : DifferentiableAt ℂ (deriv Complex.Gamma) (w + 1) := hΓan.deriv.differentiableAt
  have hshift : DifferentiableAt ℂ (fun z : ℂ => z + 1) w :=
    differentiableAt_id.add (differentiableAt_const 1)
  have hnum : DifferentiableAt ℂ (fun z : ℂ => deriv Complex.Gamma (z + 1)) w :=
    DifferentiableAt.fun_comp' w hdG hshift
  have hden : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) w :=
    DifferentiableAt.fun_comp' w hG hshift
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1)) w :=
    hnum.div hden hne
  have heq : (fun z : ℂ => deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1)) =
      fun z => Complex.digamma (z + 1) := by
    funext z
    rw [Complex.digamma_def, logDeriv_apply]
  rw [heq] at hdiv
  exact hdiv.differentiableWithinAt

lemma analyticOnNhd_digamma_shift :
    AnalyticOnNhd ℂ (fun z => Complex.digamma (z + 1)) {z : ℂ | -1 < z.re} :=
  differentiableOn_digamma_shift.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

lemma convex_U' : Convex ℝ {z : ℂ | -1 < z.re} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha0
  · have hb1 : b = 1 := by linarith [hab]
    rw [hb1]
    simp [hy]
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · have ha1 : a = 1 := by linarith [hab]
      rw [ha1]
      simp [hx]
    · have h1 : -a < a * x.re := by
        have h := mul_lt_mul_of_pos_left hx ha0
        rwa [mul_neg, mul_one] at h
      have h2 : -b < b * y.re := by
        have h := mul_lt_mul_of_pos_left hy hb0
        rwa [mul_neg, mul_one] at h
      linarith [h1, h2, hab]

/-- The digamma series identity for `Re z > -1`, by the identity theorem. -/
lemma digamma_series {z : ℂ} (hz : -1 < z.re) :
    Complex.digamma (z + 1) = digSeries z := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      (fun z => Complex.digamma (z + 1)) z = digSeries z := by
    have hlim : Filter.Tendsto
        (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 2) : ℝ) : ℂ))
        Filter.atTop (𝓝[≠] (2 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2))
            Filter.atTop (𝓝 0) := by
          have h : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (↑(n + 2) : ℝ))
              Filter.atTop (𝓝 0) :=
            (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
          have hfun : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
              (fun n : ℕ => 1 / (↑(n + 2) : ℝ)) := by
            funext n
            push_cast
            ring
          rw [hfun]
          exact h
        have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 2) := by
          have h := h1.const_add 2
          simpa using h
        have h3 := (Complex.continuous_ofReal.tendsto (2:ℝ)).comp h2
        have hcast2 : ((2:ℝ):ℂ) = (2:ℂ) := by norm_num
        rw [hcast2] at h3
        exact h3
      · filter_upwards with n
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hcon
        have hnorm : ‖(((2:ℝ) + 1/((n:ℝ)+2) : ℝ):ℂ) - 2‖ = 1/((n:ℝ)+2) := by
          have hthis : (((2:ℝ) + 1/((n:ℝ)+2) : ℝ):ℂ) - 2 =
              ((1/((n:ℝ)+2) : ℝ):ℂ) := by
            push_cast
            ring
          rw [hthis, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hcon] at hnorm
        have hpos : (0:ℝ) < 1/((n:ℝ)+2) := by positivity
        simp only [sub_self, norm_zero] at hnorm
        linarith
    have hagree : ∀ᶠ (n : ℕ) in Filter.atTop,
        (fun z => Complex.digamma (z + 1))
            (((2:ℝ) + 1/((n:ℝ)+2) : ℝ):ℂ) =
          digSeries (((2:ℝ) + 1/((n:ℝ)+2) : ℝ):ℂ) := by
      filter_upwards with n
      have hx : (0:ℝ) < 2 + 1/((n:ℝ)+2) := by
        have hpos : (0:ℝ) < 1/((n:ℝ)+2) := by positivity
        linarith
      show Complex.digamma (↑(2 + 1/((n:ℝ)+2)) + 1) =
        digSeries ↑(2 + 1/((n:ℝ)+2))
      rw [digamma_series_real _ hx, digSeries]
      congr 1
    exact hlim.frequently hagree.frequently
  exact analyticOnNhd_digamma_shift.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_digSeries convex_U'.isPreconnected
    (by norm_num : (2:ℂ) ∈ {z : ℂ | -1 < z.re}) hfreq hz

/-- Partial-sum telescoping identity. -/
lemma sum_range_telescope' (N : ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1:ℝ)/((i:ℝ)+N) - 1/((i:ℝ)+N+1)) =
      1/(N:ℝ) - 1/((n:ℝ)+N) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hcast : ((k+1 : ℕ):ℝ) = (k:ℝ) + 1 := by push_cast; ring
    rw [hcast]
    ring

lemma summable_one_div_sq_tail {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ => (1:ℝ) / ((n:ℝ) + N + 1)^2) := by
  have h2 : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ)^2) :=
    summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun m : ℕ => (1:ℝ) / ((m:ℝ) + 1)^2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ) / (n:ℝ)^2) 1).mpr h2
    simpa using h
  apply Summable.of_norm_bounded hshift
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)
  apply pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)+1) _ 2
  have hNN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  linarith

/-- Tail bound `∑' 1/(n+N+1)² ≤ 1/N`. -/
lemma tsum_one_div_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, (1:ℝ) / ((n:ℝ) + N + 1)^2 ≤ 1 / (N:ℝ) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hsum1 := summable_one_div_sq_tail hN
  have htel : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+N) - 1/((n:ℝ)+N+1)) := by
    refine summable_of_sum_range_le (c := 1 / (N:ℝ)) ?_ ?_
    · intro n
      have h1 : (0:ℝ) < (n:ℝ) + N := by
        have h2 : (0:ℝ) < (n:ℝ) + N + 1 := by positivity
        have hNN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
        linarith
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le h1
      linarith
    · intro n
      rw [sum_range_telescope']
      have h1 : (0:ℝ) ≤ 1/((n:ℝ)+N) := by positivity
      linarith [h1]
  have htel_val : ∑' n : ℕ, ((1:ℝ)/((n:ℝ)+N) - 1/((n:ℝ)+N+1)) = 1/(N:ℝ) := by
    have htend := htel.tendsto_sum_tsum_nat
    rw [show (fun n : ℕ => ∑ i ∈ Finset.range n,
          ((1:ℝ)/((i:ℝ)+N) - 1/((i:ℝ)+N+1))) =
        (fun n : ℕ => 1/(N:ℝ) - 1/((n:ℝ)+N)) from
        funext fun n => sum_range_telescope' N n] at htend
    have h0 : Filter.Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+N)) Filter.atTop (𝓝 0) := by
      have h : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (↑(n + N) : ℝ))
          Filter.atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat N).2 tendsto_one_div_atTop_nhds_zero_nat
      have hfun : (fun n : ℕ => (1:ℝ)/((n:ℝ)+N)) =
          (fun n : ℕ => 1 / (↑(n + N) : ℝ)) := by
        funext n
        push_cast
        ring
      rw [hfun]
      exact h
    have hlim2 : Filter.Tendsto (fun n : ℕ => (1:ℝ)/(N:ℝ) - 1/((n:ℝ)+N))
        Filter.atTop (𝓝 (1/(N:ℝ) - 0)) := by
      simpa using h0.const_sub (1/(N:ℝ))
    have huniq := tendsto_nhds_unique htend hlim2
    simpa using huniq
  calc ∑' n : ℕ, (1:ℝ) / ((n:ℝ) + N + 1)^2
      ≤ ∑' n : ℕ, ((1:ℝ)/((n:ℝ)+N) - 1/((n:ℝ)+N+1)) := by
        apply Summable.tsum_le_tsum _ hsum1 htel
        intro n
        have h1 : (0:ℝ) < (n:ℝ) + N := by
          have h2 : (0:ℝ) < (n:ℝ) + N + 1 := by positivity
          have hNN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
          linarith
        have h2 : (0:ℝ) < (n:ℝ) + N + 1 := by positivity
        have h1' : ((n:ℝ) + N) ≠ 0 := ne_of_gt h1
        have h2' : ((n:ℝ) + N + 1) ≠ 0 := ne_of_gt h2
        have hRHS : (1:ℝ)/((n:ℝ)+N) - 1/((n:ℝ)+N+1) =
            1/(((n:ℝ)+N)*((n:ℝ)+N+1)) := by
          field_simp
          ring
        rw [hRHS]
        apply one_div_le_one_div_of_le
          (by positivity : (0:ℝ) < ((n:ℝ)+N) * ((n:ℝ)+N+1))
        have h3 : ((n:ℝ)+N+1)^2 = ((n:ℝ)+N+1) * ((n:ℝ)+N+1) := by ring
        rw [h3]
        apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℝ) ≤ (n:ℝ)+N+1)
        linarith [h1]
    _ = 1 / (N:ℝ) := htel_val

lemma norm_add_one_add_le {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    ((k:ℝ) + 1) ≤ ‖((k:ℂ) + 1) + z‖ := by
  have h := Complex.abs_re_le_norm (((k:ℂ) + 1) + z)
  have hre : (((k:ℂ) + 1) + z).re = (k:ℝ) + 1 + z.re := by simp
  rw [hre] at h
  have hnn : (0:ℝ) ≤ (k:ℝ) + 1 + z.re := by
    have hnk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    linarith [hz]
  rw [abs_of_nonneg hnn] at h
  linarith [hz]

lemma norm_digTermC_le {z : ℂ} (hz : 0 ≤ z.re) (m : ℕ) :
    ‖digTermC z m‖ ≤ 2 / ((m:ℝ) + 1) := by
  have h1 := norm_add_one_add_le hz m
  have hnorm : ‖((m:ℂ) + 1)‖ = (m:ℝ) + 1 := by
    rw [show ((m:ℂ) + 1) = (((m:ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖z‖ ≤ 2 * ‖((m:ℂ) + 1) + z‖ := by
    have ht : ‖z‖ ≤ ‖((m:ℂ) + 1) + z‖ + ‖((m:ℂ) + 1)‖ := by
      have h := norm_sub_le (((m:ℂ) + 1) + z) ((m:ℂ) + 1)
      have heq : (((m:ℂ) + 1) + z) - ((m:ℂ) + 1) = z := by ring
      rwa [heq] at h
    rw [hnorm] at ht
    linarith [h1, ht]
  have hDpos : (0:ℝ) < ‖((m:ℂ) + 1) + z‖ := lt_of_lt_of_le (by positivity : (0:ℝ) < (m:ℝ)+1) h1
  have hmpos : (0:ℝ) < (m:ℝ) + 1 := by positivity
  rw [digTermC, norm_div, norm_mul, hnorm]
  have h4 : ‖z‖ / (((m:ℝ)+1) * ‖((m:ℂ)+1)+z‖) =
      (‖z‖ / ‖((m:ℂ)+1)+z‖) / ((m:ℝ)+1) := by
    rw [div_div, mul_comm ‖((m:ℂ)+1)+z‖ ((m:ℝ)+1)]
  rw [h4, div_le_iff₀ hmpos, div_mul_cancel₀ _ (ne_of_gt hmpos), div_le_iff₀ hDpos]
  exact h2

lemma norm_digTermC_le_sq {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    ‖digTermC z k‖ ≤ ‖z‖ / (((k:ℝ) + 1)^2) := by
  have h1 := norm_add_one_add_le hz k
  have hnorm : ‖((k:ℂ) + 1)‖ = (k:ℝ) + 1 := by
    rw [show ((k:ℂ) + 1) = (((k:ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hkpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hDpos : (0:ℝ) < ‖((k:ℂ) + 1) + z‖ := lt_of_lt_of_le hkpos h1
  rw [digTermC, norm_div, norm_mul, hnorm]
  apply div_le_div_of_nonneg_left (norm_nonneg z) (by positivity : (0:ℝ) < ((k:ℝ)+1)^2) _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left h1 hkpos.le

/-- The digamma bound: `‖ψ(w)‖ ≤ 10 * log (2 + ‖w‖)` for `Re w ≥ 1`. -/
theorem digamma_bound : ∃ C : ℝ, ∀ w : ℂ, 1 ≤ w.re →
    ‖Complex.digamma w‖ ≤ C * Real.log (2 + ‖w‖) := by
  refine ⟨10, fun w hw => ?_⟩
  set z : ℂ := w - 1 with hzdef
  have hzre : 0 ≤ z.re := by
    have hzre' : z.re = w.re - 1 := by simp [hzdef]
    linarith [hw]
  have hzre' : -1 < z.re := by linarith [hzre]
  have hdig : Complex.digamma w = digSeries z := by
    have h := digamma_series hzre'
    have hzw : z + 1 = w := by simp [hzdef]
    rwa [hzw] at h
  have hsum : Summable (fun m => ‖digTermC z m‖) := (summable_digTermC hzre').norm
  have hnorm_tsum : ‖∑' m : ℕ, digTermC z m‖ ≤ ∑' m : ℕ, ‖digTermC z m‖ :=
    norm_tsum_le_tsum_norm hsum
  have hγ : ‖(-Real.eulerMascheroniConstant : ℂ)‖ ≤ 2/3 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant] :
        (0:ℝ) ≤ Real.eulerMascheroniConstant)]
    exact Real.eulerMascheroniConstant_lt_two_thirds.le
  set N : ℕ := ⌊‖z‖⌋₊ + 1 with hNdef
  have hNpos : 1 ≤ N := by simp [hNdef]
  have hNgt : ‖z‖ < (N:ℝ) := by
    rw [hNdef]
    push_cast
    exact Nat.lt_floor_add_one ‖z‖
  have hNle : (N:ℝ) ≤ 2 + ‖w‖ := by
    have h1 : (⌊‖z‖⌋₊ : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg z)
    have h2 : ‖z‖ ≤ ‖w‖ + 1 := by
      have h := norm_sub_le w (1:ℂ)
      rw [norm_one] at h
      rw [hzdef]
      exact h
    rw [hNdef]
    push_cast
    linarith [h1, h2]
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hhead : ∑ m ∈ Finset.range N, ‖digTermC z m‖ ≤ 2 * (1 + Real.log (2 + ‖w‖)) := by
    calc ∑ m ∈ Finset.range N, ‖digTermC z m‖
        ≤ ∑ m ∈ Finset.range N, (2:ℝ) / ((m:ℝ) + 1) :=
          Finset.sum_le_sum (fun m _ => norm_digTermC_le hzre m)
      _ = 2 * ∑ m ∈ Finset.range N, (1:ℝ) / ((m:ℝ) + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = 2 * ((harmonic N : ℚ) : ℝ) := by
          simp only [one_div]
          rw [harmonic_cast]
      _ ≤ 2 * (1 + Real.log N) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          exact harmonic_le_one_add_log N
      _ ≤ 2 * (1 + Real.log (2 + ‖w‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          have hlog : Real.log (N:ℝ) ≤ Real.log (2 + ‖w‖) :=
            Real.log_le_log (by exact_mod_cast hNpos : (0:ℝ) < (N:ℝ)) hNle
          linarith [hlog]
  have htail : ∑' m : ℕ, ‖digTermC z (m + N)‖ ≤ 1 := by
    have hs1 : Summable (fun m : ℕ => ‖digTermC z (m + N)‖) :=
      (summable_nat_add_iff (f := fun m => ‖digTermC z m‖) N).mpr hsum
    have hs2 : Summable (fun m : ℕ => ‖z‖ / (((m:ℝ) + N + 1)^2)) := by
      have h := (summable_one_div_sq_tail hNpos).mul_left ‖z‖
      have hfun : (fun m : ℕ => ‖z‖ * ((1:ℝ) / (((m:ℝ) + N + 1)^2))) =
          (fun m : ℕ => ‖z‖ / (((m:ℝ) + N + 1)^2)) := by
        funext m
        rw [mul_one_div]
      rwa [hfun] at h
    calc ∑' m : ℕ, ‖digTermC z (m + N)‖
        ≤ ∑' m : ℕ, ‖z‖ / (((m:ℝ) + N + 1)^2) := by
          apply Summable.tsum_le_tsum _ hs1 hs2
          intro m
          have h := norm_digTermC_le_sq hzre (m + N)
          have hcast : (((m + N : ℕ):ℝ) + 1) = (m:ℝ) + N + 1 := by push_cast; ring
          rwa [hcast] at h
      _ = ‖z‖ * ∑' m : ℕ, (1:ℝ) / (((m:ℝ) + N + 1)^2) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro m
          rw [mul_one_div]
      _ ≤ ‖z‖ * (1 / (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_left (tsum_one_div_sq_tail_le hNpos) (norm_nonneg z)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by exact_mod_cast hNpos : (0:ℝ) < (N:ℝ))]
          exact hNgt.le
  have hL : (0:ℝ) < Real.log (2 + ‖w‖) := by
    apply Real.log_pos
    have h0 : (0:ℝ) ≤ ‖w‖ := norm_nonneg w
    linarith
  rw [hdig]
  show ‖-Real.eulerMascheroniConstant + ∑' m : ℕ, digTermC z m‖ ≤ 10 * Real.log (2 + ‖w‖)
  calc ‖-Real.eulerMascheroniConstant + ∑' m : ℕ, digTermC z m‖
      ≤ ‖(-Real.eulerMascheroniConstant : ℂ)‖ + ‖∑' m : ℕ, digTermC z m‖ :=
        norm_add_le _ _
    _ ≤ 2/3 + ∑' m : ℕ, ‖digTermC z m‖ := add_le_add hγ hnorm_tsum
    _ = 2/3 + (∑ m ∈ Finset.range N, ‖digTermC z m‖ +
          ∑' m : ℕ, ‖digTermC z (m + N)‖) := by rw [hsplit]
    _ ≤ 2/3 + (2 * (1 + Real.log (2 + ‖w‖)) + 1) := by
        linarith [add_le_add hhead htail]
    _ ≤ 10 * Real.log (2 + ‖w‖) := by
        have hL2 : Real.log 2 ≤ Real.log (2 + ‖w‖) := by
          apply Real.log_le_log (by norm_num) _
          have h0 : (0:ℝ) ≤ ‖w‖ := norm_nonneg w
          linarith
        linarith [Real.log_two_gt_d9, hL2, hL]

end ExplicitFormulaCore

