import ExplicitFormulaCore.Residue
import ExplicitFormulaCore.LogDeriv
import ExplicitFormulaCore.ZeroCounting
import ExplicitFormulaCore.ZetaZeroCounting
import ExplicitFormulaCore.Digamma

/-!
# Explicit-formula core — the left-half-plane log-derivative bound (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (LHP). Status: see `research/E-TRACE-LHP.md`.

**Verdict (proved in Lean below, and by the numerics in the trace): the
target def `logDerivLeftHalfPlaneBound χ` as stated in `Residue.lean`
is FALSE.** Its vertical clause asks for a bound
`‖(L'/L)(-(M+1/2)+it)‖ ≤ C·(log (N(|t|+2)))²` with `C` independent of
`M`, but the functional equation gives
`(L'/L)(-(M+1/2)+it) = -(L'/L)(1+(M+1/2)-it) - log N - [(γ'/γ)(s)+(γ'/γ)(1-s)]`
and the gamma-factor sum is `ψ(s) + O(1) ~ log(M+|t|)` (digamma
reflection + Stirling); at `t = 0`, `(ζ'/ζ)(-(M+1/2)) ~ -log M`
(`1.74, 2.99, -0.74, 1.62, -2.13, -3.66, -5.04` for
`M = 0, 1, 2, 5, 10, 50, 200`, mpmath), so no `M`-independent bound
exists. The obstruction is real analysis, not a formalization gap:
the `O(M)`-many recurrence steps in the naive "shift the digamma
bound" route are the symptom; the reflection identity is the cure,
and it still leaves a `log M`.

What IS proved here (all exit 0, standard axioms only):

* `digamma_reflection` — `ψ(1-z) - ψ(z) = π·cot(πz)`, by logarithmic
  differentiation of Euler's reflection formula.
* `norm_cot_pi_eq_one` — `‖cot(πz)‖ = 1` on the half-integer lines
  (where `sin²(π·Re z) = 1/2`), so the reflection term is `O(1)`.
* `logDerivLeftHalfPlaneVerticalBound` (corrected def) — the vertical
  clause with `M` inside the logarithm,
  `‖(L'/L)(-(M+1/2)+it)‖ ≤ C·(log (N(M+|t|+2)))²`, plus
  nonvanishing of `L` on the lines — proved for primitive `χ ≠ 1`
  (`logDerivLeftHalfPlaneVerticalBound_of_primitive`), via the
  functional equation + the digamma bound + the Dirichlet-series
  bound for `(L'/L)` at `Re s ≥ 3/2`. No GRH anywhere.
* `zeroAvoidingSequence` — a sequence `Tₙ → ∞`, `Tₙ ≥ n`, avoiding
  every zero ordinate, for every `χ` (discreteness of zeros).
* `logDerivLeftHalfPlaneBoundCorrected_of_horizontal` — the corrected
  def `logDerivLeftHalfPlaneBoundCorrected` (vertical clause with `M`
  in the log, (ii) and (iii) exactly as in `Residue.lean`) follows
  from the proved vertical bound + the single remaining analytic
  input `logDerivHorizontalBound` (the horizontal bound on the
  `Tₙ`-segments, which needs the partial-fraction/Hadamard
  machinery: a `Tₙ` avoiding ordinates *quantitatively*).

The `Residue.lean` assembly consumes the *uncorrected* def, so it
cannot be applied as written; the trace spells out the exact rework
(the far-left majorant needs the `1/M` from `‖s‖‖s+1‖ ≥ (M+1/2)²`,
and the horizontal clause needs its `Tₙ` from `logDerivHorizontalBound`).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Filter Topology

/-! ## Stage 1: digamma reflection + trig norms on the half-integer lines -/

/-- Digamma reflection, in the form `ψ(z) - ψ(1-z) = -π·cot(πz)`, by
logarithmic differentiation of `Γ(z)Γ(1-z) = π/sin(πz)`. -/
lemma digamma_sub_digamma_one_sub {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (hz1 : ∀ m : ℕ, (1 - z) ≠ -(m : ℂ))
    (hsin : Complex.sin (Real.pi * z) ≠ 0) :
    Complex.digamma z - Complex.digamma (1 - z)
      = -(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
  have hGz : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz
  have hG1 : DifferentiableAt ℂ Complex.Gamma (1 - z) := Complex.differentiableAt_Gamma _ hz1
  have hΓz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hΓ1 : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero hz1
  have hF : HasDerivAt (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w))
      (deriv Complex.Gamma z * Complex.Gamma (1 - z)
        - Complex.Gamma z * deriv Complex.Gamma (1 - z)) z := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.Gamma (1 - w))
        (deriv Complex.Gamma (1 - z) * (-1)) z :=
      (hG1.hasDerivAt).comp z ((hasDerivAt_id z).const_sub (1 : ℂ))
    have hF0 := (hGz.hasDerivAt).mul h1
    refine hF0.congr_deriv ?_
    ring
  have hsin' : HasDerivAt (fun w : ℂ => Complex.sin (Real.pi * w))
      (Complex.cos (Real.pi * z) * (Real.pi : ℂ)) z := by
    have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      have h := (hasDerivAt_id z).const_mul (Real.pi : ℂ)
      simpa using h
    have h := (Complex.hasDerivAt_sin (Real.pi * z)).comp z hlin
    exact h
  have hG : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) / Complex.sin (Real.pi * w))
      (-(Real.pi : ℂ) ^ 2 * Complex.cos (Real.pi * z)
        / Complex.sin (Real.pi * z) ^ 2) z := by
    have h := (hasDerivAt_const z (Real.pi : ℂ)).div hsin' hsin
    refine h.congr_deriv ?_
    field_simp
    ring
  have hEq : (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w))
      = (fun w : ℂ => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) :=
    funext fun w => Complex.Gamma_mul_Gamma_one_sub w
  have hderiv : deriv (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w)) z
      = deriv (fun w : ℂ => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) z := by
    rw [hEq]
  rw [hF.deriv, hG.deriv] at hderiv
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfrac : deriv Complex.Gamma z / Complex.Gamma z
        - deriv Complex.Gamma (1 - z) / Complex.Gamma (1 - z)
      = (deriv Complex.Gamma z * Complex.Gamma (1 - z)
          - Complex.Gamma z * deriv Complex.Gamma (1 - z))
        / (Complex.Gamma z * Complex.Gamma (1 - z)) := by
    field_simp
  simp only [Complex.digamma_def, logDeriv_apply]
  rw [hfrac, Complex.Gamma_mul_Gamma_one_sub, hderiv]
  field_simp

/-- Digamma reflection: `ψ(1-z) - ψ(z) = π·cot(πz)`. -/
lemma digamma_reflection {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) (hz1 : ∀ m : ℕ, (1 - z) ≠ -(m : ℂ))
    (hsin : Complex.sin (Real.pi * z) ≠ 0) :
    Complex.digamma (1 - z) - Complex.digamma z
      = (Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
  have h := digamma_sub_digamma_one_sub hz hz1 hsin
  linear_combination -h

/-- `‖sin(πz)‖²` when `sin²(π·Re z) = 1/2`: both the `sin²` and `cos²`
pieces contribute `1/2`, so the norm squared is `1/2 + sinh²(π·Im z)`. -/
lemma norm_sin_pi_sq {z : ℂ} (h : Real.sin (Real.pi * z.re) ^ 2 = 1 / 2) :
    ‖Complex.sin (Real.pi * z)‖ ^ 2 = 1 / 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hre : (Real.pi * z).re = Real.pi * z.re := by simp
  have him : (Real.pi * z).im = Real.pi * z.im := by simp
  have hsinre : (Complex.sin (Real.pi * z)).re
      = Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im) := by
    rw [Complex.sin_eq, hre, him]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero]
  have hsinim : (Complex.sin (Real.pi * z)).im
      = Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im) := by
    rw [Complex.sin_eq, hre, him]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero, zero_add]
  have hcos : Real.cos (Real.pi * z.re) ^ 2 = 1 / 2 := by
    have h1 := Real.sin_sq (Real.pi * z.re)
    linarith [h]
  have hcosh := Real.cosh_sq (Real.pi * z.im)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsinre, hsinim]
  have e1 : (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        * (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
      = (1 / 2) * (Real.sinh (Real.pi * z.im) ^ 2 + 1) := by
    have e : (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
          * (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        = (Real.sin (Real.pi * z.re)) ^ 2 * (Real.cosh (Real.pi * z.im)) ^ 2 := by ring
    rw [e, h, hcosh]
  have e2 : (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
        * (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
      = (1 / 2) * Real.sinh (Real.pi * z.im) ^ 2 := by
    have e : (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
          * (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
        = (Real.cos (Real.pi * z.re)) ^ 2 * (Real.sinh (Real.pi * z.im)) ^ 2 := by ring
    rw [e, hcos]
  rw [e1, e2]; ring

/-- `‖cos(πz)‖²`, same computation as for `sin`. -/
lemma norm_cos_pi_sq {z : ℂ} (h : Real.sin (Real.pi * z.re) ^ 2 = 1 / 2) :
    ‖Complex.cos (Real.pi * z)‖ ^ 2 = 1 / 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hre : (Real.pi * z).re = Real.pi * z.re := by simp
  have him : (Real.pi * z).im = Real.pi * z.im := by simp
  have hcosre : (Complex.cos (Real.pi * z)).re
      = Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im) := by
    rw [Complex.cos_eq, hre, him]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero]
  have hcosim : (Complex.cos (Real.pi * z)).im
      = -(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)) := by
    rw [Complex.cos_eq, hre, him]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      zero_mul, mul_one, sub_zero, add_zero, zero_sub]
  have hcos : Real.cos (Real.pi * z.re) ^ 2 = 1 / 2 := by
    have h1 := Real.sin_sq (Real.pi * z.re)
    linarith [h]
  have hcosh := Real.cosh_sq (Real.pi * z.im)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcosre, hcosim]
  have e1 : (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        * (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
      = (1 / 2) * (Real.sinh (Real.pi * z.im) ^ 2 + 1) := by
    have e : (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
          * (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        = (Real.cos (Real.pi * z.re)) ^ 2 * (Real.cosh (Real.pi * z.im)) ^ 2 := by ring
    rw [e, hcos, hcosh]
  have e2 : (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
        * (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
      = (1 / 2) * Real.sinh (Real.pi * z.im) ^ 2 := by
    have e : (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
          * (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
        = (Real.sin (Real.pi * z.re)) ^ 2 * (Real.sinh (Real.pi * z.im)) ^ 2 := by ring
    rw [e, h]
  rw [e1, e2]; ring

/-- On the half-integer lines `‖cot(πz)‖ = 1` exactly: `‖sin‖` and
`‖cos‖` have the same squared norm. -/
lemma norm_cot_pi_eq_one {z : ℂ} (h : Real.sin (Real.pi * z.re) ^ 2 = 1 / 2) :
    ‖Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖ = 1 := by
  have hs := norm_sin_pi_sq h
  have hc := norm_cos_pi_sq h
  have hpos : (0 : ℝ) < ‖Complex.sin (Real.pi * z)‖ := by
    have h1 : (0 : ℝ) < ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
      rw [hs]
      have h2 : (0 : ℝ) ≤ Real.sinh (Real.pi * z.im) ^ 2 := sq_nonneg _
      linarith
    have hne : ‖Complex.sin (Real.pi * z)‖ ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  rw [norm_div, div_eq_one_iff_eq (ne_of_gt hpos)]
  have hsq : ‖Complex.cos (Real.pi * z)‖ ^ 2 = ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
    rw [hc, hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hc0 : (0:ℝ) ≤ ‖Complex.cos (Real.pi * z)‖ := norm_nonneg _
    linarith [h, hc0, hpos]

/-- `sin²(π·Re z) = 1/2` whenever `cos(2π·Re z) = 0`. -/
lemma sin_sq_pi_of_cos_two_mul_re_eq_zero {z : ℂ}
    (h : Real.cos (2 * Real.pi * z.re) = 0) :
    Real.sin (Real.pi * z.re) ^ 2 = 1 / 2 := by
  rw [Real.sin_sq_eq_half_sub,
    show (2 : ℝ) * (Real.pi * z.re) = 2 * Real.pi * z.re from by ring, h]
  norm_num

/-- The `cos(2π·Re z) = 0` fact at `z = u/2`, `u = -(M+1/2)+it`:
`2π·Re z = -π(M+1/2)`. -/
lemma cos_two_pi_re_div_two_of_line {M : ℕ} {t : ℝ} :
    Real.cos (2 * Real.pi * (((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2).re)) = 0 := by
  have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2).re = -(M + 1 / 2 : ℝ) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero]
  rw [hre]
  have e : (2 : ℝ) * Real.pi * (-(M + 1 / 2 : ℝ) / 2)
      = -((M : ℝ) * Real.pi + Real.pi / 2) := by
    ring
  rw [e, Real.cos_neg, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- The `cos(2π·Re z) = 0` fact at `z = (u+1)/2`, `u = -(M+1/2)+it`:
`2π·Re z = -πM + π/2`. -/
lemma cos_two_pi_re_add_one_div_two_of_line {M : ℕ} {t : ℝ} :
    Real.cos (2 * Real.pi * (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2).re) = 0 := by
  have hre : (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2).re = -(M : ℝ) / 2 + 1 / 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero, Complex.one_re]
    ring
  rw [hre]
  have e : (2 : ℝ) * Real.pi * (-(M : ℝ) / 2 + 1 / 4)
      = Real.pi / 2 - (M : ℝ) * Real.pi := by
    ring
  rw [e, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp

/-! ## Stage B: gamma-factor log-derivative off the positive half-line -/

/-- `Gammaℝ w ≠ 0` whenever `w/2` avoids the non-positive integers. -/
lemma Gammaℝ_ne_zero_of_ne {w : ℂ} (hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ)) :
    Complex.Gammaℝ w ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.Gammaℝ_def]
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
    (Complex.Gamma_ne_zero hne)

/-- The log-derivative of `Gammaℝ` as a `HasDerivAt` statement, with the
positivity hypothesis `0 < w.re` of `hasDerivAt_Gammaℝ` replaced by the
pole-avoidance hypothesis `∀ m, w/2 ≠ -m`. Same proof, with
`differentiableAt_Gamma` / `Gamma_ne_zero` used directly. -/
lemma hasDerivAt_Gammaℝ_of_ne {w : ℂ} (hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ)) :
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
    Complex.differentiableAt_Gamma _ hne
  have hhalf : HasDerivAt (fun u : ℂ => u / 2) ((1 : ℂ) / 2) w :=
    (hasDerivAt_id w).div_const (2 : ℂ)
  have hcomp := hG.hasDerivAt.comp w hhalf
  have hneG : Complex.Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero hne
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

/-- Log-derivative of `Gammaℝ`, pole-avoidance version. -/
lemma Gammaℝ_logDeriv_eq_of_ne {w : ℂ} (hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ)) :
    deriv Complex.Gammaℝ w / Complex.Gammaℝ w
      = -(Real.log Real.pi) / 2 + Complex.digamma (w / 2) / 2 := by
  have hneG : Complex.Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_ne hne
  rw [(hasDerivAt_Gammaℝ_of_ne hne).deriv, mul_div_cancel_left₀ _ hneG]

omit [NeZero N] in
/-- Log-derivative of the gamma factor, even case, pole-avoidance version. -/
lemma gammaFactor_logDeriv_eq_of_even_of_ne {χ : DirichletCharacter ℂ N}
    (hχe : χ.Even) {s : ℂ} (hne : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s
      = -(Real.log Real.pi) / 2 + Complex.digamma (s / 2) / 2 := by
  have hγfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
    funext u
    exact hχe.gammaFactor_def u
  rw [hγfun]
  exact Gammaℝ_logDeriv_eq_of_ne hne

omit [NeZero N] in
/-- Log-derivative of the gamma factor, odd case, pole-avoidance version. -/
lemma gammaFactor_logDeriv_eq_of_odd_of_ne {χ : DirichletCharacter ℂ N}
    (hχo : χ.Odd) {s : ℂ} (hne : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ)) :
    deriv (DirichletCharacter.gammaFactor χ) s / DirichletCharacter.gammaFactor χ s
      = -(Real.log Real.pi) / 2 + Complex.digamma ((s + 1) / 2) / 2 := by
  have hγfun : DirichletCharacter.gammaFactor χ
      = Complex.Gammaℝ ∘ (fun u => u + 1) := by
    funext u
    exact hχo.gammaFactor_def u
  have hderiv : deriv (DirichletCharacter.gammaFactor χ) s
      = deriv Complex.Gammaℝ (s + 1) := by
    rw [hγfun]
    have hd : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) :=
      (hasDerivAt_Gammaℝ_of_ne hne).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => u + 1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).differentiableAt
    have h1 : deriv (fun u : ℂ => u + 1) s = 1 := by simp
    rw [deriv_comp s hd hd2, h1, mul_one]
  have hγs : DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + 1) :=
    hχo.gammaFactor_def s
  rw [hderiv, hγs]
  exact Gammaℝ_logDeriv_eq_of_ne hne

omit [NeZero N] in
/-- The gamma factor is differentiable at `s` whenever both `s/2` and
`(s+1)/2` avoid the non-positive integers (one of the two is what the
even/odd case needs). -/
lemma differentiableAt_gammaFactor_of_ne {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hne : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) (hne1 : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with hχe | hχo
  · have hγfun : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      funext u
      exact hχe.gammaFactor_def u
    rw [hγfun]
    exact (hasDerivAt_Gammaℝ_of_ne hne).differentiableAt
  · have hγfun : DirichletCharacter.gammaFactor χ
        = Complex.Gammaℝ ∘ (fun u => u + 1) := by
      funext u
      exact hχo.gammaFactor_def u
    rw [hγfun]
    exact ((hasDerivAt_Gammaℝ_of_ne hne1).comp s
      ((hasDerivAt_id s).add_const (1 : ℂ))).differentiableAt

/-- Transfer `(L'/L) = (ξ'/ξ) - (γ'/γ)` wherever `L` and the gamma factor
are differentiable and nonzero and `s ≠ 0`: the completed function equals
`L·γ` in a neighbourhood (continuity of `γ` + `γ(s) ≠ 0` + `s ≠ 0`), so
its derivative is the product-rule derivative. This is the
`Re s ≥ 1/2` transfer `logDeriv_LFunction_eq_logDeriv_completed_sub_gamma`
with the positivity hypothesis replaced by explicit nonvanishing. -/
theorem logDeriv_transfer {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hLdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s)
    (hγdiff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s)
    (hsne : s ≠ 0) (hγne : DirichletCharacter.gammaFactor χ s ≠ 0)
    (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s
        - deriv (DirichletCharacter.gammaFactor χ) s
          / DirichletCharacter.gammaFactor χ s := by
  have hγcont : ContinuousAt (DirichletCharacter.gammaFactor χ) s :=
    hγdiff.continuousAt
  have hγev : ∀ᶠ z in 𝓝 s, DirichletCharacter.gammaFactor χ z ≠ 0 :=
    hγcont.eventually_ne hγne
  have hzne : ∀ᶠ z in 𝓝 s, z ≠ 0 := continuousAt_id.eventually_ne hsne
  have hξ : DirichletCharacter.completedLFunction χ s
      = DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s :=
    completedLFunction_eq_mul_gammaFactor χ (Or.inl hsne) hγne
  have hderivξ : deriv (DirichletCharacter.completedLFunction χ) s
      = deriv (DirichletCharacter.LFunction χ) s * DirichletCharacter.gammaFactor χ s
        + DirichletCharacter.LFunction χ s
          * deriv (DirichletCharacter.gammaFactor χ) s := by
    have heq : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
        (fun z => DirichletCharacter.LFunction χ z
          * DirichletCharacter.gammaFactor χ z) := by
      filter_upwards [hγev, hzne] with z hγz hz
      exact completedLFunction_eq_mul_gammaFactor χ (Or.inl hz) hγz
    rw [heq.deriv_eq]
    exact deriv_mul hLdiff hγdiff
  rw [hderivξ, hξ]
  field_simp
  ring

/-- `u/2` on the half-integer line `u = -(M+1/2)+it` has real part
`-(M+1/2)/2`, at distance `≥ 1/4` from every integer, so it is never a
non-positive integer. -/
lemma line_div_two_ne_neg_nat {M : ℕ} {t : ℝ} (m : ℕ) :
    ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2) ≠ -(m : ℂ) := by
  intro h
  have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2).re = -(M + 1 / 2 : ℝ) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero]
  have h2 := congrArg Complex.re h
  rw [hre] at h2
  have h3 : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
  rw [h3] at h2
  have h4 : (2 : ℝ) * (M : ℝ) + 1 = 4 * (m : ℝ) := by linarith [h2]
  have h5 : 2 * M + 1 = 4 * m := by exact_mod_cast h4
  omega

/-- `(u+1)/2` on the half-integer line has real part `-M/2+1/4`, at
distance `≥ 1/4` from every integer, so it is never a non-positive
integer. -/
lemma line_add_one_div_two_ne_neg_nat {M : ℕ} {t : ℝ} (m : ℕ) :
    (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2) ≠ -(m : ℂ) := by
  intro h
  have hre : (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2).re
      = -(M : ℝ) / 2 + 1 / 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.neg_re, mul_zero, zero_mul, sub_zero,
      add_zero, Complex.one_re]
    ring
  have h2 := congrArg Complex.re h
  rw [hre] at h2
  have h3 : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
  rw [h3] at h2
  have h4 : (2 : ℝ) * (M : ℝ) = 4 * (m : ℝ) + 1 := by linarith [h2]
  have h5 : 2 * M = 4 * m + 1 := by exact_mod_cast h4
  omega

/-- The gamma factor does not vanish on the half-integer lines
`Re s = -(M+1/2)`: both `s/2` and `(s+1)/2` avoid the poles of `Γ`. -/
lemma gammaFactor_ne_zero_of_line {χ : DirichletCharacter ℂ N} {M : ℕ} {t : ℝ} :
    DirichletCharacter.gammaFactor χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0 := by
  rcases χ.even_or_odd with hχe | hχo
  · rw [hχe.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_ne (line_div_two_ne_neg_nat (M := M) (t := t))
  · rw [hχo.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_ne (line_add_one_div_two_ne_neg_nat (M := M) (t := t))

/-! ## Stage C: functional-equation log-derivative + Dirichlet-series bound -/

/-- The root number of a primitive nontrivial character is nonzero: apply
the functional equation twice (at `s = -1` and `s = 2`) and cancel
`ξ_χ(2) ≠ 0`; the two conductor powers multiply to `N^0 = 1`, leaving
`W(χ)·W(χ⁻¹) = 1`. -/
lemma rootNumber_ne_zero_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) :
    DirichletCharacter.rootNumber χ ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hχinv : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact (DirichletCharacter.isPrimitive_def _).mp hχ
  have h2 : DirichletCharacter.completedLFunction χ 2 ≠ 0 :=
    completedLFunction_two_ne_zero χ hχ1
  have hFE1 := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num] at hFE1
  have hFE2 := hχinv.completedLFunction_one_sub (2 : ℂ)
  rw [show (1 : ℂ) - (2 : ℂ) = -1 by norm_num, inv_inv] at hFE2
  have hpow : (N : ℂ) ^ ((-1 : ℂ) - 1 / 2) * (N : ℂ) ^ ((2 : ℂ) - 1 / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hN, show (-1 : ℂ) - 1 / 2 + ((2 : ℂ) - 1 / 2) = 0 by ring,
      Complex.cpow_zero]
  have h3 : DirichletCharacter.completedLFunction χ 2
      = (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹)
        * DirichletCharacter.completedLFunction χ 2 := by
    rw [hFE2] at hFE1
    linear_combination hFE1 + hpow * (DirichletCharacter.rootNumber χ
      * DirichletCharacter.rootNumber χ⁻¹ * DirichletCharacter.completedLFunction χ 2)
  have h4 : DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1 := by
    have h0 : (DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ - 1)
        * DirichletCharacter.completedLFunction χ 2 = 0 := by
      linear_combination -h3
    rcases mul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h h2
  intro hW
  rw [hW, zero_mul] at h4
  exact zero_ne_one h4

/-- The log-derivative form of the functional equation: differentiating
`ξ_χ(1-s) = N^(s-1/2)·W(χ)·ξ_{χ⁻¹}(s)` at `s = 1-u` and dividing by
`ξ_χ(u)` (nonzero by hypothesis) gives
`(ξ'/ξ)_χ(u) = -log N - (ξ'/ξ)_{χ⁻¹}(1-u)`. No nonvanishing of `L` is
needed here — only of `ξ` at the two points. -/
lemma completedLFunction_logDeriv_FE {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) {u : ℂ}
    (hξu : DirichletCharacter.completedLFunction χ u ≠ 0)
    (hξv : DirichletCharacter.completedLFunction χ⁻¹ (1 - u) ≠ 0) :
    deriv (DirichletCharacter.completedLFunction χ) u
        / DirichletCharacter.completedLFunction χ u
      = -↑(Real.log (N : ℝ))
        - deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u)
          / DirichletCharacter.completedLFunction χ⁻¹ (1 - u) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  have hlogN : Complex.log (N : ℂ) = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg N)]
  have hFEu : DirichletCharacter.completedLFunction χ u
      = (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
        * DirichletCharacter.completedLFunction χ⁻¹ (1 - u) := by
    have h := hχ.completedLFunction_one_sub (1 - u)
    rw [show (1 : ℂ) - (1 - u) = u by ring] at h
    exact h
  have hF : HasDerivAt (fun s : ℂ => DirichletCharacter.completedLFunction χ (1 - s))
      (-(deriv (DirichletCharacter.completedLFunction χ) u)) (1 - u) := by
    have hcomp := ((DirichletCharacter.differentiable_completedLFunction hχ1)
      (1 - (1 - u))).hasDerivAt.comp (1 - u)
      ((hasDerivAt_id (1 - u)).const_sub (1 : ℂ))
    refine hcomp.congr_deriv ?_
    rw [show (1 : ℂ) - (1 - u) = u by ring]
    ring
  have hpow : HasDerivAt (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2))
      ((N : ℂ) ^ ((1 - u) - 1 / 2) * ((Real.log (N : ℝ) : ℝ) : ℂ)) (1 - u) := by
    have hlin : HasDerivAt (fun s : ℂ => s - 1 / 2) (1 : ℂ) (1 - u) := by
      have h := (hasDerivAt_id (1 - u)).sub_const (1 / 2 : ℂ)
      simpa using h
    have h := hlin.const_cpow (Or.inl hN)
    refine h.congr_deriv ?_
    rw [hlogN]
    ring
  have hpowW : HasDerivAt (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2)
        * DirichletCharacter.rootNumber χ)
      (((N : ℂ) ^ ((1 - u) - 1 / 2) * ((Real.log (N : ℝ) : ℝ) : ℂ))
        * DirichletCharacter.rootNumber χ) (1 - u) :=
    hpow.mul_const _
  have hG : HasDerivAt (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2)
        * DirichletCharacter.rootNumber χ
        * DirichletCharacter.completedLFunction χ⁻¹ s)
      ((((N : ℂ) ^ ((1 - u) - 1 / 2) * ((Real.log (N : ℝ) : ℝ) : ℂ))
          * DirichletCharacter.rootNumber χ)
        * DirichletCharacter.completedLFunction χ⁻¹ (1 - u)
        + (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u)) (1 - u) :=
    hpowW.mul ((DirichletCharacter.differentiable_completedLFunction hχinv1)
      (1 - u)).hasDerivAt
  have hFG : (fun s : ℂ => DirichletCharacter.completedLFunction χ (1 - s))
      = (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ
        * DirichletCharacter.completedLFunction χ⁻¹ s) :=
    funext fun s => hχ.completedLFunction_one_sub s
  have hderiv : -(deriv (DirichletCharacter.completedLFunction χ) u)
      = (((N : ℂ) ^ ((1 - u) - 1 / 2) * ((Real.log (N : ℝ) : ℝ) : ℂ))
          * DirichletCharacter.rootNumber χ)
        * DirichletCharacter.completedLFunction χ⁻¹ (1 - u)
        + (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u) := by
    have h := congrArg (fun f : ℂ → ℂ => deriv f (1 - u)) hFG
    rw [hF.deriv, hG.deriv] at h
    exact h
  have key : -(deriv (DirichletCharacter.completedLFunction χ) u)
      = ((Real.log (N : ℝ) : ℝ) : ℂ) * DirichletCharacter.completedLFunction χ u
        + (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u) := by
    linear_combination hderiv - ((Real.log (N : ℝ) : ℝ) : ℂ) * hFEu
  have hderiv2 : deriv (DirichletCharacter.completedLFunction χ) u
      = -(((Real.log (N : ℝ) : ℝ) : ℂ) * DirichletCharacter.completedLFunction χ u
        + (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u)) := by
    linear_combination -key
  have e2 : (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
      = DirichletCharacter.completedLFunction χ u
        / DirichletCharacter.completedLFunction χ⁻¹ (1 - u) := by
    rw [hFEu, mul_div_cancel_right₀ _ hξv]
  have hA : deriv (DirichletCharacter.completedLFunction χ) u
        / DirichletCharacter.completedLFunction χ u
      = -(((Real.log (N : ℝ) : ℝ) : ℂ)
        + (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - u)
          / DirichletCharacter.completedLFunction χ u) := by
    rw [hderiv2, neg_div, add_div, mul_div_cancel_right₀ _ hξu]
  rw [hA, e2]
  field_simp
  ring

/-- The Dirichlet series dominating the `(L'/L)` bound at `Re ≥ 3/2` is
summable: `Λ(n) ≤ log n ≤ 4·n^{1/4}`, so `Λ(n)/n^{3/2} ≤ 4/n^{5/4}`. -/
lemma summable_vonMangoldt_div_rpow :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
      / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hsum : Summable (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ ((5 : ℝ) / 4)) := by
    have h := (Real.summable_one_div_nat_rpow (p := (5 : ℝ) / 4)).mpr (by norm_num)
    have h2 := h.mul_left (4 : ℝ)
    refine h2.congr (fun n => ?_)
    exact mul_one_div _ _
  apply Summable.of_norm_bounded hsum
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    have e1 : (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
    have e2 : (0 : ℝ) ^ ((5 : ℝ) / 4) = 0 := Real.zero_rpow (by norm_num)
    simp [e1, e2]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 := Real.log_le_sub_one_of_pos
              (Real.rpow_pos_of_pos hnpos ((1 : ℝ) / 4))
            rw [Real.log_rpow hnpos] at h1
            linarith [h1, Real.rpow_nonneg hnpos.le ((1 : ℝ) / 4)]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ)
        / (n : ℝ) ^ ((3 : ℝ) / 2))]
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _) (Real.rpow_pos_of_pos hnpos _)]
    calc (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 4)
        ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) ^ ((5 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg hnpos.le _)
      _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hnpos]
          norm_num

/-- The `(L'/L)` bound at `Re v ≥ 3/2`, via the twisted von Mangoldt
Dirichlet series: `‖(L'/L)(v)‖ ≤ ∑' n, Λ(n)/n^{3/2}`. The right-hand side
is a fixed finite constant (by `summable_vonMangoldt_div_rpow`); no
numerical evaluation is needed. -/
lemma logDeriv_bound_of_three_halves_le_re {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {v : ℂ} (hv : (3 : ℝ) / 2 ≤ v.re) :
    ‖deriv (DirichletCharacter.LFunction χ) v / DirichletCharacter.LFunction χ v‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hv1 : (1 : ℝ) < v.re := by linarith
  have hneg := neg_logDeriv_LFunction_eq χ hv1
  have h1 : deriv (DirichletCharacter.LFunction χ) v / DirichletCharacter.LFunction χ v
      = -LSeries ((fun n : ℕ => (χ n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v := by
    rw [neg_div] at hneg
    rw [← hneg, neg_neg]
  rw [h1, norm_neg]
  show ‖∑' n, LSeries.term ((fun n : ℕ => (χ n : ℂ))
      * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖
    ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hterm : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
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
      have hχn : ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
          ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ‖(χ n : ℂ)‖ * (ArithmeticFunction.vonMangoldt n : ℝ)
            ≤ 1 * (ArithmeticFunction.vonMangoldt n : ℝ) :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ n)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = (ArithmeticFunction.vonMangoldt n : ℝ) := one_mul _
      calc ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ v.re
          ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ v.re :=
            div_le_div_of_nonneg_right hχn (Real.rpow_nonneg hnpos.le _)
        _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
            apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_pos_of_pos hnpos _)
            exact Real.rpow_le_rpow_of_exponent_le hn1 hv
  have hsumterm0 : Summable (fun n : ℕ => LSeries.term ((fun n : ℕ => (χ n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n) :=
    Summable.of_norm_bounded summable_vonMangoldt_div_rpow hterm
  have hsumterm : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖) := hsumterm0.norm
  refine le_trans (norm_tsum_le_tsum_norm hsumterm) ?_
  exact Summable.tsum_le_tsum hterm hsumterm summable_vonMangoldt_div_rpow

/-- `4 ≤ N·(M+|t|+2)` for `N ≥ 2` (used to show the corrected log is `≥ 1`). -/
lemma four_le_N_mul_M_add_two (hN2 : 2 ≤ N) {M : ℕ} {t : ℝ} :
    (4 : ℝ) ≤ (N : ℝ) * ((M : ℝ) + |t| + 2) := by
  calc (4 : ℝ) = 2 * 2 := by norm_num
    _ ≤ (N : ℝ) * ((M : ℝ) + |t| + 2) :=
        mul_le_mul (by exact_mod_cast hN2) (by
          have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
          linarith) (by norm_num) (by positivity)

/-- The corrected log is `≥ 1`. -/
lemma one_le_log_N_M_add_two (hN2 : 2 ≤ N) {M : ℕ} {t : ℝ} :
    (1 : ℝ) ≤ Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) := by
  have hlog4 := Real.log_le_log (show (0 : ℝ) < 4 by norm_num)
    (four_le_N_mul_M_add_two hN2 (M := M) (t := t))
  have h1 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.log_two_gt_d9
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- `log π` is absorbed by the corrected log. -/
lemma log_pi_le_log_N_M_add_two (hN2 : 2 ≤ N) {M : ℕ} {t : ℝ} :
    Real.log Real.pi ≤ Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) := by
  apply Real.log_le_log Real.pi_pos
  calc Real.pi ≤ 4 := Real.pi_lt_four.le
    _ ≤ (N : ℝ) * ((M : ℝ) + |t| + 2) := four_le_N_mul_M_add_two hN2

/-- `log N` is absorbed by the corrected log. -/
lemma log_N_le_log_N_M_add_two (hN2 : 2 ≤ N) {M : ℕ} {t : ℝ} :
    Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) := by
  apply Real.log_le_log
    (show (0 : ℝ) < (N : ℝ) by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  calc (N : ℝ) = (N : ℝ) * 1 := by ring
    _ ≤ (N : ℝ) * ((M : ℝ) + |t| + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A point with positive real part is never a non-positive integer. -/
lemma ne_neg_nat_of_pos_re {w : ℂ} (hw : (0 : ℝ) < w.re) (m : ℕ) :
    w ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  have h3 : (-(m : ℂ)).re = -((m : ℕ) : ℝ) := by simp
  rw [h3] at hre
  have hM : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
  linarith

/-- The gamma factor does not vanish at a point with positive real part. -/
lemma gammaFactor_ne_zero_of_pos_re {χ : DirichletCharacter ℂ N} {w : ℂ}
    (hw : (0 : ℝ) < w.re) : DirichletCharacter.gammaFactor χ w ≠ 0 := by
  rcases χ.even_or_odd with hχe | hχo
  · rw [hχe.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hw
  · rw [hχo.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by
      have hre : (w + 1).re = w.re + 1 := by simp
      linarith)

/-- `sin(π·u/2) ≠ 0` on the half-integer lines (the norm squared is
`1/2 + sinh² ≥ 1/2`). -/
lemma sin_pi_div_two_ne_zero_of_line {M : ℕ} {t : ℝ} :
    Complex.sin (Real.pi * ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2)) ≠ 0 := by
  intro h
  have hs := norm_sin_pi_sq (sin_sq_pi_of_cos_two_mul_re_eq_zero
    (cos_two_pi_re_div_two_of_line (M := M) (t := t)))
  rw [h, norm_zero] at hs
  have h2 : (0 : ℝ) ≤
      Real.sinh (Real.pi * ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2).im) ^ 2 :=
    sq_nonneg _
  have hs0 : (0 : ℝ) = 1 / 2 +
      Real.sinh (Real.pi * ((-(M + 1 / 2 : ℝ) + t * Complex.I) / 2).im) ^ 2 := by
    simpa using hs
  linarith

/-- `sin(π·(u+1)/2) ≠ 0` on the half-integer lines. -/
lemma sin_pi_add_one_div_two_ne_zero_of_line {M : ℕ} {t : ℝ} :
    Complex.sin (Real.pi * (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2)) ≠ 0 := by
  intro h
  have hs := norm_sin_pi_sq (sin_sq_pi_of_cos_two_mul_re_eq_zero
    (cos_two_pi_re_add_one_div_two_of_line (M := M) (t := t)))
  rw [h, norm_zero] at hs
  have h2 : (0 : ℝ) ≤
      Real.sinh (Real.pi * (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2).im) ^ 2 :=
    sq_nonneg _
  have hs0 : (0 : ℝ) = 1 / 2 +
      Real.sinh (Real.pi * (((-(M + 1 / 2 : ℝ) + t * Complex.I) + 1) / 2).im) ^ 2 := by
    simpa using hs
  linarith

/-- Nonvanishing of `L` on the half-integer lines, for primitive `χ ≠ 1`:
via the functional equation, `ξ_χ(u) = N^{1/2-u}·W(χ)·ξ_{χ⁻¹}(1-u)`
is nonzero (`L_{χ⁻¹}` and `γ_{χ⁻¹}` are nonzero at `Re ≥ 3/2`, `W ≠ 0`),
and `ξ_χ(u) = L_χ(u)·γ_χ(u)` with `γ_χ(u) ≠ 0`. -/
lemma LFunction_ne_zero_of_line {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) {M : ℕ} {t : ℝ} :
    DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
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
  have hLv : DirichletCharacter.LFunction χ⁻¹ v ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1)
      (by linarith)
  have hγv : DirichletCharacter.gammaFactor χ⁻¹ v ≠ 0 :=
    gammaFactor_ne_zero_of_pos_re (by linarith)
  have hξv : DirichletCharacter.completedLFunction χ⁻¹ v ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl hv0) hγv]
    exact mul_ne_zero hLv hγv
  have hFEu : DirichletCharacter.completedLFunction χ u
      = (N : ℂ) ^ ((1 - u) - 1 / 2) * DirichletCharacter.rootNumber χ
        * DirichletCharacter.completedLFunction χ⁻¹ v := by
    have h := hχ.completedLFunction_one_sub (1 - u)
    rw [show (1 : ℂ) - (1 - u) = u by ring] at h
    exact h
  have hξu : DirichletCharacter.completedLFunction χ u ≠ 0 := by
    rw [hFEu]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hN))
      (rootNumber_ne_zero_of_primitive hχ hχ1)) hξv
  have hγu : DirichletCharacter.gammaFactor χ u ≠ 0 := gammaFactor_ne_zero_of_line
  have hξu2 : DirichletCharacter.completedLFunction χ u
      = DirichletCharacter.LFunction χ u * DirichletCharacter.gammaFactor χ u :=
    completedLFunction_eq_mul_gammaFactor χ (Or.inl hu0) hγu
  intro hL
  rw [hL, zero_mul] at hξu2
  exact hξu hξu2

/-- The gamma factor depends on `χ` only through its parity, so it is
unchanged under `χ ↦ χ⁻¹`. -/
lemma gammaFactor_inv {χ : DirichletCharacter ℂ N} :
    DirichletCharacter.gammaFactor χ⁻¹ = DirichletCharacter.gammaFactor χ := by
  rcases χ.even_or_odd with hχe | hχo
  · have hχe' : χ (-1) = 1 := hχe
    have hχe_inv : χ⁻¹.Even := by
      have h1 : (χ⁻¹) (-1) = (χ (-1))⁻¹ := MulChar.inv_apply_eq_inv' χ (-1)
      show (χ⁻¹) (-1) = 1
      rw [h1, hχe']
      simp
    have h1 : DirichletCharacter.gammaFactor χ⁻¹ = Complex.Gammaℝ := by
      funext u; exact hχe_inv.gammaFactor_def u
    have h2 : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      funext u; exact hχe.gammaFactor_def u
    rw [h1, h2]
  · have hχo' : χ (-1) = -1 := hχo
    have hχo_inv : χ⁻¹.Odd := by
      have h1 : (χ⁻¹) (-1) = (χ (-1))⁻¹ := MulChar.inv_apply_eq_inv' χ (-1)
      show (χ⁻¹) (-1) = -1
      rw [h1, hχo']
      simp
    have h1 : DirichletCharacter.gammaFactor χ⁻¹
        = Complex.Gammaℝ ∘ (fun u => u + 1) := by
      funext u; exact hχo_inv.gammaFactor_def u
    have h2 : DirichletCharacter.gammaFactor χ
        = Complex.Gammaℝ ∘ (fun u => u + 1) := by
      funext u; exact hχo.gammaFactor_def u
    rw [h1, h2]

/-- The gamma-factor log-derivative on the half-integer line and on its
functional-equation mirror: both are `O(log (N(M+|t|+2)))`. The `u`-side
digamma needs reflection (`ψ(u/2)`, `ψ((u+1)/2)` have negative real
part; the reflection term is `π·cot = O(1)` by `norm_cot_pi_eq_one`);
the `v`-side digamma (`ψ(v/2)`, `ψ((v+1)/2)`) is directly in the
quarter-plane range of `digamma_norm_le_of_quarter_re`. -/
lemma gammaFactor_logDeriv_bound_of_line {χ : DirichletCharacter ℂ N}
    (hN2 : 2 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.gammaFactor χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
          / DirichletCharacter.gammaFactor χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ K * Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) ∧
      ‖deriv (DirichletCharacter.gammaFactor χ)
          (1 - (-(M + 1 / 2 : ℝ) + t * Complex.I))
          / DirichletCharacter.gammaFactor χ
            (1 - (-(M + 1 / 2 : ℝ) + t * Complex.I))‖
        ≤ K * Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) := by
  obtain ⟨Cq, hCq0, hCq⟩ := digamma_norm_le_of_quarter_re
  refine ⟨(1 + Cq + Real.pi) / 2, by linarith [hCq0, Real.pi_pos], fun M t => ?_⟩
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  set u : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hu
  set v : ℂ := 1 - u with hv
  set L : ℝ := Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) with hL
  have hL1 : (1 : ℝ) ≤ L := one_le_log_N_M_add_two hN2
  have hlogpi : Real.log Real.pi ≤ L := log_pi_le_log_N_M_add_two hN2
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
            _ ≤ 2 * ((M : ℝ) + |t| + 2) := by linarith
            _ ≤ (N : ℝ) * ((M : ℝ) + |t| + 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hN2) (by linarith)) hCq0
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
  · rcases χ.even_or_odd with hχe | hχo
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
  · rcases χ.even_or_odd with hχe | hχo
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

/-- The `(L'/L)` form of the functional equation, from
`completedLFunction_logDeriv_FE` and the transfer at `u` and at `1-u`:
`(L'/L)_χ(u) = -(L'/L)_{χ⁻¹}(1-u) - log N - (γ'/γ)_χ(u) - (γ'/γ)_{χ⁻¹}(1-u)`.
(Note `γ_{χ⁻¹} = γ_χ` as functions — same parity — but the statement
keeps `χ⁻¹` so the transfer applies directly.) -/
lemma logDeriv_FE {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) {u : ℂ}
    (hLu : DirichletCharacter.LFunction χ u ≠ 0)
    (hLv : DirichletCharacter.LFunction χ⁻¹ (1 - u) ≠ 0)
    (hγu : DirichletCharacter.gammaFactor χ u ≠ 0)
    (hγv : DirichletCharacter.gammaFactor χ⁻¹ (1 - u) ≠ 0)
    (hu0 : u ≠ 0) (hv0 : (1 - u) ≠ 0)
    (hγdiffu : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) u)
    (hγdiffv : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)) :
    deriv (DirichletCharacter.LFunction χ) u / DirichletCharacter.LFunction χ u
      = -(deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
          / DirichletCharacter.LFunction χ⁻¹ (1 - u))
        - ↑(Real.log (N : ℝ))
        - deriv (DirichletCharacter.gammaFactor χ) u
          / DirichletCharacter.gammaFactor χ u
        - deriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)
          / DirichletCharacter.gammaFactor χ⁻¹ (1 - u) := by
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  have hLdiffu : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) u :=
    (DirichletCharacter.differentiable_LFunction hχ1) u
  have hLdiffv : DifferentiableAt ℂ (DirichletCharacter.LFunction χ⁻¹) (1 - u) :=
    (DirichletCharacter.differentiable_LFunction hχinv1) (1 - u)
  have hξu : DirichletCharacter.completedLFunction χ u ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl hu0) hγu]
    exact mul_ne_zero hLu hγu
  have hξv : DirichletCharacter.completedLFunction χ⁻¹ (1 - u) ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl hv0) hγv]
    exact mul_ne_zero hLv hγv
  have hFE := completedLFunction_logDeriv_FE hχ hχ1 hξu hξv
  have hTu := logDeriv_transfer hLdiffu hγdiffu hu0 hγu hLu
  have hTv := logDeriv_transfer hLdiffv hγdiffv hv0 hγv hLv
  linear_combination hTu + hFE + hTv

/-- The corrected vertical bound: (i) with `M` inside the logarithm
(`‖(L'/L)(-(M+1/2)+it)‖ ≤ C·(log (N(M+|t|+2)))²`), (ii) nonvanishing
of `L` on the lines. The uncorrected version in `Residue.lean` (with
`log (N(|t|+2))`, `C` independent of `M`) is FALSE; this is the sharp
true form. -/
def logDerivLeftHalfPlaneVerticalBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2) ∧
    (∀ M : ℕ, ∀ t : ℝ,
      DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0)

/-- The corrected vertical bound, proved for primitive `χ ≠ 1`,
unconditionally (no GRH): functional equation (`logDeriv_FE`) +
Dirichlet-series bound at `Re ≥ 3/2` (`logDeriv_bound_of_three_halves_le_re`)
+ gamma-factor bound (`gammaFactor_logDeriv_bound_of_line`), absorbing
every `O(log)` term into the `log²` via `1 ≤ L ≤ L²`. -/
theorem logDerivLeftHalfPlaneVerticalBound_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) :
    logDerivLeftHalfPlaneVerticalBound χ := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ1 (Subsingleton.elim χ 1)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  set C3 : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ)
    / (n : ℝ) ^ ((3 : ℝ) / 2) with hC3
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    apply tsum_nonneg
    intro n
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨Kg, hKg0, hG⟩ := gammaFactor_logDeriv_bound_of_line (χ := χ) hN2
  refine ⟨C3 + 1 + 2 * Kg, by linarith [hC30, hKg0], ?_, ?_⟩
  · intro M t
    set u : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hu
    set v : ℂ := 1 - u with hv
    set L : ℝ := Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2)) with hL
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
    have hL1 : (1 : ℝ) ≤ L := one_le_log_N_M_add_two hN2
    have hlogN : Real.log (N : ℝ) ≤ L := log_N_le_log_N_M_add_two hN2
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
    have hLu : DirichletCharacter.LFunction χ u ≠ 0 :=
      LFunction_ne_zero_of_line hχ hχ1
    have hLv : DirichletCharacter.LFunction χ⁻¹ v ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1)
        (by linarith)
    have hγu : DirichletCharacter.gammaFactor χ u ≠ 0 := gammaFactor_ne_zero_of_line
    have hγv : DirichletCharacter.gammaFactor χ⁻¹ v ≠ 0 := by
      rw [gammaFactor_inv]
      exact gammaFactor_ne_zero_of_pos_re (by linarith)
    have hγdiffu : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) u :=
      differentiableAt_gammaFactor_of_ne
        (line_div_two_ne_neg_nat (M := M) (t := t))
        (line_add_one_div_two_ne_neg_nat (M := M) (t := t))
    have hγdiffv : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ⁻¹) v := by
      rw [gammaFactor_inv]
      exact differentiableAt_gammaFactor_of_ne
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : (v / 2).re = v.re / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
          rw [h1, hv_re]; linarith) m)
        (fun m => ne_neg_nat_of_pos_re (by
          have h1 : ((v + 1) / 2).re = (v.re + 1) / 2 := by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
            simp only [Complex.add_re, Complex.one_re]
          rw [h1, hv_re]; linarith) m)
    have hFE := logDeriv_FE hχ hχ1 hLu hLv hγu hγv hu0 hv0 hγdiffu hγdiffv
    have hBv : ‖deriv (DirichletCharacter.LFunction χ⁻¹) v
          / DirichletCharacter.LFunction χ⁻¹ v‖ ≤ C3 :=
      logDeriv_bound_of_three_halves_le_re hχinv1 (by linarith)
    have hGu' : ‖deriv (DirichletCharacter.gammaFactor χ) u
          / DirichletCharacter.gammaFactor χ u‖ ≤ Kg * L := (hG M t).1
    have hGv' : ‖deriv (DirichletCharacter.gammaFactor χ) v
          / DirichletCharacter.gammaFactor χ v‖ ≤ Kg * L := (hG M t).2
    have hGvχ : ‖deriv (DirichletCharacter.gammaFactor χ⁻¹) v
          / DirichletCharacter.gammaFactor χ⁻¹ v‖ ≤ Kg * L := by
      rw [gammaFactor_inv]
      exact hGv'
    have hnorm : ‖deriv (DirichletCharacter.LFunction χ) u
          / DirichletCharacter.LFunction χ u‖
        ≤ C3 + L + 2 * Kg * L := by
      rw [hFE]
      calc ‖-(deriv (DirichletCharacter.LFunction χ⁻¹) v
              / DirichletCharacter.LFunction χ⁻¹ v)
            - ↑(Real.log (N : ℝ))
            - deriv (DirichletCharacter.gammaFactor χ) u
              / DirichletCharacter.gammaFactor χ u
            - deriv (DirichletCharacter.gammaFactor χ⁻¹) v
              / DirichletCharacter.gammaFactor χ⁻¹ v‖
          ≤ ‖deriv (DirichletCharacter.LFunction χ⁻¹) v
              / DirichletCharacter.LFunction χ⁻¹ v‖
            + ‖(↑(Real.log (N : ℝ)) : ℂ)‖
            + ‖deriv (DirichletCharacter.gammaFactor χ) u
              / DirichletCharacter.gammaFactor χ u‖
            + ‖deriv (DirichletCharacter.gammaFactor χ⁻¹) v
              / DirichletCharacter.gammaFactor χ⁻¹ v‖ := by
            have e1 := norm_sub_le
              (-(deriv (DirichletCharacter.LFunction χ⁻¹) v
                  / DirichletCharacter.LFunction χ⁻¹ v)
                - ↑(Real.log (N : ℝ))
                - deriv (DirichletCharacter.gammaFactor χ) u
                  / DirichletCharacter.gammaFactor χ u)
              (deriv (DirichletCharacter.gammaFactor χ⁻¹) v
                / DirichletCharacter.gammaFactor χ⁻¹ v)
            have e2 := norm_sub_le
              (-(deriv (DirichletCharacter.LFunction χ⁻¹) v
                  / DirichletCharacter.LFunction χ⁻¹ v)
                - ↑(Real.log (N : ℝ)))
              (deriv (DirichletCharacter.gammaFactor χ) u
                / DirichletCharacter.gammaFactor χ u)
            have e3 := norm_sub_le
              (-(deriv (DirichletCharacter.LFunction χ⁻¹) v
                  / DirichletCharacter.LFunction χ⁻¹ v))
              (↑(Real.log (N : ℝ)) : ℂ)
            rw [norm_neg] at e3
            linarith [e1, e2, e3]
        _ ≤ C3 + L + Kg * L + Kg * L := by
            apply add_le_add (add_le_add (add_le_add hBv ?_) hGu') hGvχ
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg (by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
                  : (1 : ℝ) ≤ (N : ℝ)))]
            exact hlogN
        _ = C3 + L + 2 * Kg * L := by ring
    calc ‖deriv (DirichletCharacter.LFunction χ) u
            / DirichletCharacter.LFunction χ u‖
        ≤ C3 + L + 2 * Kg * L := hnorm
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
  · intro M t
    exact LFunction_ne_zero_of_line hχ hχ1

/-- For each `n` there is a height `T ∈ [n, n+1]` avoiding every zero
ordinate: the zeros with `|Im ρ| ≤ n+1` are finitely many
(`zerosUpToN` for `χ ≠ 1`, `zetaZerosUpTo` for `χ = 1` via
`LZeros_one_eq`), and `[n, n+1]` is infinite. -/
lemma exists_height_avoiding_zeros (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ∃ T : ℝ, (n : ℝ) ≤ T ∧ T ≤ (n : ℝ) + 1 ∧
      ∀ ρ : LZeros χ, |ρ.1.im| ≠ T := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    let S : Finset ℝ := (zetaZerosUpTo ((n : ℝ) + 1)).image (fun ρ => |ρ.im|)
    have hS : (Set.Icc (n : ℝ) ((n : ℝ) + 1) \ ↑S).Nonempty :=
      (Set.Infinite.sdiff
        (Set.Icc_infinite (by linarith : (n : ℝ) < (n : ℝ) + 1))
        (Finset.finite_toSet S)).nonempty
    obtain ⟨T, hT⟩ := hS
    obtain ⟨hTmem, hTnot⟩ := hT
    obtain ⟨hlo, hhi⟩ := hTmem
    refine ⟨T, hlo, hhi, ?_⟩
    intro ρ
    by_cases hle : |ρ.1.im| ≤ (n : ℝ) + 1
    · have hmem : ρ.1 ∈ zetaZerosUpTo ((n : ℝ) + 1) := by
        rw [zetaZerosUpTo_mem, ← LZeros_one_eq (N := N)]
        exact ⟨ρ.2, hle⟩
      have hmemS : |ρ.1.im| ∈ S :=
        Finset.mem_image.mpr ⟨ρ.1, hmem, rfl⟩
      intro hEq
      apply hTnot
      rw [← hEq]
      exact Finset.mem_coe.mpr hmemS
    · intro hEq
      rw [← hEq] at hhi
      linarith
  · let S : Finset ℝ := (zerosUpToN χ hχ ((n : ℝ) + 1)).image (fun ρ => |ρ.im|)
    have hS : (Set.Icc (n : ℝ) ((n : ℝ) + 1) \ ↑S).Nonempty :=
      (Set.Infinite.sdiff
        (Set.Icc_infinite (by linarith : (n : ℝ) < (n : ℝ) + 1))
        (Finset.finite_toSet S)).nonempty
    obtain ⟨T, hT⟩ := hS
    obtain ⟨hTmem, hTnot⟩ := hT
    obtain ⟨hlo, hhi⟩ := hTmem
    refine ⟨T, hlo, hhi, ?_⟩
    intro ρ
    by_cases hle : |ρ.1.im| ≤ (n : ℝ) + 1
    · have hmem : ρ.1 ∈ zerosUpToN χ hχ ((n : ℝ) + 1) :=
        (zerosUpToN_mem χ hχ _ _).mpr ⟨ρ.2, hle⟩
      have hmemS : |ρ.1.im| ∈ S :=
        Finset.mem_image.mpr ⟨ρ.1, hmem, rfl⟩
      intro hEq
      apply hTnot
      rw [← hEq]
      exact Finset.mem_coe.mpr hmemS
    · intro hEq
      rw [← hEq] at hhi
      linarith

/-- A zero-avoiding sequence for every `χ`: `Tₙ → ∞`, `Tₙ ≥ n`, and
`Tₙ` is never a zero ordinate. (Discreteness of zeros; no GRH.) -/
theorem zeroAvoidingSequence (χ : DirichletCharacter ℂ N) :
    ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) ≤ T n) ∧
      ∀ n : ℕ, ∀ ρ : LZeros χ, |ρ.1.im| ≠ T n := by
  have hall : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) ≤ T ∧ T ≤ (n : ℝ) + 1 ∧
      ∀ ρ : LZeros χ, |ρ.1.im| ≠ T := fun n => exists_height_avoiding_zeros χ n
  choose T hT using hall
  refine ⟨T, ?_, fun n => (hT n).1, fun n ρ => (hT n).2.2 ρ⟩
  apply tendsto_atTop_mono (fun n => (hT n).1)
  exact tendsto_natCast_atTop_atTop

/-- The single remaining analytic input for the corrected residue
identity: the horizontal bound on the `Tₙ`-segments, exactly as in
`(G)`(iii) but standalone (its own constant and its own sequence).
Proving it needs the partial-fraction/Hadamard machinery: a `Tₙ`
avoiding ordinates *quantitatively*, not merely `≠`. -/
def logDerivHorizontalBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
    (∀ n : ℕ, (n : ℝ) ≤ T n) ∧
    (∀ n : ℕ, ∀ ρ : LZeros χ, |ρ.1.im| ≠ T n) ∧
    ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T n * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T n * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T n + 2))) ^ 2

/-- The corrected left-half-plane bound: (i) with `M` inside the
logarithm (the form that is actually true), (ii) nonvanishing on the
lines, (iii) exactly as in `Residue.lean`'s
`logDerivLeftHalfPlaneBound`. -/
def logDerivLeftHalfPlaneBoundCorrected (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction χ (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * ((M : ℝ) + |t| + 2))) ^ 2) ∧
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

/-- The corrected bound, conditional on the single remaining analytic
input `logDerivHorizontalBound`: the vertical part is
`logDerivLeftHalfPlaneVerticalBound_of_primitive` (unconditional for
primitive `χ ≠ 1`); the horizontal part is the hypothesis, with the
constant taken to be the max of the two. -/
theorem logDerivLeftHalfPlaneBoundCorrected_of_horizontal
    {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1)
    (hH : logDerivHorizontalBound χ) :
    logDerivLeftHalfPlaneBoundCorrected χ := by
  obtain ⟨Cv, hCv0, hCvb, hCvn⟩ :=
    logDerivLeftHalfPlaneVerticalBound_of_primitive hχ hχ1
  obtain ⟨Ch, hCh0, T, hTlim, hTge, hTav, hTb⟩ := hH
  refine ⟨max Cv Ch, le_max_of_le_left hCv0, ?_, ?_, T, hTlim, hTge, hTav, ?_⟩
  · intro M t
    refine le_trans (hCvb M t) ?_
    apply mul_le_mul_of_nonneg_right (le_max_left Cv Ch)
    positivity
  · exact hCvn
  · intro n σ hσ1 hσ2
    obtain ⟨h1, h2⟩ := hTb n σ hσ1 hσ2
    constructor
    · refine le_trans h1 ?_
      apply mul_le_mul_of_nonneg_right (le_max_right Cv Ch)
      positivity
    · refine le_trans h2 ?_
      apply mul_le_mul_of_nonneg_right (le_max_right Cv Ch)
      positivity

#print axioms logDerivLeftHalfPlaneVerticalBound_of_primitive
#print axioms logDerivLeftHalfPlaneBoundCorrected_of_horizontal
#print axioms zeroAvoidingSequence
#print axioms logDeriv_FE
#print axioms logDerivLeftHalfPlaneBoundCorrected

end ExplicitFormulaCore
