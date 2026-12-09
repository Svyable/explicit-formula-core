import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Perron
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Explicit-formula core — the explicit formula (E)

Burner 3CORE-2 (E) (Dec 9, 2026). Status: **reduction — see
`research/E-TRACE.md`**. The two (E) targets in `Spec.lean`
(`explicitFormula_truncated`, `smoothed_explicit_bound`) are NOT proved
here; the full proof is blocked on the `(L'/L)` strip bound (sub-lemma
(a) in the trace) and, for the truncated formula, on the truncated
Perron formula for `ψ` itself. What IS proved here, sorry-free:

* `boundary_rect_inv_sub_eq_two_pi_I` — the rectangle residue theorem
  for a single simple pole (the boundary integral of `(s - ρ)⁻¹` over a
  rectangle containing `ρ` is `2πi`), proved by FTC with `Complex.log`
  on each side. This is the missing Mathlib lemma the contour shift
  needs; Mathlib has no residue theorem (verified firsthand Dec 9).
* `logDeriv_bound_re_two` — `(L'/L)` is uniformly bounded on `Re s = 2`
  (absolute convergence of the `χΛ` Dirichlet series).
* The contour-shift assembly for the smoothed bound, conditional on the
  `(L'/L)` strip bound stated as an explicit hypothesis
  (`smoothed_explicit_bound_of_logDeriv_bound`, χ ≠ 1 case).
* **Correction (Dec 9, 2026): `logDerivStripBound` is FALSE as stated**
  (`not_logDerivStripBound_of_zero` below): if `L(χ, ·)` has a zero `ρ`
  with `Re ρ ≥ 1/2`, then `(L'/L)(s) ~ m/(s - ρ)` blows up as
  `s → ρ` from the right, while the claimed right-hand side is constant
  along that approach. The assembly's hypothesis must be replaced by the
  off-line bound `logDerivStripBoundOffLine` (for the horizontal
  estimates) plus the sharp line bound `logDerivLineBound` (for the
  vertical integral); see the section after the `logDerivStripBound`
  definition. The `(L'/L)` bound on `Re s ≥ 3/2`
  (`logDeriv_bound_of_three_half_le_re`) IS proved here, from absolute
  convergence of the `χΛ` Dirichlet series.
* `contourShift_rect_smooth` — the unconditional finite-`T` rectangle
  identity for the smoothed Perron integral (χ ≠ 1, GRH): on
  `[1/2+ε, 2] × [-T, T]` the integrand is holomorphic, so the boundary
  integral is zero.
* The `Re s = 1/2 + ε` vertical line: pointwise bound, continuity,
  integrability, and the vertical integral bound
  (`perron_integral_bound_re_half_eps`), via the finite constant
  `logSqIntegral = ∫ log²(|t|+2)/(1+t²) dt` and its `N`-shifted bound
  (`integral_log_sq_N_le`).
* The horizontal estimates (`perronIntegrand_norm_le_horizontal_of`,
  `horizontal_integral_bound`) and their vanishing at infinite height
  (`horizontal_integral_tendsto_zero`).
* The assembly itself (`smoothed_explicit_bound_of_logDeriv_bound`) is
  stated for `‖chebPsiSmooth χ x‖`, not `‖ψ_smooth − mainTermSmooth‖`,
  because `mainTermSmooth` is defined in `Spec.lean`, which this file
  must not import (cycle); `mainTermSmooth χ x = 0` for χ ≠ 1, so the
  Spec wiring rewrites it to `0` and applies this.

No statement in `Spec.lean` is changed by this file.
-/

namespace ExplicitFormulaCore

open Complex Real MeasureTheory intervalIntegral ComplexConjugate
open scoped ComplexOrder Topology

variable {N : ℕ} [NeZero N]

/-! ## Rectangle residues: the boundary integral of `(s - ρ)⁻¹` -/

/-- The derivative of the real-to-complex coercion. -/
theorem hasDerivAt_ofReal_coe (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  have h := Complex.ofRealCLM.hasDerivAt (x := x)
  exact h

/-- `log (-w) = log w + πi` for `w` with negative imaginary part. -/
theorem log_neg_of_im_neg {w : ℂ} (him : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hw : w ≠ 0 := by
    intro h
    rw [h] at him
    simp at him
  have harg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him
  have hmem : Complex.arg w + Complex.arg (Complex.exp (Real.pi * Complex.I))
      ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.exp_pi_mul_I, Complex.arg_neg_one]
    constructor
    · have h1 := Complex.neg_pi_lt_arg w
      linarith
    · have h2 := Complex.arg_le_pi w
      linarith
  have h1 : Complex.log (w * Complex.exp (Real.pi * Complex.I))
      = Complex.log w + Complex.log (Complex.exp (Real.pi * Complex.I)) :=
    (Complex.log_mul_eq_add_log_iff hw (by simp [Complex.exp_pi_mul_I])).mpr hmem
  rw [Complex.exp_pi_mul_I, Complex.log_neg_one] at h1
  have h3 : w * (-1 : ℂ) = -w := by ring
  rwa [h3] at h1

/-- `log (-w) = log w - πi` for `w` with positive imaginary part (via conjugation). -/
theorem log_neg_of_im_pos {w : ℂ} (him : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  have hargw : Complex.arg w ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    push Not
    intro _ h2
    linarith [him]
  have hargnw : Complex.arg (-w) ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    push Not
    intro _ h2
    simp only [Complex.neg_im] at h2
    linarith [him]
  have key : conj (Complex.log (-w))
      = conj (Complex.log w) + Real.pi * Complex.I := by
    rw [← Complex.log_conj (-w) hargnw]
    have h1 : conj (-w) = -conj w := map_neg _ _
    rw [h1]
    rw [log_neg_of_im_neg
      (show (conj w).im < 0 by simpa using him)]
    rw [Complex.log_conj w hargw]
  have h2 := congrArg conj key
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I] at h2
  rw [h2]
  ring

/-- FTC for `fun t => (t + c)⁻¹` while `t + c` stays in the slit plane. -/
theorem integral_inv_add_const {a b : ℝ} {c : ℂ}
    (hc : ∀ t ∈ Set.uIcc a b, ((t : ℂ) + c) ∈ Complex.slitPlane) :
    (∫ t : ℝ in a..b, ((t : ℂ) + c)⁻¹)
      = Complex.log ((b : ℂ) + c) - Complex.log ((a : ℂ) + c) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log ((t : ℂ) + c)) (((t : ℂ) + c)⁻¹) t := by
    intro t ht
    have h := ((hasDerivAt_ofReal_coe t).add_const c).clog_real (hc t ht)
    rwa [one_div] at h
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) + c)⁻¹) (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ _ _
    · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) + c)).continuousOn
    · intro t ht
      have hmem := hc t ht
      intro hzero
      rw [hzero] at hmem
      exact Complex.zero_notMem_slitPlane hmem
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- FTC for `fun t => (t·I + d)⁻¹` while `t·I + d` stays in the slit plane. -/
theorem integral_inv_mul_I_add_const {a b : ℝ} {d : ℂ}
    (hd : ∀ t ∈ Set.uIcc a b, ((t : ℂ) * Complex.I + d) ∈ Complex.slitPlane) :
    (∫ t : ℝ in a..b, ((t : ℂ) * Complex.I + d)⁻¹)
      = -Complex.I * (Complex.log ((b : ℂ) * Complex.I + d)
        - Complex.log ((a : ℂ) * Complex.I + d)) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -Complex.I * Complex.log ((t : ℂ) * Complex.I + d))
        (((t : ℂ) * Complex.I + d)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have h := (hasDerivAt_ofReal_coe t).mul_const Complex.I
      simpa using h
    have hbase : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I + d) Complex.I t :=
      h1.add_const d
    have h := hbase.clog_real (hd t ht)
    have h2 := h.const_mul (-Complex.I)
    have halg : (-Complex.I) * (Complex.I / ((t : ℂ) * Complex.I + d))
        = ((t : ℂ) * Complex.I + d)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rwa [halg] at h2
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) * Complex.I + d)⁻¹) (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ _ _
    · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) * Complex.I + d)).continuousOn
    · intro t ht
      have hmem := hd t ht
      intro hzero
      rw [hzero] at hmem
      exact Complex.zero_notMem_slitPlane hmem
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rwa [← mul_sub] at h

/-- FTC for `fun t => (d - t·I)⁻¹` while `d - t·I` stays in the slit plane. -/
theorem integral_inv_sub_mul_I_const {a b : ℝ} {d : ℂ}
    (hd : ∀ t ∈ Set.uIcc a b, (d - (t : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    (∫ t : ℝ in a..b, (d - (t : ℂ) * Complex.I)⁻¹)
      = Complex.I * (Complex.log (d - (b : ℂ) * Complex.I)
        - Complex.log (d - (a : ℂ) * Complex.I)) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.I * Complex.log (d - (t : ℂ) * Complex.I))
        ((d - (t : ℂ) * Complex.I)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have h := (hasDerivAt_ofReal_coe t).mul_const Complex.I
      simpa using h
    have hbase : HasDerivAt (fun t : ℝ => d - (t : ℂ) * Complex.I) (-Complex.I) t :=
      h1.const_sub d
    have h := hbase.clog_real (hd t ht)
    have h2 := h.const_mul Complex.I
    have halg : Complex.I * ((-Complex.I) / (d - (t : ℂ) * Complex.I))
        = (d - (t : ℂ) * Complex.I)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rwa [halg] at h2
  have hcont : ContinuousOn (fun t : ℝ => (d - (t : ℂ) * Complex.I)⁻¹) (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ _ _
    · exact (by fun_prop : Continuous (fun t : ℝ => d - (t : ℂ) * Complex.I)).continuousOn
    · intro t ht
      have hmem := hd t ht
      intro hzero
      rw [hzero] at hmem
      exact Complex.zero_notMem_slitPlane hmem
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rwa [← mul_sub] at h

/-- The boundary integral of `(s - ρ)⁻¹` over a rectangle containing `ρ`
is `2πi` — the rectangle residue theorem for a single simple pole,
proved by FTC with `Complex.log` on each side. The left side uses the
antiderivative `log (ρ - s)`, valid since `Re (ρ - s) > 0` there, so no
branch-cut split is needed; the `2πi` comes from the two `log (-w)`
jumps at the left corners. Stated in exactly Mathlib's four-term
boundary-rectangle form (`integral_boundary_rect_eq_zero_of_differentiableOn`),
so it composes with the rectangle Cauchy theorem by subtraction. -/
theorem boundary_rect_inv_sub_eq_two_pi_I {a b y₁ y₂ : ℝ} {ρ : ℂ}
    (hρre : a < ρ.re ∧ ρ.re < b) (hρim : y₁ < ρ.im ∧ ρ.im < y₂) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y₁ * Complex.I - ρ)⁻¹)
      - (∫ x : ℝ in a..b, ((x : ℂ) + y₂ * Complex.I - ρ)⁻¹)
      + Complex.I • (∫ y : ℝ in y₁..y₂, ((b : ℂ) + y * Complex.I - ρ)⁻¹)
      - Complex.I • (∫ y : ℝ in y₁..y₂, ((a : ℂ) + y * Complex.I - ρ)⁻¹)
      = 2 * Real.pi * Complex.I := by
  have hbot_mem : ∀ t ∈ Set.uIcc a b,
      ((t : ℂ) + (y₁ * Complex.I - ρ)) ∈ Complex.slitPlane := by
    intro t ht
    have him : (((t : ℂ) + (y₁ * Complex.I - ρ)).im) = y₁ - ρ.im := by simp
    exact Or.inr (by rw [him]; exact ne_of_lt (by linarith [hρim.1]))
  have htop_mem : ∀ t ∈ Set.uIcc a b,
      ((t : ℂ) + (y₂ * Complex.I - ρ)) ∈ Complex.slitPlane := by
    intro t ht
    have him : (((t : ℂ) + (y₂ * Complex.I - ρ)).im) = y₂ - ρ.im := by simp
    exact Or.inr (by rw [him]; exact ne_of_gt (by linarith [hρim.2]))
  have hright_mem : ∀ t ∈ Set.uIcc y₁ y₂,
      ((t : ℂ) * Complex.I + ((b : ℂ) - ρ)) ∈ Complex.slitPlane := by
    intro t ht
    have hre : (((t : ℂ) * Complex.I + ((b : ℂ) - ρ)).re) = (b : ℝ) - ρ.re := by simp
    exact Or.inl (by rw [hre]; linarith [hρre.2])
  have hleft_mem : ∀ t ∈ Set.uIcc y₁ y₂,
      ((ρ - (a : ℂ)) - (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    intro t ht
    have hre : (((ρ - (a : ℂ)) - (t : ℂ) * Complex.I).re) = ρ.re - a := by simp
    exact Or.inl (by rw [hre]; linarith [hρre.1])
  have hbot : (∫ x : ℝ in a..b, ((x : ℂ) + y₁ * Complex.I - ρ)⁻¹)
      = Complex.log ((b : ℂ) + y₁ * Complex.I - ρ)
        - Complex.log ((a : ℂ) + y₁ * Complex.I - ρ) := by
    have h := integral_inv_add_const (a := a) (b := b) (c := y₁ * Complex.I - ρ) hbot_mem
    simpa only [← add_sub_assoc] using h
  have htop : (∫ x : ℝ in a..b, ((x : ℂ) + y₂ * Complex.I - ρ)⁻¹)
      = Complex.log ((b : ℂ) + y₂ * Complex.I - ρ)
        - Complex.log ((a : ℂ) + y₂ * Complex.I - ρ) := by
    have h := integral_inv_add_const (a := a) (b := b) (c := y₂ * Complex.I - ρ) htop_mem
    simpa only [← add_sub_assoc] using h
  have hright : (∫ y : ℝ in y₁..y₂, ((b : ℂ) + y * Complex.I - ρ)⁻¹)
      = -Complex.I * (Complex.log ((b : ℂ) + y₂ * Complex.I - ρ)
        - Complex.log ((b : ℂ) + y₁ * Complex.I - ρ)) := by
    have h := integral_inv_mul_I_add_const (a := y₁) (b := y₂) (d := (b : ℂ) - ρ) hright_mem
    have e1 : (fun y : ℝ => ((b : ℂ) + y * Complex.I - ρ)⁻¹)
        = fun y : ℝ => ((y : ℂ) * Complex.I + ((b : ℂ) - ρ))⁻¹ := by
      funext y; congr 1; ring
    have e2 : (y₂ : ℂ) * Complex.I + ((b : ℂ) - ρ) = (b : ℂ) + y₂ * Complex.I - ρ := by ring
    have e3 : (y₁ : ℂ) * Complex.I + ((b : ℂ) - ρ) = (b : ℂ) + y₁ * Complex.I - ρ := by ring
    rw [e2, e3] at h
    rw [e1]
    exact h
  have hleft : (∫ y : ℝ in y₁..y₂, ((a : ℂ) + y * Complex.I - ρ)⁻¹)
      = Complex.I * (Complex.log (ρ - (a : ℂ) - y₁ * Complex.I)
        - Complex.log (ρ - (a : ℂ) - y₂ * Complex.I)) := by
    have h := integral_inv_sub_mul_I_const (a := y₁) (b := y₂) (d := ρ - (a : ℂ)) hleft_mem
    have e0 : (fun y : ℝ => ((a : ℂ) + y * Complex.I - ρ)⁻¹)
        = fun y : ℝ => -((ρ - (a : ℂ) - (y : ℂ) * Complex.I)⁻¹) := by
      funext y
      rw [show ((a : ℂ) + (y : ℂ) * Complex.I - ρ)
          = -(ρ - (a : ℂ) - (y : ℂ) * Complex.I) by ring, inv_neg]
    rw [e0, intervalIntegral.integral_neg, h]
    ring
  rw [hbot, htop, hright, hleft, smul_eq_mul, smul_eq_mul]
  have hIR : Complex.I * (-Complex.I * (Complex.log ((b : ℂ) + y₂ * Complex.I - ρ)
        - Complex.log ((b : ℂ) + y₁ * Complex.I - ρ)))
      = Complex.log ((b : ℂ) + y₂ * Complex.I - ρ)
        - Complex.log ((b : ℂ) + y₁ * Complex.I - ρ) := by
    have h1 : Complex.I * (-Complex.I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [← mul_assoc, h1, one_mul]
  have hIL : Complex.I * (Complex.I * (Complex.log (ρ - (a : ℂ) - y₁ * Complex.I)
        - Complex.log (ρ - (a : ℂ) - y₂ * Complex.I)))
      = -(Complex.log (ρ - (a : ℂ) - y₁ * Complex.I)
        - Complex.log (ρ - (a : ℂ) - y₂ * Complex.I)) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hIR, hIL]
  have hneg1 : ((a : ℂ) + y₁ * Complex.I - ρ) = -(ρ - (a : ℂ) - y₁ * Complex.I) := by ring
  have hneg2 : ((a : ℂ) + y₂ * Complex.I - ρ) = -(ρ - (a : ℂ) - y₂ * Complex.I) := by ring
  have him1 : (ρ - (a : ℂ) - y₁ * Complex.I).im = ρ.im - y₁ := by simp
  have him2 : (ρ - (a : ℂ) - y₂ * Complex.I).im = ρ.im - y₂ := by simp
  rw [hneg1, log_neg_of_im_pos (by rw [him1]; linarith [hρim.1]),
    hneg2, log_neg_of_im_neg (by rw [him2]; linarith [hρim.2])]
  ring

/-! ## The `(L'/L)` bound on `Re s = 2` -/

/-- `(L'/L)` is uniformly bounded on `Re s = 2`: the `χΛ` Dirichlet
series converges absolutely there (`neg_logDeriv_LFunction_eq` +
`norm_LSeries_twist_vonMangoldt_le_of_re_eq_two`). This is the `Re s = 2`
endpoint of the strip bound the contour shift needs; the strip bound
itself (sub-lemma (a) in `research/E-TRACE.md`) is the remaining
analytic blocker. -/
theorem logDeriv_bound_re_two (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re = 2) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ logDerivBound χ := by
  have h1 : (1 : ℝ) < s.re := by rw [hs]; norm_num
  have h := neg_logDeriv_LFunction_eq χ h1
  have h' : -(deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s)
      = LSeries ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [← neg_div]
    exact h
  calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      = ‖-(deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s)‖ := by rw [norm_neg]
    _ = ‖LSeries ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := congrArg norm h'
    _ ≤ logDerivBound χ := norm_LSeries_twist_vonMangoldt_le_of_re_eq_two χ hs

/-! ## The contour shift: finite-`T` rectangle identity -/

/-- The Perron integrand for the smoothed sum: `-(L'/L)(s) · x^s / (s(s+1))`. -/
noncomputable def perronIntegrand (χ : DirichletCharacter ℂ N) (x : ℝ) (s : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
    * (x : ℂ) ^ s / (s * (s + 1))

/-- The smoothed Perron integrand is differentiable wherever `L` does not
vanish and `s ≠ 0, -1`. -/
theorem differentiableAt_perronIntegrand {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hL : DirichletCharacter.LFunction χ s ≠ 0)
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt ℂ (perronIntegrand χ x) s := by
  have hLdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  unfold perronIntegrand
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul
    · apply DifferentiableAt.neg
      apply DifferentiableAt.div
      · exact hLdiff.deriv.differentiableAt
      · exact hLdiff.differentiableAt
      · exact hL
    · exact (differentiable_id.const_cpow
        (Or.inl (by exact_mod_cast (ne_of_gt hx)))).differentiableAt
  · fun_prop
  · exact mul_ne_zero hs0 hs1

/-- Finite-`T` contour shift for the smoothed Perron integral (χ ≠ 1):
on the rectangle `[1/2+ε, 2] × [-T, T]` the integrand is holomorphic
(GRH: no zeros with `Re s > 1/2`), so the boundary integral is zero.
This is the unconditional finite-`T` step; the `T → ∞` passage and the
estimates need the `(L'/L)` strip bound. -/
theorem contourShift_rect_smooth (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRHNonvanishing) {x : ℝ} (hx : 1 ≤ x) {ε T : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1)
    (hT : 1 ≤ T) :
    (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - T * Complex.I))
      - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + T * Complex.I))
      + Complex.I • (∫ t : ℝ in -T..T, perronIntegrand χ x (2 + t * Complex.I))
      - Complex.I • (∫ t : ℝ in -T..T, perronIntegrand χ x ((1/2 + ε) + t * Complex.I))
      = 0 := by
  have hx0 : (0:ℝ) < x := by linarith
  have hGRH' : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
    hGRH
  set z : ℂ := (1/2 + ε : ℝ) - T * Complex.I with hz
  set w : ℂ := (2 : ℝ) + T * Complex.I with hw
  have hzre : z.re = 1/2 + ε := by simp [hz]
  have hwre : w.re = 2 := by simp [hw]
  have hzim : z.im = -T := by simp [hz]
  have hwim : w.im = T := by simp [hw]
  have hdiff : DifferentiableOn ℂ (perronIntegrand χ x)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    have hle1 : (1/2 + ε : ℝ) ≤ 2 := by linarith [hε, hε2]
    have hle2 : (-T : ℝ) ≤ T := by linarith
    rw [hzre, hwre, Set.uIcc_of_le hle1, hzim, hwim, Set.uIcc_of_le hle2] at hs
    have hsre : 1/2 + ε ≤ s.re ∧ s.re ≤ 2 := hs.1
    have hsim : -T ≤ s.im ∧ s.im ≤ T := hs.2
    have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
      apply hGRH' N χ s _ (Or.inl hχ)
      linarith [hsre.1, hε]
    have hs0 : s ≠ 0 := by
      intro h
      have hre0 : s.re = 0 := by rw [h]; simp
      linarith [hsre.1, hε, hre0]
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have hre : (s + 1).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.one_re] at hre
      linarith [hsre.1, hε]
    exact (differentiableAt_perronIntegrand hχ hx0 hL hs0 hs1).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronIntegrand χ x) z w hdiff
  rw [hzre, hwre, hzim, hwim] at hrect
  have e1 : ∀ σ : ℝ, perronIntegrand χ x (σ + (-T : ℝ) * Complex.I)
      = perronIntegrand χ x (σ - T * Complex.I) := by
    intro σ
    congr 1
    push_cast
    ring
  simp only [e1] at hrect
  push_cast at hrect ⊢
  exact hrect

/-- The `(L'/L)` strip bound — BLOCKER (a) for the explicit formula, as
originally stated. **FALSE as stated** — see
`not_logDerivStripBound_of_zero` below: any zero `ρ` of `L(χ, ·)` with
`Re ρ ≥ 1/2` is a counterexample, since `(L'/L)(s) ~ m/(s - ρ)` blows
up as `s → ρ` from the right while the right-hand side stays constant
along that approach. (The standard analytic fact is the off-line / line
version, not this pointwise bound on the whole strip: a pointwise bound
on any two-dimensional region containing a zero in its interior is
impossible for the same reason.) The def is kept verbatim — nothing
below depends on it being true; the assembly theorems take it as an
explicit hypothesis, and the correct replacement targets are
`logDerivStripBoundOffLine` and `logDerivLineBound` below. -/
def logDerivStripBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2

/-! ## Correction: the strip bound is false; the true replacements -/

/-- The strip bound is FALSE whenever `L(χ, ·)` has a zero `ρ` in the
strip with `Re ρ ≥ 1/2` (in particular under GRH, where every zero has
`Re ρ = 1/2`). Proof: write `L` near `ρ` as `(z - ρ)^(k+1) * g z`
with `g` analytic and `g ρ ≠ 0` (the analytic order of `L` at `ρ` is
the finite number `k + 1`, by the identity principle, since
`L(χ, 2) ≠ 0`). Along the horizontal ray `s = ρ + t` (`t > 0` real),
`(L'/L)(s) = (k+1)/t + (deriv g s)/(g s)`, where the second term stays
bounded as `t → 0⁺` while `(k+1)/t → ∞`; but the claimed bound would
give `‖(L'/L)(s)‖ ≤ K` with the `t`-independent constant
`K = C * log²(N(|ρ.im| + 2))`. Contradiction for `t` small.

Classically the hypothesis is satisfied: `L(χ, ·)` has zeros in the
strip (indeed infinitely many), and the functional equation pairs a
zero `ρ` with `1 - ρ̄`, so some zero has `Re ≥ 1/2`. Hence
`logDerivStripBound χ` is false for every nontrivial `χ` (for χ = 1
it is already false at the pole `s = 1`). -/
theorem not_logDerivStripBound_of_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : ρ ∈ LZeros χ) (hρre : 1 / 2 ≤ ρ.re) :
    ¬ logDerivStripBound χ := by
  intro hbound
  obtain ⟨C, hC, hb⟩ := hbound
  have hfρ : DirichletCharacter.LFunction χ ρ = 0 := hρ.1
  have hρre1 : ρ.re < 1 := hρ.2.2
  have hfA : ∀ z : ℂ, AnalyticAt ℂ (DirichletCharacter.LFunction χ) z :=
    fun z => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hf2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  -- The order of vanishing at `ρ` is finite (else `L` vanishes near `ρ`,
  -- hence identically, contradicting `L(2) ≠ 0`).
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, DirichletCharacter.LFunction χ z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1)) := fun x _ => hfA x
    have hρball : ρ ∈ Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_nonneg (ρ - 2)]
    have hEq : Set.EqOn (DirichletCharacter.LFunction χ) 0
        (Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1)) :=
      hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (‖ρ - 2‖ + 1)).isPreconnected hρball hfreq
    have h2mem : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1) :=
      Metric.mem_closedBall_self (by linarith [norm_nonneg (ρ - 2)])
    exact hf2 (by simpa using hEq h2mem)
  -- Write the order as `m`, with `m ≠ 0` since `L ρ = 0`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ = (m : ℕ∞) :=
    ⟨analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ,
      (Nat.cast_analyticOrderNatAt htop).symm⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have hord : analyticOrderAt (DirichletCharacter.LFunction χ) ρ = 0 := by
      rw [hm, h0]; simp
    exact (hfA ρ).analyticOrderAt_ne_zero.mpr hfρ hord
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  -- Factorisation `L z = (z - ρ)^(k+1) * g z` near `ρ`, with `g ρ ≠ 0`.
  obtain ⟨g, hgA, hg0, hfg⟩ := (hfA ρ).analyticOrderAt_eq_natCast.mp hm
  obtain ⟨ε1, hε1, hε1U⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  obtain ⟨r, hrpos, hrA⟩ := hgA.exists_ball_analyticOnNhd
  have hgcont : ContinuousAt g ρ := hgA.continuousAt
  have hdgcont : ContinuousAt (deriv g) ρ := hgA.deriv.continuousAt
  have hgρpos : (0 : ℝ) < ‖g ρ‖ := norm_pos_iff.mpr hg0
  obtain ⟨δg, hδg, hδg'⟩ :=
    Metric.continuousAt_iff.mp hgcont (‖g ρ‖ / 2) (by linarith)
  obtain ⟨δd, hδd, hδd'⟩ :=
    Metric.continuousAt_iff.mp hdgcont (1 : ℝ) one_pos
  -- Constants along the ray `s = ρ + t` (`t > 0` real): the RHS of the
  -- strip bound is the constant `K`; `‖deriv g / g‖ ≤ B` near `ρ`.
  set K : ℝ := C * (Real.log ((N : ℝ) * (|ρ.im| + 2))) ^ 2 with hKdef
  have hK0 : 0 ≤ K := mul_nonneg hC (sq_nonneg _)
  set B : ℝ := (‖deriv g ρ‖ + 1) / (‖g ρ‖ / 2) with hBdef
  have hB0 : 0 ≤ B := div_nonneg (by positivity) (by linarith)
  set δ : ℝ := min (min (min ε1 δg) δd) r with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (lt_min hε1 hδg) hδd) hrpos
  have hδε1 : δ ≤ ε1 := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδg : δ ≤ δg := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδd : δ ≤ δd := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδr : δ ≤ r := by rw [hδdef]; exact min_le_right _ _
  -- The approach distance `t`: small enough to stay in every ball, and
  -- small enough that `(k+1)/t > K + B`.
  set M : ℝ := K + B + 1 with hMdef
  have hMpos : 0 < M := by rw [hMdef]; linarith [hK0, hB0]
  set t : ℝ := min (min (δ / 2) (1 / 2)) ((k + 1 : ℝ) / (2 * M)) with htdef
  have htpos : 0 < t := by
    rw [htdef]
    apply lt_min
    · apply lt_min
      · linarith
      · norm_num
    · exact div_pos (by exact_mod_cast Nat.succ_pos k) (by linarith)
  have htδ : t < δ := by
    rw [htdef]
    calc min (min (δ / 2) (1 / 2)) ((k + 1 : ℝ) / (2 * M))
        ≤ min (δ / 2) (1 / 2) := min_le_left _ _
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have htε1 : t < ε1 := lt_of_lt_of_le htδ hδε1
  have ht1 : t ≤ 1 / 2 := by
    rw [htdef]
    calc min (min (δ / 2) (1 / 2)) ((k + 1 : ℝ) / (2 * M))
        ≤ min (δ / 2) (1 / 2) := min_le_left _ _
      _ ≤ 1 / 2 := min_le_right _ _
  have htm : (k + 1 : ℝ) / t > K + B := by
    have htM : t ≤ (k + 1 : ℝ) / (2 * M) := by
      rw [htdef]; exact min_le_right _ _
    have h1 : (2 * M) * t ≤ (k + 1 : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * M)] at htM
      rwa [mul_comm]
    rw [gt_iff_lt, lt_div_iff₀ htpos]
    -- goal: (K + B) * t < k + 1
    have h2 : (K + B) * t < (2 * M) * t := by
      apply mul_lt_mul_of_pos_right _ htpos
      rw [hMdef]; linarith [hK0, hB0]
    linarith [h1, h2]
  -- The point `s = ρ + t`.
  set s : ℂ := ρ + (t : ℂ) with hsdef
  have hs_sub : s - ρ = (t : ℂ) := by rw [hsdef]; ring
  have hs_re : s.re = ρ.re + t := by simp [hsdef]
  have hs_im : s.im = ρ.im := by simp [hsdef]
  have hs_dist : ‖s - ρ‖ = t := by
    rw [hs_sub]
    exact (RCLike.norm_ofReal t).trans (abs_of_pos htpos)
  have hs_re1 : 1 / 2 ≤ s.re := by rw [hs_re]; linarith
  have hs_re2 : s.re ≤ 2 := by rw [hs_re]; linarith [hρre1, ht1]
  have hs_ball1 : s ∈ Metric.ball ρ ε1 := by
    rw [Metric.mem_ball, dist_eq_norm, hs_dist]; exact htε1
  have hs_ballg : dist s ρ < δg := by
    rw [dist_eq_norm, hs_dist]; exact lt_of_lt_of_le htδ hδg
  have hs_balld : dist s ρ < δd := by
    rw [dist_eq_norm, hs_dist]; exact lt_of_lt_of_le htδ hδd
  have hs_ballr : s ∈ Metric.ball ρ r := by
    rw [Metric.mem_ball, dist_eq_norm, hs_dist]
    exact lt_of_lt_of_le htδ hδr
  -- `g s ≠ 0` and the bound `‖deriv g s / g s‖ ≤ B`.
  have hgs_ne : g s ≠ 0 := by
    have h1 := hδg' hs_ballg
    rw [dist_eq_norm] at h1
    have h2 : ‖g ρ‖ ≤ ‖g s‖ + ‖g s - g ρ‖ := by
      have h := norm_add_le (g ρ - g s) (g s)
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith [h]
    have h3 : (0:ℝ) < ‖g s‖ := by linarith [hgρpos, h1, h2]
    exact norm_pos_iff.mp h3
  have hgs_norm : ‖g ρ‖ / 2 ≤ ‖g s‖ := by
    have h1 := hδg' hs_ballg
    rw [dist_eq_norm] at h1
    have h2 : ‖g ρ‖ ≤ ‖g s‖ + ‖g s - g ρ‖ := by
      have h := norm_add_le (g ρ - g s) (g s)
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith [h]
    linarith [h1, h2]
  have hdgs_norm : ‖deriv g s‖ ≤ ‖deriv g ρ‖ + 1 := by
    have h1 := hδd' hs_balld
    rw [dist_eq_norm] at h1
    calc ‖deriv g s‖ = ‖(deriv g s - deriv g ρ) + deriv g ρ‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖deriv g s - deriv g ρ‖ + ‖deriv g ρ‖ := norm_add_le _ _
      _ ≤ 1 + ‖deriv g ρ‖ := by linarith [h1]
      _ = ‖deriv g ρ‖ + 1 := by ring
  have hBbound : ‖deriv g s / g s‖ ≤ B := by
    rw [hBdef, norm_div]
    exact div_le_div₀ (by positivity : (0:ℝ) ≤ ‖deriv g ρ‖ + 1) hdgs_norm
      (by linarith : (0:ℝ) < ‖g ρ‖ / 2) hgs_norm
  -- `L s = t^(k+1) * g s` and `deriv L s = (k+1) t^k g s + t^(k+1) deriv g s`.
  have hfs : DirichletCharacter.LFunction χ s = (t : ℂ) ^ (k + 1) * g s := by
    have h := hε1U s hs_ball1
    rw [hs_sub, smul_eq_mul] at h
    exact h
  have hEqs : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      (fun z => (z - ρ) ^ (k + 1) * g z) := by
    have h : ∀ᶠ z in 𝓝 s,
        DirichletCharacter.LFunction χ z = (z - ρ) ^ (k + 1) * g z := by
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨ε1 - t, by linarith, ?_⟩
      intro z hz
      rw [Metric.mem_ball] at hz
      have hzρ : z ∈ Metric.ball ρ ε1 := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - ρ‖ = ‖(z - s) + (s - ρ)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - s‖ + ‖s - ρ‖ := norm_add_le _ _
          _ < (ε1 - t) + t := by
              rw [dist_eq_norm] at hz
              have hsd : ‖s - ρ‖ = t := hs_dist
              linarith [hz, hsd]
          _ = ε1 := by ring
      have h2 := hε1U z hzρ
      simpa [smul_eq_mul] using h2
    exact h
  have hderiv : deriv (DirichletCharacter.LFunction χ) s
      = ((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k * g s + (s - ρ) ^ (k + 1) * deriv g s := by
    have hder := hEqs.deriv_eq
    rw [hder]
    have hgA_s : AnalyticAt ℂ g s := hrA s hs_ballr
    have hpow : HasDerivAt (fun z : ℂ => (z - ρ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k) s := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k) (s - ρ) :=
        hasDerivAt_pow (k + 1) (s - ρ)
      have h2 : HasDerivAt (fun z : ℂ => z - ρ) (1 : ℂ) s :=
        (hasDerivAt_id s).sub_const ρ
      have h3 := h1.comp s h2
      simpa [Function.comp_def] using h3
    have hmul := hpow.mul (hgA_s.differentiableAt.hasDerivAt)
    exact hmul.deriv
  -- Hence `(L'/L)(s) = (k+1)/t + (deriv g s)/(g s)`.
  have hdiv : deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s
      = (((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s := by
    rw [hderiv, hfs, hs_sub]
    have htne : (t : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt htpos
    have htkne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k htne
    field_simp
    ring
  -- Lower bound: `‖(L'/L)(s)‖ ≥ (k+1)/t - B > K`, contradicting `hb`.
  have hnorm_ratio : ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖ = (k + 1 : ℝ) / t := by
    rw [norm_div]
    have h1 : ‖(((k + 1 : ℕ) : ℂ))‖ = ((k + 1 : ℕ) : ℝ) := Complex.norm_natCast _
    have h2 : ‖(t : ℂ)‖ = t := (RCLike.norm_ofReal t).trans (abs_of_pos htpos)
    rw [h1, h2]
    simp only [Nat.cast_add, Nat.cast_one]
  have hge : (k + 1 : ℝ) / t - B ≤
      ‖deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s‖ := by
    rw [hdiv]
    have h1 : ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖
        ≤ ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s‖ + ‖deriv g s / g s‖ := by
      calc ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖
          = ‖((((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s) - deriv g s / g s‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s‖ + ‖deriv g s / g s‖ :=
            norm_sub_le _ _
    rw [hnorm_ratio] at h1
    linarith [h1, hBbound]
  have hlt : K < ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ := by linarith [hge, htm]
  have hle := hb s hs_re1 hs_re2
  rw [hs_im] at hle
  have hcontra : K < K := lt_of_lt_of_le hlt hle
  exact (lt_irrefl K) hcontra


/-- The `(L'/L)` bound on `Re s ≥ 3/2` — the part of the strip where the
`χΛ` Dirichlet series still converges absolutely, so the bound is a
constant (no `log` factor at all). This is the proved fragment of the
strip bound: the obstruction is exactly the region `Re s` close to
`1/2`, where zeros live. In particular the off-line bound
`logDerivStripBoundOffLine χ ε` holds for `ε ≥ 1` with constant
`logDerivBoundThreeHalf χ`. -/
noncomputable def logDerivBoundThreeHalf (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2 : ℂ) n‖

omit [NeZero N] in
theorem logDerivBoundThreeHalf_nonneg (χ : DirichletCharacter ℂ N) :
    0 ≤ logDerivBoundThreeHalf χ :=
  tsum_nonneg fun _ => norm_nonneg _

theorem logDeriv_bound_of_three_half_le_re (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ logDerivBoundThreeHalf χ := by
  have h1 : (1 : ℝ) < s.re := by linarith
  have h := neg_logDeriv_LFunction_eq χ h1
  have h' : -(deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s)
      = LSeries ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [← neg_div]
    exact h
  have hsumm := summable_norm_term_twist_vonMangoldt χ h1
  have hsumm32 := summable_norm_term_twist_vonMangoldt χ
    (s := (3 / 2 : ℂ)) (by rw [show ((3 / 2 : ℂ)).re = 3 / 2 by simp]; norm_num)
  calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      = ‖-(deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s)‖ := by rw [norm_neg]
    _ = ‖LSeries ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ := congrArg norm h'
    _ = ‖∑' n, LSeries.term ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2 : ℂ) n‖ := by
        apply Summable.tsum_le_tsum _ hsumm hsumm32
        intro n
        exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
    _ = logDerivBoundThreeHalf χ := rfl

/-- The CORRECTED strip bound — the same shape as `logDerivStripBound`
but only for `Re s ≥ 1/2 + ε` (away from the critical line, hence away
from the zeros under GRH). This is what the horizontal estimates in
`smoothed_explicit_bound_of_logDeriv_bound` actually need: there the
constant may depend on `ε` (it only has to make the horizontal
integrals vanish as `T → ∞` for fixed `ε`). Under GRH this should hold
with `C ≪ 1/ε` (partial fractions: `O(log qT)` nearby zeros, each at
distance `≥ ε`); the proof needs differentiated Poisson–Jensen from
`circle_bound` plus digamma bounds for the gamma factor, none of which
is in Mathlib — see `research/E-TRACE.md` §8 for the route. -/
def logDerivStripBoundOffLine (χ : DirichletCharacter ℂ N) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2

/-- The off-line bound is weaker than the (false) full strip bound, for
`ε ≥ 0`. -/
theorem logDerivStripBoundOffLine_of_logDerivStripBound (χ : DirichletCharacter ℂ N)
    (ε : ℝ) (hε : 0 ≤ ε) (h : logDerivStripBound χ) :
    logDerivStripBoundOffLine χ ε := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun s hs1 hs2 => hb s (by linarith) hs2⟩

/-- The SHARP line bound the vertical integral actually needs: on
`Re s = 1/2 + ε`, `(L'/L)(s) ≪ log(N(|t|+2)) · log(2 + 1/ε)`.
With this (and the off-line bound for the horizontals), the assembly's
`√x · (log Nx)²` survives: `∫ log(N(|t|+2))/(1+t²) dt ≪ log N` and
`log(2 + 1/ε) ≤ log(Nx)` for `ε = 1/log x`. The crude off-line bound
alone (constant `≪ 1/ε`) would only give `√x · (log Nx)³`. NOT proved
here — this is the precise replacement target for the false
`logDerivStripBound`. -/
def logDerivLineBound (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℝ,
    ‖deriv (DirichletCharacter.LFunction χ) ((1 / 2 + ε) + t * Complex.I)
      / DirichletCharacter.LFunction χ ((1 / 2 + ε) + t * Complex.I)‖
      ≤ C * Real.log (N * (|t| + 2)) * Real.log (2 + 1 / ε)

/-- Lower bound for `(L'/L)` near a zero, extracted from the proof of
`not_logDerivStripBound_of_zero` (E-TRACE §8): along the horizontal ray
`ρ + t` (`t > 0` real), `(L'/L)(ρ + t) = (k+1)/t + (deriv g)/(g)` with the
second term bounded, so `‖(L'/L)(ρ+t)‖ ≥ (k+1)/t - B` for `t` small.
This is the common core of both falsity arguments (strip bound and line
bound). -/
lemma logDeriv_lower_bound_near_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : ρ ∈ LZeros χ) :
    ∃ k : ℕ, ∃ B δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (k + 1 : ℝ) / t - B ≤
        ‖deriv (DirichletCharacter.LFunction χ) (ρ + (t : ℂ))
          / DirichletCharacter.LFunction χ (ρ + (t : ℂ))‖ := by
  have hfρ : DirichletCharacter.LFunction χ ρ = 0 := hρ.1
  have hfA : ∀ z : ℂ, AnalyticAt ℂ (DirichletCharacter.LFunction χ) z :=
    fun z => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hf2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  -- The order of vanishing at `ρ` is finite (else `L` vanishes near `ρ`,
  -- hence identically, contradicting `L(2) ≠ 0`).
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, DirichletCharacter.LFunction χ z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1)) := fun x _ => hfA x
    have hρball : ρ ∈ Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_nonneg (ρ - 2)]
    have hEq : Set.EqOn (DirichletCharacter.LFunction χ) 0
        (Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1)) :=
      hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (‖ρ - 2‖ + 1)).isPreconnected hρball hfreq
    have h2mem : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) (‖ρ - 2‖ + 1) :=
      Metric.mem_closedBall_self (by linarith [norm_nonneg (ρ - 2)])
    exact hf2 (by simpa using hEq h2mem)
  -- Write the order as `k + 1`, with `k + 1 ≠ 0` since `L ρ = 0`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ = (m : ℕ∞) :=
    ⟨analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ,
      (Nat.cast_analyticOrderNatAt htop).symm⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have hord : analyticOrderAt (DirichletCharacter.LFunction χ) ρ = 0 := by
      rw [hm, h0]; simp
    exact (hfA ρ).analyticOrderAt_ne_zero.mpr hfρ hord
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  -- Factorisation `L z = (z - ρ)^(k+1) * g z` near `ρ`, with `g ρ ≠ 0`.
  obtain ⟨g, hgA, hg0, hfg⟩ := (hfA ρ).analyticOrderAt_eq_natCast.mp hm
  obtain ⟨ε1, hε1, hε1U⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  obtain ⟨r, hrpos, hrA⟩ := hgA.exists_ball_analyticOnNhd
  have hgcont : ContinuousAt g ρ := hgA.continuousAt
  have hdgcont : ContinuousAt (deriv g) ρ := hgA.deriv.continuousAt
  have hgρpos : (0 : ℝ) < ‖g ρ‖ := norm_pos_iff.mpr hg0
  obtain ⟨δg, hδg, hδg'⟩ :=
    Metric.continuousAt_iff.mp hgcont (‖g ρ‖ / 2) (by linarith)
  obtain ⟨δd, hδd, hδd'⟩ :=
    Metric.continuousAt_iff.mp hdgcont (1 : ℝ) one_pos
  -- Constants along the ray: `‖deriv g / g‖ ≤ B` near `ρ`.
  set B : ℝ := (‖deriv g ρ‖ + 1) / (‖g ρ‖ / 2) with hBdef
  set δ : ℝ := min (min (min ε1 δg) δd) r with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (lt_min hε1 hδg) hδd) hrpos
  have hδε1 : δ ≤ ε1 := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδg : δ ≤ δg := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδd : δ ≤ δd := by
    rw [hδdef]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδr : δ ≤ r := by rw [hδdef]; exact min_le_right _ _
  refine ⟨k, B, δ, hδpos, ?_⟩
  intro t htpos htδ
  -- The point `s = ρ + t`.
  set s : ℂ := ρ + (t : ℂ) with hsdef
  have hs_sub : s - ρ = (t : ℂ) := by rw [hsdef]; ring
  have hs_dist : ‖s - ρ‖ = t := by
    rw [hs_sub]
    exact (RCLike.norm_ofReal t).trans (abs_of_pos htpos)
  have hs_ball1 : s ∈ Metric.ball ρ ε1 := by
    rw [Metric.mem_ball, dist_eq_norm, hs_dist]
    exact lt_of_lt_of_le htδ hδε1
  have hs_ballg : dist s ρ < δg := by
    rw [dist_eq_norm, hs_dist]; exact lt_of_lt_of_le htδ hδg
  have hs_balld : dist s ρ < δd := by
    rw [dist_eq_norm, hs_dist]; exact lt_of_lt_of_le htδ hδd
  have hs_ballr : s ∈ Metric.ball ρ r := by
    rw [Metric.mem_ball, dist_eq_norm, hs_dist]
    exact lt_of_lt_of_le htδ hδr
  -- `g s ≠ 0` and the bound `‖deriv g s / g s‖ ≤ B`.
  have hgs_ne : g s ≠ 0 := by
    have h1 := hδg' hs_ballg
    rw [dist_eq_norm] at h1
    have h2 : ‖g ρ‖ ≤ ‖g s‖ + ‖g s - g ρ‖ := by
      have h := norm_add_le (g ρ - g s) (g s)
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith [h]
    have h3 : (0:ℝ) < ‖g s‖ := by linarith [hgρpos, h1, h2]
    exact norm_pos_iff.mp h3
  have hgs_norm : ‖g ρ‖ / 2 ≤ ‖g s‖ := by
    have h1 := hδg' hs_ballg
    rw [dist_eq_norm] at h1
    have h2 : ‖g ρ‖ ≤ ‖g s‖ + ‖g s - g ρ‖ := by
      have h := norm_add_le (g ρ - g s) (g s)
      rw [sub_add_cancel, norm_sub_rev] at h
      linarith [h]
    linarith [h1, h2]
  have hdgs_norm : ‖deriv g s‖ ≤ ‖deriv g ρ‖ + 1 := by
    have h1 := hδd' hs_balld
    rw [dist_eq_norm] at h1
    calc ‖deriv g s‖ = ‖(deriv g s - deriv g ρ) + deriv g ρ‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖deriv g s - deriv g ρ‖ + ‖deriv g ρ‖ := norm_add_le _ _
      _ ≤ 1 + ‖deriv g ρ‖ := by linarith [h1]
      _ = ‖deriv g ρ‖ + 1 := by ring
  have hBbound : ‖deriv g s / g s‖ ≤ B := by
    rw [hBdef, norm_div]
    exact div_le_div₀ (by positivity : (0:ℝ) ≤ ‖deriv g ρ‖ + 1) hdgs_norm
      (by linarith : (0:ℝ) < ‖g ρ‖ / 2) hgs_norm
  -- `L s = t^(k+1) * g s` and `deriv L s = (k+1) t^k g s + t^(k+1) deriv g s`.
  have hfs : DirichletCharacter.LFunction χ s = (t : ℂ) ^ (k + 1) * g s := by
    have h := hε1U s hs_ball1
    rw [hs_sub, smul_eq_mul] at h
    exact h
  have hEqs : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      (fun z => (z - ρ) ^ (k + 1) * g z) := by
    have h : ∀ᶠ z in 𝓝 s,
        DirichletCharacter.LFunction χ z = (z - ρ) ^ (k + 1) * g z := by
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨ε1 - t, by linarith, ?_⟩
      intro z hz
      rw [Metric.mem_ball] at hz
      have hzρ : z ∈ Metric.ball ρ ε1 := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - ρ‖ = ‖(z - s) + (s - ρ)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - s‖ + ‖s - ρ‖ := norm_add_le _ _
          _ < (ε1 - t) + t := by
              rw [dist_eq_norm] at hz
              have hsd : ‖s - ρ‖ = t := hs_dist
              linarith [hz, hsd]
          _ = ε1 := by ring
      have h2 := hε1U z hzρ
      simpa [smul_eq_mul] using h2
    exact h
  have hderiv : deriv (DirichletCharacter.LFunction χ) s
      = ((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k * g s + (s - ρ) ^ (k + 1) * deriv g s := by
    have hder := hEqs.deriv_eq
    rw [hder]
    have hgA_s : AnalyticAt ℂ g s := hrA s hs_ballr
    have hpow : HasDerivAt (fun z : ℂ => (z - ρ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k) s := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (s - ρ) ^ k) (s - ρ) :=
        hasDerivAt_pow (k + 1) (s - ρ)
      have h2 : HasDerivAt (fun z : ℂ => z - ρ) (1 : ℂ) s :=
        (hasDerivAt_id s).sub_const ρ
      have h3 := h1.comp s h2
      simpa [Function.comp_def] using h3
    have hmul := hpow.mul (hgA_s.differentiableAt.hasDerivAt)
    exact hmul.deriv
  -- Hence `(L'/L)(s) = (k+1)/t + (deriv g s)/(g s)`.
  have hdiv : deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s
      = (((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s := by
    rw [hderiv, hfs, hs_sub]
    have htne : (t : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt htpos
    have htkne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k htne
    field_simp
    ring
  -- Lower bound: `‖(L'/L)(s)‖ ≥ (k+1)/t - B`.
  have hnorm_ratio : ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖ = (k + 1 : ℝ) / t := by
    rw [norm_div]
    have h1 : ‖(((k + 1 : ℕ) : ℂ))‖ = ((k + 1 : ℕ) : ℝ) := Complex.norm_natCast _
    have h2 : ‖(t : ℂ)‖ = t := (RCLike.norm_ofReal t).trans (abs_of_pos htpos)
    rw [h1, h2]
    simp only [Nat.cast_add, Nat.cast_one]
  have hge : (k + 1 : ℝ) / t - B ≤
      ‖deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s‖ := by
    rw [hdiv]
    have h1 : ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖
        ≤ ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s‖ + ‖deriv g s / g s‖ := by
      calc ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ))‖
          = ‖((((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s) - deriv g s / g s‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖(((k + 1 : ℕ) : ℂ) / (t : ℂ)) + deriv g s / g s‖ + ‖deriv g s / g s‖ :=
            norm_sub_le _ _
    rw [hnorm_ratio] at h1
    linarith [h1, hBbound]
  exact hge

/-- `log (2 + 1/ε) ≤ 3 + 2/√ε` for `0 < ε ≤ 1` (from `log x ≤ 2√x`). -/
lemma log_two_add_inv_le (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    Real.log (2 + 1 / ε) ≤ 3 + 2 * (1 / Real.sqrt ε) := by
  have h1 : (1:ℝ) ≤ 2 + 1 / ε := by
    have hpos : (0:ℝ) < 1 / ε := by positivity
    linarith
  have h2 := log_le_two_mul_sqrt h1
  have h3 : Real.sqrt (2 + 1 / ε) ≤ Real.sqrt 2 + Real.sqrt (1 / ε) := by
    have hnn : (0:ℝ) ≤ Real.sqrt 2 + Real.sqrt (1 / ε) := by positivity
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hnn,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 + 1 / ε)]
    rw [add_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 / ε)]
    have hnn2 : (0:ℝ) ≤ 2 * (Real.sqrt 2 * Real.sqrt (1 / ε)) := by positivity
    linarith
  have h4 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 3 / 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h5 : Real.sqrt (1 / ε) = 1 / Real.sqrt ε := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  calc Real.log (2 + 1 / ε) ≤ 2 * Real.sqrt (2 + 1 / ε) := h2
    _ ≤ 2 * (Real.sqrt 2 + Real.sqrt (1 / ε)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 2 * Real.sqrt 2 + 2 * (1 / Real.sqrt ε) := by rw [h5]; ring
    _ ≤ 2 * (3 / 2) + 2 * (1 / Real.sqrt ε) := by
        have h6 : 2 * Real.sqrt 2 ≤ 2 * (3 / 2) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2)
        linarith [h6]
    _ = 3 + 2 * (1 / Real.sqrt ε) := by ring

/-- The SHARP line bound is FALSE whenever `L(χ, ·)` has a zero `ρ` with
`Re ρ ≥ 1/2` (in particular under GRH, where every zero has `Re ρ = 1/2`).
Proof: along the horizontal ray `s = ρ + t` (`t > 0` real), the point lies
on the line `Re s = 1/2 + ε` with `ε = ρ.re - 1/2 + t` and `Im s = ρ.im`,
and `‖(L'/L)(s)‖ ≥ (k+1)/t - B` by `logDeriv_lower_bound_near_zero`,
while the claimed bound would give `≤ C·log(N(|ρ.im|+2))·log(2+1/ε)`.
Since `ε ≥ t`, `log(2+1/ε) ≤ 3 + 2/√t`, so the right-hand side is
`≪ 1/√t` while the left-hand side is `≫ 1/t`; choosing `t` small gives
a contradiction. The `1/ε` pole term beats the `log(1/ε)` factor — the
same obstruction as for the strip bound, one dimension lower. -/
theorem not_logDerivLineBound_of_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {ρ : ℂ} (hρ : ρ ∈ LZeros χ) (hρre : 1 / 2 ≤ ρ.re) :
    ¬ logDerivLineBound χ := by
  intro hline
  obtain ⟨C, hC, hb⟩ := hline
  obtain ⟨k, B, δ, hδpos, key⟩ := logDeriv_lower_bound_near_zero hχ hρ
  have hρre1 : ρ.re < 1 := hρ.2.2
  -- `A := C * log (N * (|ρ.im| + 2)) ≥ 0`: the `t`-independent factor.
  set A : ℝ := C * Real.log ((N : ℝ) * (|ρ.im| + 2)) with hAdef
  have hlogN0 : (0:ℝ) ≤ Real.log ((N : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_nonneg
    have hN1 : (1:ℝ) ≤ (N:ℝ) :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    calc (1:ℝ) ≤ 1 * 2 := by norm_num
      _ ≤ (N:ℝ) * (|ρ.im| + 2) :=
          mul_le_mul hN1 (by linarith [abs_nonneg ρ.im]) (by norm_num) (by linarith)
  have hA0 : 0 ≤ A := mul_nonneg hC hlogN0
  -- `E := 3A + |B| + 2A + 1 > 0`: the constant in the `√t` comparison.
  set E : ℝ := 3 * A + |B| + 2 * A + 1 with hEdef
  have hEpos : 0 < E := by
    rw [hEdef]; linarith [hA0, abs_nonneg B]
  have hk1 : (0:ℝ) < (k + 1 : ℝ) := by
    exact_mod_cast Nat.succ_pos k
  -- The approach distance `t`: small enough to stay in the ball, `≤ 1/2`,
  -- and `√t ≤ (k+1)/(2E)` so that `(3A+|B|)·t + 2A·√t < k+1`.
  set t : ℝ := min (δ / 2) (min (1 / 2) (((k + 1 : ℝ) / (2 * E)) ^ 2)) with htdef
  have htpos : 0 < t := by
    rw [htdef]
    exact lt_min (by linarith) (lt_min (by norm_num)
      (pow_pos (div_pos hk1 (by linarith)) 2))
  have htδ : t < δ := by
    rw [htdef]
    calc min (δ / 2) (min (1 / 2) (((k + 1 : ℝ) / (2 * E)) ^ 2))
        ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have ht12 : t ≤ 1 / 2 := by
    rw [htdef]
    calc min (δ / 2) (min (1 / 2) (((k + 1 : ℝ) / (2 * E)) ^ 2))
        ≤ min (1 / 2) (((k + 1 : ℝ) / (2 * E)) ^ 2) := min_le_right _ _
      _ ≤ 1 / 2 := min_le_left _ _
  have hsqrt_t : Real.sqrt t ≤ (k + 1 : ℝ) / (2 * E) := by
    have h1 : t ≤ ((k + 1 : ℝ) / (2 * E)) ^ 2 := by
      rw [htdef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : (0:ℝ) ≤ (k + 1 : ℝ) / (2 * E) := div_nonneg hk1.le (by linarith)
    calc Real.sqrt t ≤ Real.sqrt (((k + 1 : ℝ) / (2 * E)) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = (k + 1 : ℝ) / (2 * E) := Real.sqrt_sq h2
  -- `ε := ρ.re - 1/2 + t`: the line parameter of the point `s = ρ + t`.
  set ε : ℝ := ρ.re - 1 / 2 + t with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith [hρre, htpos]
  have hε1 : ε ≤ 1 := by rw [hεdef]; linarith [hρre1, ht12]
  have hεt : t ≤ ε := by rw [hεdef]; linarith [hρre]
  have hsqrt_le : 1 / Real.sqrt ε ≤ 1 / Real.sqrt t :=
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (Real.sqrt_pos.mpr htpos) (Real.sqrt_le_sqrt hεt)
  have hlogbound : Real.log (2 + 1 / ε) ≤ 3 + 2 * (1 / Real.sqrt t) := by
    have h := log_two_add_inv_le ε hεpos hε1
    have h6 : 2 * (1 / Real.sqrt ε) ≤ 2 * (1 / Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
    linarith [h, h6]
  -- The key inequality: `(k+1)/t > A·log(2+1/ε) + B`.
  have hkey : A * Real.log (2 + 1 / ε) + B < (k + 1 : ℝ) / t := by
    rw [lt_div_iff₀ htpos]
    have ht_le_sqrt : t ≤ Real.sqrt t := by
      have h1 : Real.sqrt t ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith [ht12]
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt htpos.le).symm
        _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt t := one_mul _
    have h9 : (3 * A + |B|) * t + 2 * A * Real.sqrt t < (k + 1 : ℝ) := by
      have h10 : (3 * A + |B|) * t ≤ (3 * A + |B|) * Real.sqrt t :=
        mul_le_mul_of_nonneg_left ht_le_sqrt (by positivity)
      have h11 : (3 * A + |B| + 2 * A) * Real.sqrt t ≤ (k + 1 : ℝ) / 2 := by
        have hle : 3 * A + |B| + 2 * A ≤ E := by rw [hEdef]; linarith
        have h12 : (3 * A + |B| + 2 * A) * Real.sqrt t ≤ E * ((k + 1 : ℝ) / (2 * E)) := by
          calc (3 * A + |B| + 2 * A) * Real.sqrt t ≤ E * Real.sqrt t :=
                mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
            _ ≤ E * ((k + 1 : ℝ) / (2 * E)) :=
                mul_le_mul_of_nonneg_left hsqrt_t hEpos.le
        have h13 : E * ((k + 1 : ℝ) / (2 * E)) = (k + 1 : ℝ) / 2 := by
          have hEne : E ≠ 0 := ne_of_gt hEpos
          field_simp
        linarith [h12, h13]
      linarith [h10, h11]
    have h13 : (A * Real.log (2 + 1 / ε) + B) * t
        ≤ (3 * A + |B|) * t + 2 * A * Real.sqrt t := by
      have h14 : A * Real.log (2 + 1 / ε) ≤ A * (3 + 2 * (1 / Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left hlogbound hA0
      have h15 : (A * (3 + 2 * (1 / Real.sqrt t)) + |B|) * t
          = (3 * A + |B|) * t + 2 * A * Real.sqrt t := by
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
        have hdiv : t / Real.sqrt t = Real.sqrt t := by
          rw [div_eq_iff hne]
          exact (Real.mul_self_sqrt htpos.le).symm
        calc (A * (3 + 2 * (1 / Real.sqrt t)) + |B|) * t
            = (3 * A + |B|) * t + 2 * A * (t / Real.sqrt t) := by ring
          _ = (3 * A + |B|) * t + 2 * A * Real.sqrt t := by rw [hdiv]
      calc (A * Real.log (2 + 1 / ε) + B) * t
          ≤ (A * (3 + 2 * (1 / Real.sqrt t)) + |B|) * t := by
            apply mul_le_mul_of_nonneg_right _ htpos.le
            linarith [h14, le_abs_self B]
        _ = (3 * A + |B|) * t + 2 * A * Real.sqrt t := h15
    linarith [h13, h9]
  -- The point `s = ρ + t` is `(1/2+ε) + ρ.im·I`, so the line bound applies.
  have hpoint : ρ + (t : ℂ) = (1 / 2 : ℂ) + (ε : ℂ) + (ρ.im : ℂ) * Complex.I := by
    rw [Complex.ext_iff]
    constructor
    · have e1 : (ρ + (t : ℂ)).re = ρ.re + t := by simp
      have e2 : ((1 / 2 : ℂ) + (ε : ℂ) + (ρ.im : ℂ) * Complex.I).re = 1 / 2 + ε := by simp
      rw [e1, e2, hεdef]; ring
    · have e1 : (ρ + (t : ℂ)).im = ρ.im := by simp
      have e2 : ((1 / 2 : ℂ) + (ε : ℂ) + (ρ.im : ℂ) * Complex.I).im = ρ.im := by simp
      rw [e1, e2]
  have hbound := hb ε hεpos hε1 ρ.im
  rw [← hpoint] at hbound
  have hAeq : C * Real.log ((N : ℝ) * (|ρ.im| + 2)) * Real.log (2 + 1 / ε)
      = A * Real.log (2 + 1 / ε) := by rw [hAdef]
  rw [hAeq] at hbound
  have hlow := key t htpos htδ
  linarith [hbound, hlow, hkey]


theorem norm_sq_two_add_mul_I (t : ℝ) :
    ‖(2 : ℂ) + t * Complex.I‖ ^ 2 = 4 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem norm_sq_three_add_mul_I (t : ℝ) :
    ‖(3 : ℂ) + t * Complex.I‖ ^ 2 = 9 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem sqrt_one_add_sq_le_norm_two_add_mul_I (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ ‖(2 : ℂ) + t * Complex.I‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_two_add_mul_I]
  linarith

theorem sqrt_one_add_sq_le_norm_three_add_mul_I (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ ‖(3 : ℂ) + t * Complex.I‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_three_add_mul_I]
  linarith

/-- Pointwise bound for the smoothed Perron integrand on `Re s = 2`. -/
theorem perronIntegrand_norm_le_of_re_two (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 ≤ x) {t : ℝ} :
    ‖perronIntegrand χ x (2 + t * Complex.I)‖
      ≤ logDerivBound χ * x ^ 2 * (1 + t ^ 2)⁻¹ := by
  have hx0 : (0:ℝ) < x := by linarith
  have hL := logDeriv_bound_re_two χ (s := 2 + t * Complex.I) (by simp)
  have hpow : ‖(x : ℂ) ^ (2 + t * Complex.I)‖ = x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hden : (1:ℝ) + t ^ 2 ≤ ‖(2 + t * Complex.I) * (3 + t * Complex.I)‖ := by
    have h2 := sqrt_one_add_sq_le_norm_two_add_mul_I t
    have h3 := sqrt_one_add_sq_le_norm_three_add_mul_I t
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (1:ℝ) + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := hsq.symm
      _ ≤ ‖(2:ℂ) + t * Complex.I‖ * ‖(3:ℂ) + t * Complex.I‖ :=
          mul_le_mul h2 h3 (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = ‖(2 + t * Complex.I) * (3 + t * Complex.I)‖ := (norm_mul _ _).symm
  have hdenpos : (0:ℝ) < ‖(2 + t * Complex.I) * (3 + t * Complex.I)‖ := by
    linarith [hden, show (0:ℝ) < 1 + t ^ 2 by positivity]
  unfold perronIntegrand
  rw [show (2:ℂ) + t * Complex.I + 1 = 3 + t * Complex.I from by ring]
  rw [norm_div, norm_mul, hpow, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) (2 + t * Complex.I)
      / DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * x ^ 2
      ≤ logDerivBound χ * x ^ 2 := by
    apply mul_le_mul_of_nonneg_right hL (by positivity)
  calc ‖deriv (DirichletCharacter.LFunction χ) (2 + t * Complex.I)
        / DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * x ^ 2
        / ‖(2 + t * Complex.I) * (3 + t * Complex.I)‖
      ≤ logDerivBound χ * x ^ 2 / (1 + t ^ 2) := by
        gcongr
        exact mul_nonneg (logDerivBound_nonneg χ) (by positivity)
    _ = logDerivBound χ * x ^ 2 * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]

/-- The smoothed Perron integrand is continuous on the line `Re s = 2`
(for χ ≠ 1; for χ = 1 the same holds by the ζ-differentiability, not
used here). -/
theorem continuous_perronIntegrand_re_two (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    Continuous (fun t : ℝ => perronIntegrand χ x (2 + t * Complex.I)) := by
  have hx0 : (0:ℝ) < x := by linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hL : DirichletCharacter.LFunction χ (2 + t * Complex.I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hs0 : (2:ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have hre : ((2:ℂ) + t * Complex.I).re = 0 := by rw [h]; simp
    simp at hre
  have hs1 : (2:ℂ) + t * Complex.I + 1 ≠ 0 := by
    intro h
    have hre : ((2:ℂ) + t * Complex.I + 1).re = 0 := by rw [h]; simp
    simp at hre
    norm_num at hre
  have hinner : ContinuousAt (fun t : ℝ => (2:ℂ) + t * Complex.I) t :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  have hcomp : ContinuousAt (perronIntegrand χ x ∘ (fun t : ℝ => (2:ℂ) + t * Complex.I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (2:ℂ) + t * Complex.I)
      ((differentiableAt_perronIntegrand hχ hx0 hL hs0 hs1).continuousAt) hinner
  simpa [Function.comp_def] using hcomp

/-- Integrability of the smoothed Perron integrand on `Re s = 2`. -/
theorem perronIntegrand_integrable_re_two (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    Integrable (fun t : ℝ => perronIntegrand χ x (2 + t * Complex.I)) := by
  refine Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (logDerivBound χ * x ^ 2))
    ((continuous_perronIntegrand_re_two χ hχ hx).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => perronIntegrand_norm_le_of_re_two χ hx)

/-- Generic truncation convergence for integrable functions on `ℝ`. -/
theorem intervalIntegral_trunc_tendsto_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (-(n:ℝ))..(n:ℝ), f t) Filter.atTop
      (𝓝 (∫ t : ℝ, f t)) := by
  have hbound : Integrable (fun t : ℝ => ‖f t‖) := hf.norm
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := MeasureTheory.volume)
    (fun t : ℝ => ‖f t‖)
    (F := fun n t => Set.indicator (Set.Icc (-(n:ℝ)) (n:ℝ)) f t)
    (f := f)
    (fun n => (hf.aestronglyMeasurable.indicator measurableSet_Icc))
    hbound
    (fun n => Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Icc (-(n:ℝ)) (n:ℝ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
    (Filter.Eventually.of_forall fun t => by
      apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := f t))
      filter_upwards [Filter.eventually_ge_atTop ⌈|t|⌉₊] with n hn
      have hle : |t| ≤ (n:ℝ) := le_trans (Nat.le_ceil |t|) (by exact_mod_cast hn)
      have ht : t ∈ Set.Icc (-(n:ℝ)) (n:ℝ) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [Set.indicator_of_mem ht])
  have hEq : ∀ n : ℕ, (∫ t : ℝ, Set.indicator (Set.Icc (-(n:ℝ)) (n:ℝ)) f t)
      = ∫ t : ℝ in (-(n:ℝ))..(n:ℝ), f t := by
    intro n
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le
        (neg_le_self (Nat.cast_nonneg n) : (-(n:ℝ)) ≤ (n:ℝ))]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  exact hDCT.congr (fun n => hEq n)

/-- `√(|t|+2) ≤ 2(1+t²)^{1/4}`. -/
theorem sqrt_abs_add_two_le (t : ℝ) :
    Real.sqrt (|t| + 2) ≤ 2 * (1 + t ^ 2) ^ ((1:ℝ)/4) := by
  have hB : (0:ℝ) ≤ 2 * (1 + t ^ 2) ^ ((1:ℝ)/4) := by positivity
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) hB]
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ |t| + 2)]
  have hsq : ∀ (y : ℝ) (hy : 0 ≤ y), (y ^ ((1:ℝ)/4)) ^ (2:ℕ) = y ^ ((1:ℝ)/2) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    congr 1
    norm_num
  have hRHS : (2 * (1 + t ^ 2) ^ ((1:ℝ)/4)) ^ 2
      = 4 * (1 + t ^ 2) ^ ((1:ℝ)/2) := by
    rw [mul_pow, hsq _ (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
    norm_num
  rw [hRHS]
  have hB2 : (0:ℝ) ≤ 4 * (1 + t ^ 2) ^ ((1:ℝ)/2) := by positivity
  rw [← sq_le_sq₀ (by positivity : (0:ℝ) ≤ |t| + 2) hB2]
  have hsq2 : ∀ (y : ℝ) (hy : 0 ≤ y), (y ^ ((1:ℝ)/2)) ^ (2:ℕ) = y := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy,
      show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hRHS2 : (4 * (1 + t ^ 2) ^ ((1:ℝ)/2)) ^ 2 = 16 * (1 + t ^ 2) := by
    rw [mul_pow, hsq2 _ (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
    norm_num
  rw [hRHS2]
  have h1 : 4 * |t| ≤ 2 + 2 * t ^ 2 := by
    have h := sq_nonneg (|t| - 1)
    have h2 : (|t| - 1) ^ 2 = t ^ 2 - 2 * |t| + 1 := by
      rw [sub_sq, sq_abs]; ring
    rw [h2] at h
    linarith
  have h3 : (|t| + 2) ^ 2 = t ^ 2 + 4 * |t| + 4 := by
    rw [add_sq, sq_abs]; ring
  rw [h3]
  nlinarith [sq_nonneg t]

/-- `log(|t|+2) ≤ 4(|t|+2)^{1/4}` (two applications of `log ≤ 2√`). -/
theorem log_abs_add_two_le (t : ℝ) :
    Real.log (|t| + 2) ≤ 4 * (|t| + 2) ^ ((1:ℝ)/4) := by
  have h1 : (1:ℝ) ≤ |t| + 2 := by have := abs_nonneg t; linarith
  have h3 : (1:ℝ) ≤ Real.sqrt (|t| + 2) := Real.one_le_sqrt.mpr h1
  have h4 := log_le_two_mul_sqrt h3
  rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ |t| + 2)] at h4
  have h5 : Real.sqrt (Real.sqrt (|t| + 2)) = (|t| + 2) ^ ((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |t| + 2),
      show (1/2:ℝ) * (1/2) = 1/4 by norm_num]
  rw [h5] at h4
  linarith

/-- Integrability of `(1+t²)^{-3/4}` on `ℝ` (three-piece split). -/
theorem integrable_one_add_sq_rpow_neg_three_div_four :
    Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4)) := by
  have hgcont : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4)) := by
    apply Continuous.rpow_const
    · exact continuous_const.add (continuous_pow 2)
    · intro t; exact Or.inl (by positivity)
  have hIoi : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4)) (Set.Ioi 1) := by
    have hdom : Integrable (fun t : ℝ => t ^ (-(3:ℝ)/2))
        (volume.restrict (Set.Ioi (1:ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (show (-(3:ℝ)/2) < -1 by norm_num)
        (show (0:ℝ) < 1 by norm_num)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4))
        (volume.restrict (Set.Ioi 1)) :=
      hgcont.continuousOn.aestronglyMeasurable measurableSet_Ioi
    have hpt : ∀ t : ℝ, t ∈ Set.Ioi (1:ℝ) →
        ‖(1 + t ^ 2) ^ (-(3:ℝ)/4)‖ ≤ t ^ (-(3:ℝ)/2) := by
      intro t ht
      have ht1 : (1:ℝ) < t := ht
      have hbase : (t:ℝ) ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left (by norm_num)
      have h1 : (1 + t ^ 2) ^ (-(3:ℝ)/4) ≤ (t ^ 2) ^ (-(3:ℝ)/4) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith : (0:ℝ) < t) 2) hbase
          (by norm_num)
      have h2 : (t ^ 2 : ℝ) ^ (-(3:ℝ)/4) = t ^ (-(3:ℝ)/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0:ℝ) ≤ t)]
        congr 1
        norm_num
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + t ^ 2) ^ (-(3:ℝ)/4))]
      rw [h2] at h1
      exact h1
    have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1:ℝ))),
        ‖(1 + t ^ 2) ^ (-(3:ℝ)/4)‖ ≤ t ^ (-(3:ℝ)/2) := by
      apply (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono
      intro t ht
      exact hpt t ht
    exact Integrable.mono' hdom hmeas hbound
  have hIio : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4)) (Set.Iio (-1)) := by
    have hdom : Integrable (fun x : ℝ => (fun t : ℝ => t ^ (-(3:ℝ)/2)) (-x))
        (volume.restrict (Set.Iio (-1))) := by
      have h : IntegrableOn (fun t : ℝ => t ^ (-(3:ℝ)/2)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (show (-(3:ℝ)/2) < -1 by norm_num)
          (show (0:ℝ) < 1 by norm_num)
      have h' : IntegrableOn (fun t : ℝ => t ^ (-(3:ℝ)/2)) (Set.Ioi (- -1)) := by
        simpa only [neg_neg] using h
      exact IntegrableOn.comp_neg_Iio (f := fun t : ℝ => t ^ (-(3:ℝ)/2)) (c := (-1:ℝ)) h'
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4))
        (volume.restrict (Set.Iio (-1))) :=
      hgcont.continuousOn.aestronglyMeasurable measurableSet_Iio
    have hpt2 : ∀ t : ℝ, t ∈ Set.Iio (-1) →
        ‖(1 + t ^ 2) ^ (-(3:ℝ)/4)‖ ≤ (-t) ^ (-(3:ℝ)/2) := by
      intro t ht
      have ht1 : t < (-1:ℝ) := ht
      have ht2 : (0:ℝ) < t ^ 2 := by
        have h : (0:ℝ) < (-t) ^ 2 := pow_pos (by linarith : (0:ℝ) < -t) 2
        rwa [neg_sq] at h
      have hbase : (t:ℝ) ^ 2 ≤ 1 + t ^ 2 := le_add_of_nonneg_left (by norm_num)
      have h1 : (1 + t ^ 2) ^ (-(3:ℝ)/4) ≤ (t ^ 2) ^ (-(3:ℝ)/4) :=
        Real.rpow_le_rpow_of_nonpos ht2 hbase (by norm_num)
      have h2 : (t ^ 2 : ℝ) ^ (-(3:ℝ)/4) = (-t) ^ (-(3:ℝ)/2) := by
        have h2a : (t ^ 2 : ℝ) = ((-t) ^ 2 : ℝ) := by rw [neg_sq]
        rw [h2a, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith : (0:ℝ) ≤ -t)]
        congr 1
        norm_num
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + t ^ 2) ^ (-(3:ℝ)/4))]
      rw [h2] at h1
      exact h1
    have hbound2 : ∀ᵐ t ∂(volume.restrict (Set.Iio (-1))),
        ‖(1 + t ^ 2) ^ (-(3:ℝ)/4)‖ ≤ (-t) ^ (-(3:ℝ)/2) := by
      apply (MeasureTheory.ae_restrict_mem measurableSet_Iio).mono
      intro t ht
      exact hpt2 t ht
    exact Integrable.mono' hdom hmeas hbound2
  have hIcc : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3:ℝ)/4)) (Set.Icc (-1) 1) :=
    hgcont.continuousOn.integrableOn_Icc
  have hunion : (Set.Ioi (1:ℝ) ∪ Set.Iio (-1)) ∪ Set.Icc (-1) 1 = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_Icc, Set.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      by_cases h1 : (1:ℝ) < t
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t < -1
        · exact Or.inl (Or.inr h2)
        · push Not at h1 h2
          exact Or.inr ⟨by linarith, by linarith⟩
  have hcomb := (hIoi.union hIio).union hIcc
  rw [hunion] at hcomb
  exact integrableOn_univ.mp hcomb

/-- Integrability of `log²(|t|+2)/(1+t²)` on `ℝ`. -/
theorem integrable_log_sq_div_one_add_sq :
    Integrable (fun t : ℝ => (Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by
  refine Integrable.mono'
    (integrable_one_add_sq_rpow_neg_three_div_four.const_mul 32) ?_ ?_
  · have hne1 : ∀ t : ℝ, |t| + 2 ≠ 0 := fun t => by positivity
    have hne2 : ∀ t : ℝ, (1:ℝ) + t ^ 2 ≠ 0 := fun t => by positivity
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (((continuous_abs.add continuous_const).log hne1).pow 2)
    · exact (continuous_const.add (continuous_pow 2)).inv₀ hne2
  · filter_upwards with t
    have hlognn : (0:ℝ) ≤ Real.log (|t| + 2) :=
      Real.log_nonneg (by have := abs_nonneg t; linarith)
    have hsq : (Real.log (|t| + 2)) ^ 2 ≤ 16 * Real.sqrt (|t| + 2) := by
      have h1 : (Real.log (|t| + 2)) ^ 2 ≤ (4 * (|t| + 2) ^ ((1:ℝ)/4)) ^ 2 :=
        pow_le_pow_left₀ hlognn (log_abs_add_two_le t) 2
      have h2 : (4 * (|t| + 2) ^ ((1:ℝ)/4)) ^ 2 = 16 * Real.sqrt (|t| + 2) := by
        rw [mul_pow]
        have h : ((|t| + 2) ^ ((1:ℝ)/4)) ^ (2:ℕ) = (|t| + 2) ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |t| + 2)]
          congr 1
          norm_num
        rw [h, ← Real.sqrt_eq_rpow]
        norm_num
      rw [h2] at h1
      exact h1
    have hle : (Real.log (|t| + 2)) ^ 2 ≤ 32 * (1 + t ^ 2) ^ ((1:ℝ)/4) := by
      calc (Real.log (|t| + 2)) ^ 2 ≤ 16 * Real.sqrt (|t| + 2) := hsq
        _ ≤ 16 * (2 * (1 + t ^ 2) ^ ((1:ℝ)/4)) :=
            mul_le_mul_of_nonneg_left (sqrt_abs_add_two_le t) (by norm_num)
        _ = 32 * (1 + t ^ 2) ^ ((1:ℝ)/4) := by ring
    have hfin : (Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹
        ≤ 32 * (1 + t ^ 2) ^ (-(3:ℝ)/4) := by
      have h1 : (1 + t ^ 2) ^ ((1:ℝ)/4) * (1 + t ^ 2)⁻¹
          = (1 + t ^ 2) ^ (-(3:ℝ)/4) := by
        rw [← Real.rpow_neg_one (1 + t ^ 2),
          ← Real.rpow_add (by positivity : (0:ℝ) < 1 + t ^ 2)]
        congr 1
        norm_num
      calc (Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹
          ≤ (32 * (1 + t ^ 2) ^ ((1:ℝ)/4)) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 32 * ((1 + t ^ 2) ^ ((1:ℝ)/4) * (1 + t ^ 2)⁻¹) := by ring
        _ = 32 * (1 + t ^ 2) ^ (-(3:ℝ)/4) := by rw [h1]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹)]
    exact hfin

/-! ## The `log²` integral constant and its `N`-shifted version -/

/-- The finite constant `K₀ = ∫ log²(|t|+2)/(1+t²) dt`. -/
noncomputable def logSqIntegral : ℝ :=
  ∫ t : ℝ, (Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹

theorem logSqIntegral_nonneg : 0 ≤ logSqIntegral :=
  MeasureTheory.integral_nonneg (fun t => by positivity)

omit [NeZero N] in
theorem integrable_log_sq_N_div_one_add_sq (hN : 1 ≤ N) :
    Integrable (fun t : ℝ => (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hne1 : ∀ t : ℝ, (N:ℝ) * (|t| + 2) ≠ 0 := fun t => by positivity
  have hne2 : ∀ t : ℝ, (1:ℝ) + t ^ 2 ≠ 0 := fun t => by positivity
  have hpt : ∀ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹
      ≤ 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹)
        + (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹ := by
    intro t
    have hlog : Real.log (N * (|t| + 2)) = Real.log N + Real.log (|t| + 2) :=
      Real.log_mul (by positivity : (N:ℝ) ≠ 0) (by positivity : (|t| + 2) ≠ 0)
    rw [hlog]
    have h2 : (Real.log N + Real.log (|t| + 2)) ^ 2
        ≤ 2 * (Real.log N) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log N - Real.log (|t| + 2))]
    calc (Real.log N + Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹
        ≤ (2 * (Real.log N) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2) * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹)
          + (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹ := by ring
  refine Integrable.mono'
    ((integrable_log_sq_div_one_add_sq.const_mul 2).add
      (integrable_inv_one_add_sq.const_mul (2 * (Real.log N) ^ 2))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (((continuous_const.mul (continuous_abs.add continuous_const)).log hne1).pow 2)
    · exact (continuous_const.add (continuous_pow 2)).inv₀ hne2
  · filter_upwards with t
    rw [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)]
    exact hpt t

omit [NeZero N] in
theorem integral_log_sq_N_le (hN : 2 ≤ N) :
    ∫ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹
      ≤ 2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hint := integrable_log_sq_N_div_one_add_sq (by omega : 1 ≤ N)
  have hpt : ∀ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹
      ≤ (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹
        + 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro t
    have hlog : Real.log (N * (|t| + 2)) = Real.log N + Real.log (|t| + 2) :=
      Real.log_mul (by positivity : (N:ℝ) ≠ 0) (by positivity : (|t| + 2) ≠ 0)
    rw [hlog]
    have h2 : (Real.log N + Real.log (|t| + 2)) ^ 2
        ≤ 2 * (Real.log N) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log N - Real.log (|t| + 2))]
    calc (Real.log N + Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹
        ≤ (2 * (Real.log N) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2) * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹
          + 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
  have hRHS : Integrable (fun t : ℝ => (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹
      + 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.const_mul (2 * (Real.log N) ^ 2)).add
      (integrable_log_sq_div_one_add_sq.const_mul 2)
  calc ∫ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹
      ≤ ∫ t : ℝ, (2 * (Real.log N) ^ 2) * (1 + t ^ 2)⁻¹
          + 2 * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) :=
        MeasureTheory.integral_mono hint hRHS hpt
    _ = 2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral := by
        rw [MeasureTheory.integral_add
          (integrable_inv_one_add_sq.const_mul (2 * (Real.log N) ^ 2))
          (integrable_log_sq_div_one_add_sq.const_mul 2)]
        rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq,
          MeasureTheory.integral_const_mul]
        simp only [logSqIntegral]
        ring

/-! ## The `Re s = 1/2 + ε` vertical line -/

/-- Pointwise bound for the smoothed Perron integrand on `Re s = 1/2 + ε`,
conditional on the strip bound. -/
theorem perronIntegrand_norm_le_of_re_half_eps (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) {t : ℝ} :
    ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := (1/2 + ε) + t * Complex.I with hs
  have hsre : s.re = 1/2 + ε := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 := by
    have h := hbound s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rwa [hsim] at h
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (1/2 + ε) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x), hsre]
  have hden : (1/2 : ℝ) * (1 + t ^ 2) ≤ ‖s * (s + 1)‖ := by
    have hsq1 : ‖s‖ ^ 2 = (1/2 + ε) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hsq2 : ‖s + 1‖ ^ 2 = (3/2 + ε) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have h1 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s‖ := by
      have h1a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq1]
        nlinarith [sq_nonneg ε, sq_nonneg t]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1a
    have h2 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ := by
      have h2a : (Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s + 1‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq2]
        nlinarith [sq_nonneg ε, sq_nonneg t]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp h2a
    calc (1/2 : ℝ) * (1 + t ^ 2)
        = ((1/2) * Real.sqrt (1 + t ^ 2)) * Real.sqrt (1 + t ^ 2) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * x ^ (1/2 + ε)
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/2) * (1 + t ^ 2) := by positivity
  have htarget : C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε)
        / ((1/2) * (1 + t ^ 2))
      = C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden

/-- Continuity of the smoothed Perron integrand on `Re s = 1/2 + ε`
(χ ≠ 1, GRH: `L ≠ 0` since `Re s > 1/2`). -/
theorem continuous_perronIntegrand_re_half_eps (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing) {x ε : ℝ} (hx : 1 ≤ x)
    (hε : 0 < ε) (_hε2 : ε ≤ 1) :
    Continuous (fun t : ℝ => perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
  have hx0 : (0:ℝ) < x := by linarith
  have hGRH' : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
    hGRH
  apply continuous_iff_continuousAt.mpr
  intro t
  have hL : DirichletCharacter.LFunction χ ((1/2 + ε) + t * Complex.I) ≠ 0 :=
    hGRH' N χ _ (by simp; linarith) (Or.inl hχ)
  have hs0 : (1/2 + ε : ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have hre : (((1/2 + ε : ℂ) + t * Complex.I)).re = 0 := by rw [h]; simp
    simp at hre
    linarith
  have hs1 : ((1/2 + ε : ℂ) + t * Complex.I) + 1 ≠ 0 := by
    intro h
    have hre : (((1/2 + ε : ℂ) + t * Complex.I) + 1).re = 0 := by rw [h]; simp
    simp at hre
    linarith
  have hinner : ContinuousAt (fun t : ℝ => ((1/2 + ε : ℂ) + t * Complex.I)) t :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  have hcomp : ContinuousAt (perronIntegrand χ x ∘ (fun t : ℝ => ((1/2 + ε : ℂ) + t * Complex.I))) t :=
    ContinuousAt.comp (f := fun t : ℝ => ((1/2 + ε : ℂ) + t * Complex.I))
      ((differentiableAt_perronIntegrand hχ hx0 hL hs0 hs1).continuousAt) hinner
  simpa [Function.comp_def] using hcomp

/-- Integrability of the smoothed Perron integrand on `Re s = 1/2 + ε`. -/
theorem perronIntegrand_integrable_re_half_eps (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 1 ≤ N) :
    Integrable (fun t : ℝ => perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
  have hdom : Integrable (fun t : ℝ => (C * x ^ (1/2 + ε) * 2)
      * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq hN).const_mul _
  refine Integrable.mono' hdom
    ((continuous_perronIntegrand_re_half_eps χ hχ hGRH hx hε hε2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  have hpt := perronIntegrand_norm_le_of_re_half_eps χ hC hbound hx hε hε2 (t := t)
  calc ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := hpt
    _ = (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by ring

/-- The `Re s = 1/2 + ε` vertical integral, bounded by the strip constant. -/
theorem perron_integral_bound_re_half_eps (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 2 ≤ N) :
    ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ (C * x ^ (1/2 + ε) * 2)
        * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hint := perronIntegrand_integrable_re_half_eps χ hχ hGRH hC hbound hx hε hε2
    (by omega : 1 ≤ N)
  have hdom : Integrable (fun t : ℝ => (C * x ^ (1/2 + ε) * 2)
      * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq (by omega : 1 ≤ N)).const_mul _
  have hpt : ∀ t : ℝ, ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro t
    have h := perronIntegrand_norm_le_of_re_half_eps χ hC hbound hx hε hε2 (t := t)
    calc ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
        ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := h
      _ = (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
  calc ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ ∫ t : ℝ, (C * x ^ (1/2 + ε) * 2)
          * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hpt)
    _ = (C * x ^ (1/2 + ε) * 2)
          * ∫ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹ := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (C * x ^ (1/2 + ε) * 2)
          * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) :=
        mul_le_mul_of_nonneg_left (integral_log_sq_N_le hN)
          (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
            (by norm_num))

/-! ## Horizontal estimates -/

/-- Interval-integral bound from a pointwise bound on `uIcc a b`. -/
theorem intervalIntegral_bound_of_pointwise {f : ℝ → ℂ} {M : ℝ}
    {a b : ℝ} (hab : a ≤ b) (hpt : ∀ σ ∈ Set.uIcc a b, ‖f σ‖ ≤ M) :
    ‖∫ σ : ℝ in a..b, f σ‖ ≤ (b - a) * M := by
  have hI : IntervalIntegrable (fun _ => M) volume a b := intervalIntegrable_const
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (Filter.Eventually.of_forall fun σ hσ => hpt σ (by
      rw [Set.uIcc_of_le hab]
      exact ⟨le_of_lt hσ.1, hσ.2⟩)) hI
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

/-- Pointwise bound for the smoothed Perron integrand on a horizontal line
`|Im s| = T`, `1/2 ≤ Re s ≤ 2`, conditional on the strip bound. -/
theorem perronIntegrand_norm_le_horizontal_of (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T)
    {s : ℂ} (hsre2 : 1 / 2 ≤ s.re) (hsre : s.re ≤ 2) (hsim : |s.im| = T) :
    ‖perronIntegrand χ x s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 := by
    have h := hbound s hsre2 hsre
    rwa [hsim] at h
  have hpow : ‖(x : ℂ) ^ s‖ ≤ x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) hsre
  have hden : (T:ℝ) ^ 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : T ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hsim] at h
      exact h
    have h2 : T ≤ ‖s + 1‖ := by
      have h := Complex.abs_im_le_norm (s + 1)
      have him : (s + 1).im = s.im := by simp
      rw [him, hsim] at h
      exact h
    calc (T:ℝ) ^ 2 = T * T := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith : (0:ℝ) ≤ T) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * ‖(x : ℂ) ^ s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 :=
    mul_le_mul hLbound hpow (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))
    hnum (by positivity : (0:ℝ) < T ^ 2) hden

/-- Horizontal integral bound along a path of height `T`. -/
theorem horizontal_integral_bound (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x ε T : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hT : 1 ≤ T)
    {w : ℝ → ℂ}
    (hw : ∀ σ ∈ Set.uIcc (1/2 + ε) 2, (1/2 + ε) ≤ (w σ).re ∧ (w σ).re ≤ 2 ∧ |(w σ).im| = T) :
    ‖∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (w σ)‖
      ≤ (3/2) * C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
  have hpt : ∀ σ ∈ Set.uIcc (1/2 + ε) 2, ‖perronIntegrand χ x (w σ)‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := hw σ hσ
    exact perronIntegrand_norm_le_horizontal_of χ hC hbound hx hT (by linarith) h2 h3
  have hM : (0:ℝ) ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity)) (by positivity)
  calc ‖∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (w σ)‖
      ≤ (2 - (1/2 + ε)) * (C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
        intervalIntegral_bound_of_pointwise (by linarith) hpt
    _ ≤ (3/2) * (C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ = (3/2) * C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by ring

/-- Both horizontal integrals in the contour shift tend to `0` as the
height `n → ∞`. -/
theorem horizontal_integral_tendsto_zero (χ : DirichletCharacter ℂ N)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 1 ≤ N) :
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ + (n:ℝ) * Complex.I)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ - (n:ℝ) * Complex.I)) Filter.atTop (𝓝 0) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- the dominating sequence tends to 0
  have hg0 : Filter.Tendsto (fun n : ℕ => (3/2) * C
      * (Real.log (N * (((n:ℝ) + 1) + 2))) ^ 2 * x ^ 2 / ((n:ℝ) + 1) ^ 2)
      Filter.atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => (36 * C * (N:ℝ) * x ^ 2) / ((n:ℝ) + 1))
    · intro n
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
        (by positivity)) (by positivity)
    · intro n
      set y : ℝ := (n:ℝ) + 1 with hy
      have hy1 : (1:ℝ) ≤ y := by
        have hnn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
        linarith
      have hypos : (0:ℝ) < y := by linarith
      have hNy : (1:ℝ) ≤ (N:ℝ) * (y + 2) := by
        have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
        have h2 : (1:ℝ) ≤ y + 2 := by linarith
        calc (1:ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (N:ℝ) * (y + 2) := mul_le_mul h1 h2 (by norm_num) (by linarith)
      have hlog : Real.log ((N:ℝ) * (y + 2)) ≤ 2 * Real.sqrt ((N:ℝ) * (y + 2)) :=
        log_le_two_mul_sqrt hNy
      have hlognn : (0:ℝ) ≤ Real.log ((N:ℝ) * (y + 2)) := Real.log_nonneg hNy
      have hlog2 : (Real.log ((N:ℝ) * (y + 2))) ^ 2 ≤ 4 * ((N:ℝ) * (y + 2)) := by
        have h := pow_le_pow_left₀ hlognn hlog 2
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ) * (y + 2))] at h
        linarith [h]
      have hx2 : (0:ℝ) ≤ x ^ 2 := by positivity
      have hnum : (3/2) * C * (Real.log ((N:ℝ) * (y + 2))) ^ 2 * x ^ 2
          ≤ (3/2) * C * (4 * ((N:ℝ) * (y + 2))) * x ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (by norm_num) hC)) hx2
      have hrat : (y + 2) / y ^ 2 ≤ 6 / y := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < y ^ 2)]
        have heq : (6 / y) * y ^ 2 = 6 * y := by field_simp
        rw [heq]
        linarith [hy1]
      calc (3/2) * C * (Real.log ((N:ℝ) * (y + 2))) ^ 2 * x ^ 2 / y ^ 2
          ≤ (3/2) * C * (4 * ((N:ℝ) * (y + 2))) * x ^ 2 / y ^ 2 :=
            div_le_div₀
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hC)
                (mul_nonneg (by norm_num) (mul_nonneg hNpos.le (by linarith : (0:ℝ) ≤ y + 2)))) hx2)
              hnum (pow_pos hypos 2) (le_refl _)
        _ = 6 * C * (N:ℝ) * x ^ 2 * (y + 2) / y ^ 2 := by ring
        _ = (6 * C * (N:ℝ) * x ^ 2) * ((y + 2) / y ^ 2) := by rw [mul_div_assoc]
        _ ≤ (6 * C * (N:ℝ) * x ^ 2) * (6 / y) :=
            mul_le_mul_of_nonneg_left hrat
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hNpos.le) hx2)
        _ = 36 * C * (N:ℝ) * x ^ 2 / y := by ring
    · have h := (tendsto_const_div_atTop_nhds_zero_nat (36 * C * (N:ℝ) * x ^ 2)).comp
        (Filter.tendsto_add_atTop_nat 1)
      exact Filter.Tendsto.congr (fun n => by norm_cast) h
  -- shifted integrals tend to 0 (first at height `n + 1`, then unshifted)
  have key : Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ + ((n:ℝ) + 1) * Complex.I)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ - ((n:ℝ) + 1) * Complex.I)) Filter.atTop (𝓝 0) := by
    constructor
    · apply squeeze_zero_norm _ hg0
      intro n
      exact horizontal_integral_bound χ hC hbound hx hε hε2 (by linarith : (1:ℝ) ≤ (n:ℝ) + 1)
        (w := fun σ => σ + ((n:ℝ) + 1) * Complex.I) (by
          intro σ hσ
          rw [Set.uIcc_of_le (by linarith : (1/2 + ε : ℝ) ≤ 2)] at hσ
          refine ⟨by simpa using hσ.1, by simpa using hσ.2, ?_⟩
          have him : (σ + ((n:ℝ) + 1) * Complex.I).im = (n:ℝ) + 1 := by simp
          rw [him, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)])
    · apply squeeze_zero_norm _ hg0
      intro n
      exact horizontal_integral_bound χ hC hbound hx hε hε2 (by linarith : (1:ℝ) ≤ (n:ℝ) + 1)
        (w := fun σ => σ - ((n:ℝ) + 1) * Complex.I) (by
          intro σ hσ
          rw [Set.uIcc_of_le (by linarith : (1/2 + ε : ℝ) ≤ 2)] at hσ
          refine ⟨by simpa using hσ.1, by simpa using hσ.2, ?_⟩
          have him : (σ - ((n:ℝ) + 1) * Complex.I).im = -((n:ℝ) + 1) := by simp
          rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)])
  constructor
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact Filter.Tendsto.congr (fun n => by
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]) key.1
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact Filter.Tendsto.congr (fun n => by
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]) key.2

/-! ## Off-line versions of the vertical/horizontal helpers

The same lemmas as above, but conditional on the off-line bound
(`Re s ≥ 1/2 + ε`, constant `C` depending on `ε`) instead of the false
full strip bound. The proofs are the same verbatim: the helpers only
ever apply the bound at points with `Re s ≥ 1/2 + ε`. -/

/-- Pointwise bound for the smoothed Perron integrand on `Re s = 1/2 + ε`,
conditional on the off-line bound. -/
theorem perronIntegrand_norm_le_of_re_half_eps_offLine (χ : DirichletCharacter ℂ N)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) {t : ℝ} :
    ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := (1/2 + ε) + t * Complex.I with hs
  have hsre : s.re = 1/2 + ε := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 := by
    have h := hbound s (by rw [hsre]) (by rw [hsre]; linarith)
    rwa [hsim] at h
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (1/2 + ε) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x), hsre]
  have hden : (1/2 : ℝ) * (1 + t ^ 2) ≤ ‖s * (s + 1)‖ := by
    have hsq1 : ‖s‖ ^ 2 = (1/2 + ε) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hsq2 : ‖s + 1‖ ^ 2 = (3/2 + ε) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have h1 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s‖ := by
      have h1a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq1]
        nlinarith [sq_nonneg ε, sq_nonneg t]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1a
    have h2 : Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ := by
      have h2a : (Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s + 1‖ ^ 2 := by
        rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq2]
        nlinarith [sq_nonneg ε, sq_nonneg t]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp h2a
    calc (1/2 : ℝ) * (1 + t ^ 2)
        = ((1/2) * Real.sqrt (1 + t ^ 2)) * Real.sqrt (1 + t ^ 2) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * x ^ (1/2 + ε)
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/2) * (1 + t ^ 2) := by positivity
  have htarget : C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε)
        / ((1/2) * (1 + t ^ 2))
      = C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden
/-- Integrability of the smoothed Perron integrand on `Re s = 1/2 + ε`. -/
theorem perronIntegrand_integrable_re_half_eps_offLine (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 1 ≤ N) :
    Integrable (fun t : ℝ => perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
  have hdom : Integrable (fun t : ℝ => (C * x ^ (1/2 + ε) * 2)
      * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq hN).const_mul _
  refine Integrable.mono' hdom
    ((continuous_perronIntegrand_re_half_eps χ hχ hGRH hx hε hε2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  have hpt := perronIntegrand_norm_le_of_re_half_eps_offLine χ hC hbound hx hε hε2 (t := t)
  calc ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := hpt
    _ = (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
/-- The `Re s = 1/2 + ε` vertical integral, bounded by the off-line constant. -/
theorem perron_integral_bound_re_half_eps_offLine (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 2 ≤ N) :
    ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ (C * x ^ (1/2 + ε) * 2)
        * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hint := perronIntegrand_integrable_re_half_eps_offLine χ hχ hGRH hC hbound hx hε hε2
    (by omega : 1 ≤ N)
  have hdom : Integrable (fun t : ℝ => (C * x ^ (1/2 + ε) * 2)
      * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_log_sq_N_div_one_add_sq (by omega : 1 ≤ N)).const_mul _
  have hpt : ∀ t : ℝ, ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro t
    have h := perronIntegrand_norm_le_of_re_half_eps_offLine χ hC hbound hx hε hε2 (t := t)
    calc ‖perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
        ≤ C * (Real.log (N * (|t| + 2))) ^ 2 * x ^ (1/2 + ε) * (2 * (1 + t ^ 2)⁻¹) := h
      _ = (C * x ^ (1/2 + ε) * 2) * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
  calc ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖
      ≤ ∫ t : ℝ, (C * x ^ (1/2 + ε) * 2)
          * ((Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hpt)
    _ = (C * x ^ (1/2 + ε) * 2)
          * ∫ t : ℝ, (Real.log (N * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹ := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (C * x ^ (1/2 + ε) * 2)
          * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral) :=
        mul_le_mul_of_nonneg_left (integral_log_sq_N_le hN)
          (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
            (by norm_num))
/-- Pointwise bound for the smoothed Perron integrand on a horizontal line
`|Im s| = T`, `1/2+ε ≤ Re s ≤ 2`, conditional on the off-line bound. -/
theorem perronIntegrand_norm_le_horizontal_of_offLine (χ : DirichletCharacter ℂ N)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T)
    {s : ℂ} (hsre2 : 1 / 2 + ε ≤ s.re) (hsre : s.re ≤ 2) (hsim : |s.im| = T) :
    ‖perronIntegrand χ x s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
  have hLbound : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 := by
    have h := hbound s hsre2 hsre
    rwa [hsim] at h
  have hpow : ‖(x : ℂ) ^ s‖ ≤ x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) hsre
  have hden : (T:ℝ) ^ 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : T ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hsim] at h
      exact h
    have h2 : T ≤ ‖s + 1‖ := by
      have h := Complex.abs_im_le_norm (s + 1)
      have him : (s + 1).im = s.im := by simp
      rw [him, hsim] at h
      exact h
    calc (T:ℝ) ^ 2 = T * T := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith : (0:ℝ) ≤ T) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s‖ * ‖(x : ℂ) ^ s‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 :=
    mul_le_mul hLbound hpow (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))
    hnum (by positivity : (0:ℝ) < T ^ 2) hden
/-- Horizontal integral bound along a path of height `T`. -/
theorem horizontal_integral_bound_offLine (χ : DirichletCharacter ℂ N)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x T : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hT : 1 ≤ T)
    {w : ℝ → ℂ}
    (hw : ∀ σ ∈ Set.uIcc (1/2 + ε) 2, (1/2 + ε) ≤ (w σ).re ∧ (w σ).re ≤ 2 ∧ |(w σ).im| = T) :
    ‖∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (w σ)‖
      ≤ (3/2) * C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
  have hpt : ∀ σ ∈ Set.uIcc (1/2 + ε) 2, ‖perronIntegrand χ x (w σ)‖
      ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := hw σ hσ
    exact perronIntegrand_norm_le_horizontal_of_offLine χ hC hbound hx hT h1 h2 h3
  have hM : (0:ℝ) ≤ C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity)) (by positivity)
  calc ‖∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (w σ)‖
      ≤ (2 - (1/2 + ε)) * (C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
        intervalIntegral_bound_of_pointwise (by linarith) hpt
    _ ≤ (3/2) * (C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ = (3/2) * C * (Real.log (N * (T + 2))) ^ 2 * x ^ 2 / T ^ 2 := by ring
/-- Both horizontal integrals in the contour shift tend to `0` as the
height `n → ∞`. -/
theorem horizontal_integral_tendsto_zero_offLine (χ : DirichletCharacter ℂ N)
    {C ε : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C * (Real.log (N * (|s.im| + 2))) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1) (hN : 1 ≤ N) :
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ + (n:ℝ) * Complex.I)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ - (n:ℝ) * Complex.I)) Filter.atTop (𝓝 0) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- the dominating sequence tends to 0
  have hg0 : Filter.Tendsto (fun n : ℕ => (3/2) * C
      * (Real.log (N * (((n:ℝ) + 1) + 2))) ^ 2 * x ^ 2 / ((n:ℝ) + 1) ^ 2)
      Filter.atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => (36 * C * (N:ℝ) * x ^ 2) / ((n:ℝ) + 1))
    · intro n
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
        (by positivity)) (by positivity)
    · intro n
      set y : ℝ := (n:ℝ) + 1 with hy
      have hy1 : (1:ℝ) ≤ y := by
        have hnn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
        linarith
      have hypos : (0:ℝ) < y := by linarith
      have hNy : (1:ℝ) ≤ (N:ℝ) * (y + 2) := by
        have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
        have h2 : (1:ℝ) ≤ y + 2 := by linarith
        calc (1:ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (N:ℝ) * (y + 2) := mul_le_mul h1 h2 (by norm_num) (by linarith)
      have hlog : Real.log ((N:ℝ) * (y + 2)) ≤ 2 * Real.sqrt ((N:ℝ) * (y + 2)) :=
        log_le_two_mul_sqrt hNy
      have hlognn : (0:ℝ) ≤ Real.log ((N:ℝ) * (y + 2)) := Real.log_nonneg hNy
      have hlog2 : (Real.log ((N:ℝ) * (y + 2))) ^ 2 ≤ 4 * ((N:ℝ) * (y + 2)) := by
        have h := pow_le_pow_left₀ hlognn hlog 2
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ) * (y + 2))] at h
        linarith [h]
      have hx2 : (0:ℝ) ≤ x ^ 2 := by positivity
      have hnum : (3/2) * C * (Real.log ((N:ℝ) * (y + 2))) ^ 2 * x ^ 2
          ≤ (3/2) * C * (4 * ((N:ℝ) * (y + 2))) * x ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (by norm_num) hC)) hx2
      have hrat : (y + 2) / y ^ 2 ≤ 6 / y := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < y ^ 2)]
        have heq : (6 / y) * y ^ 2 = 6 * y := by field_simp
        rw [heq]
        linarith [hy1]
      calc (3/2) * C * (Real.log ((N:ℝ) * (y + 2))) ^ 2 * x ^ 2 / y ^ 2
          ≤ (3/2) * C * (4 * ((N:ℝ) * (y + 2))) * x ^ 2 / y ^ 2 :=
            div_le_div₀
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hC)
                (mul_nonneg (by norm_num) (mul_nonneg hNpos.le (by linarith : (0:ℝ) ≤ y + 2)))) hx2)
              hnum (pow_pos hypos 2) (le_refl _)
        _ = 6 * C * (N:ℝ) * x ^ 2 * (y + 2) / y ^ 2 := by ring
        _ = (6 * C * (N:ℝ) * x ^ 2) * ((y + 2) / y ^ 2) := by rw [mul_div_assoc]
        _ ≤ (6 * C * (N:ℝ) * x ^ 2) * (6 / y) :=
            mul_le_mul_of_nonneg_left hrat
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hNpos.le) hx2)
        _ = 36 * C * (N:ℝ) * x ^ 2 / y := by ring
    · have h := (tendsto_const_div_atTop_nhds_zero_nat (36 * C * (N:ℝ) * x ^ 2)).comp
        (Filter.tendsto_add_atTop_nat 1)
      exact Filter.Tendsto.congr (fun n => by norm_cast) h
  -- shifted integrals tend to 0 (first at height `n + 1`, then unshifted)
  have key : Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ + ((n:ℝ) + 1) * Complex.I)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ => ∫ σ : ℝ in (1/2 + ε)..2,
        perronIntegrand χ x (σ - ((n:ℝ) + 1) * Complex.I)) Filter.atTop (𝓝 0) := by
    constructor
    · apply squeeze_zero_norm _ hg0
      intro n
      exact horizontal_integral_bound_offLine χ hC hbound hx hε hε2 (by linarith : (1:ℝ) ≤ (n:ℝ) + 1)
        (w := fun σ => σ + ((n:ℝ) + 1) * Complex.I) (by
          intro σ hσ
          rw [Set.uIcc_of_le (by linarith : (1/2 + ε : ℝ) ≤ 2)] at hσ
          refine ⟨by simpa using hσ.1, by simpa using hσ.2, ?_⟩
          have him : (σ + ((n:ℝ) + 1) * Complex.I).im = (n:ℝ) + 1 := by simp
          rw [him, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)])
    · apply squeeze_zero_norm _ hg0
      intro n
      exact horizontal_integral_bound_offLine χ hC hbound hx hε hε2 (by linarith : (1:ℝ) ≤ (n:ℝ) + 1)
        (w := fun σ => σ - ((n:ℝ) + 1) * Complex.I) (by
          intro σ hσ
          rw [Set.uIcc_of_le (by linarith : (1/2 + ε : ℝ) ≤ 2)] at hσ
          refine ⟨by simpa using hσ.1, by simpa using hσ.2, ?_⟩
          have him : (σ - ((n:ℝ) + 1) * Complex.I).im = -((n:ℝ) + 1) := by simp
          rw [him, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)])
  constructor
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact Filter.Tendsto.congr (fun n => by
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]) key.1
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact Filter.Tendsto.congr (fun n => by
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]) key.2

/-! ## Assembly: the smoothed bound conditional on the strip bound -/

/-- The smoothed explicit bound, χ ≠ 1, conditional on the `(L'/L)` strip
bound. Stated for `‖chebPsiSmooth χ x‖` (rather than `‖ψ_smooth − mainTermSmooth‖`)
because `mainTermSmooth` is defined in `Spec.lean`, which this file must not
import (cycle); `mainTermSmooth χ x = 0` for χ ≠ 1, so the Spec wiring
rewrites it to `0` and applies this. The χ = 1 case (ζ pole subtraction)
is a separate sub-case and is NOT covered here. -/
theorem smoothed_explicit_bound_of_logDeriv_bound (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing) (hL : logDerivStripBound χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 2 := by
  obtain ⟨CL, hCL, hbound⟩ := hL
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨max ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
    (Real.exp 1 / (Real.log 2) ^ 2),
    le_trans (by positivity : (0:ℝ) ≤ Real.exp 1 / (Real.log 2) ^ 2) (le_max_right _ _), ?_⟩
  intro x hx
  have hlogNx : Real.log 2 ≤ Real.log ((N:ℝ) * x) := by
    have h1 : (2:ℝ) ≤ (N:ℝ) * x := by
      calc (2:ℝ) = 2 * 1 := by norm_num
        _ ≤ (N:ℝ) * x := mul_le_mul (by exact_mod_cast hN2) hx (by norm_num) (by linarith)
    exact Real.log_le_log (by norm_num) h1
  have hlogN : (0:ℝ) ≤ Real.log N := Real.log_nonneg hN1
  have hlogNle : Real.log N ≤ Real.log ((N:ℝ) * x) :=
    Real.log_le_log (by positivity) (by
      calc (N:ℝ) = (N:ℝ) * 1 := by ring
        _ ≤ (N:ℝ) * x := mul_le_mul_of_nonneg_left hx (by positivity))
  have hsqN : (Real.log N) ^ 2 ≤ (Real.log ((N:ℝ) * x)) ^ 2 :=
    pow_le_pow_left₀ hlogN hlogNle 2
  have hK0le : logSqIntegral / Real.pi
      ≤ (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 := by
    have h1 : (Real.log 2) ^ 2 ≤ (Real.log ((N:ℝ) * x)) ^ 2 :=
      pow_le_pow_left₀ hlog2pos.le hlogNx 2
    calc logSqIntegral / Real.pi
        = (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log 2) ^ 2 := by
          field_simp
      _ ≤ (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1
            (div_nonneg logSqIntegral_nonneg (by positivity))
  by_cases hxsmall : x ≤ Real.exp 1
  · -- small x: `‖ψ‖ ≤ x log x ≤ e`, and `√x·(log Nx)² ≥ (log 2)²`
    have hcheb := chebPsiSmooth_norm_le χ hx
    have h1 : x * Real.log x ≤ Real.exp 1 := by
      have hlogx : Real.log x ≤ 1 := by
        have h : Real.log x ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by linarith : (0:ℝ) < x) hxsmall
        rwa [Real.log_exp] at h
      calc x * Real.log x ≤ Real.exp 1 * 1 := by
            apply mul_le_mul hxsmall hlogx (Real.log_nonneg hx) (by positivity)
        _ = Real.exp 1 := by ring
    have h2 : (Real.log 2) ^ 2 ≤ Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2 := by
      have hsqrt : (1:ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
      have hlog : (Real.log 2) ^ 2 ≤ (Real.log ((N:ℝ) * x)) ^ 2 :=
        pow_le_pow_left₀ hlog2pos.le hlogNx 2
      calc (Real.log 2) ^ 2 = 1 * (Real.log 2) ^ 2 := by ring
        _ ≤ Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2 :=
            mul_le_mul hsqrt hlog (sq_nonneg _) (Real.sqrt_nonneg _)
    calc ‖chebPsiSmooth χ x‖
        ≤ Real.exp 1 := le_trans hcheb h1
      _ = (Real.exp 1 / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hlog2pos))]
      _ ≤ (Real.exp 1 / (Real.log 2) ^ 2) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ max ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 2) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2 := by ring
  · -- large x: `e < x`, contour shift with `ε = 1 / log x`
    push Not at hxsmall
    have hlogx : (1:ℝ) < Real.log x := by
      have h1 : Real.log (Real.exp 1) < Real.log x :=
        Real.log_lt_log (by positivity) hxsmall
      rwa [Real.log_exp] at h1
    set ε : ℝ := 1 / Real.log x with hεdef
    have hε : 0 < ε := by
      rw [hεdef]
      exact one_div_pos.mpr (by linarith : (0:ℝ) < Real.log x)
    have hε2 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by linarith : (0:ℝ) < Real.log x)]
      linarith
    have hrect : ∀ n : ℕ, 1 ≤ n →
        (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I))
          - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
          + Complex.I • (∫ t : ℝ in (-(n:ℝ))..(n:ℝ), perronIntegrand χ x (2 + t * Complex.I))
          - Complex.I • (∫ t : ℝ in (-(n:ℝ))..(n:ℝ), perronIntegrand χ x ((1/2 + ε) + t * Complex.I))
          = 0 := fun n hn => contourShift_rect_smooth χ hχ hGRH hx hε hε2 (by exact_mod_cast hn)
    have hA : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
        perronIntegrand χ x (2 + t * Complex.I)) Filter.atTop
        (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))) :=
      (intervalIntegral_trunc_tendsto_of_integrable
        (perronIntegrand_integrable_re_two χ hχ hx)).const_smul Complex.I
    have hB : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
        perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) Filter.atTop
        (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I))) :=
      (intervalIntegral_trunc_tendsto_of_integrable
        (perronIntegrand_integrable_re_half_eps χ hχ hGRH hCL hbound hx hε hε2
          (by omega : 1 ≤ N))).const_smul Complex.I
    have hH : Filter.Tendsto (fun n : ℕ =>
        (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
          - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I)))
        Filter.atTop (𝓝 0) := by
      have htop := (horizontal_integral_tendsto_zero χ hCL hbound hx hε hε2
        (by omega : 1 ≤ N)).1
      have hbot := (horizontal_integral_tendsto_zero χ hCL hbound hx hε hε2
        (by omega : 1 ≤ N)).2
      simpa using htop.sub hbot
    have hEqInt : (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
        = (∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
      have hlim : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
          perronIntegrand χ x (2 + t * Complex.I)) Filter.atTop
          (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I))) := by
        have hEq : (fun n : ℕ => (Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
            perronIntegrand χ x ((1/2 + ε) + t * Complex.I))
            + ((∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
              - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I))))
            =ᶠ[Filter.atTop] (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
            perronIntegrand χ x (2 + t * Complex.I)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hr := hrect n hn
          linear_combination -hr
        have hlim' := (hB.add hH).congr' hEq
        simpa using hlim'
      have huniq := tendsto_nhds_unique hA hlim
      have hI : Complex.I * (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
          = Complex.I * (∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
        simpa [smul_eq_mul] using huniq
      exact mul_left_cancel₀ Complex.I_ne_zero hI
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
    have hboundInt := perron_integral_bound_re_half_eps χ hχ hGRH hCL hbound hx hε hε2 hN2
    have hxeps : x ^ (1/2 + ε) = Real.sqrt x * Real.exp 1 := by
      rw [Real.rpow_add (by linarith : (0:ℝ) < x) (1/2) ε, ← Real.sqrt_eq_rpow]
      congr 1
      rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < x) ε]
      congr 1
      rw [hεdef, mul_one_div, div_self (ne_of_gt (by linarith : (0:ℝ) < Real.log x))]
    calc ‖chebPsiSmooth χ x‖
        = ‖(1 / (2 * Real.pi)) * ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖ := by
          rw [hpsi, hEqInt]
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖ := by
          have hnn : (0:ℝ) < 1 / (2 * Real.pi) := by positivity
          rw [norm_mul]
          congr 1
          rw [show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by norm_cast]
          exact (RCLike.norm_ofReal (1 / (2 * Real.pi))).trans (abs_of_pos hnn)
      _ ≤ (1 / (2 * Real.pi)) * ((CL * x ^ (1/2 + ε) * 2)
            * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral)) :=
          mul_le_mul_of_nonneg_left hboundInt (by positivity)
      _ = (2 * CL * Real.exp 1) * Real.sqrt x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi) := by
          rw [hxeps]
          field_simp
      _ ≤ (2 * CL * Real.exp 1) * Real.sqrt x
            * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Real.log N) ^ 2 + logSqIntegral / Real.pi
              ≤ (Real.log ((N:ℝ) * x)) ^ 2
                + (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 :=
                add_le_add hsqN hK0le
            _ = (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 := by ring
      _ = ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2) := by ring
      _ ≤ max ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 2) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max ((2 * CL * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 2 := by ring

/-- The smoothed explicit bound, χ ≠ 1, conditional on the UNIFORM
off-line `(L'/L)` bound (constant `C₀/ε` on `Re s ≥ 1/2 + ε`).
Exponent 3: the `1/ε = log x` factor from the off-line constant costs one
extra `log(Nx)` against the `√x·(log Nx)²` of the strip-bound version.
Stated for `‖chebPsiSmooth χ x‖` (rather than `‖ψ_smooth − mainTermSmooth‖`)
because `mainTermSmooth` is defined in `Spec.lean`, which this file must not
import (cycle); `mainTermSmooth χ x = 0` for χ ≠ 1, so the Spec wiring
rewrites it to `0` and applies this. The χ = 1 case (ζ pole subtraction)
is a separate sub-case and is NOT covered here. -/
theorem smoothed_explicit_bound_of_logDeriv_bound_offLine (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hL : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ (C₀ / ε) * (Real.log (N * (|s.im| + 2))) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 3 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨max ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
    (Real.exp 1 / (Real.log 2) ^ 3),
    le_trans (by positivity : (0:ℝ) ≤ Real.exp 1 / (Real.log 2) ^ 3) (le_max_right _ _), ?_⟩
  intro x hx
  have hlogNx : Real.log 2 ≤ Real.log ((N:ℝ) * x) := by
    have h1 : (2:ℝ) ≤ (N:ℝ) * x := by
      calc (2:ℝ) = 2 * 1 := by norm_num
        _ ≤ (N:ℝ) * x := mul_le_mul (by exact_mod_cast hN2) hx (by norm_num) (by linarith)
    exact Real.log_le_log (by norm_num) h1
  have hlogN : (0:ℝ) ≤ Real.log N := Real.log_nonneg hN1
  have hlogNle : Real.log N ≤ Real.log ((N:ℝ) * x) :=
    Real.log_le_log (by positivity) (by
      calc (N:ℝ) = (N:ℝ) * 1 := by ring
        _ ≤ (N:ℝ) * x := mul_le_mul_of_nonneg_left hx (by positivity))
  have hsqN : (Real.log N) ^ 2 ≤ (Real.log ((N:ℝ) * x)) ^ 2 :=
    pow_le_pow_left₀ hlogN hlogNle 2
  have hK0le : logSqIntegral / Real.pi
      ≤ (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 := by
    have h1 : (Real.log 2) ^ 2 ≤ (Real.log ((N:ℝ) * x)) ^ 2 :=
      pow_le_pow_left₀ hlog2pos.le hlogNx 2
    calc logSqIntegral / Real.pi
        = (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log 2) ^ 2 := by
          field_simp
      _ ≤ (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1
            (div_nonneg logSqIntegral_nonneg (by positivity))
  by_cases hxsmall : x ≤ Real.exp 1
  · -- small x: `‖ψ‖ ≤ x log x ≤ e`, and `√x·(log Nx)² ≥ (log 2)²`
    have hcheb := chebPsiSmooth_norm_le χ hx
    have h1 : x * Real.log x ≤ Real.exp 1 := by
      have hlogx : Real.log x ≤ 1 := by
        have h : Real.log x ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by linarith : (0:ℝ) < x) hxsmall
        rwa [Real.log_exp] at h
      calc x * Real.log x ≤ Real.exp 1 * 1 := by
            apply mul_le_mul hxsmall hlogx (Real.log_nonneg hx) (by positivity)
        _ = Real.exp 1 := by ring
    have h2 : (Real.log 2) ^ 3 ≤ Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3 := by
      have hsqrt : (1:ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
      have hlog : (Real.log 2) ^ 3 ≤ (Real.log ((N:ℝ) * x)) ^ 3 :=
        pow_le_pow_left₀ hlog2pos.le hlogNx 3
      calc (Real.log 2) ^ 3 = 1 * (Real.log 2) ^ 3 := by ring
        _ ≤ Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3 :=
            mul_le_mul hsqrt hlog
              (pow_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) 3)
              (Real.sqrt_nonneg _)
    calc ‖chebPsiSmooth χ x‖
        ≤ Real.exp 1 := le_trans hcheb h1
      _ = (Real.exp 1 / (Real.log 2) ^ 3) * (Real.log 2) ^ 3 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hlog2pos))]
      _ ≤ (Real.exp 1 / (Real.log 2) ^ 3) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ max ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 3) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3) := by
          apply mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (Real.sqrt_nonneg _)
              (pow_nonneg (le_trans hlog2pos.le hlogNx) 3))
      _ = max ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 3) * Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3 := by ring
  · -- large x: `e < x`, contour shift with `ε = 1 / log x`
    push Not at hxsmall
    have hlogx : (1:ℝ) < Real.log x := by
      have h1 : Real.log (Real.exp 1) < Real.log x :=
        Real.log_lt_log (by positivity) hxsmall
      rwa [Real.log_exp] at h1
    set ε : ℝ := 1 / Real.log x with hεdef
    have hε : 0 < ε := by
      rw [hεdef]
      exact one_div_pos.mpr (by linarith : (0:ℝ) < Real.log x)
    have hε2 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by linarith : (0:ℝ) < Real.log x)]
      linarith
    have hbound := hL ε hε hε2
    have hCL : (0:ℝ) ≤ C₀ / ε := div_nonneg hC₀ hε.le
    have _hεne : ε ≠ 0 := ne_of_gt hε
    have hrect : ∀ n : ℕ, 1 ≤ n →
        (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I))
          - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
          + Complex.I • (∫ t : ℝ in (-(n:ℝ))..(n:ℝ), perronIntegrand χ x (2 + t * Complex.I))
          - Complex.I • (∫ t : ℝ in (-(n:ℝ))..(n:ℝ), perronIntegrand χ x ((1/2 + ε) + t * Complex.I))
          = 0 := fun n hn => contourShift_rect_smooth χ hχ hGRH hx hε hε2 (by exact_mod_cast hn)
    have hA : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
        perronIntegrand χ x (2 + t * Complex.I)) Filter.atTop
        (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))) :=
      (intervalIntegral_trunc_tendsto_of_integrable
        (perronIntegrand_integrable_re_two χ hχ hx)).const_smul Complex.I
    have hB : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
        perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) Filter.atTop
        (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I))) :=
      (intervalIntegral_trunc_tendsto_of_integrable
        (perronIntegrand_integrable_re_half_eps_offLine χ hχ hGRH hCL hbound hx hε hε2
          (by omega : 1 ≤ N))).const_smul Complex.I
    have hH : Filter.Tendsto (fun n : ℕ =>
        (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
          - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I)))
        Filter.atTop (𝓝 0) := by
      have htop := (horizontal_integral_tendsto_zero_offLine χ hCL hbound hx hε hε2
        (by omega : 1 ≤ N)).1
      have hbot := (horizontal_integral_tendsto_zero_offLine χ hCL hbound hx hε hε2
        (by omega : 1 ≤ N)).2
      simpa using htop.sub hbot
    have hEqInt : (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
        = (∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
      have hlim : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
          perronIntegrand χ x (2 + t * Complex.I)) Filter.atTop
          (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I))) := by
        have hEq : (fun n : ℕ => (Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
            perronIntegrand χ x ((1/2 + ε) + t * Complex.I))
            + ((∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ + (n:ℝ) * Complex.I))
              - (∫ σ : ℝ in (1/2 + ε)..2, perronIntegrand χ x (σ - (n:ℝ) * Complex.I))))
            =ᶠ[Filter.atTop] (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(n:ℝ))..(n:ℝ),
            perronIntegrand χ x (2 + t * Complex.I)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hr := hrect n hn
          linear_combination -hr
        have hlim' := (hB.add hH).congr' hEq
        simpa using hlim'
      have huniq := tendsto_nhds_unique hA hlim
      have hI : Complex.I * (∫ t : ℝ, perronIntegrand χ x (2 + t * Complex.I))
          = Complex.I * (∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)) := by
        simpa [smul_eq_mul] using huniq
      exact mul_left_cancel₀ Complex.I_ne_zero hI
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
    have hboundInt := perron_integral_bound_re_half_eps_offLine χ hχ hGRH hCL hbound hx hε hε2 hN2
    have hxeps : x ^ (1/2 + ε) = Real.sqrt x * Real.exp 1 := by
      rw [Real.rpow_add (by linarith : (0:ℝ) < x) (1/2) ε, ← Real.sqrt_eq_rpow]
      congr 1
      rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < x) ε]
      congr 1
      rw [hεdef, mul_one_div, div_self (ne_of_gt (by linarith : (0:ℝ) < Real.log x))]
    calc ‖chebPsiSmooth χ x‖
        = ‖(1 / (2 * Real.pi)) * ∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖ := by
          rw [hpsi, hEqInt]
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, perronIntegrand χ x ((1/2 + ε) + t * Complex.I)‖ := by
          have hnn : (0:ℝ) < 1 / (2 * Real.pi) := by positivity
          rw [norm_mul]
          congr 1
          rw [show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by norm_cast]
          exact (RCLike.norm_ofReal (1 / (2 * Real.pi))).trans (abs_of_pos hnn)
      _ ≤ (1 / (2 * Real.pi)) * (((C₀ / ε) * x ^ (1/2 + ε) * 2)
            * (2 * Real.pi * (Real.log N) ^ 2 + 2 * logSqIntegral)) :=
          mul_le_mul_of_nonneg_left hboundInt (by positivity)
      _ = (2 * (C₀ / ε) * Real.exp 1) * Real.sqrt x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi) := by
          rw [hxeps]
          field_simp
      _ = (2 * C₀ * Real.exp 1) * Real.sqrt x * Real.log x
            * ((Real.log N) ^ 2 + logSqIntegral / Real.pi) := by
          have hεinv : (1:ℝ) / ε = Real.log x := by rw [hεdef, one_div_one_div]
          rw [show (2 * (C₀ / ε) * Real.exp 1) = (2 * C₀ * Real.exp 1) * (1 / ε) by ring, hεinv]
          ring
      _ ≤ (2 * C₀ * Real.exp 1) * Real.sqrt x * Real.log ((N:ℝ) * x)
            * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2) := by
          have hlogxle : Real.log x ≤ Real.log ((N:ℝ) * x) :=
            Real.log_le_log (by linarith : (0:ℝ) < x) (by
              calc x = 1 * x := (one_mul x).symm
                _ ≤ (N:ℝ) * x := mul_le_mul_of_nonneg_right hN1 (by linarith))
          have hK : (Real.log N) ^ 2 + logSqIntegral / Real.pi
              ≤ (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 := by
            calc (Real.log N) ^ 2 + logSqIntegral / Real.pi
                ≤ (Real.log ((N:ℝ) * x)) ^ 2
                  + (logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 :=
                  add_le_add hsqN hK0le
              _ = (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2 := by ring
          have hinner : Real.sqrt x * Real.log x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi)
              ≤ Real.sqrt x * Real.log ((N:ℝ) * x)
                * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2) := by
            calc Real.sqrt x * Real.log x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi)
                ≤ Real.sqrt x * Real.log ((N:ℝ) * x) * ((Real.log N) ^ 2 + logSqIntegral / Real.pi) := by
                  apply mul_le_mul_of_nonneg_right _ _
                  · exact mul_le_mul_of_nonneg_left hlogxle (Real.sqrt_nonneg _)
                  · exact add_nonneg (sq_nonneg _)
                      (div_nonneg logSqIntegral_nonneg Real.pi_pos.le)
              _ ≤ Real.sqrt x * Real.log ((N:ℝ) * x)
                    * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hK
                    (mul_nonneg (Real.sqrt_nonneg _)
                      (le_trans hlog2pos.le hlogNx))
          calc (2 * C₀ * Real.exp 1) * Real.sqrt x * Real.log x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi)
              = (2 * C₀ * Real.exp 1) * (Real.sqrt x * Real.log x * ((Real.log N) ^ 2 + logSqIntegral / Real.pi)) := by ring
            _ ≤ (2 * C₀ * Real.exp 1) * (Real.sqrt x * Real.log ((N:ℝ) * x) * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = (2 * C₀ * Real.exp 1) * Real.sqrt x * Real.log ((N:ℝ) * x) * ((1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)) * (Real.log ((N:ℝ) * x)) ^ 2) := by ring
      _ = ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3) := by ring
      _ ≤ max ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 3) * (Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (Real.sqrt_nonneg _)
              (pow_nonneg (le_trans hlog2pos.le hlogNx) 3))
      _ = max ((2 * C₀ * Real.exp 1) * (1 + logSqIntegral / (Real.pi * (Real.log 2) ^ 2)))
            (Real.exp 1 / (Real.log 2) ^ 3) * Real.sqrt x * (Real.log ((N:ℝ) * x)) ^ 3 := by ring

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.boundary_rect_inv_sub_eq_two_pi_I
#print axioms ExplicitFormulaCore.logDeriv_bound_re_two
#print axioms ExplicitFormulaCore.contourShift_rect_smooth
#print axioms ExplicitFormulaCore.perronIntegrand_integrable_re_two
#print axioms ExplicitFormulaCore.intervalIntegral_trunc_tendsto_of_integrable
#print axioms ExplicitFormulaCore.integrable_one_add_sq_rpow_neg_three_div_four
#print axioms ExplicitFormulaCore.integrable_log_sq_div_one_add_sq
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_of_logDeriv_bound
#print axioms ExplicitFormulaCore.horizontal_integral_tendsto_zero
#print axioms ExplicitFormulaCore.perron_integral_bound_re_half_eps
#print axioms ExplicitFormulaCore.perronIntegrand_integrable_re_half_eps
#print axioms ExplicitFormulaCore.integral_log_sq_N_le
#print axioms ExplicitFormulaCore.intervalIntegral_bound_of_pointwise
#print axioms ExplicitFormulaCore.not_logDerivStripBound_of_zero
#print axioms ExplicitFormulaCore.logDeriv_bound_of_three_half_le_re
#print axioms ExplicitFormulaCore.logDerivBoundThreeHalf_nonneg
#print axioms ExplicitFormulaCore.logDerivStripBoundOffLine_of_logDerivStripBound
#print axioms ExplicitFormulaCore.logDeriv_lower_bound_near_zero
#print axioms ExplicitFormulaCore.not_logDerivLineBound_of_zero
#print axioms ExplicitFormulaCore.perronIntegrand_norm_le_of_re_half_eps_offLine
#print axioms ExplicitFormulaCore.perronIntegrand_integrable_re_half_eps_offLine
#print axioms ExplicitFormulaCore.perron_integral_bound_re_half_eps_offLine
#print axioms ExplicitFormulaCore.perronIntegrand_norm_le_horizontal_of_offLine
#print axioms ExplicitFormulaCore.horizontal_integral_bound_offLine
#print axioms ExplicitFormulaCore.horizontal_integral_tendsto_zero_offLine
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_of_logDeriv_bound_offLine
