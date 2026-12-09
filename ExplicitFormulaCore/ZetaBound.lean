import ExplicitFormulaCore.SmoothedBound

/-!
# The χ = 1 gaps for the explicit-formula core (3CORE-2, ζ burner, Dec 9, 2026)

Status: **reduction + proved sub-lemmas, NOT the full gaps** (see the trace
`research/E-TRACE-ZETA.md`). The two target defs live in
`ExplicitFormulaCore/SmoothedBound.lean`:
`zetaLogDerivOffLineBound` (pole-subtracted off-line bound for ζ) and
`zetaSmoothedAssemblyGap` (the ζ contour-shift assembly). Both are TRUE as
stated (sanity-checked in the trace); neither is proved here. What IS proved
here (all exit 0, standard axioms only):

* (Z1) `gamma_norm_le_poly_of_re_le_three` — a polynomial Gamma bound for
  `1 ≤ Re w ≤ 3`: `‖Γ w‖ ≤ 2 * (‖w‖ + 2)^2`. The repo's shift bound
  `gamma_norm_le_of_one_le_re` gives `2 * (3R)^R` (exponential in `R`),
  useless for a polynomial sup bound; the point here is that for bounded
  `Re w` only `n ≤ 2` shifts are needed, so the product has at most two
  factors.
* (Z2) `zetaXi_norm_le_wide` — the ζ analogue of the convexity bound (B2),
  for the entire function `zetaXi`: `‖zetaXi z‖ ≤ 200 * (|Im z| + 2)^4`
  for `-1 ≤ Re z ≤ 9/2`. On the strip it is the proved
  `completedRiemannZeta₀_norm_le_strip` (constant) times the polynomial
  prefactor `z(z-1)`; for `Re z > 2` it is (Z1) plus the Dirichlet-series
  bound `‖ζ z‖ ≤ π²/6`.
* (Z3) `interval_zero_count_zetaXi` — the short-interval zero count for ζ:
  the multiplicity-weighted number of `zetaXi`-zeros in the disc of radius
  `2` about `2 + it` is `O(log (|t| + 2))`, via Jensen
  (`AnalyticOnNhd.sum_divisor_le`) from (Z2) and `zetaXi_two_ne_zero`.
  This is the shell count the differentiated Poisson–Jensen zero sum needs.
* (Z4) `zetaXi_logDeriv_eq` — the transfer identity, for `s ≠ 0, 1` with
  `ζ s ≠ 0` (then `zetaXi s ≠ 0` follows from the factorisation):
  `deriv zetaXi s / zetaXi s = 1/s + 1/(s-1) + (Γℝ'/Γℝ) s + (ζ'/ζ) s`,
  hence `ζ'/ζ + 1/(s-1) = (zetaXi'/zetaXi) - 1/s - (Γℝ'/Γℝ)`.
* (Z5) `gammaR_logDeriv_bound` — `‖(Γℝ'/Γℝ) s‖ ≤ C * log (|s.im| + 2)`
  on `1/2 ≤ Re s ≤ 2`, from `Gammaℝ_logDeriv_eq` and the digamma bound.
* (Z6) `zetaLogDerivOffLineBound_of_zetaXiLogDerivBound` — the reduction:
  the pole-subtracted bound for ζ follows from the same-shaped bound for
  `zetaXi` (stated as `zetaXiLogDerivOffLineBound`), plus (Z5) and the
  `s = 1` point (where Mathlib's `ζ 1 ≠ 0` and `1/(s-1) = 0` by `inv_zero`).

The remaining blocker for the pole-subtracted bound is exactly
`zetaXiLogDerivOffLineBound`: the differentiated Poisson–Jensen assembly
for `zetaXi` (small disc + big disc, as in `LogDeriv.lean` for `L`),
whose inputs (Z2) and (Z3) are now proved here. The assembly gap
`zetaSmoothedAssemblyGap` is NOT a corollary of the off-line bound by the
existing contour-shift route (that route loses a `log`, giving exponent 3,
not 2 — see the trace); its proof needs the residue/zero-sum route, and
the proved residue limit `perronIntegrand_residue_one` (Z7) is the first
step: `(s - 1) * perronIntegrand 1 x s → x / 2` as `s → 1`.

No file other than this one is touched. Nothing here is a `sorry`.
-/

open scoped Topology
open scoped ComplexConjugate

namespace ExplicitFormulaCore

/-- (Z1) Polynomial Gamma bound for bounded real part: for `1 ≤ Re w ≤ 3`,
`‖Γ w‖ ≤ 2 * (‖w‖ + 2)^2`. Only `⌊Re w - 1⌋₊ ≤ 2` shifts are needed, so the
shift product has at most two factors, each `≤ ‖w‖ + 2`. -/
theorem gamma_norm_le_poly_of_re_le_three {w : ℂ} (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 3) :
    ‖Complex.Gamma w‖ ≤ 2 * (‖w‖ + 2) ^ 2 := by
  have hwre0 : (0 : ℝ) ≤ w.re - 1 := by linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, w.re - 1 < (n : ℝ) + 1 ∧ (n : ℝ) ≤ w.re - 1 :=
    ⟨⌊w.re - 1⌋₊, Nat.lt_floor_add_one _, Nat.floor_le hwre0⟩
  have hn2' : n ≤ 2 := by
    have h : (n : ℝ) ≤ 2 := by linarith
    exact_mod_cast h
  set w' : ℂ := w - (n : ℂ) with hw'def
  have hre' : w'.re = w.re - (n : ℝ) := by
    rw [hw'def]
    simp
  have hre'1 : 1 ≤ w'.re := by rw [hre']; linarith [hn2]
  have hre'2 : w'.re ≤ 2 := by rw [hre']; linarith [hn1]
  have hshift : Complex.Gamma w =
      Complex.Gamma w' * ∏ k ∈ Finset.range n, (w' + (k : ℂ)) := by
    have h : ∀ m : ℕ, Complex.Gamma (w' + (m : ℂ)) =
        Complex.Gamma w' * ∏ k ∈ Finset.range m, (w' + (k : ℂ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hne : w' + (m : ℂ) ≠ 0 := by
          intro h0
          have hre : w'.re + (m : ℝ) = 0 := by
            have hcon := congrArg Complex.re h0
            simpa using hcon
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith [hre'1]
        rw [Finset.prod_range_succ,
          show w' + ((m + 1 : ℕ) : ℂ) = (w' + (m : ℂ)) + 1 by push_cast; ring,
          Complex.Gamma_add_one _ hne, ih]
        ring
    have hw'eq : w' + (n : ℂ) = w := by rw [hw'def]; ring
    rw [← hw'eq]
    exact h n
  rw [hshift, norm_mul]
  have hG' : ‖Complex.Gamma w'‖ ≤ 2 := gamma_norm_le_two_of_re hre'1 hre'2
  have hfac : ∀ k ∈ Finset.range n, ‖w' + (k : ℂ)‖ ≤ ‖w‖ + 2 := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    have heq : w' + (k : ℂ) = w - ((n - k : ℕ) : ℂ) := by
      rw [hw'def, Nat.cast_sub hkn]
      ring
    rw [heq]
    calc ‖w - ((n - k : ℕ) : ℂ)‖ ≤ ‖w‖ + ‖((n - k : ℕ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + ((n - k : ℕ) : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ ‖w‖ + 2 := by
          have h1 : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.sub_le n k
          have h2 : (n : ℝ) ≤ 2 := by exact_mod_cast hn2'
          linarith
  have hprod : ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖ ≤ (‖w‖ + 2) ^ 2 := by
    calc ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖
        ≤ ∏ k ∈ Finset.range n, ‖w' + (k : ℂ)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _k ∈ Finset.range n, (‖w‖ + 2) := by
          apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
          intro k hk
          exact hfac k hk
      _ = (‖w‖ + 2) ^ n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ (‖w‖ + 2) ^ 2 := by
          apply pow_le_pow_right₀ _ hn2'
          have h : (1 : ℝ) ≤ ‖w‖ + 2 := by
            have := norm_nonneg w
            linarith
          exact h
  calc ‖Complex.Gamma w'‖ * ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖
      ≤ 2 * (‖w‖ + 2) ^ 2 := mul_le_mul hG' hprod (norm_nonneg _) (by norm_num)

/-- (Z2a) `completedRiemannZeta₀` for `2 ≤ Re z ≤ 9/2`: polynomial, not
exponential. `completed = Γℝ · ζ` with `‖ζ‖ ≤ π²/6` (Dirichlet series)
and `‖Γℝ z‖ ≤ 2 * (‖z/2‖ + 2)^2` by (Z1); the `1/z + 1/(1-z)` terms are
`≤ 3/2`. -/
theorem completedRiemannZeta₀_norm_le_wide {z : ℂ} (hz1 : 2 ≤ z.re) (hz2 : z.re ≤ 9 / 2) :
    ‖completedRiemannZeta₀ z‖ ≤ 30 * (|z.im| + 2) ^ 2 := by
  have hu : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have h := Real.pi_lt_d2
    have hpos := Real.pi_pos
    nlinarith [h, hpos]
  have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
    have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1) hz1
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hζ2 : ‖riemannZeta z‖ ≤ 2 := by
    calc ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := hζ
      _ ≤ 10 / 6 := by linarith [hpi2]
      _ ≤ 2 := by norm_num
  have hzne : z ≠ 0 := by
    intro h
    have h0 : z.re = 0 := by rw [h]; simp
    linarith
  have hΓR : ‖Complex.Gammaℝ z‖ ≤ (25 / 2) * (|z.im| + 2) ^ 2 := by
    rw [Complex.Gammaℝ_def, norm_mul]
    have hpi : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-z / 2).re ≤ 0 := by
        simp only [Complex.neg_re, Complex.div_ofNat_re]
        linarith [hz1]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre
    have hG : ‖Complex.Gamma (z / 2)‖ ≤ 2 * (‖z / 2‖ + 2) ^ 2 := by
      apply gamma_norm_le_poly_of_re_le_three
      · simp only [Complex.div_ofNat_re]; linarith [hz1]
      · simp only [Complex.div_ofNat_re]; linarith [hz2]
    have hnorm : ‖z / 2‖ + 2 ≤ (5 / 2) * (|z.im| + 2) := by
      have hz2' : ‖z‖ ≤ 9 / 2 + |z.im| := by
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ ≤ 9 / 2 + |z.im| := by
              have habs : |z.re| ≤ 9 / 2 := by
                rw [abs_le]
                constructor <;> linarith [hz1, hz2]
              linarith
      have h1 : ‖z / 2‖ = ‖z‖ / 2 := by rw [norm_div, Complex.norm_two]
      rw [h1]
      linarith [hz2']
    calc ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖
        ≤ 1 * (2 * (‖z / 2‖ + 2) ^ 2) :=
          mul_le_mul hpi hG (norm_nonneg _) zero_le_one
      _ ≤ (25 / 2) * (|z.im| + 2) ^ 2 := by
          have h2 : (‖z / 2‖ + 2) ^ 2 ≤ ((5 / 2) * (|z.im| + 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [norm_nonneg (z / 2)]) hnorm 2
          calc 1 * (2 * (‖z / 2‖ + 2) ^ 2) = 2 * (‖z / 2‖ + 2) ^ 2 := by ring
            _ ≤ 2 * ((5 / 2) * (|z.im| + 2)) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (25 / 2) * (|z.im| + 2) ^ 2 := by ring
  have hΛ : ‖completedRiemannZeta z‖ ≤ 25 * (|z.im| + 2) ^ 2 := by
    have hγne : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hz1])
    have hdef := riemannZeta_def_of_ne_zero hzne
    rw [eq_div_iff hγne] at hdef
    have hdef2 : completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
      rw [← hdef, mul_comm]
    rw [hdef2, norm_mul]
    calc ‖Complex.Gammaℝ z‖ * ‖riemannZeta z‖
        ≤ ((25 / 2) * (|z.im| + 2) ^ 2) * 2 :=
          mul_le_mul hΓR hζ2 (norm_nonneg _) (by positivity)
      _ = 25 * (|z.im| + 2) ^ 2 := by ring
  have h0 : completedRiemannZeta₀ z = completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    have h := completedRiemannZeta_eq z
    linear_combination -h
  have hznorm : (2 : ℝ) ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z.re)] at h
    linarith
  have h1znorm : (1 : ℝ) ≤ ‖1 - z‖ := by
    have h := Complex.abs_re_le_norm (1 - z)
    have hle : (1 : ℝ) ≤ |(1 - z).re| := by
      rw [show (1 - z).re = 1 - z.re by simp,
        abs_of_nonpos (by linarith : (1 : ℝ) - z.re ≤ 0)]
      linarith
    exact le_trans hle h
  have h1z : ‖(1 : ℂ) / z‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hznorm
  have h1mz : ‖(1 : ℂ) / (1 - z)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1znorm
    simpa using h
  rw [h0]
  have htri : ‖completedRiemannZeta z + 1 / z + 1 / (1 - z)‖
      ≤ ‖completedRiemannZeta z‖ + ‖(1 : ℂ) / z‖ + ‖(1 : ℂ) / (1 - z)‖ := by
    have h1 := norm_add_le (completedRiemannZeta z) ((1 : ℂ) / z)
    have h2 := norm_add_le (completedRiemannZeta z + (1 : ℂ) / z) ((1 : ℂ) / (1 - z))
    linarith
  calc ‖completedRiemannZeta z + 1 / z + 1 / (1 - z)‖
      ≤ ‖completedRiemannZeta z‖ + ‖(1 : ℂ) / z‖ + ‖(1 : ℂ) / (1 - z)‖ := htri
    _ ≤ 25 * (|z.im| + 2) ^ 2 + 1 / 2 + 1 := add_le_add (add_le_add hΛ h1z) h1mz
    _ ≤ 30 * (|z.im| + 2) ^ 2 := by
        have hX : (4 : ℝ) ≤ (|z.im| + 2) ^ 2 := by
          calc (4 : ℝ) = (0 + 2) ^ 2 := by norm_num
            _ ≤ (|z.im| + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        nlinarith [hX]

/-- (Z2) The ζ convexity bound for `zetaXi`: `‖zetaXi z‖ ≤ 200 * (|Im z| + 2)^4`
for `-1 ≤ Re z ≤ 9/2`. On the strip the completed function is bounded by a
constant (`completedRiemannZeta₀_norm_le_strip`); for `Re z > 2` use (Z2a).
The prefactor `z(z-1)` is polynomial in `|Im z|`. -/
theorem zetaXi_norm_le_wide {z : ℂ} (hz0 : -1 ≤ z.re) (hz1 : z.re ≤ 9 / 2) :
    ‖zetaXi z‖ ≤ 200 * (|z.im| + 2) ^ 4 := by
  have hu : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have h := Real.pi_lt_d2
    have hpos := Real.pi_pos
    nlinarith [h, hpos]
  have hpre : ‖z * (z - 1)‖ ≤ (99 / 16) * (|z.im| + 2) ^ 2 := by
    have hz : ‖z‖ ≤ 9 / 2 + |z.im| := by
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 9 / 2 + |z.im| := by
            have habs : |z.re| ≤ 9 / 2 := by
              rw [abs_le]
              constructor <;> linarith [hz0, hz1]
            linarith
    have hz1' : ‖z - 1‖ ≤ 11 / 2 + |z.im| := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + 1 := by rw [norm_one]
        _ ≤ 11 / 2 + |z.im| := by linarith [hz]
    calc ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul _ _
      _ ≤ (9 / 2 + |z.im|) * (11 / 2 + |z.im|) :=
          mul_le_mul hz hz1' (norm_nonneg _) (by linarith)
      _ ≤ (99 / 16) * (|z.im| + 2) ^ 2 := by
          nlinarith [sq_nonneg |z.im|, hu]
  have hxi : ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := by
    unfold zetaXi
    calc ‖z * (z - 1) * completedRiemannZeta₀ z + 1‖
        ≤ ‖z * (z - 1) * completedRiemannZeta₀ z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := by
          rw [norm_mul, norm_one]
  have hX4 : (16 : ℝ) ≤ (|z.im| + 2) ^ 4 := by
    calc (16 : ℝ) = (0 + 2) ^ 4 := by norm_num
      _ ≤ (|z.im| + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  by_cases hle : z.re ≤ 2
  · have hstrip := completedRiemannZeta₀_norm_le_strip hz0 hle
    have hC0 : ‖completedRiemannZeta₀ z‖ ≤ 5 := by
      calc ‖completedRiemannZeta₀ z‖ ≤ Real.pi ^ 2 / 3 + 3 / 2 := hstrip
        _ ≤ 10 / 3 + 3 / 2 := by linarith [hpi2]
        _ ≤ 5 := by norm_num
    have hprod : ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ ≤ 10 * (|z.im| + 2) ^ 2 := by
      have hpre2 : ‖z * (z - 1)‖ ≤ 2 * (|z.im| + 2) ^ 2 := by
        have hz : ‖z‖ ≤ 2 + |z.im| := by
          calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
            _ ≤ 2 + |z.im| := by
                have habs : |z.re| ≤ 2 := by
                  rw [abs_le]
                  constructor <;> linarith [hz0, hle]
                linarith
        have hz1' : ‖z - 1‖ ≤ 3 + |z.im| := by
          calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖z‖ + 1 := by rw [norm_one]
            _ ≤ 3 + |z.im| := by linarith [hz]
        calc ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul _ _
          _ ≤ (2 + |z.im|) * (3 + |z.im|) :=
              mul_le_mul hz hz1' (norm_nonneg _) (by linarith)
          _ ≤ 2 * (|z.im| + 2) ^ 2 := by nlinarith [sq_nonneg |z.im|, hu]
      calc ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖
          ≤ (2 * (|z.im| + 2) ^ 2) * 5 :=
            mul_le_mul hpre2 hC0 (norm_nonneg _) (by positivity)
        _ = 10 * (|z.im| + 2) ^ 2 := by ring
    calc ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := hxi
      _ ≤ 10 * (|z.im| + 2) ^ 2 + 1 := by linarith [hprod]
      _ ≤ 200 * (|z.im| + 2) ^ 4 := by
          have h2 : (|z.im| + 2) ^ 2 ≤ (|z.im| + 2) ^ 4 := by
            apply pow_le_pow_right₀ _ (by norm_num : 2 ≤ 4)
            have : (1 : ℝ) ≤ |z.im| + 2 := by linarith [hu]
            exact this
          nlinarith [h2, hX4]
  · have hgt : (2 : ℝ) < z.re := lt_of_not_ge hle
    have hwide := completedRiemannZeta₀_norm_le_wide (le_of_lt hgt) hz1
    calc ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := hxi
      _ ≤ ((99 / 16) * (|z.im| + 2) ^ 2) * (30 * (|z.im| + 2) ^ 2) + 1 :=
          add_le_add (mul_le_mul hpre hwide (norm_nonneg _) (by positivity)) (le_refl 1)
      _ = (2970 / 16) * (|z.im| + 2) ^ 4 + 1 := by ring
      _ ≤ 200 * (|z.im| + 2) ^ 4 := by nlinarith [hX4]

/-! ## (Z3) Interval zero counting for ζ -/

/-- (Z3a) Jensen divisor count for `zetaXi`, conditional on a sup bound
and on the centre value being nonzero — the exact mirror of
`divisor_sum_le_of_sup_bound` (C3) for `L`. Unlike for `L`, the centre
value `‖zetaXi (2+it)‖` is exponentially small (the `Γℝ` factor), so
this is stated with the centre value in the bound rather than absorbed
into a constant: with `M` polynomial, the count is `O(log (|t|+2))`
**only if** `log (M / ‖zetaXi (2+it)‖) ≪ log (|t|+2)`, which is the
`ζ`-convexity input in disguise (see the trace). -/
theorem divisor_sum_zetaXi_le_of_sup_bound {t M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2), ‖zetaXi z‖ ≤ M)
    (hfc : zetaXi (2 + t * Complex.I) ≠ 0) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ Real.log (M / ‖zetaXi (2 + t * Complex.I)‖) / Real.log (5 / 4) := by
  have hA : AnalyticOnNhd ℂ zetaXi
      (Metric.closedBall (2 + t * Complex.I) |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaXi x
  have hbound' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(5 : ℝ) / 2|,
      ‖zetaXi z‖ ≤ M := by
    intro z hz
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at hz
    exact hbound z hz
  have h := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 2) (R := 5 / 2)
    (f := zetaXi) (by norm_num) (by norm_num) hM hA hfc hbound'
  have h54 : (5 : ℝ) / 2 / 2 = 5 / 4 := by norm_num
  rw [h54, show |(2 : ℝ)| = 2 by norm_num] at h
  exact h

/-- (Z3b) Unconditional WEAK interval count for ζ: the number of ζ-zeros
with `|Im ρ - t| ≤ 1` is `O((|t|+2) * log (|t|+2))`, from the total count
`zeroCount_bound_zeta`. This is the `O(T log T)` form, not the `O(log T)`
form the Poisson–Jensen zero sum needs; the sharp form is the blocker
`zetaIntervalZeroCountBound` below. -/
theorem zeta_interval_zero_count_weak :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      (((zetaZerosUpTo (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1)).card : ℝ)
        ≤ C * (|t| + 2) * Real.log (|t| + 2) := by
  obtain ⟨C₀, hC₀, hC⟩ := zeroCount_bound_zeta
  refine ⟨C₀, hC₀, fun t => ?_⟩
  have hsub : (zetaZerosUpTo (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1)
      ⊆ zetaZerosUpTo (|t| + 1) := Finset.filter_subset _ _
  have hcard : (((zetaZerosUpTo (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1)).card : ℝ)
      ≤ (zetaZeroCount (|t| + 1) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases ht : (1 : ℝ) ≤ |t|
  · have hT : (2 : ℝ) ≤ |t| + 1 := by linarith
    have h1 := hC (|t| + 1) hT
    calc (((zetaZerosUpTo (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1)).card : ℝ)
        ≤ (zetaZeroCount (|t| + 1) : ℝ) := hcard
      _ ≤ C₀ * (|t| + 1) * Real.log (|t| + 1) := h1
      _ ≤ C₀ * (|t| + 2) * Real.log (|t| + 2) := by
          rw [mul_assoc, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC₀
          have hlogmono : Real.log (|t| + 1) ≤ Real.log (|t| + 2) :=
            Real.log_le_log (by linarith [abs_nonneg t] : (0:ℝ) < |t| + 1) (by linarith)
          have hlognn : (0:ℝ) ≤ Real.log (|t| + 1) :=
            Real.log_nonneg (by linarith [abs_nonneg t] : (1:ℝ) ≤ |t| + 1)
          exact mul_le_mul (by linarith [abs_nonneg t] : (|t| + 1) ≤ |t| + 2)
            hlogmono hlognn (by linarith [abs_nonneg t] : (0:ℝ) ≤ |t| + 2)
  · push Not at ht
    have hsub2 : zetaZerosUpTo (|t| + 1) ⊆ zetaZerosUpTo 2 := by
      intro ρ hρ
      rw [zetaZerosUpTo_mem] at hρ ⊢
      exact ⟨hρ.1, le_trans hρ.2 (by linarith [abs_nonneg t])⟩
    have hcard2 : (zetaZeroCount (|t| + 1) : ℝ) ≤ (zetaZeroCount 2 : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub2
    have h2 := hC 2 (by norm_num)
    calc (((zetaZerosUpTo (|t| + 1)).filter (fun ρ => |ρ.im - t| ≤ 1)).card : ℝ)
        ≤ (zetaZeroCount (|t| + 1) : ℝ) := hcard
      _ ≤ (zetaZeroCount 2 : ℝ) := hcard2
      _ ≤ C₀ * 2 * Real.log 2 := h2
      _ ≤ C₀ * (|t| + 2) * Real.log (|t| + 2) := by
          rw [mul_assoc, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hC₀
          have hlogmono : Real.log 2 ≤ Real.log (|t| + 2) :=
            Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
          exact mul_le_mul (by linarith [abs_nonneg t] : (2:ℝ) ≤ |t| + 2)
            hlogmono hlog2.le (by linarith [abs_nonneg t] : (0:ℝ) ≤ |t| + 2)

/-- (Z3c) The sharp interval zero count for ζ, as a blocker `Prop`: the
multiplicity-weighted number of ζ-zeros in the disc of radius `2` about
`2 + it` is `O(log (|t|+2))`. This is what the differentiated
Poisson–Jensen zero sum for `zetaXi` needs; it does NOT follow from the
`zetaXi` sup bound (Z2) plus Jensen alone, because `‖zetaXi (2+it)‖`
is exponentially small (the `Γℝ` factor loses `(π/4)|t|` — the same loss
noted in E-TRACE §11.6 for `ξ`). It needs either the pole-removed
function `(s-1)ζ(s)` (analytic after filling the removable singularity
at `s = 1`) with a polynomial sup bound, or the `ζ`-convexity bound for
`(s-1)ζ(s)` in the strip. -/
def zetaIntervalZeroCountBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ((∑ᶠ u, MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ)
      ≤ K * Real.log (|t| + 2)

/-! ## (Z5) The gamma-factor log-derivative bound at level 1 -/

/-- (Z5) `‖(Γℝ'/Γℝ) s‖ ≤ C * log (|s.im| + 2)` on `1/2 ≤ Re s ≤ 2`,
from `Gammaℝ_logDeriv_eq` and the digamma bound shifted to `Re w ≥ 1/4`. -/
theorem gammaR_logDeriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 2 →
      ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖
        ≤ C * Real.log (|s.im| + 2) := by
  obtain ⟨Cd, hCd0, hCd⟩ := digamma_norm_le_of_quarter_re
  refine ⟨Cd + 1, by linarith, fun s hs1 hs2 => ?_⟩
  have hspos : (0 : ℝ) < s.re := by linarith
  have hlogpos : (0 : ℝ) < Real.log (|s.im| + 2) := by
    apply Real.log_pos
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hlog2le : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hlogpi : Real.log Real.pi / 2 ≤ Real.log (|s.im| + 2) := by
    have h1 : Real.log Real.pi ≤ 2 * Real.log 2 := by
      have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
      have h2 := Real.log_le_log Real.pi_pos hpi
      have h3 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    linarith
  have hdig : ‖Complex.digamma (s / 2)‖ ≤ Cd * (2 * Real.log (|s.im| + 2)) := by
    have hw1 : (1 : ℝ) / 4 ≤ (s / 2).re := by
      have h2 : (s / 2).re = s.re / 2 := by simp
      linarith
    have h1 := hCd (s / 2) hw1
    have h2 : Real.log (2 + ‖s / 2‖) ≤ 2 * Real.log (|s.im| + 2) := by
      have hnorm : ‖s / 2‖ ≤ 1 + |s.im| / 2 := by
        have h3 : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_two]
        rw [h3]
        have h4 : ‖s‖ ≤ 2 + |s.im| := by
          calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
            _ ≤ 2 + |s.im| := by
                have habs : |s.re| ≤ 2 := by
                  rw [abs_le]
                  constructor <;> linarith [hs1, hs2]
                linarith
        linarith
      have h5 : (2 : ℝ) + ‖s / 2‖ ≤ 2 * (|s.im| + 2) := by linarith [hnorm, abs_nonneg s.im]
      calc Real.log (2 + ‖s / 2‖) ≤ Real.log (2 * (|s.im| + 2)) :=
            Real.log_le_log (by positivity) h5
        _ = Real.log 2 + Real.log (|s.im| + 2) := by
            rw [Real.log_mul (by norm_num) (by positivity)]
        _ ≤ 2 * Real.log (|s.im| + 2) := by linarith [hlog2le]
    calc ‖Complex.digamma (s / 2)‖ ≤ Cd * Real.log (2 + ‖s / 2‖) := h1
      _ ≤ Cd * (2 * Real.log (|s.im| + 2)) :=
          mul_le_mul_of_nonneg_left h2 hCd0
  rw [Gammaℝ_logDeriv_eq hspos]
  calc ‖(-((Real.log Real.pi : ℂ))) / 2 + Complex.digamma (s / 2) / 2‖
      ≤ ‖(-((Real.log Real.pi : ℂ))) / 2‖ + ‖Complex.digamma (s / 2) / 2‖ :=
        norm_add_le _ _
    _ = Real.log Real.pi / 2 + ‖Complex.digamma (s / 2)‖ / 2 := by
        congr 1
        · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
          norm_num
        · rw [norm_div]
          norm_num
    _ ≤ Real.log (|s.im| + 2) + Cd * Real.log (|s.im| + 2) := by
        apply add_le_add hlogpi _
        calc ‖Complex.digamma (s / 2)‖ / 2 ≤ (Cd * (2 * Real.log (|s.im| + 2))) / 2 :=
              div_le_div_of_nonneg_right hdig (by norm_num)
          _ = Cd * Real.log (|s.im| + 2) := by ring
    _ = (Cd + 1) * Real.log (|s.im| + 2) := by ring

/-! ## (Z4) The transfer identity: `ζ'/ζ + 1/(s-1)` from `zetaXi'/zetaXi` -/

/-- (Z4) Transfer identity: for `s ≠ 0, 1` with `ζ s ≠ 0` and `zetaXi s ≠ 0`,
`deriv zetaXi s / zetaXi s = 1/s + 1/(s-1) + (Γℝ'/Γℝ) s + (ζ'/ζ) s`,
since `zetaXi = z(z-1) · Γℝ · ζ` near `s`. Hence
`(ζ'/ζ)(s) + 1/(s-1) = (zetaXi'/zetaXi)(s) - 1/s - (Γℝ'/Γℝ)(s)`. -/
theorem zetaXi_logDeriv_eq {s : ℂ} (hsre : (0 : ℝ) < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    deriv zetaXi s / zetaXi s
      = 1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / Complex.Gammaℝ s
        + deriv riemannZeta s / riemannZeta s := by
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hδ : (0 : ℝ) < min (min ‖s‖ ‖s - 1‖) s.re / 2 := by
    apply div_pos _ (by norm_num)
    exact lt_min (lt_min (norm_pos_iff.mpr hs0) (norm_pos_iff.mpr hs1ne)) hsre
  have hEq : zetaXi =ᶠ[𝓝 s] fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z) := by
    show ∀ᶠ z in 𝓝 s, zetaXi z = z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨min (min ‖s‖ ‖s - 1‖) s.re / 2, hδ, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hδs : ‖z - s‖ < ‖s‖ / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) s.re / 2 ≤ ‖s‖ / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hδs1 : ‖z - s‖ < ‖s - 1‖ / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) s.re / 2 ≤ ‖s - 1‖ / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hδre : ‖z - s‖ < s.re / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) s.re / 2 ≤ s.re / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact min_le_right _ _
      linarith
    have hz0 : z ≠ 0 := by
      intro h0
      have h2 : ‖z - s‖ = ‖s‖ := by rw [h0, zero_sub, norm_neg]
      have hpos : (0 : ℝ) < ‖s‖ := norm_pos_iff.mpr hs0
      linarith [hδs]
    have hz1 : z ≠ 1 := by
      intro h1
      have h2 : ‖z - s‖ = ‖s - 1‖ := by rw [h1]; exact norm_sub_rev _ _
      have hpos : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs1ne
      linarith [hδs1]
    have hzre : (0 : ℝ) < z.re := by
      have h := Complex.abs_re_le_norm (z - s)
      have hre : (z - s).re = z.re - s.re := by simp
      rw [hre] at h
      rw [abs_le] at h
      linarith [h.1]
    have hΓzne : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hzre
    have hdef := riemannZeta_def_of_ne_zero hz0
    rw [eq_div_iff hΓzne] at hdef
    rw [zetaXi_eq_mul_completedRiemannZeta hz0 hz1, ← hdef]
    ring
  have hderiv : deriv zetaXi s
      = deriv (fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)) s :=
    Filter.EventuallyEq.deriv_eq hEq
  have hval : zetaXi s = s * (s - 1) * (Complex.Gammaℝ s * riemannZeta s) :=
    hEq.eq_of_nhds
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1)) s := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z) s :=
    (hasDerivAt_Gammaℝ hsre).differentiableAt.mul (differentiableAt_riemannZeta hs1)
  have e1 : deriv (fun z : ℂ => z * (z - 1)) s = 2 * s - 1 := by
    have hA : HasDerivAt (fun z : ℂ => z * (z - 1)) (2 * s - 1) s := by
      have h1 : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h3 := h1.mul h2
      convert h3 using 1
      ring
    exact hA.deriv
  have e2 : deriv (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z) s
      = deriv Complex.Gammaℝ s * riemannZeta s
        + Complex.Gammaℝ s * deriv riemannZeta s :=
    deriv_mul (hasDerivAt_Gammaℝ hsre).differentiableAt (differentiableAt_riemannZeta hs1)
  have hderivP : deriv (fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)) s
      = (2 * s - 1) * (Complex.Gammaℝ s * riemannZeta s)
        + (s * (s - 1)) * (deriv Complex.Gammaℝ s * riemannZeta s
          + Complex.Gammaℝ s * deriv riemannZeta s) := by
    show deriv ((fun z : ℂ => z * (z - 1)) * (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z)) s = _
    rw [deriv_mul hd1 hd2, e1, e2]
  rw [hderiv, hderivP, hval]
  field_simp
  ring

/-! ## (Z6) Reduction: the pole-subtracted bound from the `zetaXi` bound -/

/-- (Z6) The remaining blocker for the pole-subtracted bound: the
same-shaped off-line bound for `(zetaXi'/zetaXi)`. The differentiated
Poisson–Jensen assembly for `zetaXi` (small disc + big disc, as in
`LogDeriv.lean` for `L`) would discharge this from (Z2) + (Z3c); the
inputs (Z2) and the conditional (Z3a) are proved here, and the sharp
interval count (Z3c) is the one missing analytic input. -/
def zetaXiLogDerivOffLineBound : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    ‖deriv zetaXi s / zetaXi s‖ ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2

/-- (Z6) The pole-subtracted off-line bound for `ζ` follows from the
same-shaped bound for `zetaXi`, via the transfer identity (Z4), the
gamma bound (Z5), and GRH (for `ζ s ≠ 0` off the line). The point `s = 1`
is handled separately: there Mathlib's `ζ 1 ≠ 0` and `1/(s-1) = 0`
(`inv_zero`), so the LHS is the finite constant
`‖deriv ζ 1 / ζ 1‖`, absorbed into `C₀`. -/
theorem zetaLogDerivOffLineBound_of_zetaXiLogDerivBound
    (hGRH : GRHZerosOnLine) (hξ : zetaXiLogDerivOffLineBound) :
    zetaLogDerivOffLineBound := by
  obtain ⟨Cξ, hCξ, hξb⟩ := hξ
  obtain ⟨Cγ, hCγ, hγb⟩ := gammaR_logDeriv_bound
  set D : ℝ := ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 1
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 1‖ with hDdef
  have hD0 : (0 : ℝ) ≤ D := norm_nonneg _
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2sq : (0 : ℝ) < (Real.log 2) ^ 2 := by positivity
  refine ⟨Cξ + 2 * Cγ + 10 + D / (Real.log 2) ^ 2,
    add_nonneg (add_nonneg (add_nonneg hCξ (mul_nonneg (by norm_num) hCγ)) (by norm_num))
      (div_nonneg hD0 hlog2sq.le),
    fun ε hε hε1 s hs1 hs2 => ?_⟩
  have hlogt : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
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
  set C₀ : ℝ := Cξ + 2 * Cγ + 10 + D / (Real.log 2) ^ 2 with hC₀def
  have hX : (0 : ℝ) ≤ 2 * Cγ + 10 + D / (Real.log 2) ^ 2 := by
    apply add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCγ) (by norm_num))
    exact div_nonneg hD0 hlog2sq.le
  have hXe : 2 * Cγ + 10 + D / (Real.log 2) ^ 2
      ≤ (2 * Cγ + 10 + D / (Real.log 2) ^ 2) / ε := by
    rw [le_div_iff₀ hε]
    calc (2 * Cγ + 10 + D / (Real.log 2) ^ 2) * ε
        ≤ (2 * Cγ + 10 + D / (Real.log 2) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hε1 hX
      _ = 2 * Cγ + 10 + D / (Real.log 2) ^ 2 := mul_one _
  have hC₀ge : Cξ / ε + 2 * Cγ + 10 ≤ C₀ / ε := by
    have h1 : C₀ = Cξ + (2 * Cγ + 10 + D / (Real.log 2) ^ 2) := by rw [hC₀def]; ring
    rw [h1, add_div]
    have h2 : (2 : ℝ) * Cγ + 10 ≤ (2 * Cγ + 10 + D / (Real.log 2) ^ 2) / ε := by
      calc 2 * Cγ + 10 ≤ 2 * Cγ + 10 + D / (Real.log 2) ^ 2 := by
            linarith [div_nonneg hD0 hlog2sq.le]
        _ ≤ (2 * Cγ + 10 + D / (Real.log 2) ^ 2) / ε := hXe
    linarith [h2]
  by_cases hs1' : s = 1
  · subst hs1'
    simp only [sub_self, div_zero, add_zero]
    have him : |(1 : ℂ).im| + 2 = 2 := by simp
    rw [him]
    calc D ≤ C₀ * (Real.log 2) ^ 2 := by
          have h1 : D / (Real.log 2) ^ 2 ≤ C₀ := by
            rw [hC₀def]
            have h2 : (0 : ℝ) ≤ Cξ + 2 * Cγ + 10 := by
              apply add_nonneg (add_nonneg hCξ (mul_nonneg (by norm_num) hCγ)) (by norm_num)
            linarith [div_nonneg hD0 hlog2sq.le]
          rw [div_le_iff₀ hlog2sq] at h1
          linarith [h1]
      _ ≤ (C₀ / ε) * (Real.log 2) ^ 2 := by
          have h2 : C₀ * (Real.log 2) ^ 2 ≤ (C₀ / ε) * (Real.log 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            rw [le_div_iff₀ hε]
            calc C₀ * ε ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hε1
                  (add_nonneg (add_nonneg (add_nonneg hCξ (mul_nonneg (by norm_num) hCγ))
                    (by norm_num)) (div_nonneg hD0 hlog2sq.le))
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
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
    have hξne : zetaXi s ≠ 0 := by
      have hdef := riemannZeta_def_of_ne_zero hs0
      rw [eq_div_iff hΓne] at hdef
      have hval : zetaXi s = s * (s - 1) * (Complex.Gammaℝ s * riemannZeta s) := by
        rw [zetaXi_eq_mul_completedRiemannZeta hs0 hs1', ← hdef]
        ring
      rw [hval]
      exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1'))
        (mul_ne_zero hΓne hζne)
    have hident := zetaXi_logDeriv_eq hsre hs0 hs1' hζne
    have hderivEq : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        = deriv riemannZeta s := by
      congr 1
      exact DirichletCharacter.LFunction_modOne_eq
    rw [hderivEq, DirichletCharacter.LFunction_modOne_eq]
    have hdecomp : deriv riemannZeta s / riemannZeta s + 1 / (s - 1)
        = deriv zetaXi s / zetaXi s - 1 / s - deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
      rw [hident]
      ring
    rw [hdecomp]
    have hξb' := hξb ε hε hε1 s hs1 hs2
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
    calc ‖deriv zetaXi s / zetaXi s - 1 / s - deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖
        ≤ ‖deriv zetaXi s / zetaXi s‖ + ‖(1 : ℂ) / s‖
            + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := by
          calc ‖deriv zetaXi s / zetaXi s - 1 / s - deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖
              ≤ ‖deriv zetaXi s / zetaXi s - 1 / s‖
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := norm_sub_le _ _
            _ ≤ (‖deriv zetaXi s / zetaXi s‖ + ‖(1 : ℂ) / s‖)
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ :=
                add_le_add (norm_sub_le _ _) le_rfl
            _ = ‖deriv zetaXi s / zetaXi s‖ + ‖(1 : ℂ) / s‖
                  + ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ := by ring
      _ ≤ (Cξ / ε) * (Real.log (|s.im| + 2)) ^ 2 + 2
            + Cγ * Real.log (|s.im| + 2) :=
          add_le_add (add_le_add hξb' hsinv) hγb'
      _ ≤ (Cξ / ε) * (Real.log (|s.im| + 2)) ^ 2 + 10 * (Real.log (|s.im| + 2)) ^ 2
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
      _ = (Cξ / ε + 2 * Cγ + 10) * (Real.log (|s.im| + 2)) ^ 2 := by ring
      _ ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hC₀ge (sq_nonneg _)


/-- The regularized zeta function `G(s) = (completed₀(s) - 1/s) / Γℝ(s)`,
equal to `ζ(s) - 1/((s-1)Γℝ s)` for `Re s > 0`, `s ≠ 1`. It is analytic
near `s = 1`, unlike `ζ` itself. -/
noncomputable def zetaReg (s : ℂ) : ℂ :=
  (completedRiemannZeta₀ s - 1 / s) / Complex.Gammaℝ s

theorem differentiableAt_zetaReg {s : ℂ} (hsre : (0 : ℝ) < s.re) :
    DifferentiableAt ℂ zetaReg s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp at hsre
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have h1 : DifferentiableAt ℂ (fun u : ℂ => 1 / u) s :=
    (differentiableAt_const (1 : ℂ)).div differentiableAt_id hs0
  unfold zetaReg
  exact ((differentiable_completedZeta₀ s).sub h1).div
    (hasDerivAt_Gammaℝ hsre).differentiableAt hΓne

theorem zetaReg_analyticOnNhd_ball_one :
    AnalyticOnNhd ℂ zetaReg (Metric.ball (1 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro s hs
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hsre : (0 : ℝ) < s.re := by
    have h := Complex.abs_re_le_norm (s - 1)
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre] at h
    rw [abs_le] at h
    linarith [h.1]
  exact (differentiableAt_zetaReg hsre).differentiableWithinAt

theorem continuousAt_deriv_zetaReg_one : ContinuousAt (deriv zetaReg) 1 := by
  have h := (zetaReg_analyticOnNhd_ball_one.deriv).continuousOn
  exact h.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem gammaR_analyticOnNhd_ball_one :
    AnalyticOnNhd ℂ Complex.Gammaℝ (Metric.ball (1 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro s hs
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hsre : (0 : ℝ) < s.re := by
    have h := Complex.abs_re_le_norm (s - 1)
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre] at h
    rw [abs_le] at h
    linarith [h.1]
  exact (hasDerivAt_Gammaℝ hsre).differentiableAt.differentiableWithinAt

theorem continuousAt_deriv_gammaR_one : ContinuousAt (deriv Complex.Gammaℝ) 1 := by
  have h := (gammaR_analyticOnNhd_ball_one.deriv).continuousOn
  exact h.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

theorem zetaReg_eq {s : ℂ} (hsre : (0 : ℝ) < s.re) (hs1 : s ≠ 1) :
    zetaReg s = riemannZeta s - 1 / ((s - 1) * Complex.Gammaℝ s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp at hsre
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have h1s : (1 : ℂ) - s ≠ 0 := by
    intro h
    apply hs1
    exact (sub_eq_zero.mp h).symm
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold zetaReg
  rw [riemannZeta_eq_completedRiemannZeta₀ hs0, ← Complex.Gammaℝ_def]
  field_simp
  ring

theorem deriv_riemannZeta_eq_of_ne_one {s : ℂ} (hsre : (0 : ℝ) < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s = deriv zetaReg s
      + deriv (fun u => 1 / ((u - 1) * Complex.Gammaℝ u)) s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp at hsre
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrec : DifferentiableAt ℂ (fun u => 1 / ((u - 1) * Complex.Gammaℝ u)) s := by
    have hu : DifferentiableAt ℂ (fun u => (u - 1) * Complex.Gammaℝ u) s :=
      (differentiableAt_id.sub_const 1).mul (hasDerivAt_Gammaℝ hsre).differentiableAt
    have hune : (s - 1) * Complex.Gammaℝ s ≠ 0 := mul_ne_zero hs1ne hΓne
    exact (differentiableAt_const (1 : ℂ)).div hu hune
  have hEq : riemannZeta =ᶠ[𝓝 s] fun u => zetaReg u + 1 / ((u - 1) * Complex.Gammaℝ u) := by
    show ∀ᶠ u in 𝓝 s,
      riemannZeta u = zetaReg u + 1 / ((u - 1) * Complex.Gammaℝ u)
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨min ‖s - 1‖ s.re / 2,
      div_pos (lt_min (norm_pos_iff.mpr hs1ne) hsre) (by norm_num), fun u hu => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hu1 : u ≠ 1 := by
      intro h1
      have h2 : ‖u - s‖ = ‖s - 1‖ := by rw [h1]; exact norm_sub_rev _ _
      have h3 : ‖u - s‖ < ‖s - 1‖ / 2 := by
        have h4 : min ‖s - 1‖ s.re / 2 ≤ ‖s - 1‖ / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact min_le_left _ _
        linarith
      have hpos : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs1ne
      linarith
    have hure : (0 : ℝ) < u.re := by
      have h := Complex.abs_re_le_norm (u - s)
      have hre : (u - s).re = u.re - s.re := by simp
      rw [hre] at h
      rw [abs_le] at h
      have h3 : ‖u - s‖ < s.re / 2 := by
        have h4 : min ‖s - 1‖ s.re / 2 ≤ s.re / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact min_le_right _ _
        linarith
      linarith [h.1]
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hure
      simp at hure
    rw [zetaReg_eq hure hu1]
    ring
  have hderiv := Filter.EventuallyEq.deriv_eq hEq
  rw [hderiv]
  show deriv (zetaReg + fun u => 1 / ((u - 1) * Complex.Gammaℝ u)) s = _
  exact deriv_add (differentiableAt_zetaReg hsre) hrec

theorem deriv_one_div_mul_gammaR {s : ℂ} (hsre : (0 : ℝ) < s.re) (hs1 : s ≠ 1) :
    deriv (fun u => 1 / ((u - 1) * Complex.Gammaℝ u)) s
      = -(Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s)
        / (((s - 1) * Complex.Gammaℝ s) ^ 2) := by
  have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hu : HasDerivAt (fun u => (u - 1) * Complex.Gammaℝ u)
      (Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s) s := by
    have h1 : HasDerivAt (fun u : ℂ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h2 : HasDerivAt Complex.Gammaℝ (deriv Complex.Gammaℝ s) s :=
      (hasDerivAt_Gammaℝ hsre).congr_deriv (hasDerivAt_Gammaℝ hsre).deriv.symm
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have h4 := hu.inv (mul_ne_zero hs1ne hΓne)
  have h5 : (fun u => 1 / ((u - 1) * Complex.Gammaℝ u))
      = fun u => ((u - 1) * Complex.Gammaℝ u)⁻¹ := by
    funext u
    rw [one_div]
  rw [h5]
  exact h4.deriv

/-- The `s = 1` residue of the Perron integrand at level 1: `(s - 1)` times the
integrand tends to `x / 2` as `s → 1` (from either side). This is the residue
of the pole of `ζ'/ζ` at `s = 1`, and is where the main term `x / 2` in the
`ζ` assembly comes from. -/
theorem perronIntegrand_residue_one {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun s => (s - 1) * perronIntegrand (1 : DirichletCharacter ℂ 1) x s)
      (𝓝[≠] 1) (𝓝 ((x : ℂ) / 2)) := by
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hgood : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 1 ∧ ‖s - 1‖ < 1 / 2 ∧ riemannZeta s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖(s - 1) * riemannZeta s - 1‖ < 1 / 2 := by
      have h := riemannZeta_residue_one.eventually
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      exact h.mono (fun s hs => by rwa [dist_eq_norm] at hs)
    have h2 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖s - 1‖ < 1 / 2 := by
      have hb : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) :=
        Metric.ball_mem_nhds 1 (by norm_num)
      have h : ∀ᶠ s in 𝓝 (1 : ℂ), s ∈ Metric.ball (1 : ℂ) (1 / 2) := hb
      exact (h.filter_mono nhdsWithin_le_nhds).mono (fun s hs => by
        simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have h3 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 1 := by
      rw [eventually_nhdsWithin_iff]
      exact Filter.Eventually.of_forall (fun s hs => by simpa using hs)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    refine ⟨hs3, hs2, ?_⟩
    have hne : (s - 1) * riemannZeta s ≠ 0 := by
      intro h0
      rw [h0] at hs1
      simp only [zero_sub, norm_neg, norm_one] at hs1
      norm_num at hs1
    exact (mul_ne_zero_iff.mp hne).2
  have ht1 : Filter.Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have h : Filter.Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 0) := by
      have h2 : Filter.Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuousAt_id (x := (1 : ℂ))).sub_const (1 : ℂ)
      rw [sub_self] at h2
      exact h2
    exact h.mono_left nhdsWithin_le_nhds
  have hA : Filter.Tendsto (fun s : ℂ => deriv zetaReg s) (𝓝[≠] 1)
      (𝓝 (deriv zetaReg 1)) :=
    continuousAt_deriv_zetaReg_one.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Filter.Tendsto (fun s : ℂ => (s - 1) / riemannZeta s) (𝓝[≠] 1) (𝓝 0) := by
    have hnum : Filter.Tendsto (fun s : ℂ => (s - 1) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
      have h := ht1.pow 2
      simpa using h
    have hcongr : (fun s : ℂ => (s - 1) / riemannZeta s) =ᶠ[𝓝[≠] 1]
        (fun s => (s - 1) ^ 2 / ((s - 1) * riemannZeta s)) := by
      filter_upwards [hgood] with s hs
      obtain ⟨hs1, _, hsζ⟩ := hs
      have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      rw [div_eq_div_iff hsζ (mul_ne_zero hs1ne hsζ)]
      ring
    have hdiv := hnum.div riemannZeta_residue_one one_ne_zero
    simp only [zero_div] at hdiv
    exact hdiv.congr' hcongr.symm
  have hC : Filter.Tendsto (fun s : ℂ => Complex.Gammaℝ s) (𝓝[≠] 1) (𝓝 1) := by
    have hd : DifferentiableAt ℂ Complex.Gammaℝ 1 :=
      (hasDerivAt_Gammaℝ (show (0 : ℝ) < (1 : ℂ).re by simp)).differentiableAt
    have ht := hd.continuousAt.tendsto
    rw [Complex.Gammaℝ_one] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hD : Filter.Tendsto (fun s : ℂ => (s - 1) * deriv Complex.Gammaℝ s) (𝓝[≠] 1)
      (𝓝 0) := by
    have h := ht1.mul (continuousAt_deriv_gammaR_one.tendsto.mono_left
      nhdsWithin_le_nhds)
    simpa using h
  have hE : Filter.Tendsto (fun s : ℂ => (x : ℂ) ^ s) (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
    have h : Filter.Tendsto (fun s : ℂ => (x : ℂ) ^ s) (𝓝 1) (𝓝 ((x : ℂ) ^ (1 : ℂ))) :=
      (continuousAt_const_cpow (a := (x : ℂ)) (b := (1 : ℂ)) hxne).tendsto
    rw [Complex.cpow_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hF : Filter.Tendsto (fun s : ℂ => s * (s + 1)) (𝓝[≠] 1) (𝓝 2) := by
    have hid : Filter.Tendsto (fun s : ℂ => s) (𝓝[≠] 1) (𝓝 1) := by
      have h : Filter.Tendsto (fun s : ℂ => s) (𝓝 1) (𝓝 1) :=
        (continuousAt_id (x := (1 : ℂ))).tendsto
      exact h.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := ({1} : Set ℂ)ᶜ))
    have h2 : Filter.Tendsto (fun s : ℂ => s + 1) (𝓝[≠] 1) (𝓝 (1 + 1)) :=
      hid.add_const 1
    have h := hid.mul h2
    have hlim : (1 : ℂ) * (1 + 1) = 2 := by norm_num
    rw [hlim] at h
    exact h
  have hfirst : Filter.Tendsto (fun s : ℂ => deriv zetaReg s * ((s - 1) / riemannZeta s))
      (𝓝[≠] 1) (𝓝 0) := by
    have h := hA.mul hB
    have hlim : deriv zetaReg 1 * (0 : ℂ) = 0 := mul_zero _
    rw [hlim] at h
    exact h
  have hsecond : Filter.Tendsto (fun s : ℂ =>
      (Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s)
        / ((Complex.Gammaℝ s) ^ 2 * ((s - 1) * riemannZeta s))) (𝓝[≠] 1) (𝓝 1) := by
    have h := (hC.add hD).div ((hC.pow 2).mul riemannZeta_residue_one) (by norm_num)
    have hlim : ((1 : ℂ) + 0) / ((1 : ℂ) ^ 2 * 1) = 1 := by norm_num
    rw [hlim] at h
    exact h
  have hfrac : Filter.Tendsto (fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))) (𝓝[≠] 1)
      (𝓝 ((x : ℂ) / 2)) :=
    hE.div hF (by norm_num)
  have hGood : Filter.Tendsto (fun s : ℂ => -((deriv zetaReg s * ((s - 1) / riemannZeta s))
      - (Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s)
        / ((Complex.Gammaℝ s) ^ 2 * ((s - 1) * riemannZeta s)))
      * ((x : ℂ) ^ s / (s * (s + 1)))) (𝓝[≠] 1) (𝓝 ((x : ℂ) / 2)) := by
    have h := ((hfirst.sub hsecond).neg).mul hfrac
    have hlim : -((0 : ℂ) - 1) * ((x : ℂ) / 2) = (x : ℂ) / 2 := by simp
    rw [hlim] at h
    exact h
  have heq : (fun s => (s - 1) * perronIntegrand (1 : DirichletCharacter ℂ 1) x s)
      =ᶠ[𝓝[≠] 1]
      (fun s => -((deriv zetaReg s * ((s - 1) / riemannZeta s))
      - (Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s)
        / ((Complex.Gammaℝ s) ^ 2 * ((s - 1) * riemannZeta s)))
      * ((x : ℂ) ^ s / (s * (s + 1)))) := by
    filter_upwards [hgood] with s hs
    obtain ⟨hs1, _, hsζ⟩ := hs
    have hsre : (0 : ℝ) < s.re := by
      have h := Complex.abs_re_le_norm (s - 1)
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre] at h
      rw [abs_le] at h
      linarith [h.1]
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
    have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hderivEq : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        = deriv riemannZeta s := by
      congr 1
      exact DirichletCharacter.LFunction_modOne_eq
    have e1 : (s - 1) * perronIntegrand (1 : DirichletCharacter ℂ 1) x s
        = -((s - 1) * deriv riemannZeta s / riemannZeta s)
          * ((x : ℂ) ^ s / (s * (s + 1))) := by
      unfold perronIntegrand
      rw [hderivEq, DirichletCharacter.LFunction_modOne_eq]
      ring
    have e2 : (s - 1) * deriv riemannZeta s / riemannZeta s
        = deriv zetaReg s * ((s - 1) / riemannZeta s)
          - (Complex.Gammaℝ s + (s - 1) * deriv Complex.Gammaℝ s)
            / ((Complex.Gammaℝ s) ^ 2 * ((s - 1) * riemannZeta s)) := by
      rw [deriv_riemannZeta_eq_of_ne_one hsre hs1, deriv_one_div_mul_gammaR hsre hs1]
      field_simp
      ring
    rw [e1, e2]
  exact hGood.congr' heq.symm

-- Axiom audit for the proved theorems in this file.
#print axioms gamma_norm_le_poly_of_re_le_three
#print axioms completedRiemannZeta₀_norm_le_wide
#print axioms zetaXi_norm_le_wide
#print axioms divisor_sum_zetaXi_le_of_sup_bound
#print axioms zeta_interval_zero_count_weak
#print axioms gammaR_logDeriv_bound
#print axioms zetaXi_logDeriv_eq
#print axioms zetaLogDerivOffLineBound_of_zetaXiLogDerivBound
#print axioms differentiableAt_zetaReg
#print axioms zetaReg_analyticOnNhd_ball_one
#print axioms continuousAt_deriv_zetaReg_one
#print axioms gammaR_analyticOnNhd_ball_one
#print axioms continuousAt_deriv_gammaR_one
#print axioms zetaReg_eq
#print axioms deriv_riemannZeta_eq_of_ne_one
#print axioms deriv_one_div_mul_gammaR
#print axioms perronIntegrand_residue_one

end ExplicitFormulaCore
