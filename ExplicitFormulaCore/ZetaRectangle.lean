import ExplicitFormulaCore.ZetaAssembly

open scoped Topology

namespace ExplicitFormulaCore

/-!
# The ζ contour-shift assembly (3CORE-2, ZRECT burner, Dec 9, 2026)

Target: `zetaSmoothedAssemblyGap` (def in `SmoothedBound.lean`):
`zetaLogDerivOffLineBound → ∃ C ≥ 0, ∀ x ≥ 1,
‖chebPsiSmooth 1 x - x/2‖ ≤ C·√x·(log x)²`.

## Verdict — the target as stated is FALSE (proved here, §1)

At `x = 1` the left side is `‖0 - 1/2‖ = 1/2` (the smoothed sum at
`x = 1` is `0`: the only summand is `n = 1`, with `Λ 1 = 0` and weight
`1 - 1/1 = 0`), while the right side is `C·√1·(log 1)² = 0` for every
`C`. So the existential bound that `zetaSmoothedAssemblyGap` would
deliver is unconditionally false (`not_zetaSmoothedAssemblyBound`),
and hence the gap itself cannot follow from the (true, under GRH)
pole-subtracted bound (`zetaLogDerivOffLineBound →
¬ zetaSmoothedAssemblyGap`). The trace's sanity claim that the gap is
"TRUE as stated" was wrong — it confused this with Bach part 3
(`‖ψ_smooth(1,x) - x/2‖ ≤ √x/20 + 3`), whose `+ 3` constant is exactly
what saves the `x → 1` regime. The same flaw hits the level-1
`Spec.smoothed_explicit_bound` instance (its conclusion is the same
false existential, `not_smoothedExplicitBound_one_level_one`); the
combination theorem `smoothed_explicit_bound_one_of_zeta_gaps` is
unaffected as an implication (its hypothesis is the false gap), but it
can never be applied to a true conclusion at level 1.

The fix is the corrected form with `(log x + 1)²` in place of
`(log x)²` (equivalently `log (2x)`, or an additive constant): the
`+ 1` is `1` at `x = 1`, where the left side is `1/2`. That corrected
assembly is §2's `zetaSmoothedAssemblyGapCorrected`, and it is PROVED
here to follow from two exact missing lemmas, stated as `Prop` defs:

* `zetaResidueGapCorrected` — the ζ residue identity: the smoothed
  sum is `x/2` minus the multiplicity-weighted zero sum, up to
  `O(log x + 1)` (archimedean + trivial-zero error). Sign:
  `ψ_smooth = x/2 - ∑' ρ, m_ρ·x^ρ/(ρ(ρ+1)) + O(log x + 1)`, so
  `‖ψ_smooth - x/2 + ∑'‖ ≤ C·(log x + 1)`. For ζ the `O(1)` form is
  plausibly true too (unlike even `χ ≠ 1`, `ζ(0) = -1/2 ≠ 0`, so the
  Perron integrand has no double pole at `s = 0`); the `O(log x + 1)`
  form is stated to be safe at `x = 1` and to absorb any `log x`
  archimedean piece.
* `zetaZeroSumMultiplicityBoundGapCorrected` — the ζ analogue of the
  proved `zeroSumMultiplicityBoundGap_of_GRH` (`Multiplicity.lean`,
  `χ ≠ 1`): the multiplicity-weighted zero sum for ζ is
  `≪ √x·(log x + 1)²` under GRH. The `χ ≠ 1` proof does not transfer
  verbatim: its `log (N·x)` is `≥ log 2` from `N ≥ 2`, while at level
  1 `log x` vanishes at `x = 1` (the same `x = 1` flaw — the
  uncorrected `zeroSumMultiplicityBoundGap (1 : DirichletCharacter ℂ 1)`
  is false at `x = 1` for the same reason, since `‖∑'‖` at `x = 1`
  is the nonzero constant `‖∑_ρ m_ρ/(ρ(ρ+1))‖`).

§3 gives the proved pole-subtracted vertical/horizontal estimates for
the ζ Perron integrand — the estimates the rectangle route needs, from
the pole-subtracted bound `zetaLogDerivOffLineBound` (part 1, proved
in `ZetaAssembly.lean`) plus the proved residue limit
`perronIntegrand_residue_one` (Z7, the `x/2` pole term). What remains
after this file: the ζ rectangle residue identity (the finite-rectangle
identity with the `s = 1` pole term, the route to
`zetaResidueGapCorrected`) and the ζ zero-sum bound above (route:
multiplicity bound `m_ρ ≪ log (|γ| + 2)` from the proved sharp interval
count `zetaPoleRemoved_interval_zero_count` via the divisor of the
entire `zetaPoleRemoved`, then the dyadic-block replay of
`Multiplicity.lean` at level 1 with `(log x + 1)` in place of
`log (N·x)`).

No `sorry` in this file.
-/

/-! ## §1. The target as stated is FALSE -/

/-- The smoothed sum at `x = 1` is `0`. -/
theorem chebPsiSmooth_one_eq_zero_at_one :
    chebPsiSmooth (1 : DirichletCharacter ℂ 1) (1 : ℝ) = 0 := by
  unfold chebPsiSmooth
  norm_num

/-- The existential bound `zetaSmoothedAssemblyGap` would deliver is
unconditionally false: at `x = 1` the left side is `1/2` and the right
side is `0` for every `C`. -/
theorem not_zetaSmoothedAssemblyBound :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖ ≤
        C * Real.sqrt x * (Real.log x) ^ 2 := by
  rintro ⟨C, _hC0, hC⟩
  have h1 := hC 1 le_rfl
  rw [chebPsiSmooth_one_eq_zero_at_one] at h1
  have hLHS : ‖(0 : ℂ) - ((1 : ℝ) : ℂ) / 2‖ = (1 / 2 : ℝ) := by norm_num
  have hRHS : C * Real.sqrt (1 : ℝ) * (Real.log 1) ^ 2 = 0 := by simp
  rw [hLHS, hRHS] at h1
  norm_num at h1

/-- Hence the gap itself cannot follow from the pole-subtracted bound:
under `zetaLogDerivOffLineBound`, `zetaSmoothedAssemblyGap` is false.
(In particular the gap is not a corollary of part 1, proved or not.) -/
theorem not_zetaSmoothedAssemblyGap_of_bound
    (hB : zetaLogDerivOffLineBound) : ¬ zetaSmoothedAssemblyGap := by
  intro hGap
  exact not_zetaSmoothedAssemblyBound (hGap hB)

/-- The same flaw at the `Spec` level: the level-1 instance of the
`Spec.smoothed_explicit_bound` conclusion (as delivered by
`smoothed_explicit_bound_one_of_zeta_gaps`) is unconditionally false. -/
theorem not_smoothedExplicitBound_one_level_one :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x
          - mainTermSmooth (1 : DirichletCharacter ℂ 1) x‖ ≤
        C * Real.sqrt x * (Real.log ((1 : ℕ) * x)) ^ 2 := by
  rintro ⟨C, hC0, hC⟩
  apply not_zetaSmoothedAssemblyBound
  refine ⟨C, hC0, fun x hx => ?_⟩
  have h := hC x hx
  rw [mainTermSmooth_eq_of_one x] at h
  have hcast : ((1 : ℕ) : ℝ) * x = x := by norm_num
  rw [hcast] at h
  exact h

/-! ## §2. The corrected assembly: two exact gaps imply it -/

/-- (ζ residue gap, corrected) The ζ residue identity: the smoothed sum
is `x/2` minus the multiplicity-weighted zero sum, up to `O(log x + 1)`.
The `+ 1` (rather than `O(log x)`) is needed at `x = 1`, where `log x`
vanishes but the left side does not. -/
def zetaResidueGapCorrected : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
    ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
        + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
          zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖
      ≤ C * (Real.log x + 1)

/-- (ζ zero-sum gap, corrected) The multiplicity-weighted zero sum for ζ
is `≪ √x·(log x + 1)²` under GRH. The `+ 1` is needed at `x = 1`
(see the header: the uncorrected form with `(log x)²` is false there). -/
def zetaZeroSumMultiplicityBoundGapCorrected : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
    ‖∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
        zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ ≤
      C * Real.sqrt x * (Real.log x + 1) ^ 2

/-- (ζ assembly, corrected) The true form of the ζ assembly gap:
`‖ψ_smooth(1,x) - x/2‖ ≤ C·√x·(log x + 1)²` for `x ≥ 1`. -/
def zetaSmoothedAssemblyGapCorrected : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖ ≤
      C * Real.sqrt x * (Real.log x + 1) ^ 2

/-- The two corrected ζ gaps together imply the corrected ζ assembly:
the `O(log x + 1)` residue error is absorbed since
`log x + 1 ≤ √x·(log x + 1)²` for `x ≥ 1`
(`1 ≤ √x·(log x + 1)`). -/
theorem zetaSmoothedAssemblyGapCorrected_of_gaps
    (hRes : zetaResidueGapCorrected)
    (hSum : zetaZeroSumMultiplicityBoundGapCorrected) :
    zetaSmoothedAssemblyGapCorrected := by
  obtain ⟨C₁, hC₁, hR⟩ := hRes
  obtain ⟨C₂, hC₂, hS⟩ := hSum
  refine ⟨C₂ + C₁, add_nonneg hC₂ hC₁, fun x hx => ?_⟩
  obtain ⟨_, hRx⟩ := hR x hx
  obtain ⟨_, hSx⟩ := hS x hx
  have hsqrt : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hkey : Real.log x + 1 ≤ Real.sqrt x * (Real.log x + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt x * (Real.log x + 1) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Real.sqrt x * (Real.log x + 1) :=
            mul_le_mul hsqrt (by linarith) (by norm_num) (by positivity)
    calc Real.log x + 1 = (Real.log x + 1) * 1 := by ring
      _ ≤ (Real.log x + 1) * (Real.sqrt x * (Real.log x + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Real.sqrt x * (Real.log x + 1) ^ 2 := by ring
  calc ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖
      = ‖(chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
          + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)
          - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
          + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖
          + ‖∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * (Real.log x + 1)
          + C₂ * Real.sqrt x * (Real.log x + 1) ^ 2 :=
        add_le_add hRx hSx
    _ ≤ C₁ * (Real.sqrt x * (Real.log x + 1) ^ 2)
          + C₂ * Real.sqrt x * (Real.log x + 1) ^ 2 := by
        apply add_le_add _ le_rfl
        exact mul_le_mul_of_nonneg_left hkey hC₁
    _ = (C₂ + C₁) * Real.sqrt x * (Real.log x + 1) ^ 2 := by ring

/-! ## §3. Pole-subtracted vertical/horizontal estimates for the ζ integrand -/

/-- Vertical estimate for the ζ Perron integrand on `Re s = 1/2 + ε`,
from a pole-subtracted off-line bound: write
`(ζ'/ζ) = ((ζ'/ζ) + 1/(s-1)) - 1/(s-1)`; the first piece is bounded by
`(C₀/ε)·(log (|t|+2))²` by hypothesis, and on this line
`‖1/(s-1)‖ ≤ 1/(1/2 - ε) ≤ 4` (using `ε ≤ 1/4`). The kernel estimate
is the one from `perronIntegrand_norm_le_of_re_half_eps_offLine`. -/
theorem perronIntegrand_zeta_norm_le_of_re_half_eps {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
          + 1 / (s - 1)‖
        ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1 / 4) {t : ℝ} :
    ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x ((1/2 + ε) + t * Complex.I)‖
      ≤ ((C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4) * x ^ (1/2 + ε)
          * (2 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := (1/2 + ε) + t * Complex.I with hs
  have hsre : s.re = 1/2 + ε := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLboundPole : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1)‖
      ≤ (C₀ / ε) * (Real.log (|t| + 2)) ^ 2 := by
    have h := hbound s (by rw [hsre]) (by rw [hsre]; linarith)
    rwa [hsim] at h
  have hinv : ‖(1 : ℂ) / (s - 1)‖ ≤ 4 := by
    have hsq : ‖s - 1‖ ^ 2 = (1/2 - ε) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hnormge : (1/2 - ε) ≤ ‖s - 1‖ := by
      apply (sq_le_sq₀ (by linarith : (0:ℝ) ≤ 1/2 - ε) (norm_nonneg _)).mp
      rw [hsq]
      nlinarith [sq_nonneg t]
    rw [norm_div, norm_one]
    calc (1 : ℝ) / ‖s - 1‖ ≤ 1 / (1/2 - ε) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hnormge
      _ ≤ 4 := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < 1/2 - ε)]
          linarith
  have hLbound : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
      ≤ (C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4 := by
    have hdecomp : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
        = (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1))
          - 1 / (s - 1) := by ring
    calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
        = ‖(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1))
            - 1 / (s - 1)‖ := congrArg norm hdecomp
      _ ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1)‖
            + ‖(1 : ℂ) / (s - 1)‖ := norm_sub_le _ _
      _ ≤ (C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4 := add_le_add hLboundPole hinv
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
  have hcoeff0 : (0 : ℝ) ≤ (C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4 := by
    have h1 : (0 : ℝ) ≤ (C₀ / ε) * (Real.log (|t| + 2)) ^ 2 :=
      mul_nonneg (div_nonneg hC₀ hε.le) (sq_nonneg _)
    linarith
  have hnum : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ * x ^ (1/2 + ε)
      ≤ ((C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4) * x ^ (1/2 + ε) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/2) * (1 + t ^ 2) := by positivity
  have htarget : ((C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4) * x ^ (1/2 + ε)
        / ((1/2) * (1 + t ^ 2))
      = ((C₀ / ε) * (Real.log (|t| + 2)) ^ 2 + 4) * x ^ (1/2 + ε)
          * (2 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg hcoeff0 (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden

/-- Horizontal estimate for the ζ Perron integrand at height `T`, from a
pole-subtracted off-line bound: on `|Im s| = T` the polar piece satisfies
`‖1/(s-1)‖ ≤ 1/T ≤ 1` (since `|s - 1| ≥ |Im s| = T`), and the kernel
contributes `x²/T²` as in `perronIntegrand_norm_le_horizontal_of_offLine`. -/
theorem perronIntegrand_zeta_norm_le_horizontal {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ s : ℂ, 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
          + 1 / (s - 1)‖
        ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2)
    {x T : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hT : 1 ≤ T)
    {s : ℂ} (hsre2 : 1 / 2 + ε ≤ s.re) (hsre : s.re ≤ 2) (hsim : |s.im| = T) :
    ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x s‖
      ≤ ((C₀ / ε) * (Real.log (T + 2)) ^ 2 + 1) * x ^ 2 / T ^ 2 := by
  have hLboundPole : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1)‖
      ≤ (C₀ / ε) * (Real.log (T + 2)) ^ 2 := by
    have h := hbound s hsre2 hsre
    rwa [hsim] at h
  have hinv : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    have hge : T ≤ ‖s - 1‖ := by
      have h := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = s.im := by simp
      rw [him, hsim] at h
      exact h
    have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ (1 : ℝ) / T := by
      rw [norm_div, norm_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hge
    have h2 : (1 : ℝ) / T ≤ 1 := by
      rw [div_le_one (by linarith : (0:ℝ) < T)]
      linarith
    exact le_trans h1 h2
  have hLbound : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
      ≤ (C₀ / ε) * (Real.log (T + 2)) ^ 2 + 1 := by
    have hdecomp : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
        = (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1))
          - 1 / (s - 1) := by ring
    calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
        = ‖(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1))
            - 1 / (s - 1)‖ := congrArg norm hdecomp
      _ ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s + 1 / (s - 1)‖
            + ‖(1 : ℂ) / (s - 1)‖ := norm_sub_le _ _
      _ ≤ (C₀ / ε) * (Real.log (T + 2)) ^ 2 + 1 := add_le_add hLboundPole hinv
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
  have hcoeff0 : (0 : ℝ) ≤ (C₀ / ε) * (Real.log (T + 2)) ^ 2 + 1 := by
    have h1 : (0 : ℝ) ≤ (C₀ / ε) * (Real.log (T + 2)) ^ 2 :=
      mul_nonneg (div_nonneg hC₀ hε.le) (sq_nonneg _)
    linarith
  have hnum : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ * ‖(x : ℂ) ^ s‖
      ≤ ((C₀ / ε) * (Real.log (T + 2)) ^ 2 + 1) * x ^ 2 :=
    mul_le_mul hLbound hpow (norm_nonneg _) hcoeff0
  exact div_le_div₀
    (mul_nonneg hcoeff0 (by positivity))
    hnum (by positivity : (0:ℝ) < T ^ 2) hden

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.chebPsiSmooth_one_eq_zero_at_one
#print axioms ExplicitFormulaCore.not_zetaSmoothedAssemblyBound
#print axioms ExplicitFormulaCore.not_zetaSmoothedAssemblyGap_of_bound
#print axioms ExplicitFormulaCore.not_smoothedExplicitBound_one_level_one
#print axioms ExplicitFormulaCore.zetaSmoothedAssemblyGapCorrected_of_gaps
#print axioms ExplicitFormulaCore.perronIntegrand_zeta_norm_le_of_re_half_eps
#print axioms ExplicitFormulaCore.perronIntegrand_zeta_norm_le_horizontal
