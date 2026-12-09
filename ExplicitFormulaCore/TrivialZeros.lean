import ExplicitFormulaCore.RectanglePoles
import ExplicitFormulaCore.LeftHalfPlane

/-!
# Explicit-formula core — trivial zeros of Dirichlet L-functions (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (Stage F). Status: see `research/E-TRACE-RECT.md` (Stage F section).

Target: `perronPoleData` — the last remaining analytic input for `(R)`
`rectangleResidueIdentity`. Scope (see trace F0): primitive `χ ≠ 1`
only — `perronPoleData` is FALSE for `χ = 1` and for imprimitive `χ`.

What is proved here (all exit 0, standard axioms only):

* F1a — the gamma-factor zero classification: `γ_χ(s) = 0` exactly at
  the negative integers of the right parity (even: `-2n`; odd:
  `-(2n+1)`), from `Complex.Gamma_eq_zero_iff`.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## F1a: the gamma-factor zero classification -/

/-- The gamma factor vanishes exactly at the even non-positive integers,
for even `χ`. -/
theorem gammaFactor_eq_zero_iff_of_even {χ : DirichletCharacter ℂ N} (hχ : χ.Even)
    {s : ℂ} :
    DirichletCharacter.gammaFactor χ s = 0 ↔ ∃ n : ℕ, s = -((2 * n : ℕ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  rw [hχ.gammaFactor_def, Complex.Gammaℝ_def, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hcpow
    · rw [Complex.Gamma_eq_zero_iff] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by push_cast; linear_combination 2 * hm⟩
  · rintro ⟨n, rfl⟩
    right
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨n, by push_cast; ring⟩

/-- The gamma factor vanishes exactly at the odd negative integers,
for odd `χ`. -/
theorem gammaFactor_eq_zero_iff_of_odd {χ : DirichletCharacter ℂ N} (hχ : χ.Odd)
    {s : ℂ} :
    DirichletCharacter.gammaFactor χ s = 0 ↔ ∃ n : ℕ, s = -((2 * n + 1 : ℕ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcpow : (Real.pi : ℂ) ^ (-(s + 1) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  rw [hχ.gammaFactor_def, Complex.Gammaℝ_def, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hcpow
    · rw [Complex.Gamma_eq_zero_iff] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by push_cast; linear_combination 2 * hm⟩
  · rintro ⟨n, rfl⟩
    right
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨n, by push_cast; ring⟩

/-- The gamma factor is nonzero off the trivial-zero points (even case). -/
theorem gammaFactor_ne_zero_of_even {χ : DirichletCharacter ℂ N} (hχ : χ.Even)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -((2 * n : ℕ) : ℂ)) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rw [Ne, gammaFactor_eq_zero_iff_of_even hχ]
  push Not
  exact hs

/-- The gamma factor is nonzero off the trivial-zero points (odd case). -/
theorem gammaFactor_ne_zero_of_odd {χ : DirichletCharacter ℂ N} (hχ : χ.Odd)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -((2 * n + 1 : ℕ) : ℂ)) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rw [Ne, gammaFactor_eq_zero_iff_of_odd hχ]
  push Not
  exact hs

/-! ## F1b: the completed function does not vanish for `Re s ≤ 0` -/

/-- The completed L-function of a primitive nontrivial character does not
vanish in the closed left half-plane: via the functional equation,
`ξ_χ(s) = N^{1/2-s}·W(χ)·ξ_{χ⁻¹}(1-s)`, and `ξ_{χ⁻¹}` is nonzero at
`Re ≥ 1` (`L ≠ 0` there, `γ ≠ 0`). -/
theorem completedLFunction_ne_zero_of_re_nonpos {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N : ℂ) ^ ((1 - s) - 1 / 2) * DirichletCharacter.rootNumber χ
        * DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχ.completedLFunction_one_sub (1 - s)
    rw [show (1 : ℂ) - (1 - s) = s by ring] at h
    exact h
  rw [hFE]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hN)
  · exact rootNumber_ne_zero_of_primitive hχ hχ1
  · have h1s : (1 : ℝ) ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hL : DirichletCharacter.LFunction χ⁻¹ (1 - s) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) h1s
    have hγ : DirichletCharacter.gammaFactor χ⁻¹ (1 - s) ≠ 0 :=
      gammaFactor_ne_zero_of_pos_re (by
        simp only [Complex.sub_re, Complex.one_re]
        linarith)
    have h1s0 : (1 - s) ≠ 0 := by
      intro h
      have hre : (1 - s).re = 0 := by rw [h]; simp
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith
    rw [completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl h1s0) hγ]
    exact mul_ne_zero hL hγ

/-! ## F1c: the L-function classification for `Re s ≤ 0` -/

/-- `N ≠ 1` for a nontrivial character: mod 1, `0 = 1`, so every
character is trivial. -/
theorem level_ne_one_of_ne_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    N ≠ 1 := by
  rintro rfl
  apply hχ
  ext a
  have h01 : (0 : ZMod 1) = 1 := by
    have h := CharP.cast_eq_zero (ZMod 1) 1
    rw [Nat.cast_one] at h
    exact h.symm
  have ha : (a : ZMod 1) = 1 := by
    calc (a : ZMod 1) = (a : ZMod 1) * 1 := (mul_one _).symm
      _ = (a : ZMod 1) * 0 := by rw [h01]
      _ = 0 := mul_zero _
      _ = 1 := h01
  rw [ha]
  simp

/-- `L` vanishes at the even trivial zeros `-2n` (primitive `χ ≠ 1` is
not needed here — only `χ ≠ 1`, via `N ≠ 1`): `L = ξ/γ` and `γ = 0`
there (Mathlib's `LFunction_eq_completed_div_gammaFactor` is stated
so it holds at the poles of the gamma factor as well). -/
theorem LFunction_eq_zero_of_trivial_even {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hpar : χ.Even) (n : ℕ) :
    DirichletCharacter.LFunction χ (-((2 * n : ℕ) : ℂ)) = 0 := by
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ
  have hγ : DirichletCharacter.gammaFactor χ (-((2 * n : ℕ) : ℂ)) = 0 := by
    rw [gammaFactor_eq_zero_iff_of_even hpar]
    exact ⟨n, rfl⟩
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ
    (-((2 * n : ℕ) : ℂ)) (Or.inr hN1)
  rw [hγ, div_zero] at h
  exact h

/-- `L` vanishes at the odd trivial zeros `-(2n+1)`. -/
theorem LFunction_eq_zero_of_trivial_odd {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hpar : χ.Odd) (n : ℕ) :
    DirichletCharacter.LFunction χ (-((2 * n + 1 : ℕ) : ℂ)) = 0 := by
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ
  have hγ : DirichletCharacter.gammaFactor χ (-((2 * n + 1 : ℕ) : ℂ)) = 0 := by
    rw [gammaFactor_eq_zero_iff_of_odd hpar]
    exact ⟨n, rfl⟩
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ
    (-((2 * n + 1 : ℕ) : ℂ)) (Or.inr hN1)
  rw [hγ, div_zero] at h
  exact h

/-- `L` is nonzero at `Re s ≤ 0` off the even trivial zeros. -/
theorem LFunction_ne_zero_of_re_nonpos_of_not_trivial_even
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hprim : χ.IsPrimitive)
    (hpar : χ.Even) {s : ℂ} (hs : s.re ≤ 0)
    (hnot : ∀ n : ℕ, s ≠ -((2 * n : ℕ) : ℂ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hγ : DirichletCharacter.gammaFactor χ s ≠ 0 :=
    gammaFactor_ne_zero_of_even hpar hnot
  have hξ : DirichletCharacter.completedLFunction χ s ≠ 0 :=
    completedLFunction_ne_zero_of_re_nonpos hprim hχ hs
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inr hN1) hγ] at hξ
  intro hL
  exact hξ (by rw [hL, zero_mul])

/-- `L` is nonzero at `Re s ≤ 0` off the odd trivial zeros. -/
theorem LFunction_ne_zero_of_re_nonpos_of_not_trivial_odd
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hprim : χ.IsPrimitive)
    (hpar : χ.Odd) {s : ℂ} (hs : s.re ≤ 0)
    (hnot : ∀ n : ℕ, s ≠ -((2 * n + 1 : ℕ) : ℂ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hγ : DirichletCharacter.gammaFactor χ s ≠ 0 :=
    gammaFactor_ne_zero_of_odd hpar hnot
  have hξ : DirichletCharacter.completedLFunction χ s ≠ 0 :=
    completedLFunction_ne_zero_of_re_nonpos hprim hχ hs
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inr hN1) hγ] at hξ
  intro hL
  exact hξ (by rw [hL, zero_mul])

/-- The trivial-zero classification for `Re s ≤ 0` (primitive `χ ≠ 1`):
`L(s,χ) = 0` exactly at the negative integers of the right parity. -/
theorem LFunction_eq_zero_iff_of_re_nonpos {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) :
    DirichletCharacter.LFunction χ s = 0 ↔
      (χ.Even ∧ ∃ n : ℕ, s = -((2 * n : ℕ) : ℂ)) ∨
      (χ.Odd ∧ ∃ n : ℕ, s = -((2 * n + 1 : ℕ) : ℂ)) := by
  constructor
  · intro hL
    rcases χ.even_or_odd with hpar | hpar
    · left
      refine ⟨hpar, ?_⟩
      by_contra hcon
      push Not at hcon
      exact LFunction_ne_zero_of_re_nonpos_of_not_trivial_even hχ hprim hpar hs
        hcon hL
    · right
      refine ⟨hpar, ?_⟩
      by_contra hcon
      push Not at hcon
      exact LFunction_ne_zero_of_re_nonpos_of_not_trivial_odd hχ hprim hpar hs
        hcon hL
  · rintro (⟨hpar, n, rfl⟩ | ⟨hpar, n, rfl⟩)
    · exact LFunction_eq_zero_of_trivial_even hχ hpar n
    · exact LFunction_eq_zero_of_trivial_odd hχ hpar n

/-- `L` is nonzero for `Re s ≤ 2` off the trivial zeros and off the
critical-strip zeros: `Re ≤ 0` is F1c, `0 < Re < 1` is the definition
of `LZeros`, `Re ≥ 1` is Mathlib nonvanishing. -/
theorem LFunction_ne_zero_of_re_le_two {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) {s : ℂ} (hs2 : s.re ≤ 2)
    (htriv : (χ.Even → ∀ n : ℕ, s ≠ -((2 * n : ℕ) : ℂ)) ∧
             (χ.Odd → ∀ n : ℕ, s ≠ -((2 * n + 1 : ℕ) : ℂ)))
    (hLZ : s ∉ LZeros χ) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hs0 : s.re ≤ 0
  · rcases χ.even_or_odd with hpar | hpar
    · exact LFunction_ne_zero_of_re_nonpos_of_not_trivial_even hχ hprim hpar hs0
        (htriv.1 hpar)
    · exact LFunction_ne_zero_of_re_nonpos_of_not_trivial_odd hχ hprim hpar hs0
        (htriv.2 hpar)
  · have hs0' : 0 < s.re := lt_of_not_ge hs0
    by_cases hs1 : s.re < 1
    · intro hL
      exact hLZ ⟨hL, hs0', hs1⟩
    · have hs1' : 1 ≤ s.re := not_lt.mp hs1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs1'

/-! ## F1d: trivial zeros are simple — the local form of `1/Γ` -/

/-- The Gamma recurrence, iterated: `Γ(w+n) = (∏_{j<n} (w+j)) · Γ(w)`
whenever no factor vanishes. -/
theorem Gamma_add_natCast {n : ℕ} {w : ℂ}
    (hw : ∀ j ∈ Finset.range n, w + (j : ℂ) ≠ 0) :
    Complex.Gamma (w + (n : ℂ))
      = (∏ j ∈ Finset.range n, (w + (j : ℂ))) * Complex.Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw' : ∀ j ∈ Finset.range n, w + (j : ℂ) ≠ 0 := by
      intro j hj
      apply hw j
      rw [Finset.mem_range] at hj ⊢
      omega
    have hwn : w + (n : ℂ) ≠ 0 :=
      hw n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hcast : w + (((n + 1 : ℕ)) : ℂ) = (w + (n : ℂ)) + 1 := by
      push_cast
      ring
    rw [hcast, Complex.Gamma_add_one _ hwn, ih hw', Finset.prod_range_succ]
    ring

/-- A finite product of linear factors is analytic everywhere. -/
theorem analyticAt_prod_linear {ι : Type*} {s : Finset ι} {c : ι → ℂ} {z : ℂ} :
    AnalyticAt ℂ (fun w => ∏ j ∈ s, (w + c j)) z := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty]
    exact analyticAt_const
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    exact ((analyticAt_id).add analyticAt_const).mul ih

/-- Near `w₀ = -n`, `(Γ w)⁻¹ = (w - w₀) * θ(w)` with `θ` analytic at
`w₀` and `θ(w₀) ≠ 0`: the reciprocal of Gamma has a simple zero at
every non-positive integer. -/
theorem Gamma_inv_eventuallyEq_mul {n : ℕ} :
    ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ (-(n : ℂ)) ∧ θ (-(n : ℂ)) ≠ 0 ∧
      (fun w => (Complex.Gamma w)⁻¹)
        =ᶠ[𝓝 (-(n : ℂ))] (fun w => (w - -(n : ℂ)) * θ w) := by
  classical
  refine ⟨fun w => (∏ j ∈ Finset.range n, (w + (j : ℂ)))
      / Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)), ?_, ?_, ?_⟩
  · -- `θ` is analytic at `-n`: the denominator is `Γ(1) = 1` there.
    have h1ne : ∀ m : ℕ,
        (-(n : ℂ)) + ((n + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := by
      intro m h
      have e : (-(n : ℂ)) + ((n + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
      rw [e] at h
      have hre := congrArg Complex.re h
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    apply AnalyticAt.div
    · exact analyticAt_prod_linear
    · -- `Γ(w + (n+1))` is analytic at `-n`: it is differentiable on
      -- the ball of radius `1/2` there.
      have hdiff : DifferentiableOn ℂ
          (fun w => Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)))
          (Metric.ball (-(n : ℂ)) (1 / 2)) := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hdist : ‖w + (n : ℂ)‖ < 1 / 2 := by rwa [sub_neg_eq_add] at hw
        have hc : ∀ m : ℕ, w + ((n + 1 : ℕ) : ℂ) ≠ -(m : ℂ) := by
          intro m h
          have hRe : (-(1 / 2 : ℝ)) < (w + (n : ℂ)).re := by
            have h1 := Complex.abs_re_le_norm (w + (n : ℂ))
            have h2 : |(w + (n : ℂ)).re| < 1 / 2 := lt_of_le_of_lt h1 hdist
            exact (abs_lt.mp h2).1
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at hre
          push_cast at hre
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hcast2 : (w + (n : ℂ)).re = w.re + (n : ℝ) := by
            simp only [Complex.add_re, Complex.natCast_re]
          linarith
        exact ((Complex.differentiableAt_Gamma _ hc).comp w
          (differentiableAt_id.add_const _)).differentiableWithinAt
      exact hdiff.analyticAt (Metric.ball_mem_nhds _ (by norm_num))
    · have e : (-(n : ℂ)) + ((n + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
      rw [e, Complex.Gamma_one]
      exact one_ne_zero
  · -- `θ(-n) = ∏_{j<n} (-n+j) ≠ 0` (the product is `(-1)^n · n!`).
    have hden : Complex.Gamma ((-(n : ℂ)) + ((n + 1 : ℕ) : ℂ)) = 1 := by
      have e : (-(n : ℂ)) + ((n + 1 : ℕ) : ℂ) = 1 := by push_cast; ring
      rw [e, Complex.Gamma_one]
    show (∏ j ∈ Finset.range n, ((-(n : ℂ)) + (j : ℂ)))
        / Complex.Gamma ((-(n : ℂ)) + ((n + 1 : ℕ) : ℂ)) ≠ 0
    rw [hden, div_one]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_range] at hj
    have hne : (-(n : ℂ)) + (j : ℂ) ≠ 0 := by
      have e : (-(n : ℂ)) + (j : ℂ) = -(((n - j : ℕ)) : ℂ) := by
        rw [Nat.cast_sub (Nat.le_of_lt hj)]
        push_cast
        ring
      rw [e, ne_eq, neg_eq_zero]
      exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hj)
    exact hne
  · -- The identity on the ball of radius `1/2` around `-n`.
    refine Metric.eventually_nhds_iff_ball.mpr ⟨1 / 2, by norm_num, fun w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdist : ‖w + (n : ℂ)‖ < 1 / 2 := by rwa [sub_neg_eq_add] at hw
    by_cases hw0 : w = -(n : ℂ)
    · subst hw0
      have hΓ : Complex.Gamma (-(n : ℂ)) = 0 := by
        rw [Complex.Gamma_eq_zero_iff]
        exact ⟨n, rfl⟩
      show (Complex.Gamma (-(n : ℂ)))⁻¹
          = (-(n : ℂ) - -(n : ℂ)) * ((∏ j ∈ Finset.range n, ((-(n : ℂ)) + (j : ℂ)))
            / Complex.Gamma ((-(n : ℂ)) + ((n + 1 : ℕ) : ℂ)))
      rw [hΓ, inv_zero]
      simp
    · -- Every factor `w + j`, `j ≤ n`, is nonzero on this ball.
      have hfac : ∀ j ∈ Finset.range (n + 1), w + (j : ℂ) ≠ 0 := by
        intro j hj
        rw [Finset.mem_range] at hj
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjn | hjn
        · rw [hjn]
          rw [← sub_neg_eq_add]
          exact sub_ne_zero.mpr hw0
        · by_contra hzero
          have hwj : w = -(j : ℂ) := by linear_combination hzero
          have hwn2 : w + (n : ℂ) = (((n - j : ℕ)) : ℂ) := by
            rw [hwj, Nat.cast_sub (Nat.le_of_lt hjn)]
            push_cast
            ring
          have hnorm : ‖w + (n : ℂ)‖ = ((n - j : ℕ) : ℝ) := by
            rw [hwn2, Complex.norm_natCast]
          have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hjn)
          linarith
      have hprod := Gamma_add_natCast (n := n + 1) (w := w) hfac
      have hP : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => hfac j hj)
      have hPeq : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))
          = (w + (n : ℂ)) * (∏ j ∈ Finset.range n, (w + (j : ℂ))) := by
        rw [Finset.prod_range_succ]
        ring
      -- `Γ(w + (n+1)) ≠ 0`: its real part is `> 1/2`.
      have hΓne : Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)) ≠ 0 := by
        apply Complex.Gamma_ne_zero
        intro m h
        have hRe : (-(1 / 2 : ℝ)) < (w + (n : ℂ)).re := by
          have h1 := Complex.abs_re_le_norm (w + (n : ℂ))
          have h2 : |(w + (n : ℂ)).re| < 1 / 2 := lt_of_le_of_lt h1 hdist
          exact (abs_lt.mp h2).1
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re] at hre
        push_cast at hre
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hcast2 : (w + (n : ℂ)).re = w.re + (n : ℝ) := by
          simp only [Complex.add_re, Complex.natCast_re]
        linarith
      have hΓw : Complex.Gamma w = Complex.Gamma (w + ((n + 1 : ℕ) : ℂ))
          / (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) := by
        rw [eq_div_iff hP, hprod]
        ring
      show (Complex.Gamma w)⁻¹
          = (w - -(n : ℂ)) * ((∏ j ∈ Finset.range n, (w + (j : ℂ)))
            / Complex.Gamma (w + ((n + 1 : ℕ) : ℂ)))
      rw [hΓw, inv_div, hPeq]
      have hsub : w - -(n : ℂ) = w + (n : ℂ) := by ring
      rw [hsub, mul_div_assoc]

/-- The reciprocal gamma factor near an even trivial zero: `ψ(s) = 1/γ(s)`
satisfies `ψ(s) = (s - s₀) * η(s)` near `s₀ = -2n`, with `η` analytic
at `s₀` and `η(s₀) ≠ 0`. -/
theorem gammaFactor_inv_eventuallyEq_mul_even {χ : DirichletCharacter ℂ N}
    (hχ : χ.Even) (n : ℕ) :
    ∃ η : ℂ → ℂ, AnalyticAt ℂ η (-((2 * n : ℕ) : ℂ)) ∧
      η (-((2 * n : ℕ) : ℂ)) ≠ 0 ∧
      (fun s => (DirichletCharacter.gammaFactor χ s)⁻¹)
        =ᶠ[𝓝 (-((2 * n : ℕ) : ℂ))]
          (fun s => (s - -((2 * n : ℕ) : ℂ)) * η s) := by
  obtain ⟨θ, hθA, hθ0, hθeq⟩ := Gamma_inv_eventuallyEq_mul (n := n)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun s => (Real.pi : ℂ) ^ (s / 2) * (1 / 2) * θ (s / 2), ?_, ?_, ?_⟩
  · -- `η` is analytic at `s₀ = -2n`.
    have hcpow : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) := by
      intro s
      have hlin : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) s :=
        (hasDerivAt_id s).div_const 2
      exact (hlin.const_cpow (Or.inl hpi)).differentiableAt
    have hθcomp : AnalyticAt ℂ (fun s => θ (s / 2)) (-((2 * n : ℕ) : ℂ)) := by
      have h1 : (-((2 * n : ℕ) : ℂ)) / 2 = -(n : ℂ) := by push_cast; ring
      have hθA' : AnalyticAt ℂ θ ((fun s => s / 2) (-((2 * n : ℕ) : ℂ))) := by
        show AnalyticAt ℂ θ ((-((2 * n : ℕ) : ℂ)) / 2)
        rw [h1]
        exact hθA
      have hg : AnalyticAt ℂ (fun s => s / 2) (-((2 * n : ℕ) : ℂ)) :=
        (analyticAt_id).div_const
      show AnalyticAt ℂ (θ ∘ (fun s => s / 2)) (-((2 * n : ℕ) : ℂ))
      exact AnalyticAt.comp (g := θ) (f := fun s => s / 2)
        (x := -((2 * n : ℕ) : ℂ)) hθA' hg
    exact ((hcpow.analyticAt _).mul analyticAt_const).mul hθcomp
  · -- `η(s₀) = π^{-n} · (1/2) · θ(-n) ≠ 0`.
    show (Real.pi : ℂ) ^ ((-((2 * n : ℕ) : ℂ)) / 2) * (1 / 2)
        * θ ((-((2 * n : ℕ) : ℂ)) / 2) ≠ 0
    have h1 : (-((2 * n : ℕ) : ℂ)) / 2 = -(n : ℂ) := by push_cast; ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (by norm_num)) hθ0
  · -- The identity on a ball around `s₀`, from the `Γ`-identity at `s₀/2`.
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hθeq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨2 * ε, by positivity, fun s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs2 : s / 2 ∈ Metric.ball (-(n : ℂ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : s / 2 - -(n : ℂ) = (s - -((2 * n : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [e, norm_div, h2norm]
      linarith [hs]
    have hΓid : (Complex.Gamma (s / 2))⁻¹ = (s / 2 - -(n : ℂ)) * θ (s / 2) :=
      hball (s / 2) hs2
    have hπinv : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
      have e : (-s / 2 : ℂ) = -(s / 2) := by ring
      rw [e, Complex.cpow_neg, inv_inv]
    have hψ : (DirichletCharacter.gammaFactor χ s)⁻¹
        = (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
      rw [hχ.gammaFactor_def, Complex.Gammaℝ_def, mul_inv_rev, hπinv, mul_comm]
    show (DirichletCharacter.gammaFactor χ s)⁻¹
        = (s - -((2 * n : ℕ) : ℂ)) * ((Real.pi : ℂ) ^ (s / 2) * (1 / 2) * θ (s / 2))
    rw [hψ, hΓid]
    have e : s / 2 - -(n : ℂ) = (s - -((2 * n : ℕ) : ℂ)) * (1 / 2) := by
      push_cast; ring
    rw [e]
    ring

/-- The reciprocal gamma factor near an odd trivial zero: `ψ(s) = 1/γ(s)`
satisfies `ψ(s) = (s - s₀) * η(s)` near `s₀ = -(2n+1)`, with `η`
analytic at `s₀` and `η(s₀) ≠ 0`. -/
theorem gammaFactor_inv_eventuallyEq_mul_odd {χ : DirichletCharacter ℂ N}
    (hχ : χ.Odd) (n : ℕ) :
    ∃ η : ℂ → ℂ, AnalyticAt ℂ η (-((2 * n + 1 : ℕ) : ℂ)) ∧
      η (-((2 * n + 1 : ℕ) : ℂ)) ≠ 0 ∧
      (fun s => (DirichletCharacter.gammaFactor χ s)⁻¹)
        =ᶠ[𝓝 (-((2 * n + 1 : ℕ) : ℂ))]
          (fun s => (s - -((2 * n + 1 : ℕ) : ℂ)) * η s) := by
  obtain ⟨θ, hθA, hθ0, hθeq⟩ := Gamma_inv_eventuallyEq_mul (n := n)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun s => (Real.pi : ℂ) ^ ((s + 1) / 2) * (1 / 2) * θ ((s + 1) / 2),
    ?_, ?_, ?_⟩
  · -- `η` is analytic at `s₀ = -(2n+1)`.
    have hcpow : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s + 1) / 2)) := by
      intro s
      have hlin : HasDerivAt (fun s : ℂ => (s + 1) / 2) (1 / 2) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).div_const (2 : ℂ)
      exact (hlin.const_cpow (Or.inl hpi)).differentiableAt
    have hθcomp : AnalyticAt ℂ (fun s => θ ((s + 1) / 2))
        (-((2 * n + 1 : ℕ) : ℂ)) := by
      have h1 : (-((2 * n + 1 : ℕ) : ℂ) + 1) / 2 = -(n : ℂ) := by
        push_cast; ring
      have hθA' : AnalyticAt ℂ θ
          ((fun s => (s + 1) / 2) (-((2 * n + 1 : ℕ) : ℂ))) := by
        show AnalyticAt ℂ θ (((-((2 * n + 1 : ℕ) : ℂ) + 1) / 2))
        rw [h1]
        exact hθA
      have hg : AnalyticAt ℂ (fun s => (s + 1) / 2) (-((2 * n + 1 : ℕ) : ℂ)) := by
        have h : AnalyticAt ℂ (fun s => s + 1) (-((2 * n + 1 : ℕ) : ℂ)) :=
          (analyticAt_id).add analyticAt_const
        exact h.div_const
      show AnalyticAt ℂ (θ ∘ (fun s => (s + 1) / 2)) (-((2 * n + 1 : ℕ) : ℂ))
      exact AnalyticAt.comp (g := θ) (f := fun s => (s + 1) / 2)
        (x := -((2 * n + 1 : ℕ) : ℂ)) hθA' hg
    exact ((hcpow.analyticAt _).mul analyticAt_const).mul hθcomp
  · -- `η(s₀) = π^{-n} · (1/2) · θ(-n) ≠ 0`.
    show (Real.pi : ℂ) ^ ((-((2 * n + 1 : ℕ) : ℂ) + 1) / 2) * (1 / 2)
        * θ ((-((2 * n + 1 : ℕ) : ℂ) + 1) / 2) ≠ 0
    have h1 : (-((2 * n + 1 : ℕ) : ℂ) + 1) / 2 = -(n : ℂ) := by
      push_cast; ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (by norm_num)) hθ0
  · -- The identity on a ball around `s₀`, from the `Γ`-identity at `(s₀+1)/2`.
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hθeq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨2 * ε, by positivity, fun s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs2 : (s + 1) / 2 ∈ Metric.ball (-(n : ℂ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have e : (s + 1) / 2 - -(n : ℂ)
          = (s - -((2 * n + 1 : ℕ) : ℂ)) / 2 := by
        push_cast; ring
      have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [e, norm_div, h2norm]
      linarith [hs]
    have hΓid : (Complex.Gamma ((s + 1) / 2))⁻¹
        = ((s + 1) / 2 - -(n : ℂ)) * θ ((s + 1) / 2) :=
      hball ((s + 1) / 2) hs2
    have hπinv : ((Real.pi : ℂ) ^ (-(s + 1) / 2))⁻¹
        = (Real.pi : ℂ) ^ ((s + 1) / 2) := by
      have e : (-(s + 1) / 2 : ℂ) = -((s + 1) / 2) := by ring
      rw [e, Complex.cpow_neg, inv_inv]
    have hψ : (DirichletCharacter.gammaFactor χ s)⁻¹
        = (Real.pi : ℂ) ^ ((s + 1) / 2) * (Complex.Gamma ((s + 1) / 2))⁻¹ := by
      rw [hχ.gammaFactor_def, Complex.Gammaℝ_def, mul_inv_rev, hπinv, mul_comm]
    show (DirichletCharacter.gammaFactor χ s)⁻¹
        = (s - -((2 * n + 1 : ℕ) : ℂ)) * ((Real.pi : ℂ) ^ ((s + 1) / 2) * (1 / 2)
          * θ ((s + 1) / 2))
    rw [hψ, hΓid]
    have e : (s + 1) / 2 - -(n : ℂ)
        = (s - -((2 * n + 1 : ℕ) : ℂ)) * (1 / 2) := by
      push_cast; ring
    rw [e]
    ring

/-! ## F1d: the trivial zeros are simple -/

/-- `L` has a simple zero at each even trivial zero `-2n` (primitive `χ ≠ 1`):
`analyticOrderAt (LFunction χ) (-2n) = 1`, in the `((1 : ℕ) : ℕ∞)` form
that Stage D's `logDeriv_corrected_differentiableAt` consumes. Via
`AnalyticAt.analyticOrderAt_eq_natCast` with `g = ξ * η`. -/
theorem analyticOrderAt_LFunction_trivial_even {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Even) (n : ℕ) :
    analyticOrderAt (DirichletCharacter.LFunction χ) (-((2 * n : ℕ) : ℂ))
      = ((1 : ℕ) : ℕ∞) := by
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ1
  obtain ⟨η, hηA, hη0, hηeq⟩ := gammaFactor_inv_eventuallyEq_mul_even hpar n
  have hξA : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ)
      (-((2 * n : ℕ) : ℂ)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt _
  have hξ0 : DirichletCharacter.completedLFunction χ (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    apply completedLFunction_ne_zero_of_re_nonpos hprim hχ1
    have hnn : (0:ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
    simp only [Complex.neg_re, Complex.natCast_re]
    linarith
  have hgA : AnalyticAt ℂ
      (fun s => DirichletCharacter.completedLFunction χ s * η s)
      (-((2 * n : ℕ) : ℂ)) :=
    hξA.mul hηA
  have hg0 : (fun s => DirichletCharacter.completedLFunction χ s * η s)
      (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    show DirichletCharacter.completedLFunction χ (-((2 * n : ℕ) : ℂ))
      * η (-((2 * n : ℕ) : ℂ)) ≠ 0
    exact mul_ne_zero hξ0 hη0
  have hloc : ∀ᶠ z in 𝓝 (-((2 * n : ℕ) : ℂ)),
      DirichletCharacter.LFunction χ z
        = (z - -((2 * n : ℕ) : ℂ))
          * (DirichletCharacter.completedLFunction χ z * η z) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hηeq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨min ε 1, lt_min hε one_pos,
      fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzε : z ∈ Metric.ball (-((2 * n : ℕ) : ℂ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hz (min_le_left ε 1)
    have hψ : (DirichletCharacter.gammaFactor χ z)⁻¹
        = (z - -((2 * n : ℕ) : ℂ)) * η z :=
      hball z hzε
    by_cases hzs : z = -((2 * n : ℕ) : ℂ)
    · subst hzs
      rw [LFunction_eq_zero_of_trivial_even hχ1 hpar n]
      simp
    · have hγ : DirichletCharacter.gammaFactor χ z ≠ 0 := by
        rw [Ne, gammaFactor_eq_zero_iff_of_even hpar]
        push Not
        intro m hm
        apply hzs
        have hre : |(z - -((2 * n : ℕ) : ℂ)).re| ≤ ‖z - -((2 * n : ℕ) : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hreeq : (z - -((2 * n : ℕ) : ℂ)).re = 2 * ((n : ℝ) - (m : ℝ)) := by
          rw [hm]
          simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
          push_cast
          ring
        rw [hreeq] at hre
        have hz1 : ‖z - -((2 * n : ℕ) : ℂ)‖ < 1 := lt_of_lt_of_le hz (min_le_right ε 1)
        have hlt : |(2:ℝ) * ((n:ℝ) - (m:ℝ))| < 1 := lt_of_le_of_lt hre hz1
        rw [abs_mul] at hlt
        have h2abs : |(2:ℝ)| = 2 := by norm_num
        rw [h2abs] at hlt
        have hnm : n = m := by
          by_contra hne
          have hlt2 : |(n:ℝ) - (m:ℝ)| < 1 / 2 := by linarith
          have hge : (1:ℝ) ≤ |(n:ℝ) - (m:ℝ)| := by
            rcases lt_or_gt_of_ne hne with h | h
            · have hle : (n:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast h
              rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ) - (n:ℝ))]
              linarith
            · have hle : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) - (m:ℝ))]
              linarith
          linarith
        subst hnm
        exact hm
      have hξ : DirichletCharacter.completedLFunction χ z
          = DirichletCharacter.LFunction χ z
            * DirichletCharacter.gammaFactor χ z :=
        completedLFunction_eq_mul_gammaFactor χ (Or.inr hN1) hγ
      have hL : DirichletCharacter.LFunction χ z
          = DirichletCharacter.completedLFunction χ z
            * (DirichletCharacter.gammaFactor χ z)⁻¹ := by
        rw [hξ, mul_inv_cancel_right₀ hγ]
      rw [hL, hψ]
      ring
  have hLfA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (-((2 * n : ℕ) : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  exact (hLfA.analyticOrderAt_eq_natCast (n := 1)).mpr
    ⟨fun s => DirichletCharacter.completedLFunction χ s * η s, hgA, hg0, by
      filter_upwards [hloc] with z hz
      rw [pow_one, smul_eq_mul]
      exact hz⟩

/-- `L` has a simple zero at each odd trivial zero `-(2n+1)` (primitive `χ ≠ 1`). -/
theorem analyticOrderAt_LFunction_trivial_odd {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Odd) (n : ℕ) :
    analyticOrderAt (DirichletCharacter.LFunction χ) (-((2 * n + 1 : ℕ) : ℂ))
      = ((1 : ℕ) : ℕ∞) := by
  have hN1 : N ≠ 1 := level_ne_one_of_ne_one hχ1
  obtain ⟨η, hηA, hη0, hηeq⟩ := gammaFactor_inv_eventuallyEq_mul_odd hpar n
  have hξA : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ)
      (-((2 * n + 1 : ℕ) : ℂ)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt _
  have hξ0 : DirichletCharacter.completedLFunction χ (-((2 * n + 1 : ℕ) : ℂ)) ≠ 0 := by
    apply completedLFunction_ne_zero_of_re_nonpos hprim hχ1
    have hnn : (0:ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by positivity
    simp only [Complex.neg_re, Complex.natCast_re]
    linarith
  have hgA : AnalyticAt ℂ
      (fun s => DirichletCharacter.completedLFunction χ s * η s)
      (-((2 * n + 1 : ℕ) : ℂ)) :=
    hξA.mul hηA
  have hg0 : (fun s => DirichletCharacter.completedLFunction χ s * η s)
      (-((2 * n + 1 : ℕ) : ℂ)) ≠ 0 := by
    show DirichletCharacter.completedLFunction χ (-((2 * n + 1 : ℕ) : ℂ))
      * η (-((2 * n + 1 : ℕ) : ℂ)) ≠ 0
    exact mul_ne_zero hξ0 hη0
  have hloc : ∀ᶠ z in 𝓝 (-((2 * n + 1 : ℕ) : ℂ)),
      DirichletCharacter.LFunction χ z
        = (z - -((2 * n + 1 : ℕ) : ℂ))
          * (DirichletCharacter.completedLFunction χ z * η z) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hηeq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨min ε 1, lt_min hε one_pos,
      fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzε : z ∈ Metric.ball (-((2 * n + 1 : ℕ) : ℂ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hz (min_le_left ε 1)
    have hψ : (DirichletCharacter.gammaFactor χ z)⁻¹
        = (z - -((2 * n + 1 : ℕ) : ℂ)) * η z :=
      hball z hzε
    by_cases hzs : z = -((2 * n + 1 : ℕ) : ℂ)
    · subst hzs
      rw [LFunction_eq_zero_of_trivial_odd hχ1 hpar n]
      simp
    · have hγ : DirichletCharacter.gammaFactor χ z ≠ 0 := by
        rw [Ne, gammaFactor_eq_zero_iff_of_odd hpar]
        push Not
        intro m hm
        apply hzs
        have hre : |(z - -((2 * n + 1 : ℕ) : ℂ)).re|
            ≤ ‖z - -((2 * n + 1 : ℕ) : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hreeq : (z - -((2 * n + 1 : ℕ) : ℂ)).re
            = 2 * ((n : ℝ) - (m : ℝ)) := by
          rw [hm]
          simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
          push_cast
          ring
        rw [hreeq] at hre
        have hz1 : ‖z - -((2 * n + 1 : ℕ) : ℂ)‖ < 1 :=
          lt_of_lt_of_le hz (min_le_right ε 1)
        have hlt : |(2:ℝ) * ((n:ℝ) - (m:ℝ))| < 1 := lt_of_le_of_lt hre hz1
        rw [abs_mul] at hlt
        have h2abs : |(2:ℝ)| = 2 := by norm_num
        rw [h2abs] at hlt
        have hnm : n = m := by
          by_contra hne
          have hlt2 : |(n:ℝ) - (m:ℝ)| < 1 / 2 := by linarith
          have hge : (1:ℝ) ≤ |(n:ℝ) - (m:ℝ)| := by
            rcases lt_or_gt_of_ne hne with h | h
            · have hle : (n:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast h
              rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ) - (n:ℝ))]
              linarith
            · have hle : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) - (m:ℝ))]
              linarith
          linarith
        subst hnm
        exact hm
      have hξ : DirichletCharacter.completedLFunction χ z
          = DirichletCharacter.LFunction χ z
            * DirichletCharacter.gammaFactor χ z :=
        completedLFunction_eq_mul_gammaFactor χ (Or.inr hN1) hγ
      have hL : DirichletCharacter.LFunction χ z
          = DirichletCharacter.completedLFunction χ z
            * (DirichletCharacter.gammaFactor χ z)⁻¹ := by
        rw [hξ, mul_inv_cancel_right₀ hγ]
      rw [hL, hψ]
      ring
  have hLfA : AnalyticAt ℂ (DirichletCharacter.LFunction χ)
      (-((2 * n + 1 : ℕ) : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  exact (hLfA.analyticOrderAt_eq_natCast (n := 1)).mpr
    ⟨fun s => DirichletCharacter.completedLFunction χ s * η s, hgA, hg0, by
      filter_upwards [hloc] with z hz
      rw [pow_one, smul_eq_mul]
      exact hz⟩



/-! ## F2: the order–multiplicity bridge at nontrivial zeros -/

/-- At a nontrivial zero `ρ₀`, the analytic order of `L` is a positive
finite natural number `m`, and the divisor multiplicity is exactly `m`.
This is the input Stage D (`logDeriv_corrected_differentiableAt`) needs
at nontrivial zeros. Finiteness uses the identity principle on a closed
ball about `2` (where `L ≠ 0`), against `LFunction_ne_zero_of_one_le_re`. -/
theorem analyticOrderAt_LFunction_nontrivialZero {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (ρ₀ : LZeros χ) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (DirichletCharacter.LFunction χ) ρ₀.1
        = (m : ℕ∞) ∧ LZeroMultiplicity χ ρ₀.1 = (m : ℤ) := by
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ₀.1 :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt _
  have hzero : DirichletCharacter.LFunction χ ρ₀.1 = 0 := ρ₀.2.1
  have hne0 : analyticOrderAt (DirichletCharacter.LFunction χ) ρ₀.1 ≠ 0 :=
    hA.analyticOrderAt_ne_zero.mpr hzero
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ₀.1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hAball : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)) := by
      intro x _
      exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt x
    have hρball : ρ₀.1 ∈ Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (lt_add_one _).le
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ₀.1,
        DirichletCharacter.LFunction χ z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hEq : Set.EqOn (DirichletCharacter.LFunction χ) 0
        (Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)) :=
      hAball.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)).isPreconnected hρball hfreq
    have h2 : DirichletCharacter.LFunction χ 2 = 0 := by
      have h2mem : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1) := by
        rw [Metric.mem_closedBall, dist_self]
        exact add_nonneg (norm_nonneg _) zero_le_one
      exact hEq h2mem
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (show (1:ℝ) ≤ (2:ℂ).re by norm_num) h2
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply hne0
      rw [← hm, h]
      exact Nat.cast_zero
    · exact h
  have hAuniv : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := by
    intro x _
    exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt x
  refine ⟨m, hmpos, hm.symm, ?_⟩
  unfold LZeroMultiplicity
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAuniv (Set.mem_univ _), ← hm]
  simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.gammaFactor_eq_zero_iff_of_even
#print axioms ExplicitFormulaCore.gammaFactor_eq_zero_iff_of_odd
#print axioms ExplicitFormulaCore.gammaFactor_ne_zero_of_even
#print axioms ExplicitFormulaCore.gammaFactor_ne_zero_of_odd
#print axioms ExplicitFormulaCore.completedLFunction_ne_zero_of_re_nonpos
#print axioms ExplicitFormulaCore.level_ne_one_of_ne_one
#print axioms ExplicitFormulaCore.LFunction_eq_zero_of_trivial_even
#print axioms ExplicitFormulaCore.LFunction_eq_zero_of_trivial_odd
#print axioms ExplicitFormulaCore.LFunction_ne_zero_of_re_nonpos_of_not_trivial_even
#print axioms ExplicitFormulaCore.LFunction_ne_zero_of_re_nonpos_of_not_trivial_odd
#print axioms ExplicitFormulaCore.LFunction_eq_zero_iff_of_re_nonpos
#print axioms ExplicitFormulaCore.LFunction_ne_zero_of_re_le_two
#print axioms ExplicitFormulaCore.Gamma_add_natCast
#print axioms ExplicitFormulaCore.analyticAt_prod_linear
#print axioms ExplicitFormulaCore.Gamma_inv_eventuallyEq_mul
#print axioms ExplicitFormulaCore.gammaFactor_inv_eventuallyEq_mul_even
#print axioms ExplicitFormulaCore.gammaFactor_inv_eventuallyEq_mul_odd

#print axioms ExplicitFormulaCore.analyticOrderAt_LFunction_trivial_even
#print axioms ExplicitFormulaCore.analyticOrderAt_LFunction_trivial_odd
#print axioms ExplicitFormulaCore.analyticOrderAt_LFunction_nontrivialZero
