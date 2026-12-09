import ExplicitFormulaCore.HorizontalBound

open scoped Topology
open scoped ComplexConjugate

/-!
# The log-derivative bound at a good height (3CORE-2, GOODHEIGHT burner)

Target: `logDerivBoundAtGoodHeight χ` — the exact `Prop` def stated in
`ExplicitFormulaCore/HorizontalBound.lean` — proved here for primitive
`χ ≠ 1` (`logDerivBoundAtGoodHeight_of_primitive`). Once this lands, the
already-proved reduction `logDerivHorizontalBound_of_goodHeightBound`
gives the horizontal bound, hence the corrected left-half-plane bound
for primitive `χ ≠ 1` unconditionally, and the Residue rework can proceed.

Status (Dec 9, 2026): see `research/E-TRACE-GOODHEIGHT.md`.

## Tree state (was a BLOCKER, now resolved)

`ExplicitFormulaCore/HorizontalBound.lean` and `research/E-TRACE-HOR.md`
were deleted from the working tree between 19:41 and 19:44 UTC on Dec 9
(after this burner had read both files in full); the coordinator
restored both later the same day. This file now imports
`ExplicitFormulaCore.HorizontalBound` directly (swap-back done Dec 9):
the two HOR lemmas it needs (`divisor_sum_le_of_sup_bound_five_halves`,
`interval_zero_count_five_halves`) are used by their original names,
and the final theorem is stated against the def name
`logDerivBoundAtGoodHeight` itself. An earlier revision of this file
carried verbatim `_aux` inlines of those two lemmas plus the def's
statement expanded; the proof is unchanged by the swap-back.

## Why primitivity is a hypothesis (not a weakening)

The def as stated is FALSE for imprimitive `χ ≠ 1`: the Euler factors
at `p ∣ N` put zeros of `L(χ, ·)` on the imaginary axis (`Re s = 0`,
`Im s = (2πk - arg χ*(p))/log p`), which the `LZeros` gap hypothesis
does not control; `(L'/L)(σ + iT)` then blows up like `1/σ` as
`σ → 0⁺` at such a height. The consumers
(`logDerivHorizontalBound_of_goodHeightBound`,
`logDerivLeftHalfPlaneBoundCorrected_of_horizontal`) only ever apply
the def at primitive `χ ≠ 1`, so nothing is lost. `χ = 1` (zeta) needs
its own functional equation and is not attempted here.

## Route (see the trace §3 for the analysis)

* (A) Nonvanishing in the left half-plane via the functional equation
  (`LFunction_ne_zero_of_left_half_plane`, generalising
  `LFunction_ne_zero_of_line` from half-integer lines to all
  `u.re ≤ 0`, `u.im ≠ 0`), and nonvanishing at a good height in the
  strip (`LFunction_ne_zero_of_good_height`).
* (B) The gap version of the small-disc bound (`logDeriv_gap_small_disc`):
  differentiated Poisson–Jensen on the radius-`1/2` disc about
  `s = σ ± iT`, `σ ∈ [0, 2]`, with the ordinate gap `δ` in place of
  GRH + `ε`. The zero sum is `O(log T / δ)`; the Poisson integral is
  `O(log² T)` via the Jensen lower bound for `log |L(s)|`
  (`log_LFunction_ge_of_poisson_gap`, big-disc Poisson–Jensen at
  radius `5/2` about `2 + it`, Blaschke factors bounded below by
  `|s - u| ≥ δ` — no GRH vanishing is used anywhere).
* (C) The gamma-factor bound at a general height
  (`gammaFactor_logDeriv_bound_gap`), via digamma reflection with a
  `‖cot‖ ≤ 2` bound for `|Im| ≥ 1/2` (the half-integer-line proof has
  `‖cot‖ = 1` exactly; here the general `sin² + sinh²` computation is
  needed).
* (D) The functional-equation transfer to `σ ∈ [-(T+1/2), 0]`
  (`logDeriv_FE` applied at general `u`, with the `χ⁻¹` gap obtained
  from the `χ` gap via `ρ ↦ 1 - ρ`, `gap_inv_of_gap`).

No `sorry`/`admit`/`axiom` in this file. No GRH anywhere.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- A point with nonzero imaginary part is never a non-positive integer. -/
lemma ne_neg_nat_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (m : ℕ) :
    w ≠ -(m : ℂ) := by
  intro h
  apply hw
  have h2 := congrArg Complex.im h
  simpa using h2

omit [NeZero N] in
/-- The gamma factor does not vanish at a point with nonzero imaginary
part: both `w/2` and `(w+1)/2` avoid the non-positive integers. -/
lemma gammaFactor_ne_zero_of_im_ne_zero {χ : DirichletCharacter ℂ N} {w : ℂ}
    (hw : w.im ≠ 0) : DirichletCharacter.gammaFactor χ w ≠ 0 := by
  rcases χ.even_or_odd with hχe | hχo
  · rw [hχe.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_ne
    intro m
    apply ne_neg_nat_of_im_ne_zero (w := w / 2)
    have h2 : (w / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    rw [h2]
    exact div_ne_zero hw (by norm_num)
  · rw [hχo.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_ne
    intro m
    apply ne_neg_nat_of_im_ne_zero (w := (w + 1) / 2)
    have h2 : ((w + 1) / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp
    rw [h2]
    exact div_ne_zero hw (by norm_num)

/-- Nonvanishing of `L` in the left half-plane, for primitive `χ ≠ 1`:
via the functional equation, `ξ_χ(u) = N^{1/2-u}·W(χ)·ξ_{χ⁻¹}(1-u)`
is nonzero (`L_{χ⁻¹}` and `γ_{χ⁻¹}` are nonzero at `Re ≥ 1`, `W ≠ 0`),
and `ξ_χ(u) = L_χ(u)·γ_χ(u)` with `γ_χ(u) ≠ 0` (here `Im u ≠ 0`
replaces the half-integer-line argument of `LFunction_ne_zero_of_line`).
Generalises `LFunction_ne_zero_of_line` from the lines
`Re u = -(M+1/2)` to all `Re u ≤ 0`, `Im u ≠ 0`. -/
lemma LFunction_ne_zero_of_left_half_plane {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) {u : ℂ}
    (hu_re : u.re ≤ 0) (hu_im : u.im ≠ 0) :
    DirichletCharacter.LFunction χ u ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  set v : ℂ := 1 - u with hv
  have hv_re : v.re = 1 - u.re := by simp [hv]
  have hu0 : u ≠ 0 := by
    intro h
    apply hu_im
    rw [h]; simp
  have hv0 : v ≠ 0 := by
    intro h
    have hre : v.re = 0 := by rw [h]; simp
    rw [hv_re] at hre
    linarith
  have hLv : DirichletCharacter.LFunction χ⁻¹ v ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1)
      (by rw [hv_re]; linarith)
  have hγv : DirichletCharacter.gammaFactor χ⁻¹ v ≠ 0 :=
    gammaFactor_ne_zero_of_pos_re (by rw [hv_re]; linarith)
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
  have hγu : DirichletCharacter.gammaFactor χ u ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero hu_im
  have hξu2 : DirichletCharacter.completedLFunction χ u
      = DirichletCharacter.LFunction χ u * DirichletCharacter.gammaFactor χ u :=
    completedLFunction_eq_mul_gammaFactor χ (Or.inl hu0) hγu
  intro hL
  rw [hL, zero_mul] at hξu2
  exact hξu hξu2

/-- Nonvanishing of `L` at a good height in the strip: `s.re ∈ [0, 2]`,
`|s.im| = T ≥ 1`, ordinate gap `δ` against every nontrivial zero.
`Re s ≥ 1` is the Dirichlet-series region; `0 < Re s < 1` puts `s`
itself in `LZeros`, contradicting the gap; `Re s ≤ 0` is the
functional-equation nonvanishing above. -/
lemma LFunction_ne_zero_of_good_height {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1)
    {T K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hgap : ∀ ρ : LZeros χ,
      (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
        ≤ |T - (|ρ.1.im|)|)
    {s : ℂ} (hst : |s.im| = T) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ1 (Subsingleton.elim χ 1)
  have hδpos : (0 : ℝ) < 1 / ((K + 1) * Real.log ((N : ℝ) * (T + 2))) := by
    apply one_div_pos.mpr
    apply mul_pos (by linarith)
    apply Real.log_pos
    calc (1 : ℝ) < 2 * 3 := by norm_num
      _ ≤ (N : ℝ) * (T + 2) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith) (by norm_num)
            (by positivity)
  intro h0
  by_cases h1 : (1 : ℝ) ≤ s.re
  · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h1) h0
  · push Not at h1
    by_cases h2 : (0 : ℝ) < s.re
    · have hmem : s ∈ LZeros χ := ⟨h0, h2, h1⟩
      have hg := hgap ⟨s, hmem⟩
      rw [hst, sub_self, abs_zero] at hg
      linarith [hδpos, hg]
    · push Not at h2
      have hle : s.re ≤ 0 := h2
      have him : s.im ≠ 0 := by
        intro him0
        rw [him0, abs_zero] at hst
        linarith
      exact (LFunction_ne_zero_of_left_half_plane hχ hχ1 hle him) h0

/-- The ordinate gap transfers from `χ` to `χ⁻¹`, via `ρ ↦ 1 - ρ`:
if `ρ` is a zero of `L_{χ⁻¹}` in the strip, the functional equation
gives `ξ_χ(1-ρ) = 0`, and `γ_χ(1-ρ) ≠ 0` (positive real part) gives
`L_χ(1-ρ) = 0`; `|Im(1-ρ)| = |Im ρ|`. No `L`-function conjugation
identity is needed (Mathlib has none). -/
lemma gap_inv_of_gap {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ)
    {T K : ℝ}
    (hgap : ∀ ρ : LZeros χ,
      (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
        ≤ |T - (|ρ.1.im|)|) :
    ∀ ρ : LZeros χ⁻¹,
      (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
        ≤ |T - (|ρ.1.im|)| := by
  intro ρ
  obtain ⟨hLρ, hρ0, hρ1⟩ := ρ.2
  have hρne : ρ.1 ≠ 0 := by
    intro h
    have hre : ρ.1.re = 0 := by rw [h]; simp
    linarith
  have h1ρne : (1 - ρ.1) ≠ 0 := by
    intro h
    have hre : (1 - ρ.1).re = 0 := by rw [h]; simp
    have h1 : (1 - ρ.1).re = 1 - ρ.1.re := by simp
    rw [h1] at hre
    linarith
  have hγρ : DirichletCharacter.gammaFactor χ⁻¹ ρ.1 ≠ 0 :=
    gammaFactor_ne_zero_of_pos_re hρ0
  have hγ1ρ : DirichletCharacter.gammaFactor χ (1 - ρ.1) ≠ 0 :=
    gammaFactor_ne_zero_of_pos_re (by
      have h1 : (1 - ρ.1).re = 1 - ρ.1.re := by simp
      rw [h1]; linarith)
  have hξρ : DirichletCharacter.completedLFunction χ⁻¹ ρ.1 = 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ⁻¹ (Or.inl hρne) hγρ, hLρ, zero_mul]
  have hFE := hχ.completedLFunction_one_sub ρ.1
  rw [hξρ, mul_zero] at hFE
  have hL1ρ : DirichletCharacter.LFunction χ (1 - ρ.1) = 0 := by
    have hξ := completedLFunction_eq_mul_gammaFactor χ (Or.inl h1ρne) hγ1ρ
    rw [hFE] at hξ
    rcases mul_eq_zero.mp hξ.symm with h | h
    · exact h
    · exact absurd h hγ1ρ
  have hmem : (1 - ρ.1) ∈ LZeros χ := by
    refine ⟨hL1ρ, ?_, ?_⟩
    · have h1 : (1 - ρ.1).re = 1 - ρ.1.re := by simp
      rw [h1]; linarith
    · have h1 : (1 - ρ.1).re = 1 - ρ.1.re := by simp
      rw [h1]; linarith
  have hg := hgap ⟨1 - ρ.1, hmem⟩
  have him : |(1 - ρ.1).im| = |ρ.1.im| := by
    have h1 : (1 - ρ.1).im = -ρ.1.im := by simp
    rw [h1, abs_neg]
  rwa [him] at hg

#print axioms ne_neg_nat_of_im_ne_zero
#print axioms gammaFactor_ne_zero_of_im_ne_zero
#print axioms LFunction_ne_zero_of_left_half_plane
#print axioms LFunction_ne_zero_of_good_height
#print axioms gap_inv_of_gap

/-- The multiplicity-weighted zero count in the small disc `|u - s| ≤ 1/2`
is bounded by the count in the big disc `|u - (2+it)| ≤ 5/2` (the small
disc is contained in it, since `dist s (2+it) = 2 - s.re ≤ 2`), hence by
the explicit constant from `interval_zero_count_five_halves`.
Gap version of `divisor_sum_le_small`: no GRH, and `s.re` may be `0`
(the `5/2` disc, not the radius-`2` disc, is what swallows the small
disc when `s.re` is small). -/
lemma divisor_sum_le_small_gap {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} {s : ℂ}
    (hs0 : (0 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hmonoℤ : (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u) := by
    have hfin1 : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2))).support.Finite :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2))).finiteSupport (isCompact_closedBall s (1 / 2))
    have hfin2 : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2))).support.Finite :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2))).finiteSupport
        (isCompact_closedBall (2 + t * Complex.I) (5 / 2))
    apply finsum_le_finsum hfin1 hfin2
    intro u
    by_cases hu : u ∈ Metric.closedBall s (1 / 2)
    · have hu2 : u ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2) := by
        have h1 : dist u s ≤ 1 / 2 := Metric.mem_closedBall.mp hu
        have h2 : dist s (2 + t * Complex.I) = 2 - s.re := by
          rw [dist_eq_norm]
          have hsc : s - (2 + t * Complex.I) = (((s.re - 2 : ℝ)) : ℂ) := by
            apply Complex.ext <;> simp [hst]
          rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
          ring
        have h3 : dist u (2 + t * Complex.I) ≤ 5 / 2 := by
          calc dist u (2 + t * Complex.I) ≤ dist u s + dist s (2 + t * Complex.I) := dist_triangle _ _ _
            _ ≤ 1 / 2 + (2 - s.re) := add_le_add h1 (le_of_eq h2)
            _ ≤ 5 / 2 := by linarith [hs0]
        exact Metric.mem_closedBall.mpr h3
      have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) := by
        intro x _
        exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
      have hA2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
        intro x _
        exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
      have hEq : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u
          = MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu,
          MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
      exact le_of_eq hEq
    · have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u = 0 := by
        rw [MeromorphicOn.divisor_def]
        split_ifs with h
        · exact absurd h.2 hu
        · rfl
      rw [hD0]
      have hD2nn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u := by
        by_cases hu2 : u ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2)
        · have hA2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
              (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
            intro x _
            exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
          simp
        · rw [MeromorphicOn.divisor_def]
          simp [hu2]
      exact hD2nn
  have hmono : ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
    exact_mod_cast hmonoℤ
  exact le_trans hmono (interval_zero_count_five_halves hχ hC hA hbound (t := t))

#print axioms divisor_sum_le_small_gap

/-- Sup bound for `log ‖L‖` on the small circle `|ζ - s| = 1/2`, from
the convexity bound (for `Re ζ ≤ 2`) and the Dirichlet-series bound
(for `Re ζ > 2`). Gap version of `LFunction_log_le_of_convexity_small`:
the centre may have `s.re = 0` (the circle then reaches `Re ζ = -1/2`,
still inside the convexity strip `Re ≥ -1`). Same proof, with the
`1/2 ≤ s.re` hypothesis weakened to `0 ≤ s.re`. -/
lemma LFunction_log_le_of_convexity_small_gap {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {s : ℂ} (hs1 : (0 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere s (1 / 2)) :
    Real.log ‖DirichletCharacter.LFunction χ ζ‖
      ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := one_le_log_N_add_two hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hXpos : (0 : ℝ) < (N : ℝ) * (|s.im| + 2) :=
    mul_pos hNpos (by linarith [abs_nonneg s.im])
  have hCsup : (0 : ℝ) ≤ max (Real.log C) 0 + 2 * A + 1 := by
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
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
  have hre1 : (-1 / 2 : ℝ) ≤ ζ.re := by
    have h3 := neg_abs_le (ζ.re - s.re)
    linarith [hs1]
  have hre2 : ζ.re ≤ 5 / 2 := by
    have h3 := le_abs_self (ζ.re - s.re)
    linarith [hs2]
  by_cases hle : ζ.re ≤ 2
  · have hb := hbound ζ (by linarith) hle
    have hXle : (N : ℝ) * (|ζ.im| + 2) ≤ (5 / 4) * ((N : ℝ) * (|s.im| + 2)) := by
      have h1 : |ζ.im| + 2 ≤ (5 / 4) * (|s.im| + 2) := by
        have h2 := abs_nonneg s.im
        linarith [him2]
      calc (N : ℝ) * (|ζ.im| + 2) ≤ (N : ℝ) * ((5 / 4) * (|s.im| + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (5 / 4) * ((N : ℝ) * (|s.im| + 2)) := by ring
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      have hCpos : (0 : ℝ) < C := by
        by_contra hc
        push Not at hc
        have hC0 : C = 0 := le_antisymm hc hC
        rw [hC0] at hb
        simp only [zero_mul, norm_le_zero_iff] at hb
        rw [hb, norm_zero] at hLpos
        exact lt_irrefl _ hLpos
      have hrpow : ((N : ℝ) * (|ζ.im| + 2)) ^ A
          ≤ ((5 / 4) * ((N : ℝ) * (|s.im| + 2))) ^ A :=
        Real.rpow_le_rpow (by positivity) hXle hA
      have hle2 : ‖DirichletCharacter.LFunction χ ζ‖
          ≤ C * (((5 / 4) * ((N : ℝ) * (|s.im| + 2))) ^ A) :=
        le_trans hb (mul_le_mul_of_nonneg_left hrpow hC)
      have hlog : Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))) := by
        have h1 := Real.log_le_log hLpos hle2
        rw [Real.log_mul hCpos.ne'
            (Real.rpow_pos_of_pos (show (0:ℝ) < (5/4) * ((N:ℝ) * (|s.im| + 2)) by positivity) A).ne',
          Real.log_rpow (show (0:ℝ) < (5/4) * ((N:ℝ) * (|s.im| + 2)) by positivity),
          Real.log_mul (by norm_num : (5/4:ℝ) ≠ 0) hXpos.ne'] at h1
        exact h1
      have h54 : Real.log (5 / 4) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
        linarith
      have hlogC : Real.log C
          ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        calc Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
          _ = max (Real.log C) 0 * 1 := by ring
          _ ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (le_max_right _ _)
      have hAterm : A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
          ≤ 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) := by
        have hle3 : Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))
            ≤ 2 * Real.log ((N : ℝ) * (|s.im| + 2)) := by linarith [h54, hlog1]
        calc A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
            ≤ A * (2 * Real.log ((N : ℝ) * (|s.im| + 2))) :=
              mul_le_mul_of_nonneg_left hle3 hA
          _ = 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) := by ring
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2))) := hlog
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
            have h1 : Real.log C + A * (Real.log (5 / 4) + Real.log ((N : ℝ) * (|s.im| + 2)))
                ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|s.im| + 2)) :=
              add_le_add hlogC hAterm
            have h2 : max (Real.log C) 0 * Real.log ((N : ℝ) * (|s.im| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|s.im| + 2))
                ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
              have hlogX : (0:ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) := by linarith
              nlinarith [hlogX]
            exact le_trans h1 h2
  · push Not at hle
    have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ ζ.re)
    have hpi : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
      have h1 : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
        have ha := Real.pi_lt_d2
        have hb2 := Real.exp_one_gt_d9
        have hc := Real.pi_pos
        nlinarith [ha, hb2, hc, sq_nonneg (Real.pi - 3)]
      calc Real.log (Real.pi ^ 2 / 6) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by positivity) h1
        _ = 1 := Real.log_exp 1
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖ ≤ Real.log (Real.pi ^ 2 / 6) :=
            Real.log_le_log hLpos hb
        _ ≤ 1 := hpi
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) := by
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|s.im| + 2)) :=
                  mul_le_mul (by linarith [hA, le_max_right (Real.log C) 0]) hlog1
                    (by norm_num) (by linarith [hA, le_max_right (Real.log C) 0])

/-- Sup bound for `log ‖L‖` on the big circle `|ζ - (2+it)| = 5/2`, from
the convexity bound (for `Re ζ ≤ 2`) and the Dirichlet-series bound
(for `Re ζ > 2`). Radius-`5/2` variant of
`LFunction_log_le_of_convexity` (same proof, `3/2 → 5/2`, factor
`7/4 → 9/4`); the constant is unchanged, since `log (9/4) ≤ 1` too.
This is the sup bound the radius-`5/2` Poisson–Jensen lower bound needs. -/
lemma LFunction_log_le_of_convexity_five_halves {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (2 + t * Complex.I) (5 / 2)) :
    Real.log ‖DirichletCharacter.LFunction χ ζ‖
      ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  have hXpos : (0 : ℝ) < (N : ℝ) * (|t| + 2) :=
    mul_pos (by linarith) (by linarith [abs_nonneg t])
  have hCsup : (0 : ℝ) ≤ max (Real.log C) 0 + 2 * A + 1 := by
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  rw [Metric.mem_sphere, dist_eq_norm] at hζ
  have hre : |ζ.re - 2| ≤ 5 / 2 := by
    have h := Complex.abs_re_le_norm (ζ - (2 + t * Complex.I))
    rw [hζ] at h
    have h2 : (ζ - (2 + t * Complex.I)).re = ζ.re - 2 := by simp
    rwa [h2] at h
  have him : |ζ.im - t| ≤ 5 / 2 := by
    have h := Complex.abs_im_le_norm (ζ - (2 + t * Complex.I))
    rw [hζ] at h
    have h2 : (ζ - (2 + t * Complex.I)).im = ζ.im - t := by simp
    rwa [h2] at h
  have him2 : |ζ.im| ≤ |t| + 5 / 2 := by
    calc |ζ.im| = |(ζ.im - t) + t| := by rw [sub_add_cancel]
      _ ≤ |ζ.im - t| + |t| := abs_add_le _ _
      _ ≤ 5 / 2 + |t| := by linarith [him]
      _ = |t| + 5 / 2 := by ring
  have hre1 : (-1 / 2 : ℝ) ≤ ζ.re := by
    have h3 := neg_abs_le (ζ.re - 2)
    linarith
  have hre2 : ζ.re ≤ 9 / 2 := by
    have h3 := le_abs_self (ζ.re - 2)
    linarith
  by_cases hle : ζ.re ≤ 2
  · have hb := hbound ζ (by linarith) hle
    have hXle : (N : ℝ) * (|ζ.im| + 2) ≤ (9 / 4) * ((N : ℝ) * (|t| + 2)) := by
      have h1 : |ζ.im| + 2 ≤ (9 / 4) * (|t| + 2) := by
        have h2 := abs_nonneg t
        linarith [him2]
      calc (N : ℝ) * (|ζ.im| + 2) ≤ (N : ℝ) * ((9 / 4) * (|t| + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (9 / 4) * ((N : ℝ) * (|t| + 2)) := by ring
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      have hCpos : (0 : ℝ) < C := by
        by_contra hc
        push Not at hc
        have hC0 : C = 0 := le_antisymm hc hC
        rw [hC0] at hb
        simp only [zero_mul, norm_le_zero_iff] at hb
        rw [hb, norm_zero] at hLpos
        exact lt_irrefl _ hLpos
      have hrpow : ((N : ℝ) * (|ζ.im| + 2)) ^ A
          ≤ ((9 / 4) * ((N : ℝ) * (|t| + 2))) ^ A :=
        Real.rpow_le_rpow (by positivity) hXle hA
      have hle2 : ‖DirichletCharacter.LFunction χ ζ‖
          ≤ C * (((9 / 4) * ((N : ℝ) * (|t| + 2))) ^ A) :=
        le_trans hb (mul_le_mul_of_nonneg_left hrpow hC)
      have hlog : Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2))) := by
        have h1 := Real.log_le_log hLpos hle2
        rw [Real.log_mul hCpos.ne'
            (Real.rpow_pos_of_pos (show (0:ℝ) < (9/4) * ((N:ℝ) * (|t| + 2)) by positivity) A).ne',
          Real.log_rpow (show (0:ℝ) < (9/4) * ((N:ℝ) * (|t| + 2)) by positivity),
          Real.log_mul (by norm_num : (9/4:ℝ) ≠ 0) hXpos.ne'] at h1
        exact h1
      have h94 : Real.log (9 / 4) ≤ 1 := by
        have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
          have hb2 := Real.exp_one_gt_d9
          linarith
        calc Real.log (9 / 4) ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (by norm_num) h1
          _ = 1 := Real.log_exp 1
      have hlogC : Real.log C
          ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2)) := by
        calc Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
          _ = max (Real.log C) 0 * 1 := by ring
          _ ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2)) :=
              mul_le_mul_of_nonneg_left hlog1 (le_max_right _ _)
      have hAterm : A * (Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
          ≤ 2 * A * Real.log ((N : ℝ) * (|t| + 2)) := by
        have hle3 : Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2))
            ≤ 2 * Real.log ((N : ℝ) * (|t| + 2)) := by linarith [h94, hlog1]
        calc A * (Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
            ≤ A * (2 * Real.log ((N : ℝ) * (|t| + 2))) :=
              mul_le_mul_of_nonneg_left hle3 hA
          _ = 2 * A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖
          ≤ Real.log C + A * (Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2))) := hlog
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
            have h1 : Real.log C + A * (Real.log (9 / 4) + Real.log ((N : ℝ) * (|t| + 2)))
                ≤ max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|t| + 2)) :=
              add_le_add hlogC hAterm
            have h2 : max (Real.log C) 0 * Real.log ((N : ℝ) * (|t| + 2))
                  + 2 * A * Real.log ((N : ℝ) * (|t| + 2))
                ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
              have hlogX : (0:ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by linarith
              nlinarith [hlogX]
            exact le_trans h1 h2
  · push Not at hle
    have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ ζ.re)
    have hpi : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
      have h1 : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
        have ha := Real.pi_lt_d2
        have hb2 := Real.exp_one_gt_d9
        have hc := Real.pi_pos
        nlinarith [ha, hb2, hc, sq_nonneg (Real.pi - 3)]
      calc Real.log (Real.pi ^ 2 / 6) ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by positivity) h1
        _ = 1 := Real.log_exp 1
    by_cases hL0 : ‖DirichletCharacter.LFunction χ ζ‖ = 0
    · rw [hL0, Real.log_zero]
      exact mul_nonneg hCsup (by linarith)
    · have hLpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ ζ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      calc Real.log ‖DirichletCharacter.LFunction χ ζ‖ ≤ Real.log (Real.pi ^ 2 / 6) :=
            Real.log_le_log hLpos hb
        _ ≤ 1 := hpi
        _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) := by
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ (max (Real.log C) 0 + 2 * A + 1) * Real.log ((N : ℝ) * (|t| + 2)) :=
                  mul_le_mul (by linarith [hA, le_max_right (Real.log C) 0]) hlog1
                    (by norm_num) (by linarith [hA, le_max_right (Real.log C) 0])

#print axioms LFunction_log_le_of_convexity_small_gap
#print axioms LFunction_log_le_of_convexity_five_halves

/-- `∫ |log ‖L‖|` on the big circle `|ζ - (2+it)| = 5/2`, from the
Jensen average at `2+it` (whose zero sum is nonnegative, so the average
is at least `log ‖L(2+it)‖ ≥ log (1/4)`) and the sup bound
`LFunction_log_le_of_convexity_five_halves`. Radius-`5/2` variant of
`integral_abs_log_LFunction_le`, with the GRH vanishing of the Jensen
zero sum replaced by its nonnegativity — which is all the proof ever
needed. -/
lemma integral_abs_log_LFunction_le_five_halves {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖DirichletCharacter.LFunction χ
          (circleMap (2 + t * Complex.I) (5 / 2) θ)‖|
      ≤ 2 * Real.pi * (2 * (max (Real.log C) 0 + 2 * A + 1) + Real.log 4)
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set c : ℂ := 2 + t * Complex.I with hcdef
  set g : ℝ → ℝ := fun θ => Real.log ‖DirichletCharacter.LFunction χ (circleMap c (5 / 2) θ)‖ with hgdef
  set X : ℝ := (N : ℝ) * (|t| + 2) with hXdef
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      c (5 / 2) :=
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
  have hLc : DirichletCharacter.LFunction χ c ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    intro h0
    rw [hcdef] at h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hAn2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall c (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have havg := AnalyticOnNhd.circleAverage_log_norm (show (5 : ℝ) / 2 ≠ 0 by norm_num)
    (f := DirichletCharacter.LFunction χ) hAn hLc
  rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at havg
  rw [Real.circleAverage_def] at havg
  -- The Jensen zero sum at `c` is nonnegative.
  have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
        * Real.log ((5 / 2) * ‖c - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (5 / 2) := by
        have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2))).support
            ⊆ Metric.closedBall c (5 / 2) :=
          (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 huCB]
        simp
      have hlognn : (0:ℝ) ≤ Real.log ((5 / 2) * ‖c - u‖⁻¹) := by
        have hdist : ‖c - u‖ ≤ 5 / 2 := by
          have h := Metric.mem_closedBall.mp huCB
          rw [dist_eq_norm, norm_sub_rev] at h
          exact h
        have hpos' : (0:ℝ) < ‖c - u‖ := by
          rcases eq_or_lt_of_le (norm_nonneg (c - u)) with h0 | hpos'
          · exfalso
            have hcu : c = u := by
              have h1 : c - u = 0 := norm_eq_zero.mp h0.symm
              exact sub_eq_zero.mp h1
            have hDc : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall c (5 / 2)) c = 0 := by
              have hmem : c ∈ Metric.closedBall c (5 / 2) := by
                rw [Metric.mem_closedBall, dist_self]; norm_num
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
              have hord : analyticOrderAt (DirichletCharacter.LFunction χ) c = 0 :=
                (AnalyticAt.analyticOrderAt_eq_zero
                  (Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) c)).mpr hLc
              rw [hord]
              simp
            exact hDu (by rw [← hcu]; exact hDc)
          · exact hpos'
        have hle1 : (1:ℝ) ≤ (5 / 2) / ‖c - u‖ := (one_le_div hpos').mpr hdist
        rw [div_eq_mul_inv] at hle1
        exact Real.log_nonneg hle1
      exact mul_nonneg (by exact_mod_cast hDnn) hlognn
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
          * Real.log ((5 / 2) * ‖c - u‖⁻¹))
        + Real.log ‖DirichletCharacter.LFunction χ c‖) := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ Csup * Real.log X := by
    intro θ _
    have h1 : g θ ≤ Csup * Real.log X := by
      have hmem : circleMap c (5 / 2) θ ∈ Metric.sphere c (5 / 2) :=
        circleMap_mem_sphere c (by norm_num : (0:ℝ) ≤ 5 / 2) θ
      have h2 := LFunction_log_le_of_convexity_five_halves hχ hC hA hbound (t := t)
        (ζ := circleMap c (5 / 2) θ) (by rw [hcdef] at hmem ⊢; exact hmem)
      exact h2
    have h2 : (0 : ℝ) ≤ Csup * Real.log X := mul_nonneg hCsup0 (by linarith)
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (Csup * Real.log X) := by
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
  have hLcge : - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤ Real.log 4 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    have hpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ c‖ := norm_pos_iff.mpr hLc
    have hle : Real.log (1 / 4 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ c‖ :=
      Real.log_le_log (by norm_num) h
    rw [show Real.log (1 / 4 : ℝ) = - Real.log 4 by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]] at hle
    linarith
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ((5 / 2) * ‖c - u‖⁻¹))
          + Real.log ‖DirichletCharacter.LFunction χ c‖)
      ≤ 2 * (2 * Real.pi * (Csup * Real.log X))
        - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖ := by
        have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ((5 / 2) * ‖c - u‖⁻¹)) :=
          mul_nonneg (by positivity) hsum_nonneg
        linarith [hIntpos, hπsum]
    _ ≤ 2 * Real.pi * (2 * Csup + Real.log 4) * Real.log X := by
          have h1 : - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖
              ≤ 2 * Real.pi * Real.log 4 * Real.log X := by
            have h2 : (0 : ℝ) ≤ Real.log X := by linarith
            have h3 : - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤ Real.log 4 :=
              hLcge
            calc - 2 * Real.pi * Real.log ‖DirichletCharacter.LFunction χ c‖
                = (2 * Real.pi) * (- Real.log ‖DirichletCharacter.LFunction χ c‖) := by ring
              _ ≤ (2 * Real.pi) * Real.log 4 :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 2 * Real.pi * Real.log 4 := by ring
              _ ≤ 2 * Real.pi * Real.log 4 * Real.log X := by
                  have h4 : (0 : ℝ) ≤ 2 * Real.pi * Real.log 4 := by positivity
                  calc 2 * Real.pi * Real.log 4 = (2 * Real.pi * Real.log 4) * 1 := by ring
                    _ ≤ (2 * Real.pi * Real.log 4) * Real.log X :=
                        mul_le_mul_of_nonneg_left hlog1 h4
          have h5 : 2 * (2 * Real.pi * (Csup * Real.log X))
              = 2 * Real.pi * (2 * Csup) * Real.log X := by ring
          rw [h5]
          have h6 : 2 * Real.pi * (2 * Csup + Real.log 4) * Real.log X
              = 2 * Real.pi * (2 * Csup) * Real.log X
                + 2 * Real.pi * Real.log 4 * Real.log X := by ring
          rw [h6]
          linarith [h1]

#print axioms integral_abs_log_LFunction_le_five_halves

/-- Lower bound for `log ‖L(s)‖` at a good height, from Poisson–Jensen
on the radius-`5/2` disc about `2+it` (`t = s.im`, `|t| = T`): the
Poisson kernel is `≤ 9` there (since `‖s - c‖ = 2 - s.re ≤ 2`, so
`(R+‖s-c‖)/(R-‖s-c‖) ≤ 9`), so the average is `≥ -9` times the
`∫|log|L‖|` bound; and every Blaschke factor is `≥ 2δ/9` (since
`|s - u| ≥ δ` for every zero `u` in the disc — ordinate gap for
nontrivial zeros, `Im u = 0` for trivial zeros, no zeros at `Re ≥ 1`),
so the zero sum is `≥ -log(9/(2δ)) · O(log T)`. The `log(1/δ)` costs
one extra `log T` factor, which is why the conclusion is `O(log² T)`.
Gap version of `log_LFunction_ge_of_poisson`: no GRH vanishing is used
(the zero sum does not vanish without GRH — it is bounded below). -/
lemma log_LFunction_ge_of_poisson_gap {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C4 : ℝ, 0 ≤ C4 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → |s.im| = T →
        - Real.log ‖DirichletCharacter.LFunction χ s‖
          ≤ C4 * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  set Kint : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5)
    with hKintdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  have hKint0 : (0 : ℝ) ≤ Kint := by
    rw [hKintdef]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith [h1, h2, hA]
  refine ⟨9 * (2 * Csup + Real.log 4) + Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1), ?_, ?_⟩
  · apply add_nonneg
    · apply mul_nonneg (by norm_num)
      have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith [hCsup0, hlog4]
    · apply mul_nonneg hKint0
      have h2 : (0 : ℝ) ≤ Real.log (9 / 2) := Real.log_nonneg (by norm_num)
      have h3 : (0 : ℝ) ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
      linarith [h2, h3]
  · intro T hT hgap s hs0 hs2 hst
    set L : ℝ := Real.log ((N : ℝ) * (T + 2)) with hLdef
    set δ : ℝ := 1 / ((K + 1) * L) with hδdef
    set t : ℝ := s.im with htdef
    have hN2 : 2 ≤ N := by
      by_contra hlt
      push Not at hlt
      interval_cases N
      · exact (NeZero.ne 0) rfl
      · exact hχ1 (Subsingleton.elim χ 1)
    have hlog1 : (1 : ℝ) ≤ L := by
      rw [hLdef]
      have h := one_le_log_N_add_two (t := T) hN2
      rwa [abs_of_nonneg (show (0 : ℝ) ≤ T by linarith)] at h
    have hLpos : (0 : ℝ) < L := by linarith
    have hδpos : (0 : ℝ) < δ := by
      rw [hδdef]
      exact one_div_pos.mpr (mul_pos (by linarith) hLpos)
    have hδ1 : δ ≤ 1 := by
      rw [hδdef, div_le_one (mul_pos (by linarith) hLpos)]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (K + 1) * L := mul_le_mul (by linarith) hlog1 (by norm_num) (by linarith)
    set c : ℂ := 2 + t * Complex.I with hcdef
    have hsc_eq : s - c = (((s.re - 2 : ℝ)) : ℂ) := by
      apply Complex.ext <;> simp [hcdef, htdef]
    have hsc_norm : ‖s - c‖ = 2 - s.re := by
      rw [hsc_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : s.re - 2 ≤ 0)]
      ring
    have hsc_lt : ‖s - c‖ < 5 / 2 := by rw [hsc_norm]; linarith [hs0]
    have hsc_le : ‖s - c‖ ≤ 2 := by rw [hsc_norm]; linarith [hs0]
    have hRsub : (5 : ℝ) / 2 - ‖s - c‖ = s.re + 1 / 2 := by rw [hsc_norm]; ring
    have hRsub_pos : (0 : ℝ) < (5 : ℝ) / 2 - ‖s - c‖ := by rw [hRsub]; linarith [hs0]
    have hPle9 : ((5 : ℝ) / 2 + ‖s - c‖) / ((5 : ℝ) / 2 - ‖s - c‖) ≤ 9 := by
      rw [div_le_iff₀ hRsub_pos, hsc_norm]
      linarith [hs0]
    have hLsne : DirichletCharacter.LFunction χ s ≠ 0 :=
      LFunction_ne_zero_of_good_height hχ hχ1 hT hK hgap hst
    have hLcne : DirichletCharacter.LFunction χ c ≠ 0 := by
      have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
      rw [← hcdef] at h
      intro h0
      rw [h0, norm_zero] at h
      norm_num at h
    have hsball : s ∈ Metric.ball c (5 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hsc_lt
    have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2)) := by
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ1) x
    have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
        c (5 / 2) := by
      have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
          (Metric.closedBall c |(5 : ℝ) / 2|) := by
        rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
        intro x _
        exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ1) x
      exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hval := poissonJensen_value (R := 5 / 2) (by norm_num) hAnalytic hLcne
      (w := s) hsball hLsne
    have hPhi := re_poissonIntegralHol (R := 5 / 2) (by norm_num) hAnalytic (w := s) hsball
    rw [hPhi] at hval
    -- The Poisson average is at least `-9` times the `∫|log|L‖|` average.
    have hInt1 : CircleIntegrable
        ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖))
        c (5 / 2) := circleIntegrable_re_kernel_mul (by norm_num) hsball hCirc
    have hInt2 : CircleIntegrable
        (fun z => -((9 : ℝ) * |Real.log ‖DirichletCharacter.LFunction χ z‖|))
        c (5 / 2) := ((CircleIntegrable.abs hCirc).const_smul (a := 9)).neg
    have hmono : Real.circleAverage
          (fun z => -((9 : ℝ) * |Real.log ‖DirichletCharacter.LFunction χ z‖|)) c (5 / 2)
        ≤ Real.circleAverage
          ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖))
          c (5 / 2) := by
      apply Real.circleAverage_mono hInt2 hInt1
      intro ζ hz
      rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at hz
      have hP0 : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ := by
        have hle := le_re_herglotzRieszKernel (c := c) (z := ζ) (w := s) hz hsball
        have hnn : (0 : ℝ) ≤ ((5 : ℝ) / 2 - ‖s - c‖) / ((5 : ℝ) / 2 + ‖s - c‖) :=
          div_nonneg hRsub_pos.le (by rw [hsc_norm]; linarith [hs0, hs2])
        exact le_trans hnn hle
      have hPle : (Complex.re ∘ herglotzRieszKernel c s) ζ ≤ 9 := by
        have hle := re_herglotzRieszKernel_le (c := c) (z := ζ) (w := s) hz hsball
        exact le_trans hle hPle9
      show -((9 : ℝ) * |Real.log ‖DirichletCharacter.LFunction χ ζ‖|)
        ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ * Real.log ‖DirichletCharacter.LFunction χ ζ‖
      have h1' : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ
            * Real.log ‖DirichletCharacter.LFunction χ ζ‖
          + (Complex.re ∘ herglotzRieszKernel c s) ζ
            * |Real.log ‖DirichletCharacter.LFunction χ ζ‖| := by
        have h := mul_nonneg hP0 (show (0 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ ζ‖
            + |Real.log ‖DirichletCharacter.LFunction χ ζ‖| by
          linarith [neg_abs_le (Real.log ‖DirichletCharacter.LFunction χ ζ‖)])
        rwa [mul_add] at h
      have h2' : (0 : ℝ) ≤ (9 : ℝ) * |Real.log ‖DirichletCharacter.LFunction χ ζ‖|
          - (Complex.re ∘ herglotzRieszKernel c s) ζ
            * |Real.log ‖DirichletCharacter.LFunction χ ζ‖| := by
        have h := mul_nonneg (show (0 : ℝ) ≤ 9 - (Complex.re ∘ herglotzRieszKernel c s) ζ by
          linarith) (abs_nonneg (Real.log ‖DirichletCharacter.LFunction χ ζ‖))
        rwa [sub_mul] at h
      linarith [h1', h2']
    have havg_abs : Real.circleAverage
          (fun z => |Real.log ‖DirichletCharacter.LFunction χ z‖|) c (5 / 2)
        ≤ (2 * Csup + Real.log 4) * L := by
      have hIntAbs := integral_abs_log_LFunction_le_five_halves hχ1 hC hA hbound (t := t)
      rw [hst, ← hLdef] at hIntAbs
      have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      have h := mul_le_mul_of_nonneg_left hIntAbs (inv_nonneg.mpr h2π.le)
      have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * Csup + Real.log 4) * L)
          = (2 * Csup + Real.log 4) * L := by
        rw [show (2 * Real.pi * (2 * Csup + Real.log 4) * L)
            = (2 * Real.pi) * ((2 * Csup + Real.log 4) * L) from by ring,
          inv_mul_cancel_left₀ (ne_of_gt h2π)]
      rw [h2] at h
      rw [Real.circleAverage_def]
      simp only [smul_eq_mul]
      exact h
    have havg2 : Real.circleAverage
          (fun z => -((9 : ℝ) * |Real.log ‖DirichletCharacter.LFunction χ z‖|)) c (5 / 2)
        = -((9 : ℝ) * Real.circleAverage
          (fun z => |Real.log ‖DirichletCharacter.LFunction χ z‖|) c (5 / 2)) := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      simp only [smul_eq_mul, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
      ring
    have hPavg : -((9 : ℝ) * ((2 * Csup + Real.log 4) * L))
        ≤ Real.circleAverage
          ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖))
          c (5 / 2) := by
      have h3 : -((9 : ℝ) * ((2 * Csup + Real.log 4) * L))
          ≤ -((9 : ℝ) * Real.circleAverage
            (fun z => |Real.log ‖DirichletCharacter.LFunction χ z‖|) c (5 / 2)) := by
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_left havg_abs (by norm_num)
      rw [← havg2] at h3
      exact le_trans h3 hmono
    -- Every divisor support point is at distance `≥ δ` from `s`.
    have huCB_of : ∀ u : ℂ, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u ≠ 0 → u ∈ Metric.closedBall c (5 / 2) := by
      intro u hDu
      have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2))).support
          ⊆ Metric.closedBall c (5 / 2) :=
        (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2))).supportWithinDomain
      apply hsup
      exact Function.mem_support.mpr hDu
    have hfu_of : ∀ u : ℂ, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u ≠ 0 →
          DirichletCharacter.LFunction χ u = 0 := by
      intro u hDu
      have huCB := huCB_of u hDu
      by_contra hne'
      have hord : analyticOrderAt (DirichletCharacter.LFunction χ) u = 0 :=
        (AnalyticAt.analyticOrderAt_eq_zero (hAnalytic u huCB)).mpr hne'
      have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u = 0 := by
        have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hAnalytic huCB
        rw [hord] at h
        simpa using h
      exact hDu hD0
    have hsu_ge : ∀ u : ℂ, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u ≠ 0 → δ ≤ ‖s - u‖ := by
      intro u hDu
      have hfu := hfu_of u hDu
      have him : |t - u.im| ≤ ‖s - u‖ := by
        have h := Complex.abs_im_le_norm (s - u)
        have hre : (s - u).im = t - u.im := by
          rw [Complex.sub_im, ← htdef]
        rwa [hre] at h
      by_cases hle1 : (1 : ℝ) ≤ u.re
      · exact absurd hfu (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hle1)
      · push Not at hle1
        by_cases h0 : (0 : ℝ) < u.re
        · have hmem : u ∈ LZeros χ := ⟨hfu, h0, hle1⟩
          have hg := hgap ⟨u, hmem⟩
          have h2 : |T - (|u.im|)| ≤ |t - u.im| := by
            have h := abs_abs_sub_abs_le_abs_sub t u.im
            rwa [hst] at h
          linarith [hg, h2, him]
        · push Not at h0
          have him0 : u.im = 0 := by
            by_contra him'
            exact (LFunction_ne_zero_of_left_half_plane hχ hχ1 h0 him') hfu
          rw [him0] at him
          have hT1 : (1 : ℝ) ≤ |t| := by rw [hst]; exact hT
          simp only [sub_zero] at him
          linarith [him, hT1, hδ1]
    -- Each Blaschke factor is at least `2δ/9` in norm.
    have hB_ge : ∀ u : ℂ, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c (5 / 2)) u ≠ 0 →
          Real.log (2 * δ / 9) ≤ Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
            / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ := by
      intro u hDu
      apply Real.log_le_log (by positivity)
      have hsu := hsu_ge u hDu
      have huCB := huCB_of u hDu
      have hdist_u : ‖u - c‖ ≤ 5 / 2 := by
        have h := Metric.mem_closedBall.mp huCB
        rw [dist_eq_norm] at h
        exact h
      have hden_ne : (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c)) ≠ 0 := by
        intro h0
        have h1 : ‖conj (u - c) * (s - c)‖ = (5 / 2 : ℝ) ^ 2 := by
          have h2 : conj (u - c) * (s - c) = (((5 / 2 : ℝ) : ℂ)) ^ 2 := by
            rw [sub_eq_zero] at h0
            exact h0.symm
          rw [h2, norm_pow]
          have hn : ‖(((5 / 2 : ℝ) : ℂ))‖ = 5 / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          rw [hn]
        have h2 : ‖conj (u - c) * (s - c)‖ ≤ 5 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖u - c‖ * ‖s - c‖ ≤ (5 / 2) * 2 :=
                mul_le_mul hdist_u hsc_le (norm_nonneg _) (by norm_num)
            _ = 5 := by norm_num
        rw [h1] at h2
        norm_num at h2
      have hnum : (5 / 2 : ℝ) * δ ≤ ‖(((5 / 2 : ℝ) : ℂ)) * (s - u)‖ := by
        rw [norm_mul]
        have hn : ‖(((5 / 2 : ℝ) : ℂ))‖ = 5 / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        rw [hn]
        exact mul_le_mul_of_nonneg_left hsu (by norm_num)
      have hden : ‖(((5 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖ ≤ 45 / 4 := by
        calc ‖(((5 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖
            ≤ ‖(((5 / 2 : ℝ) : ℂ)) ^ 2‖ + ‖conj (u - c) * (s - c)‖ := norm_sub_le _ _
          _ ≤ (5 / 2) ^ 2 + 5 := by
              apply add_le_add _ _
              · rw [norm_pow]
                have hn : ‖(((5 / 2 : ℝ) : ℂ))‖ = 5 / 2 := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
                rw [hn]
              · rw [norm_mul, Complex.norm_conj]
                calc ‖u - c‖ * ‖s - c‖ ≤ (5 / 2) * 2 :=
                      mul_le_mul hdist_u hsc_le (norm_nonneg _) (by norm_num)
                  _ = 5 := by norm_num
          _ = 45 / 4 := by norm_num
      rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hden_ne)]
      calc (2 * δ / 9) * ‖(((5 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - c) * (s - c)‖
          ≤ (2 * δ / 9) * (45 / 4) := mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (5 / 2) * δ := by ring
        _ ≤ ‖(((5 / 2 : ℝ) : ℂ)) * (s - u)‖ := hnum
    -- The zero sum is at least `-log(9/(2δ))` times the divisor count.
    have hfin : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2))).support.Finite :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2))).finiteSupport (isCompact_closedBall c (5 / 2))
    have hcnt : ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) ≤ Kint * L := by
      have h := interval_zero_count_five_halves hχ1 hC hA hbound (t := t)
      rw [← hKintdef, hst, ← hLdef] at h
      exact h
    have hsum_ge : - Real.log (9 / (2 * δ)) * (Kint * L)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ := by
      have hpt : ∀ u : ℂ, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)
          ≤ ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ := by
        intro u
        by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u = 0
        · simp [hDu]
        · apply mul_le_mul_of_nonneg_left (hB_ge u hDu)
          have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAnalytic (huCB_of u hDu)]
            simp
          exact_mod_cast hDnn
      have hfin_f : (fun u => ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)).support.Finite :=
        hfin.subset (by
          intro u hu
          rw [Function.mem_support] at hu
          rw [Function.mem_support]
          intro hDu0
          exact hu (by simp [hDu0]))
      have hfin_g : (fun u => ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖).support.Finite :=
        hfin.subset (by
          intro u hu
          rw [Function.mem_support] at hu
          rw [Function.mem_support]
          intro hDu0
          exact hu (by simp [hDu0]))
      have hsum_eq : (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
          = ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9) := by
        have h1 : (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
            = ∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9) :=
          finsum_eq_sum_of_support_subset _ (by
            intro u hu
            have hDu0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall c (5 / 2)) u ≠ 0 := by
              intro h0
              exact (Function.mem_support.mp hu) (by simp [h0])
            exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
        have h2 : (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
            = (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)) * Real.log (2 * δ / 9) := by
          rw [Finset.sum_mul]
        have h3 : (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ))
            = ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) := by
          rw [← Int.cast_sum]
          congr 1
          exact (finsum_eq_sum_of_support_subset _ (by
            intro u hu
            exact hfin.mem_toFinset.mpr hu)).symm
        rw [h1, h2, h3]
      have hlog29 : Real.log (2 * δ / 9) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        have h : (2 : ℝ) * δ ≤ 2 := by
          calc (2 : ℝ) * δ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hδ1 (by norm_num)
            _ = 2 := mul_one 2
        linarith [h]
      have hlog_inv : Real.log (2 * δ / 9) = - Real.log (9 / (2 * δ)) := by
        have h1 : (2 * δ / 9 : ℝ) = (9 / (2 * δ))⁻¹ := by
          rw [inv_div]
        rw [h1, Real.log_inv]
      calc - Real.log (9 / (2 * δ)) * (Kint * L)
          = Real.log (2 * δ / 9) * (Kint * L) := by
            rw [hlog_inv]
        _ ≤ Real.log (2 * δ / 9)
            * ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) :=
            mul_le_mul_of_nonpos_left hcnt hlog29
        _ = (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)) := by
            rw [mul_comm (Real.log (2 * δ / 9)) _]
            exact hsum_eq.symm
        _ ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ :=
            finsum_le_finsum hfin_f hfin_g hpt
    have hlogδ : Real.log (9 / (2 * δ))
        ≤ Real.log (9 / 2) + Real.log (K + 1) + L := by
      have hKL : ((K : ℝ) + 1) * L ≠ 0 := mul_ne_zero (by linarith) hLpos.ne'
      have h1 : (9 : ℝ) / (2 * δ) = (9 / 2) * ((K + 1) * L) := by
        rw [hδdef]
        field_simp
      rw [h1, Real.log_mul (by norm_num) hKL,
        Real.log_mul (by linarith : (K : ℝ) + 1 ≠ 0) hLpos.ne']
      have hlogL : Real.log L ≤ L := by
        have h := Real.log_le_sub_one_of_pos hLpos
        linarith
      linarith [hlogL]
    have hfin : - Real.log ‖DirichletCharacter.LFunction χ s‖
        ≤ 9 * (2 * Csup + Real.log 4) * L + Real.log (9 / (2 * δ)) * (Kint * L) := by
      linarith [hval, hPavg, hsum_ge]
    calc - Real.log ‖DirichletCharacter.LFunction χ s‖
        ≤ 9 * (2 * Csup + Real.log 4) * L + Real.log (9 / (2 * δ)) * (Kint * L) := hfin
      _ ≤ 9 * (2 * Csup + Real.log 4) * L
          + (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kint * L) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right hlogδ (mul_nonneg hKint0 (by linarith : (0 : ℝ) ≤ L))) _
      _ ≤ (9 * (2 * Csup + Real.log 4) + Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1)) * L ^ 2 := by
          have hcoef : (0 : ℝ) ≤ 9 * (2 * Csup + Real.log 4) := by
            apply mul_nonneg (by norm_num)
            have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            linarith [hCsup0, hlog4]
          have h1 : 9 * (2 * Csup + Real.log 4) * L
              ≤ 9 * (2 * Csup + Real.log 4) * L ^ 2 := by
            calc 9 * (2 * Csup + Real.log 4) * L
                = (9 * (2 * Csup + Real.log 4)) * L := by ring
              _ ≤ (9 * (2 * Csup + Real.log 4)) * L ^ 2 := by
                  apply mul_le_mul_of_nonneg_left _ hcoef
                  calc L = L * 1 := by ring
                    _ ≤ L * L := mul_le_mul_of_nonneg_left hlog1 (by linarith)
                    _ = L ^ 2 := by ring
          have h2 : (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kint * L)
              ≤ Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 := by
            have hcoef2 : (0 : ℝ) ≤ Real.log (9 / 2) + Real.log (K + 1) := by
              have h2' : (0 : ℝ) ≤ Real.log (9 / 2) := Real.log_nonneg (by norm_num)
              have h3' : (0 : ℝ) ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
              linarith
            have hL2 : L ≤ L ^ 2 := by
              calc L = L * 1 := by ring
                _ ≤ L * L := mul_le_mul_of_nonneg_left hlog1 (by linarith)
                _ = L ^ 2 := by ring
            have hbound2 : (Real.log (9 / 2) + Real.log (K + 1)) * (Kint * L)
                ≤ (Real.log (9 / 2) + Real.log (K + 1)) * (Kint * L ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hKint0) hcoef2
            calc (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kint * L)
                = (Real.log (9 / 2) + Real.log (K + 1)) * (Kint * L) + Kint * L ^ 2 := by ring
              _ ≤ (Real.log (9 / 2) + Real.log (K + 1)) * (Kint * L ^ 2) + Kint * L ^ 2 :=
                  add_le_add_left hbound2 _
              _ = Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 := by ring
          calc 9 * (2 * Csup + Real.log 4) * L
                + (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kint * L)
              ≤ 9 * (2 * Csup + Real.log 4) * L ^ 2
                  + Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 :=
                add_le_add h1 h2
            _ = (9 * (2 * Csup + Real.log 4) + Kint * (Real.log (9 / 2) + Real.log (K + 1) + 1)) * L ^ 2 := by
                ring

#print axioms log_LFunction_ge_of_poisson_gap

/-- Gap version of `integral_abs_log_LFunction_small` (Stage 6): the
`∫ |log ‖L‖|` bound on the radius-`1/2` circle about `s`, with the GRH
lower bound `log_LFunction_ge_of_poisson` replaced by Lemma 4
(`log_LFunction_ge_of_poisson_gap`) and the convexity bound by
`LFunction_log_le_of_convexity_small_gap`. No `ε` remains: the cost of
the `log(1/δ)` in Lemma 4 is one extra `log` factor, so the conclusion
is `O(log² T)`, in existential-constant form. -/
lemma integral_abs_log_LFunction_small_gap {χ : DirichletCharacter ℂ N}
    (hχprim : DirichletCharacter.IsPrimitive χ) (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C6 : ℝ, 0 ≤ C6 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {t : ℝ} {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → s.im = t → |t| = T →
        ∫ θ in (0:ℝ)..(2 * Real.pi),
            |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖|
          ≤ C6 * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  have hCsup0 : (0 : ℝ) ≤ Csup := by
    rw [hCsupdef]
    have h1 := le_max_right (Real.log C) 0
    linarith [hA]
  obtain ⟨C4, hC40, hC4⟩ := log_LFunction_ge_of_poisson_gap hχprim hχ hC hA hbound hK
  refine ⟨4 * Real.pi * Csup + 2 * Real.pi * C4, ?_, ?_⟩
  · apply add_nonneg
    · exact mul_nonneg (by positivity) hCsup0
    · exact mul_nonneg (by positivity) hC40
  · intro T hT hgap t s hs1 hs2 hst hstT
    have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
    have hstT' : |s.im| = T := by
      rw [hst]
      exact hstT
    have hLsne : DirichletCharacter.LFunction χ s ≠ 0 :=
      LFunction_ne_zero_of_good_height hχprim hχ hT hK hgap hstT'
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    have hAn2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) := by
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    set g : ℝ → ℝ := fun θ => Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ with hgdef
    have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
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
      (f := DirichletCharacter.LFunction χ) hAn hLsne
    rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at havg
    rw [Real.circleAverage_def] at havg
    have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
        = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖DirichletCharacter.LFunction χ s‖) := by
      have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      rw [smul_eq_mul] at havg
      have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
      rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
      exact h
    -- The zero sum in the Jensen average is nonnegative.
    have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
          * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹) := by
      apply finsum_nonneg
      intro u
      by_cases hDu : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u = 0
      · simp [hDu]
      · have huCB : u ∈ Metric.closedBall s (1 / 2) := by
          have hsup : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))).support
              ⊆ Metric.closedBall s (1 / 2) :=
            (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))).supportWithinDomain
          apply hsup
          exact Function.mem_support.mpr hDu
        have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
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
              have hDs : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                  (Metric.closedBall s (1 / 2)) s = 0 := by
                have hmem : s ∈ Metric.closedBall s (1 / 2) := by
                  rw [Metric.mem_closedBall, dist_self]; norm_num
                rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
                have hord : analyticOrderAt (DirichletCharacter.LFunction χ) s = 0 :=
                  (AnalyticAt.analyticOrderAt_eq_zero
                    (Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) s)).mpr hLsne
                rw [hord]
                simp
              exact hDu (by rw [← hsu]; exact hDs)
            · exact hpos
          have hle1 : (1:ℝ) ≤ (1 / 2 : ℝ) / ‖s - u‖ := (one_le_div hpos).mpr hdist
          rw [div_eq_mul_inv] at hle1
          exact Real.log_nonneg hle1
        exact mul_nonneg (by exact_mod_cast hDnn) hlognn
    have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), max (g θ) 0 ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := by
      intro θ _
      have h1 : g θ ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := by
        have hmem : circleMap s (1 / 2) θ ∈ Metric.sphere s (1 / 2) :=
          circleMap_mem_sphere s (by norm_num : (0:ℝ) ≤ 1 / 2) θ
        have h2 := LFunction_log_le_of_convexity_small_gap hχ hC hA hbound
          hs1 hs2 (ζ := circleMap s (1 / 2) θ) hmem
        rw [hst] at h2
        exact h2
      have h2 : (0 : ℝ) ≤ Csup * Real.log ((N:ℝ) * (|t| + 2)) := mul_nonneg hCsup0 (by linarith)
      exact max_le h1 h2
    have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 2 * Real.pi * (Csup * Real.log ((N : ℝ) * (|t| + 2))) := by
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
    have hlow := hC4 hT hgap hs1 hs2 hstT'
    rw [hsplit, hIntg]
    have hlog1T : (1 : ℝ) ≤ Real.log ((N : ℝ) * (T + 2)) := by
      have h := one_le_log_N_add_two (t := T) hN2
      rwa [abs_of_nonneg (show (0 : ℝ) ≤ T by linarith)] at h
    have hL2T : Real.log ((N : ℝ) * (T + 2)) ≤ (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
      calc Real.log ((N : ℝ) * (T + 2)) = Real.log ((N : ℝ) * (T + 2)) * 1 := by ring
        _ ≤ Real.log ((N : ℝ) * (T + 2)) * Real.log ((N : ℝ) * (T + 2)) :=
            mul_le_mul_of_nonneg_left hlog1T (by linarith)
        _ = (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by ring
    have hIntposT : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 2 * Real.pi * (Csup * Real.log ((N : ℝ) * (T + 2))) := by
      rw [hstT] at hIntpos
      exact hIntpos
    have hA : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 4 * Real.pi * Csup * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
      have h1 : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
          ≤ 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (T + 2)))) :=
        mul_le_mul_of_nonneg_left hIntposT (by norm_num)
      have h2 : 2 * (2 * Real.pi * (Csup * Real.log ((N : ℝ) * (T + 2))))
          ≤ 4 * Real.pi * Csup * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
        have h3 : (2:ℝ) * (2 * Real.pi * (Csup * Real.log ((N:ℝ)*(T+2))))
            = (4 * Real.pi * Csup) * Real.log ((N:ℝ)*(T+2)) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left hL2T (by positivity)
      exact le_trans h1 h2
    have hB : -(2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖DirichletCharacter.LFunction χ s‖))
        ≤ 2 * Real.pi * C4 * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
      have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
          * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)) :=
        mul_nonneg (by positivity) hsum_nonneg
      have hlogterm : 2 * Real.pi * (- Real.log ‖DirichletCharacter.LFunction χ s‖)
          ≤ 2 * Real.pi * (C4 * (Real.log ((N:ℝ)*(T+2))) ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have heq : -(2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
              * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
            + Real.log ‖DirichletCharacter.LFunction χ s‖))
          = -(2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
              * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)))
            + 2 * Real.pi * (- Real.log ‖DirichletCharacter.LFunction χ s‖) := by ring
      rw [heq]
      linarith [hπsum, hlogterm]
    have hC6 : (4 * Real.pi * Csup + 2 * Real.pi * C4) * (Real.log ((N:ℝ)*(T+2))) ^ 2
        = 4 * Real.pi * Csup * (Real.log ((N:ℝ)*(T+2))) ^ 2
          + 2 * Real.pi * C4 * (Real.log ((N:ℝ)*(T+2))) ^ 2 := by ring
    rw [hC6]
    linarith [hA, hB]

#print axioms integral_abs_log_LFunction_small_gap

/-- Gap version of `logDeriv_offLine_small_disc` (Stage 7): the
`(L'/L)(s)` bound on the strip `0 ≤ Re s ≤ 2` at a good height, from the
differentiated Poisson–Jensen formula on the radius-`1/2` disc about `s`.
The `ε` of the GRH version is replaced by the gap `δ`: zeros in the disc
are at distance `≥ δ` from `s` (ordinate gap for nontrivial zeros,
`Im u = 0` for trivial zeros, no zeros at `Re ≥ 1`), so each Blaschke
term is `≤ 1/δ + 2`; the divisor count is `divisor_sum_le_small_gap`
and the integral term is Stage 6. The final constant is
`C7 = C6 + Kint * (K + 3)`, using `1/δ = (K+1) * L` and `L ≤ L²`. -/
lemma logDeriv_gap_small_disc {χ : DirichletCharacter ℂ N}
    (hχprim : DirichletCharacter.IsPrimitive χ) (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C7 : ℝ, 0 ≤ C7 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {t : ℝ} {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → s.im = t → |t| = T →
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
          ≤ C7 * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
  set Csup : ℝ := max (Real.log C) 0 + 2 * A + 1 with hCsupdef
  set Kint : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5)
    with hKintdef
  have hKint0 : (0 : ℝ) ≤ Kint := by
    rw [hKintdef]
    apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith [h1, h2, hA]
  obtain ⟨C6, hC60, hC6⟩ := integral_abs_log_LFunction_small_gap hχprim hχ hC hA hbound hK
  refine ⟨C6 + Kint * (K + 3), add_nonneg hC60 (mul_nonneg hKint0 (by linarith)), ?_⟩
  intro T hT hgap t s hs1 hs2 hst hstT
  set L : ℝ := Real.log ((N : ℝ) * (T + 2)) with hLdef
  set δ : ℝ := 1 / ((K + 1) * L) with hδdef
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog1T : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have h := one_le_log_N_add_two (t := T) hN2
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ T by linarith)] at h
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2 : L ≤ L ^ 2 := by
    calc L = L * 1 := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hlog1T (by linarith)
      _ = L ^ 2 := by ring
  have hδpos : (0 : ℝ) < δ := by
    rw [hδdef]
    exact one_div_pos.mpr (mul_pos (by linarith) hLpos)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (mul_pos (by linarith) hLpos)]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (K + 1) * L := mul_le_mul (by linarith) hlog1T (by norm_num) (by linarith)
  have hstT' : |s.im| = T := by
    rw [hst]
    exact hstT
  have hLsne : DirichletCharacter.LFunction χ s ≠ 0 :=
    LFunction_ne_zero_of_good_height hχprim hχ hT hK hgap hstT'
  -- The small-circle integral bound (Stage 6).
  have hIntAbs := hC6 hT hgap hs1 hs2 hst hstT
  have hAnalytic : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hsball : s ∈ Metric.ball s (1 / 2) := by
    rw [Metric.mem_ball, dist_self]; norm_num
  have hPJ := differentiatedPoissonJensen_proof (R := 1 / 2) (c := s)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hLsne s hsball hLsne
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
      (Real.log ‖DirichletCharacter.LFunction χ (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
      = (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (fun θ : ℝ => (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 1 / 2) (c := s)
    (f := DirichletCharacter.LFunction χ) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  -- Zero-sum bound on the small disc, gap version.
  have hZ : ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℂ)
      * (1 / (s - u) + conj (u - s)
        / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖
      ≤ (1 / δ + 2) * (Kint * L) := by
    set D : Function.locallyFinsuppWithin (Metric.closedBall s (1 / 2)) ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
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
          / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))‖ ≤ 1 / δ + 2 := by
      intro u hu
      have huD : D u ≠ 0 := by
        have hmem : u ∈ D.support := hfin.mem_toFinset.mp hu
        exact Function.mem_support.mp hmem
      have huCB : u ∈ Metric.closedBall s (1 / 2) :=
        D.supportWithinDomain (hfin.mem_toFinset.mp hu)
      have hfu : DirichletCharacter.LFunction χ u = 0 := by
        by_contra hne'
        have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) := by
          intro x _
          exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
        have hord : analyticOrderAt (DirichletCharacter.LFunction χ) u = 0 :=
          (AnalyticAt.analyticOrderAt_eq_zero (hA u huCB)).mpr hne'
        have hD0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall s (1 / 2)) u = 0 := by
          have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB
          rw [hord] at h
          simpa using h
        exact huD (by rw [hDdef]; exact hD0)
      -- Gap trichotomy: every zero in the disc is at distance `≥ δ` from `s`.
      have hsu : δ ≤ ‖s - u‖ := by
        have him : |t - u.im| ≤ ‖s - u‖ := by
          have h := Complex.abs_im_le_norm (s - u)
          have hre : (s - u).im = t - u.im := by
            rw [Complex.sub_im, ← hst]
          rwa [hre] at h
        by_cases hle1 : (1 : ℝ) ≤ u.re
        · exact absurd hfu (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hle1)
        · push Not at hle1
          by_cases h0 : (0 : ℝ) < u.re
          · have hmem : u ∈ LZeros χ := ⟨hfu, h0, hle1⟩
            have hg := hgap ⟨u, hmem⟩
            have h2 : |T - (|u.im|)| ≤ |t - u.im| := by
              have h := abs_abs_sub_abs_le_abs_sub t u.im
              rwa [hstT] at h
            linarith [hg, h2, him]
          · push Not at h0
            have him0 : u.im = 0 := by
              by_contra him'
              exact (LFunction_ne_zero_of_left_half_plane hχprim hχ h0 him') hfu
            rw [him0] at him
            have hT1 : (1 : ℝ) ≤ |t| := by rw [hstT]; exact hT
            simp only [sub_zero] at him
            linarith [him, hT1, hδ1]
      have hb1 : ‖1 / (s - u)‖ ≤ 1 / δ := by
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le hδpos hsu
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
        _ ≤ 1 / δ + 2 := add_le_add hb1 hb2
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
            · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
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
      _ ≤ ∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ) * (1 / δ + 2) := by
          apply Finset.sum_le_sum
          intro u hu
          have hnn : (0 : ℤ) ≤ D u := by
            by_cases huCB : u ∈ Metric.closedBall s (1 / 2)
            · have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
              rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB]
              simp
            · rw [hDdef, MeromorphicOn.divisor_def]
              split_ifs with h
              · exact absurd h.2 huCB
              · exact le_refl 0
          exact mul_le_mul_of_nonneg_left (hβbound u hu) (by exact_mod_cast hnn)
      _ = (∑ u ∈ hfin.toFinset, ((D u : ℤ) : ℝ)) * (1 / δ + 2) := by
          rw [Finset.sum_mul]
      _ = (∑ᶠ u, ((D u : ℤ) : ℝ)) * (1 / δ + 2) := by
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
      _ ≤ (Kint * L) * (1 / δ + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by
            exact add_nonneg (one_div_pos.mpr hδpos).le (by norm_num))
          have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ)) ≤ Kint * L := by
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
            have hcnt := divisor_sum_le_small_gap hχ hC hA hbound hs1 hs2 hst
            rw [hstT] at hcnt
            exact hcnt
          exact hcntR
      _ = (1 / δ + 2) * (Kint * L) := by ring
  -- Kernel norm on the small disc: `‖2(ζ-s)/(ζ-s)²‖ = 4`.
  have hKnorm : ∀ θ : ℝ, ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
    intro θ
    have hζnorm : ‖circleMap s (1 / 2) θ - s‖ = 1 / 2 := by
      have hζ : circleMap s (1 / 2) θ - s = ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        show s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - s = _
        ring
      rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc ‖(Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        = |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖|
          * ‖2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| * 4 := by
          congr 1
          have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [norm_div, norm_mul, h2n, hζnorm, norm_pow, hζnorm]
          norm_num
      _ ≤ 4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| :=
          le_of_eq (by ring)
  have hCirc : CircleIntegrable (fun z => Real.log ‖DirichletCharacter.LFunction χ z‖)
      s (1 / 2) := by
    have hAn : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hAbsInt : IntervalIntegrable
      (fun θ => |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖|)
      MeasureTheory.volume 0 (2 * Real.pi) := CircleIntegrable.abs hCirc
  have hA_bound : ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * (C6 * L ^ 2) := by
    calc ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            4 * |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _ _
          · apply Filter.Eventually.of_forall
            intro θ _
            exact hKnorm θ
          · exact hAbsInt.const_mul 4
      _ = 4 * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            |Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ 4 * (C6 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hIntAbs (by norm_num)
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hPJ]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
                (Metric.closedBall s (1 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖DirichletCharacter.LFunction χ (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kint * L))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hA_bound _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ ≤ (C6 + Kint * (K + 3)) * L ^ 2 := by
        have hδeq : (1 : ℝ) / δ = (K + 1) * L := by
          rw [hδdef, one_div_one_div]
        have h2k : (2 : ℝ) * Kint * L ≤ 2 * Kint * L ^ 2 := by
          calc (2 : ℝ) * Kint * L = (2 * Kint) * L := by ring
            _ ≤ (2 * Kint) * L ^ 2 :=
                mul_le_mul_of_nonneg_left hL2 (mul_nonneg (by norm_num) hKint0)
            _ = 2 * Kint * L ^ 2 := by ring
        have hW : (1 / δ + 2) * (Kint * L) ≤ Kint * (K + 3) * L ^ 2 := by
          calc (1 / δ + 2) * (Kint * L) = ((K + 1) * L + 2) * (Kint * L) := by rw [hδeq]
            _ = Kint * (K + 1) * L ^ 2 + 2 * Kint * L := by ring
            _ ≤ Kint * (K + 1) * L ^ 2 + 2 * Kint * L ^ 2 := add_le_add_right h2k _
            _ = Kint * (K + 3) * L ^ 2 := by ring
        have h4le : (4 : ℝ) * (C6 * L ^ 2) ≤ 2 * Real.pi * (C6 * L ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC60 (sq_nonneg L))
          have hpi : (2 : ℝ) ≤ Real.pi := by
            have h := Real.pi_gt_three
            linarith
          linarith [hpi]
        rw [show (1 / (2 * Real.pi) : ℝ) * (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kint * L)))
            = (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kint * L))) / (2 * Real.pi) by
          rw [mul_comm (1 / (2 * Real.pi)) _]
          exact (div_eq_mul_one_div _ _).symm]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc 4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kint * L))
            ≤ 2 * Real.pi * (C6 * L ^ 2) + 2 * Real.pi * (Kint * (K + 3) * L ^ 2) :=
              add_le_add h4le (mul_le_mul_of_nonneg_left hW (by positivity))
          _ = (C6 + Kint * (K + 3)) * L ^ 2 * (2 * Real.pi) := by ring

#print axioms logDeriv_gap_small_disc

/-- `‖sin(πz)‖²` in general (no hypothesis on `sin²(π·Re z)`): the
`re`/`im` computations are copied from `norm_sin_pi_sq`, with the
finish `sin²·cosh² + cos²·sinh² = sin² + sinh²` via `cosh² = sinh²+1`
and `sin²+cos² = 1`. -/
lemma norm_sin_pi_sq_general {z : ℂ} :
    ‖Complex.sin (Real.pi * z)‖ ^ 2
      = Real.sin (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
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
  have hcosh := Real.cosh_sq (Real.pi * z.im)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsinre, hsinim]
  have e1 : (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        * (Real.sin (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
      = Real.sin (Real.pi * z.re) ^ 2 * Real.cosh (Real.pi * z.im) ^ 2 := by ring
  have e2 : (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
        * (Real.cos (Real.pi * z.re) * Real.sinh (Real.pi * z.im))
      = Real.cos (Real.pi * z.re) ^ 2 * Real.sinh (Real.pi * z.im) ^ 2 := by ring
  rw [e1, e2, hcosh]
  rw [show Real.sin (Real.pi * z.re) ^ 2 * (Real.sinh (Real.pi * z.im) ^ 2 + 1)
      + Real.cos (Real.pi * z.re) ^ 2 * Real.sinh (Real.pi * z.im) ^ 2
    = Real.sin (Real.pi * z.re) ^ 2
      + Real.sinh (Real.pi * z.im) ^ 2
        * (Real.sin (Real.pi * z.re) ^ 2 + Real.cos (Real.pi * z.re) ^ 2) by ring, hsc]
  ring

/-- `‖cos(πz)‖²` in general, same computation as for `sin`. -/
lemma norm_cos_pi_sq_general {z : ℂ} :
    ‖Complex.cos (Real.pi * z)‖ ^ 2
      = Real.cos (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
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
  have hcosh := Real.cosh_sq (Real.pi * z.im)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hcosre, hcosim]
  have e1 : (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
        * (Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im))
      = Real.cos (Real.pi * z.re) ^ 2 * Real.cosh (Real.pi * z.im) ^ 2 := by ring
  have e2 : (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
        * (-(Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im)))
      = Real.sin (Real.pi * z.re) ^ 2 * Real.sinh (Real.pi * z.im) ^ 2 := by ring
  rw [e1, e2, hcosh]
  rw [show Real.cos (Real.pi * z.re) ^ 2 * (Real.sinh (Real.pi * z.im) ^ 2 + 1)
      + Real.sin (Real.pi * z.re) ^ 2 * Real.sinh (Real.pi * z.im) ^ 2
    = Real.cos (Real.pi * z.re) ^ 2
      + Real.sinh (Real.pi * z.im) ^ 2
        * (Real.cos (Real.pi * z.re) ^ 2 + Real.sin (Real.pi * z.re) ^ 2) by ring]
  rw [show Real.cos (Real.pi * z.re) ^ 2 + Real.sin (Real.pi * z.re) ^ 2 = 1 by linarith]
  ring

/-- Monotonicity of `sinh`, proved from `Real.exp_le_exp` (the
`Real.sinh_strictMono` lemma lives in `DerivHyp`, which is not in this
file's import closure). -/
lemma sinh_le_sinh_of_le {a b : ℝ} (h : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg h)
  linarith [h1, h2]

/-- `|sinh x| = sinh |x|`, proved from `Real.sinh_eq` (the
`Real.abs_sinh` lemma lives in `DerivHyp`, which is not in this file's
import closure). -/
lemma abs_sinh_eq (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hs : (0 : ℝ) ≤ Real.sinh x := by
      rw [Real.sinh_eq]
      have h1 : (1 : ℝ) ≤ Real.exp x := by
        have h := Real.exp_le_exp.mpr hx
        rwa [Real.exp_zero] at h
      have h2 : Real.exp (-x) ≤ 1 := by
        have h := Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
        rwa [Real.exp_zero] at h
      linarith [h1, h2]
    rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hx]
    have hs : Real.sinh x ≤ 0 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp x ≤ 1 := by
        have h := Real.exp_le_exp.mpr hx
        rwa [Real.exp_zero] at h
      have h2 : (1 : ℝ) ≤ Real.exp (-x) := by
        have h := Real.exp_le_exp.mpr (show (0 : ℝ) ≤ -x by linarith)
        rwa [Real.exp_zero] at h
      linarith [h1, h2]
    rw [abs_of_nonpos hs]
    have hodd : Real.sinh (-x) = -Real.sinh x := by
      rw [Real.sinh_eq, Real.sinh_eq, neg_neg]
      ring
    rw [hodd]

/-- `sinh(π/2) ≥ 1`: `sinh 1 = (e - e⁻¹)/2 > 1` since `e > 2.71` and
`e⁻¹ < 1/2`, and `sinh` is strictly monotone. -/
lemma sinh_pi_div_two_ge_one : (1 : ℝ) ≤ Real.sinh (Real.pi / 2) := by
  have h1 : (1 : ℝ) ≤ Real.sinh 1 := by
    rw [Real.sinh_eq]
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      linarith [he]
    linarith [he, hinv]
  calc (1 : ℝ) ≤ Real.sinh 1 := h1
    _ ≤ Real.sinh (Real.pi / 2) := by
        apply sinh_le_sinh_of_le
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        linarith

/-- `sinh²(π·Im z) ≥ 1` when `|Im z| ≥ 1/2`, by monotonicity of `sinh`
and `sinh(π/2) ≥ 1`. -/
lemma one_le_sinh_sq_pi_im {z : ℂ} (him : (1 : ℝ) / 2 ≤ |z.im|) :
    (1 : ℝ) ≤ Real.sinh (Real.pi * z.im) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Real.sinh (Real.pi / 2) := sinh_pi_div_two_ge_one
  have h3 : Real.pi / 2 ≤ |Real.pi * z.im| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi / 2 = Real.pi * (1 / 2) := by ring
      _ ≤ Real.pi * |z.im| := mul_le_mul_of_nonneg_left him Real.pi_pos.le
  have h4 : Real.sinh (Real.pi / 2) ≤ Real.sinh |Real.pi * z.im| :=
    sinh_le_sinh_of_le h3
  rw [← abs_sinh_eq] at h4
  have h5 : (1 : ℝ) ≤ |Real.sinh (Real.pi * z.im)| := le_trans h1 h4
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ |Real.sinh (Real.pi * z.im)| ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h5 2
    _ = Real.sinh (Real.pi * z.im) ^ 2 := by rw [sq_abs]

/-- `sin(πz) ≠ 0` when `|Im z| ≥ 1/2`: `‖sin‖² = sin² + sinh² ≥ 1`. -/
lemma sin_pi_ne_zero_of_half_im {z : ℂ} (him : (1 : ℝ) / 2 ≤ |z.im|) :
    Complex.sin (Real.pi * z) ≠ 0 := by
  intro h0
  have hs := norm_sin_pi_sq_general (z := z)
  rw [h0, norm_zero] at hs
  have hb := one_le_sinh_sq_pi_im him
  have h1 : (0 : ℝ) ≤ Real.sin (Real.pi * z.re) ^ 2 := sq_nonneg _
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hs
  linarith [hs, hb, h1]

/-- `‖cot(πz)‖ ≤ 2` when `|Im z| ≥ 1/2`: `‖cos‖²/‖sin‖² =
(cos² + sinh²)/(sin² + sinh²) ≤ (1 + sinh²)/sinh² ≤ 2`. -/
lemma norm_cot_pi_le_two {z : ℂ} (him : (1 : ℝ) / 2 ≤ |z.im|) :
    ‖Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖ ≤ 2 := by
  have hs := norm_sin_pi_sq_general (z := z)
  have hc := norm_cos_pi_sq_general (z := z)
  have hb := one_le_sinh_sq_pi_im him
  have hsin_pos : (0 : ℝ) < ‖Complex.sin (Real.pi * z)‖ := by
    have h1 : (0 : ℝ) < ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
      rw [hs]
      have h2 : (0 : ℝ) ≤ Real.sin (Real.pi * z.re) ^ 2 := sq_nonneg _
      linarith [hb, h2]
    have hne : ‖Complex.sin (Real.pi * z)‖ ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hcos_le : ‖Complex.cos (Real.pi * z)‖ ^ 2
      ≤ 2 * ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
    rw [hc, hs]
    have h1 : Real.cos (Real.pi * z.re) ^ 2 ≤ 1 := by
      have h := Real.sin_sq_add_cos_sq (Real.pi * z.re)
      have h2 : (0 : ℝ) ≤ Real.sin (Real.pi * z.re) ^ 2 := sq_nonneg _
      linarith
    have h2 : (0 : ℝ) ≤ Real.sin (Real.pi * z.re) ^ 2 := sq_nonneg _
    linarith [h1, h2, hb]
  rw [norm_div, div_le_iff₀ hsin_pos]
  have hsq : ‖Complex.cos (Real.pi * z)‖ ^ 2
      ≤ (2 * ‖Complex.sin (Real.pi * z)‖) ^ 2 := by
    calc ‖Complex.cos (Real.pi * z)‖ ^ 2 ≤ 2 * ‖Complex.sin (Real.pi * z)‖ ^ 2 := hcos_le
      _ ≤ 4 * ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
          have h : (0 : ℝ) ≤ ‖Complex.sin (Real.pi * z)‖ ^ 2 := sq_nonneg _
          linarith
      _ = (2 * ‖Complex.sin (Real.pi * z)‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

omit [NeZero N] in
/-- The gamma-factor log-derivative bound at a general point `w` with
`|Im w| = T ≥ 1` and `-(T+1/2) ≤ Re w ≤ T+3/2` (Stage 8): the range
covers both `u` and `1-u` for `u = σ ± iT`, `σ ∈ [-(T+1/2), 0]`.
Generalises `gammaFactor_logDeriv_bound_of_line` from half-integer
lines: the digamma argument has `Re ≥ 1/4` (direct quarter-plane bound)
or `Re < 1/4` (reflection, with `‖cot‖ ≤ 2` by `norm_cot_pi_le_two`
instead of `= 1` on the lines). Pole avoidance is by `Im ≠ 0`. -/
lemma gammaFactor_logDeriv_bound_gap {χ : DirichletCharacter ℂ N}
    (hN2 : 2 ≤ N) :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ {T : ℝ} (_hT : 1 ≤ T) {w : ℂ},
      |w.im| = T → -(T + 1 / 2) ≤ w.re → w.re ≤ T + 3 / 2 →
      ‖deriv (DirichletCharacter.gammaFactor χ) w / DirichletCharacter.gammaFactor χ w‖
        ≤ Kg * Real.log ((N : ℝ) * (T + 2)) := by
  obtain ⟨Cq, hCq0, hCq⟩ := digamma_norm_le_of_quarter_re
  refine ⟨(1 + Cq + 2 * Real.pi) / 2, by linarith [hCq0, Real.pi_pos], ?_⟩
  intro T hT w hwT hw1 hw2
  set L : ℝ := Real.log ((N : ℝ) * (T + 2)) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have h := one_le_log_N_add_two (t := T) hN2
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ T by linarith)] at h
  have hlogpi : Real.log Real.pi ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by positivity)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hprod : (6 : ℝ) ≤ (N : ℝ) * (T + 2) := by
      have h := mul_le_mul (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2)
        (show (3 : ℝ) ≤ T + 2 by linarith) (by norm_num)
        (show (0 : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.zero_le N)
      calc (6 : ℝ) = 2 * 3 := by norm_num
        _ ≤ (N : ℝ) * (T + 2) := h
    linarith [hpi, hprod]
  have hlogpi_pos : (0 : ℝ) < Real.log Real.pi :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hwim : w.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hwT
    linarith
  have hwnorm : ‖w‖ ≤ 2 * T + 3 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    have hre : |w.re| ≤ T + 3 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [hwT] at h
    linarith [h, hre]
  -- Digamma bound in the quarter plane.
  have key : ∀ z : ℂ, (1 : ℝ) / 4 ≤ z.re → ‖z‖ ≤ T + 3 →
      ‖Complex.digamma z‖ ≤ Cq * L := by
    intro z hz1 hz2
    calc ‖Complex.digamma z‖ ≤ Cq * Real.log (2 + ‖z‖) := hCq z hz1
      _ ≤ Cq * L := mul_le_mul_of_nonneg_left (by
          apply Real.log_le_log (by positivity)
          calc (2 : ℝ) + ‖z‖ ≤ 2 + (T + 3) := by linarith
            _ = T + 5 := by ring
            _ ≤ 2 * (T + 2) := by linarith
            _ ≤ (N : ℝ) * (T + 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hN2) (by linarith)) hCq0
  -- Digamma bound at any `z` with `|Im z| ≥ 1/2`, via reflection if needed.
  have hψ : ∀ z : ℂ, (1 : ℝ) / 2 ≤ |z.im| → ‖z‖ ≤ T + 3 → ‖1 - z‖ ≤ T + 3 →
      ‖Complex.digamma z‖ ≤ (Cq + 2 * Real.pi) * L := by
    intro z hzim hzn h1zn
    by_cases hzq : (1 : ℝ) / 4 ≤ z.re
    · calc ‖Complex.digamma z‖ ≤ Cq * L := key z hzq hzn
        _ ≤ (Cq + 2 * Real.pi) * L := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            have hπ := Real.pi_pos
            linarith [hCq0]
    · push Not at hzq
      have hzim0 : z.im ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hzim
        norm_num at hzim
      have hne1 : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m => ne_neg_nat_of_im_ne_zero hzim0 m
      have hne2 : ∀ m : ℕ, (1 - z) ≠ -(m : ℂ) := by
        intro m
        apply ne_neg_nat_of_im_ne_zero
        have h1 : (1 - z).im = -z.im := by simp
        rw [h1]
        exact neg_ne_zero.mpr hzim0
      have hsin : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_ne_zero_of_half_im hzim
      have hrefl := digamma_reflection hne1 hne2 hsin
      have hψeq : Complex.digamma z
          = Complex.digamma (1 - z)
            - (Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
        linear_combination -hrefl
      have hψ1 : ‖Complex.digamma (1 - z)‖ ≤ Cq * L := by
        apply key
        · have h1 : (1 - z).re = 1 - z.re := by simp
          rw [h1]
          linarith
        · exact h1zn
      have hcot : ‖(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖
          ≤ 2 * Real.pi := by
        have h1 : (Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)
            = (Real.pi : ℂ) * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) := by
          rw [mul_div_assoc]
        rw [h1, norm_mul]
        have h2 : ‖(Real.pi : ℂ)‖ = Real.pi := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [h2]
        calc Real.pi * ‖Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖
            ≤ Real.pi * 2 := mul_le_mul_of_nonneg_left (norm_cot_pi_le_two hzim) Real.pi_pos.le
          _ = 2 * Real.pi := by ring
      have hcotL : ‖(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖
          ≤ 2 * Real.pi * L := by
        calc ‖(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖
            ≤ 2 * Real.pi := hcot
          _ = 2 * Real.pi * 1 := by ring
          _ ≤ 2 * Real.pi * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
      rw [hψeq]
      calc ‖Complex.digamma (1 - z)
              - (Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖
          ≤ ‖Complex.digamma (1 - z)‖
            + ‖(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)‖ :=
              norm_sub_le _ _
        _ ≤ Cq * L + 2 * Real.pi * L := add_le_add hψ1 hcotL
        _ = (Cq + 2 * Real.pi) * L := by ring
  -- Norm bounds for the digamma arguments.
  have hnorm_w2 : ‖w / 2‖ ≤ T + 3 / 4 := by
    calc ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, h2n]
      _ ≤ (2 * T + 3 / 2) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact hwnorm
      _ = T + 3 / 4 := by ring
  have hnorm_w1 : ‖(w + 1) / 2‖ ≤ T + 5 / 4 := by
    calc ‖(w + 1) / 2‖ = ‖w + 1‖ / 2 := by rw [norm_div, h2n]
      _ ≤ (‖w‖ + 1) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ = ‖w‖ + 1 := by rw [norm_one]
      _ ≤ T + 5 / 4 := by linarith [hwnorm]
  have hnorm_1w2 : ‖1 - w / 2‖ ≤ T + 7 / 4 := by
    calc ‖1 - w / 2‖ ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ := norm_sub_le _ _
      _ = 1 + ‖w / 2‖ := by rw [norm_one]
      _ ≤ 1 + (T + 3 / 4) := by linarith [hnorm_w2]
      _ = T + 7 / 4 := by ring
  have hnorm_1w1 : ‖1 - (w + 1) / 2‖ ≤ T + 9 / 4 := by
    calc ‖1 - (w + 1) / 2‖ ≤ ‖(1 : ℂ)‖ + ‖(w + 1) / 2‖ := norm_sub_le _ _
      _ = 1 + ‖(w + 1) / 2‖ := by rw [norm_one]
      _ ≤ 1 + (T + 5 / 4) := by linarith [hnorm_w1]
      _ = T + 9 / 4 := by ring
  have him2 : |(w / 2).im| = T / 2 := by
    have h1 : (w / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    rw [h1, abs_div, hwT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have him1 : |((w + 1) / 2).im| = T / 2 := by
    have h1 : ((w + 1) / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.one_im, add_zero]
    rw [h1, abs_div, hwT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases χ.even_or_odd with hχe | hχo
  · have hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
      intro m
      apply ne_neg_nat_of_im_ne_zero
      have h1 : (w / 2).im = w.im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      rw [h1]
      exact div_ne_zero hwim (by norm_num)
    rw [gammaFactor_logDeriv_eq_of_even_of_ne hχe hne]
    have hψw : ‖Complex.digamma (w / 2)‖ ≤ (Cq + 2 * Real.pi) * L :=
      hψ (w / 2) (by rw [him2]; linarith) (by linarith [hnorm_w2]) (by linarith [hnorm_1w2])
    calc ‖-(Real.log Real.pi) / 2 + Complex.digamma (w / 2) / 2‖
        ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (w / 2) / 2‖ :=
          norm_add_le _ _
      _ = Real.log Real.pi / 2 + ‖Complex.digamma (w / 2)‖ / 2 := by
          congr 1
          · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hlogpi_pos, h2n]
          · rw [norm_div, h2n]
      _ ≤ L / 2 + (Cq + 2 * Real.pi) * L / 2 := by
          apply add_le_add _ _
          · linarith [hlogpi]
          · linarith [hψw]
      _ = ((1 + Cq + 2 * Real.pi) / 2) * L := by ring
  · have hne : ∀ m : ℕ, (w + 1) / 2 ≠ -(m : ℂ) := by
      intro m
      apply ne_neg_nat_of_im_ne_zero
      have h1 : ((w + 1) / 2).im = w.im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
        simp only [Complex.add_im, Complex.one_im, add_zero]
      rw [h1]
      exact div_ne_zero hwim (by norm_num)
    rw [gammaFactor_logDeriv_eq_of_odd_of_ne hχo hne]
    have hψw : ‖Complex.digamma ((w + 1) / 2)‖ ≤ (Cq + 2 * Real.pi) * L :=
      hψ ((w + 1) / 2) (by rw [him1]; linarith) (by linarith [hnorm_w1]) (by linarith [hnorm_1w1])
    calc ‖-(Real.log Real.pi) / 2 + Complex.digamma ((w + 1) / 2) / 2‖
        ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma ((w + 1) / 2) / 2‖ :=
          norm_add_le _ _
      _ = Real.log Real.pi / 2 + ‖Complex.digamma ((w + 1) / 2)‖ / 2 := by
          congr 1
          · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hlogpi_pos, h2n]
          · rw [norm_div, h2n]
      _ ≤ L / 2 + (Cq + 2 * Real.pi) * L / 2 := by
          apply add_le_add _ _
          · linarith [hlogpi]
          · linarith [hψw]
      _ = ((1 + Cq + 2 * Real.pi) / 2) * L := by ring

#print axioms gammaFactor_logDeriv_bound_gap

/-- The functional-equation transfer at a good height (Stage 9): for
`u` with `-(T+1/2) ≤ Re u ≤ 0` and `|Im u| = T ≥ 1`, `(L'/L)(u)` is
bounded by `O(log² T)` via `logDeriv_FE`: the `χ⁻¹`-side point `1-u`
has `Re (1-u) ∈ [1, T+3/2]`, so `(L'/L)_{χ⁻¹}(1-u)` is bounded either
by the Dirichlet-series bound (`Re ≥ 3/2`) or by Lemma 7
(`Re ≤ 3/2`, using primitivity and the gap for `χ⁻¹`); the gamma
terms are Lemma 8, and `log N ≤ L ≤ L²`. The constant is uniform in
`T` and `u` (it depends only on `K` and the convexity data), so the
`∃` comes before the `∀ T` and `∀ u`, as the final theorem needs. -/
lemma logDeriv_gap_left_half_plane {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C9 : ℝ, 0 ≤ C9 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {u : ℂ}, -(T + 1 / 2) ≤ u.re → u.re ≤ 0 → |u.im| = T →
        ‖deriv (DirichletCharacter.LFunction χ) u
          / DirichletCharacter.LFunction χ u‖
          ≤ C9 * (Real.log ((N : ℝ) * (T + 2))) ^ 2 := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ1 (Subsingleton.elim χ 1)
  have hχinv1 : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  have hχinv : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact (DirichletCharacter.isPrimitive_def _).mp hχ
  set C3 : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ)
    / (n : ℝ) ^ ((3 : ℝ) / 2) with hC3def
  have hC30 : 0 ≤ C3 := by
    rw [hC3def]
    apply tsum_nonneg
    intro n
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  obtain ⟨C', A', hC', hA', hbound'⟩ := LFunctionConvexityBound_of_ne_one hχinv1
  obtain ⟨C7u, hC7u0, hC7u⟩ :=
    logDeriv_gap_small_disc hχinv hχinv1 hC' hA' hbound' hK
  obtain ⟨Kg, hKg0, hG⟩ := gammaFactor_logDeriv_bound_gap (χ := χ) hN2
  refine ⟨(C3 + C7u) + 1 + 2 * Kg, by linarith [hC30, hC7u0, hKg0], ?_⟩
  intro T hT hgap u hu1 hu2 huT
  set L : ℝ := Real.log ((N : ℝ) * (T + 2)) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hLdef]
    have h := one_le_log_N_add_two (t := T) hN2
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ T by linarith)] at h
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2 : L ≤ L ^ 2 := by
    calc L = L * 1 := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
      _ = L ^ 2 := by ring
  have hL2ge : (1 : ℝ) ≤ L ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L * L := mul_le_mul hL1 hL1 (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have hlogN : Real.log (N : ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by positivity)
    apply le_mul_of_one_le_right (by positivity)
    linarith
  have hgap_inv := gap_inv_of_gap hχ hgap
  have hv_re : (1 - u).re = 1 - u.re := by simp
  have hv_im : (1 - u).im = -u.im := by simp
  have hvT : |(1 - u).im| = T := by rw [hv_im, abs_neg, huT]
  have huim : u.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at huT
    linarith
  have hu0 : u ≠ 0 := by
    intro h
    have him : u.im = 0 := by rw [h]; simp
    exact huim him
  have hv0 : (1 - u) ≠ 0 := by
    intro h
    have hre : (1 - u).re = 0 := by rw [h]; simp
    rw [hv_re] at hre
    linarith
  have hLu : DirichletCharacter.LFunction χ u ≠ 0 :=
    LFunction_ne_zero_of_left_half_plane hχ hχ1 (by linarith) huim
  have hLv : DirichletCharacter.LFunction χ⁻¹ (1 - u) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1)
      (by rw [hv_re]; linarith)
  have hγu : DirichletCharacter.gammaFactor χ u ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero huim
  have hγv : DirichletCharacter.gammaFactor χ⁻¹ (1 - u) ≠ 0 := by
    rw [gammaFactor_inv]
    exact gammaFactor_ne_zero_of_pos_re (by rw [hv_re]; linarith)
  have hγdiffu : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) u :=
    differentiableAt_gammaFactor_of_ne
      (fun m => ne_neg_nat_of_im_ne_zero (by
        have h1 : (u / 2).im = u.im / 2 := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
        rw [h1]
        exact div_ne_zero huim (by norm_num)) m)
      (fun m => ne_neg_nat_of_im_ne_zero (by
        have h1 : ((u + 1) / 2).im = u.im / 2 := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
          simp only [Complex.add_im, Complex.one_im, add_zero]
        rw [h1]
        exact div_ne_zero huim (by norm_num)) m)
  have hγdiffv : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ⁻¹) (1 - u) := by
    rw [gammaFactor_inv]
    exact differentiableAt_gammaFactor_of_ne
      (fun m => ne_neg_nat_of_pos_re (by
        have h1 : ((1 - u) / 2).re = (1 - u).re / 2 := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
        rw [h1, hv_re]; linarith) m)
      (fun m => ne_neg_nat_of_pos_re (by
        have h1 : (((1 - u) + 1) / 2).re = ((1 - u).re + 1) / 2 := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
          simp only [Complex.add_re, Complex.one_re]
        rw [h1, hv_re]; linarith) m)
  have hFE := logDeriv_FE hχ hχ1 hLu hLv hγu hγv hu0 hv0 hγdiffu hγdiffv
  -- The `χ⁻¹`-side bound at `1-u`, uniform in `u`.
  have hBv : ‖deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
        / DirichletCharacter.LFunction χ⁻¹ (1 - u)‖
      ≤ (C3 + C7u) * L ^ 2 := by
    by_cases hv32 : (3 : ℝ) / 2 ≤ (1 - u).re
    · have h := logDeriv_bound_of_three_halves_le_re (χ := χ⁻¹) hχinv1 hv32
      calc ‖deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
              / DirichletCharacter.LFunction χ⁻¹ (1 - u)‖ ≤ C3 := h
        _ ≤ C3 * L ^ 2 := by
            calc C3 = C3 * 1 := by ring
              _ ≤ C3 * L ^ 2 := mul_le_mul_of_nonneg_left hL2ge hC30
        _ ≤ (C3 + C7u) * L ^ 2 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC7u0) (sq_nonneg L)
    · push Not at hv32
      have h7 := hC7u hT hgap_inv (s := 1 - u) (t := (1 - u).im)
        (by rw [hv_re]; linarith) (by rw [hv_re]; linarith) rfl hvT
      calc ‖deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
              / DirichletCharacter.LFunction χ⁻¹ (1 - u)‖ ≤ C7u * L ^ 2 := h7
        _ ≤ (C3 + C7u) * L ^ 2 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC30) (sq_nonneg L)
  have hGu : ‖deriv (DirichletCharacter.gammaFactor χ) u
        / DirichletCharacter.gammaFactor χ u‖ ≤ Kg * L :=
    hG hT (w := u) huT hu1 (by linarith)
  have hGvχ : ‖deriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)
        / DirichletCharacter.gammaFactor χ⁻¹ (1 - u)‖ ≤ Kg * L := by
    rw [gammaFactor_inv]
    exact hG hT (w := 1 - u) hvT (by rw [hv_re]; linarith) (by rw [hv_re]; linarith)
  have hlogNnorm : ‖(↑(Real.log (N : ℝ)) : ℂ)‖ ≤ L := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
          : (1 : ℝ) ≤ (N : ℝ)))]
    exact hlogN
  have hnorm : ‖deriv (DirichletCharacter.LFunction χ) u
        / DirichletCharacter.LFunction χ u‖
      ≤ (C3 + C7u) * L ^ 2 + L + 2 * Kg * L := by
    rw [hFE]
    calc ‖-(deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
            / DirichletCharacter.LFunction χ⁻¹ (1 - u))
          - ↑(Real.log (N : ℝ))
          - deriv (DirichletCharacter.gammaFactor χ) u
            / DirichletCharacter.gammaFactor χ u
          - deriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)
            / DirichletCharacter.gammaFactor χ⁻¹ (1 - u)‖
        ≤ ‖deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
            / DirichletCharacter.LFunction χ⁻¹ (1 - u)‖
          + ‖(↑(Real.log (N : ℝ)) : ℂ)‖
          + ‖deriv (DirichletCharacter.gammaFactor χ) u
            / DirichletCharacter.gammaFactor χ u‖
          + ‖deriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)
            / DirichletCharacter.gammaFactor χ⁻¹ (1 - u)‖ := by
          have e1 := norm_sub_le
            (-(deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
                / DirichletCharacter.LFunction χ⁻¹ (1 - u))
              - ↑(Real.log (N : ℝ))
              - deriv (DirichletCharacter.gammaFactor χ) u
                / DirichletCharacter.gammaFactor χ u)
            (deriv (DirichletCharacter.gammaFactor χ⁻¹) (1 - u)
              / DirichletCharacter.gammaFactor χ⁻¹ (1 - u))
          have e2 := norm_sub_le
            (-(deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
                / DirichletCharacter.LFunction χ⁻¹ (1 - u))
              - ↑(Real.log (N : ℝ)))
            (deriv (DirichletCharacter.gammaFactor χ) u
              / DirichletCharacter.gammaFactor χ u)
          have e3 := norm_sub_le
            (-(deriv (DirichletCharacter.LFunction χ⁻¹) (1 - u)
                / DirichletCharacter.LFunction χ⁻¹ (1 - u)))
            (↑(Real.log (N : ℝ)) : ℂ)
          rw [norm_neg] at e3
          linarith [e1, e2, e3]
      _ ≤ (C3 + C7u) * L ^ 2 + L + Kg * L + Kg * L := by
          exact add_le_add (add_le_add (add_le_add hBv hlogNnorm) hGu) hGvχ
      _ = (C3 + C7u) * L ^ 2 + L + 2 * Kg * L := by ring
  calc ‖deriv (DirichletCharacter.LFunction χ) u
          / DirichletCharacter.LFunction χ u‖
      ≤ (C3 + C7u) * L ^ 2 + L + 2 * Kg * L := hnorm
    _ ≤ ((C3 + C7u) + 1 + 2 * Kg) * L ^ 2 := by
        have h2 : Kg * L ≤ Kg * L ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 hKg0
        have h3 : (2 : ℝ) * Kg * L ≤ 2 * Kg * L ^ 2 := by
          calc (2 : ℝ) * Kg * L = 2 * (Kg * L) := by ring
            _ ≤ 2 * (Kg * L ^ 2) := by
                apply mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = 2 * Kg * L ^ 2 := by ring
        have hexp : ((C3 + C7u) + 1 + 2 * Kg) * L ^ 2
            = (C3 + C7u) * L ^ 2 + L ^ 2 + 2 * Kg * L ^ 2 := by ring
        rw [hexp]
        linarith [hL2, h3]

#print axioms logDeriv_gap_left_half_plane

/-- The main theorem (GOODHEIGHT): the good-height bound for primitive
`χ ≠ 1`, unconditionally. For `σ ∈ [0, 2]` this is Lemma 7
(`logDeriv_gap_small_disc`); for `σ ∈ [-(T+1/2), 0]` it is Lemma 9
(the FE transfer `logDeriv_gap_left_half_plane`). The two uniform
constants (independent of `T` and `σ`) are combined by `max`. -/
theorem logDerivBoundAtGoodHeight_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : DirichletCharacter.IsPrimitive χ) (hχ1 : χ ≠ 1) :
    logDerivBoundAtGoodHeight χ := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ1 (Subsingleton.elim χ 1)
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ1
  intro K hK
  obtain ⟨C7u, hC7u0, hC7u⟩ := logDeriv_gap_small_disc hχ hχ1 hC hA hbound hK
  obtain ⟨C9u, hC9u0, hC9u⟩ := logDeriv_gap_left_half_plane hχ hχ1 hK
  refine ⟨max C7u C9u, le_max_of_le_left hC7u0, ?_⟩
  intro T hT hgap σ hσ1 hσ2
  have hrep : ∀ σ : ℝ, (σ + T * Complex.I).re = σ := fun σ => by simp
  have hrem : ∀ σ : ℝ, (σ - T * Complex.I).re = σ := fun σ => by simp
  have himp : ∀ σ : ℝ, (σ + T * Complex.I).im = T := fun σ => by simp
  have himm : ∀ σ : ℝ, (σ - T * Complex.I).im = -T := fun σ => by simp
  by_cases hσ0 : (0 : ℝ) ≤ σ
  · have h7p := hC7u hT hgap (s := σ + T * Complex.I) (t := T)
      (by rw [hrep σ]; exact hσ0) (by rw [hrep σ]; exact hσ2) (himp σ)
      (abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
    have h7m := hC7u hT hgap (s := σ - T * Complex.I) (t := -T)
      (by rw [hrem σ]; exact hσ0) (by rw [hrem σ]; exact hσ2) (himm σ)
      (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
    constructor
    · exact le_trans h7p
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact le_trans h7m
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hσ0
    have hσ0' : σ ≤ 0 := le_of_lt hσ0
    have h9p := hC9u hT hgap (u := σ + T * Complex.I)
      (by rw [hrep σ]; exact hσ1) (by rw [hrep σ]; exact hσ0')
      (by rw [himp σ]; exact abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
    have h9m := hC9u hT hgap (u := σ - T * Complex.I)
      (by rw [hrem σ]; exact hσ1) (by rw [hrem σ]; exact hσ0')
      (by rw [himm σ, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
    constructor
    · exact le_trans h9p
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact le_trans h9m
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms logDerivBoundAtGoodHeight_of_primitive

end ExplicitFormulaCore
