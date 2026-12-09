import ExplicitFormulaCore.LeftHalfPlane

open scoped Topology

/-!
# Horizontal log-derivative bound — the single remaining analytic input (3CORE-2, HOR burner)

Target: `logDerivHorizontalBound χ` (stated as a `Prop` def in
`ExplicitFormulaCore/LeftHalfPlane.lean`): a sequence `Tₙ → ∞`,
`Tₙ ≥ n`, avoiding every zero ordinate, with
`‖(L′/L)(σ ± iTₙ)‖ ≤ C·(log (N·(Tₙ+2)))²` for `-(n+1/2) ≤ σ ≤ 2`.

Status (Dec 9, 2026): see `research/E-TRACE-HOR.md`.

* **PROVED here:** the *quantitative* zero-avoiding sequence
  (`quantitativeZeroAvoidingSequence`): `Tₙ ∈ [n+1, n+2]` with
  `|Tₙ - |Im ρ|| ≥ 1 / ((K+1)·log (N·(Tₙ+2)))` for every zero `ρ`,
  for χ ≠ 1. Route: the sharp interval zero count (Jensen on the disc
  of radius `5/2` about `2+it`, which swallows every zero with
  `|Im ρ - t| ≤ 3/2`) gives `O(log (N(|t|+2)))` ordinates in
  `[n, n+3]`; a discrete pigeonhole on `K+2` grid points in
  `[n+1, n+2]` then leaves a point at distance `≥ 1/(4(K+1))` from
  every ordinate. Mere `≠` (as in `zeroAvoidingSequence`) does not
  suffice for the bound; this quantitative gap is exactly what the
  Poisson–Jensen zero sum needs (`1/|s-ρ| ≤ 1/δ` per term, `O(log T)`
  terms, total `O(log² T)`).
* **REDUCTION (proved here, conditional on one exact analytic input):**
  `logDerivHorizontalBound_of_goodHeightBound` derives
  `logDerivHorizontalBound χ` for χ ≠ 1 from
  `logDerivBoundAtGoodHeight χ` — the differentiated Poisson–Jensen
  estimate at a fixed good height (small disc, radius `1/2`, centred
  at `σ ± iT` for `σ ∈ [0, 2]`, plus the functional-equation transfer
  to `1 - s` and the digamma-reflection gamma bound for
  `σ ∈ [-(T+1/2), 0]`). That def is the only remaining analytic input;
  its proof is a follow-up burner (see the trace §4 for the full
  route, including why the crude `∫|log|L‖` bound needs the
  kernel-zero-mean trick on the left half-plane).
* **NOT proved here:** `logDerivBoundAtGoodHeight` itself (stated as a
  `Prop` def, no sorry), and the χ = 1 (zeta) analogue of the gap
  sequence (same pigeonhole, with a radius-`5/2` variant of
  `zetaPoleRemoved_interval_zero_count` — see trace §5).

No `sorry`/`admit`/`axiom` in this file. GRH enters nowhere: the gap
sequence and the reduction are unconditional; the missing def is
stated unconditionally too (its proof will be unconditional — the
ordinate gap controls `|s - ρ|` from below via `|Im(s - ρ)|`, with no
need for GRH zero location).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- Jensen disc zero count, radius-`5/2` variant of
`divisor_sum_le_of_sup_bound` (same proof, `r = 5/2`, `R = 3`): the
disc of radius `5/2` about `2+it` contains every zero with
`|Im ρ - t| ≤ 3/2` (since `(2 - Re ρ)² ≤ 4` for `Re ρ ∈ (0, 1)`), so
this is the count the quantitative pigeonhole needs. -/
theorem divisor_sum_le_of_sup_bound_five_halves {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {t M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (2 + t * Complex.I) 3,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M) :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (6 / 5) := by
  have hLne : DirichletCharacter.LFunction χ (2 + t * Complex.I) ≠ 0 := by
    have h := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    intro h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) |(3 : ℝ)|) := by
    rw [show |(3 : ℝ)| = 3 by norm_num]
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hbound' : ∀ z ∈ Metric.sphere (2 + t * Complex.I) |(3 : ℝ)|,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [show |(3 : ℝ)| = 3 by norm_num] at hz
    exact hbound z hz
  have h := AnalyticOnNhd.sum_divisor_le (c := 2 + t * Complex.I) (r := 5 / 2) (R := 3)
    (f := DirichletCharacter.LFunction χ) (by norm_num) (by norm_num) hM hA hLne hbound'
  have h54 : (3 : ℝ) / (5 / 2) = 6 / 5 := by norm_num
  rw [h54, show |(5 / 2 : ℝ)| = 5 / 2 by norm_num] at h
  have hlog : Real.log (M / ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖)
      ≤ Real.log (4 * M) := by
    apply Real.log_le_log (by positivity)
    have hge := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    have hpos : (0 : ℝ) < ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ :=
      norm_pos_iff.mpr hLne
    rw [div_le_iff₀ hpos]
    have h1 : (1 : ℝ) / 4 * (4 * M)
        ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have h2 : (1 : ℝ) / 4 * (4 * M) = M := by ring
    rw [h2] at h1
    calc M ≤ ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ * (4 * M) := h1
      _ = 4 * M * ‖DirichletCharacter.LFunction χ (2 + t * Complex.I)‖ := by ring
  refine le_trans h ?_
  exact div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))

/-- Every nontrivial zero contributes at least `1` to the divisor of
`LFunction χ` on the radius-`5/2` disc: at a zero the analytic order
is a positive finite natural number. Finiteness uses the identity
principle on all of `ℂ` (order `⊤` would make `L` vanish everywhere,
contradicting `|L(2+it)| ≥ 1/4`). Adapted from
`divisor_ge_one_of_mem_zerosUpToN` (which is for the completed
function). -/
theorem divisor_ge_one_of_mem_LZeros {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t : ℝ} (ρ : ℂ) (hρ : ρ ∈ LZeros χ)
    (hρball : ρ ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2)) :
    1 ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) ρ := by
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hzero : DirichletCharacter.LFunction χ ρ = 0 := hρ.1
  have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    ((hA ρ hρball).analyticOrderAt_ne_zero).mpr hzero
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, DirichletCharacter.LFunction χ z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hAuniv : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Set.univ : Set ℂ) := by
      intro x _
      exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
    have hEq : Set.EqOn (DirichletCharacter.LFunction χ) 0 (Set.univ : Set ℂ) :=
      hAuniv.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ ρ) hfreq
    have h2 := hEq (x := (2 : ℂ) + (t : ℂ) * Complex.I) (Set.mem_univ _)
    simp only [Pi.zero_apply] at h2
    have hge := LFunction_norm_ge_quarter_of_re_eq_two χ (t := t)
    rw [h2, norm_zero] at hge
    norm_num at hge
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne hn.symm
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hρball, ← hn]
  simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- The sharp interval zero count at radius `5/2`: the
multiplicity-weighted number of zeros in the disc of radius `5/2`
about `2+it` is `O(log (N(|t|+2)))`. Same proof as
`interval_zero_count_two_explicit` (sup bound from convexity on
`Re ≤ 2` and the Dirichlet-series bound on `Re > 2`), with the
radius-`5/2` Jensen count above. -/
theorem interval_zero_count_five_halves {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    {t : ℝ} :
    ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlogN : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := one_le_log_N_add_two hN2
  set X : ℝ := (N : ℝ) * (|t| + 5) with hXdef
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    calc (1 : ℝ) ≤ 2 * 5 := by norm_num
      _ ≤ (N : ℝ) * (|t| + 5) :=
          mul_le_mul (by exact_mod_cast hN2) (by linarith [abs_nonneg t])
            (by norm_num) (by positivity)
  have hXrpow : (1 : ℝ) ≤ X ^ A := Real.one_le_rpow hX1 hA
  set M : ℝ := max 2 (C * X ^ A) with hMdef
  have hM : (1 : ℝ) ≤ M := by
    rw [hMdef]
    exact le_trans (by norm_num) (le_max_left _ _)
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) 3,
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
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
    by_cases hz2 : z.re ≤ 2
    · have hb := hbound z hre1 hz2
      have hmono : (N : ℝ) * (|z.im| + 2) ≤ X := by
        rw [hXdef]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [him2, abs_nonneg t]
      have hrpow : ((N : ℝ) * (|z.im| + 2)) ^ A ≤ X ^ A :=
        Real.rpow_le_rpow (by positivity) hmono hA
      calc ‖DirichletCharacter.LFunction χ z‖
          ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A := hb
        _ ≤ C * X ^ A := mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ M := by rw [hMdef]; exact le_max_right _ _
    · push Not at hz2
      have hb := LFunction_norm_le_of_two_le_re χ (by linarith : (2 : ℝ) ≤ z.re)
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ Real.pi ^ 2 / 6 := hb
        _ ≤ 2 := by
            have hpi : Real.pi ^ 2 ≤ 12 := by
              have h := Real.pi_lt_d2
              have hpos := Real.pi_pos
              nlinarith [h, hpos]
            linarith
        _ ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hcount := divisor_sum_le_of_sup_bound_five_halves hχ hM hsup
  have h4M : (4 : ℝ) * M ≤ 4 * (2 + C) * X ^ A := by
    rw [hMdef]
    have h1 : (2 : ℝ) ≤ (2 + C) * X ^ A := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * X ^ A :=
            mul_le_mul_of_nonneg_left hXrpow (by norm_num)
        _ ≤ (2 + C) * X ^ A :=
            mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h2 : C * X ^ A ≤ (2 + C) * X ^ A :=
      mul_le_mul_of_nonneg_right (by linarith [hC]) (by positivity)
    have h3 := max_le h1 h2
    calc (4 : ℝ) * max 2 (C * X ^ A) ≤ 4 * ((2 + C) * X ^ A) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 * (2 + C) * X ^ A := by ring
  have hlog4M : Real.log (4 * M) ≤ Real.log (4 * (2 + C) * X ^ A) :=
    Real.log_le_log (by positivity) h4M
  have hlogX : Real.log X ≤ Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) := by
    have hle : X ≤ (5 / 2) * ((N : ℝ) * (|t| + 2)) := by
      rw [hXdef]
      have h1 : (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 := abs_nonneg t
        linarith
      calc (N : ℝ) * (|t| + 5) ≤ (N : ℝ) * ((5 / 2) * (|t| + 2)) := h1
        _ = (5 / 2) * ((N : ℝ) * (|t| + 2)) := by ring
    calc Real.log X ≤ Real.log ((5 / 2) * ((N : ℝ) * (|t| + 2))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)) :=
          Real.log_mul (by norm_num) (by positivity)
  have hlog4M2 : Real.log (4 * (2 + C) * X ^ A)
      = Real.log (4 * (2 + C)) + A * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  calc ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
      ≤ Real.log (4 * M) / Real.log (6 / 5) := hcount
    _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
          * Real.log ((N : ℝ) * (|t| + 2)) / Real.log (6 / 5) := by
        apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
        calc Real.log (4 * M) ≤ Real.log (4 * (2 + C)) + A * Real.log X := by
              rw [← hlog4M2]; exact hlog4M
          _ ≤ Real.log (4 * (2 + C))
                + A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogX hA)
          _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                * Real.log ((N : ℝ) * (|t| + 2)) := by
              have hc1 : Real.log (4 * (2 + C))
                  ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) := by
                have h0 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
                  apply Real.log_nonneg
                  have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
                  linarith
                calc Real.log (4 * (2 + C)) = Real.log (4 * (2 + C)) * 1 := by ring
                  _ ≤ Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN h0
              have hc2 : A * Real.log (5 / 2)
                  ≤ A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2)) := by
                calc A * Real.log (5 / 2) = (A * Real.log (5 / 2)) * 1 := by ring
                  _ ≤ (A * Real.log (5 / 2)) * Real.log ((N : ℝ) * (|t| + 2)) :=
                      mul_le_mul_of_nonneg_left hlogN
                        (mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2)))
              have hc3 : A * (Real.log (5 / 2) + Real.log ((N : ℝ) * (|t| + 2)))
                  = A * Real.log (5 / 2)
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hc3]
              have hexp : (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
                    * Real.log ((N : ℝ) * (|t| + 2))
                  = Real.log (4 * (2 + C)) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log (5 / 2) * Real.log ((N : ℝ) * (|t| + 2))
                    + A * Real.log ((N : ℝ) * (|t| + 2)) := by ring
              rw [hexp]
              linarith [hc1, hc2]
    _ = ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
        rw [div_mul_eq_mul_div]

/-- Discrete pigeonhole: among the `K+2` grid points
`(n+1) + j/(K+1)`, `j = 0, …, K+1`, in `[n+1, n+2]`, one is at
distance at least `1/(4(K+1))` from every point of a finset `S` with
`card S ≤ K` — each `s ∈ S` forbids at most one grid point (two grid
points are `1/(K+1)` apart, `> 2δ`), so at most `K` of the `K+2`
points are forbidden. -/
lemma exists_grid_point_avoiding_finset {K : ℕ} {S : Finset ℝ} (hS : S.card ≤ K)
    (n : ℕ) :
    ∃ T : ℝ, (n : ℝ) + 1 ≤ T ∧ T ≤ (n : ℝ) + 2 ∧
      ∀ s ∈ S, (1 : ℝ) / (4 * ((K : ℝ) + 1)) ≤ |T - s| := by
  classical
  set δ : ℝ := (1 : ℝ) / (4 * ((K : ℝ) + 1)) with hδdef
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK1ne : ((K : ℝ) + 1) ≠ 0 := ne_of_gt hK1
  have hδpos : (0 : ℝ) < δ := by rw [hδdef]; positivity
  set g : ℕ → ℝ := fun j => (n : ℝ) + 1 + (j : ℝ) / ((K : ℝ) + 1) with hgdef
  set G : Finset ℝ := (Finset.range (K + 2)).image g with hGdef
  have hGinj : Set.InjOn g (Finset.range (K + 2) : Set ℕ) := by
    intro a _ b _ hab
    have hdiv : (a : ℝ) / ((K : ℝ) + 1) = (b : ℝ) / ((K : ℝ) + 1) := by
      have hab' := hab
      simp only [hgdef] at hab'
      linarith [hab']
    have hcast : (a : ℝ) = (b : ℝ) := by
      have h := hdiv
      rw [div_eq_div_iff hK1ne hK1ne] at h
      exact mul_right_cancel₀ hK1ne h
    exact_mod_cast hcast
  have hGcard : G.card = K + 2 := by
    rw [hGdef, Finset.card_image_of_injOn hGinj, Finset.card_range]
  have hgmem : ∀ j ∈ Finset.range (K + 2), (n : ℝ) + 1 ≤ g j ∧ g j ≤ (n : ℝ) + 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjle : (j : ℝ) ≤ (K : ℝ) + 1 := by
      have : j ≤ K + 1 := by omega
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (j : ℝ) / ((K : ℝ) + 1) := div_nonneg (Nat.cast_nonneg j) hK1.le
    have h1 : (j : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hK1]
      exact hjle
    simp only [hgdef]
    constructor <;> linarith [h0, h1]
  by_contra hcon
  push Not at hcon
  -- Every grid point is within `δ` of some `s ∈ S`.
  have hchoice : ∀ j ∈ Finset.range (K + 2), ∃ s ∈ S, |g j - s| < δ := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := hgmem j hj
    exact hcon (g j) hlo hhi
  -- Unconditional version (junk value off the grid) so `choose` gives
  -- a plain function `ℕ → ℝ`.
  have hchoice' : ∀ j : ℕ, ∃ s : ℝ,
      j ∈ Finset.range (K + 2) → s ∈ S ∧ |g j - s| < δ := by
    intro j
    by_cases hj : j ∈ Finset.range (K + 2)
    · obtain ⟨s, hs, hlt⟩ := hchoice j hj
      exact ⟨s, fun _ => ⟨hs, hlt⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose φ hφ using hchoice'
  -- `φ` is injective on the grid: two grid points sharing an `s`
  -- would be `< 2δ` apart, but distinct grid points are `≥ 1/(K+1)` apart.
  have hinj : Set.InjOn φ (Finset.range (K + 2) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    by_contra hne
    have hgap : |g a - g b| < 2 * δ := by
      have e : (g a - φ a) + (φ b - g b) = g a - g b := by rw [hab]; ring
      have hgb : |φ b - g b| < δ := by rw [abs_sub_comm]; exact (hφ b hb).2
      calc |g a - g b| = |(g a - φ a) + (φ b - g b)| := by rw [e]
        _ ≤ |g a - φ a| + |φ b - g b| := abs_add_le _ _
        _ < δ + δ := add_lt_add (hφ a ha).2 hgb
        _ = 2 * δ := by ring
    have hdist : (1 : ℝ) / ((K : ℝ) + 1) ≤ |g a - g b| := by
      have e : g a - g b = ((a : ℝ) - (b : ℝ)) / ((K : ℝ) + 1) := by
        simp only [hgdef]; ring
      have h1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have hneZ : ((a : ℤ) - (b : ℤ)) ≠ 0 := by
          have hne' : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hne
          exact sub_ne_zero.mpr hne'
        have hI : (1 : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := Int.one_le_abs hneZ
        have hcast : ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
          simp
        have hI' : ((1 : ℤ) : ℝ) ≤ ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hI
        rw [hcast] at hI'
        exact_mod_cast hI'
      rw [e, abs_div, abs_of_pos hK1]
      exact div_le_div_of_nonneg_right h1 hK1.le
    have hhalf : (1 : ℝ) / (2 * ((K : ℝ) + 1)) < 1 / ((K : ℝ) + 1) :=
      div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) hK1 (by linarith [hK1])
    have h2δ : (2 : ℝ) * δ = 1 / (2 * ((K : ℝ) + 1)) := by
      rw [hδdef, mul_one_div, div_eq_div_iff
        (ne_of_gt (by positivity : (0 : ℝ) < 4 * ((K : ℝ) + 1)))
        (ne_of_gt (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1)))]
      ring
    linarith [hgap, hdist, hhalf, h2δ]
  have hcard := Finset.card_le_card_of_injOn φ (fun j hj => (hφ j hj).1) hinj
  rw [Finset.card_range] at hcard
  omega

/-- A zero whose ordinate is within `3/2` of `t` lies in the disc of
radius `5/2` about `2+it` (its real part is in `(0, 1)`). -/
lemma mem_closedBall_two_of_mem_LZeros {χ : DirichletCharacter ℂ N} {t : ℝ}
    (ρ : ℂ) (hρ : ρ ∈ LZeros χ) (him : |ρ.im - t| ≤ 3 / 2) :
    ρ ∈ Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : (ρ - (2 + (t : ℂ) * Complex.I)).re = ρ.re - 2 := by simp
  have him' : (ρ - (2 + (t : ℂ) * Complex.I)).im = ρ.im - t := by simp
  have hsq : ‖ρ - (2 + (t : ℂ) * Complex.I)‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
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

/-- A finset of zeros, all of whose ordinates are within `3/2` of `t`,
has card at most the divisor finsum on the radius-`5/2` disc (same
pattern as `zeroCountN_le_divisor_finsum`). -/
lemma window_card_le_divisor_finsum {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t : ℝ} (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, ρ ∈ LZeros χ ∧ |ρ.im - t| ≤ 3 / 2) :
    (F.card : ℝ) ≤
      ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
  classical
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hfin : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2))).support.Finite :=
    (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2))).finiteSupport
      (isCompact_closedBall _ _)
  have hsub : F ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have hρball := mem_closedBall_two_of_mem_LZeros ρ (hF ρ hρ).1 (hF ρ hρ).2
    exact ne_of_gt (divisor_ge_one_of_mem_LZeros hχ ρ (hF ρ hρ).1 hρball)
  calc (F.card : ℝ) = ∑ _ρ ∈ F, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ ρ ∈ F, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) ρ : ℤ) : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hρball := mem_closedBall_two_of_mem_LZeros ρ (hF ρ hρ).1 (hF ρ hρ).2
        exact_mod_cast divisor_ge_one_of_mem_LZeros hχ ρ (hF ρ hρ).1 hρball
    _ ≤ ∑ ρ ∈ hfin.toFinset, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) ρ : ℤ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro ρ hρt _
        exact_mod_cast divisor_nonneg_of_analyticOnNhd hA
          ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2))).supportWithinDomain
            ((Set.Finite.mem_toFinset hfin).mp hρt))
    _ = ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
        rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
        intro x hx
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        rw [Function.mem_support] at hx
        exact Int.cast_ne_zero.mp hx

/-- Cast of the divisor finsum: the inner-cast finsum equals the cast
of the integer finsum (used to match `interval_zero_count_five_halves`,
whose count is stated with the outer cast). -/
lemma finsum_divisor_intCast {χ : DirichletCharacter ℂ N} {t : ℝ} :
    (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u : ℤ) : ℝ))
      = ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
  have hfin : Function.HasFiniteSupport (fun u => MeromorphicOn.divisor
      (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u) :=
    (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2))).finiteSupport
      (isCompact_closedBall _ _)
  simpa using (AddMonoidHom.map_finsum (Int.castRingHom ℝ).toAddMonoidHom hfin).symm

/-- The number of distinct zero ordinates in `[n, n+3]` is
`O(log (N(n+7/2)))`: each ordinate is hit by a zero with
`Im ρ ∈ [n, n+3]` (counted in the `+t` disc) or `Im ρ ∈ [-(n+3), -n]`
(counted in the `-t` disc), `t = n+3/2`. -/
theorem ordinate_window_card_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ C * ((N : ℝ) * (|z.im| + 2)) ^ A)
    (n : ℕ) :
    ((((zerosUpToN χ hχ ((n : ℝ) + 3)).filter
        (fun ρ => (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 3)).image
        (fun ρ => |ρ.im|)).card : ℝ)
      ≤ 2 * ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5))
          * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by
  set Kint : ℝ := (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (6 / 5)
    with hKintdef
  set F : Finset ℂ := (zerosUpToN χ hχ ((n : ℝ) + 3)).filter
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
      (∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall (2 + (t : ℂ) * Complex.I) (5 / 2)) u : ℤ) : ℝ))
        ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by
    intro t ht
    have h := interval_zero_count_five_halves hχ hC hA hbound (t := t)
    rw [← finsum_divisor_intCast] at h
    rw [← hKintdef] at h
    rw [ht] at h
    have h2 : (n : ℝ) + 3 / 2 + 2 = (n : ℝ) + 7 / 2 := by ring
    rw [h2] at h
    exact h
  have hpos : ∀ ρ ∈ F.filter (fun ρ => 0 ≤ ρ.im),
      ρ ∈ LZeros χ ∧ |ρ.im - ((n : ℝ) + 3 / 2)| ≤ 3 / 2 := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, hρim⟩ := hρ
    rw [hFdef, Finset.mem_filter, zerosUpToN_mem] at hρF
    obtain ⟨⟨hρL, -⟩, hρabs⟩ := hρF
    have habs : |ρ.im| = ρ.im := abs_of_nonneg hρim
    refine ⟨hρL, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hρabs.1, hρabs.2, habs]
  have hneg : ∀ ρ ∈ F.filter (fun ρ => ¬ 0 ≤ ρ.im),
      ρ ∈ LZeros χ ∧ |ρ.im - (-((n : ℝ) + 3 / 2))| ≤ 3 / 2 := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, hρim⟩ := hρ
    rw [hFdef, Finset.mem_filter, zerosUpToN_mem] at hρF
    obtain ⟨⟨hρL, -⟩, hρabs⟩ := hρF
    push Not at hρim
    have habs : |ρ.im| = -ρ.im := abs_of_neg hρim
    refine ⟨hρL, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hρabs.1, hρabs.2, habs]
  have hcardpos : ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
      ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by
    calc ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + (((n : ℝ) + 3 / 2 : ℝ) : ℂ) * Complex.I) (5 / 2))
            u : ℤ) : ℝ) := window_card_le_divisor_finsum hχ _ hpos
      _ ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) :=
          hcount ((n : ℝ) + 3 / 2) (by rw [abs_of_nonneg (by positivity)])
  have hcardneg : ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ)
      ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by
    calc ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
            (Metric.closedBall (2 + (((-((n : ℝ) + 3 / 2)) : ℝ) : ℂ) * Complex.I) (5 / 2))
            u : ℤ) : ℝ) := window_card_le_divisor_finsum hχ _ hneg
      _ ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) :=
          hcount (-((n : ℝ) + 3 / 2)) (by rw [abs_neg, abs_of_nonneg (by positivity)])
  calc (S.card : ℝ) ≤ (F.card : ℝ) := hScard
    _ = ((F.filter (fun ρ => 0 ≤ ρ.im)).card : ℝ)
          + ((F.filter (fun ρ => ¬ 0 ≤ ρ.im)).card : ℝ) := hFsplit
    _ ≤ Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2))
          + Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) :=
        add_le_add hcardpos hcardneg
    _ = 2 * Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by ring

/-- The quantitative zero-avoiding sequence for χ ≠ 1: `Tₙ ∈ [n+1, n+2]`
with `|Tₙ - |Im ρ|| ≥ 1 / ((K+1)·log (N·(Tₙ+2)))` for every zero `ρ`,
where `K` depends only on the convexity constants. The gap is
`1/(4(card S + 1))` from the pigeonhole, and `card S ≤ 2·Kint·log`
with the log at `n+7/2` converted to the log at `Tₙ+2` (factor `2`,
using `log (7/6) ≤ 1/6` and `1 ≤ log (N(Tₙ+2))`). -/
theorem quantitativeZeroAvoidingSequence {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ T n ∧ T n ≤ (n : ℝ) + 2) ∧
      ∀ n : ℕ, ∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T n + 2)))
          ≤ |T n - (|ρ.1.im|)| := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ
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
  set K : ℝ := 16 * Kint + 3 with hKdef
  have hK0 : (0 : ℝ) ≤ K := by rw [hKdef]; linarith [hKint0]
  have key : ∀ n : ℕ, ∃ T : ℝ, (n : ℝ) + 1 ≤ T ∧ T ≤ (n : ℝ) + 2 ∧
      ∀ ρ : LZeros χ,
        (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ |T - (|ρ.1.im|)| := by
    intro n
    set S : Finset ℝ := ((zerosUpToN χ hχ ((n : ℝ) + 3)).filter
        (fun ρ => (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 3)).image
        (fun ρ => |ρ.im|) with hSdef
    have hScard := ordinate_window_card_le hχ hC hA hbound n
    obtain ⟨T, hT1, hT2, hTgap⟩ :=
      exists_grid_point_avoiding_finset (S := S) (K := S.card) (le_refl _) n
    refine ⟨T, hT1, hT2, ?_⟩
    have hlogT : (1 : ℝ) ≤ Real.log ((N : ℝ) * (T + 2)) := by
      have h := one_le_log_N_add_two (t := T) hN2
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at h
    have hL2 : Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2))
        ≤ 2 * Real.log ((N : ℝ) * (T + 2)) := by
      have hle : (N : ℝ) * ((n : ℝ) + 7 / 2)
          ≤ (7 / 6) * ((N : ℝ) * (T + 2)) := by
        have hT3 : (n : ℝ) + 3 ≤ T + 2 := by linarith [hT1]
        have h7 : (n : ℝ) + 7 / 2 ≤ (7 / 6) * (T + 2) := by linarith [hT3]
        calc (N : ℝ) * ((n : ℝ) + 7 / 2)
            ≤ (N : ℝ) * ((7 / 6) * (T + 2)) :=
              mul_le_mul_of_nonneg_left h7 (by positivity)
          _ = (7 / 6) * ((N : ℝ) * (T + 2)) := by ring
      have hNTpos : (0 : ℝ) < (N : ℝ) * (T + 2) :=
        mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (by linarith [hT1])
      have hlog2 : Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2))
          ≤ Real.log ((N : ℝ) * (T + 2)) + Real.log (7 / 6) := by
        calc Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2))
            ≤ Real.log ((7 / 6) * ((N : ℝ) * (T + 2))) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log (7 / 6) + Real.log ((N : ℝ) * (T + 2)) :=
              Real.log_mul (by norm_num) hNTpos.ne'
          _ = Real.log ((N : ℝ) * (T + 2)) + Real.log (7 / 6) := by ring
      have h76 : Real.log (7 / 6) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)
        linarith [h]
      linarith [hlog2, h76, hlogT]
    intro ρ
    by_cases hmem : (n : ℝ) ≤ |ρ.1.im| ∧ |ρ.1.im| ≤ (n : ℝ) + 3
    · have hSmem : |ρ.1.im| ∈ S := by
        rw [hSdef, Finset.mem_image]
        refine ⟨ρ.1, ?_, rfl⟩
        rw [Finset.mem_filter, zerosUpToN_mem]
        exact ⟨⟨ρ.2, by linarith [hmem.2, abs_nonneg ρ.1.im]⟩, hmem⟩
      have hgap := hTgap |ρ.1.im| hSmem
      have hKnat : (S.card : ℝ)
          ≤ 2 * Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) := by
        rw [hKintdef]
        exact hScard
      have hmain : (4 : ℝ) * ((S.card : ℝ) + 1) ≤ (K + 1) * Real.log ((N : ℝ) * (T + 2)) := by
        have h1 : (2 : ℝ) * Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2))
            ≤ 2 * Kint * (2 * Real.log ((N : ℝ) * (T + 2))) :=
          mul_le_mul_of_nonneg_left hL2 (by linarith [hKint0])
        calc (4 : ℝ) * ((S.card : ℝ) + 1)
            ≤ 4 * (2 * Kint * Real.log ((N : ℝ) * ((n : ℝ) + 7 / 2)) + 1) := by
              linarith [hKnat]
          _ ≤ 4 * (2 * Kint * (2 * Real.log ((N : ℝ) * (T + 2)))
                + Real.log ((N : ℝ) * (T + 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              linarith [h1, hlogT]
          _ = (16 * Kint + 4) * Real.log ((N : ℝ) * (T + 2)) := by ring
          _ = (K + 1) * Real.log ((N : ℝ) * (T + 2)) := by rw [hKdef]; ring
      have hpos : (0 : ℝ) < 4 * ((S.card : ℝ) + 1) := by positivity
      calc (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2)))
          ≤ 1 / (4 * ((S.card : ℝ) + 1)) :=
            one_div_le_one_div_of_le hpos hmain
        _ ≤ |T - (|ρ.1.im|)| := hgap
    · have hone : (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2))) ≤ 1 := by
        have hposKT : (0 : ℝ) < (K + 1) * Real.log ((N : ℝ) * (T + 2)) :=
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

/-- The single remaining analytic input for the horizontal bound: the
log-derivative bound at one fixed good height. `K` is the gap constant
(from `quantitativeZeroAvoidingSequence`); the constant `C` may depend
on it. The hypothesis is exactly the quantitative gap the sequence
provides, and the conclusion is the horizontal estimate on
`σ ∈ [-(T+1/2), 2]` at both `σ + iT` and `σ - iT`.

What its proof needs (see trace §4): differentiated Poisson–Jensen
on the radius-`1/2` disc centred at `s = σ ± iT` for `σ ∈ [0, 2]`
(zero sum: `O(log T)` terms, each `≤ 1/δ` by the ordinate gap, total
`O(log² T)`; Poisson integral: `∫|log|L‖` is `O(log T)` by convexity
on the strip), and for `σ ∈ [-(T+1/2), 0]` the functional-equation
transfer to `1 - s` (Dirichlet-series bound for `Re ≥ 3/2`, the
`σ ∈ [0, 2]` estimate for `Re(1-s) ∈ [1, 3/2]`) plus the
digamma-reflection gamma-factor bound `O(log T)`. No GRH is needed
anywhere: the ordinate gap controls `|s - ρ|` from below through
`|Im(s - ρ)|`, with no use of zero location. -/
def logDerivBoundAtGoodHeight (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
    (∀ ρ : LZeros χ,
      (1 : ℝ) / ((K + 1) * Real.log ((N : ℝ) * (T + 2))) ≤ |T - (|ρ.1.im|)|) →
    ∀ σ : ℝ, -(T + 1 / 2) ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) (σ + T * Complex.I)
        / DirichletCharacter.LFunction χ (σ + T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ - T * Complex.I)
        / DirichletCharacter.LFunction χ (σ - T * Complex.I)‖
        ≤ C * (Real.log ((N : ℝ) * (T + 2))) ^ 2

/-- The horizontal bound, conditional on the single analytic input
`logDerivBoundAtGoodHeight`: plug the quantitative sequence into the
good-height estimate. For χ ≠ 1. -/
theorem logDerivHorizontalBound_of_goodHeightBound {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hGap : logDerivBoundAtGoodHeight χ) :
    logDerivHorizontalBound χ := by
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  obtain ⟨K, hK0, T, hTlim, hTb, hTgap⟩ := quantitativeZeroAvoidingSequence hχ
  obtain ⟨C, hC0, hCb⟩ := hGap K hK0
  refine ⟨C, hC0, T, hTlim, fun n => by have h := (hTb n).1; linarith, ?_, ?_⟩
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

#print axioms divisor_sum_le_of_sup_bound_five_halves
#print axioms divisor_ge_one_of_mem_LZeros
#print axioms interval_zero_count_five_halves
#print axioms exists_grid_point_avoiding_finset
#print axioms mem_closedBall_two_of_mem_LZeros
#print axioms window_card_le_divisor_finsum
#print axioms finsum_divisor_intCast
#print axioms ordinate_window_card_le
#print axioms quantitativeZeroAvoidingSequence
#print axioms logDerivHorizontalBound_of_goodHeightBound

end ExplicitFormulaCore
