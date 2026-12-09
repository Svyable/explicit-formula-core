import ExplicitFormulaCore.SmoothedBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Explicit-formula core — multiplicity-weighted zero sum (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (multiplicity). Status: **sum bound PROVED, residue gap
CORRECTED (see `research/E-TRACE-2MUL.md` for the trace; the parallel
burner uses `E-TRACE.md`'s sibling file).**

Targets (from `SmoothedBound.lean`):
* `zeroSumMultiplicityBoundGap χ` — the multiplicity-weighted zero sum is
  `≪ √x·(log Nx)²` (under GRH, `χ ≠ 1`).
* `smoothedExplicitResidueGap χ` — the smoothed explicit formula as an
  identity with `O(1)` error.

Sanity verdict (see trace §0): the residue gap as stated is **FALSE for
even `χ ≠ 1`** — `L(s, χ)` has a trivial zero at `s = 0` for even `χ`,
so `(L'/L)(s)·x^s/(s(s+1))` has a double pole at `s = 0` with residue
`log x - 1 + a₀`, and `‖ψ_smooth + ∑_ρ‖ = log x + O(1)`, unbounded.
The corrected form (proved sufficient for exponent 2 below, as
`smoothedExplicitResidueGapCorrected`) has error `O(log Nx)`; it is
TRUE for odd `χ` with `O(1)` and for even `χ` with `O(log x)`. The
corrected identity itself is NOT proved here — its proof needs the
contour shift to `Re s → -∞` (trivial-zero residues + the `s = 0`
double pole), stated exactly as the unproved def
`smoothedExplicitResidueGapCorrected` (the remaining blocker).

What IS proved in this file:
* `LZeroMultiplicity_nonneg` — multiplicities are nonnegative.
* `zeroMultiplicity_bound` — `m_ρ ≤ K·log (N(|γ|+2))`, with `K`
  depending only on `χ` (Jensen disc count via
  `divisor_sum_le_of_sup_bound` + the proved convexity bound).
* `zeroSumMultiplicityBoundGap_of_GRH` — the multiplicity-weighted
  zero sum is `≪ √x·(log Nx)²` under GRH for `χ ≠ 1`, discharging
  `zeroSumMultiplicityBoundGap χ` (dyadic blocks at general level).
* `smoothed_explicit_bound_exp2_of_corrected_gaps` — the corrected
  residue gap + the sum bound imply the Spec exponent-2 statement
  for `χ ≠ 1`. So the only remaining piece of exponent 2 is the
  corrected residue identity `smoothedExplicitResidueGapCorrected`,
  stated exactly as an unproved `Prop` def.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-! ## Stage 1: the multiplicity bound -/

/-- The multiplicity of a zero is nonnegative (the divisor of the
analytic function `L(χ, ·)`). -/
theorem LZeroMultiplicity_nonneg {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (ρ : ℂ) :
    0 ≤ LZeroMultiplicity χ ρ := by
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun x _ =>
    Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  unfold LZeroMultiplicity
  exact divisor_nonneg_of_analyticOnNhd hA (Set.mem_univ ρ)

/-- The divisor at `ρ` does not depend on the ambient set, as long as
`ρ` lies in it (both sides are `(meromorphicOrderAt …).untop₀`). -/
theorem LZeroMultiplicity_eq_divisor_ball {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {c : ℂ} {R : ℝ} {ρ : ℂ} (hρ : ρ ∈ Metric.closedBall c R) :
    LZeroMultiplicity χ ρ =
      MeromorphicOn.divisor (DirichletCharacter.LFunction χ) (Metric.closedBall c R) ρ := by
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun x _ =>
    Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hA' : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall c R) :=
    fun x _ => Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  unfold LZeroMultiplicity
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA (Set.mem_univ ρ),
    MeromorphicOn.AnalyticOnNhd.divisor_apply hA' hρ]

/-- A single divisor term is at most the whole (multiplicity-weighted)
divisor sum on a closed ball: all terms are nonnegative. -/
theorem divisor_single_le_finsum {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {c : ℂ} {R : ℝ} {ρ : ℂ} :
    (MeromorphicOn.divisor (DirichletCharacter.LFunction χ) (Metric.closedBall c R) ρ : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) u : ℤ) : ℝ) := by
  classical
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall c R) :=
    fun x _ => Differentiable.analyticAt (DirichletCharacter.differentiable_LFunction hχ) x
  have hfin : (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R)).support.Finite :=
    (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
      (Metric.closedBall c R)).finiteSupport (isCompact_closedBall _ _)
  have hnn : ∀ u ∈ hfin.toFinset, (0 : ℝ) ≤
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R) u : ℝ) := by
    intro u hu
    have hu2 : u ∈ (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R)).support := (Set.Finite.mem_toFinset hfin).mp hu
    have huBall : u ∈ Metric.closedBall c R :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R)).supportWithinDomain hu2
    exact_mod_cast divisor_nonneg_of_analyticOnNhd hA huBall
  have hsum : (∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) u)
        = ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) u := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    intro x hx
    exact (Set.Finite.mem_toFinset hfin).mpr hx
  have hle : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R) ρ
      ≤ ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
        (Metric.closedBall c R) u := by
    by_cases hmem : ρ ∈ hfin.toFinset
    · exact Finset.single_le_sum (fun u hu => by exact_mod_cast hnn u hu) hmem
    · have h0 : MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) ρ = 0 := by
        by_contra hne
        exact hmem ((Set.Finite.mem_toFinset hfin).mpr (Function.mem_support.mpr hne))
      rw [h0]
      exact Finset.sum_nonneg (fun u hu => by exact_mod_cast hnn u hu)
  calc (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) ρ : ℝ)
      ≤ ((∑ u ∈ hfin.toFinset, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) u : ℤ) : ℝ) := by exact_mod_cast hle
    _ = ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall c R) u : ℤ) : ℝ) := by rw [hsum]

/-- (1) The multiplicity bound: `m_ρ ≪ log (N(|γ|+2))`, with the
constant depending only on `χ` (through the convexity constants).
This is the local Jensen disc count: `ρ` lies in the closed ball of
radius `2` about `2 + iγ`, so its multiplicity is at most the whole
divisor sum on that ball, which `interval_zero_count_of_convexity`
bounds — but that theorem's `K` is stated per-`t`, so the proof is
replayed here with the `t`-independent `K` made explicit. -/
theorem zeroMultiplicity_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ ∈ LZeros χ →
      (LZeroMultiplicity χ ρ : ℝ) ≤ K * Real.log ((N : ℝ) * (|ρ.im| + 2)) := by
  obtain ⟨C, A, hC, hA, hbound⟩ := LFunctionConvexityBound_of_ne_one hχ
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  refine ⟨(Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4), ?_, ?_⟩
  · apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
    have h1 : (0 : ℝ) ≤ Real.log (4 * (2 + C)) := by
      apply Real.log_nonneg
      have h2 : (8 : ℝ) ≤ 4 * (2 + C) := by linarith [hC]
      linarith
    have h2 : (0 : ℝ) ≤ A * Real.log (5 / 2) :=
      mul_nonneg hA (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2))
    linarith
  intro ρ hρ
  set t : ℝ := ρ.im with htdef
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
  have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ 5 / 2 := by
      have h := Complex.abs_re_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).re = z.re - 2 := by simp
      rwa [h2] at h
    have him : |z.im - t| ≤ 5 / 2 := by
      have h := Complex.abs_im_le_norm (z - (2 + t * Complex.I))
      rw [hz] at h
      have h2 : (z - (2 + t * Complex.I)).im = z.im - t := by simp
      rwa [h2] at h
    have hre1 : (-1 : ℝ) ≤ z.re := by
      have h3 := neg_abs_le (z.re - 2)
      linarith
    have him2 : |z.im| ≤ |t| + 5 / 2 := by
      calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |z.im - t| + |t| := abs_add_le _ _
        _ ≤ 5 / 2 + |t| := by linarith [him]
        _ = |t| + 5 / 2 := by ring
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
  have hcount := divisor_sum_le_of_sup_bound hχ hM hsup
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
  have hρball : ρ ∈ Metric.closedBall (2 + t * Complex.I) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : ρ - (2 + t * Complex.I) = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [Complex.ext_iff]
      constructor <;> simp [htdef]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |ρ.re - 2| = 2 - ρ.re := by
      rw [abs_of_nonpos (by linarith [hρ.2.1, hρ.2.2])]
      ring
    rw [h2]
    linarith [hρ.2.1]
  calc (LZeroMultiplicity χ ρ : ℝ)
      = (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) ρ : ℝ) := by
        rw [LZeroMultiplicity_eq_divisor_ball hχ hρball]
    _ ≤ ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
          (Metric.closedBall (2 + t * Complex.I) 2) u : ℤ) : ℝ) :=
        divisor_single_le_finsum hχ
    _ ≤ Real.log (4 * M) / Real.log (5 / 4) := hcount
    _ ≤ (Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A)
          * Real.log ((N : ℝ) * (|t| + 2)) / Real.log (5 / 4) := by
        apply div_le_div_of_nonneg_right _
          (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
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
    _ = ((Real.log (4 * (2 + C)) + A * Real.log (5 / 2) + A) / Real.log (5 / 4))
          * Real.log ((N : ℝ) * (|t| + 2)) := by
        rw [div_mul_eq_mul_div]

/-! ## Stage 2: dyadic blocks (general level) -/

/-- Dyadic block index of a zero: `0` for `|Im ρ| < 2`, else
`log₂ ⌊|Im ρ|⌋₊`. The general-level analogue of `ZeroSum.zeroBlockIdx`
(which is prime-level only). -/
noncomputable def zeroBlockIdxGen (χ : DirichletCharacter ℂ N) (ρ : LZeros χ) : ℕ :=
  if |ρ.1.im| < 2 then 0 else (⌊|ρ.1.im|⌋₊).log2

/-- The `k`-th dyadic block of zeros of `L(s, χ)` (general level). -/
def zeroBlockGen (χ : DirichletCharacter ℂ N) (k : ℕ) : Set (LZeros χ) :=
  {ρ | zeroBlockIdxGen χ ρ = k}

/-- Block `0` means `|Im ρ| < 2`. -/
theorem zeroBlockIdxGen_im_lt_two (χ : DirichletCharacter ℂ N) {ρ : LZeros χ}
    (h : zeroBlockIdxGen χ ρ = 0) : |ρ.1.im| < 2 := by
  unfold zeroBlockIdxGen at h
  by_cases h2 : |ρ.1.im| < 2
  · exact h2
  · exfalso
    rw [ite_eq_right h2] at h
    have hm2 : 2 ≤ ⌊|ρ.1.im|⌋₊ := Nat.le_floor (by exact_mod_cast not_lt.mp h2)
    have hm0 : ⌊|ρ.1.im|⌋₊ ≠ 0 := by omega
    have hlt := lt_pow_succ_log2 hm0
    rw [h] at hlt
    simp at hlt
    omega

/-- On block `k ≥ 1`, `2^k ≤ |Im ρ| < 2^(k+1)`. -/
theorem zeroBlockIdxGen_im_bounds (χ : DirichletCharacter ℂ N) {ρ : LZeros χ}
    {k : ℕ} (hk : k ≠ 0) (h : zeroBlockIdxGen χ ρ = k) :
    (2 : ℝ) ^ k ≤ |ρ.1.im| ∧ |ρ.1.im| < (2 : ℝ) ^ (k + 1) := by
  have hge2 : (2 : ℝ) ≤ |ρ.1.im| := by
    by_contra hc
    push Not at hc
    have : zeroBlockIdxGen χ ρ = 0 := by
      unfold zeroBlockIdxGen
      rw [ite_eq_left (by linarith)]
    rw [this] at h
    exact hk h.symm
  have hidx : (⌊|ρ.1.im|⌋₊).log2 = k := by
    unfold zeroBlockIdxGen at h
    rwa [ite_eq_right (by linarith : ¬ |ρ.1.im| < 2)] at h
  have hm2 : 2 ≤ ⌊|ρ.1.im|⌋₊ := Nat.le_floor hge2
  have hm0 : ⌊|ρ.1.im|⌋₊ ≠ 0 := by omega
  constructor
  · calc (2 : ℝ) ^ k = ((2 ^ (⌊|ρ.1.im|⌋₊).log2 : ℕ) : ℝ) := by
          rw [hidx]; push_cast; ring
      _ ≤ (⌊|ρ.1.im|⌋₊ : ℝ) := by exact_mod_cast pow_two_log2_le hm0
      _ ≤ |ρ.1.im| := Nat.floor_le (abs_nonneg _)
  · have hle : (⌊|ρ.1.im|⌋₊ : ℝ) + 1 ≤
        ((2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) : ℕ) : ℝ) := by
      have h1 : ⌊|ρ.1.im|⌋₊ + 1 ≤ 2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) := lt_pow_succ_log2 hm0
      exact_mod_cast h1
    calc |ρ.1.im| < (⌊|ρ.1.im|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) : ℕ) : ℝ) := hle
      _ = (2 : ℝ) ^ (k + 1) := by rw [hidx]; push_cast; ring

/-- Every zero in block `k` has `|Im ρ| < 2^(k+1)`. -/
theorem zeroBlockGen_im_lt (χ : DirichletCharacter ℂ N) {k : ℕ}
    {ρ : LZeros χ} (hρ : ρ ∈ zeroBlockGen χ k) : |ρ.1.im| < (2 : ℝ) ^ (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h := zeroBlockIdxGen_im_lt_two χ hρ
    calc |ρ.1.im| < 2 := h
      _ = (2 : ℝ) ^ (0 + 1) := by norm_num
  · exact (zeroBlockIdxGen_im_bounds χ hk hρ).2

/-- Each dyadic block is finite: its image under `Subtype.val` lies in
`LZeros χ ∩ closedBall 0 (1 + 2^(k+1))`, finite by
`zeros_finite_of_isCompact`. -/
theorem zeroBlockGen_finite (χ : DirichletCharacter ℂ N) (k : ℕ) :
    (zeroBlockGen χ k).Finite := by
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  apply Set.Finite.subset (zeros_finite_of_isCompact χ
    (isCompact_closedBall 0 (1 + (2 : ℝ) ^ (k + 1))))
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := hz
  refine ⟨ρ.2, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖ρ.1‖ ≤ |ρ.1.re| + |ρ.1.im| := Complex.norm_le_abs_re_add_abs_im ρ.1
  have h2 : |ρ.1.re| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ρ.2.2.1], ρ.2.2.2.le⟩
  have h3 : |ρ.1.im| < (2 : ℝ) ^ (k + 1) := zeroBlockGen_im_lt χ hρ
  linarith [h1, h2, h3]

/-- Block `k` has at most `C · 2^(k+1) · log (N · 2^(k+1))` zeros, from
the (N) bound `zeroCount_bound` (general level). -/
theorem zeroBlockGen_card_le (χ : DirichletCharacter ℂ N)
    {C : ℝ} (_hC : 0 ≤ C)
    (hcount : ∀ T : ℝ, 2 ≤ T →
      (zeroCount χ T : ℝ) ≤ C * T * Real.log ((N : ℝ) * T))
    (k : ℕ) [Fintype ↥(zeroBlockGen χ k)] :
    (Fintype.card ↥(zeroBlockGen χ k) : ℝ) ≤
      C * (2 : ℝ) ^ (k + 1) * Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 1)) := by
  have hT2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  let f : ↥(zeroBlockGen χ k) → ↥(zerosUpTo χ ((2 : ℝ) ^ (k + 1))) :=
    fun ρ => ⟨ρ.1.1, by
      rw [zerosUpTo_mem]
      exact ⟨ρ.1.2, (zeroBlockGen_im_lt χ ρ.2).le⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h2 : (f a : ℂ) = (f b : ℂ) :=
      congrArg (Subtype.val :
        ↥(zerosUpTo χ ((2 : ℝ) ^ (k + 1))) → ℂ) hab
    exact Subtype.ext (Subtype.ext h2)
  calc (Fintype.card ↥(zeroBlockGen χ k) : ℝ)
      ≤ (Fintype.card ↥(zerosUpTo χ ((2 : ℝ) ^ (k + 1))) : ℝ) := by
        exact_mod_cast Fintype.card_le_of_injective f hf
    _ = (zeroCount χ ((2 : ℝ) ^ (k + 1)) : ℝ) := by
        rw [Fintype.card_coe]; rfl
    _ ≤ C * (2 : ℝ) ^ (k + 1) *
          Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 1)) := hcount _ hT2

/-! ## Per-term norms (general level, under GRH) -/

/-- Under GRH, the norm of one (multiplicity-1) summand is
`√x / (‖ρ‖ · ‖ρ+1‖)` (general-level copy of `ZeroSum.zeroTerm_norm`). -/
theorem zeroTerm_norm_gen (χ : DirichletCharacter ℂ N) (hGRH : GRHZerosOnLine)
    {x : ℝ} (hx : 0 < x) (ρ : LZeros χ) :
    ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ =
      Real.sqrt x / (‖ρ.1‖ * ‖ρ.1 + 1‖) := by
  have hGRH' : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    hGRH
  have hre : ρ.1.re = 1 / 2 := hGRH' N χ ρ.1 ρ.2.2.1 ρ.2.2.2 ρ.2.1
  rw [norm_div, norm_mul, zero_abs_pow hx hre]

/-- For `|Im ρ| ≥ 1`, the (multiplicity-1) summand has norm
`≤ √x / |Im ρ|²` (general-level copy of `ZeroSum.zeroTerm_norm_le`). -/
theorem zeroTerm_norm_le_gen (χ : DirichletCharacter ℂ N) (hGRH : GRHZerosOnLine)
    {x : ℝ} (hx : 1 ≤ x) {ρ : LZeros χ} (hρ : 1 ≤ |ρ.1.im|) :
    ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ ≤ Real.sqrt x / |ρ.1.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hprod : |ρ.1.im| ^ 2 ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := by
    have h1 : |ρ.1.im| ≤ ‖ρ.1‖ := Complex.abs_im_le_norm _
    have h2 : |ρ.1.im| ≤ ‖ρ.1 + 1‖ := by
      have h := Complex.abs_im_le_norm (ρ.1 + 1)
      rwa [Complex.add_im, Complex.one_im, add_zero] at h
    calc |ρ.1.im| ^ 2 = |ρ.1.im| * |ρ.1.im| := by rw [pow_two]
      _ ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  rw [zeroTerm_norm_gen χ hGRH hx0 ρ]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
    (pow_pos (by linarith : (0 : ℝ) < |ρ.1.im|) 2) hprod

/-- Under GRH, the norm of one multiplicity-weighted summand. -/
theorem zeroMultTerm_norm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 0 < x) (ρ : LZeros χ) :
    ‖zeroSumMultTerm χ x ρ‖ =
      (LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x / (‖ρ.1‖ * ‖ρ.1 + 1‖) := by
  have hm := LZeroMultiplicity_nonneg hχ ρ.1
  have hmR : (0 : ℝ) ≤ (LZeroMultiplicity χ ρ.1 : ℝ) := by exact_mod_cast hm
  have hnorm : ‖(LZeroMultiplicity χ ρ.1 : ℂ)‖ = (LZeroMultiplicity χ ρ.1 : ℝ) := by
    rw [show (LZeroMultiplicity χ ρ.1 : ℂ) = ((LZeroMultiplicity χ ρ.1 : ℝ) : ℂ)
        by norm_cast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmR]
  unfold zeroSumMultTerm
  rw [mul_div_assoc, norm_mul, zeroTerm_norm_gen χ hGRH hx ρ, hnorm]
  ring

/-- For `|Im ρ| ≥ 1`, the multiplicity-weighted summand has norm
`≤ m_ρ · √x / |Im ρ|²`. -/
theorem zeroMultTerm_norm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 1 ≤ x) {ρ : LZeros χ}
    (hρ : 1 ≤ |ρ.1.im|) :
    ‖zeroSumMultTerm χ x ρ‖ ≤
      (LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x / |ρ.1.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hprod : |ρ.1.im| ^ 2 ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := by
    have h1 : |ρ.1.im| ≤ ‖ρ.1‖ := Complex.abs_im_le_norm _
    have h2 : |ρ.1.im| ≤ ‖ρ.1 + 1‖ := by
      have h := Complex.abs_im_le_norm (ρ.1 + 1)
      rwa [Complex.add_im, Complex.one_im, add_zero] at h
    calc |ρ.1.im| ^ 2 = |ρ.1.im| * |ρ.1.im| := by rw [pow_two]
      _ ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hm0 : (0 : ℝ) ≤ (LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x :=
    mul_nonneg (by exact_mod_cast LZeroMultiplicity_nonneg hχ ρ.1) (Real.sqrt_nonneg x)
  rw [zeroMultTerm_norm χ hχ hGRH hx0 ρ]
  calc (LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x / (‖ρ.1‖ * ‖ρ.1 + 1‖)
      = ((LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x) / (‖ρ.1‖ * ‖ρ.1 + 1‖) := by
        ring
    _ ≤ ((LZeroMultiplicity χ ρ.1 : ℝ) * Real.sqrt x) / |ρ.1.im| ^ 2 :=
        div_le_div_of_nonneg_left hm0 (pow_pos (by linarith) 2) hprod

/-! ## Stage 2 (continued): the dyadic sum bound -/

/-- (2) The multiplicity-weighted zero-sum bound: under GRH, for `χ ≠ 1`,
`∑' ρ, m_ρ · x^ρ / (ρ(ρ+1))` converges absolutely and is
`≪ √x · (log Nx)²`. This discharges `zeroSumMultiplicityBoundGap χ`
(the `χ ≠ 1` and GRH hypotheses are this theorem's hypotheses; the def
itself carries none). Route: the dyadic-block argument of
`ZeroSum.zeroSum_tsum_bound_aux`, replayed at general level with the
multiplicity weights inserted (multiplicity bound (1) + general (N)
`zeroCount_bound`). -/
theorem zeroSumMultiplicityBoundGap_of_GRH (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) : zeroSumMultiplicityBoundGap χ := by
  show ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) ∧
    ‖∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ ≤
      C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : (Real.log 2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlog2pos)
  obtain ⟨CN, hCN, hcount⟩ := zeroCount_bound χ
  obtain ⟨KM, hKM, hmult⟩ := zeroMultiplicity_bound hχ
  have : Fintype ↥(zeroBlockGen χ 0) := (zeroBlockGen_finite χ 0).fintype
  set S₀ : ℝ := ∑ ρ : ↥(zeroBlockGen χ 0),
    (LZeroMultiplicity χ ρ.1.1 : ℝ) * (‖ρ.1.1‖ * ‖ρ.1.1 + 1‖)⁻¹ with hS₀
  have hS₀0 : 0 ≤ S₀ := by
    apply Finset.sum_nonneg
    intro ρ _
    exact mul_nonneg (by exact_mod_cast LZeroMultiplicity_nonneg hχ ρ.1.1)
      (by positivity)
  refine ⟨56 * CN * KM + (2 * S₀) / (Real.log 2) ^ 2, ?_, ?_⟩
  · exact add_nonneg (by positivity) (div_nonneg (by linarith [hS₀0]) (by positivity))
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hNx2 : (2 : ℝ) ≤ (N : ℝ) * x := by
    calc (2 : ℝ) = 2 * 1 := by norm_num
      _ ≤ (N : ℝ) * x := mul_le_mul hN2r hx (by norm_num) (by linarith)
  have hLxge : Real.log 2 ≤ Real.log ((N : ℝ) * x) :=
    Real.log_le_log (by norm_num) hNx2
  have hLx0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * x) := le_trans hlog2pos.le hLxge
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log (by positivity)
    exact le_mul_of_one_le_right (by positivity) hx
  -- the dyadic blocks partition `LZeros χ`
  have hpart : ∀ ρ : LZeros χ, ∃! k, ρ ∈ zeroBlockGen χ k := by
    intro ρ
    refine ⟨zeroBlockIdxGen χ ρ, rfl, ?_⟩
    intro j hj
    exact hj.symm
  -- block 0: exact value `√x * S₀`
  have hblock0 : ∑' ρ : ↥(zeroBlockGen χ 0),
        ‖zeroSumMultTerm χ x ρ.1‖ = Real.sqrt x * S₀ := by
    rw [tsum_fintype, hS₀, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [zeroMultTerm_norm χ hχ hGRH hx0 ρ.1, div_eq_mul_inv]
    ring
  -- block k ≥ 1
  have hblockk : ∀ k : ℕ, k ≠ 0 →
      ∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖ ≤
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k) := by
    intro k hk
    have : Fintype ↥(zeroBlockGen χ k) := (zeroBlockGen_finite χ k).fintype
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)
        = 2 / (2 : ℝ) ^ k := by
      rw [pow_succ]
      exact mul_div_mul_left 2 ((2 : ℝ) ^ k) h2k
    have hlog1 : Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 1))
        = Real.log (N : ℝ) + ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_mul (by positivity : (N : ℝ) ≠ 0)
        (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0), Real.log_pow]
      simp only [Nat.cast_add, Nat.cast_one]
    have hlog2 : Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 2))
        = Real.log (N : ℝ) + ((k : ℝ) + 2) * Real.log 2 := by
      rw [Real.log_mul (by positivity : (N : ℝ) ≠ 0)
        (by positivity : (2 : ℝ) ^ (k + 2) ≠ 0), Real.log_pow]
      simp only [Nat.cast_add, Nat.cast_ofNat]
    have hcard : (Fintype.card ↥(zeroBlockGen χ k) : ℝ) ≤
        CN * (2 : ℝ) ^ (k + 1) *
          (Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) := by
      calc (Fintype.card ↥(zeroBlockGen χ k) : ℝ)
          ≤ CN * (2 : ℝ) ^ (k + 1) * Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 1)) :=
            zeroBlockGen_card_le χ hCN hcount k
        _ = CN * (2 : ℝ) ^ (k + 1) *
              (Real.log (N : ℝ) + ((k : ℝ) + 1) * Real.log 2) := by rw [hlog1]
        _ ≤ CN * (2 : ℝ) ^ (k + 1) *
              (Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_left hlogN _)
              (mul_nonneg hCN (pow_nonneg (by norm_num) _))
    have hterm : ∀ ρ : ↥(zeroBlockGen χ k),
        ‖zeroSumMultTerm χ x ρ.1‖ ≤
          (KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      intro ρ
      have him : (2 : ℝ) ^ k ≤ |ρ.1.1.im| := (zeroBlockIdxGen_im_bounds χ hk ρ.2).1
      have h1 : (1 : ℝ) ≤ |ρ.1.1.im| := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc (1 : ℝ) = (2 : ℝ) ^ 0 := by simp
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ |ρ.1.1.im| := him
      have hmultρ : (LZeroMultiplicity χ ρ.1.1 : ℝ) ≤
          KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2) := by
        have h1' := hmult ρ.1.1 ρ.1.2
        have hlt : |ρ.1.1.im| < (2 : ℝ) ^ (k + 1) := zeroBlockGen_im_lt χ ρ.2
        have h2k2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by
          rw [← pow_succ]
        have hle2 : |ρ.1.1.im| + 2 ≤ (2 : ℝ) ^ (k + 2) := by
          calc |ρ.1.1.im| + 2 ≤ (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) :=
                add_le_add hlt.le h2k1
            _ = (2 : ℝ) ^ (k + 2) := by rw [h2k2]; ring
        have hlogγ : Real.log ((N : ℝ) * (|ρ.1.1.im| + 2)) ≤
            Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2 := by
          calc Real.log ((N : ℝ) * (|ρ.1.1.im| + 2))
              ≤ Real.log ((N : ℝ) * (2 : ℝ) ^ (k + 2)) := by
                apply Real.log_le_log (by positivity)
                exact mul_le_mul_of_nonneg_left hle2 (by positivity)
            _ = Real.log (N : ℝ) + ((k : ℝ) + 2) * Real.log 2 := hlog2
            _ ≤ Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2 :=
                add_le_add_left hlogN _
        exact le_trans h1' (mul_le_mul_of_nonneg_left hlogγ hKM)
      calc ‖zeroSumMultTerm χ x ρ.1‖
          ≤ (LZeroMultiplicity χ ρ.1.1 : ℝ) * Real.sqrt x / |ρ.1.1.im| ^ 2 :=
            zeroMultTerm_norm_le χ hχ hGRH hx h1
        _ = (LZeroMultiplicity χ ρ.1.1 : ℝ) * (Real.sqrt x / |ρ.1.1.im| ^ 2) := by
            rw [mul_div_assoc]
        _ ≤ (KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              (Real.sqrt x / |ρ.1.1.im| ^ 2) := by
            apply mul_le_mul_of_nonneg_right hmultρ
            exact div_nonneg hsqrt (pow_nonneg (abs_nonneg _) _)
        _ ≤ (KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
            apply mul_le_mul_of_nonneg_left _ (by
              apply mul_nonneg hKM
              exact add_nonneg hLx0 (mul_nonneg (by positivity) hlog2pos.le))
            apply div_le_div_of_nonneg_left hsqrt _ _
            · exact mul_pos (pow_pos (by norm_num) k) (pow_pos (by norm_num) k)
            · calc (2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ |ρ.1.1.im| * |ρ.1.1.im| :=
                    mul_le_mul him him (by positivity) (abs_nonneg _)
                _ = |ρ.1.1.im| ^ 2 := by rw [pow_two]
        _ = (KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
            rw [mul_div_assoc]
    rw [tsum_fintype]
    calc ∑ ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖
        ≤ (Fintype.card ↥(zeroBlockGen χ k) : ℝ) *
            ((KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          have h := Finset.sum_le_card_nsmul Finset.univ
            (fun ρ : ↥(zeroBlockGen χ k) => ‖zeroSumMultTerm χ x ρ.1‖)
            ((KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) (fun ρ _ => hterm ρ)
          rwa [Finset.card_univ, nsmul_eq_mul] at h
      _ ≤ (CN * (2 : ℝ) ^ (k + 1) *
              (Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2)) *
            ((KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_right _ (by
            apply div_nonneg
            · exact mul_nonneg (mul_nonneg hKM
                (add_nonneg hLx0 (mul_nonneg (by positivity) hlog2pos.le))) hsqrt
            · positivity)
          exact hcard
      _ = (Real.sqrt x * CN * KM * 2) *
            (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k) := by
          have hreg : (CN * (2 : ℝ) ^ (k + 1) *
                (Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2)) *
                ((KM * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
                  Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k))
              = (Real.sqrt x * CN * KM *
                  ((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                    (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2))) *
                  ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
            field_simp
          have hconv : (Real.sqrt x * CN * KM *
                ((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                  (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2))) *
                (2 / (2 : ℝ) ^ k)
              = (Real.sqrt x * CN * KM * 2) *
                (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                  (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
                  ((1 : ℝ) / 2) ^ k) := by
            rw [div_pow, one_pow, mul_one_div]; ring
          rw [hreg, hpow2]
          exact hconv
  -- the summable majorant for the block sums
  have hgeom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_k : Summable (fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    simpa using h
  have hsum_k2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    simpa using h
  have hg2 : Summable (fun k : ℕ => (Real.sqrt x * CN * KM * 2) *
      (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
        (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
        ((1 : ℝ) / 2) ^ k)) := by
    have hsplit : (fun k : ℕ => (Real.sqrt x * CN * KM * 2) *
          (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k))
        = (fun k : ℕ => (Real.sqrt x * CN * KM * 2 *
              (Real.log ((N : ℝ) * x) ^ 2 + 3 * Real.log ((N : ℝ) * x) * Real.log 2 +
                2 * (Real.log 2) ^ 2)) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * KM * 2 *
              (2 * Real.log ((N : ℝ) * x) * Real.log 2 + 3 * (Real.log 2) ^ 2)) *
              ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.sqrt x * CN * KM * 2 * (Real.log 2) ^ 2) *
              ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) := by
      funext k; ring
    rw [hsplit]
    apply Summable.add
    · apply Summable.add
      · exact hgeom.mul_left _
      · exact hsum_k.mul_left _
    · exact hsum_k2.mul_left _
  have hg_summable : Summable (fun k : ℕ =>
      (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)) :=
    (hgeom.mul_left _).add hg2
  have hg0 : ∀ k : ℕ, (0 : ℝ) ≤ (Real.sqrt x * CN * KM * 2) *
      (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
        (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
        ((1 : ℝ) / 2) ^ k) := by
    intro k
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg hsqrt hCN) hKM) (by norm_num)
    · apply mul_nonneg
      · exact mul_nonneg (add_nonneg hLx0 (mul_nonneg (by positivity) hlog2pos.le))
          (add_nonneg hLx0 (mul_nonneg (by positivity) hlog2pos.le))
      · positivity
  have hle : ∀ k : ℕ, (∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖)
      ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hblock0]
      simp only [pow_zero, mul_one]
      apply le_add_of_nonneg_right
      simpa using hg0 0
    · have hb := hblockk k hk
      calc (∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖)
          ≤ (Real.sqrt x * CN * KM * 2) *
              (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k) := hb
        _ ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * KM * 2) *
              (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k) := by
          apply le_add_of_nonneg_left
          positivity
  have hblock_summable : Summable (fun k : ℕ => ∑' ρ : ↥(zeroBlockGen χ k),
      ‖zeroSumMultTerm χ x ρ.1‖) :=
    Summable.of_nonneg_of_le
      (fun k => tsum_nonneg (fun ρ => norm_nonneg _)) hle hg_summable
  -- absolute convergence, via the partition
  have hnorm_summable : Summable (fun ρ : LZeros χ =>
      ‖zeroSumMultTerm χ x ρ‖) := by
    refine (summable_partition (fun ρ => norm_nonneg _) hpart).mpr ⟨?_, ?_⟩
    · intro k
      have : Fintype ↥(zeroBlockGen χ k) := (zeroBlockGen_finite χ k).fintype
      exact Summable.of_finite
    · exact hblock_summable
  have hsum_f : Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) :=
    Summable.of_norm hnorm_summable
  refine ⟨hsum_f, ?_⟩
  -- the value of the norm sum, by blocks
  have htsum : (∑' ρ : LZeros χ, ‖zeroSumMultTerm χ x ρ‖)
      = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖ := by
    have hsig : Summable (fun y : (Σ k, ↥(zeroBlockGen χ k)) =>
        ‖zeroSumMultTerm χ x ((Set.sigmaEquiv (zeroBlockGen χ) hpart) y)‖) :=
      (Equiv.summable_iff (Set.sigmaEquiv (zeroBlockGen χ) hpart)).mpr hnorm_summable
    have hfib : ∀ k : ℕ, (∑' ρ : ↥(zeroBlockGen χ k),
          ‖zeroSumMultTerm χ x ((Set.sigmaEquiv (zeroBlockGen χ) hpart) ⟨k, ρ⟩)‖)
        = ∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖ := by
      intro k
      apply tsum_congr
      intro ρ
      rfl
    calc (∑' ρ : LZeros χ, ‖zeroSumMultTerm χ x ρ‖)
        = ∑' y : (Σ k, ↥(zeroBlockGen χ k)),
            ‖zeroSumMultTerm χ x ((Set.sigmaEquiv (zeroBlockGen χ) hpart) y)‖ :=
          (Equiv.tsum_eq (Set.sigmaEquiv (zeroBlockGen χ) hpart) _).symm
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen χ k),
            ‖zeroSumMultTerm χ x ((Set.sigmaEquiv (zeroBlockGen χ) hpart) ⟨k, ρ⟩)‖ :=
          Summable.tsum_sigma hsig
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖ := by
          apply tsum_congr
          intro k
          exact hfib k
  -- the majorant's tsum: `∑ (1/2)^k = 2`, `∑ k (1/2)^k = 2`, `∑ k² (1/2)^k = 6`
  have hgeom2 : (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) = 2 := tsum_geometric_two
  have hkgeom : (∑' k : ℕ, (k : ℝ) * ((1 : ℝ) / 2) ^ k) = 2 := by
    have h := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    rw [h]; norm_num
  have hk2geom : (∑' k : ℕ, (k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k) = 6 := by
    have h := tsum_sq_mul_geometric_of_norm_lt_one (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    rw [h]; norm_num
  have hgsum : (∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)))
      = Real.sqrt x * (2 * S₀ + CN * KM * (4 * Real.log ((N : ℝ) * x) ^ 2 +
          20 * Real.log ((N : ℝ) * x) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := by
    have hs1 : Summable (fun k : ℕ => (Real.log ((N : ℝ) * x) ^ 2 +
          3 * Real.log ((N : ℝ) * x) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
          ((1 : ℝ) / 2) ^ k) :=
      hgeom.mul_left _
    have hs2 : Summable (fun k : ℕ => (2 * Real.log ((N : ℝ) * x) * Real.log 2 +
          3 * (Real.log 2) ^ 2) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) :=
      hsum_k.mul_left _
    have hs3 : Summable (fun k : ℕ => (Real.log 2) ^ 2 *
          ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) :=
      hsum_k2.mul_left _
    have hsplit_form : (fun k : ℕ => ((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) *
            Real.log 2) * (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)
        = (fun k : ℕ => (Real.log ((N : ℝ) * x) ^ 2 +
              3 * Real.log ((N : ℝ) * x) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
              ((1 : ℝ) / 2) ^ k +
            (2 * Real.log ((N : ℝ) * x) * Real.log 2 + 3 * (Real.log 2) ^ 2) *
              ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) := by
      funext k; ring
    have hform_sum : Summable (fun k : ℕ => ((Real.log ((N : ℝ) * x) +
            ((k : ℝ) + 1) * Real.log 2) * (Real.log ((N : ℝ) * x) +
            ((k : ℝ) + 2) * Real.log 2)) * ((1 : ℝ) / 2) ^ k) := by
      rw [hsplit_form]
      exact (hs1.add hs2).add hs3
    have hform : (∑' k : ℕ, ((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) * ((1 : ℝ) / 2) ^ k)
        = 2 * Real.log ((N : ℝ) * x) ^ 2 + 10 * Real.log ((N : ℝ) * x) * Real.log 2 +
            16 * (Real.log 2) ^ 2 := by
      rw [hsplit_form]
      calc (∑' k : ℕ, ((Real.log ((N : ℝ) * x) ^ 2 +
              3 * Real.log ((N : ℝ) * x) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
              ((1 : ℝ) / 2) ^ k +
            (2 * Real.log ((N : ℝ) * x) * Real.log 2 + 3 * (Real.log 2) ^ 2) *
              ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)))
          = (∑' k : ℕ, (Real.log ((N : ℝ) * x) ^ 2 +
                3 * Real.log ((N : ℝ) * x) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
                ((1 : ℝ) / 2) ^ k) +
              (∑' k : ℕ, (2 * Real.log ((N : ℝ) * x) * Real.log 2 +
                3 * (Real.log 2) ^ 2) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) +
              (∑' k : ℕ, (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) := by
            rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
        _ = (Real.log ((N : ℝ) * x) ^ 2 +
              3 * Real.log ((N : ℝ) * x) * Real.log 2 + 2 * (Real.log 2) ^ 2) * 2 +
              (2 * Real.log ((N : ℝ) * x) * Real.log 2 + 3 * (Real.log 2) ^ 2) * 2 +
              (Real.log 2) ^ 2 * 6 := by
            rw [Summable.tsum_mul_left _ hgeom, Summable.tsum_mul_left _ hsum_k,
              Summable.tsum_mul_left _ hsum_k2, hgeom2, hkgeom, hk2geom]
        _ = 2 * Real.log ((N : ℝ) * x) ^ 2 + 10 * Real.log ((N : ℝ) * x) *
              Real.log 2 + 16 * (Real.log 2) ^ 2 := by ring
    calc (∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * KM * 2) *
            (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k)))
        = (∑' k : ℕ, (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k) +
            (∑' k : ℕ, (Real.sqrt x * CN * KM * 2) *
              (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k)) :=
          Summable.tsum_add (hgeom.mul_left _) hg2
      _ = Real.sqrt x * S₀ * 2 +
            Real.sqrt x * CN * KM * 2 * (2 * Real.log ((N : ℝ) * x) ^ 2 +
              10 * Real.log ((N : ℝ) * x) * Real.log 2 + 16 * (Real.log 2) ^ 2) := by
          rw [Summable.tsum_mul_left (Real.sqrt x * S₀) hgeom, hgeom2,
            Summable.tsum_mul_left (Real.sqrt x * CN * KM * 2) hform_sum, hform]
      _ = Real.sqrt x * (2 * S₀ + CN * KM * (4 * Real.log ((N : ℝ) * x) ^ 2 +
            20 * Real.log ((N : ℝ) * x) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := by ring
  calc ‖∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖
      ≤ ∑' ρ : LZeros χ, ‖zeroSumMultTerm χ x ρ‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen χ k), ‖zeroSumMultTerm χ x ρ.1‖ := htsum
    _ ≤ ∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * KM * 2) *
            (((Real.log ((N : ℝ) * x) + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log ((N : ℝ) * x) + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k)) :=
        Summable.tsum_le_tsum hle hblock_summable hg_summable
    _ = Real.sqrt x * (2 * S₀ + CN * KM * (4 * Real.log ((N : ℝ) * x) ^ 2 +
          20 * Real.log ((N : ℝ) * x) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := hgsum
    _ ≤ (56 * CN * KM + (2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x *
          (Real.log ((N : ℝ) * x)) ^ 2 := by
        have hLa : Real.log ((N : ℝ) * x) * Real.log 2 ≤
            Real.log ((N : ℝ) * x) ^ 2 := by
          calc Real.log ((N : ℝ) * x) * Real.log 2
              ≤ Real.log ((N : ℝ) * x) * Real.log ((N : ℝ) * x) :=
                mul_le_mul_of_nonneg_left hLxge hLx0
            _ = Real.log ((N : ℝ) * x) ^ 2 := by rw [pow_two]
        have h2a : (Real.log 2) ^ 2 ≤ Real.log ((N : ℝ) * x) ^ 2 :=
          pow_le_pow_left₀ hlog2pos.le hLxge 2
        have hS : Real.sqrt x * (2 * S₀) ≤
            ((2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x *
              Real.log ((N : ℝ) * x) ^ 2 := by
          calc Real.sqrt x * (2 * S₀)
              = ((2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log 2) ^ 2 := by
                field_simp
            _ ≤ ((2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x *
                  Real.log ((N : ℝ) * x) ^ 2 := by
                apply mul_le_mul_of_nonneg_left h2a
                exact mul_nonneg (div_nonneg (by linarith [hS₀0]) (by positivity)) hsqrt
        calc Real.sqrt x * (2 * S₀ + CN * KM * (4 * Real.log ((N : ℝ) * x) ^ 2 +
                20 * Real.log ((N : ℝ) * x) * Real.log 2 + 32 * (Real.log 2) ^ 2))
            ≤ Real.sqrt x * (2 * S₀ + CN * KM * (56 * Real.log ((N : ℝ) * x) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ hsqrt
              apply add_le_add le_rfl
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCN hKM)
              linarith [hLa, h2a]
          _ = (56 * CN * KM) * Real.sqrt x * Real.log ((N : ℝ) * x) ^ 2 +
                Real.sqrt x * (2 * S₀) := by ring
          _ ≤ (56 * CN * KM) * Real.sqrt x * Real.log ((N : ℝ) * x) ^ 2 +
                ((2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x *
                  Real.log ((N : ℝ) * x) ^ 2 := add_le_add le_rfl hS
          _ = (56 * CN * KM + (2 * S₀) / (Real.log 2) ^ 2) * Real.sqrt x *
                Real.log ((N : ℝ) * x) ^ 2 := by ring

/-! ## Stage 3: the residue identity — corrected form -/

/-- (3) CORRECTED residue gap. The original `smoothedExplicitResidueGap`
is **false for even `χ ≠ 1`** (see the file header and trace §0):
`L(s, χ)` has a trivial zero at `s = 0` for even `χ`, so the
Perron integrand `-(L'/L)(s)·x^s/(s(s+1))` has a double pole at
`s = 0` with residue `log x - 1 + a₀`, and
`‖ψ_smooth + ∑_ρ‖ = log x + O(1)`, unbounded as `x → ∞`.
For odd `χ` the `O(1)` form is correct. The corrected form below
(error `O(log Nx)`, which absorbs both the `log x` term for even `χ`
and the `O(1)` terms) is the exact remaining blocker: its proof needs
the contour shift to `Re s → -∞` (residues at the nontrivial zeros,
the `s = 0` double pole, the trivial zeros, and the vanishing of the
far-left vertical integral), which is not attempted here. -/
def smoothedExplicitResidueGapCorrected (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) ∧
    ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ ≤
      C * Real.log ((N : ℝ) * x)

/-- (3) The corrected residue gap together with the multiplicity-weighted
zero-sum bound (2) implies the Spec exponent-2 statement for `χ ≠ 1`
(same proof as `smoothed_explicit_bound_exp2_of_gaps`, with the
`O(log Nx)` error absorbed since `log Nx ≤ √x·(log Nx)² / log 2`
for `x ≥ 1`, `N ≥ 2`). So the `²` gap is exactly
`smoothedExplicitResidueGapCorrected` + `zeroSumMultiplicityBoundGap`,
and (2) is now discharged by `zeroSumMultiplicityBoundGap_of_GRH`. -/
theorem smoothed_explicit_bound_exp2_of_corrected_gaps (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    (hRes : smoothedExplicitResidueGapCorrected χ)
    (hSum : zeroSumMultiplicityBoundGap χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
  obtain ⟨C₁, hC₁, hR⟩ := hRes
  obtain ⟨C₂, hC₂, hS⟩ := hSum
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : (Real.log 2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
  refine ⟨C₂ + C₁ / Real.log 2,
    add_nonneg hC₂ (div_nonneg hC₁ hlog2pos.le), fun x hx => ?_⟩
  have hlogNx : Real.log 2 ≤ Real.log ((N : ℝ) * x) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) * x := by
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ (N : ℝ) * x := mul_le_mul (by exact_mod_cast hN2) hx
            (by norm_num) (by linarith)
    exact Real.log_le_log (by norm_num) h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  obtain ⟨_, hRx⟩ := hR x hx
  obtain ⟨_, hSx⟩ := hS x hx
  rw [mainTermSmooth_eq_zero_of_ne_one χ hχ x, sub_zero]
  calc ‖chebPsiSmooth χ x‖
      = ‖(chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ)
          - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖
          + ‖∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ := norm_sub_le _ _
    _ ≤ C₁ * Real.log ((N : ℝ) * x) +
          C₂ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
        add_le_add hRx hSx
    _ ≤ (C₁ / Real.log 2) * (Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2)
          + C₂ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
        apply add_le_add _ le_rfl
        calc C₁ * Real.log ((N : ℝ) * x)
            = (C₁ / Real.log 2) * Real.log 2 * Real.log ((N : ℝ) * x) := by
              rw [div_mul_cancel₀ C₁ hlog2ne]
          _ = (C₁ / Real.log 2) *
                (Real.log ((N : ℝ) * x) * Real.log 2) := by ring
          _ ≤ (C₁ / Real.log 2) *
                (Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (div_nonneg hC₁ hlog2pos.le)
              calc Real.log ((N : ℝ) * x) * Real.log 2
                  ≤ Real.log ((N : ℝ) * x) * Real.log ((N : ℝ) * x) :=
                    mul_le_mul_of_nonneg_left hlogNx (le_trans hlog2pos.le hlogNx)
                _ = Real.log ((N : ℝ) * x) ^ 2 := by rw [pow_two]
                _ ≤ Real.sqrt x * Real.log ((N : ℝ) * x) ^ 2 :=
                    le_mul_of_one_le_left (by positivity) hsqrt
    _ = (C₂ + C₁ / Real.log 2) * Real.sqrt x *
          (Real.log ((N : ℝ) * x)) ^ 2 := by ring

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.LZeroMultiplicity_nonneg
#print axioms ExplicitFormulaCore.zeroMultiplicity_bound
#print axioms ExplicitFormulaCore.zeroMultTerm_norm_le
#print axioms ExplicitFormulaCore.zeroSumMultiplicityBoundGap_of_GRH
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_corrected_gaps
