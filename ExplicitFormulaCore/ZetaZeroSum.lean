import ExplicitFormulaCore.ZetaRectangle
import ExplicitFormulaCore.Multiplicity

/-!
# The ζ multiplicity-weighted zero sum (3CORE-2, ZZSUM burner, Dec 9, 2026)

Target: `zetaZeroSumMultiplicityBoundGapCorrected` (def in
`ZetaRectangle.lean`): under GRH, the multiplicity-weighted zero sum
for ζ is `≪ √x·(log x + 1)²`.

Route (see `research/E-TRACE-ZRECT.md` §3 and `research/E-TRACE-2MUL.md`):
the multiplicity bound `m_ρ ≪ log (|γ| + 2)` from the proved sharp
interval count `zetaPoleRemoved_interval_zero_count` (via the divisor of
the entire `zetaPoleRemoved`, whose divisor at `ρ` in the strip equals
the ζ-multiplicity — the transfer `zetaLZeroMultiplicity_eq_divisor_ball`),
then the dyadic-block replay of `Multiplicity.lean` at level 1 with
`(log x + 1)` in place of `log (N·x)`. The `χ ≠ 1` proof's
`log (N·x) ≥ log 2` step (which uses `N ≥ 2`) is re-derived at level 1
from `(log x + 1) ≥ 1` instead — in fact `log 2 ≤ log x + 1`, so the
same absorption works with `L := log x + 1` in place of `log (N·x)`,
and the low-block constant needs no division by `(log 2)²` (since
`1 ≤ L²`).

GRH enters only as the explicit hypothesis `hGRH : GRHZerosOnLine` of
the main theorem. No `sorry` in this file.
-/

open scoped Topology

namespace ExplicitFormulaCore

/-! ## Stage 1: the ζ multiplicity bound -/

/-- `ζ` is meromorphic at `s = 1` (simple pole): `(z-1)²·ζ(z)` is analytic
at `1`, since it agrees near `1` with `(z-1)·g(z)`, `g` entire. -/
theorem meromorphicAt_riemannZeta_one : MeromorphicAt riemannZeta 1 := by
  refine ⟨2, ?_⟩
  have hAn : AnalyticAt ℂ (fun z : ℂ => (z - 1) * zetaPoleRemoved z) 1 :=
    ((differentiable_id.sub_const 1).mul
      differentiable_zetaPoleRemoved).analyticAt 1
  apply hAn.congr
  show ∀ᶠ s in 𝓝 (1 : ℂ), (s - 1) * zetaPoleRemoved s = (s - 1) ^ 2 • riemannZeta s
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨1, one_pos, fun s hs => ?_⟩
  by_cases hs1 : s = 1
  · subst hs1
    simp
  · rw [zetaPoleRemoved_eq_of_ne_one hs1]
    simp [smul_eq_mul]
    ring

/-- `L(s, 1)` is meromorphic on `univ`. -/
theorem meromorphicOn_LFunction_one :
    MeromorphicOn (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
      Set.univ := by
  intro x _
  rw [DirichletCharacter.LFunction_modOne_eq]
  by_cases hx : x = 1
  · subst hx
    exact meromorphicAt_riemannZeta_one
  · exact (analyticOn_riemannZeta x hx).meromorphicAt

/-- The ζ-multiplicity of `ρ` is the `g`-divisor at `ρ` on the disc of
radius `2` about `2 + iγ`. -/
theorem zetaLZeroMultiplicity_eq_divisor_ball {ρ : ℂ}
    (hρ : ρ ∈ LZeros (1 : DirichletCharacter ℂ 1)) :
    LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ =
      MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + ρ.im * Complex.I) 2) ρ := by
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ
    simp only [LZeros, Set.mem_ofPred_eq, Complex.one_re] at hρ
    exact absurd hρ.2.2 (lt_irrefl _)
  have hρball : ρ ∈ Metric.closedBall (2 + ρ.im * Complex.I) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : ρ - (2 + ρ.im * Complex.I) = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [Complex.ext_iff]
      constructor <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |ρ.re - 2| = 2 - ρ.re := by
      rw [abs_of_nonpos (by linarith [hρ.2.1, hρ.2.2])]
      ring
    rw [h2]
    linarith [hρ.2.1]
  have hAζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hEq : zetaPoleRemoved =ᶠ[𝓝 ρ] (fun s : ℂ => s - 1) * riemannZeta := by
    show ∀ᶠ s in 𝓝 ρ, zetaPoleRemoved s = ((fun s : ℂ => s - 1) * riemannZeta) s
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨‖ρ - 1‖, norm_pos_iff.mpr (sub_ne_zero.mpr hρ1), fun s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs1 : s ≠ 1 := by
      intro h1
      have h2 : ‖s - ρ‖ = ‖ρ - 1‖ := by rw [h1]; exact norm_sub_rev _ _
      have hpos : (0 : ℝ) < ‖ρ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ1)
      linarith
    exact zetaPoleRemoved_eq_of_ne_one hs1
  have hord : analyticOrderAt riemannZeta ρ = analyticOrderAt zetaPoleRemoved ρ := by
    have h0 : analyticOrderAt (fun s : ℂ => s - 1) ρ = 0 :=
      ((by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ).analyticOrderAt_eq_zero).mpr
        (sub_ne_zero.mpr hρ1)
    calc analyticOrderAt riemannZeta ρ
        = 0 + analyticOrderAt riemannZeta ρ := by rw [zero_add]
      _ = analyticOrderAt (fun s : ℂ => s - 1) ρ + analyticOrderAt riemannZeta ρ := by
          rw [h0]
      _ = analyticOrderAt ((fun s : ℂ => s - 1) * riemannZeta) ρ :=
          (analyticOrderAt_mul (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ)
            hAζ).symm
      _ = analyticOrderAt zetaPoleRemoved ρ := (analyticOrderAt_congr hEq).symm
  unfold LZeroMultiplicity
  rw [MeromorphicOn.divisor_apply meromorphicOn_LFunction_one (Set.mem_univ ρ),
    DirichletCharacter.LFunction_modOne_eq, hAζ.meromorphicOrderAt_eq,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun x _ => Differentiable.analyticAt differentiable_zetaPoleRemoved x) hρball,
    hord]

/-- ζ-multiplicities are nonnegative. -/
theorem zetaLZeroMultiplicity_nonneg {ρ : ℂ}
    (hρ : ρ ∈ LZeros (1 : DirichletCharacter ℂ 1)) :
    0 ≤ LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ := by
  rw [zetaLZeroMultiplicity_eq_divisor_ball hρ]
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall (2 + ρ.im * Complex.I) 2) :=
    fun x _ => Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hρball : ρ ∈ Metric.closedBall (2 + ρ.im * Complex.I) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : ρ - (2 + ρ.im * Complex.I) = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [Complex.ext_iff]
      constructor <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |ρ.re - 2| = 2 - ρ.re := by
      rw [abs_of_nonpos (by linarith [hρ.2.1, hρ.2.2])]
      ring
    rw [h2]
    linarith [hρ.2.1]
  exact divisor_nonneg_of_analyticOnNhd hA hρball

/-- A single `g`-divisor term is at most the whole finsum on a closed ball. -/
theorem divisor_single_le_finsum_zetaPoleRemoved {c : ℂ} {R : ℝ} {ρ : ℂ} :
    (MeromorphicOn.divisor zetaPoleRemoved (Metric.closedBall c R) ρ : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) u : ℤ) : ℝ) := by
  classical
  have hA : AnalyticOnNhd ℂ zetaPoleRemoved (Metric.closedBall c R) :=
    fun x _ => Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hfin : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R)).support.Finite :=
    (MeromorphicOn.divisor zetaPoleRemoved
      (Metric.closedBall c R)).finiteSupport (isCompact_closedBall _ _)
  have hnn : ∀ u ∈ hfin.toFinset, (0 : ℝ) ≤
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R) u : ℝ) := by
    intro u hu
    have hu2 : u ∈ (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R)).support := (Set.Finite.mem_toFinset hfin).mp hu
    have huBall : u ∈ Metric.closedBall c R :=
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R)).supportWithinDomain hu2
    exact_mod_cast divisor_nonneg_of_analyticOnNhd hA huBall
  have hsum : (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) u)
        = ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) u := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    intro x hx
    exact (Set.Finite.mem_toFinset hfin).mpr hx
  have hle : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R) ρ
      ≤ ∑ u ∈ hfin.toFinset, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c R) u := by
    by_cases hmem : ρ ∈ hfin.toFinset
    · exact Finset.single_le_sum (fun u hu => by exact_mod_cast hnn u hu) hmem
    · have h0 : MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) ρ = 0 := by
        by_contra hne
        exact hmem ((Set.Finite.mem_toFinset hfin).mpr (Function.mem_support.mpr hne))
      rw [h0]
      exact Finset.sum_nonneg (fun u hu => by exact_mod_cast hnn u hu)
  calc (MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) ρ : ℝ)
      ≤ ((∑ u ∈ hfin.toFinset, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) u : ℤ) : ℝ) := by exact_mod_cast hle
    _ = ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c R) u : ℤ) : ℝ) := by rw [hsum]

/-- The ζ multiplicity bound: `m_ρ ≪ log (|γ| + 2)`. -/
theorem zetaZeroMultiplicity_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ : ℂ, ρ ∈ LZeros (1 : DirichletCharacter ℂ 1) →
      (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ : ℝ) ≤
        K * Real.log (|ρ.im| + 2) := by
  obtain ⟨K, hK, hcount⟩ := zetaPoleRemoved_interval_zero_count
  refine ⟨K, hK, fun ρ hρ => ?_⟩
  calc (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ : ℝ)
      = (MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + ρ.im * Complex.I) 2) ρ : ℝ) := by
        rw [zetaLZeroMultiplicity_eq_divisor_ball hρ]
    _ ≤ ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + ρ.im * Complex.I) 2) u : ℤ) : ℝ) :=
        divisor_single_le_finsum_zetaPoleRemoved
    _ ≤ K * Real.log (|ρ.im| + 2) := hcount ρ.im

/-! ## Stage 2: per-term norms at level 1 (under GRH) -/

/-- Under GRH, the norm of one multiplicity-weighted ζ summand. -/
theorem zeroMultTerm_norm_zeta (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 0 < x)
    (ρ : LZeros (1 : DirichletCharacter ℂ 1)) :
    ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ =
      (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x /
        (‖ρ.1‖ * ‖ρ.1 + 1‖) := by
  have hm := zetaLZeroMultiplicity_nonneg ρ.2
  have hmR : (0 : ℝ) ≤ (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) := by
    exact_mod_cast hm
  have hnorm : ‖(LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℂ)‖ =
      (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) := by
    rw [show (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℂ) =
        ((LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) : ℂ)
        by norm_cast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmR]
  unfold zeroSumMultTerm
  rw [mul_div_assoc, norm_mul,
    zeroTerm_norm_gen (1 : DirichletCharacter ℂ 1) hGRH hx ρ, hnorm]
  ring

/-- For `|Im ρ| ≥ 1`, the multiplicity-weighted ζ summand has norm
`≤ m_ρ · √x / |Im ρ|²`. -/
theorem zeroMultTerm_norm_le_zeta (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 1 ≤ x)
    {ρ : LZeros (1 : DirichletCharacter ℂ 1)} (hρ : 1 ≤ |ρ.1.im|) :
    ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ ≤
      (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x /
        |ρ.1.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hprod : |ρ.1.im| ^ 2 ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := by
    have h1 : |ρ.1.im| ≤ ‖ρ.1‖ := Complex.abs_im_le_norm _
    have h2 : |ρ.1.im| ≤ ‖ρ.1 + 1‖ := by
      have h := Complex.abs_im_le_norm (ρ.1 + 1)
      rwa [Complex.add_im, Complex.one_im, add_zero] at h
    calc |ρ.1.im| ^ 2 = |ρ.1.im| * |ρ.1.im| := by rw [pow_two]
      _ ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hm0 : (0 : ℝ) ≤
      (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x :=
    mul_nonneg (by exact_mod_cast zetaLZeroMultiplicity_nonneg ρ.2)
      (Real.sqrt_nonneg x)
  rw [zeroMultTerm_norm_zeta hGRH hx0 ρ]
  calc (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x /
          (‖ρ.1‖ * ‖ρ.1 + 1‖)
      = ((LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x) /
          (‖ρ.1‖ * ‖ρ.1 + 1‖) := by ring
    _ ≤ ((LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1 : ℝ) * Real.sqrt x) /
          |ρ.1.im| ^ 2 :=
        div_le_div_of_nonneg_left hm0 (pow_pos (by linarith) 2) hprod

/-! ## Stage 3: the dyadic sum bound -/

/-- The corrected ζ zero-sum gap, under GRH: the multiplicity-weighted
zero sum for ζ is `≪ √x·(log x + 1)²`. This discharges
`zetaZeroSumMultiplicityBoundGapCorrected` (def in `ZetaRectangle.lean`).
Route: the dyadic-block argument of
`Multiplicity.zeroSumMultiplicityBoundGap_of_GRH`, replayed at level 1
with `L := log x + 1` in place of `log (N·x)`; the `log 2 ≤ L` step
replaces the `χ ≠ 1` proof's `log 2 ≤ log (N·x)` (which used `N ≥ 2`). -/
theorem zetaZeroSumMultiplicityBoundGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
    zetaZeroSumMultiplicityBoundGapCorrected := by
  show ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
    ‖∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
        zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ ≤
      C * Real.sqrt x * (Real.log x + 1) ^ 2
  obtain ⟨CN, hCN, hcount⟩ := zeroCount_bound (1 : DirichletCharacter ℂ 1)
  obtain ⟨KM, hKM, hmult⟩ := zetaZeroMultiplicity_bound
  have : Fintype ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) 0) :=
    (zeroBlockGen_finite (1 : DirichletCharacter ℂ 1) 0).fintype
  set S₀ : ℝ := ∑ ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) 0),
    (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1.1 : ℝ) *
      (‖ρ.1.1‖ * ‖ρ.1.1 + 1‖)⁻¹ with hS₀
  have hS₀0 : 0 ≤ S₀ := by
    apply Finset.sum_nonneg
    intro ρ _
    exact mul_nonneg
      (by exact_mod_cast zetaLZeroMultiplicity_nonneg ρ.1.2) (by positivity)
  refine ⟨56 * CN * KM + 2 * S₀, ?_, ?_⟩
  · exact add_nonneg (by positivity) (by linarith [hS₀0])
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlogx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  -- `L := log x + 1` plays the role of `log (N·x)` in the `χ ≠ 1` proof.
  have hL0 : (0 : ℝ) ≤ Real.log x + 1 := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x + 1 := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ Real.log x + 1 := by
    have h1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  -- the dyadic blocks partition `LZeros 1`
  have hpart : ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
      ∃! k, ρ ∈ zeroBlockGen (1 : DirichletCharacter ℂ 1) k := by
    intro ρ
    refine ⟨zeroBlockIdxGen (1 : DirichletCharacter ℂ 1) ρ, rfl, ?_⟩
    intro j hj
    exact hj.symm
  -- block 0: exact value `√x * S₀`
  have hblock0 : ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) 0),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ = Real.sqrt x * S₀ := by
    rw [tsum_fintype, hS₀, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [zeroMultTerm_norm_zeta hGRH hx0 ρ.1, div_eq_mul_inv]
    ring
  -- block k ≥ 1
  have hblockk : ∀ k : ℕ, k ≠ 0 →
      ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ ≤
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k) := by
    intro k hk
    have : Fintype ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) :=
      (zeroBlockGen_finite (1 : DirichletCharacter ℂ 1) k).fintype
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)
        = 2 / (2 : ℝ) ^ k := by
      rw [pow_succ]
      exact mul_div_mul_left 2 ((2 : ℝ) ^ k) h2k
    have hlog1 : Real.log (((1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))
        = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Nat.cast_one, one_mul, Real.log_pow]
      simp only [Nat.cast_add, Nat.cast_one]
    have hcard : (Fintype.card ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) : ℝ) ≤
        CN * (2 : ℝ) ^ (k + 1) *
          (Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) := by
      calc (Fintype.card ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) : ℝ)
          ≤ CN * (2 : ℝ) ^ (k + 1) *
              Real.log (((1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) :=
            zeroBlockGen_card_le (1 : DirichletCharacter ℂ 1) hCN hcount k
        _ = CN * (2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * Real.log 2) := by rw [hlog1]
        _ ≤ CN * (2 : ℝ) ^ (k + 1) *
              (Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL0)
              (mul_nonneg hCN (pow_nonneg (by norm_num) _))
    have hterm : ∀ ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ ≤
          (KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      intro ρ
      have him : (2 : ℝ) ^ k ≤ |ρ.1.1.im| :=
        (zeroBlockIdxGen_im_bounds (1 : DirichletCharacter ℂ 1) hk ρ.2).1
      have h1 : (1 : ℝ) ≤ |ρ.1.1.im| := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc (1 : ℝ) = (2 : ℝ) ^ 0 := by simp
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ |ρ.1.1.im| := him
      have hmultρ : (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1.1 : ℝ) ≤
          KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2) := by
        have h1' := hmult ρ.1.1 ρ.1.2
        have hlt : |ρ.1.1.im| < (2 : ℝ) ^ (k + 1) :=
          zeroBlockGen_im_lt (1 : DirichletCharacter ℂ 1) ρ.2
        have h2k2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by
          rw [← pow_succ]
        have hle2 : |ρ.1.1.im| + 2 ≤ (2 : ℝ) ^ (k + 2) := by
          calc |ρ.1.1.im| + 2 ≤ (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) :=
                add_le_add hlt.le h2k1
            _ = (2 : ℝ) ^ (k + 2) := by rw [h2k2]; ring
        have hlogγ : Real.log (|ρ.1.1.im| + 2) ≤
            Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2 := by
          calc Real.log (|ρ.1.1.im| + 2)
              ≤ Real.log ((2 : ℝ) ^ (k + 2)) := by
                apply Real.log_le_log (by positivity)
                exact hle2
            _ = ((k : ℝ) + 2) * Real.log 2 := by
                rw [Real.log_pow]
                simp only [Nat.cast_add, Nat.cast_ofNat]
            _ ≤ Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2 :=
                le_add_of_nonneg_left hL0
        exact le_trans h1' (mul_le_mul_of_nonneg_left hlogγ hKM)
      calc ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖
          ≤ (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1.1 : ℝ) * Real.sqrt x /
              |ρ.1.1.im| ^ 2 :=
            zeroMultTerm_norm_le_zeta hGRH hx h1
        _ = (LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ.1.1 : ℝ) *
              (Real.sqrt x / |ρ.1.1.im| ^ 2) := by rw [mul_div_assoc]
        _ ≤ (KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              (Real.sqrt x / |ρ.1.1.im| ^ 2) := by
            apply mul_le_mul_of_nonneg_right hmultρ
            exact div_nonneg hsqrt (pow_nonneg (abs_nonneg _) _)
        _ ≤ (KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
            apply mul_le_mul_of_nonneg_left _ (by
              apply mul_nonneg hKM
              exact add_nonneg hL0 (mul_nonneg (by positivity) hlog2pos.le))
            apply div_le_div_of_nonneg_left hsqrt _ _
            · exact mul_pos (pow_pos (by norm_num) k) (pow_pos (by norm_num) k)
            · calc (2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ |ρ.1.1.im| * |ρ.1.1.im| :=
                    mul_le_mul him him (by positivity) (abs_nonneg _)
                _ = |ρ.1.1.im| ^ 2 := by rw [pow_two]
        _ = (KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [mul_div_assoc]
    rw [tsum_fintype]
    calc ∑ ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖
        ≤ (Fintype.card ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) : ℝ) *
            ((KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          have h := Finset.sum_le_card_nsmul Finset.univ
            (fun ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) =>
              ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖)
            ((KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) (fun ρ _ => hterm ρ)
          rwa [Finset.card_univ, nsmul_eq_mul] at h
      _ ≤ (CN * (2 : ℝ) ^ (k + 1) *
              (Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2)) *
            ((KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_right _ (by
            apply div_nonneg
            · exact mul_nonneg (mul_nonneg hKM
                (add_nonneg hL0 (mul_nonneg (by positivity) hlog2pos.le))) hsqrt
            · positivity)
          exact hcard
      _ = (Real.sqrt x * CN * KM * 2) *
            (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k) := by
          have hreg : (CN * (2 : ℝ) ^ (k + 1) *
                (Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2)) *
                ((KM * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
                  Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k))
              = (Real.sqrt x * CN * KM *
                  ((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                    (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2))) *
                  ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
            field_simp
          have hconv : (Real.sqrt x * CN * KM *
                ((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                  (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2))) *
                (2 / (2 : ℝ) ^ k)
              = (Real.sqrt x * CN * KM * 2) *
                (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                  (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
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
      (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
        (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
        ((1 : ℝ) / 2) ^ k)) := by
    have hsplit : (fun k : ℕ => (Real.sqrt x * CN * KM * 2) *
          (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k))
        = (fun k : ℕ => (Real.sqrt x * CN * KM * 2 *
              ((Real.log x + 1) ^ 2 + 3 * (Real.log x + 1) * Real.log 2 +
                2 * (Real.log 2) ^ 2)) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * KM * 2 *
              (2 * (Real.log x + 1) * Real.log 2 + 3 * (Real.log 2) ^ 2)) *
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
          (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)) :=
    (hgeom.mul_left _).add hg2
  have hg0 : ∀ k : ℕ, (0 : ℝ) ≤ (Real.sqrt x * CN * KM * 2) *
      (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
        (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
        ((1 : ℝ) / 2) ^ k) := by
    intro k
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg hsqrt hCN) hKM) (by norm_num)
    · apply mul_nonneg
      · exact mul_nonneg (add_nonneg hL0 (mul_nonneg (by positivity) hlog2pos.le))
          (add_nonneg hL0 (mul_nonneg (by positivity) hlog2pos.le))
      · positivity
  have hle : ∀ k : ℕ, (∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖)
      ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * KM * 2) *
          (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hblock0]
      simp only [pow_zero, mul_one]
      apply le_add_of_nonneg_right
      simpa using hg0 0
    · have hb := hblockk k hk
      calc (∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
              ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖)
          ≤ (Real.sqrt x * CN * KM * 2) *
              (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k) := hb
        _ ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * KM * 2) *
              (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k) := by
          apply le_add_of_nonneg_left
          positivity
  have hblock_summable : Summable (fun k : ℕ =>
      ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖) :=
    Summable.of_nonneg_of_le
      (fun k => tsum_nonneg (fun ρ => norm_nonneg _)) hle hg_summable
  -- absolute convergence, via the partition
  have hnorm_summable : Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖) := by
    refine (summable_partition (fun ρ => norm_nonneg _) hpart).mpr ⟨?_, ?_⟩
    · intro k
      have : Fintype ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k) :=
        (zeroBlockGen_finite (1 : DirichletCharacter ℂ 1) k).fintype
      exact Summable.of_finite
    · exact hblock_summable
  have hsum_f : Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) :=
    Summable.of_norm hnorm_summable
  refine ⟨hsum_f, ?_⟩
  -- the value of the norm sum, by blocks
  have htsum : (∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖)
      = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
          ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ := by
    have hsig : Summable (fun y : (Σ k, ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k)) =>
        ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x
          ((Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart) y)‖) :=
      (Equiv.summable_iff
        (Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart)).mpr
        hnorm_summable
    have hfib : ∀ k : ℕ, (∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
          ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x
            ((Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart) ⟨k, ρ⟩)‖)
        = ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ := by
      intro k
      apply tsum_congr
      intro ρ
      rfl
    calc (∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖)
        = ∑' y : (Σ k, ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k)),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x
              ((Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart) y)‖ :=
          (Equiv.tsum_eq (Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart)
            _).symm
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x
              ((Set.sigmaEquiv (zeroBlockGen (1 : DirichletCharacter ℂ 1)) hpart)
                ⟨k, ρ⟩)‖ :=
          Summable.tsum_sigma hsig
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
            ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ := by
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
          (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)))
      = Real.sqrt x * (2 * S₀ + CN * KM * (4 * (Real.log x + 1) ^ 2 +
          20 * (Real.log x + 1) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := by
    have hs1 : Summable (fun k : ℕ => ((Real.log x + 1) ^ 2 +
          3 * (Real.log x + 1) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
          ((1 : ℝ) / 2) ^ k) :=
      hgeom.mul_left _
    have hs2 : Summable (fun k : ℕ => (2 * (Real.log x + 1) * Real.log 2 +
          3 * (Real.log 2) ^ 2) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) :=
      hsum_k.mul_left _
    have hs3 : Summable (fun k : ℕ => (Real.log 2) ^ 2 *
          ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) :=
      hsum_k2.mul_left _
    have hsplit_form : (fun k : ℕ => ((Real.log x + 1 + ((k : ℝ) + 1) *
            Real.log 2) * (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
            ((1 : ℝ) / 2) ^ k)
        = (fun k : ℕ => ((Real.log x + 1) ^ 2 +
              3 * (Real.log x + 1) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
              ((1 : ℝ) / 2) ^ k +
            (2 * (Real.log x + 1) * Real.log 2 + 3 * (Real.log 2) ^ 2) *
              ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) := by
      funext k; ring
    have hform_sum : Summable (fun k : ℕ => ((Real.log x + 1 +
            ((k : ℝ) + 1) * Real.log 2) * (Real.log x + 1 +
            ((k : ℝ) + 2) * Real.log 2)) * ((1 : ℝ) / 2) ^ k) := by
      rw [hsplit_form]
      exact (hs1.add hs2).add hs3
    have hform : (∑' k : ℕ, ((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
            (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) * ((1 : ℝ) / 2) ^ k)
        = 2 * (Real.log x + 1) ^ 2 + 10 * (Real.log x + 1) * Real.log 2 +
            16 * (Real.log 2) ^ 2 := by
      rw [hsplit_form]
      calc (∑' k : ℕ, (((Real.log x + 1) ^ 2 +
              3 * (Real.log x + 1) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
              ((1 : ℝ) / 2) ^ k +
            (2 * (Real.log x + 1) * Real.log 2 + 3 * (Real.log 2) ^ 2) *
              ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)))
          = (∑' k : ℕ, ((Real.log x + 1) ^ 2 +
                3 * (Real.log x + 1) * Real.log 2 + 2 * (Real.log 2) ^ 2) *
                ((1 : ℝ) / 2) ^ k) +
              (∑' k : ℕ, (2 * (Real.log x + 1) * Real.log 2 +
                3 * (Real.log 2) ^ 2) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) +
              (∑' k : ℕ, (Real.log 2) ^ 2 * ((k : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ k)) := by
            rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
        _ = ((Real.log x + 1) ^ 2 +
              3 * (Real.log x + 1) * Real.log 2 + 2 * (Real.log 2) ^ 2) * 2 +
              (2 * (Real.log x + 1) * Real.log 2 + 3 * (Real.log 2) ^ 2) * 2 +
              (Real.log 2) ^ 2 * 6 := by
            rw [Summable.tsum_mul_left _ hgeom, Summable.tsum_mul_left _ hsum_k,
              Summable.tsum_mul_left _ hsum_k2, hgeom2, hkgeom, hk2geom]
        _ = 2 * (Real.log x + 1) ^ 2 + 10 * (Real.log x + 1) * Real.log 2 +
              16 * (Real.log 2) ^ 2 := by ring
    calc (∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * KM * 2) *
            (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k)))
        = (∑' k : ℕ, (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k) +
            (∑' k : ℕ, (Real.sqrt x * CN * KM * 2) *
              (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
                (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
                ((1 : ℝ) / 2) ^ k)) :=
          Summable.tsum_add (hgeom.mul_left _) hg2
      _ = Real.sqrt x * S₀ * 2 +
            Real.sqrt x * CN * KM * 2 * (2 * (Real.log x + 1) ^ 2 +
              10 * (Real.log x + 1) * Real.log 2 + 16 * (Real.log 2) ^ 2) := by
          rw [Summable.tsum_mul_left (Real.sqrt x * S₀) hgeom, hgeom2,
            Summable.tsum_mul_left (Real.sqrt x * CN * KM * 2) hform_sum, hform]
      _ = Real.sqrt x * (2 * S₀ + CN * KM * (4 * (Real.log x + 1) ^ 2 +
            20 * (Real.log x + 1) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := by ring
  calc ‖∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
          zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖
      ≤ ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
          ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlockGen (1 : DirichletCharacter ℂ 1) k),
          ‖zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ.1‖ := htsum
    _ ≤ ∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * KM * 2) *
            (((Real.log x + 1 + ((k : ℝ) + 1) * Real.log 2) *
              (Real.log x + 1 + ((k : ℝ) + 2) * Real.log 2)) *
              ((1 : ℝ) / 2) ^ k)) :=
        Summable.tsum_le_tsum hle hblock_summable hg_summable
    _ = Real.sqrt x * (2 * S₀ + CN * KM * (4 * (Real.log x + 1) ^ 2 +
          20 * (Real.log x + 1) * Real.log 2 + 32 * (Real.log 2) ^ 2)) := hgsum
    _ ≤ (56 * CN * KM + 2 * S₀) * Real.sqrt x * (Real.log x + 1) ^ 2 := by
        have hLa : (Real.log x + 1) * Real.log 2 ≤ (Real.log x + 1) ^ 2 := by
          calc (Real.log x + 1) * Real.log 2
              ≤ (Real.log x + 1) * (Real.log x + 1) :=
                mul_le_mul_of_nonneg_left hlog2le hL0
            _ = (Real.log x + 1) ^ 2 := by rw [pow_two]
        have h2a : (Real.log 2) ^ 2 ≤ (Real.log x + 1) ^ 2 :=
          pow_le_pow_left₀ hlog2pos.le hlog2le 2
        have hS : Real.sqrt x * (2 * S₀) ≤
            (2 * S₀) * Real.sqrt x * (Real.log x + 1) ^ 2 := by
          calc Real.sqrt x * (2 * S₀)
              = (2 * S₀) * Real.sqrt x * 1 := by ring
            _ ≤ (2 * S₀) * Real.sqrt x * (Real.log x + 1) ^ 2 := by
                apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [hS₀0]) hsqrt)
                calc (1 : ℝ) = 1 ^ 2 := by norm_num
                  _ ≤ (Real.log x + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hL1 2
        calc Real.sqrt x * (2 * S₀ + CN * KM * (4 * (Real.log x + 1) ^ 2 +
                20 * (Real.log x + 1) * Real.log 2 + 32 * (Real.log 2) ^ 2))
            ≤ Real.sqrt x * (2 * S₀ + CN * KM * (56 * (Real.log x + 1) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ hsqrt
              apply add_le_add le_rfl
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCN hKM)
              linarith [hLa, h2a]
          _ = (56 * CN * KM) * Real.sqrt x * (Real.log x + 1) ^ 2 +
                Real.sqrt x * (2 * S₀) := by ring
          _ ≤ (56 * CN * KM) * Real.sqrt x * (Real.log x + 1) ^ 2 +
                (2 * S₀) * Real.sqrt x * (Real.log x + 1) ^ 2 := add_le_add le_rfl hS
          _ = (56 * CN * KM + 2 * S₀) * Real.sqrt x * (Real.log x + 1) ^ 2 := by ring

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.zetaZeroMultiplicity_bound
#print axioms ExplicitFormulaCore.zeroMultTerm_norm_zeta
#print axioms ExplicitFormulaCore.zeroMultTerm_norm_le_zeta
#print axioms ExplicitFormulaCore.zetaZeroSumMultiplicityBoundGapCorrected_of_GRH
