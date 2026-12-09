import ExplicitFormulaCore.GoodHeight
import ExplicitFormulaCore.ZetaAssembly
import ExplicitFormulaCore.ZetaZeroAvoiding
import ExplicitFormulaCore.ZetaZeroCounting
import ExplicitFormulaCore.LeftHalfPlane

open scoped Topology
open scoped ComplexConjugate

/-!
# The log-derivative bound at a good height, for ζ (3CORE-3, B3 burner)

Target: `zetaLogDerivBoundAtGoodHeight` — the exact statement from the
task: for every `K ≥ 0` there is `C ≥ 0` such that for all `T ≥ 1` with
ordinate gap `1/((K+1)·log (T+2))` against every `ρ : LZeros 1`, and all
`σ ∈ [-(T+1/2), 2]`, `‖(L'/L)(σ ± iT)‖ ≤ C·(log (T+2))²` for
`L = LFunction (1 : DirichletCharacter ℂ 1)` (i.e. ζ).

Route: mirror `GoodHeight.lean` (`logDerivBoundAtGoodHeight_of_primitive`)
with `g = zetaPoleRemoved` in place of `L`, then transfer to ζ.
See `research/E-TRACE-3CORE3-ZGH.md` for the route analysis.

No `sorry`/`admit`/`axiom` in this file. No GRH anywhere.
-/

namespace ExplicitFormulaCore

/-- `1 ≤ log (T + 2)` for `T ≥ 1`, from `log 3 > 1` (`exp 1 < 3`).
This replaces `one_le_log_N_add_two` (which needs `N ≥ 2`). -/
lemma one_le_log_add_two {T : ℝ} (hT : 1 ≤ T) : (1 : ℝ) ≤ Real.log (T + 2) := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    have he : Real.exp 1 < 3 := by
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have h2 : Real.log 3 ≤ Real.log (T + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith [h1, h2]

/-- `log 2 < log (T + 2)` for `T ≥ 1`. -/
lemma log_two_lt_log_add_two {T : ℝ} (hT : 1 ≤ T) :
    Real.log 2 < Real.log (T + 2) := by
  apply Real.log_lt_log (by norm_num)
  linarith

/-- Bridge: `LFunction 1` is `riemannZeta`, as functions, hence as
log-derivatives. -/
lemma LFunction_one_logDeriv_eq (s : ℂ) :
    deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
      = deriv riemannZeta s / riemannZeta s := by
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- Nonvanishing of ζ at `Re ≥ 1` (Dirichlet series; the
`LFunction_ne_zero_of_one_le_re` disjunction is discharged by `s ≠ 1`). -/
lemma zeta_ne_zero_of_one_le_re {s : ℂ} (hs1 : s ≠ 1) (hs : (1 : ℝ) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr hs1) hs
  rwa [DirichletCharacter.LFunction_modOne_eq] at hL

/-- Nonvanishing of ζ in the left half-plane: via the functional equation
for `completedRiemannZeta`, `ξ̃(u) = ξ̃(1-u)` is nonzero (`Γℝ(1-u)` and
`ζ(1-u)` are nonzero at `Re ≥ 1`), and `ξ̃(u) = Γℝ(u)·ζ(u)` with
`Γℝ(u) ≠ 0` (here `Im u ≠ 0` replaces the positivity argument).
Mirror of `LFunction_ne_zero_of_left_half_plane` for ζ. -/
lemma zeta_ne_zero_of_left_half_plane {u : ℂ}
    (hu_re : u.re ≤ 0) (hu_im : u.im ≠ 0) :
    riemannZeta u ≠ 0 := by
  have hu0 : u ≠ 0 := by
    intro h
    apply hu_im
    rw [h]; simp
  have hv0 : (1 - u) ≠ 0 := by
    intro h
    have hre : (1 - u).re = 0 := by rw [h]; simp
    have hre2 : (1 - u).re = 1 - u.re := by simp
    rw [hre2] at hre
    linarith
  have hv_re : (1 - u).re = 1 - u.re := by simp
  have hΓv : Complex.Gammaℝ (1 - u) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hv_re]; linarith)
  have hv1 : (1 - u) ≠ 1 := by
    intro h
    exact hu0 (sub_eq_self.mp h)
  have hζv : riemannZeta (1 - u) ≠ 0 :=
    zeta_ne_zero_of_one_le_re hv1 (by rw [hv_re]; linarith)
  have hξv : completedRiemannZeta (1 - u) ≠ 0 := by
    have h := riemannZeta_def_of_ne_zero hv0
    rw [eq_div_iff hΓv] at h
    rw [mul_comm] at h
    rw [← h]
    exact mul_ne_zero hΓv hζv
  have hFE : completedRiemannZeta (1 - u) = completedRiemannZeta u :=
    completedRiemannZeta_one_sub u
  rw [hFE] at hξv
  have hΓu : Complex.Gammaℝ u ≠ 0 := by
    apply Gammaℝ_ne_zero_of_ne
    intro m
    exact ne_neg_nat_of_im_ne_zero (w := u / 2) (by
      have h1 : (u / 2).im = u.im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      rw [h1]
      exact div_ne_zero hu_im (by norm_num)) m
  have h := riemannZeta_def_of_ne_zero hu0
  rw [eq_div_iff hΓu] at h
  rw [mul_comm] at h
  rw [← h] at hξv
  exact fun hζ0 => hξv (by rw [hζ0, mul_zero])

/-- Nonvanishing of ζ at a good height in the strip: `s.re ∈ [0, 2]`,
`|s.im| = T ≥ 1`, ordinate gap `δ` against every nontrivial zero.
`Re s ≥ 1` is the Dirichlet-series region; `0 < Re s < 1` puts `s`
itself in `LZeros 1`, contradicting the gap; `Re s ≤ 0` is the
functional-equation nonvanishing above.
Mirror of `LFunction_ne_zero_of_good_height`. -/
lemma zeta_ne_zero_of_good_height
    {T K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hgap : ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
      (1 : ℝ) / ((K + 1) * Real.log (T + 2))
        ≤ |T - (|ρ.1.im|)|)
    {s : ℂ} (_hs0 : (0 : ℝ) ≤ s.re) (_hs2 : s.re ≤ 2) (hst : |s.im| = T) :
    riemannZeta s ≠ 0 := by
  have hδpos : (0 : ℝ) < 1 / ((K + 1) * Real.log (T + 2)) := by
    apply one_div_pos.mpr
    apply mul_pos (by linarith)
    apply Real.log_pos
    calc (1 : ℝ) < 3 := by norm_num
      _ ≤ T + 2 := by linarith
  intro h0
  by_cases h1 : (1 : ℝ) ≤ s.re
  · have hs1 : s ≠ 1 := by
      intro h
      rw [h] at hst
      simp at hst
      linarith
    exact (zeta_ne_zero_of_one_le_re hs1 h1) h0
  · push Not at h1
    by_cases h2 : (0 : ℝ) < s.re
    · have hmem : s ∈ LZeros (1 : DirichletCharacter ℂ 1) := by
        refine ⟨?_, h2, h1⟩
        rw [DirichletCharacter.LFunction_modOne_eq]
        exact h0
      have hg := hgap ⟨s, hmem⟩
      rw [hst, sub_self, abs_zero] at hg
      linarith [hδpos, hg]
    · push Not at h2
      have hle : s.re ≤ 0 := h2
      have him : s.im ≠ 0 := by
        intro him0
        rw [him0, abs_zero] at hst
        linarith
      exact (zeta_ne_zero_of_left_half_plane hle him) h0

/-- Nonvanishing of `g = zetaPoleRemoved` at a good height in the strip:
`g(1) = 1`, and for `s ≠ 1`, `g s = (s-1)·ζ s`. -/
lemma g_ne_zero_of_good_height
    {T K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hgap : ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
      (1 : ℝ) / ((K + 1) * Real.log (T + 2))
        ≤ |T - (|ρ.1.im|)|)
    {s : ℂ} (hs0 : (0 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) (hst : |s.im| = T) :
    zetaPoleRemoved s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, zetaPoleRemoved_one]
    norm_num
  · rw [zetaPoleRemoved_eq_of_ne_one hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1)
      (zeta_ne_zero_of_good_height hT hK hgap hs0 hs2 hst)

#print axioms one_le_log_add_two
#print axioms zeta_ne_zero_of_left_half_plane
#print axioms zeta_ne_zero_of_good_height
#print axioms g_ne_zero_of_good_height

/-- The sharp interval zero count for `g` at radius `5/2`: the
multiplicity-weighted number of `g`-zeros in the disc of radius `5/2`
about `2 + it` is `O(log (|t| + 2))`, with the same numerator constant
as the radius-`2` count and Jensen factor `log(6/5)`. -/
theorem zetaPoleRemoved_interval_zero_count_five_halves_exists :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
        ≤ K * Real.log (|t| + 2) := by
  refine ⟨(Real.log 11232 / Real.log 2 + 3) / Real.log (6 / 5), ?_, ?_⟩
  · apply div_nonneg _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
    have h1 : (0 : ℝ) ≤ Real.log 11232 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith [div_nonneg h1 h2.le]
  · intro t
    set X : ℝ := |t| + 2 with hXdef
    have hX2 : (2 : ℝ) ≤ X := by rw [hXdef]; linarith [abs_nonneg t]
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hlogX : Real.log 2 ≤ Real.log X :=
      Real.log_le_log (by norm_num) hX2
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogXpos : (0 : ℝ) < Real.log X := lt_of_lt_of_le hlog2pos hlogX
    set M : ℝ := 2808 * X ^ 3 with hMdef
    have hM1 : (1 : ℝ) ≤ M := by
      rw [hMdef]
      calc (1 : ℝ) ≤ 2808 * 8 := by norm_num
        _ ≤ 2808 * X ^ 3 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            calc (8 : ℝ) = 2 ^ 3 := by norm_num
              _ ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX2 3
    have hsup : ∀ z ∈ Metric.sphere (2 + t * Complex.I) 3,
        ‖zetaPoleRemoved z‖ ≤ M := by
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
      have hre2 : z.re ≤ 5 := by
        have h3 := le_abs_self (z.re - 2)
        linarith
      have him2 : |z.im| ≤ |t| + 3 := by
        calc |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
          _ ≤ |z.im - t| + |t| := abs_add_le _ _
          _ ≤ 3 + |t| := by linarith [him]
          _ = |t| + 3 := by ring
      have h52 : (5 / 2 : ℝ) ^ (5 / 2 : ℝ) ≤ 13 := by
        have h : (5 / 2 : ℝ) ^ (5 / 2 : ℝ) = (5 / 2) ^ 2 * Real.sqrt (5 / 2) := by
          have h1 : (5 / 2 : ℝ) ^ (5 / 2 : ℝ)
              = (5 / 2 : ℝ) ^ (2 : ℝ) * (5 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 2)]
            congr 1
            norm_num
          rw [h1, Real.rpow_two, ← Real.sqrt_eq_rpow]
        rw [h]
        have hsqrt : Real.sqrt (5 / 2) ≤ 2 := by
          calc Real.sqrt (5 / 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (5 / 2 : ℝ) ^ 2 * Real.sqrt (5 / 2)
            = (25 / 4) * Real.sqrt (5 / 2) := by norm_num
          _ ≤ (25 / 4) * 2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
          _ = 25 / 2 := by norm_num
          _ ≤ 13 := by norm_num
      by_cases hz2 : z.re ≤ 2
      · have hb := zetaPoleRemoved_norm_le_strip hre1 hz2
        have hbase : |z.im| + 2 ≤ (5 / 2) * X := by
          rw [hXdef]
          linarith [him2, abs_nonneg t]
        have hrpow : (|z.im| + 2) ^ (5 / 2 : ℝ) ≤ ((5 / 2) * X) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        have hXpow : X ^ (5 / 2 : ℝ) ≤ X ^ 3 := by
          rw [← Real.rpow_natCast X 3]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc ‖zetaPoleRemoved z‖ ≤ 216 * (|z.im| + 2) ^ (5 / 2 : ℝ) := hb
          _ ≤ 216 * (((5 / 2) * X) ^ (5 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by norm_num)
          _ = 216 * ((5 / 2 : ℝ) ^ (5 / 2 : ℝ) * X ^ (5 / 2 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 2) (by positivity : (0 : ℝ) ≤ X)]
          _ ≤ 216 * (13 * X ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul h52 hXpow (by positivity) (by positivity)
          _ = 2808 * X ^ 3 := by ring
          _ = M := rfl
      · push Not at hz2
        have hz1ne : z ≠ 1 := by
          intro h1
          rw [h1] at hz2
          norm_num at hz2
        have hζ : ‖riemannZeta z‖ ≤ Real.pi ^ 2 / 6 := by
          have h := LFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
            (by linarith : (2 : ℝ) ≤ z.re)
          rwa [DirichletCharacter.LFunction_modOne_eq] at h
        have hpre : ‖z - 1‖ ≤ 4 * X := by
          have hnorm := Complex.norm_le_abs_re_add_abs_im (z - 1)
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
            sub_zero] at hnorm
          calc ‖z - 1‖ ≤ |z.re - 1| + |z.im| := hnorm
            _ ≤ 4 + (|t| + 3) := by
                have h1 : |z.re - 1| ≤ 4 := by
                  rw [abs_le]
                  constructor <;> linarith
                linarith [him2]
            _ ≤ 4 * X := by rw [hXdef]; linarith [abs_nonneg t]
        calc ‖zetaPoleRemoved z‖
            = ‖z - 1‖ * ‖riemannZeta z‖ := by
              rw [zetaPoleRemoved_eq_of_ne_one hz1ne, norm_mul]
          _ ≤ (4 * X) * (Real.pi ^ 2 / 6) :=
              mul_le_mul hpre hζ (norm_nonneg _) (by positivity)
          _ ≤ (4 * X) * 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
                have h := Real.pi_lt_d2
                have hpos := Real.pi_pos
                nlinarith [h, hpos]
              exact hpi
          _ = 8 * X := by ring
          _ ≤ 8 * X ^ 3 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc X = X ^ 1 := by rw [pow_one]
                _ ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
          _ ≤ 2808 * X ^ 3 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              norm_num
          _ = M := rfl
    have hcount := divisor_sum_zetaPoleRemoved_le_of_sup_bound_five_halves (t := t) hM1 hsup
    have hlog4M : Real.log (4 * M) ≤ (Real.log 11232 / Real.log 2 + 3) * Real.log X := by
      have h4M : (4 : ℝ) * M = 11232 * X ^ 3 := by rw [hMdef]; ring
      rw [h4M, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      have h11232 : Real.log 11232 ≤ (Real.log 11232 / Real.log 2) * Real.log X := by
        have h1 : (0 : ℝ) ≤ Real.log 11232 / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by norm_num)) hlog2pos.le
        calc Real.log 11232 = (Real.log 11232 / Real.log 2) * Real.log 2 := by
              rw [div_mul_cancel₀ _ (ne_of_gt hlog2pos)]
          _ ≤ (Real.log 11232 / Real.log 2) * Real.log X :=
              mul_le_mul_of_nonneg_left hlogX h1
      calc Real.log 11232 + 3 * Real.log X
          ≤ (Real.log 11232 / Real.log 2) * Real.log X + 3 * Real.log X := by
            linarith [h11232]
        _ = (Real.log 11232 / Real.log 2 + 3) * Real.log X := by ring
    calc ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
        ≤ Real.log (4 * M) / Real.log (6 / 5) := hcount
      _ ≤ ((Real.log 11232 / Real.log 2 + 3) * Real.log X) / Real.log (6 / 5) :=
          div_le_div_of_nonneg_right hlog4M (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6 / 5))
      _ = ((Real.log 11232 / Real.log 2 + 3) / Real.log (6 / 5)) * Real.log X := by
          rw [div_mul_eq_mul_div]
      _ = ((Real.log 11232 / Real.log 2 + 3) / Real.log (6 / 5)) * Real.log (|t| + 2) := by
          rw [hXdef]

#print axioms zetaPoleRemoved_interval_zero_count_five_halves_exists

/-- Sup bound for `log ‖g‖` on the big circle `|ζ - (2+it)| = 5/2`, with
constant `15`: the strip case from `zetaPoleRemoved_norm_le_strip`, the
`Re > 2` case from the Dirichlet-series bound. Radius-`5/2` variant of
`g_log_le_of_convexity` (factor `7/4 → 9/4`); the constant is `15`
rather than `14` because `log(9/4) ≤ 1` (not `3/4`) and `log 2` is only
`> 0.693`. -/
theorem g_log_le_of_convexity_five_halves {t : ℝ} {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (2 + t * Complex.I) (5 / 2)) :
    Real.log ‖zetaPoleRemoved ζ‖ ≤ 15 * Real.log (|t| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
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
  have hXle : |ζ.im| + 2 ≤ (9 / 4) * (|t| + 2) := by
    have h2 := abs_nonneg t
    linarith [him2]
  by_cases hL0 : ‖zetaPoleRemoved ζ‖ = 0
  · rw [hL0, Real.log_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 15) hlogXpos.le
  · have hLpos : (0 : ℝ) < ‖zetaPoleRemoved ζ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
    by_cases hle : ζ.re ≤ 2
    · have hre1 : (-1 : ℝ) ≤ ζ.re := by
        have h3 := neg_abs_le (ζ.re - 2)
        linarith
      have hb := zetaPoleRemoved_norm_le_strip hre1 hle
      have hbase : (0:ℝ) < |ζ.im| + 2 := by linarith [abs_nonneg ζ.im]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log 216 + (5 / 2) * Real.log ((9 / 4) * (|t| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log (216 * (|ζ.im| + 2) ^ (5 / 2 : ℝ))
            = Real.log 216 + (5 / 2) * Real.log (|ζ.im| + 2) := by
          rw [Real.log_mul (by norm_num : (216:ℝ) ≠ 0)
            (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
        have h3 : Real.log (|ζ.im| + 2) ≤ Real.log ((9 / 4) * (|t| + 2)) :=
          Real.log_le_log hbase hXle
        linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5/2 by norm_num)]
      have h4 : Real.log ((9 / 4) * (|t| + 2))
          = Real.log (9 / 4) + Real.log (|t| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg t] : (0:ℝ) < |t| + 2).ne'
      have h216 := log_216_le
      have h94 : Real.log (9 / 4 : ℝ) ≤ 1 := by
        have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
          have h := Real.exp_one_gt_d9
          norm_num at h ⊢
          linarith
        have h2 := Real.log_le_log (show (0:ℝ) < 9 / 4 by norm_num) h1
        rwa [Real.log_exp] at h2
      have h2 := log_two_gt
      have key : (5.6 : ℝ) + (5 / 2) * (1 + Real.log (|t| + 2))
          ≤ 15 * Real.log (|t| + 2) := by
        nlinarith [hlogX, h2]
      linarith [hlog, h4, key]
    · push Not at hle
      have hb := zetaPoleRemoved_norm_le_of_two_le_re (by linarith : (2 : ℝ) ≤ ζ.re)
      have hζ1 : ζ ≠ 1 := by
        intro h
        rw [h] at hle
        simp at hle
      have hnorm1 : ‖ζ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ1)
      have hnorm1pos : (0 : ℝ) < ‖ζ - 1‖ :=
        lt_of_le_of_ne (norm_nonneg _) hnorm1.symm
      have hpre : ‖ζ - 1‖ ≤ 3 * (|t| + 2) := by
        have hnorm := Complex.norm_le_abs_re_add_abs_im (ζ - 1)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at hnorm
        calc ‖ζ - 1‖ ≤ |ζ.re - 1| + |ζ.im| := hnorm
          _ ≤ 7 / 2 + (|t| + 5 / 2) := by
              have hre2 : ζ.re ≤ 9 / 2 := by
                have h3 := le_abs_self (ζ.re - 2)
                linarith
              have h1 : |ζ.re - 1| ≤ 7 / 2 := by
                rw [abs_le]
                constructor <;> linarith
              linarith [him2]
          _ ≤ 3 * (|t| + 2) := by linarith [abs_nonneg t]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log (Real.pi ^ 2 / 6) + Real.log (3 * (|t| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log ((Real.pi ^ 2 / 6) * ‖ζ - 1‖)
            = Real.log (Real.pi ^ 2 / 6) + Real.log ‖ζ - 1‖ :=
          Real.log_mul (by positivity) hnorm1
        have h3 : Real.log ‖ζ - 1‖ ≤ Real.log (3 * (|t| + 2)) :=
          Real.log_le_log hnorm1pos hpre
        linarith [h1, h2, h3]
      have h4 : Real.log (3 * (|t| + 2))
          = Real.log 3 + Real.log (|t| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg t] : (0:ℝ) < |t| + 2).ne'
      have hpi := log_pi_sq_div_six_le
      have h3log : Real.log 3 ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
        linarith
      have h2 := log_two_gt
      have key : (1 : ℝ) + Real.log 3 + Real.log (|t| + 2)
          ≤ 15 * Real.log (|t| + 2) := by
        nlinarith [hlogX, h2, h3log]
      linarith [hlog, h4, key]

/-- `log ‖g‖` on the small circle `|ζ - s| = 1/2` is `≤ 15·log (|s.im|+2)`,
for `0 ≤ Re s ≤ 2`. Copy of `g_log_le_of_convexity_small` with the
`1/2 ≤ s.re` hypothesis weakened to `0 ≤ s.re` (the circle then reaches
`Re ζ = -1/2`, still inside the convexity strip `Re ≥ -1`). -/
theorem g_log_le_small_gap {s : ℂ} (hs1 : (0 : ℝ) ≤ s.re)
    (hs2 : s.re ≤ 2) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere s (1 / 2)) :
    Real.log ‖zetaPoleRemoved ζ‖ ≤ 15 * Real.log (|s.im| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg s.im]
  have hlogXpos : (0 : ℝ) < Real.log (|s.im| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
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
  have hXle : |ζ.im| + 2 ≤ (5 / 4) * (|s.im| + 2) := by
    have h2 := abs_nonneg s.im
    linarith [him2]
  by_cases hL0 : ‖zetaPoleRemoved ζ‖ = 0
  · rw [hL0, Real.log_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 15) hlogXpos.le
  · have hLpos : (0 : ℝ) < ‖zetaPoleRemoved ζ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
    by_cases hle : ζ.re ≤ 2
    · have hre1 : (-1 : ℝ) ≤ ζ.re := by
        have h3 := neg_abs_le (ζ.re - s.re)
        linarith
      have hb := zetaPoleRemoved_norm_le_strip hre1 hle
      have hbase : (0:ℝ) < |ζ.im| + 2 := by linarith [abs_nonneg ζ.im]
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log 216 + (5 / 2) * Real.log ((5 / 4) * (|s.im| + 2)) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log (216 * (|ζ.im| + 2) ^ (5 / 2 : ℝ))
            = Real.log 216 + (5 / 2) * Real.log (|ζ.im| + 2) := by
          rw [Real.log_mul (by norm_num : (216:ℝ) ≠ 0)
            (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
        have h3 : Real.log (|ζ.im| + 2) ≤ Real.log ((5 / 4) * (|s.im| + 2)) :=
          Real.log_le_log hbase hXle
        linarith [h1, h2, h3, mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5/2 by norm_num)]
      have h4 : Real.log ((5 / 4) * (|s.im| + 2))
          = Real.log (5 / 4) + Real.log (|s.im| + 2) :=
        Real.log_mul (by norm_num) (by linarith [abs_nonneg s.im] : (0:ℝ) < |s.im| + 2).ne'
      have h216 := log_216_le
      have h54 := log_54_le
      have h2 := log_two_gt
      have key : (5.6 : ℝ) + (5 / 2) * ((1 / 4) + Real.log (|s.im| + 2))
          ≤ 15 * Real.log (|s.im| + 2) := by
        nlinarith [hlogX, h2]
      linarith [hlog, h4, key]
    · push Not at hle
      have hb := zetaPoleRemoved_norm_le_of_two_le_re (by linarith : (2 : ℝ) ≤ ζ.re)
      have hζ1 : ζ ≠ 1 := by
        intro h
        rw [h] at hle
        simp at hle
      have hnorm1 : ‖ζ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζ1)
      have hnorm1pos : (0 : ℝ) < ‖ζ - 1‖ :=
        lt_of_le_of_ne (norm_nonneg _) hnorm1.symm
      have hpre : ‖ζ - 1‖ ≤ |s.im| + 2 := by
        have hnorm := Complex.norm_le_abs_re_add_abs_im (ζ - 1)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at hnorm
        calc ‖ζ - 1‖ ≤ |ζ.re - 1| + |ζ.im| := hnorm
          _ ≤ 3 / 2 + (|s.im| + 1 / 2) := by
              have hre2 : ζ.re ≤ 5 / 2 := by
                have h3 := le_abs_self (ζ.re - s.re)
                linarith
              have h1 : |ζ.re - 1| ≤ 3 / 2 := by
                rw [abs_le]
                constructor <;> linarith
              linarith [him2]
          _ = |s.im| + 2 := by ring
      have hlog : Real.log ‖zetaPoleRemoved ζ‖
          ≤ Real.log (Real.pi ^ 2 / 6) + Real.log (|s.im| + 2) := by
        have h1 := Real.log_le_log hLpos hb
        have h2 : Real.log ((Real.pi ^ 2 / 6) * ‖ζ - 1‖)
            = Real.log (Real.pi ^ 2 / 6) + Real.log ‖ζ - 1‖ :=
          Real.log_mul (by positivity) hnorm1
        have h3 : Real.log ‖ζ - 1‖ ≤ Real.log (|s.im| + 2) :=
          Real.log_le_log hnorm1pos hpre
        linarith [h1, h2, h3]
      have hpi := log_pi_sq_div_six_le
      have h2 := log_two_gt
      have key : (1 : ℝ) + Real.log (|s.im| + 2)
          ≤ 15 * Real.log (|s.im| + 2) := by
        nlinarith [hlogX, h2]
      linarith [hlog, key]

#print axioms g_log_le_of_convexity_five_halves
#print axioms g_log_le_small_gap

/-- The `∫ |log ‖g‖|` bound on the big circle `|ζ - (2+it)| = 5/2`:
`≤ 2π·32·log (|t|+2)`. Mirror of `integral_abs_log_LFunction_le_five_halves`
with `Csup = 15`; the centre term uses `log 4 = 2·log 2 ≤ 2·log (|t|+2)`
in place of the `log ≥ 1` absorption available for `N ≥ 2`. -/
lemma integral_abs_log_g_le_five_halves {t : ℝ} :
    ∫ θ in (0:ℝ)..(2 * Real.pi),
        |Real.log ‖zetaPoleRemoved
          (circleMap (2 + t * Complex.I) (5 / 2) θ)‖|
      ≤ 2 * Real.pi * 32 * Real.log (|t| + 2) := by
  have hlogX : Real.log 2 ≤ Real.log (|t| + 2) := by
    apply Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    linarith [abs_nonneg t]
  have hlogXpos : (0 : ℝ) < Real.log (|t| + 2) :=
    lt_of_lt_of_le (show (0:ℝ) < Real.log 2 by linarith [log_two_gt]) hlogX
  set c : ℂ := 2 + t * Complex.I with hcdef
  set g : ℝ → ℝ := fun θ => Real.log ‖zetaPoleRemoved (circleMap c (5 / 2) θ)‖ with hgdef
  have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c |(5 : ℝ) / 2|) := by
    rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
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
  have hLc : zetaPoleRemoved c ≠ 0 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    intro h0
    rw [hcdef] at h0
    rw [h0, norm_zero] at h
    norm_num at h
  have hAn2 : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall c (5 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have havg := AnalyticOnNhd.circleAverage_log_norm (show (5 : ℝ) / 2 ≠ 0 by norm_num)
    (f := zetaPoleRemoved) hAn hLc
  rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num] at havg
  rw [Real.circleAverage_def] at havg
  have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
        * Real.log ((5 / 2) * ‖c - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (5 / 2)) u = 0
    · simp [hDu]
    · have huCB : u ∈ Metric.closedBall c (5 / 2) := by
        have hsup : (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2))).support
            ⊆ Metric.closedBall c (5 / 2) :=
          (MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2))).supportWithinDomain
        apply hsup
        exact Function.mem_support.mpr hDu
      have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor zetaPoleRemoved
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
            have hDc : MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall c (5 / 2)) c = 0 := by
              have hmem : c ∈ Metric.closedBall c (5 / 2) := by
                rw [Metric.mem_closedBall, dist_self]; norm_num
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
              have hord : analyticOrderAt zetaPoleRemoved c = 0 :=
                (AnalyticAt.analyticOrderAt_eq_zero
                  (Differentiable.analyticAt differentiable_zetaPoleRemoved c)).mpr hLc
              rw [hord]
              simp
            exact hDu (by rw [← hcu]; exact hDc)
          · exact hpos'
        have hle1 : (1:ℝ) ≤ (5 / 2) / ‖c - u‖ := (one_le_div hpos').mpr hdist
        rw [div_eq_mul_inv] at hle1
        exact Real.log_nonneg hle1
      exact mul_nonneg (by exact_mod_cast hDnn) hlognn
  have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
      = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
          * Real.log ((5 / 2) * ‖c - u‖⁻¹))
        + Real.log ‖zetaPoleRemoved c‖) := by
    have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [smul_eq_mul] at havg
    have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
    rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
    exact h
  have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      max (g θ) 0 ≤ 15 * Real.log (|t| + 2) := by
    intro θ _
    have h1 : g θ ≤ 15 * Real.log (|t| + 2) := by
      have hmem : circleMap c (5 / 2) θ ∈ Metric.sphere c (5 / 2) :=
        circleMap_mem_sphere c (by norm_num : (0:ℝ) ≤ 5 / 2) θ
      have h2 := g_log_le_of_convexity_five_halves (t := t)
        (ζ := circleMap c (5 / 2) θ) (by rw [hcdef] at hmem ⊢; exact hmem)
      exact h2
    have h2 : (0 : ℝ) ≤ 15 * Real.log (|t| + 2) := mul_nonneg (by norm_num) hlogXpos.le
    exact max_le h1 h2
  have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
      ≤ 2 * Real.pi * (15 * Real.log (|t| + 2)) := by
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
  have hLcge : - Real.log ‖zetaPoleRemoved c‖ ≤ Real.log 4 := by
    have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
    have hpos : (0 : ℝ) < ‖zetaPoleRemoved c‖ := norm_pos_iff.mpr hLc
    have hle : Real.log (1 / 4 : ℝ) ≤ Real.log ‖zetaPoleRemoved c‖ :=
      Real.log_le_log (by norm_num) h
    rw [show Real.log (1 / 4 : ℝ) = - Real.log 4 by
      rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]] at hle
    linarith
  have hlog4le : Real.log 4 ≤ 2 * Real.log (|t| + 2) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_left hlogX (by norm_num)
  calc 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        - 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ((5 / 2) * ‖c - u‖⁻¹))
          + Real.log ‖zetaPoleRemoved c‖)
      ≤ 2 * (2 * Real.pi * (15 * Real.log (|t| + 2)))
        - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖ := by
        have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ((5 / 2) * ‖c - u‖⁻¹)) :=
          mul_nonneg (by positivity) hsum_nonneg
        linarith [hIntpos, hπsum]
    _ ≤ 2 * Real.pi * 32 * Real.log (|t| + 2) := by
          have h1 : - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖
              ≤ 2 * Real.pi * (2 * Real.log (|t| + 2)) := by
            calc - 2 * Real.pi * Real.log ‖zetaPoleRemoved c‖
                = (2 * Real.pi) * (- Real.log ‖zetaPoleRemoved c‖) := by ring
              _ ≤ (2 * Real.pi) * (2 * Real.log (|t| + 2)) :=
                  mul_le_mul_of_nonneg_left (le_trans hLcge hlog4le) (by positivity)
          have h5 : 2 * (2 * Real.pi * (15 * Real.log (|t| + 2)))
              = 2 * Real.pi * 30 * Real.log (|t| + 2) := by ring
          rw [h5]
          have h6 : 2 * Real.pi * 32 * Real.log (|t| + 2)
              = 2 * Real.pi * 30 * Real.log (|t| + 2)
                + 2 * Real.pi * (2 * Real.log (|t| + 2)) := by ring
          rw [h6]
          linarith [h1]

#print axioms integral_abs_log_g_le_five_halves

/-- Lower bound for `log ‖g(s)‖` at a good height, from Poisson–Jensen
on the radius-`5/2` disc about `2+it` (`t = s.im`, `|t| = T`): the
Poisson kernel is `≤ 9` there, so the average is `≥ -9` times the
`∫|log‖g‖|` bound; and every Blaschke factor is `≥ 2δ/9` (since
`|s - u| ≥ δ` for every zero `u` in the disc — ordinate gap for
nontrivial zeros, `Im u = 0` for trivial zeros, no zeros at `Re ≥ 1`),
so the zero sum is `≥ -log(9/(2δ)) · O(log T)`. The `log(1/δ)` costs
one extra `log T` factor, which is why the conclusion is `O(log² T)`.
Mirror of `log_LFunction_ge_of_poisson_gap`. -/
lemma log_g_ge_of_poisson_gap {K : ℝ} (hK : 0 ≤ K) :
    ∃ C4 : ℝ, 0 ≤ C4 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → |s.im| = T →
        - Real.log ‖zetaPoleRemoved s‖
          ≤ C4 * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Kcnt, hKcnt0, hKcount⟩ := zetaPoleRemoved_interval_zero_count_five_halves_exists
  refine ⟨9 * 32 + Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1), ?_, ?_⟩
  · apply add_nonneg
    · norm_num
    · apply mul_nonneg hKcnt0
      have h2 : (0 : ℝ) ≤ Real.log (9 / 2) := Real.log_nonneg (by norm_num)
      have h3 : (0 : ℝ) ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
      linarith [h2, h3]
  · intro T hT hgap s hs0 hs2 hst
    set L : ℝ := Real.log (T + 2) with hLdef
    set δ : ℝ := 1 / ((K + 1) * L) with hδdef
    set t : ℝ := s.im with htdef
    have hlog1 : (1 : ℝ) ≤ L := by
      rw [hLdef]
      exact one_le_log_add_two hT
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
    have hLsne : zetaPoleRemoved s ≠ 0 :=
      g_ne_zero_of_good_height hT hK hgap hs0 hs2 hst
    have hLcne : zetaPoleRemoved c ≠ 0 := by
      have h := zetaPoleRemoved_centre_norm_ge_quarter (t := t)
      rw [← hcdef] at h
      intro h0
      rw [h0, norm_zero] at h
      norm_num at h
    have hsball : s ∈ Metric.ball c (5 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hsc_lt
    have hAnalytic : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall c (5 / 2)) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
        c (5 / 2) := by
      have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
          (Metric.closedBall c |(5 : ℝ) / 2|) := by
        rw [show |(5 : ℝ) / 2| = 5 / 2 by norm_num]
        intro x _
        exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
      exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have hval := poissonJensen_value (R := 5 / 2) (by norm_num) hAnalytic hLcne
      (w := s) hsball hLsne
    have hPhi := re_poissonIntegralHol (R := 5 / 2) (by norm_num) hAnalytic (w := s) hsball
    rw [hPhi] at hval
    have hInt1 : CircleIntegrable
        ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖zetaPoleRemoved z‖))
        c (5 / 2) := circleIntegrable_re_kernel_mul (by norm_num) hsball hCirc
    have hInt2 : CircleIntegrable
        (fun z => -((9 : ℝ) * |Real.log ‖zetaPoleRemoved z‖|))
        c (5 / 2) := ((CircleIntegrable.abs hCirc).const_smul (a := 9)).neg
    have hmono : Real.circleAverage
          (fun z => -((9 : ℝ) * |Real.log ‖zetaPoleRemoved z‖|)) c (5 / 2)
        ≤ Real.circleAverage
          ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖zetaPoleRemoved z‖))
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
      show -((9 : ℝ) * |Real.log ‖zetaPoleRemoved ζ‖|)
        ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ * Real.log ‖zetaPoleRemoved ζ‖
      have h1' : (0 : ℝ) ≤ (Complex.re ∘ herglotzRieszKernel c s) ζ
            * Real.log ‖zetaPoleRemoved ζ‖
          + (Complex.re ∘ herglotzRieszKernel c s) ζ
            * |Real.log ‖zetaPoleRemoved ζ‖| := by
        have h := mul_nonneg hP0 (show (0 : ℝ) ≤ Real.log ‖zetaPoleRemoved ζ‖
            + |Real.log ‖zetaPoleRemoved ζ‖| by
          linarith [neg_abs_le (Real.log ‖zetaPoleRemoved ζ‖)])
        rwa [mul_add] at h
      have h2' : (0 : ℝ) ≤ (9 : ℝ) * |Real.log ‖zetaPoleRemoved ζ‖|
          - (Complex.re ∘ herglotzRieszKernel c s) ζ
            * |Real.log ‖zetaPoleRemoved ζ‖| := by
        have h := mul_nonneg (show (0 : ℝ) ≤ 9 - (Complex.re ∘ herglotzRieszKernel c s) ζ by
          linarith) (abs_nonneg (Real.log ‖zetaPoleRemoved ζ‖))
        rwa [sub_mul] at h
      linarith [h1', h2']
    have havg_abs : Real.circleAverage
          (fun z => |Real.log ‖zetaPoleRemoved z‖|) c (5 / 2)
        ≤ 32 * L := by
      have hIntAbs := integral_abs_log_g_le_five_halves (t := t)
      rw [hst, ← hLdef] at hIntAbs
      have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      have h := mul_le_mul_of_nonneg_left hIntAbs (inv_nonneg.mpr h2π.le)
      have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * 32 * L)
          = 32 * L := by
        rw [show (2 * Real.pi * 32 * L)
            = (2 * Real.pi) * (32 * L) from by ring,
          inv_mul_cancel_left₀ (ne_of_gt h2π)]
      rw [h2] at h
      rw [Real.circleAverage_def]
      simp only [smul_eq_mul]
      exact h
    have havg2 : Real.circleAverage
          (fun z => -((9 : ℝ) * |Real.log ‖zetaPoleRemoved z‖|)) c (5 / 2)
        = -((9 : ℝ) * Real.circleAverage
          (fun z => |Real.log ‖zetaPoleRemoved z‖|) c (5 / 2)) := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      simp only [smul_eq_mul, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
      ring
    have hPavg : -((9 : ℝ) * (32 * L))
        ≤ Real.circleAverage
          ((Complex.re ∘ herglotzRieszKernel c s) • (fun z => Real.log ‖zetaPoleRemoved z‖))
          c (5 / 2) := by
      have h3 : -((9 : ℝ) * (32 * L))
          ≤ -((9 : ℝ) * Real.circleAverage
            (fun z => |Real.log ‖zetaPoleRemoved z‖|) c (5 / 2)) := by
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_left havg_abs (by norm_num)
      rw [← havg2] at h3
      exact le_trans h3 hmono
    have huCB_of : ∀ u : ℂ, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2)) u ≠ 0 → u ∈ Metric.closedBall c (5 / 2) := by
      intro u hDu
      have hsup : (MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2))).support
          ⊆ Metric.closedBall c (5 / 2) :=
        (MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2))).supportWithinDomain
      apply hsup
      exact Function.mem_support.mpr hDu
    have hfu_of : ∀ u : ℂ, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2)) u ≠ 0 →
          zetaPoleRemoved u = 0 := by
      intro u hDu
      have huCB := huCB_of u hDu
      by_contra hne'
      have hord : analyticOrderAt zetaPoleRemoved u = 0 :=
        (AnalyticAt.analyticOrderAt_eq_zero (hAnalytic u huCB)).mpr hne'
      have hD0 : MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2)) u = 0 := by
        have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hAnalytic huCB
        rw [hord] at h
        simpa using h
      exact hDu hD0
    have hsu_ge : ∀ u : ℂ, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall c (5 / 2)) u ≠ 0 → δ ≤ ‖s - u‖ := by
      intro u hDu
      have hfu := hfu_of u hDu
      have him : |t - u.im| ≤ ‖s - u‖ := by
        have h := Complex.abs_im_le_norm (s - u)
        have hre : (s - u).im = t - u.im := by
          rw [Complex.sub_im, ← htdef]
        rwa [hre] at h
      have hζu : riemannZeta u = 0 := by
        by_cases hu1 : u = 1
        · rw [hu1, zetaPoleRemoved_one] at hfu
          norm_num at hfu
        · have h := zetaPoleRemoved_eq_of_ne_one hu1
          rw [h] at hfu
          exact (mul_eq_zero.mp hfu).resolve_left (sub_ne_zero.mpr hu1)
      by_cases hle1 : (1 : ℝ) ≤ u.re
      · have hu1 : u ≠ 1 := by
          intro h
          rw [h, zetaPoleRemoved_one] at hfu
          norm_num at hfu
        exact absurd hζu (zeta_ne_zero_of_one_le_re hu1 hle1)
      · push Not at hle1
        by_cases h0 : (0 : ℝ) < u.re
        · have hmem : u ∈ LZeros (1 : DirichletCharacter ℂ 1) := by
            refine ⟨?_, h0, hle1⟩
            rw [DirichletCharacter.LFunction_modOne_eq]
            exact hζu
          have hg := hgap ⟨u, hmem⟩
          have h2 : |T - (|u.im|)| ≤ |t - u.im| := by
            have h := abs_abs_sub_abs_le_abs_sub t u.im
            rwa [hst] at h
          linarith [hg, h2, him]
        · push Not at h0
          have him0 : u.im = 0 := by
            by_contra him'
            exact (zeta_ne_zero_of_left_half_plane h0 him') hζu
          rw [him0] at him
          have hT1 : (1 : ℝ) ≤ |t| := by rw [hst]; exact hT
          simp only [sub_zero] at him
          linarith [him, hT1, hδ1]
    have hB_ge : ∀ u : ℂ, MeromorphicOn.divisor zetaPoleRemoved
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
    have hfin : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (5 / 2))).support.Finite :=
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (5 / 2))).finiteSupport (isCompact_closedBall c (5 / 2))
    have hcnt : ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) ≤ Kcnt * L := by
      have h := hKcount t
      rw [hst, ← hLdef] at h
      exact h
    have hsum_ge : - Real.log (9 / (2 * δ)) * (Kcnt * L)
        ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ := by
      have hpt : ∀ u : ℂ, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)
          ≤ ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖ := by
        intro u
        by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u = 0
        · simp [hDu]
        · apply mul_le_mul_of_nonneg_left (hB_ge u hDu)
          have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u := by
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAnalytic (huCB_of u hDu)]
            simp
          exact_mod_cast hDnn
      have hfin_f : (fun u => ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)).support.Finite :=
        hfin.subset (by
          intro u hu
          rw [Function.mem_support] at hu
          rw [Function.mem_support]
          intro hDu0
          exact hu (by simp [hDu0]))
      have hfin_g : (fun u => ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)
            * Real.log ‖((5 / 2 : ℝ) : ℂ) * (s - u)
              / (((5 / 2 : ℝ) : ℂ) ^ 2 - conj (u - c) * (s - c))‖).support.Finite :=
        hfin.subset (by
          intro u hu
          rw [Function.mem_support] at hu
          rw [Function.mem_support]
          intro hDu0
          exact hu (by simp [hDu0]))
      have hsum_eq : (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
          = ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9) := by
        have h1 : (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
            = ∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9) :=
          finsum_eq_sum_of_support_subset _ (by
            intro u hu
            have hDu0 : MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall c (5 / 2)) u ≠ 0 := by
              intro h0
              exact (Function.mem_support.mp hu) (by simp [h0])
            exact hfin.mem_toFinset.mpr (Function.mem_support.mpr hDu0))
        have h2 : (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9))
            = (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ)) * Real.log (2 * δ / 9) := by
          rw [Finset.sum_mul]
        have h3 : (∑ u ∈ hfin.toFinset, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ))
            = ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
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
      calc - Real.log (9 / (2 * δ)) * (Kcnt * L)
          = Real.log (2 * δ / 9) * (Kcnt * L) := by
            rw [hlog_inv]
        _ ≤ Real.log (2 * δ / 9)
            * ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) :=
            mul_le_mul_of_nonpos_left hcnt hlog29
        _ = (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall c (5 / 2)) u : ℤ) : ℝ) * Real.log (2 * δ / 9)) := by
            rw [mul_comm (Real.log (2 * δ / 9)) _]
            exact hsum_eq.symm
        _ ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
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
    have hfin2 : - Real.log ‖zetaPoleRemoved s‖
        ≤ 9 * 32 * L + Real.log (9 / (2 * δ)) * (Kcnt * L) := by
      linarith [hval, hPavg, hsum_ge]
    calc - Real.log ‖zetaPoleRemoved s‖
        ≤ 9 * 32 * L + Real.log (9 / (2 * δ)) * (Kcnt * L) := hfin2
      _ ≤ 9 * 32 * L
          + (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kcnt * L) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right hlogδ (mul_nonneg hKcnt0 (by linarith : (0 : ℝ) ≤ L))) _
      _ ≤ (9 * 32 + Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1)) * L ^ 2 := by
          have hcoef : (0 : ℝ) ≤ 9 * 32 := by norm_num
          have h1 : 9 * 32 * L
              ≤ 9 * 32 * L ^ 2 := by
            calc 9 * 32 * L
                = (9 * 32) * L := by ring
              _ ≤ (9 * 32) * L ^ 2 := by
                  apply mul_le_mul_of_nonneg_left _ hcoef
                  calc L = L * 1 := by ring
                    _ ≤ L * L := mul_le_mul_of_nonneg_left hlog1 (by linarith)
                    _ = L ^ 2 := by ring
          have h2 : (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kcnt * L)
              ≤ Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 := by
            have hcoef2 : (0 : ℝ) ≤ Real.log (9 / 2) + Real.log (K + 1) := by
              have h2' : (0 : ℝ) ≤ Real.log (9 / 2) := Real.log_nonneg (by norm_num)
              have h3' : (0 : ℝ) ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
              linarith
            have hL2 : L ≤ L ^ 2 := by
              calc L = L * 1 := by ring
                _ ≤ L * L := mul_le_mul_of_nonneg_left hlog1 (by linarith)
                _ = L ^ 2 := by ring
            have hbound2 : (Real.log (9 / 2) + Real.log (K + 1)) * (Kcnt * L)
                ≤ (Real.log (9 / 2) + Real.log (K + 1)) * (Kcnt * L ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hKcnt0) hcoef2
            calc (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kcnt * L)
                = (Real.log (9 / 2) + Real.log (K + 1)) * (Kcnt * L) + Kcnt * L ^ 2 := by ring
              _ ≤ (Real.log (9 / 2) + Real.log (K + 1)) * (Kcnt * L ^ 2) + Kcnt * L ^ 2 :=
                  add_le_add_left hbound2 _
              _ = Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 := by ring
          calc 9 * 32 * L
                + (Real.log (9 / 2) + Real.log (K + 1) + L) * (Kcnt * L)
              ≤ 9 * 32 * L ^ 2
                  + Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1) * L ^ 2 :=
                add_le_add h1 h2
            _ = (9 * 32 + Kcnt * (Real.log (9 / 2) + Real.log (K + 1) + 1)) * L ^ 2 := by
                ring

#print axioms log_g_ge_of_poisson_gap

/-- Gap version of `integral_abs_log_g_small` (Stage 6): the
`∫ |log ‖g‖|` bound on the radius-`1/2` circle about `s`, with the GRH
lower bound replaced by `log_g_ge_of_poisson_gap` and the convexity
bound by `g_log_le_small_gap`. No `ε` remains: the cost of the
`log(1/δ)` is one extra `log` factor, so the conclusion is `O(log² T)`.
Mirror of `integral_abs_log_LFunction_small_gap`. -/
lemma integral_abs_log_g_small_gap {K : ℝ} (hK : 0 ≤ K) :
    ∃ C6 : ℝ, 0 ≤ C6 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {t : ℝ} {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → s.im = t → |t| = T →
        ∫ θ in (0:ℝ)..(2 * Real.pi),
            |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|
          ≤ C6 * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨C4, hC40, hC4⟩ := log_g_ge_of_poisson_gap hK
  refine ⟨4 * Real.pi * 15 + 2 * Real.pi * C4, ?_, ?_⟩
  · apply add_nonneg
    · exact mul_nonneg (by positivity) (by norm_num)
    · exact mul_nonneg (by positivity) hC40
  · intro T hT hgap t s hs1 hs2 hst hstT
    have hlog1 : (1 : ℝ) ≤ Real.log (|t| + 2) := by
      have h1 : (1 : ℝ) ≤ |t| := by rw [hstT]; exact hT
      exact one_le_log_add_two h1
    have hstT' : |s.im| = T := by
      rw [hst]
      exact hstT
    have hLsne : zetaPoleRemoved s ≠ 0 :=
      g_ne_zero_of_good_height hT hK hgap hs1 hs2 hstT'
    have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hAn2 : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    set g : ℝ → ℝ := fun θ => Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ with hgdef
    have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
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
    have havg := AnalyticOnNhd.circleAverage_log_norm (show (1 : ℝ) / 2 ≠ 0 by norm_num)
      (f := zetaPoleRemoved) hAn hLsne
    rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at havg
    rw [Real.circleAverage_def] at havg
    have hIntg : (∫ θ in (0:ℝ)..(2 * Real.pi), g θ)
        = 2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖zetaPoleRemoved s‖) := by
      have h2π : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      rw [smul_eq_mul] at havg
      have h := congrArg (fun x : ℝ => (2 * Real.pi) * x) havg
      rw [← mul_assoc, mul_inv_cancel₀ h2π, one_mul] at h
      exact h
    have hsum_nonneg : (0:ℝ) ≤ ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
          * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹) := by
      apply finsum_nonneg
      intro u
      by_cases hDu : MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall s (1 / 2)) u = 0
      · simp [hDu]
      · have huCB : u ∈ Metric.closedBall s (1 / 2) := by
          have hsup : (MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))).support
              ⊆ Metric.closedBall s (1 / 2) :=
            (MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))).supportWithinDomain
          apply hsup
          exact Function.mem_support.mpr hDu
        have hDnn : (0:ℤ) ≤ MeromorphicOn.divisor zetaPoleRemoved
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
              have hDs : MeromorphicOn.divisor zetaPoleRemoved
                  (Metric.closedBall s (1 / 2)) s = 0 := by
                have hmem : s ∈ Metric.closedBall s (1 / 2) := by
                  rw [Metric.mem_closedBall, dist_self]; norm_num
                rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn2 hmem]
                have hord : analyticOrderAt zetaPoleRemoved s = 0 :=
                  (AnalyticAt.analyticOrderAt_eq_zero
                    (Differentiable.analyticAt differentiable_zetaPoleRemoved s)).mpr hLsne
                rw [hord]
                simp
              exact hDu (by rw [← hsu]; exact hDs)
            · exact hpos
          have hle1 : (1:ℝ) ≤ (1 / 2 : ℝ) / ‖s - u‖ := (one_le_div hpos).mpr hdist
          rw [div_eq_mul_inv] at hle1
          exact Real.log_nonneg hle1
        exact mul_nonneg (by exact_mod_cast hDnn) hlognn
    have hpos_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        max (g θ) 0 ≤ 15 * Real.log (|t| + 2) := by
      intro θ _
      have h1 : g θ ≤ 15 * Real.log (|t| + 2) := by
        have hmem : circleMap s (1 / 2) θ ∈ Metric.sphere s (1 / 2) :=
          circleMap_mem_sphere s (by norm_num : (0:ℝ) ≤ 1 / 2) θ
        have h2 := g_log_le_small_gap hs1 hs2 (ζ := circleMap s (1 / 2) θ) hmem
        rw [hst] at h2
        exact h2
      have h2 : (0 : ℝ) ≤ 15 * Real.log (|t| + 2) := mul_nonneg (by norm_num) (by linarith)
      exact max_le h1 h2
    have hIntpos : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 2 * Real.pi * (15 * Real.log (|t| + 2)) := by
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
    have hlog1T : (1 : ℝ) ≤ Real.log (T + 2) := one_le_log_add_two hT
    have hL2T : Real.log (T + 2) ≤ (Real.log (T + 2)) ^ 2 := by
      calc Real.log (T + 2) = Real.log (T + 2) * 1 := by ring
        _ ≤ Real.log (T + 2) * Real.log (T + 2) :=
            mul_le_mul_of_nonneg_left hlog1T (by linarith)
        _ = (Real.log (T + 2)) ^ 2 := by ring
    have hIntposT : (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 2 * Real.pi * (15 * Real.log (T + 2)) := by
      rw [hstT] at hIntpos
      exact hIntpos
    have hA : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
        ≤ 4 * Real.pi * 15 * (Real.log (T + 2)) ^ 2 := by
      have h1 : 2 * (∫ θ in (0:ℝ)..(2 * Real.pi), max (g θ) 0)
          ≤ 2 * (2 * Real.pi * (15 * Real.log (T + 2))) :=
        mul_le_mul_of_nonneg_left hIntposT (by norm_num)
      have h2 : 2 * (2 * Real.pi * (15 * Real.log (T + 2)))
          ≤ 4 * Real.pi * 15 * (Real.log (T + 2)) ^ 2 := by
        have h3 : (2:ℝ) * (2 * Real.pi * (15 * Real.log (T+2)))
            = (4 * Real.pi * 15) * Real.log (T+2) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left hL2T (by positivity)
      exact le_trans h1 h2
    have hB : -(2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
          + Real.log ‖zetaPoleRemoved s‖))
        ≤ 2 * Real.pi * C4 * (Real.log (T + 2)) ^ 2 := by
      have hπsum : (0:ℝ) ≤ 2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
            * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)) :=
        mul_nonneg (by positivity) hsum_nonneg
      have hlogterm : 2 * Real.pi * (- Real.log ‖zetaPoleRemoved s‖)
          ≤ 2 * Real.pi * (C4 * (Real.log (T+2)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have heq : -(2 * Real.pi * ((∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
              * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹))
            + Real.log ‖zetaPoleRemoved s‖))
          = -(2 * Real.pi * (∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
              * Real.log ((1 / 2 : ℝ) * ‖s - u‖⁻¹)))
            + 2 * Real.pi * (- Real.log ‖zetaPoleRemoved s‖) := by ring
      rw [heq]
      linarith [hπsum, hlogterm]
    have hC6 : (4 * Real.pi * 15 + 2 * Real.pi * C4) * (Real.log (T+2)) ^ 2
        = 4 * Real.pi * 15 * (Real.log (T+2)) ^ 2
          + 2 * Real.pi * C4 * (Real.log (T+2)) ^ 2 := by ring
    rw [hC6]
    linarith [hA, hB]

#print axioms integral_abs_log_g_small_gap

/-- The multiplicity-weighted zero count in the small disc `|u - s| ≤ 1/2`
is bounded by the count in the big disc `|u - (2+it)| ≤ 5/2` (the small
disc is contained in it, since `dist s (2+it) = 2 - s.re ≤ 2`), hence by
the radius-`5/2` interval count. Parametrised by the abstract count
constant, as in `divisor_sum_le_small_g`. Mirror of
`divisor_sum_le_small_gap`. -/
lemma divisor_sum_le_small_gap_g {Kcnt : ℝ}
    (hKcount : ∀ t : ℝ,
      ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ)
        ≤ Kcnt * Real.log (|t| + 2))
    {t : ℝ} {s : ℂ}
    (hs0 : (0 : ℝ) ≤ s.re) (hs2 : s.re ≤ 2) (hst : s.im = t) :
    ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ Kcnt * Real.log (|t| + 2) := by
  have hmonoℤ : (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u)
      ≤ (∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u) := by
    have hfin1 : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2))).support.Finite :=
      (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2))).finiteSupport (isCompact_closedBall s (1 / 2))
    have hfin2 : (MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2))).support.Finite :=
      (MeromorphicOn.divisor zetaPoleRemoved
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
      have hA : AnalyticOnNhd ℂ zetaPoleRemoved
          (Metric.closedBall s (1 / 2)) := by
        intro x _
        exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
      have hA2 : AnalyticOnNhd ℂ zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
        intro x _
        exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
      have hEq : MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u
          = MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu,
          MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
      exact le_of_eq hEq
    · have hD0 : MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall s (1 / 2)) u = 0 := by
        rw [MeromorphicOn.divisor_def]
        split_ifs with h
        · exact absurd h.2 hu
        · rfl
      rw [hD0]
      have hD2nn : (0:ℤ) ≤ MeromorphicOn.divisor zetaPoleRemoved
          (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u := by
        by_cases hu2 : u ∈ Metric.closedBall (2 + t * Complex.I) (5 / 2)
        · have hA2 : AnalyticOnNhd ℂ zetaPoleRemoved
              (Metric.closedBall (2 + t * Complex.I) (5 / 2)) := by
            intro x _
            exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA2 hu2]
          simp
        · rw [MeromorphicOn.divisor_def]
          simp [hu2]
      exact hD2nn
  have hmono : ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℝ)
      ≤ ((∑ᶠ u, MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall (2 + t * Complex.I) (5 / 2)) u : ℤ) : ℝ) := by
    exact_mod_cast hmonoℤ
  exact le_trans hmono (hKcount t)

#print axioms divisor_sum_le_small_gap_g

/-- Gap version of `logDeriv_offLine_small_disc_g` (Stage 7): the
`(g'/g)(s)` bound on the strip `0 ≤ Re s ≤ 2` at a good height, from the
differentiated Poisson–Jensen formula on the radius-`1/2` disc about `s`.
The `ε` of the GRH version is replaced by the gap `δ`: zeros in the disc
are at distance `≥ δ` from `s` (ordinate gap for nontrivial zeros,
`Im u = 0` for trivial zeros, no zeros at `Re ≥ 1`), so each Blaschke
term is `≤ 1/δ + 2`; the divisor count is `divisor_sum_le_small_gap_g`
and the integral term is Stage 6. The final constant is
`C7 = C6 + Kcnt * (K + 3)`, using `1/δ = (K+1) * L` and `L ≤ L²`.
Mirror of `logDeriv_gap_small_disc`. -/
lemma logDeriv_gap_small_disc_g {K : ℝ} (hK : 0 ≤ K) :
    ∃ C7 : ℝ, 0 ≤ C7 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {t : ℝ} {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → s.im = t → |t| = T →
        ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖
          ≤ C7 * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Kcnt, hKcnt0, hKcount⟩ := zetaPoleRemoved_interval_zero_count_five_halves_exists
  obtain ⟨C6, hC60, hC6⟩ := integral_abs_log_g_small_gap hK
  refine ⟨C6 + Kcnt * (K + 3), add_nonneg hC60 (mul_nonneg hKcnt0 (by linarith)), ?_⟩
  intro T hT hgap t s hs1 hs2 hst hstT
  set L : ℝ := Real.log (T + 2) with hLdef
  set δ : ℝ := 1 / ((K + 1) * L) with hδdef
  have hlog1T : (1 : ℝ) ≤ L := by
    rw [hLdef]
    exact one_le_log_add_two hT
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
  have hLsne : zetaPoleRemoved s ≠ 0 :=
    g_ne_zero_of_good_height hT hK hgap hs1 hs2 hstT'
  have hIntAbs := hC6 hT hgap hs1 hs2 hst hstT
  have hAnalytic : AnalyticOnNhd ℂ zetaPoleRemoved
      (Metric.closedBall s (1 / 2)) := by
    intro x _
    exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
  have hsball : s ∈ Metric.ball s (1 / 2) := by
    rw [Metric.mem_ball, dist_self]; norm_num
  have hPJ := differentiatedPoissonJensen_proof (R := 1 / 2) (c := s)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hLsne s hsball hLsne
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
      (Real.log ‖zetaPoleRemoved (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
      = (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2) := by
    intro θ
    rw [hKern θ]
    rfl
  have hEqOn : Set.EqOn
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ : ℂ)
        * (2 * ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (s - s) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
          / ((((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - (s - s)) ^ 2
            * (((1 / 2 : ℝ) : ℂ) * Complex.exp (-θ * Complex.I) - conj (s - s))))
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (fun θ : ℝ => (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)
        + ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2))) u : ℂ)
          * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))
      (Set.uIcc 0 (2 * Real.pi)) := by
    intro θ _
    dsimp only
    rw [hK θ]
  rw [intervalIntegral.integral_congr hEqOn] at hPJ
  have hAint := derivPoissonIntegrand_integrable (R := 1 / 2) (c := s)
    (f := zetaPoleRemoved) (by norm_num) hAnalytic hsball
  rw [intervalIntegral.integral_add hAint intervalIntegrable_const,
    intervalIntegral.integral_const] at hPJ
  simp only [sub_zero] at hPJ
  have hZ : ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
        (Metric.closedBall s (1 / 2)) u : ℤ) : ℂ)
      * (1 / (s - u) + conj (u - s)
        / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖
      ≤ (1 / δ + 2) * (Kcnt * L) := by
    set D : Function.locallyFinsuppWithin (Metric.closedBall s (1 / 2)) ℤ :=
      MeromorphicOn.divisor zetaPoleRemoved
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
      have hfu : zetaPoleRemoved u = 0 := by
        by_contra hne'
        have hA : AnalyticOnNhd ℂ zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) := by
          intro x _
          exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
        have hord : analyticOrderAt zetaPoleRemoved u = 0 :=
          (AnalyticAt.analyticOrderAt_eq_zero (hA u huCB)).mpr hne'
        have hD0 : MeromorphicOn.divisor zetaPoleRemoved
            (Metric.closedBall s (1 / 2)) u = 0 := by
          have h := MeromorphicOn.AnalyticOnNhd.divisor_apply hA huCB
          rw [hord] at h
          simpa using h
        exact huD (by rw [hDdef]; exact hD0)
      have hsu : δ ≤ ‖s - u‖ := by
        have him : |t - u.im| ≤ ‖s - u‖ := by
          have h := Complex.abs_im_le_norm (s - u)
          have hre : (s - u).im = t - u.im := by
            rw [Complex.sub_im, ← hst]
          rwa [hre] at h
        have hζu : riemannZeta u = 0 := by
          by_cases hu1 : u = 1
          · rw [hu1, zetaPoleRemoved_one] at hfu
            norm_num at hfu
          · have h := zetaPoleRemoved_eq_of_ne_one hu1
            rw [h] at hfu
            exact (mul_eq_zero.mp hfu).resolve_left (sub_ne_zero.mpr hu1)
        by_cases hle1 : (1 : ℝ) ≤ u.re
        · have hu1 : u ≠ 1 := by
            intro h
            rw [h, zetaPoleRemoved_one] at hfu
            norm_num at hfu
          exact absurd hζu (zeta_ne_zero_of_one_le_re hu1 hle1)
        · push Not at hle1
          by_cases h0 : (0 : ℝ) < u.re
          · have hmem : u ∈ LZeros (1 : DirichletCharacter ℂ 1) := by
              refine ⟨?_, h0, hle1⟩
              rw [DirichletCharacter.LFunction_modOne_eq]
              exact hζu
            have hg := hgap ⟨u, hmem⟩
            have h2 : |T - (|u.im|)| ≤ |t - u.im| := by
              have h := abs_abs_sub_abs_le_abs_sub t u.im
              rwa [hstT] at h
            linarith [hg, h2, him]
          · push Not at h0
            have him0 : u.im = 0 := by
              by_contra him'
              exact (zeta_ne_zero_of_left_half_plane h0 him') hζu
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
            · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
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
            · have hA : AnalyticOnNhd ℂ zetaPoleRemoved
                  (Metric.closedBall s (1 / 2)) := by
                intro x _
                exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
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
      _ ≤ (Kcnt * L) * (1 / δ + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by
            exact add_nonneg (one_div_pos.mpr hδpos).le (by norm_num))
          have hcntR : (∑ᶠ u, ((D u : ℤ) : ℝ)) ≤ Kcnt * L := by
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
            have hcnt := divisor_sum_le_small_gap_g hKcount hs1 hs2 hst
            rw [hstT] at hcnt
            exact hcnt
          exact hcntR
      _ = (1 / δ + 2) * (Kcnt * L) := by ring
  have hKnorm : ∀ θ : ℝ, ‖(Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
        * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
    intro θ
    have hζnorm : ‖circleMap s (1 / 2) θ - s‖ = 1 / 2 := by
      have hζ : circleMap s (1 / 2) θ - s = ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
        show s + ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) - s = _
        ring
      rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc ‖(Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        = |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|
          * ‖2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| * 4 := by
          congr 1
          have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [norm_div, norm_mul, h2n, hζnorm, norm_pow, hζnorm]
          norm_num
      _ ≤ 4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| :=
          le_of_eq (by ring)
  have hCirc : CircleIntegrable (fun z => Real.log ‖zetaPoleRemoved z‖)
      s (1 / 2) := by
    have hAn : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall s |(1 : ℝ) / 2|) := by
      rw [show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    exact (hAn.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hAbsInt : IntervalIntegrable
      (fun θ => |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖|)
      MeasureTheory.volume 0 (2 * Real.pi) := CircleIntegrable.abs hCirc
  have hA_bound : ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
          * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
      ≤ 4 * (C6 * L ^ 2) := by
    calc ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
        ≤ ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            4 * |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _ _
          · apply Filter.Eventually.of_forall
            intro θ _
            exact hKnorm θ
          · exact hAbsInt.const_mul 4
      _ = 4 * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            |Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖| := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ 4 * (C6 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hIntAbs (by norm_num)
  have hnorm1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hPJ]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ((∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
            * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
          + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s))))‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2))
            + (2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
                (Metric.closedBall s (1 / 2))) u : ℂ)
              * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖ :=
          norm_mul_le _ _
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + ‖(2 * Real.pi : ℝ) • ∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / (2 * Real.pi)) * (‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖zetaPoleRemoved (circleMap s (1 / 2) θ)‖ : ℂ)
              * (2 * (circleMap s (1 / 2) θ - s) / (circleMap s (1 / 2) θ - s) ^ 2)‖
          + 2 * Real.pi * ‖∑ᶠ u, ((MeromorphicOn.divisor zetaPoleRemoved
              (Metric.closedBall s (1 / 2))) u : ℂ)
            * (1 / (s - u) + conj (u - s) / ((((1 / 2 : ℝ) : ℂ)) ^ 2 - conj (u - s) * (s - s)))‖) := by
        rw [hnorm1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    _ ≤ (1 / (2 * Real.pi)) * (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kcnt * L))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hA_bound _
        apply mul_le_mul_of_nonneg_left hZ (by positivity)
    _ ≤ (C6 + Kcnt * (K + 3)) * L ^ 2 := by
        have hδeq : (1 : ℝ) / δ = (K + 1) * L := by
          rw [hδdef, one_div_one_div]
        have h2k : (2 : ℝ) * Kcnt * L ≤ 2 * Kcnt * L ^ 2 := by
          calc (2 : ℝ) * Kcnt * L = (2 * Kcnt) * L := by ring
            _ ≤ (2 * Kcnt) * L ^ 2 :=
                mul_le_mul_of_nonneg_left hL2 (mul_nonneg (by norm_num) hKcnt0)
            _ = 2 * Kcnt * L ^ 2 := by ring
        have hW : (1 / δ + 2) * (Kcnt * L) ≤ Kcnt * (K + 3) * L ^ 2 := by
          calc (1 / δ + 2) * (Kcnt * L) = ((K + 1) * L + 2) * (Kcnt * L) := by rw [hδeq]
            _ = Kcnt * (K + 1) * L ^ 2 + 2 * Kcnt * L := by ring
            _ ≤ Kcnt * (K + 1) * L ^ 2 + 2 * Kcnt * L ^ 2 := add_le_add_right h2k _
            _ = Kcnt * (K + 3) * L ^ 2 := by ring
        have h4le : (4 : ℝ) * (C6 * L ^ 2) ≤ 2 * Real.pi * (C6 * L ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC60 (sq_nonneg L))
          have hpi : (2 : ℝ) ≤ Real.pi := by
            have h := Real.pi_gt_three
            linarith
          linarith [hpi]
        rw [show (1 / (2 * Real.pi) : ℝ) * (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kcnt * L)))
            = (4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kcnt * L))) / (2 * Real.pi) by
          rw [mul_comm (1 / (2 * Real.pi)) _]
          exact (div_eq_mul_one_div _ _).symm]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc 4 * (C6 * L ^ 2) + 2 * Real.pi * ((1 / δ + 2) * (Kcnt * L))
            ≤ 2 * Real.pi * (C6 * L ^ 2) + 2 * Real.pi * (Kcnt * (K + 3) * L ^ 2) :=
              add_le_add h4le (mul_le_mul_of_nonneg_left hW (by positivity))
          _ = (C6 + Kcnt * (K + 3)) * L ^ 2 * (2 * Real.pi) := by ring

#print axioms logDeriv_gap_small_disc_g

/-- Transfer of the small-disc bound from `g` to `ζ` on `σ ∈ [0, 2]`:
`(g'/g)(s) = (ζ'/ζ)(s) + 1/(s-1)` with `‖1/(s-1)‖ ≤ 1` (since
`‖s - 1‖ ≥ |Im s| = T ≥ 1`), absorbed into the constant via `1 ≤ L²`. -/
lemma zeta_logDeriv_gap_small_disc {K : ℝ} (hK : 0 ≤ K) :
    ∃ C7 : ℝ, 0 ≤ C7 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {t : ℝ} {s : ℂ}, (0 : ℝ) ≤ s.re → s.re ≤ 2 → s.im = t → |t| = T →
        ‖deriv riemannZeta s / riemannZeta s‖
          ≤ C7 * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨C7g, hC7g0, hC7g⟩ := logDeriv_gap_small_disc_g hK
  refine ⟨C7g + 1, by linarith, ?_⟩
  intro T hT hgap t s hs1 hs2 hst hstT
  have hstT' : |s.im| = T := by
    rw [hst]
    exact hstT
  have hζne : riemannZeta s ≠ 0 :=
    zeta_ne_zero_of_good_height hT hK hgap hs1 hs2 hstT'
  have hs1ne : s ≠ 1 := by
    intro h
    rw [h] at hstT'
    simp at hstT'
    linarith
  have hident := zetaPoleRemoved_logDeriv_eq hs1ne hζne
  have hg := hC7g hT hgap hs1 hs2 hst hstT
  have hnorm1 : (1 : ℝ) ≤ ‖s - 1‖ := by
    calc (1 : ℝ) ≤ |s.im| := by rw [hstT']; exact hT
      _ = |(s - 1).im| := by simp
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num) hnorm1
  have he : deriv riemannZeta s / riemannZeta s
      = deriv zetaPoleRemoved s / zetaPoleRemoved s - 1 / (s - 1) := by
    rw [hident]
    ring
  have hL2ge : (1 : ℝ) ≤ (Real.log (T + 2)) ^ 2 := by
    have hlog1 : (1 : ℝ) ≤ Real.log (T + 2) := one_le_log_add_two hT
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.log (T + 2) * Real.log (T + 2) :=
          mul_le_mul hlog1 hlog1 (by norm_num) (by linarith)
      _ = (Real.log (T + 2)) ^ 2 := by ring
  rw [he]
  calc ‖deriv zetaPoleRemoved s / zetaPoleRemoved s - 1 / (s - 1)‖
      ≤ ‖deriv zetaPoleRemoved s / zetaPoleRemoved s‖ + ‖(1 : ℂ) / (s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ C7g * (Real.log (T + 2)) ^ 2 + 1 := add_le_add hg h1
    _ ≤ (C7g + 1) * (Real.log (T + 2)) ^ 2 := by
        calc C7g * (Real.log (T + 2)) ^ 2 + 1
            ≤ C7g * (Real.log (T + 2)) ^ 2 + (Real.log (T + 2)) ^ 2 := by
              exact add_le_add (le_refl _) hL2ge
          _ = (C7g + 1) * (Real.log (T + 2)) ^ 2 := by ring

/-- The `(ζ'/ζ)` bound at `Re v ≥ 3/2`, via the von Mangoldt Dirichlet
series: `‖(ζ'/ζ)(v)‖ ≤ ∑' n, Λ(n)/n^{3/2}`. Copy of
`logDeriv_bound_of_three_halves_le_re` with `χ := 1`
(`neg_logDeriv_LFunction_eq` needs no `χ ≠ 1`), converted to
`riemannZeta` via `LFunction_modOne_eq`. -/
lemma riemannZeta_logDeriv_bound_of_three_halves_le_re {v : ℂ} (hv : (3 : ℝ) / 2 ≤ v.re) :
    ‖deriv riemannZeta v / riemannZeta v‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  set χ₁ : DirichletCharacter ℂ 1 := 1 with hχ₁def
  have hL : ‖deriv (DirichletCharacter.LFunction χ₁) v
        / DirichletCharacter.LFunction χ₁ v‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hv1 : (1 : ℝ) < v.re := by linarith
    have hneg := neg_logDeriv_LFunction_eq χ₁ hv1
    have h1 : deriv (DirichletCharacter.LFunction χ₁) v
          / DirichletCharacter.LFunction χ₁ v
        = -LSeries ((fun n : ℕ => (χ₁ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v := by
      rw [neg_div] at hneg
      rw [← hneg, neg_neg]
    rw [h1, norm_neg]
    show ‖∑' n, LSeries.term ((fun n : ℕ => (χ₁ n : ℂ))
        * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
    have hterm : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => (χ₁ n : ℂ))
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
        have hχn : ‖(χ₁ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
            ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖(χ₁ n : ℂ)‖ * (ArithmeticFunction.vonMangoldt n : ℝ)
              ≤ 1 * (ArithmeticFunction.vonMangoldt n : ℝ) := by
                exact mul_le_mul_of_nonneg_right
                  (DirichletCharacter.norm_le_one χ₁ n)
                  ArithmeticFunction.vonMangoldt_nonneg
            _ = (ArithmeticFunction.vonMangoldt n : ℝ) := one_mul _
        calc ‖(χ₁ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ v.re
            ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ v.re :=
              div_le_div_of_nonneg_right hχn (Real.rpow_nonneg hnpos.le _)
          _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
              apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
                (Real.rpow_pos_of_pos hnpos _)
              exact Real.rpow_le_rpow_of_exponent_le hn1 hv
    have hsumterm0 : Summable (fun n : ℕ => LSeries.term
          ((fun n : ℕ => (χ₁ n : ℂ))
            * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n) :=
      Summable.of_norm_bounded summable_vonMangoldt_div_rpow hterm
    have hsumterm : Summable (fun n : ℕ => ‖LSeries.term
          ((fun n : ℕ => (χ₁ n : ℂ))
            * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) v n‖) := hsumterm0.norm
    refine le_trans (norm_tsum_le_tsum_norm hsumterm) ?_
    exact Summable.tsum_le_tsum hterm hsumterm summable_vonMangoldt_div_rpow
  rw [hχ₁def] at hL
  rwa [LFunction_one_logDeriv_eq] at hL

#print axioms zeta_logDeriv_gap_small_disc
#print axioms riemannZeta_logDeriv_bound_of_three_halves_le_re

/-- Transfer identity for `zetaXi`, generalised from `Re s > 0` to
`Im s ≠ 0`: the ball in the `EventuallyEq` proof has radius
`min(‖s‖, ‖s-1‖, |Im s|)/2`, so every `z` in it has `Im z ≠ 0` and
`Γℝ z ≠ 0` follows from `Gammaℝ_ne_zero_of_ne` instead of positivity.
Otherwise the proof is `zetaXi_logDeriv_eq` verbatim. -/
theorem zetaXi_logDeriv_eq_of_im_ne_zero {s : ℂ} (hsim : s.im ≠ 0) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    deriv zetaXi s / zetaXi s
      = 1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / Complex.Gammaℝ s
        + deriv riemannZeta s / riemannZeta s := by
  have hne_s : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m =>
    ne_neg_nat_of_im_ne_zero (w := s / 2) (by
      have h1 : (s / 2).im = s.im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      rw [h1]
      exact div_ne_zero hsim (by norm_num)) m
  have hΓne : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_ne hne_s
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hδ : (0 : ℝ) < min (min ‖s‖ ‖s - 1‖) |s.im| / 2 := by
    apply div_pos _ (by norm_num)
    exact lt_min (lt_min (norm_pos_iff.mpr hs0) (norm_pos_iff.mpr hs1ne)) (abs_pos.mpr hsim)
  have hEq : zetaXi =ᶠ[𝓝 s] fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z) := by
    show ∀ᶠ z in 𝓝 s, zetaXi z = z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨min (min ‖s‖ ‖s - 1‖) |s.im| / 2, hδ, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hδs : ‖z - s‖ < ‖s‖ / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) |s.im| / 2 ≤ ‖s‖ / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hδs1 : ‖z - s‖ < ‖s - 1‖ / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) |s.im| / 2 ≤ ‖s - 1‖ / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hδim : ‖z - s‖ < |s.im| / 2 := by
      have h1 : min (min ‖s‖ ‖s - 1‖) |s.im| / 2 ≤ |s.im| / 2 := by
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
    have hzim : z.im ≠ 0 := by
      intro h0
      have h := Complex.abs_im_le_norm (z - s)
      have hre : (z - s).im = z.im - s.im := by simp
      rw [hre, h0, zero_sub, abs_neg] at h
      have hpos : (0 : ℝ) < |s.im| := abs_pos.mpr hsim
      linarith [h, hδim, hpos]
    have hΓzne : Complex.Gammaℝ z ≠ 0 := by
      apply Gammaℝ_ne_zero_of_ne
      intro m
      exact ne_neg_nat_of_im_ne_zero (w := z / 2) (by
        have h1 : (z / 2).im = z.im / 2 := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
        rw [h1]
        exact div_ne_zero hzim (by norm_num)) m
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
    (hasDerivAt_Gammaℝ_of_ne hne_s).differentiableAt.mul (differentiableAt_riemannZeta hs1)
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
    deriv_mul (hasDerivAt_Gammaℝ_of_ne hne_s).differentiableAt (differentiableAt_riemannZeta hs1)
  have hderivP : deriv (fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)) s
      = (2 * s - 1) * (Complex.Gammaℝ s * riemannZeta s)
        + (s * (s - 1)) * (deriv Complex.Gammaℝ s * riemannZeta s
          + Complex.Gammaℝ s * deriv riemannZeta s) := by
    show deriv ((fun z : ℂ => z * (z - 1)) * (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z)) s = _
    rw [deriv_mul hd1 hd2, e1, e2]
  rw [hderiv, hderivP, hval]
  field_simp
  ring

/-- `zetaXi 1 = 1` (from the definition `s*(s-1)*completedRiemannZeta₀ s + 1`). -/
lemma zetaXi_one : zetaXi 1 = 1 := by
  unfold zetaXi
  simp

/-- The functional equation for `zetaXi`: `zetaXi (1 - s) = zetaXi s`,
from `zetaXi_eq_mul_completedRiemannZeta` and `completedRiemannZeta_one_sub`
(the cases `s = 0, 1` use `zetaXi 0 = zetaXi 1 = 1`). -/
lemma zetaXi_one_sub_eq (s : ℂ) : zetaXi (1 - s) = zetaXi s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [sub_zero, zetaXi_one, zetaXi_zero]
  · by_cases hs1 : s = 1
    · subst hs1
      rw [sub_self, zetaXi_zero, zetaXi_one]
    · have h1s0 : (1 - s) ≠ 0 := by
        intro h
        exact hs1 (sub_eq_zero.mp h).symm
      have h1s1 : (1 - s) ≠ 1 := by
        intro h
        exact hs0 (sub_eq_self.mp h)
      rw [zetaXi_eq_mul_completedRiemannZeta h1s0 h1s1,
        zetaXi_eq_mul_completedRiemannZeta hs0 hs1, completedRiemannZeta_one_sub s]
      ring

/-- The log-derivative form of the functional equation for `zetaXi`:
differentiating `zetaXi (1 - s) = zetaXi s` at `s = 1 - u` and dividing
by `zetaXi u` (nonzero by hypothesis) gives
`(ξ'/ξ)(u) = -(ξ'/ξ)(1-u)`. Mirror of `completedLFunction_logDeriv_FE`
with no `N`-factor and no root number. -/
lemma zetaXi_logDeriv_FE {u : ℂ}
    (_hξu : zetaXi u ≠ 0) (_hξv : zetaXi (1 - u) ≠ 0) :
    deriv zetaXi u / zetaXi u
      = - deriv zetaXi (1 - u) / zetaXi (1 - u) := by
  have hF : HasDerivAt (fun s : ℂ => zetaXi (1 - s))
      (-(deriv zetaXi u)) (1 - u) := by
    have hcomp := (differentiable_zetaXi (1 - (1 - u))).hasDerivAt.comp (1 - u)
      ((hasDerivAt_id (1 - u)).const_sub (1 : ℂ))
    refine hcomp.congr_deriv ?_
    rw [show (1 : ℂ) - (1 - u) = u by ring]
    ring
  have hFG : (fun s : ℂ => zetaXi (1 - s)) = fun s : ℂ => zetaXi s :=
    funext fun s => zetaXi_one_sub_eq s
  have hderiv : -(deriv zetaXi u) = deriv zetaXi (1 - u) := by
    have h := congrArg (fun f : ℂ → ℂ => deriv f (1 - u)) hFG
    rw [hF.deriv] at h
    exact h
  have hξ : zetaXi (1 - u) = zetaXi u := zetaXi_one_sub_eq u
  rw [hξ, ← hderiv, neg_neg]

#print axioms zetaXi_logDeriv_eq_of_im_ne_zero
#print axioms zetaXi_one_sub_eq
#print axioms zetaXi_logDeriv_FE

/-- The `Γℝ` log-derivative bound on the gap strip: mirror of
`gammaFactor_logDeriv_bound_gap` (no `N`, no even/odd split — the
formula `Gammaℝ_logDeriv_eq_of_ne` holds directly). Two constant
changes vs the `L`-version: the quarter-plane step absorbs
`log(2+‖z‖) ≤ log(3*(T+2)) = log 3 + L ≤ 2L` (so `2*Cq` in place of
`Cq`), and `log π ≤ 2L` (not `≤ L`, since `log π ≈ 1.1447 > log 3`). -/
lemma gammaR_logDeriv_bound_gap :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ {T : ℝ} (_hT : 1 ≤ T) {w : ℂ},
      |w.im| = T → -(T + 1 / 2) ≤ w.re → w.re ≤ T + 3 / 2 →
      ‖deriv Complex.Gammaℝ w / Complex.Gammaℝ w‖
        ≤ Kg * Real.log (T + 2) := by
  obtain ⟨Cq, hCq0, hCq⟩ := digamma_norm_le_of_quarter_re
  refine ⟨1 + Cq + Real.pi, by linarith [hCq0, Real.pi_pos], ?_⟩
  intro T hT w hwT hw1 hw2
  set L : ℝ := Real.log (T + 2) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log_add_two hT
  have hlogpi : Real.log Real.pi ≤ 2 * L := by
    have h1 : Real.log ((T + 2) ^ 2) = 2 * L := by
      rw [hLdef, Real.log_pow]
      norm_num
    rw [← h1]
    apply Real.log_le_log Real.pi_pos
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hT2 : (3 : ℝ) ≤ T + 2 := by linarith
    calc Real.pi ≤ 4 := hpi
      _ = 2 ^ 2 := by norm_num
      _ ≤ (T + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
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
  -- Digamma bound in the quarter plane (with the `2L` absorption).
  have key : ∀ z : ℂ, (1 : ℝ) / 4 ≤ z.re → ‖z‖ ≤ T + 3 →
      ‖Complex.digamma z‖ ≤ 2 * Cq * L := by
    intro z hz1 hz2
    calc ‖Complex.digamma z‖ ≤ Cq * Real.log (2 + ‖z‖) := hCq z hz1
      _ ≤ Cq * (2 * L) := mul_le_mul_of_nonneg_left (by
          have h3 : Real.log (3 : ℝ) ≤ L := by
            rw [hLdef]
            apply Real.log_le_log (by norm_num)
            linarith
          have h2 : Real.log (2 + ‖z‖) ≤ Real.log (3 * (T + 2)) := by
            apply Real.log_le_log (by positivity)
            calc (2 : ℝ) + ‖z‖ ≤ 2 + (T + 3) := by linarith
              _ = T + 5 := by ring
              _ ≤ 3 * (T + 2) := by linarith
          have h3' : Real.log (3 * (T + 2)) = Real.log 3 + L := by
            rw [hLdef, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
              (ne_of_gt (by linarith : (0 : ℝ) < T + 2))]
          linarith [h2, h3', h3]) hCq0
      _ = 2 * Cq * L := by ring
  -- Digamma bound at any `z` with `|Im z| ≥ 1/2`, via reflection if needed.
  have hψ : ∀ z : ℂ, (1 : ℝ) / 2 ≤ |z.im| → ‖z‖ ≤ T + 3 → ‖1 - z‖ ≤ T + 3 →
      ‖Complex.digamma z‖ ≤ (2 * Cq + 2 * Real.pi) * L := by
    intro z hzim hzn h1zn
    by_cases hzq : (1 : ℝ) / 4 ≤ z.re
    · calc ‖Complex.digamma z‖ ≤ 2 * Cq * L := key z hzq hzn
        _ ≤ (2 * Cq + 2 * Real.pi) * L := by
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
      have hψ1 : ‖Complex.digamma (1 - z)‖ ≤ 2 * Cq * L := by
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
        _ ≤ 2 * Cq * L + 2 * Real.pi * L := add_le_add hψ1 hcotL
        _ = (2 * Cq + 2 * Real.pi) * L := by ring
  -- Norm bounds for the digamma argument `w / 2`.
  have hnorm_w2 : ‖w / 2‖ ≤ T + 3 / 4 := by
    calc ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, h2n]
      _ ≤ (2 * T + 3 / 2) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact hwnorm
      _ = T + 3 / 4 := by ring
  have hnorm_1w2 : ‖1 - w / 2‖ ≤ T + 7 / 4 := by
    calc ‖1 - w / 2‖ ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ := norm_sub_le _ _
      _ = 1 + ‖w / 2‖ := by rw [norm_one]
      _ ≤ 1 + (T + 3 / 4) := by linarith [hnorm_w2]
      _ = T + 7 / 4 := by ring
  have him2 : |(w / 2).im| = T / 2 := by
    have h1 : (w / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    rw [h1, abs_div, hwT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
    intro m
    apply ne_neg_nat_of_im_ne_zero
    have h1 : (w / 2).im = w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    rw [h1]
    exact div_ne_zero hwim (by norm_num)
  rw [Gammaℝ_logDeriv_eq_of_ne hne]
  have hψw : ‖Complex.digamma (w / 2)‖ ≤ (2 * Cq + 2 * Real.pi) * L :=
    hψ (w / 2) (by rw [him2]; linarith) (by linarith [hnorm_w2]) (by linarith [hnorm_1w2])
  calc ‖-(Real.log Real.pi) / 2 + Complex.digamma (w / 2) / 2‖
      ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (w / 2) / 2‖ :=
        norm_add_le _ _
    _ = Real.log Real.pi / 2 + ‖Complex.digamma (w / 2)‖ / 2 := by
        congr 1
        · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hlogpi_pos, h2n]
        · rw [norm_div, h2n]
    _ ≤ L + (2 * Cq + 2 * Real.pi) * L / 2 := by
        apply add_le_add _ _
        · linarith [hlogpi]
        · linarith [hψw]
    _ = (1 + Cq + Real.pi) * L := by ring

#print axioms gammaR_logDeriv_bound_gap

/-- The `ζ` log-derivative bound on the left half-plane at a good height:
mirror of `logDeriv_gap_left_half_plane`. The functional equation
(with the pole terms cancelling, `hpole`) gives
`(ζ'/ζ)(u) = -(ζ'/ζ)(1-u) - (Γℝ'/Γℝ)(u) - (Γℝ'/Γℝ)(1-u)`;
the `(1-u)`-side has `Re ∈ [1, T+3/2]` and is bounded by the `3/2`
Dirichlet bound or the small-disc bound, and the gamma terms by
`gammaR_logDeriv_bound_gap`. -/
lemma zeta_logDeriv_gap_left_half_plane {K : ℝ} (hK : 0 ≤ K) :
    ∃ C9 : ℝ, 0 ≤ C9 ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2))
          ≤ |T - (|ρ.1.im|)|) →
      ∀ {u : ℂ}, -(T + 1 / 2) ≤ u.re → u.re ≤ 0 → |u.im| = T →
        ‖deriv riemannZeta u / riemannZeta u‖
          ≤ C9 * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨C7u, hC7u0, hC7u⟩ := zeta_logDeriv_gap_small_disc hK
  obtain ⟨Kg, hKg0, hG⟩ := gammaR_logDeriv_bound_gap
  set C3 : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ)
    / (n : ℝ) ^ ((3 : ℝ) / 2) with hC3def
  have hC30 : 0 ≤ C3 := by
    rw [hC3def]
    apply tsum_nonneg
    intro n
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨(C3 + C7u) + 2 * Kg, by linarith [hC30, hC7u0, hKg0], ?_⟩
  intro T hT hgap u hu1 hu2 huT
  set L : ℝ := Real.log (T + 2) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log_add_two hT
  have hL2ge : (1 : ℝ) ≤ L ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ L * L := mul_le_mul hL1 hL1 (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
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
  have hu1ne : u ≠ 1 := by
    intro h
    rw [h] at huT
    simp at huT
    linarith
  have hv0 : (1 - u) ≠ 0 := by
    intro h
    exact hu1ne (sub_eq_zero.mp h).symm
  have hv1ne : (1 - u) ≠ 1 := by
    intro h
    exact hu0 (sub_eq_self.mp h)
  have hζu : riemannZeta u ≠ 0 := zeta_ne_zero_of_left_half_plane hu2 huim
  have hζv : riemannZeta (1 - u) ≠ 0 :=
    zeta_ne_zero_of_one_le_re hv1ne (by rw [hv_re]; linarith)
  have hne_u : ∀ m : ℕ, u / 2 ≠ -(m : ℂ) := fun m =>
    ne_neg_nat_of_im_ne_zero (w := u / 2) (by
      have h1 : (u / 2).im = u.im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      rw [h1]
      exact div_ne_zero huim (by norm_num)) m
  have hΓu : Complex.Gammaℝ u ≠ 0 := Gammaℝ_ne_zero_of_ne hne_u
  have hne_v : ∀ m : ℕ, (1 - u) / 2 ≠ -(m : ℂ) := fun m =>
    ne_neg_nat_of_im_ne_zero (w := (1 - u) / 2) (by
      have h1 : ((1 - u) / 2).im = (1 - u).im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
      rw [h1, hv_im]
      exact div_ne_zero (neg_ne_zero.mpr huim) (by norm_num)) m
  have hΓv : Complex.Gammaℝ (1 - u) ≠ 0 := Gammaℝ_ne_zero_of_ne hne_v
  have hξu : zetaXi u ≠ 0 := by
    rw [zetaXi_eq_mul_completedRiemannZeta hu0 hu1ne]
    have hΛu : completedRiemannZeta u = Complex.Gammaℝ u * riemannZeta u := by
      have h := riemannZeta_def_of_ne_zero hu0
      rw [eq_div_iff hΓu] at h
      rw [mul_comm] at h
      exact h.symm
    rw [hΛu]
    exact mul_ne_zero (mul_ne_zero hu0 (sub_ne_zero.mpr hu1ne)) (mul_ne_zero hΓu hζu)
  have hξv : zetaXi (1 - u) ≠ 0 := by
    rw [zetaXi_eq_mul_completedRiemannZeta hv0 hv1ne]
    have hΛv : completedRiemannZeta (1 - u)
        = Complex.Gammaℝ (1 - u) * riemannZeta (1 - u) := by
      have h := riemannZeta_def_of_ne_zero hv0
      rw [eq_div_iff hΓv] at h
      rw [mul_comm] at h
      exact h.symm
    rw [hΛv]
    exact mul_ne_zero (mul_ne_zero hv0 (sub_ne_zero.mpr hv1ne)) (mul_ne_zero hΓv hζv)
  have hFE : deriv zetaXi u / zetaXi u = - deriv zetaXi (1 - u) / zetaXi (1 - u) :=
    zetaXi_logDeriv_FE hξu hξv
  have hident_u := zetaXi_logDeriv_eq_of_im_ne_zero huim hu0 hu1ne hζu
  have hident_v := zetaXi_logDeriv_eq (s := 1 - u) (by rw [hv_re]; linarith) hv0 hv1ne hζv
  have hpole : (1 : ℂ) / u + 1 / (u - 1) + 1 / (1 - u) + 1 / (1 - u - 1) = 0 := by
    have e1 : (1 - u) = -(u - 1) := by ring
    have e2 : (1 - u) - 1 = -u := by ring
    rw [e2, e1, div_neg, div_neg]
    ring
  have hmain : deriv riemannZeta u / riemannZeta u
      = - (deriv riemannZeta (1 - u) / riemannZeta (1 - u))
        - deriv Complex.Gammaℝ u / Complex.Gammaℝ u
        - deriv Complex.Gammaℝ (1 - u) / Complex.Gammaℝ (1 - u) := by
    linear_combination hFE - hident_u - hident_v - hpole
  -- The `(1-u)`-side bound at `Re ∈ [1, T+3/2]`, uniform in `u`.
  have hBv : ‖deriv riemannZeta (1 - u) / riemannZeta (1 - u)‖
      ≤ (C3 + C7u) * L ^ 2 := by
    by_cases hv32 : (3 : ℝ) / 2 ≤ (1 - u).re
    · have h := riemannZeta_logDeriv_bound_of_three_halves_le_re hv32
      calc ‖deriv riemannZeta (1 - u) / riemannZeta (1 - u)‖ ≤ C3 := h
        _ ≤ C3 * L ^ 2 := by
            calc C3 = C3 * 1 := by ring
              _ ≤ C3 * L ^ 2 := mul_le_mul_of_nonneg_left hL2ge hC30
        _ ≤ (C3 + C7u) * L ^ 2 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC7u0) (sq_nonneg L)
    · push Not at hv32
      have h7 := hC7u hT hgap (s := 1 - u) (t := (1 - u).im)
        (by rw [hv_re]; linarith) (by rw [hv_re]; linarith) rfl hvT
      calc ‖deriv riemannZeta (1 - u) / riemannZeta (1 - u)‖ ≤ C7u * L ^ 2 := h7
        _ ≤ (C3 + C7u) * L ^ 2 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC30) (sq_nonneg L)
  have hGu : ‖deriv Complex.Gammaℝ u / Complex.Gammaℝ u‖ ≤ Kg * L :=
    hG hT (w := u) huT hu1 (by linarith)
  have hGv : ‖deriv Complex.Gammaℝ (1 - u) / Complex.Gammaℝ (1 - u)‖ ≤ Kg * L :=
    hG hT (w := 1 - u) hvT (by rw [hv_re]; linarith) (by rw [hv_re]; linarith)
  have hnorm : ‖deriv riemannZeta u / riemannZeta u‖
      ≤ (C3 + C7u) * L ^ 2 + 2 * Kg * L := by
    rw [hmain]
    calc ‖-(deriv riemannZeta (1 - u) / riemannZeta (1 - u))
          - deriv Complex.Gammaℝ u / Complex.Gammaℝ u
          - deriv Complex.Gammaℝ (1 - u) / Complex.Gammaℝ (1 - u)‖
        ≤ ‖deriv riemannZeta (1 - u) / riemannZeta (1 - u)‖
          + ‖deriv Complex.Gammaℝ u / Complex.Gammaℝ u‖
          + ‖deriv Complex.Gammaℝ (1 - u) / Complex.Gammaℝ (1 - u)‖ := by
          have e1 := norm_sub_le
            (-(deriv riemannZeta (1 - u) / riemannZeta (1 - u))
              - deriv Complex.Gammaℝ u / Complex.Gammaℝ u)
            (deriv Complex.Gammaℝ (1 - u) / Complex.Gammaℝ (1 - u))
          have e2 := norm_sub_le
            (-(deriv riemannZeta (1 - u) / riemannZeta (1 - u)))
            (deriv Complex.Gammaℝ u / Complex.Gammaℝ u)
          rw [norm_neg] at e2
          linarith [e1, e2]
      _ ≤ (C3 + C7u) * L ^ 2 + Kg * L + Kg * L := by
          exact add_le_add (add_le_add hBv hGu) hGv
      _ = (C3 + C7u) * L ^ 2 + 2 * Kg * L := by ring
  calc ‖deriv riemannZeta u / riemannZeta u‖
      ≤ (C3 + C7u) * L ^ 2 + 2 * Kg * L := hnorm
    _ ≤ (C3 + C7u) * L ^ 2 + 2 * Kg * L ^ 2 := by
        have hKgL : 2 * Kg * L ≤ 2 * Kg * L ^ 2 := mul_le_mul_of_nonneg_left (by
          calc L = L * 1 := by ring
            _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ L)
            _ = L ^ 2 := by ring) (by linarith [hKg0])
        linarith [hKgL]
    _ = ((C3 + C7u) + 2 * Kg) * L ^ 2 := by ring

#print axioms zeta_logDeriv_gap_left_half_plane

/-- The `ζ` good-height bound: the `ζ` analogue of
`logDerivBoundAtGoodHeight_of_primitive`. Part (a) (`σ ∈ [0, 2]`) is the
small-disc bound `zeta_logDeriv_gap_small_disc`; part (b)
(`σ ∈ [-(T+1/2), 0]`) is the functional-equation bound
`zeta_logDeriv_gap_left_half_plane`. Both signs `σ ± T·I` are handled
(`LFunction 1 = riemannZeta` by `LFunction_one_logDeriv_eq`). -/
theorem zetaLogDerivBoundAtGoodHeight :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1),
        (1 : ℝ) / ((K + 1) * Real.log (T + 2)) ≤ |T - (|ρ.1.im|)|) →
      ∀ σ : ℝ, -(T + 1 / 2) ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ + T * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ + T * Complex.I)‖
          ≤ C * (Real.log (T + 2)) ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ - T * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ - T * Complex.I)‖
          ≤ C * (Real.log (T + 2)) ^ 2 := by
  intro K hK
  obtain ⟨C7u, hC7u0, hC7u⟩ := zeta_logDeriv_gap_small_disc hK
  obtain ⟨C9u, hC9u0, hC9u⟩ := zeta_logDeriv_gap_left_half_plane hK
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
    · rw [LFunction_one_logDeriv_eq]
      exact le_trans h7p
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [LFunction_one_logDeriv_eq]
      exact le_trans h7m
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
    · rw [LFunction_one_logDeriv_eq]
      exact le_trans h9p
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · rw [LFunction_one_logDeriv_eq]
      exact le_trans h9m
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms zetaLogDerivBoundAtGoodHeight

end ExplicitFormulaCore
