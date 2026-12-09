import ExplicitFormulaCore.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit-formula core — crude growth bound for the completed L-function (N5)

Burner 3CORE-2 / N5 (Dec 8, 2026). Status: **proved — Lean exit 0, standard
axioms only** (`lake env lean ExplicitFormulaCore/CompletedGrowth.lean`,
Dec 8; see `research/N5-TRACE.md` for the check record).

This file supplies the missing input to `circle_bound` in
`ZeroCounting.lean`: a crude a-priori growth bound for
`completedLFunction χ` in the strip `-1 ≤ Re s ≤ 2`, in the exact
`IsBigO` form consumed by `PhragmenLindelof.vertical_strip`.
Full scoping (definitions, route, verified lemma names) is in
`research/GROWTH-BOUND-SCOPE.md`.

The bound comes from the completed function's own definition as a
Mellin transform of Jacobi theta kernels — never factorwise (the
factorwise bound on the circle is false; see
`research/GAMMA-BOUNDS-AUDIT.md` §4). The key point is that the
Mellin integrand's norm `‖t^(s-1)‖ = t^(Re s - 1)` depends only on
`Re s`, so the Mellin integral of the rapidly-decaying kernel is
uniform in `Im s`: the completed function is bounded by a *constant*
(depending on `χ`) on the whole strip.

No GRH anywhere. Nothing here touches `Spec.lean` or `ZeroCounting.lean`.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Complex in
/-- Step 1 (A∞): an eventual power-decay bound at `+∞`, plus boundedness
on compacts, gives a global power bound on `[1, ∞)`. -/
theorem exists_bound_atTop_of_isBigO_rpow_neg {f : ℝ → ℂ}
    (hf : f =O[Filter.atTop] fun t => t ^ (-3 : ℝ))
    (hbdd : ∀ T₀ : ℝ, BddAbove ((fun t => ‖f t‖) '' Set.Icc 1 T₀)) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * t ^ (-3 : ℝ) := by
  rw [Asymptotics.isBigO_iff] at hf
  obtain ⟨c, hc⟩ := hf
  rw [Filter.eventually_atTop] at hc
  obtain ⟨T₀, hT₀⟩ := hc
  set T₁ := max T₀ 1 with hT₁
  have hT₁1 : 1 ≤ T₁ := le_max_right _ _
  have hT₁pos : 0 < T₁ := by linarith
  obtain ⟨M, hM⟩ := hbdd T₁
  have hM0 : 0 ≤ M := by
    have h1mem : ‖f 1‖ ∈ (fun t => ‖f t‖) '' Set.Icc 1 T₁ := ⟨1, ⟨le_rfl, hT₁1⟩, rfl⟩
    exact (norm_nonneg _).trans (hM h1mem)
  refine ⟨max (max c 0) (M * T₁ ^ (3 : ℝ)), ?_⟩
  intro t ht
  by_cases htT : t ≤ T₁
  · have hmem : ‖f t‖ ∈ (fun t => ‖f t‖) '' Set.Icc 1 T₁ := ⟨t, ⟨ht, htT⟩, rfl⟩
    have hleM : ‖f t‖ ≤ M := hM hmem
    have hrpow : T₁ ^ (-3 : ℝ) ≤ t ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < t) htT (by norm_num)
    have h1 : (M * T₁ ^ (3 : ℝ)) * T₁ ^ (-3 : ℝ) = M := by
      rw [mul_assoc, ← Real.rpow_add hT₁pos, show (3 : ℝ) + (-3) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    calc ‖f t‖ ≤ M := hleM
      _ = (M * T₁ ^ (3 : ℝ)) * T₁ ^ (-3 : ℝ) := h1.symm
      _ ≤ (M * T₁ ^ (3 : ℝ)) * t ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (mul_nonneg hM0 (Real.rpow_nonneg hT₁pos.le _))
      _ ≤ max (max c 0) (M * T₁ ^ (3 : ℝ)) * t ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (by linarith) _)
  · push Not at htT
    have ht0 : T₀ ≤ t := le_trans (le_max_left _ _) htT.le
    have hbound := hT₀ t ht0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbound
    calc ‖f t‖ ≤ c * t ^ (-3 : ℝ) := hbound
      _ ≤ max (max c 0) (M * T₁ ^ (3 : ℝ)) * t ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_left _ _))
            (Real.rpow_nonneg (by linarith) _)

/-- Step 1 (A0): an eventual power-decay bound at `0⁺`, plus boundedness
on compacts, gives a global power bound on `(0, 1]`. -/
theorem exists_bound_nhdsGT_zero_of_isBigO_rpow {f : ℝ → ℂ}
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] fun t => t ^ (3 : ℝ))
    (hbdd : ∀ δ : ℝ, 0 < δ → BddAbove ((fun t => ‖f t‖) '' Set.Icc δ 1)) :
    ∃ C : ℝ, ∀ t : ℝ, t ∈ Set.Ioc 0 1 → ‖f t‖ ≤ C * t ^ (3 : ℝ) := by
  rw [Asymptotics.isBigO_iff] at hf
  obtain ⟨c, hc⟩ := hf
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨M, hM⟩ := hbdd δ hδ0
  have hM0 : 0 ≤ M := by
    have hmem : ‖f δ‖ ∈ (fun t => ‖f t‖) '' Set.Icc δ 1 := ⟨δ, ⟨le_rfl, hδ1⟩, rfl⟩
    exact (norm_nonneg _).trans (hM hmem)
  refine ⟨max (max c 0) (M / δ ^ (3 : ℝ)), ?_⟩
  intro t ht
  by_cases htδ : t < δ
  · have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le htδ (min_le_left _ _)
    have hbound := hball t (Metric.mem_ball.mpr hdist) (Set.mem_Ioi.mpr ht.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] at hbound
    calc ‖f t‖ ≤ c * t ^ (3 : ℝ) := hbound
      _ ≤ max (max c 0) (M / δ ^ (3 : ℝ)) * t ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_max_left _ _))
            (Real.rpow_nonneg ht.1.le _)
  · push Not at htδ
    have hmem : ‖f t‖ ∈ (fun t => ‖f t‖) '' Set.Icc δ 1 := ⟨t, ⟨htδ, ht.2⟩, rfl⟩
    have hleM : ‖f t‖ ≤ M := hM hmem
    have hpow : δ ^ (3 : ℝ) ≤ t ^ (3 : ℝ) :=
      Real.rpow_le_rpow hδ0.le htδ (by norm_num)
    have hpos : 0 < δ ^ (3 : ℝ) := Real.rpow_pos_of_pos hδ0 _
    calc ‖f t‖ ≤ M := hleM
      _ = (M / δ ^ (3 : ℝ)) * δ ^ (3 : ℝ) := (div_mul_cancel₀ M hpos.ne').symm
      _ ≤ (M / δ ^ (3 : ℝ)) * t ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg hM0 (Real.rpow_nonneg hδ0.le _))
      _ ≤ max (max c 0) (M / δ ^ (3 : ℝ)) * t ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg ht.1.le _)

/-- Step 2: a Mellin transform of a function with two-sided power decay
is uniformly bounded for `w` in the strip `-1/2 ≤ Re w ≤ 3/2`.
The `w`-dependence of the integrand's norm is only through `Re w`. -/
theorem mellin_norm_le_of_bounds {f : ℝ → ℂ}
    {C₀ Cinf : ℝ} (hC₀ : 0 ≤ C₀) (hCinf : 0 ≤ Cinf)
    (h0 : ∀ t : ℝ, t ∈ Set.Ioc 0 1 → ‖f t‖ ≤ C₀ * t ^ (3 : ℝ))
    (hinf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ Cinf * t ^ (-3 : ℝ))
    {w : ℂ} (hw0 : -1 / 2 ≤ w.re) (hw1 : w.re ≤ 3 / 2)
    (hconv : MellinConvergent f w) :
    ‖mellin f w‖ ≤ C₀ / 2 + Cinf := by
  have hgnorm : ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) ^ (w - 1) • f t‖ = t ^ (w.re - 1) * ‖f t‖ := by
    intro t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have hgnormint : MeasureTheory.IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • f t‖) (Set.Ioi 0) :=
    hconv.norm
  have hnorm : ‖mellin f w‖ ≤ ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2
    linarith
  have hs1 : MeasureTheory.IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • f t‖) (Set.Ioc 0 1) :=
    hgnormint.mono_set Set.Ioc_subset_Ioi_self
  have hs2 : MeasureTheory.IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • f t‖) (Set.Ioi 1) :=
    hgnormint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hsplit : ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume
      = ∫ t : ℝ in Set.Ioc 0 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume
        + ∫ t : ℝ in Set.Ioi 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hs1 hs2
  have hIocval : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ∂MeasureTheory.volume = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hpow := integral_pow (a := (0 : ℝ)) (b := (1 : ℝ)) (n := 1)
    simp only [pow_one] at hpow
    rw [hpow]
    norm_num
  have hpiece0 : ∫ t : ℝ in Set.Ioc 0 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume ≤ C₀ / 2 := by
    have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖(t : ℂ) ^ (w - 1) • f t‖ ≤ C₀ * t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      rw [hgnorm t ht0]
      have h1 : t ^ (w.re - 1) ≤ t ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have h2 : ‖f t‖ ≤ C₀ * t ^ (3 : ℝ) := h0 t ht
      calc t ^ (w.re - 1) * ‖f t‖
          ≤ t ^ (-3 / 2 : ℝ) * (C₀ * t ^ (3 : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
        _ = C₀ * t ^ (3 / 2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]
            congr 1
            norm_num
        _ ≤ C₀ * t := by
            apply mul_le_mul_of_nonneg_left _ hC₀
            have h3 : t ^ (3 / 2 : ℝ) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
            rwa [Real.rpow_one] at h3
    have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • f t‖) (Set.Ioc 0 1) :=
      hgnormint.mono_set Set.Ioc_subset_Ioi_self
    have hint2 : MeasureTheory.IntegrableOn (fun t => C₀ * t) (Set.Ioc 0 1) := by
      apply MeasureTheory.IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
      exact (by fun_prop : Continuous fun t : ℝ => C₀ * t).integrableOn_Icc
    have hval : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, C₀ * t ∂MeasureTheory.volume = C₀ / 2 := by
      have hcm : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, C₀ * t ∂MeasureTheory.volume
          = C₀ * ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ∂MeasureTheory.volume := by
        rw [MeasureTheory.integral_const_mul]
      rw [hcm, hIocval]
      ring
    calc ∫ t : ℝ in Set.Ioc 0 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume
        ≤ ∫ t : ℝ in Set.Ioc 0 1, C₀ * t ∂MeasureTheory.volume :=
          MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioc hbound
      _ = C₀ / 2 := hval
  have hpiece1 : ∫ t : ℝ in Set.Ioi 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume ≤ Cinf := by
    have hbound : ∀ t ∈ Set.Ioi (1 : ℝ),
        ‖(t : ℂ) ^ (w - 1) • f t‖ ≤ Cinf * t ^ (-2 : ℝ) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.le
      have ht0 : 0 < t := by linarith
      rw [hgnorm t ht0]
      have h1 : t ^ (w.re - 1) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have h2 : ‖f t‖ ≤ Cinf * t ^ (-3 : ℝ) := hinf t ht1
      calc t ^ (w.re - 1) * ‖f t‖
          ≤ t ^ (1 / 2 : ℝ) * (Cinf * t ^ (-3 : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
        _ = Cinf * t ^ (-5 / 2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]
            congr 1
            norm_num
        _ ≤ Cinf * t ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hCinf
            exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) • f t‖) (Set.Ioi 1) :=
      hgnormint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint2 : MeasureTheory.IntegrableOn (fun t => Cinf * t ^ (-2 : ℝ)) (Set.Ioi 1) := by
      have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        zero_lt_one).const_mul Cinf
      exact h
    have hval : ∫ t : ℝ in Set.Ioi (1 : ℝ), Cinf * t ^ (-2 : ℝ) ∂MeasureTheory.volume = Cinf := by
      have hcm : ∫ t : ℝ in Set.Ioi (1 : ℝ), Cinf * t ^ (-2 : ℝ) ∂MeasureTheory.volume
          = Cinf * ∫ t : ℝ in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) ∂MeasureTheory.volume := by
        rw [MeasureTheory.integral_const_mul]
      rw [hcm, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
      norm_num
    calc ∫ t : ℝ in Set.Ioi 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume
        ≤ ∫ t : ℝ in Set.Ioi 1, Cinf * t ^ (-2 : ℝ) ∂MeasureTheory.volume :=
          MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi hbound
      _ = Cinf := hval
  calc ‖mellin f w‖ ≤ ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume := hnorm
    _ = ∫ t : ℝ in Set.Ioc 0 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume
        + ∫ t : ℝ in Set.Ioi 1, ‖(t : ℂ) ^ (w - 1) • f t‖ ∂MeasureTheory.volume := hsplit
    _ ≤ C₀ / 2 + Cinf := add_le_add hpiece0 hpiece1

/-- The norm of an indicator is at most the norm of the function. -/
theorem norm_indicator_le {g : ℝ → ℂ} (s : Set ℝ) (t : ℝ) :
    ‖Set.indicator s g t‖ ≤ ‖g t‖ := by
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    simp

/-- Boundedness of `‖g ·‖` on `Icc a b` (`0 < a`) from continuity on `Ioi 0`. -/
theorem bddAbove_norm_image_of_continuousOn_Ioi {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hg : ContinuousOn g (Set.Ioi 0)) :
    BddAbove ((fun t => ‖g t‖) '' Set.Icc a b) :=
  isCompact_Icc.bddAbove_image (hg.norm.mono (fun _ ht => ha.trans_le ht.1))

open HurwitzZeta in
/-- Boundedness of `‖f_modif ·‖` on `Icc u v` (`0 < u`), via the two clean
functions in the definition of `f_modif`. -/
theorem bddAbove_fmodif_norm_image (a : UnitAddCircle) {u v : ℝ} (hu : 0 < u) :
    BddAbove ((fun t => ‖(hurwitzEvenFEPair a).f_modif t‖) '' Set.Icc u v) := by
  have hfcont : ContinuousOn (hurwitzEvenFEPair a).f (Set.Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_evenKernel a)
  have hcont1 : ContinuousOn
      (fun t : ℝ => (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀) (Set.Ioi 0) :=
    hfcont.sub continuousOn_const
  have hcont2 : ContinuousOn (fun t : ℝ => (hurwitzEvenFEPair a).f t -
      ((hurwitzEvenFEPair a).ε * ↑(t ^ (-(hurwitzEvenFEPair a).k))) •
        (hurwitzEvenFEPair a).g₀) (Set.Ioi 0) := by
    have hrpow : ContinuousOn (fun t : ℝ => (t : ℝ) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
      fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl ht.ne')).continuousWithinAt
    have hof : ContinuousOn (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp hrpow (Set.mapsTo_univ _ _)
    exact hfcont.sub ((continuousOn_const.mul hof).smul continuousOn_const)
  obtain ⟨M₁, hM₁⟩ := bddAbove_norm_image_of_continuousOn_Ioi hu hcont1
  obtain ⟨M₂, hM₂⟩ := bddAbove_norm_image_of_continuousOn_Ioi hu hcont2
  refine ⟨M₁ + M₂, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have hfm : ‖(hurwitzEvenFEPair a).f_modif t‖ ≤
      ‖(hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀‖ +
      ‖(hurwitzEvenFEPair a).f t - ((hurwitzEvenFEPair a).ε * ↑(t ^ (-(hurwitzEvenFEPair a).k))) •
        (hurwitzEvenFEPair a).g₀‖ := by
    show ‖(Set.Ioi 1).indicator (fun x ↦ (hurwitzEvenFEPair a).f x - (hurwitzEvenFEPair a).f₀) t +
        (Set.Ioo 0 1).indicator (fun x ↦ (hurwitzEvenFEPair a).f x -
          ((hurwitzEvenFEPair a).ε * ↑(x ^ (-(hurwitzEvenFEPair a).k))) •
            (hurwitzEvenFEPair a).g₀) t‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (norm_indicator_le _ _) (norm_indicator_le _ _))
  exact hfm.trans (add_le_add (hM₁ ⟨t, ht, rfl⟩) (hM₂ ⟨t, ht, rfl⟩))

open HurwitzZeta in
/-- Step 3 (even): the entire even Hurwitz zeta is bounded by a constant
on the strip `-1 ≤ Re s ≤ 2`. -/
theorem completedHurwitzZetaEven₀_norm_le_of_mem_strip (a : UnitAddCircle) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 →
      ‖completedHurwitzZetaEven₀ a s‖ ≤ K := by
  have hstrong := (hurwitzEvenFEPair a).isStrongFEPair_toStrongFEPair
  obtain ⟨Cinf, hCinf⟩ := exists_bound_atTop_of_isBigO_rpow_neg (hstrong.hf_top (-3 : ℝ))
    (fun T₀ => bddAbove_fmodif_norm_image a zero_lt_one)
  obtain ⟨C₀, hC₀⟩ := exists_bound_nhdsGT_zero_of_isBigO_rpow (hstrong.hf_zero (3 : ℝ))
    (fun δ hδ => bddAbove_fmodif_norm_image a hδ)
  have hCinf0 : 0 ≤ Cinf := by
    have h := (norm_nonneg ((hurwitzEvenFEPair a).toStrongFEPair.f 1)).trans (hCinf 1 le_rfl)
    rwa [Real.one_rpow, mul_one] at h
  have hC₀0 : 0 ≤ C₀ := by
    have h := (norm_nonneg ((hurwitzEvenFEPair a).toStrongFEPair.f 1)).trans
      (hC₀ 1 ⟨zero_lt_one, le_refl 1⟩)
    rwa [Real.one_rpow, mul_one] at h
  refine ⟨(C₀ / 2 + Cinf) / 2,
    div_nonneg (add_nonneg (div_nonneg hC₀0 (by norm_num)) hCinf0) (by norm_num), ?_⟩
  intro s hs0 hs1
  have hw0 : -1 / 2 ≤ (s / 2).re := by
    rw [show (s / 2).re = s.re / 2 by simp]; linarith
  have hw1 : (s / 2).re ≤ 3 / 2 := by
    rw [show (s / 2).re = s.re / 2 by simp]; linarith
  have hconv := (hstrong.hasMellin (s / 2)).1
  have hmain := mellin_norm_le_of_bounds hC₀0 hCinf0 hC₀ hCinf hw0 hw1 hconv
  rw [show completedHurwitzZetaEven₀ a s =
      mellin (hurwitzEvenFEPair a).toStrongFEPair.f (s / 2) / 2 from rfl,
    norm_div, Complex.norm_two]
  exact div_le_div_of_nonneg_right hmain (by norm_num)

open HurwitzZeta in
/-- Step 3 (odd): the completed odd Hurwitz zeta is bounded by a constant
on the strip `-1 ≤ Re s ≤ 2`. -/
theorem completedHurwitzZetaOdd_norm_le_of_mem_strip (a : UnitAddCircle) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 →
      ‖completedHurwitzZetaOdd a s‖ ≤ K := by
  have hstrong := isStrong_hurwitzOddFEPair a
  obtain ⟨Cinf, hCinf⟩ := exists_bound_atTop_of_isBigO_rpow_neg (hstrong.hf_top (-3 : ℝ))
    (fun T₀ => bddAbove_norm_image_of_continuousOn_Ioi zero_lt_one
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_oddKernel a)))
  obtain ⟨C₀, hC₀⟩ := exists_bound_nhdsGT_zero_of_isBigO_rpow (hstrong.hf_zero (3 : ℝ))
    (fun δ hδ => bddAbove_norm_image_of_continuousOn_Ioi hδ
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_oddKernel a)))
  have hCinf0 : 0 ≤ Cinf := by
    have h := (norm_nonneg ((hurwitzOddFEPair a).f 1)).trans (hCinf 1 le_rfl)
    rwa [Real.one_rpow, mul_one] at h
  have hC₀0 : 0 ≤ C₀ := by
    have h := (norm_nonneg ((hurwitzOddFEPair a).f 1)).trans
      (hC₀ 1 ⟨zero_lt_one, le_refl 1⟩)
    rwa [Real.one_rpow, mul_one] at h
  refine ⟨(C₀ / 2 + Cinf) / 2,
    div_nonneg (add_nonneg (div_nonneg hC₀0 (by norm_num)) hCinf0) (by norm_num), ?_⟩
  intro s hs0 hs1
  have hw0 : -1 / 2 ≤ ((s + 1) / 2).re := by
    rw [show ((s + 1) / 2).re = (s.re + 1) / 2 by simp]; linarith
  have hw1 : ((s + 1) / 2).re ≤ 3 / 2 := by
    rw [show ((s + 1) / 2).re = (s.re + 1) / 2 by simp]; linarith
  have hconv := (hstrong.hasMellin ((s + 1) / 2)).1
  have hmain := mellin_norm_le_of_bounds hC₀0 hCinf0 hC₀ hCinf hw0 hw1 hconv
  rw [show completedHurwitzZetaOdd a s =
      mellin (hurwitzOddFEPair a).f ((s + 1) / 2) / 2 by
    rw [completedHurwitzZetaOdd, (isStrong_hurwitzOddFEPair a).Λ_eq],
    norm_div, Complex.norm_two]
  exact div_le_div_of_nonneg_right hmain (by norm_num)

open HurwitzZeta in
/-- Step 4: the completed L-function of a nontrivial character is bounded by a
constant on the strip `-1 ≤ Re s ≤ 2`. The pole terms in
`ZMod.completedLFunction_eq` vanish identically for `χ ≠ 1`
(`χ 0 = 0` and `∑ j, χ j = 0`), so `completedLFunction χ` equals the entire
`completedLFunction₀ χ`, and the Step-3 Hurwitz bounds assemble over the
finite sum over `ZMod N`. -/
theorem completedLFunction_norm_le_of_mem_strip (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 →
      ‖DirichletCharacter.completedLFunction χ s‖ ≤ K := by
  have hN1 : N ≠ 1 := hχ ∘ DirichletCharacter.level_one' χ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) ≤ N := hNpos.le
  -- Choose the per-point constants from Step 3.
  choose Keven hKeven using completedHurwitzZetaEven₀_norm_le_of_mem_strip
  choose Kodd hKodd using completedHurwitzZetaOdd_norm_le_of_mem_strip
  have hsum0 : 0 ≤ ∑ j : ZMod N, Keven (ZMod.toAddCircle j) :=
    Finset.sum_nonneg fun j _ => (hKeven (ZMod.toAddCircle j)).1
  have hsum1 : 0 ≤ ∑ j : ZMod N, Kodd (ZMod.toAddCircle j) :=
    Finset.sum_nonneg fun j _ => (hKodd (ZMod.toAddCircle j)).1
  refine ⟨(N : ℝ) * (∑ j : ZMod N, Keven (ZMod.toAddCircle j) +
      ∑ j : ZMod N, Kodd (ZMod.toAddCircle j)),
    mul_nonneg hN0 (add_nonneg hsum0 hsum1), ?_⟩
  intro s hs0 hs1
  have hEq : DirichletCharacter.completedLFunction χ s = ZMod.completedLFunction₀ χ s := by
    show ZMod.completedLFunction χ s = ZMod.completedLFunction₀ χ s
    rw [ZMod.completedLFunction_eq, χ.map_zero' hN1, χ.sum_eq_zero_of_ne_one hχ]
    simp
  have hNpow : ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos,
      Complex.neg_re]
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNge (by linarith)
      _ = N := Real.rpow_one _
  have hsum_even : ‖∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, Keven (ZMod.toAddCircle j) := by
    calc ‖∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        ≤ ∑ j : ZMod N, ‖χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : ZMod N, Keven (ZMod.toAddCircle j) := by
          apply Finset.sum_le_sum
          intro j _
          calc ‖χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
              = ‖χ j‖ * ‖completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ := norm_mul _ _
            _ ≤ 1 * Keven (ZMod.toAddCircle j) :=
                mul_le_mul (DirichletCharacter.norm_le_one χ j)
                  ((hKeven (ZMod.toAddCircle j)).2 hs0 hs1)
                  (norm_nonneg _) zero_le_one
            _ = Keven (ZMod.toAddCircle j) := one_mul _
  have hsum_odd : ‖∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, Kodd (ZMod.toAddCircle j) := by
    calc ‖∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
        ≤ ∑ j : ZMod N, ‖χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : ZMod N, Kodd (ZMod.toAddCircle j) := by
          apply Finset.sum_le_sum
          intro j _
          calc ‖χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
              = ‖χ j‖ * ‖completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ := norm_mul _ _
            _ ≤ 1 * Kodd (ZMod.toAddCircle j) :=
                mul_le_mul (DirichletCharacter.norm_le_one χ j)
                  ((hKodd (ZMod.toAddCircle j)).2 hs0 hs1)
                  (norm_nonneg _) zero_le_one
            _ = Kodd (ZMod.toAddCircle j) := one_mul _
  rw [hEq]
  show ‖(N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s
      + (N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ _
  calc ‖(N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s
        + (N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
      ≤ ‖(N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        + ‖(N : ℂ) ^ (-s) * ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ :=
          norm_add_le _ _
    _ = ‖(N : ℂ) ^ (-s)‖ * ‖∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        + ‖(N : ℂ) ^ (-s)‖ * ‖∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ (N : ℝ) * (∑ j : ZMod N, Keven (ZMod.toAddCircle j))
        + (N : ℝ) * (∑ j : ZMod N, Kodd (ZMod.toAddCircle j)) :=
          add_le_add (mul_le_mul hNpow hsum_even (norm_nonneg _) hN0)
            (mul_le_mul hNpow hsum_odd (norm_nonneg _) hN0)
    _ = (N : ℝ) * (∑ j : ZMod N, Keven (ZMod.toAddCircle j) +
          ∑ j : ZMod N, Kodd (ZMod.toAddCircle j)) := by ring

/-- Step 5: the `IsBigO` form `PhragmenLindelof.vertical_strip` consumes.
Take `c = 1 < π / 3` and `B = 1`: the Step-4 constant bound gives
`‖f z‖ ≤ K ≤ max K 0 * exp (exp |z.im|)` on the open strip. -/
theorem completedLFunction_isBigO_strip (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ c < Real.pi / 3, ∃ B : ℝ,
      DirichletCharacter.completedLFunction χ =O[
        Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨K, hK, hKb⟩ := completedLFunction_norm_le_of_mem_strip χ hχ
  refine ⟨1, by have hpi := Real.pi_gt_three; linarith, 1, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max K 0, ?_⟩
  rw [Filter.eventually_inf_principal]
  refine Filter.Eventually.of_forall fun z hz => ?_
  have hz' : z.re ∈ Set.Ioo (-1 : ℝ) 2 := hz
  have hz0 : -1 ≤ z.re := (Set.mem_Ioo.mp hz').1.le
  have hz1 : z.re ≤ 2 := (Set.mem_Ioo.mp hz').2.le
  have h1 : (1 : ℝ) ≤ Real.exp (Real.exp |z.im|) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (Real.exp_nonneg _)
  have hnorm : ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ = Real.exp (Real.exp |z.im|) := by
    rw [show (1 : ℝ) * Real.exp (1 * |z.im|) = Real.exp |z.im| by simp,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc ‖DirichletCharacter.completedLFunction χ z‖ ≤ K := hKb hz0 hz1
    _ ≤ max K 0 * Real.exp (Real.exp |z.im|) := by
        calc K ≤ max K 0 := le_max_left _ _
          _ = max K 0 * 1 := (mul_one _).symm
          _ ≤ max K 0 * Real.exp (Real.exp |z.im|) :=
              mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max K 0 * ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ := by rw [hnorm]

end ExplicitFormulaCore

