import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Chebyshev
import ExplicitFormulaCore.Continuity
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet

open MeasureTheory
open Filter
open scoped Topology

/-!
# Explicit-formula core — smoothed Perron formula (P1' + P2' + P3' + assembly)

Consolidator 3CORE-2 (Dec 9, 2026). Status: **proved, sorry-free** —
`smoothedPerron` (`Spec.smoothedPerron`) is proved here, unconditionally.
Merged from the three Lean-green Batch 1 files (all exit 0, standard
axioms only; no name collisions, no content dropped):
`MellinTransform.lean` (P1'), `VerticalIntegrable.lean` (P3'),
`PerronAssembly.lean` (P2' + conditional assembly). Those three files
are deleted; their content lives here. See
`research/PERRON-CONSOLIDATION.md` for the merge log.

## The σ = -2 correction — READ THIS FIRST (do not "fix" it back to σ = 2)

The brief's first draft of P1/P3 (Mellin transform identified at
`Re s > 1`, `VerticalIntegrable` at `σ = 2`, `MellinConvergent` at
`σ = 2`) is **false as stated for Mathlib's `mellin`**. The error is a
sign/convention slip, found independently by the P1, P3 and assembly
burners (see `research/PERRON-ASSEMBLY-NOTES.md` §4–§5 and the P1'/P3'
trace docs):

* Mathlib's `mellin f s = ∫ t in Ioi 0, (t : ℂ) ^ (s - 1) • f t`
  (no extra normalization, `t ^ (s - 1)` not `t ^ (-s - 1)`).
* `‖chebPsiSmooth χ t‖ ~ t` (for `χ = 1`, `~ t / 2`), so the Mellin
  integrand `t ^ (s - 1) • f t` is `~ t ^ s` at `∞` and is integrable
  only for `Re s < -1`. For `Re s > 1` the Bochner integral is the
  junk value `0` (integral of a non-integrable function), while
  `-(L'/L)(s) / (s * (s + 1)) ≠ 0`.
* The decomposition doc's kernel formula was also off by a sign in the
  second factor: `∫_n^∞ (1 - n/t) * t^(s-1) dt = n^s / (s * (s - 1))`,
  NOT `n^s / (s * (s + 1))` (checked by hand twice; the `s + 1` form
  is the kernel for the *classical* convention `t^(-s-1)`).

The TRUE identity, proved here as `mellin_chebPsiSmooth_of_re_lt_neg_one`,
is at negative `s`: for `Re s < -1`,
`mellin (chebPsiSmooth χ) s = -(L'/L)(-s) / (s * (s - 1))`.
The classical form is the corollary `mellin_chebPsiSmooth_neg`:
for `Re z > 1`, `mellin (chebPsiSmooth χ) (-z) = -(L'/L)(z) / (z * (z + 1))`.
The assembly inverts at `σ = -2` (not `σ = 2`) and substitutes
`t ↦ -t`, landing exactly on `Spec.smoothedPerron`.

Corrected inputs, all proved in this file:
* **P1'**: `∀ s : ℂ, s.re < -1 → mellin (chebPsiSmooth χ) s =
  -(deriv (LFunction χ) (-s) / LFunction χ (-s)) / (s * (s - 1))`.
* **P3'**: `Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ)`.
* **P2'**: `MellinConvergent (chebPsiSmooth χ) ((-2 : ℝ) : ℂ)`.
* **P4** (continuity) is proved in `Continuity.lean`.

No GRH is used anywhere: Perron at `Re s = 2` is unconditional
(absolute convergence).

Naming: `mellinInv_mellin_eq` lives in the ROOT namespace (there is no
`namespace` in `Mathlib/Analysis/MellinInversion.lean`); the
`Complex.mellinInv_mellin_eq` cited in the old `Spec.lean` docstring
does not exist under that name.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-! ## P1' — Mellin transform of the smoothed sum (from `MellinTransform.lean`) -/

open ArithmeticFunction in
omit [NeZero N] in
/-- The `n`-th extended summand vanishes: `Λ 0 = 0`. -/
theorem smoothTerm_zero (χ : DirichletCharacter ℂ N) (t : ℝ) :
    smoothTerm χ 0 t = 0 := by
  unfold smoothTerm
  simp

omit [NeZero N] in
/-- The `n`-th term integrand vanishes for `t ≤ n`: either the `if`
condition fails (`t < n`) or the weight `(1 - n/t)` vanishes (`t = n`). -/
theorem smoothTerm_mul_eq_zero_of_le (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ}
    {t : ℝ} (ht : t ≤ (n : ℝ)) :
    (t : ℂ) ^ (s - 1) * smoothTerm χ n t = 0 := by
  have hterm : smoothTerm χ n t = 0 := by
    unfold smoothTerm
    by_cases hle : (n : ℝ) ≤ t
    · have htn : t = (n : ℝ) := le_antisymm ht hle
      subst htn
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        rw [ite_eq_left le_rfl]
        simp [div_self hnc]
    · rw [ite_eq_right hle]
  rw [hterm, mul_zero]

omit [NeZero N] in
/-- Pointwise norm bound for the `n`-th term integrand on `t > n`:
`|1 - n/t| ≤ 1` there. -/
theorem term_norm_le (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ} {t : ℝ}
    (ht : (n : ℝ) < t) :
    ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖
      ≤ ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ * t ^ (s.re - 1) := by
  have htpos : (0 : ℝ) < t := by
    by_cases hn0 : n = 0
    · subst hn0
      simpa using ht
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith
  by_cases hn0 : n = 0
  · subst hn0
    rw [smoothTerm_zero, mul_zero, norm_zero]
    positivity
  · have hif : smoothTerm χ n t
        = (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (t : ℂ)) := by
      unfold smoothTerm
      rw [ite_eq_left ht.le]
    rw [hif]
    have hnorm1 : ‖(t : ℂ) ^ (s - 1)‖ = t ^ (s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos]
      congr 1
    have hcast : (1 - (n : ℂ) / (t : ℂ))
        = (((1 : ℝ) - (n : ℝ) / t : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast]
    have hnt : (0 : ℝ) ≤ (n : ℝ) / t := by positivity
    have hnt1 : (n : ℝ) / t ≤ 1 := div_le_one_of_le₀ ht.le htpos.le
    have habs : |(1 : ℝ) - (n : ℝ) / t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc ‖(t : ℂ) ^ (s - 1) * ((χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
            * (1 - (n : ℂ) / (t : ℂ)))‖
        = t ^ (s.re - 1)
            * (‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
              * |(1 : ℝ) - (n : ℝ) / t|) := by
          have h2 : ‖(1 - (n : ℂ) / (t : ℂ))‖ = |(1 : ℝ) - (n : ℝ) / t| := by
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_mul, hnorm1, norm_mul, h2]
      _ ≤ t ^ (s.re - 1) * ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg htpos.le _)
          calc ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
                * |(1 : ℝ) - (n : ℝ) / t|
              ≤ ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ * 1 :=
                mul_le_mul_of_nonneg_left habs (norm_nonneg _)
            _ = ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := mul_one _
      _ = ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ * t ^ (s.re - 1) :=
          mul_comm _ _

omit [NeZero N] in
/-- Kernel integral: for `n ≥ 1` and `Re s < 0`,
`∫_{t=n}^∞ t^(s-1) (1 - n/t) dt = n^s / (s (s-1))`.
Via FTC on `(n, ∞)` (`integral_Ioi_of_hasDerivAt_of_tendsto'`) with
antiderivative `t^s/s - n·t^(s-1)/(s-1)`. -/
theorem kernel_integral {n : ℝ} (hn : 1 ≤ n) {s : ℂ} (hs : s.re < 0) :
    ∫ t : ℝ in Set.Ioi n, (t : ℂ) ^ (s - 1) * (1 - (n : ℂ) / (t : ℂ))
      = (n : ℂ) ^ s / (s * (s - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < n)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have hre : (s - 1).re = 0 := by rw [h]; simp
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hre1 : (s - 1).re = s.re - 1 := by simp
  have hderiv : ∀ x ∈ Set.Ici n,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s - (n : ℂ) * (t : ℂ) ^ (s - 1) / (s - 1))
        ((x : ℂ) ^ (s - 1) - (n : ℂ) * (x : ℂ) ^ (s - 2)) x := by
    intro x hx
    have hnx : n ≤ x := hx
    have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < x)
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := by
      have h := (hasDerivAt_ofReal_cpow_const hx0 hs0).div_const s
      rwa [mul_div_cancel_left₀ _ hs0] at h
    have h2 : HasDerivAt (fun t : ℝ => (n : ℂ) * (t : ℂ) ^ (s - 1) / (s - 1))
        ((n : ℂ) * (x : ℂ) ^ (s - 2)) x := by
      have h := ((hasDerivAt_ofReal_cpow_const hx0 hs1).const_mul (n : ℂ)).div_const (s - 1)
      have heq : (n : ℂ) * ((s - 1) * (x : ℂ) ^ (s - 1 - 1)) / (s - 1)
          = (n : ℂ) * (x : ℂ) ^ (s - 2) := by
        rw [mul_div_assoc, mul_div_cancel_left₀ _ hs1, show s - 1 - 1 = s - 2 by ring]
      rwa [heq] at h
    exact h1.sub h2
  have hint : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) - (n : ℂ) * (t : ℂ) ^ (s - 2)) (Set.Ioi n) := by
    have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Ioi n) :=
      integrableOn_Ioi_cpow_of_lt (by rw [hre1]; linarith) (by linarith : (0 : ℝ) < n)
    have h2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2)) (Set.Ioi n) := by
      have e : s - 2 = (s - 1) - 1 := by ring
      rw [e]
      exact integrableOn_Ioi_cpow_of_lt
        (by rw [Complex.sub_re, Complex.one_re, hre1]; linarith)
        (by linarith : (0 : ℝ) < n)
    exact h1.sub (h2.const_mul (n : ℂ))
  have htend : Tendsto (fun t : ℝ => (t : ℂ) ^ s / s - (n : ℂ) * (t : ℂ) ^ (s - 1) / (s - 1))
      atTop (𝓝 0) := by
    have hpow : ∀ {z : ℂ}, z.re < 0 → Tendsto (fun t : ℝ => (t : ℂ) ^ z) atTop (𝓝 0) := by
      intro z hz
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hev : (fun t : ℝ => ‖(t : ℂ) ^ z‖) =ᶠ[atTop] (fun t : ℝ => t ^ z.re) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        exact Complex.norm_cpow_eq_rpow_re_of_pos ht z
      rw [tendsto_congr' hev]
      have hneg : (fun t : ℝ => t ^ z.re) = (fun t : ℝ => t ^ (-(-z.re))) := by
        simp only [neg_neg]
      rw [hneg]
      exact tendsto_rpow_neg_atTop (by linarith : 0 < -z.re)
    have h1 := (hpow hs).div_const s
    have h2 := ((hpow (by rw [hre1]; linarith : (s - 1).re < 0)).const_mul (n : ℂ)).div_const
      (s - 1)
    simpa only [zero_div, mul_zero, sub_zero] using h1.sub h2
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hcongr : ∫ t : ℝ in Set.Ioi n, (t : ℂ) ^ (s - 1) * (1 - (n : ℂ) / (t : ℂ))
      = ∫ t : ℝ in Set.Ioi n, ((t : ℂ) ^ (s - 1) - (n : ℂ) * (t : ℂ) ^ (s - 2)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hnt : (n : ℝ) < t := ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0 : ℝ) < t by linarith))
    have h2 : (t : ℂ) ^ (s - 1) / (t : ℂ) = (t : ℂ) ^ (s - 2) := by
      have h := Complex.cpow_sub (s - 1) (1 : ℂ) ht0
      rw [Complex.cpow_one] at h
      rw [show s - 1 - 1 = s - 2 by ring] at h
      exact h.symm
    calc (t : ℂ) ^ (s - 1) * (1 - (n : ℂ) / (t : ℂ))
        = (t : ℂ) ^ (s - 1) - (n : ℂ) * ((t : ℂ) ^ (s - 1) / (t : ℂ)) := by ring
      _ = (t : ℂ) ^ (s - 1) - (n : ℂ) * (t : ℂ) ^ (s - 2) := by rw [h2]
  rw [hcongr, hFTC]
  have hncpow : (n : ℂ) * (n : ℂ) ^ (s - 1) = (n : ℂ) ^ s := by
    have h := Complex.cpow_add (s - 1) (1 : ℂ) hnc
    rw [Complex.cpow_one] at h
    rw [show s - 1 + 1 = s by ring] at h
    rw [h]; ring
  rw [hncpow]
  field_simp
  ring

omit [NeZero N] in
/-- Each extended term integrand is integrable on `(0, ∞)` (for
`Re s < 0`): it vanishes on `(0, n]` and is `O(t^(Re s - 1))` on
`(n, ∞)`. -/
theorem term_integrable (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ} (hs : s.re < 0) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ 0 t) = fun _ => 0 := by
      funext t
      rw [smoothTerm_zero, mul_zero]
    rw [h0]
    exact integrable_zero _ _ _
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (n : ℝ) ∪ Set.Ioi (n : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (n : ℝ))).symm
    rw [hsplit]
    show IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
      (Set.Ioc 0 (n : ℝ) ∪ Set.Ioi (n : ℝ)) MeasureTheory.volume
    rw [integrableOn_union]
    constructor
    · have hEq : (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
          =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (n : ℝ))] (fun _ => 0) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        exact smoothTerm_mul_eq_zero_of_le χ n ht.2
      exact (integrable_zero _ _ _).congr hEq.symm
    · have hdom : IntegrableOn
          (fun t : ℝ => ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
            * t ^ (s.re - 1)) (Set.Ioi (n : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 1 < -1) hnpos).const_mul _
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
            (Set.Ioi (n : ℝ)) := by
          refine ContinuousOn.mul ?_ ((continuous_smoothTerm χ n).continuousOn)
          refine continuousOn_of_forall_continuousAt fun t ht => ?_
          have htn : (n : ℝ) < t := ht
          exact Complex.continuousAt_ofReal_cpow_const _ _
            (Or.inr (ne_of_gt (lt_trans hnpos htn)))
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        exact term_norm_le (s := s) χ n ht

omit [NeZero N] in
/-- The `n`-th term Mellin integral: the kernel integral times the
coefficient. -/
theorem term_integral (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ} (hs : s.re < 0) :
    ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * smoothTerm χ n t
      = (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ s / (s * (s - 1)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ 0 t) = fun _ => 0 := by
      funext t
      rw [smoothTerm_zero, mul_zero]
    rw [h0, integral_zero]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hint := term_integrable χ n hs
    have hdisj : Disjoint (Set.Ioc 0 (n : ℝ)) (Set.Ioi (n : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact absurd (lt_of_lt_of_le ht2 ht1.2) (lt_irrefl _)
    have hIoc : ∫ t : ℝ in Set.Ioc 0 (n : ℝ), (t : ℂ) ^ (s - 1) * smoothTerm χ n t = 0 := by
      have hEq : (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
          =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (n : ℝ))] (fun _ => 0) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        exact smoothTerm_mul_eq_zero_of_le χ n ht.2
      exact MeasureTheory.integral_eq_zero_of_ae hEq
    have hIoi : ∫ t : ℝ in Set.Ioi (n : ℝ), (t : ℂ) ^ (s - 1) * smoothTerm χ n t
        = (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
          * ((n : ℂ) ^ s / (s * (s - 1))) := by
      have hEq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
          (fun t : ℝ => ((χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ))
            * ((t : ℂ) ^ (s - 1) * (1 - (n : ℂ) / (t : ℂ))))
          (Set.Ioi (n : ℝ)) := by
        intro t ht
        dsimp only
        have hif : smoothTerm χ n t
            = (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
              * (1 - (n : ℂ) / (t : ℂ)) := by
          unfold smoothTerm
          rw [ite_eq_left ht.le]
        rw [hif]
        ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq,
        MeasureTheory.integral_const_mul,
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        kernel_integral (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1) hs]
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 (n : ℝ) ∪ Set.Ioi (n : ℝ) from
        (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (n : ℝ))).symm]
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_measure (MeasureTheory.Measure.restrict_mono_set _ Set.Ioc_subset_Ioi_self))
      (hint.mono_measure (MeasureTheory.Measure.restrict_mono_set _ (Set.Ioi_subset_Ioi hnpos.le))), hIoc, zero_add, hIoi,
      mul_div_assoc]

omit [NeZero N] in
/-- Norm bound for the `n`-th term Mellin integral, for `Re s < -1`:
the integral of the norm is at most `‖χ(n)Λ(n)‖ · n^(Re s) / (-Re s)`.
The right-hand side is summable in `n` (it is the norm of the
`Λχ`-Dirichlet-series term at `-s`, up to the constant `1/(-Re s)`). -/
theorem term_norm_integral_le (χ : DirichletCharacter ℂ N) (n : ℕ) {s : ℂ}
    (hs : s.re < -1) :
    ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖
      ≤ ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
        * (n : ℝ) ^ s.re / (-s.re) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) * smoothTerm χ 0 t‖) = fun _ => 0 := by
      funext t
      rw [smoothTerm_zero, mul_zero, norm_zero]
    rw [h0, integral_zero]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hs0 : s.re < 0 := by linarith
    have hintN := (term_integrable χ n hs0).norm
    have hdisj : Disjoint (Set.Ioc 0 (n : ℝ)) (Set.Ioi (n : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact absurd (lt_of_lt_of_le ht2 ht1.2) (lt_irrefl _)
    have hIoc : ∫ t : ℝ in Set.Ioc 0 (n : ℝ),
        ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖ = 0 := by
      have hEq : (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖)
          =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (n : ℝ))] (fun _ => 0) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [smoothTerm_mul_eq_zero_of_le χ n ht.2, norm_zero]
      exact MeasureTheory.integral_eq_zero_of_ae hEq
    have hsplit : (∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖)
        = ∫ t : ℝ in Set.Ioi (n : ℝ), ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖ := by
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 (n : ℝ) ∪ Set.Ioi (n : ℝ) from
          (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (n : ℝ))).symm,
        MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
          (hintN.mono_measure (MeasureTheory.Measure.restrict_mono_set _ Set.Ioc_subset_Ioi_self))
          (hintN.mono_measure (MeasureTheory.Measure.restrict_mono_set _ (Set.Ioi_subset_Ioi hnpos.le))),
        hIoc, zero_add]
    rw [hsplit]
    have hle : ∫ t : ℝ in Set.Ioi (n : ℝ), ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖
        ≤ ∫ t : ℝ in Set.Ioi (n : ℝ),
          ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ * t ^ (s.re - 1) := by
      refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
      · exact hintN.mono_measure
          (MeasureTheory.Measure.restrict_mono_set _ (Set.Ioi_subset_Ioi hnpos.le))
      · exact (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 1 < -1) hnpos).const_mul _
      · intro t ht
        exact term_norm_le χ n ht
    refine le_trans hle ?_
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : s.re - 1 < -1) hnpos,
      show s.re - 1 + 1 = s.re by ring]
    rw [show (-(n : ℝ) ^ s.re) / s.re = (n : ℝ) ^ s.re / (-s.re) by
      rw [div_neg, neg_div]]
    rw [← mul_div_assoc]

omit [NeZero N] in
/-- The smoothed sum is the `tsum` of its extended summands, for `t > 0`. -/
theorem chebPsiSmooth_eq_tsum_smoothTerm (χ : DirichletCharacter ℂ N) {t : ℝ} :
    chebPsiSmooth χ t = ∑' n : ℕ, smoothTerm χ n t := by
  rw [chebPsiSmooth_eq_sum_smoothTerm χ t]
  symm
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  have hgt : ⌊t⌋₊ < n := by omega
  unfold smoothTerm
  by_cases h0 : n = 0
  · subst h0
    simp
  · rw [ite_eq_right (show ¬ (n : ℝ) ≤ t by
      have h1 : (⌊t⌋₊ : ℝ) < (n : ℝ) := by exact_mod_cast hgt
      have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      have h3 : (⌊t⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        have h4 : ⌊t⌋₊ + 1 ≤ n := hgt
        exact_mod_cast h4
      linarith)]

/-- (P1') The Mellin transform of the smoothed sum, for `Re s < -1`:
`mellin (chebPsiSmooth χ) s = -(L'/L)(-s) / (s * (s - 1))`.
This is the corrected form of the brief's P1 (which was false for
Mathlib's `mellin` — see the module docstring); it matches the
hypothesis `hP1` of `smoothedPerron_conditional` in this file
character for character. -/
theorem mellin_chebPsiSmooth_of_re_lt_neg_one (χ : DirichletCharacter ℂ N) :
    ∀ s : ℂ, s.re < -1 →
      mellin (chebPsiSmooth χ) s =
        -(deriv (DirichletCharacter.LFunction χ) (-s)
          / DirichletCharacter.LFunction χ (-s)) / (s * (s - 1)) := by
  intro s hs
  have hs1 : 1 < (-s).re := by
    rw [Complex.neg_re]
    linarith
  have hs0 : s.re < 0 := by linarith
  have hsum : LSeriesSummable
      ((fun n : ℕ => (χ n : ℂ)) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (-s) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ in Set.Ioi 0,
      ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖) := by
    have hsumN : Summable (fun n : ℕ =>
        ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (-s) n‖) :=
      summable_norm_iff.mpr hsum
    have hbound : ∀ n : ℕ,
        ∫ t : ℝ in Set.Ioi 0, ‖(t : ℂ) ^ (s - 1) * smoothTerm χ n t‖
          ≤ ‖LSeries.term ((fun n : ℕ => (χ n : ℂ))
              * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (-s) n‖ / (-s.re) := by
      intro n
      refine le_trans (term_norm_integral_le χ n hs) ?_
      by_cases hn0 : n = 0
      · subst hn0
        rw [LSeries.norm_term_eq, ite_eq_left rfl]
        simp
      · rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.neg_re]
        have hfn : ‖((fun n : ℕ => (χ n : ℂ))
              * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n‖
            = ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := rfl
        have h1 : (n : ℝ) ^ (-s.re) = ((n : ℝ) ^ s.re)⁻¹ := by
          rw [← Real.rpow_neg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
        rw [hfn]
        apply le_of_eq
        rw [h1]
        simp only [div_eq_mul_inv, inv_inv]
    refine Summable.of_norm_bounded (hsumN.div_const (-s.re)) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))]
    exact hbound n
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (F := fun n (t : ℝ) => (t : ℂ) ^ (s - 1) * smoothTerm χ n t)
    (fun n => term_integrable χ n hs0) hnorm
  have htsum : ∑' n : ℕ, ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * smoothTerm χ n t
      = ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * chebPsiSmooth χ t := by
    rw [hswap.tsum_eq]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [chebPsiSmooth_eq_tsum_smoothTerm χ, tsum_mul_left]
  calc mellin (chebPsiSmooth χ) s
      = ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * chebPsiSmooth χ t := by
        simp only [mellin, smul_eq_mul]
    _ = ∑' n : ℕ, ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * smoothTerm χ n t :=
        htsum.symm
    _ = ∑' n : ℕ, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ s
          / (s * (s - 1)) := by
        apply tsum_congr
        intro n
        exact term_integral χ n hs0
    _ = (∑' n : ℕ, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ s)
          / (s * (s - 1)) := by
        rw [tsum_div_const]
    _ = LSeries ((fun n : ℕ => (χ n : ℂ))
          * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (-s) / (s * (s - 1)) := by
        congr 1
        unfold LSeries
        apply tsum_congr
        intro n
        by_cases hn0 : n = 0
        · subst hn0
          simp
        · rw [LSeries.term_of_ne_zero hn0]
          simp only [Pi.mul_apply]
          rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_neg]
    _ = -(deriv (DirichletCharacter.LFunction χ) (-s)
          / DirichletCharacter.LFunction χ (-s)) / (s * (s - 1)) := by
        -- `neg_logDeriv_LFunction_eq` is stated as `(-deriv)/L = LSeries`,
        -- while the goal has `-(deriv/L)`; `neg_div` (which is
        -- `-b / a = -(b / a)`) bridges the two, used backwards.
        -- (Do NOT `rw [neg_div]` on the goal itself: it matches the whole
        -- quotient and moves the negation outside it.)
        have hlog : -(deriv (DirichletCharacter.LFunction χ) (-s)
              / DirichletCharacter.LFunction χ (-s))
            = LSeries ((fun n : ℕ => (χ n : ℂ))
              * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (-s) := by
          rw [← neg_div]
          exact neg_logDeriv_LFunction_eq χ hs1
        rw [hlog]

/-- Classical form of (P1'): for `Re z > 1`, the Mellin transform at
`-z` is `-(L'/L)(z) / (z * (z + 1))`. This is the form the brief's P1
was aiming at, with the Mellin argument negated to match Mathlib's
`t^(s-1)` convention. -/
theorem mellin_chebPsiSmooth_neg (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    mellin (chebPsiSmooth χ) (-z)
      = -(deriv (DirichletCharacter.LFunction χ) z
          / DirichletCharacter.LFunction χ z) / (z * (z + 1)) := by
  have h := mellin_chebPsiSmooth_of_re_lt_neg_one χ (s := -z)
    (by rw [Complex.neg_re]; linarith)
  rw [neg_neg] at h
  have heq : (-z) * ((-z) - 1) = z * (z + 1) := by ring
  rw [heq] at h
  exact h

#print axioms mellin_chebPsiSmooth_of_re_lt_neg_one
#print axioms mellin_chebPsiSmooth_neg

/-! ## P3' — vertical integrability on `Re s = -2` (from `VerticalIntegrable.lean`) -/

/-- The uniform bound on `‖(L'/L)(s)‖` for `s.re = 2`: the `ℓ¹`-norm
of the Dirichlet series of `χΛ` at `s = 2`, i.e.
`∑' n, ‖term (χΛ) 2 n‖`. It is finite because the series converges
absolutely at `Re s = 2` (`LSeriesSummable_twist_vonMangoldt`), and it
bounds the series at every `s` with `s.re = 2` because
`‖term (χΛ) s n‖ = ‖term (χΛ) 2 n‖` (both are `‖χ(n)Λ(n)‖ / n²` for
`n ≠ 0`, by `LSeries.norm_term_eq`). -/
noncomputable def logDerivBound (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖

omit [NeZero N] in
/-- The bound is nonnegative (a `tsum` of norms). -/
theorem logDerivBound_nonneg (χ : DirichletCharacter ℂ N) : 0 ≤ logDerivBound χ :=
  tsum_nonneg fun _ => norm_nonneg _

omit [NeZero N] in
/-- Summability of the norms of the `χΛ` Dirichlet-series terms at any
`s` with `1 < s.re`. From `LSeriesSummable_twist_vonMangoldt` (absolute
convergence at `Re s > 1`) plus `summable_norm_iff`. -/
theorem summable_norm_term_twist_vonMangoldt (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
  summable_norm_iff.mpr (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)

omit [NeZero N] in
/-- (a) Uniform bound: `‖LSeries (χΛ) s‖ ≤ logDerivBound χ` for all `s`
with `s.re = 2` — in particular at `s = 2 - it` for every `t ∈ ℝ`
(the point where (P1') evaluates `-(L'/L)` on the line `Re s = -2`).
The `tsum` of the terms is bounded by the `tsum` of the norms
(`norm_tsum_le_tsum_norm`), and the norm-tsum is independent of `s`
(among `s.re = 2`) because `‖n^s‖ = n ^ s.re = n²`
(`LSeries.norm_term_eq`). -/
theorem norm_LSeries_twist_vonMangoldt_le_of_re_eq_two (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re = 2) :
    ‖LSeries ((fun n : ℕ => (χ n : ℂ)) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤ logDerivBound χ := by
  have hs1 : (1 : ℝ) < s.re := by rw [hs]; norm_num
  have hsumm := summable_norm_term_twist_vonMangoldt χ hs1
  have h2re : ((2 : ℂ)).re = 2 := rfl
  calc ‖LSeries ((fun n : ℕ => (χ n : ℂ)) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      = ‖∑' n, LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ = ∑' n, ‖LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := by
        apply tsum_congr
        intro n
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs, h2re]
    _ = logDerivBound χ := rfl

/-- `‖-2 + it‖² = 4 + t²`, via `normSq`. -/
theorem norm_sq_neg_two_add_mul_I (t : ℝ) :
    ‖(-2 : ℂ) + t * Complex.I‖ ^ 2 = 4 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- `‖-3 + it‖² = 9 + t²`, via `normSq`. -/
theorem norm_sq_neg_three_add_mul_I (t : ℝ) :
    ‖(-3 : ℂ) + t * Complex.I‖ ^ 2 = 9 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- `√(1 + t²) ≤ ‖-2 + it‖`. -/
theorem sqrt_one_add_sq_le_norm_neg_two_add_I (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ ‖(-2 : ℂ) + t * Complex.I‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_neg_two_add_mul_I]
  linarith

/-- `√(1 + t²) ≤ ‖-3 + it‖`. -/
theorem sqrt_one_add_sq_le_norm_neg_three_add_I (t : ℝ) :
    Real.sqrt (1 + t ^ 2) ≤ ‖(-3 : ℂ) + t * Complex.I‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_neg_three_add_mul_I]
  linarith

/-- (a) Kernel bound: `‖((-2+it)(-3+it))⁻¹‖ ≤ (1 + t²)⁻¹`. Both factors
satisfy `‖k + it‖ ≥ √(1 + t²)`, so the product of the norms is `≥ 1 + t²`. -/
theorem norm_inv_kernel_le (t : ℝ) :
    ‖((-2 + t * Complex.I) * (-3 + t * Complex.I))⁻¹‖ ≤ (1 + t ^ 2)⁻¹ := by
  have hden : (1 : ℝ) + t ^ 2 ≤ ‖(-2 + t * Complex.I) * (-3 + t * Complex.I)‖ := by
    rw [norm_mul]
    calc (1 : ℝ) + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(-2 : ℂ) + t * Complex.I‖ * ‖(-3 : ℂ) + t * Complex.I‖ :=
          mul_le_mul (sqrt_one_add_sq_le_norm_neg_two_add_I t)
            (sqrt_one_add_sq_le_norm_neg_three_add_I t) (by positivity) (norm_nonneg _)
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [norm_inv]
  exact inv_anti₀ hpos hden

omit [NeZero N] in
/-- (a) Measurability of `t ↦ LSeries (χΛ) (2 - it)`: the `L`-series is
a `tsum` of terms, each of which is continuous in `t` (a constant
divided by `(n:ℂ)^(2-it)`, continuous by `continuous_const_cpow`), so
`Measurable.tsum` applies. -/
theorem measurable_LSeries_twist_vonMangoldt_sub (χ : DirichletCharacter ℂ N) :
    Measurable fun t : ℝ => LSeries ((fun n : ℕ => (χ n : ℂ)) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - t * Complex.I) := by
  have hline : Continuous fun t : ℝ => (2 : ℂ) - (t : ℂ) * Complex.I :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have hterm : ∀ n : ℕ, Measurable fun t : ℝ =>
      LSeries.term ((fun n : ℕ => (χ n : ℂ)) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - t * Complex.I) n := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hne : NeZero (n : ℂ) := ⟨by exact_mod_cast hn⟩
      have hcont : Continuous fun t : ℝ => (n : ℂ) ^ (2 - t * Complex.I) :=
        (continuous_const_cpow (n : ℂ)).comp hline
      simp only [LSeries.term_of_ne_zero hn]
      exact hcont.measurable.const_div _
  exact Measurable.tsum hterm

/-- (P3'), UNCONDITIONAL. `VerticalIntegrable (mellin
(chebPsiSmooth χ)) (-2 : ℝ)`, proved by applying the proved (P1')
`mellin_chebPsiSmooth_of_re_lt_neg_one` (merged above) in place of the
hypothesis `hP1` this lemma carried in `VerticalIntegrable.lean`.
This is exactly the `hP3` that `smoothedPerron_conditional` takes.
The proof: on the line `Re s = -2` the Mellin transform equals
`LSeries (χΛ) (2-it) / ((-2+it)(-3+it))` (by `hP1` plus
`neg_logDeriv_LFunction_eq` at `2 - it`); that function is measurable
(the `L`-series piece above, divided by the continuous denominator)
and pointwise bounded by `logDerivBound χ * (1 + t²)⁻¹` (the uniform
bound plus the kernel bound), which is integrable
(`integrable_inv_one_add_sq`); conclude by `Integrable.mono'` and
transfer back with `Integrable.congr`. -/
theorem verticalIntegrable_mellin_chebPsiSmooth_neg_two (χ : DirichletCharacter ℂ N) :
    Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ) := by
  -- Pointwise identification on the line `Re s = -2`. The `rw [← neg_div]`
  -- step bridges (P1')'s `-(deriv / LFunction)` form to
  -- `neg_logDeriv_LFunction_eq`'s `(-deriv) / LFunction` form. Note the
  -- direction and the swapped arguments: `neg_div : -b / a = -(b / a)`,
  -- so it is `← neg_div` that pulls the negation inside the quotient.
  -- (`simp only [neg_div]` is WRONG here: it pushes the negation
  -- outward over the whole quotient.)
  have hval : ∀ t : ℝ, mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑t * Complex.I) =
      LSeries ((fun n : ℕ => (χ n : ℂ)) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - ↑t * Complex.I) /
          (((-2 : ℂ) + ↑t * Complex.I) * ((-3 : ℂ) + ↑t * Complex.I)) := by
    intro t
    have hre : (↑(-2 : ℝ) + ↑t * Complex.I : ℂ).re < -1 := by
      have h : (↑(-2 : ℝ) + ↑t * Complex.I : ℂ).re = -2 := by simp
      rw [h]; norm_num
    rw [mellin_chebPsiSmooth_of_re_lt_neg_one χ _ hre]
    have e1 : (-(↑(-2 : ℝ) + ↑t * Complex.I) : ℂ) = 2 - ↑t * Complex.I := by
      have hcast : (↑(-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_cast
      rw [hcast]
      ring
    rw [e1, ← neg_div]
    have h2re : (1 : ℝ) < (2 - ↑t * Complex.I).re := by
      have h : (2 - ↑t * Complex.I).re = 2 := by simp
      rw [h]; norm_num
    rw [neg_logDeriv_LFunction_eq χ h2re]
    congr 1
    have hcast : (↑(-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_cast
    rw [hcast]
    ring
  -- Integrability of the explicit formula.
  have hint : Integrable (fun t : ℝ =>
      LSeries ((fun n : ℕ => (χ n : ℂ)) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - ↑t * Complex.I) /
          (((-2 : ℂ) + ↑t * Complex.I) * ((-3 : ℂ) + ↑t * Complex.I))) := by
    have hden_meas : Measurable fun t : ℝ =>
        ((-2 : ℂ) + ↑t * Complex.I) * ((-3 : ℂ) + ↑t * Complex.I) := by
      have hline2 : Continuous fun t : ℝ => (-2 : ℂ) + (t : ℂ) * Complex.I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hline3 : Continuous fun t : ℝ => (-3 : ℂ) + (t : ℂ) * Complex.I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hline2.mul hline3).measurable
    refine Integrable.mono'
      (g := fun t : ℝ => logDerivBound χ * (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    · exact integrable_inv_one_add_sq.const_mul _
    · exact ((measurable_LSeries_twist_vonMangoldt_sub χ).div hden_meas).aestronglyMeasurable
    · filter_upwards with t
      have hs2 : (2 - ↑t * Complex.I).re = 2 := by simp
      have hL := norm_LSeries_twist_vonMangoldt_le_of_re_eq_two χ hs2
      have hC := logDerivBound_nonneg χ
      have hden : (1 : ℝ) + t ^ 2 ≤
          ‖(-2 : ℂ) + ↑t * Complex.I‖ * ‖(-3 : ℂ) + ↑t * Complex.I‖ := by
        calc (1 : ℝ) + t ^ 2 = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(-2 : ℂ) + ↑t * Complex.I‖ * ‖(-3 : ℂ) + ↑t * Complex.I‖ :=
              mul_le_mul (sqrt_one_add_sq_le_norm_neg_two_add_I t)
                (sqrt_one_add_sq_le_norm_neg_three_add_I t) (by positivity) (norm_nonneg _)
      have hpos : (0 : ℝ) < (1 : ℝ) + t ^ 2 := by positivity
      rw [norm_div, norm_mul]
      calc ‖LSeries ((fun n : ℕ => (χ n : ℂ)) *
              fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 - ↑t * Complex.I)‖ /
              (‖(-2 + ↑t * Complex.I)‖ * ‖(-3 + ↑t * Complex.I)‖)
          ≤ logDerivBound χ / (1 + t ^ 2) := by gcongr
        _ = logDerivBound χ * (1 + t ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  -- Transfer back to the Mellin transform.
  unfold Complex.VerticalIntegrable
  refine Integrable.congr hint ?_
  filter_upwards with t
  exact (hval t).symm

/-! ## P2' + conditional assembly (from `PerronAssembly.lean`) -/

open MeasureTheory
open scoped Topology

/-- `log t ≤ 2 * √t` for `t ≥ 1`: `log t = 2 log √t ≤ 2 (√t - 1)`. -/
theorem log_le_two_mul_sqrt {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have ht0 : (0:ℝ) < t := by linarith
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0.le]
    ring
  rw [h1]
  have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
  have h3 : (0:ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  linarith

omit [NeZero N] in
/-- (P2') The smoothed sum is Mellin-convergent at `σ = -2` (NOT at
`σ = 2` — see the module docstring). Via `mellinConvergent_of_isBigO_rpow`
with `a = -3/2`, `b = -3`: at `∞`, `‖f t‖ ≤ t log t ≤ 2 t ^ (3/2)`;
near `0`, `f = 0`; local integrability is P4
(`continuous_chebPsiSmooth`). -/
theorem mellinConvergent_chebPsiSmooth_neg_two (χ : DirichletCharacter ℂ N) :
    MellinConvergent (chebPsiSmooth χ) ((-2 : ℝ) : ℂ) := by
  have hfc : LocallyIntegrableOn (chebPsiSmooth χ) (Set.Ioi 0) :=
    (continuous_chebPsiSmooth χ).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hf_top : (chebPsiSmooth χ) =O[Filter.atTop] fun t : ℝ => t ^ ((3:ℝ)/2) := by
    apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with t ht
    have ht0 : (0:ℝ) < t := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ t) _)]
    calc ‖chebPsiSmooth χ t‖ ≤ t * Real.log t := chebPsiSmooth_norm_le χ ht
      _ ≤ t * (2 * Real.sqrt t) := by
          apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ t by linarith)
          exact log_le_two_mul_sqrt ht
      _ = 2 * (t ^ (1:ℝ) * t ^ ((1:ℝ)/2)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
          ring
      _ = 2 * t ^ ((3:ℝ)/2) := by
          congr 1
          rw [← Real.rpow_add ht0]
          norm_num
  have hf_top' : (chebPsiSmooth χ) =O[Filter.atTop] fun t : ℝ => t ^ (-(-3/2 : ℝ)) := by
    have heq : (fun t : ℝ => t ^ ((3:ℝ)/2)) = (fun t : ℝ => t ^ (-(-3/2 : ℝ))) := by
      funext t
      congr 1
      norm_num
    rwa [heq] at hf_top
  have hf_bot : (chebPsiSmooth χ) =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-3 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [Set.mem_Ioo] at ht
    rw [chebPsiSmooth_eq_zero_of_lt_one χ ht.2]
    simp
  have hs_top : (((-2 : ℝ) : ℂ)).re < (-3/2 : ℝ) := by norm_num [Complex.ofReal_re]
  have hs_bot : (-3 : ℝ) < (((-2 : ℝ) : ℂ)).re := by norm_num [Complex.ofReal_re]
  exact mellinConvergent_of_isBigO_rpow hfc hf_top' hs_top hf_bot hs_bot

/-- (P) Smoothed Perron formula, conditional on the corrected P1'/P3'
inputs (see the module docstring for why these are the correct forms:
the brief's `σ = 2` versions are false for Mathlib's `mellin`).
The P2' input is PROVED above; P4 is proved in `Continuity.lean`.
Both hypotheses are proved in this file (P1' above, P3' above), so the
unconditional `smoothedPerron` at the end of this file is the one-line
application of this theorem to them. -/
theorem smoothedPerron_conditional (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x)
    (hP1 : ∀ s : ℂ, s.re < -1 →
      mellin (chebPsiSmooth χ) s =
        -(deriv (DirichletCharacter.LFunction χ) (-s)
          / DirichletCharacter.LFunction χ (-s)) / (s * (s - 1)))
    (hP3 : Complex.VerticalIntegrable (mellin (chebPsiSmooth χ)) (-2 : ℝ)) :
    chebPsiSmooth χ x = (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (-(deriv (DirichletCharacter.LFunction χ) (2 + t * Complex.I)
        / DirichletCharacter.LFunction χ (2 + t * Complex.I))) *
        (x : ℂ) ^ (2 + t * Complex.I) / ((2 + t * Complex.I) * (3 + t * Complex.I)) := by
  have hx0 : 0 < x := by linarith
  -- P4, proved in Continuity.lean: the smoothed sum is continuous.
  have hcont : ContinuousAt (chebPsiSmooth χ) x := (continuous_chebPsiSmooth χ).continuousAt
  -- Mellin inversion at σ = -2, with P2' proved above.
  have hInv := mellinInv_mellin_eq (-2 : ℝ) (chebPsiSmooth χ) hx0
    (mellinConvergent_chebPsiSmooth_neg_two χ) hP3 hcont
  -- Pointwise identity for the inversion integrand after the change of
  -- variables `t ↦ -t`: at `y = -t` the P1' formula gives exactly the
  -- `Spec.smoothedPerron` integrand, since `-(-2 - t·i) = 2 + t·i` and
  -- `(-2 - t·i) * (-3 - t·i) = (2 + t·i) * (3 + t·i)`.
  have hpt : ∀ t : ℝ,
      (x : ℂ) ^ (-(↑(-2 : ℝ) + ↑(-t) * Complex.I)) •
        mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑(-t) * Complex.I)
      = (-(deriv (DirichletCharacter.LFunction χ) (2 + ↑t * Complex.I)
          / DirichletCharacter.LFunction χ (2 + ↑t * Complex.I))) *
          (x : ℂ) ^ (2 + ↑t * Complex.I)
          / ((2 + ↑t * Complex.I) * (3 + ↑t * Complex.I)) := by
    intro t
    have hre : (↑(-2 : ℝ) + ↑(-t) * Complex.I : ℂ).re < -1 := by simp
    rw [hP1 _ hre, smul_eq_mul]
    have e1 : (-(↑(-2 : ℝ) + ↑(-t) * Complex.I) : ℂ) = 2 + ↑t * Complex.I := by
      push_cast
      ring
    have e2 : ((↑(-2 : ℝ) + ↑(-t) * Complex.I)
        * (↑(-2 : ℝ) + ↑(-t) * Complex.I - 1) : ℂ)
        = (2 + ↑t * Complex.I) * (3 + ↑t * Complex.I) := by
      push_cast
      ring
    rw [e1, e2]
    ring
  -- The integral identity: inversion integral = target integral, via the
  -- substitution `t ↦ -t` (`Measure.integral_comp_mul_left` at `a = -1`).
  have hInt : (∫ y : ℝ, (x : ℂ) ^ (-(↑(-2 : ℝ) + ↑y * Complex.I)) •
        mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑y * Complex.I))
      = ∫ t : ℝ, (-(deriv (DirichletCharacter.LFunction χ) (2 + ↑t * Complex.I)
          / DirichletCharacter.LFunction χ (2 + ↑t * Complex.I))) *
          (x : ℂ) ^ (2 + ↑t * Complex.I)
          / ((2 + ↑t * Complex.I) * (3 + ↑t * Complex.I)) := by
    have hsub : (∫ y : ℝ, (x : ℂ) ^ (-(↑(-2 : ℝ) + ↑y * Complex.I)) •
          mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑y * Complex.I))
        = ∫ t : ℝ, (x : ℂ) ^ (-(↑(-2 : ℝ) + ↑(-t) * Complex.I)) •
          mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑(-t) * Complex.I) := by
      have h := MeasureTheory.Measure.integral_comp_mul_left
        (fun y : ℝ => (x : ℂ) ^ (-(↑(-2 : ℝ) + ↑y * Complex.I)) •
          mellin (chebPsiSmooth χ) (↑(-2 : ℝ) + ↑y * Complex.I)) (-1 : ℝ)
      simp only [neg_one_mul, inv_neg_one, abs_neg, abs_one, one_smul] at h
      exact h.symm
    rw [hsub]
    apply integral_congr_ae
    filter_upwards with t
    exact hpt t
  -- Assemble: rewrite the goal via inversion, unfold `mellinInv`, convert
  -- the real scalar to a complex factor, and apply the integral identity.
  rw [← hInv]
  unfold mellinInv
  rw [Complex.real_smul, hInt]
  push_cast
  ring

/-- (P) Smoothed Perron formula, UNCONDITIONAL — `Spec.smoothedPerron`,
proved. The one-line application of `smoothedPerron_conditional` to the
proved P1' (`mellin_chebPsiSmooth_of_re_lt_neg_one`) and P3'
(`verticalIntegrable_mellin_chebPsiSmooth_neg_two`) in this file.
Statement copied byte-for-byte from `Spec.smoothedPerron`; do not edit it
here — it is the classical formula on `Re s = 2`, recovered from the
`σ = -2` inversion by the `t ↦ -t` substitution. -/
theorem smoothedPerron (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x) :
    chebPsiSmooth χ x = (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (-(deriv (DirichletCharacter.LFunction χ) (2 + t * Complex.I)
        / DirichletCharacter.LFunction χ (2 + t * Complex.I))) *
        (x : ℂ) ^ (2 + t * Complex.I) / ((2 + t * Complex.I) * (3 + t * Complex.I)) :=
  smoothedPerron_conditional χ hx
    (mellin_chebPsiSmooth_of_re_lt_neg_one χ)
    (verticalIntegrable_mellin_chebPsiSmooth_neg_two χ)

end ExplicitFormulaCore

/-! ### Axiom audit (run by the consolidator; see `research/PERRON-CONSOLIDATION.md`) -/
#print axioms ExplicitFormulaCore.mellin_chebPsiSmooth_of_re_lt_neg_one
#print axioms ExplicitFormulaCore.mellin_chebPsiSmooth_neg
#print axioms ExplicitFormulaCore.verticalIntegrable_mellin_chebPsiSmooth_neg_two
#print axioms ExplicitFormulaCore.mellinConvergent_chebPsiSmooth_neg_two
#print axioms ExplicitFormulaCore.smoothedPerron_conditional
#print axioms ExplicitFormulaCore.smoothedPerron
