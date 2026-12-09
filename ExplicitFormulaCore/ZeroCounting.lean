import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Spec
import ExplicitFormulaCore.CompletedGrowth
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory
open scoped Topology

/-!
# Explicit-formula core — zero counting `N(T, χ) ≪ T log (qT)` (piece N)

Burner 3CORE-2 (Dec 8–9, 2026). Status: **PROVED — Lean exit 0, standard
axioms only** (`lake env lean ExplicitFormulaCore/ZeroCounting.lean`,
Dec 9; see `research/N-TRACE.md` for the check record, including the
`#print axioms` output for `zeroCount_bound_nonprincipal`).

`circle_bound` was the last sorry; it is proved below (K = 30) via the
strip bound (Phragmén–Lindelöf + the N5 growth bound), functional-equation
reflection for `Re z < -1`, and the direct `L·γ` bound for `Re z > 2`.
No `sorry` remains in this file.

## What is in this file (N1–N4, dependency order)

* (N0) `LZeros_finite_of_isCompact` — zeros of `L(s, χ)` in a compact set
  are finite (χ ≠ 1), via isolated zeros + `codiscreteWithin`. This has
  the EXACT statement of `Spec.lean`'s sorry-marked
  `zeros_finite_of_isCompact` (renamed to avoid clashing with the imported
  Spec version); it is the lemma that must replace that sorry in `Spec`.
* (N1) `completedLFunction_analyticOnNhd`, `completedLFunction_two_ne_zero`,
  `completedLFunction_eq_zero_iff_of_mem_strip` — the completed function
  is entire (χ ≠ 1), nonzero at `s = 2`, and has the same zeros as `L` in
  the strip.
* (N2) `zeros_mem_closedBall_two` — geometry (checked: the doc's
  `√(T²+4) ≤ T+2` is right, but the triangle bound gives `T+2` directly),
  plus the counting definitions `zerosUpToN` / `zeroCountN` and the
  divisor comparison `zeroCountN_le_divisor_finsum`.
* (N3) Boundary bounds for the completed function on `Re s = 2` and
  `Re s = -1` (`completedLFunction_norm_le_on_re_two`,
  `completedLFunction_norm_le_on_re_neg_one`), resting on the elementary
  gamma bound `gamma_norm_le_two_of_re` and the Dirichlet-series bound
  `LFunction_norm_le_on_re_two`. The *circle* bound itself is
  `circle_bound` — see below.
* (N4) `zeroCount_le_of_circleBound` and `zeroCount_bound_of_circleBound` —
  Jensen assembly, conditional only on a circle bound, no `sorry`.

## The former single `sorry` in this file

`circle_bound` was the ONLY sorry; it is now proved (K = 30, see its
doc comment). Zero sorries remain in this file. The route, corrected
against `research/GAMMA-BOUNDS-AUDIT.md`:

1. A factorwise gamma bound on the whole circle is FALSE as stated:
   `Γ(s/2)` has poles at `s ∈ {0, -2, -4, …}` and the circle passes
   (for integer-ish `T`) essentially through them. The trivial zeros of
   `L` cancel those poles in the *product* `completed = L · γ`, so the
   bound must be proved for the completed function as a whole, not
   factorwise. The route is: boundary bounds on `Re s = 2` and
   `Re s = -1` (proved in this file) + `PhragmenLindelof.vertical_strip`
   (exists in Mathlib) to interpolate across the strip.
2. The gamma bounds are NOT the only new analysis: the Phragmén–Lindelöf
   step needs a crude a-priori polynomial growth bound for the completed
   function in the strip `-1 ≤ Re s ≤ 2` (to feed PL's `IsBigO`
   hypothesis). That bound is now proved in
   `ExplicitFormulaCore/CompletedGrowth.lean`
   (`completedLFunction_isBigO_strip`, N5, Dec 8).

## The final theorem

`zeroCount_bound_nonprincipal` is stated for `zeroCountN` (this file's
own counting function, defined from the proved finiteness lemma) rather
than `Spec.zeroCount`, because `Spec.zerosUpTo` is built on the
sorry-marked `zeros_finite_of_isCompact` and any theorem about it would
inherit `sorryAx` through the definition. Once `LZeros_finite_of_isCompact`
is swapped into `Spec` (mechanical: same statement), `zeroCountN` and
`Spec.zeroCount` coincide by proof irrelevance and
`zeroCount_bound_nonprincipal` becomes `Spec.zeroCount_bound` for χ ≠ 1
primitive. The imprimitive case and the ζ case (χ = 1) are TODOs, see the
comments at the end of the file.

## Hypotheses

* `IsPrimitive χ` is needed only for the functional equation in
  `circle_bound` (via `completedLFunction_norm_le_on_re_neg_one`).
  Everything else (N0, N1, N2, N4) needs only `χ ≠ 1`.
* Nothing in this file assumes GRH. Zero counting is unconditional.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Complex in
/-- The completed function is `L` times the gamma factor, wherever the
gamma factor is nonzero. From `LFunction_eq_completed_div_gammaFactor`. -/
theorem completedLFunction_eq_mul_gammaFactor (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s ≠ 0 ∨ N ≠ 1)
    (hγ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s hs
  rw [eq_div_iff hγ] at h
  exact h.symm

/-- (N1) The completed function of a nontrivial character is analytic on
every closed ball. From `differentiable_completedLFunction`. -/
theorem completedLFunction_analyticOnNhd (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {R : ℝ} :
    AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ)
      (Metric.closedBall (2 : ℂ) R) := by
  intro x _
  exact Differentiable.analyticAt
    (DirichletCharacter.differentiable_completedLFunction hχ) x

/-- (N1) The completed function does not vanish at `s = 2`: `L(χ, 2) ≠ 0`
by nonvanishing on `Re s ≥ 1`, and the gamma factor at `s = 2` is an
explicit nonzero constant (`Gammaℝ 2 = 1/π`, `Gammaℝ 3 = 1/(2π)`). -/
theorem completedLFunction_two_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DirichletCharacter.completedLFunction χ 2 ≠ 0 := by
  have hL : DirichletCharacter.LFunction χ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hγ : DirichletCharacter.gammaFactor χ 2 ≠ 0 := by
    rcases χ.even_or_odd with hχe | hχo
    · rw [hχe.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
    · rw [hχo.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl (by norm_num)) hγ]
  exact mul_ne_zero hL hγ

/-- (N1) In the critical strip the completed function and `L` have the
same zeros: the gamma factor is nonzero there (`Re ρ > 0`, resp.
`Re (ρ + 1) > 0`). -/
theorem completedLFunction_eq_zero_iff_of_mem_strip (χ : DirichletCharacter ℂ N)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    DirichletCharacter.completedLFunction χ ρ = 0 ↔
      DirichletCharacter.LFunction χ ρ = 0 := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have hγ : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with hχe | hχo
    · rw [hχe.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hρ0
    · rw [hχo.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl hρne) hγ, mul_eq_zero]
  simp [hγ]

/-- (N0) Zeros of `L(s, χ)` in a compact set are finite (χ ≠ 1).
Same statement as `Spec.zeros_finite_of_isCompact` (which is a sorry);
this is the proved replacement to be swapped into `Spec`.
Proof: if `L` is not identically zero (it isn't — it is nonzero at
`s = 2`), its zeros are codiscrete, hence finite; more precisely
`eqOn_zero_or_eventually_ne_zero_of_preconnected` on the connected set
`univ` gives `∀ᶠ x in codiscreteWithin univ, L χ x ≠ 0`, and
`codiscreteWithin univ = cofinite`. -/
theorem LZeros_finite_of_isCompact (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {K : Set ℂ} (hK : IsCompact K) : (LZeros χ ∩ K).Finite := by
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := by
    intro x _
    exact Differentiable.analyticAt
      (DirichletCharacter.differentiable_LFunction hχ) x
  rcases hA.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
    h0 | hne
  · exfalso
    have h2 : DirichletCharacter.LFunction χ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
    exact h2 (by simpa using h0 (Set.mem_univ 2))
  · have hneK : ∀ᶠ x in Filter.codiscreteWithin K,
        DirichletCharacter.LFunction χ x ≠ 0 :=
      hne.filter_mono (Filter.codiscreteWithin_mono (Set.subset_univ K))
    have hneK' : {x : ℂ | DirichletCharacter.LFunction χ x ≠ 0} ∈
        Filter.codiscreteWithin K := hneK
    have hfin : (K \ {x : ℂ | DirichletCharacter.LFunction χ x ≠ 0}).Finite :=
      hK.finite_sdiff_of_mem_codiscreteWithin hneK'
    exact hfin.subset (by
      intro ρ hρ
      exact ⟨hρ.2, not_not.mpr hρ.1.1⟩)

/-- (N2) Geometry, checked against the decomposition doc: a zero in the
strip with `|Im ρ| ≤ T` lies in the disc centred at `2` of radius `T+2`.
The doc's `|ρ-2|² = (2-Re ρ)² + (Im ρ)² ≤ 4 + T²`, hence
`|ρ-2| ≤ √(T²+4) ≤ T+2`, is correct; the triangle bound below gives
`T+2` directly (`|Re ρ - 2| ≤ 2` since `0 < Re ρ < 1`). -/
theorem zeros_mem_closedBall_two (χ : DirichletCharacter ℂ N) {ρ : ℂ}
    (hρ : ρ ∈ LZeros χ) {T : ℝ} (hT : |ρ.im| ≤ T) :
    ρ ∈ Metric.closedBall (2 : ℂ) (T + 2) := by
  have hρ' : DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := hρ
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : ‖ρ - 2‖ ≤ |ρ.re - 2| + |ρ.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (ρ - 2)
    simpa using h
  have h2 : |ρ.re - 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hρ'.2.1, hρ'.2.2]
  linarith [h1, h2, hT]

/-- The zeros with `|Im ρ| ≤ T`, as a finite set. Mirrors `Spec.zerosUpTo`
but is built on the proved `LZeros_finite_of_isCompact` above, so it is
`sorryAx`-free. (After the swap into `Spec`, this coincides with
`Spec.zerosUpTo` by proof irrelevance.) -/
noncomputable def zerosUpToN (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) :
    Finset ℂ :=
  let hfin : ({ρ | ρ ∈ LZeros χ ∧ |ρ.im| ≤ T} : Set ℂ).Finite := by
    have hfin := LZeros_finite_of_isCompact χ hχ
      (K := Metric.closedBall (0 : ℂ) (1 + T)) (isCompact_closedBall 0 (1 + T))
    apply hfin.subset
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have h2 : |ρ.re| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hρ.1.2.1], hρ.1.2.2.le⟩
    linarith [h1, h2, hρ.2]
  hfin.toFinset

/-- Membership in `zerosUpToN`. -/
theorem zerosUpToN_mem (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) (ρ : ℂ) :
    ρ ∈ zerosUpToN χ hχ T ↔ ρ ∈ LZeros χ ∧ |ρ.im| ≤ T := by
  simp [zerosUpToN]

/-- The zero-counting function `N(T, χ)` (this file's version). -/
noncomputable def zeroCountN (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) : ℕ :=
  (zerosUpToN χ hχ T).card

/-- The divisor of an analytic function is nonnegative on its domain:
`divisor f U z = ((analyticOrderAt f z).map (↑)).untop₀`, and the order
is a (possibly infinite) natural number. -/
theorem divisor_nonneg_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U) :
    0 ≤ MeromorphicOn.divisor f U z := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz]
  -- `((analyticOrderAt f z).map (↑)).untop₀` is `0` if the order is `⊤`
  -- and `(n : ℤ)` with `n ≥ 0` if the order is `(n : ℕ∞)`.
  by_cases htop : analyticOrderAt f z = ⊤
  · rw [htop]
    simp
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hn]
    simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe, Int.natCast_nonneg]

/-- (N2) Every counted zero contributes at least `1` to the divisor of
the completed function on the disc of radius `T+2`: at a zero the
analytic order is a positive finite natural number. Finiteness of the
order uses the identity principle: order `⊤` would make `f` vanish in a
neighbourhood of `ρ`, hence identically (the domain is connected),
contradicting `completedLFunction_two_ne_zero`. -/
theorem divisor_ge_one_of_mem_zerosUpToN (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {T : ℝ} (ρ : ℂ) (hρ : ρ ∈ zerosUpToN χ hχ T) :
    1 ≤ MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
      (Metric.closedBall (2 : ℂ) (T + 2)) ρ := by
  have hρmem := (zerosUpToN_mem χ hχ T ρ).mp hρ
  have hρball : ρ ∈ Metric.closedBall (2 : ℂ) (T + 2) :=
    zeros_mem_closedBall_two χ hρmem.1 hρmem.2
  have hA := completedLFunction_analyticOnNhd χ hχ (R := T + 2)
  have hzero : DirichletCharacter.completedLFunction χ ρ = 0 :=
    (completedLFunction_eq_zero_iff_of_mem_strip χ hρmem.1.2.1 hρmem.1.2.2).mpr
      hρmem.1.1
  have hne : analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ ≠ 0 :=
    ((hA ρ hρball).analyticOrderAt_ne_zero).mpr hzero
  have htop : analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, DirichletCharacter.completedLFunction χ z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hT : (0 : ℝ) ≤ T := le_trans (abs_nonneg _) hρmem.2
    have hEq : Set.EqOn (DirichletCharacter.completedLFunction χ) 0
        (Metric.closedBall (2 : ℂ) (T + 2)) :=
      hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (T + 2)).isPreconnected hρball hfreq
    exact completedLFunction_two_ne_zero χ hχ (by
      have h2mem : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) (T + 2) :=
        Metric.mem_closedBall_self (by linarith)
      simpa using hEq h2mem)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne hn.symm
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hρball, ← hn]
  simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- (N2) The number of counted zeros is at most the divisor sum on the
disc of radius `T+2` (divisors count with multiplicity, which only helps
for an upper bound). -/
theorem zeroCountN_le_divisor_finsum (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {T : ℝ} :
    (zeroCountN χ hχ T : ℝ) ≤
      ∑ᶠ u, (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) := by
  classical
  have hA := completedLFunction_analyticOnNhd χ hχ (R := T + 2)
  have hfin : (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.closedBall (2 : ℂ) (T + 2))).support.Finite :=
    (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
      (Metric.closedBall (2 : ℂ) (T + 2))).finiteSupport (isCompact_closedBall _ _)
  have hsub : zerosUpToN χ hχ T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ne_of_gt (divisor_ge_one_of_mem_zerosUpToN χ hχ ρ hρ)
  calc (zeroCountN χ hχ T : ℝ) = ((zerosUpToN χ hχ T).card : ℝ) := rfl
    _ = ∑ _ρ ∈ zerosUpToN χ hχ T, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ ρ ∈ zerosUpToN χ hχ T, (MeromorphicOn.divisor
          (DirichletCharacter.completedLFunction χ)
          (Metric.closedBall (2 : ℂ) (T + 2)) ρ : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact_mod_cast divisor_ge_one_of_mem_zerosUpToN χ hχ ρ hρ
    _ ≤ ∑ ρ ∈ hfin.toFinset, (MeromorphicOn.divisor
          (DirichletCharacter.completedLFunction χ)
          (Metric.closedBall (2 : ℂ) (T + 2)) ρ : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro ρ hρt _
        exact_mod_cast divisor_nonneg_of_analyticOnNhd hA
          ((MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
            (Metric.closedBall (2 : ℂ) (T + 2))).supportWithinDomain
            ((Set.Finite.mem_toFinset hfin).mp hρt))
    _ = ∑ᶠ u, (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) := by
        rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
        intro x hx
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        rw [Function.mem_support] at hx
        exact Int.cast_ne_zero.mp hx

/-- (N3) Dirichlet-series bound on `Re s = 2`: `|L(χ, s)| ≤ ζ(2) = π²/6`
by absolute convergence (`LFunction_eq_LSeries`) and `‖χ(n)‖ ≤ 1`,
`‖n^{-s}‖ = n^{-2}`. The Basel evaluation is `Real.zeta_two`
(to be verified at elaboration — see `research/N-TRACE.md`). -/
theorem LFunction_norm_le_on_re_two (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : (1 : ℝ) < s.re := by rw [hs]; norm_num
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hterm : ∀ n : ℕ, ‖LSeries.term (χ ·) s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_def]
    · simp only [LSeries.term_def, hn0, ite_false]
      have hnorm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) s, hs, Real.rpow_two]
      rw [norm_div, hnorm]
      gcongr
      exact DirichletCharacter.norm_le_one χ n
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsumf : Summable (LSeries.term (χ ·) s) :=
    Summable.of_norm_bounded hsum2 hterm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  show ‖∑' n, LSeries.term (χ ·) s n‖ ≤ Real.pi ^ 2 / 6
  calc ‖∑' n, LSeries.term (χ ·) s n‖
      ≤ ∑' n, ‖LSeries.term (χ ·) s n‖ := norm_tsum_le_tsum_norm hsumf.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
        Summable.tsum_le_tsum hterm hsumf.norm hsum2
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

/-- (N3) Elementary gamma bound: `|Γ(w)| ≤ 2` for `1 ≤ Re w ≤ 2`, from
the Euler integral `Γ(w) = ∫₀^∞ e^{-x} x^{w-1} dx`
(`Complex.Gamma_eq_integral`) and `x^{Re w - 1} ≤ 1 + x` for `x > 0`
(the exponent lies in `[0, 1]`), so the integral is at most
`∫₀^∞ e^{-x} dx + ∫₀^∞ x e^{-x} dx = 1 + 1 = 2`. This is the only gamma
estimate the boundary bounds need; no Stirling formula is used anywhere
in this file. -/
theorem gamma_norm_le_two_of_re {w : ℂ} (hw1 : 1 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖Complex.Gamma w‖ ≤ 2 := by
  have hw0 : 0 < w.re := by linarith
  have hI1 : ∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 :=
    integral_exp_neg_Ioi_zero
  have hI2 : ∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-x) * x = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
      (by norm_num) (by norm_num)
    have hG : Real.Gamma 2 = 1 := by simp
    rw [hG] at h
    have e : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [e] at h
    simpa [mul_comm] using h
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 by norm_num)
    simpa using h
  have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Set.Ioi (0 : ℝ)) volume := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
    have e : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [e] at h
    simpa using h
  rw [Complex.Gamma_eq_integral hw0]
  show ‖∫ x : ℝ in Set.Ioi (0 : ℝ), (↑(Real.exp (-x)) : ℂ) * ((x : ℂ) ^ (w - 1))‖ ≤ 2
  calc ‖∫ x : ℝ in Set.Ioi (0 : ℝ), (↑(Real.exp (-x)) : ℂ) * ((x : ℂ) ^ (w - 1))‖
      ≤ ∫ x : ℝ in Set.Ioi (0 : ℝ),
          ‖(↑(Real.exp (-x)) : ℂ) * ((x : ℂ) ^ (w - 1))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (w.re - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        show ‖(↑(Real.exp (-x)) : ℂ) * ((x : ℂ) ^ (w - 1))‖ =
          Real.exp (-x) * x ^ (w.re - 1)
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx)]
        simp only [Complex.sub_re, Complex.one_re]
    _ ≤ ∫ x : ℝ in Set.Ioi (0 : ℝ), (Real.exp (-x) + Real.exp (-x) * x) := by
        apply setIntegral_mono_on
        · exact Real.GammaIntegral_convergent hw0
        · exact hint1.add hint2
        · exact measurableSet_Ioi
        · intro x hx
          have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
          have hbound : x ^ (w.re - 1) ≤ 1 + x := by
            rcases le_total x 1 with hx1 | hx1
            · have h1 : x ^ (w.re - 1) ≤ 1 := by
                apply Real.rpow_le_one hx0.le hx1
                linarith
              linarith [hx0]
            · have h1 : x ^ (w.re - 1) ≤ x := by
                apply Real.rpow_le_self_of_one_le hx1
                linarith
              linarith
          calc Real.exp (-x) * x ^ (w.re - 1)
              ≤ Real.exp (-x) * (1 + x) :=
                mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
            _ = Real.exp (-x) + Real.exp (-x) * x := by rw [mul_add, mul_one]
    _ = 2 := by
        rw [integral_add hint1 hint2, hI1, hI2]
        norm_num

/-- (N3) The gamma factor is bounded on `Re s = 2`: for even `χ`,
`gammaFactor = Gammaℝ s = π^{-s/2} Γ(s/2)` with `(s/2).re = 1` and
`‖π^{-s/2}‖ = π^{-1} ≤ 1`; for odd `χ`, `gammaFactor = Gammaℝ (s+1)`
with `((s+1)/2).re = 3/2` and `‖π^{-(s+1)/2}‖ = π^{-3/2} ≤ 1`. -/
theorem gammaFactor_norm_le_on_re_two (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) :
    ‖DirichletCharacter.gammaFactor χ s‖ ≤ 2 := by
  rcases χ.even_or_odd with hχe | hχo
  · rw [hχe.gammaFactor_def, Complex.Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-s / 2).re = -1 := by
        simp only [Complex.neg_re, Complex.div_ofNat_re, hs]
        norm_num
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
        (by norm_num)
    have h2 : ‖Complex.Gamma (s / 2)‖ ≤ 2 := by
      apply gamma_norm_le_two_of_re
      · simp only [Complex.div_ofNat_re, hs]
        norm_num
      · simp only [Complex.div_ofNat_re, hs]
        norm_num
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _
  · rw [hχo.gammaFactor_def, Complex.Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-(s + 1) / 2).re = -3 / 2 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re, hs]
        norm_num
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
        (by norm_num)
    have h2 : ‖Complex.Gamma ((s + 1) / 2)‖ ≤ 2 := by
      apply gamma_norm_le_two_of_re
      · simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, hs]
        norm_num
      · simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, hs]
        norm_num
    calc ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖Complex.Gamma ((s + 1) / 2)‖
        ≤ 1 * 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 := one_mul _

/-- (N3) Boundary bound on `Re s = 2` for the completed function:
`‖completed χ s‖ ≤ π²/3`, from `completed = L · γ` with
`‖L‖ ≤ π²/6` and `‖γ‖ ≤ 2`. -/
theorem completedLFunction_norm_le_on_re_two (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re = 2) :
    ‖DirichletCharacter.completedLFunction χ s‖ ≤ Real.pi ^ 2 / 3 := by
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hγ : DirichletCharacter.gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with hχe | hχo
    · rw [hχe.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs]; norm_num)
    · rw [hχo.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re, hs]; norm_num)
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl hsne) hγ, norm_mul]
  calc ‖DirichletCharacter.LFunction χ s‖ * ‖DirichletCharacter.gammaFactor χ s‖
      ≤ (Real.pi ^ 2 / 6) * 2 :=
        mul_le_mul (LFunction_norm_le_on_re_two χ hs)
          (gammaFactor_norm_le_on_re_two χ hs) (norm_nonneg _) (by positivity)
    _ = Real.pi ^ 2 / 3 := by ring

/-- (N3) Boundary bound on `Re s = -1` for primitive `χ`, via the
functional equation: with `u = 1 - s` (so `u.re = 2`),
`completed χ s = N^{1/2 - s} · rootNumber χ · completed χ⁻¹ u`, hence
`‖completed χ s‖ ≤ N^{3/2} · ‖rootNumber χ‖ · (π²/3) ≤ N² · (π²/3)`.
The hypothesis `‖rootNumber χ‖ ≤ √N` is the crude bound (the exact
value is `1`, from `|gaussSum χ| = √N` for primitive `χ` — that
identity is NOT verified in Mathlib at this rev, and is not needed: the
crude bound follows from the triangle inequality on the definition of
the Gauss sum, `|χ| ≤ 1`, `|stdAddChar| = 1`). -/
theorem completedLFunction_norm_le_on_re_neg_one (χ : DirichletCharacter ℂ N)
    (hprim : DirichletCharacter.IsPrimitive χ)
    (hW : ‖DirichletCharacter.rootNumber χ‖ ≤ Real.sqrt (N : ℝ))
    {s : ℂ} (hs : s.re = -1) :
    ‖DirichletCharacter.completedLFunction χ s‖ ≤ (N : ℝ) ^ 2 * (Real.pi ^ 2 / 3) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hu : (1 - s).re = 2 := by
    simp only [Complex.sub_re, Complex.one_re, hs]
    norm_num
  have hFE := hprim.completedLFunction_one_sub (1 - s)
  -- `hFE : completed χ (1 - (1 - s)) = N ^ ((1 - s) - 1/2) * rootNumber χ *
  --   completed χ⁻¹ (1 - s)`; simplify `1 - (1 - s) = s`.
  rw [sub_sub_cancel] at hFE
  rw [hFE, norm_mul, norm_mul]
  have hNpow : ‖(N : ℂ) ^ ((1 - s) - 1 / 2)‖ = (N : ℝ) ^ (3 / 2 : ℝ) := by
    have hre : ((1 - s) - 1 / 2).re = 3 / 2 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, hs]
      norm_num
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos, hre]
  have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc ‖(N : ℂ) ^ ((1 - s) - 1 / 2)‖ * ‖DirichletCharacter.rootNumber χ‖ *
        ‖DirichletCharacter.completedLFunction χ⁻¹ (1 - s)‖
      ≤ (N : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.pi ^ 2 / 3) := by
        apply mul_le_mul
        · apply mul_le_mul _ hW (norm_nonneg _) (by positivity)
          rw [hNpow]
        · exact completedLFunction_norm_le_on_re_two χ⁻¹ hu
        · exact norm_nonneg _
        · positivity
    _ = (N : ℝ) ^ 2 * (Real.pi ^ 2 / 3) := by
        rw [hN32, show (↑N * √↑N) * √↑N = (↑N : ℝ) * (√↑N * √↑N) by ring,
          Real.mul_self_sqrt hNpos.le]
        ring

/-- (N3) Crude root-number bound: `‖rootNumber χ‖ ≤ √N`, from the
triangle inequality on the Gauss sum (`|χ| ≤ 1`, `|stdAddChar| = 1`). -/
theorem rootNumber_norm_le (χ : DirichletCharacter ℂ N) :
    ‖DirichletCharacter.rootNumber χ‖ ≤ Real.sqrt (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hI : ‖(Complex.I : ℂ) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hNpow : ‖(N : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (N : ℝ) := by
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by
      simp only [Complex.div_ofNat_re, Complex.one_re]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos, hre,
      ← Real.sqrt_eq_rpow]
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ ≤ (N : ℝ) := by
    calc ‖∑ a : ZMod N, χ a * ZMod.stdAddChar a‖
        ≤ ∑ a : ZMod N, ‖χ a * ZMod.stdAddChar a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : ZMod N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
          exact DirichletCharacter.norm_le_one χ a
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  unfold DirichletCharacter.rootNumber
  rw [norm_div, norm_div, hI, hNpow, div_one,
    div_le_iff₀ (Real.sqrt_pos.mpr hNpos), Real.mul_self_sqrt hNpos.le]
  show ‖∑ a : ZMod N, χ a * ZMod.stdAddChar a‖ ≤ (N : ℝ)
  exact hg

/-- (N3) Strip bound via Phragmén–Lindelöf: `‖completed χ z‖ ≤ N²·π²/3`
for `-1 ≤ Re z ≤ 2`, from the two boundary bounds and the crude
growth bound `completedLFunction_isBigO_strip`. -/
theorem completedLFunction_norm_le_strip (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hprim : DirichletCharacter.IsPrimitive χ)
    {z : ℂ} (hz0 : -1 ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖DirichletCharacter.completedLFunction χ z‖ ≤ (N : ℝ) ^ 2 * (Real.pi ^ 2 / 3) := by
  have hW : ‖DirichletCharacter.rootNumber χ‖ ≤ Real.sqrt (N : ℝ) :=
    rootNumber_norm_le χ
  have hdiff : DiffContOnCl ℂ (DirichletCharacter.completedLFunction χ)
      (Complex.re ⁻¹' Set.Ioo (-1) 2) :=
    (DirichletCharacter.differentiable_completedLFunction hχ).diffContOnCl
  obtain ⟨c, hc, B, hO⟩ := completedLFunction_isBigO_strip χ hχ
  have hB : ∃ c < Real.pi / (2 - -1), ∃ B,
      DirichletCharacter.completedLFunction χ =O[
        Filter.comap (_root_.abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨c, ?_, B, hO⟩
    rw [show (2 : ℝ) - -1 = 3 by norm_num]
    exact hc
  exact PhragmenLindelof.vertical_strip hdiff hB
    (fun z hz => completedLFunction_norm_le_on_re_neg_one χ hprim hW hz)
    (fun z hz => by
      have h2 := completedLFunction_norm_le_on_re_two χ hz
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ N := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
        calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
          _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
      calc ‖DirichletCharacter.completedLFunction χ z‖ ≤ Real.pi ^ 2 / 3 := h2
        _ ≤ (N : ℝ) ^ 2 * (Real.pi ^ 2 / 3) := by
            calc Real.pi ^ 2 / 3 = 1 * (Real.pi ^ 2 / 3) := (one_mul _).symm
              _ ≤ (N : ℝ) ^ 2 * (Real.pi ^ 2 / 3) :=
                  mul_le_mul_of_nonneg_right hN1 (by positivity))
    hz0 hz1

/-- (N3) Dirichlet-series bound for `Re s ≥ 2`: `|L(χ, s)| ≤ ζ(2) = π²/6`.
Generalizes `LFunction_norm_le_on_re_two` (same proof, with
`‖n^{-s}‖ = n^{-Re s} ≤ n^{-2}`). -/
theorem LFunction_norm_le_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : (1 : ℝ) < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h
    have h0 : s.re = 0 := by rw [h]; simp
    linarith
  have hterm : ∀ n : ℕ, ‖LSeries.term (χ ·) s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_def]
    · simp only [LSeries.term_def, hn0, ite_false]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hnorm : (n : ℝ) ^ 2 ≤ ‖(n : ℂ) ^ s‖ := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hnpos s, ← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) hs
      have hpos : (0 : ℝ) < ‖(n : ℂ) ^ s‖ := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hnpos s]
        exact Real.rpow_pos_of_pos hnpos _
      rw [norm_div]
      calc ‖χ n‖ / ‖(n : ℂ) ^ s‖ ≤ 1 / ‖(n : ℂ) ^ s‖ :=
            div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ n) hpos.le
        _ ≤ 1 / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
              (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) hnorm
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsumf : Summable (LSeries.term (χ ·) s) :=
    Summable.of_norm_bounded hsum2 hterm
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  show ‖∑' n, LSeries.term (χ ·) s n‖ ≤ Real.pi ^ 2 / 6
  calc ‖∑' n, LSeries.term (χ ·) s n‖
      ≤ ∑' n, ‖LSeries.term (χ ·) s n‖ := norm_tsum_le_tsum_norm hsumf.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
        Summable.tsum_le_tsum hterm hsumf.norm hsum2
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

/-- (N3) Gamma bound for `Re w ≥ 1` by shifting down to `[1, 2)` with
`Γ(w+1) = w·Γ(w)`: with `n = ⌊Re w - 1⌋₊ ≤ R`, each of the `n` factors
is at most `3R`, and `|Γ| ≤ 2` on `[1, 2)` by `gamma_norm_le_two_of_re`. -/
theorem gamma_norm_le_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) {R : ℝ}
    (hR : ‖w‖ ≤ R) (hR1 : 1 ≤ R) :
    ‖Complex.Gamma w‖ ≤ 2 * (3 * R) ^ (R : ℝ) := by
  have hwre0 : (0 : ℝ) ≤ w.re - 1 := by linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, w.re - 1 < (n : ℝ) + 1 ∧ (n : ℝ) ≤ w.re - 1 :=
    ⟨⌊w.re - 1⌋₊, Nat.lt_floor_add_one _, Nat.floor_le hwre0⟩
  have hnR : (n : ℝ) ≤ R := by
    have h := Complex.abs_re_le_norm w
    linarith [hn2, hR, le_abs_self w.re]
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
  have hprod : ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖ ≤ (3 * R) ^ n := by
    calc ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖
        ≤ ∏ k ∈ Finset.range n, ‖w' + (k : ℂ)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _k ∈ Finset.range n, (3 * R) := by
          apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
          intro k hk
          have hkR : (k : ℝ) ≤ R := by
            have hkm : k < n := Finset.mem_range.mp hk
            have hkle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkm.le
            linarith [hnR]
          calc ‖w' + (k : ℂ)‖ ≤ ‖w'‖ + ‖(k : ℂ)‖ := norm_add_le _ _
            _ ≤ (R + (n : ℝ)) + (k : ℝ) := by
                apply add_le_add
                · calc ‖w'‖ = ‖w - (n : ℂ)‖ := by rw [hw'def]
                    _ ≤ ‖w‖ + ‖(n : ℂ)‖ := norm_sub_le _ _
                    _ = ‖w‖ + (n : ℝ) := by rw [Complex.norm_natCast]
                    _ ≤ R + (n : ℝ) := by linarith [hR]
                · rw [Complex.norm_natCast]
            _ ≤ 3 * R := by linarith [hnR, hkR]
      _ = (3 * R) ^ n := by rw [Finset.prod_const, Finset.card_range]
  calc ‖Complex.Gamma w'‖ * ‖∏ k ∈ Finset.range n, (w' + (k : ℂ))‖
      ≤ 2 * (3 * R) ^ n := mul_le_mul hG' hprod (norm_nonneg _) (by norm_num)
    _ = 2 * (3 * R) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ 2 * (3 * R) ^ (R : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 3 * R) hnR

/-- (N3) The gamma factor is bounded for `Re s ≥ 2` by the shift bound:
`‖gammaFactor χ s‖ ≤ 2 * (3*(T+4))^(T+4)`. -/
theorem gammaFactor_norm_le_of_two_le_re (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 2 ≤ s.re) {T : ℝ} (hT : 2 ≤ T) (hsT : ‖s‖ ≤ 2 * T + 7) :
    ‖DirichletCharacter.gammaFactor χ s‖ ≤ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := by
  have hT4 : (1 : ℝ) ≤ T + 4 := by linarith
  rcases χ.even_or_odd with hχe | hχo
  · rw [hχe.gammaFactor_def, Complex.Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-s / 2).re ≤ 0 := by
        simp only [Complex.neg_re, Complex.div_ofNat_re]
        linarith [hs]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre
    have h2 : ‖Complex.Gamma (s / 2)‖ ≤ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := by
      apply gamma_norm_le_of_one_le_re _ _ _
      · simp only [Complex.div_ofNat_re]
        linarith [hs]
      · calc ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div, Complex.norm_two]
          _ ≤ (2 * T + 7) / 2 :=
              div_le_div_of_nonneg_right hsT (by norm_num)
          _ ≤ T + 4 := by linarith
      · exact hT4
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := one_mul _
  · rw [hχo.gammaFactor_def, Complex.Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-(s + 1) / 2).re ≤ 0 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
        linarith [hs]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre
    have h2 : ‖Complex.Gamma ((s + 1) / 2)‖ ≤ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := by
      apply gamma_norm_le_of_one_le_re _ _ _
      · simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
        linarith [hs]
      · calc ‖(s + 1) / 2‖ = ‖s + 1‖ / 2 := by rw [norm_div, Complex.norm_two]
          _ ≤ (‖s‖ + 1) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
              calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
                _ = ‖s‖ + 1 := by rw [norm_one]
          _ ≤ T + 4 := by linarith [hsT]
      · exact hT4
    calc ‖(Real.pi : ℂ) ^ (-(s + 1) / 2)‖ * ‖Complex.Gamma ((s + 1) / 2)‖
        ≤ 1 * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := one_mul _

/-- (N3) The completed function for `Re w ≥ 2` (and `‖w‖ ≤ 2T+7`), as a
whole: `‖completed χ w‖ ≤ (π²/6) · 2·(3(T+4))^(T+4)`, from the
Dirichlet-series bound for `L` and the gamma-shift bound for `γ`. -/
theorem completedLFunction_norm_le_of_two_le_re (χ : DirichletCharacter ℂ N)
    {w : ℂ} (hw : 2 ≤ w.re) {T : ℝ} (hT : 2 ≤ T)
    (hwT : ‖w‖ ≤ 2 * T + 7) :
    ‖DirichletCharacter.completedLFunction χ w‖ ≤
      (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
  have hwne : w ≠ 0 := by
    intro h
    have h0 : w.re = 0 := by rw [h]; simp
    linarith [hw]
  have hγne : DirichletCharacter.gammaFactor χ w ≠ 0 := by
    rcases χ.even_or_odd with hχe | hχo
    · rw [hχe.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hw])
    · rw [hχo.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]; linarith [hw])
  rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl hwne) hγne, norm_mul]
  exact mul_le_mul (LFunction_norm_le_of_two_le_re χ hw)
    (gammaFactor_norm_le_of_two_le_re χ hw hT hwT) (norm_nonneg _)
    (by positivity)

/-- (N3) The circle bound, PROVED (Dec 9, 2026; see `research/N-TRACE.md`).
Three cases on the circle `|z - 2| = 2T + 4`, each assembled to
`exp (30 * T * log (N*T))` (so `K = 30`):

* `-1 ≤ Re z ≤ 2`: the strip bound `completedLFunction_norm_le_strip`
  (Phragmén–Lindelöf from the two boundary bounds +
  `completedLFunction_isBigO_strip`).
* `Re z < -1`: functional-equation reflection
  (`completedLFunction_one_sub`), contributing `N^{2T+5/2}` from
  `N^{1/2 - Re z}` plus the root-number bound `‖rootNumber χ‖ ≤ √N`,
  times the `Re > 2` bound for `completed χ⁻¹ (1 - z)`.
* `Re z > 2`: the completed function as a whole, `L · γ`, with the
  Dirichlet-series bound for `L` and the gamma-shift bound for `γ`
  (`gamma_norm_le_of_one_le_re`); never factorwise on the circle
  (the factorwise gamma bound is FALSE — see
  `research/GAMMA-BOUNDS-AUDIT.md`).

The audit's `K = 3` numerology only counted the FE-reflected part
against the strip bound and did not cover the `Re z > 2` part with the
crude gamma-shift bound, whose `(T+4)·log(3T+12)` term needs the larger
constant. `K` is existentially quantified and the final `C` in
`zeroCount_bound_of_circleBound` absorbs it, so `K = 30` is fine. -/
theorem circle_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hprim : DirichletCharacter.IsPrimitive χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
        ‖DirichletCharacter.completedLFunction χ z‖ ≤
          Real.exp (K * T * Real.log (N * T)) := by
  by_cases hN1 : N = 1
  · exact absurd (DirichletCharacter.level_one' χ hN1) hχ
  · have hNge2 : 2 ≤ N := by
      have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      omega
    refine ⟨30, by norm_num, ?_⟩
    intro T hT z hz
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hNge2
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hT0 : (0 : ℝ) < T := by linarith
    have hT4pos : (0 : ℝ) < T + 4 := by linarith
    have hNT : (4 : ℝ) ≤ (N : ℝ) * T := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (N : ℝ) * T := mul_le_mul hN2 hT (by norm_num) (by linarith)
    have hlogNT0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * T) := Real.log_nonneg (by linarith)
    have hlogNT1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * T) := by
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        have h := Real.log_two_gt_d9
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith
      have hle : Real.log 4 ≤ Real.log ((N : ℝ) * T) :=
        Real.log_le_log (by norm_num) hNT
      linarith
    have hTlog : (1 : ℝ) ≤ T * Real.log ((N : ℝ) * T) := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ T * Real.log ((N : ℝ) * T) :=
            mul_le_mul hT hlogNT1 (by norm_num) (by linarith)
    have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * T) :=
      Real.log_le_log hNpos (le_mul_of_one_le_right hNpos.le (by linarith : (1 : ℝ) ≤ T))
    have hlogT : Real.log T ≤ Real.log ((N : ℝ) * T) :=
      Real.log_le_log hT0 (le_mul_of_one_le_left hT0.le hNge)
    have hpi2 : Real.pi ^ 2 < 16 := by
      have h := mul_pos (sub_pos.mpr Real.pi_lt_four)
        (show (0 : ℝ) < Real.pi + 4 by linarith [Real.pi_pos])
      nlinarith [h]
    have hlogpi6 : Real.log (Real.pi ^ 2 / 6) ≤ 1 := by
      have h1 : Real.pi ^ 2 / 6 < Real.exp 1 := by
        have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        linarith [hpi2, he]
      have h2 : Real.log (Real.pi ^ 2 / 6) < 1 := by
        have hlt := Real.log_lt_log (by positivity : (0 : ℝ) < Real.pi ^ 2 / 6) h1
        rwa [Real.log_exp] at hlt
      exact h2.le
    have hlogpi3 : Real.log (Real.pi ^ 2 / 3) ≤ 2 := by
      have hee : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by
        have h := pow_lt_pow_left₀ Real.exp_one_gt_d9
          (by norm_num : (0 : ℝ) ≤ 2.7182818283) (show (2 : ℕ) ≠ 0 by norm_num)
        rw [pow_two] at h
        have hval : (7.38 : ℝ) < 2.7182818283 * 2.7182818283 := by norm_num
        linarith
      have h1 : Real.pi ^ 2 / 3 < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        linarith [hpi2, hee]
      have h2 : Real.log (Real.pi ^ 2 / 3) < 2 := by
        have hlt := Real.log_lt_log (by positivity : (0 : ℝ) < Real.pi ^ 2 / 3) h1
        rwa [Real.log_exp] at hlt
      exact h2.le
    have hlog2le : Real.log 2 ≤ 1 :=
      (Real.log_two_lt_d9.trans (by norm_num)).le
    have hlog15 : Real.log 15 ≤ 3 := by
      have h1 : Real.log 15 ≤ Real.log 16 :=
        Real.log_le_log (by norm_num) (by norm_num)
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
      have h3 := Real.log_two_lt_d9
      linarith [h1, h2, h3]
    have hC12 : (T + 4) * Real.log (3 * (T + 4)) ≤ 12 * (T * Real.log ((N : ℝ) * T)) := by
      have hle : Real.log (3 * (T + 4)) ≤ Real.log 15 + Real.log ((N : ℝ) * T) := by
        have h1 : (3 : ℝ) * (T + 4) ≤ 15 * T := by linarith [hT]
        have h2 : Real.log (3 * (T + 4)) ≤ Real.log (15 * T) :=
          Real.log_le_log (by positivity) h1
        have h3 : Real.log (15 * T) = Real.log 15 + Real.log T :=
          Real.log_mul (by norm_num) (by linarith : T ≠ 0)
        rw [h3] at h2
        exact h2.trans (add_le_add_right hlogT _)
      have h4 : (T + 4) * Real.log (3 * (T + 4)) ≤
          (T + 4) * (Real.log 15 + Real.log ((N : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      have h5 : (T + 4) * Real.log 15 ≤ 9 * (T * Real.log ((N : ℝ) * T)) := by
        calc (T + 4) * Real.log 15 ≤ (3 * T) * 3 :=
              mul_le_mul (by linarith : T + 4 ≤ 3 * T) hlog15
                (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 15))
                (by linarith : (0 : ℝ) ≤ 3 * T)
          _ = 9 * T := by ring
          _ ≤ 9 * (T * Real.log ((N : ℝ) * T)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 9)
              calc T = T * 1 := (mul_one T).symm
                _ ≤ T * Real.log ((N : ℝ) * T) :=
                    mul_le_mul_of_nonneg_left hlogNT1 (by linarith)
      have h6 : (T + 4) * Real.log ((N : ℝ) * T) ≤ 3 * (T * Real.log ((N : ℝ) * T)) := by
        calc (T + 4) * Real.log ((N : ℝ) * T) ≤ (3 * T) * Real.log ((N : ℝ) * T) :=
              mul_le_mul_of_nonneg_right (by linarith : T + 4 ≤ 3 * T) hlogNT0
          _ = 3 * (T * Real.log ((N : ℝ) * T)) := by ring
      calc (T + 4) * Real.log (3 * (T + 4))
          ≤ (T + 4) * (Real.log 15 + Real.log ((N : ℝ) * T)) := h4
        _ = (T + 4) * Real.log 15 + (T + 4) * Real.log ((N : ℝ) * T) := by ring
        _ ≤ 9 * (T * Real.log ((N : ℝ) * T)) + 3 * (T * Real.log ((N : ℝ) * T)) :=
            add_le_add h5 h6
        _ = 12 * (T * Real.log ((N : ℝ) * T)) := by ring
    have toExp : ∀ M : ℝ, 0 < M → Real.log M ≤ 30 * T * Real.log ((N : ℝ) * T) →
        ‖DirichletCharacter.completedLFunction χ z‖ ≤ M →
        ‖DirichletCharacter.completedLFunction χ z‖ ≤
          Real.exp (30 * T * Real.log ((N : ℝ) * T)) := by
      intro M hMpos hlog hle
      calc ‖DirichletCharacter.completedLFunction χ z‖ ≤ M := hle
        _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
        _ ≤ Real.exp (30 * T * Real.log ((N : ℝ) * T)) := Real.exp_le_exp.mpr hlog
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hzre_lo : -(2 * T + 2) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [hz] at h
      have h2 : ((2 : ℂ)).re = 2 := by simp
      simp only [Complex.sub_re, h2] at h
      rw [abs_le] at h
      linarith [h.1]
    have hznorm : ‖z‖ ≤ 2 * T + 6 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 2 * T + 6 := by rw [hz, Complex.norm_two]; ring
    have h1z : ‖1 - z‖ ≤ 2 * T + 7 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ := by rw [norm_one]
        _ ≤ 1 + (2 * T + 6) := by linarith [hznorm]
        _ = 2 * T + 7 := by ring
    rcases lt_or_ge z.re (-1) with hlt | hge
    · -- Case B: FE reflection (Re z < -1)
      have h1zre : 2 ≤ (1 - z).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [hlt]
      have hFE := hprim.completedLFunction_one_sub (1 - z)
      rw [sub_sub_cancel] at hFE
      have hNpow : ‖(N : ℂ) ^ ((1 - z) - 1 / 2)‖ ≤ (N : ℝ) ^ (2 * T + 5 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
        have hre : ((1 - z) - 1 / 2).re = 1 / 2 - z.re := by
          simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
          ring
        rw [hre]
        exact Real.rpow_le_rpow_of_exponent_le hNge (by linarith [hzre_lo])
      have hW : ‖DirichletCharacter.rootNumber χ‖ ≤ Real.sqrt (N : ℝ) :=
        rootNumber_norm_le χ
      have hC := completedLFunction_norm_le_of_two_le_re χ⁻¹ h1zre hT h1z
      have hprod : ‖DirichletCharacter.completedLFunction χ z‖ ≤
          (N : ℝ) ^ (2 * T + 5 / 2 : ℝ) * Real.sqrt (N : ℝ) *
            ((Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ))) := by
        rw [hFE, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hNpow hW (norm_nonneg _) (by positivity)) hC
          (norm_nonneg _) (by positivity)
      apply toExp _ _ _ hprod
      · positivity
      · rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hNpos, Real.log_rpow (by positivity : (0 : ℝ) < 3 * (T + 4)),
          Real.log_sqrt hNpos.le]
        have h2 : (2 * T + 3) * Real.log (N : ℝ) ≤ 7 * (T * Real.log ((N : ℝ) * T)) := by
          calc (2 * T + 3) * Real.log (N : ℝ)
              ≤ (2 * T + 3) * Real.log ((N : ℝ) * T) :=
                mul_le_mul_of_nonneg_left hlogN (by linarith : (0 : ℝ) ≤ 2 * T + 3)
            _ ≤ (7 / 2 * T) * Real.log ((N : ℝ) * T) :=
                mul_le_mul_of_nonneg_right (by linarith : 2 * T + 3 ≤ 7 / 2 * T) hlogNT0
            _ = 7 / 2 * (T * Real.log ((N : ℝ) * T)) := by ring
            _ ≤ 7 * (T * Real.log ((N : ℝ) * T)) := by
                apply mul_le_mul_of_nonneg_right (by norm_num : (7 / 2 : ℝ) ≤ 7)
                  (mul_nonneg (by linarith) hlogNT0)
        have h1 : Real.log (Real.pi ^ 2 / 6) ≤ 1 * (T * Real.log ((N : ℝ) * T)) := by
          calc Real.log (Real.pi ^ 2 / 6) ≤ 1 := hlogpi6
            _ = 1 * 1 := (mul_one 1).symm
            _ ≤ 1 * (T * Real.log ((N : ℝ) * T)) :=
                mul_le_mul_of_nonneg_left hTlog zero_le_one
        have h2' : Real.log 2 ≤ 1 * (T * Real.log ((N : ℝ) * T)) := by
          calc Real.log 2 ≤ 1 := hlog2le
            _ = 1 * 1 := (mul_one 1).symm
            _ ≤ 1 * (T * Real.log ((N : ℝ) * T)) :=
                mul_le_mul_of_nonneg_left hTlog zero_le_one
        have h3 : (2 * T + 5 / 2) * Real.log (N : ℝ) + Real.log (N : ℝ) / 2 =
            (2 * T + 3) * Real.log (N : ℝ) := by ring
        calc (2 * T + 5 / 2) * Real.log (N : ℝ) + Real.log (N : ℝ) / 2 +
              (Real.log (Real.pi ^ 2 / 6) + (Real.log 2 + (T + 4) * Real.log (3 * (T + 4))))
            = (2 * T + 3) * Real.log (N : ℝ) + Real.log (Real.pi ^ 2 / 6) +
              (Real.log 2 + (T + 4) * Real.log (3 * (T + 4))) := by rw [h3]; ring
          _ ≤ 7 * (T * Real.log ((N : ℝ) * T)) + 1 * (T * Real.log ((N : ℝ) * T)) +
              (1 * (T * Real.log ((N : ℝ) * T)) + 12 * (T * Real.log ((N : ℝ) * T))) :=
              add_le_add (add_le_add h2 h1) (add_le_add h2' hC12)
          _ = 21 * (T * Real.log ((N : ℝ) * T)) := by ring
          _ ≤ 30 * (T * Real.log ((N : ℝ) * T)) := by
              exact mul_le_mul_of_nonneg_right (by norm_num : (21 : ℝ) ≤ 30)
                (mul_nonneg (by linarith) hlogNT0)
          _ = 30 * T * Real.log ((N : ℝ) * T) := by ring
    · rcases le_or_gt z.re 2 with hle | hgt
      · -- Case A: strip
        have hstrip := completedLFunction_norm_le_strip χ hχ hprim hge hle
        apply toExp _ _ _ hstrip
        · positivity
        · rw [Real.log_mul (by positivity : ((N : ℝ) ^ 2) ≠ 0)
              (by positivity : (Real.pi ^ 2 / 3) ≠ 0), Real.log_pow]
          push_cast
          have h1 : (2 : ℝ) * Real.log (N : ℝ) ≤ 2 * (T * Real.log ((N : ℝ) * T)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
            calc Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * T) := hlogN
              _ = 1 * Real.log ((N : ℝ) * T) := (one_mul _).symm
              _ ≤ T * Real.log ((N : ℝ) * T) :=
                  mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ T) hlogNT0
          have h2 : Real.log (Real.pi ^ 2 / 3) ≤ 2 * (T * Real.log ((N : ℝ) * T)) := by
            calc Real.log (Real.pi ^ 2 / 3) ≤ 2 := hlogpi3
              _ = 2 * 1 := (mul_one 2).symm
              _ ≤ 2 * (T * Real.log ((N : ℝ) * T)) :=
                  mul_le_mul_of_nonneg_left hTlog (by norm_num)
          calc (2 : ℝ) * Real.log (N : ℝ) + Real.log (Real.pi ^ 2 / 3)
              ≤ 2 * (T * Real.log ((N : ℝ) * T)) + 2 * (T * Real.log ((N : ℝ) * T)) :=
                add_le_add h1 h2
            _ = 4 * (T * Real.log ((N : ℝ) * T)) := by ring
            _ ≤ 30 * (T * Real.log ((N : ℝ) * T)) := by
                exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 30)
                  (mul_nonneg (by linarith) hlogNT0)
            _ = 30 * T * Real.log ((N : ℝ) * T) := by ring
      · -- Case C: Re z > 2, direct bound
        have hC := completedLFunction_norm_le_of_two_le_re χ (le_of_lt hgt) hT
          (by linarith [hznorm] : ‖z‖ ≤ 2 * T + 7)
        apply toExp _ _ _ hC
        · positivity
        · rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow (by positivity : (0 : ℝ) < 3 * (T + 4))]
          have h1 : Real.log (Real.pi ^ 2 / 6) ≤ 1 * (T * Real.log ((N : ℝ) * T)) := by
            calc Real.log (Real.pi ^ 2 / 6) ≤ 1 := hlogpi6
              _ = 1 * 1 := (mul_one 1).symm
              _ ≤ 1 * (T * Real.log ((N : ℝ) * T)) :=
                  mul_le_mul_of_nonneg_left hTlog zero_le_one
          have h2 : Real.log 2 ≤ 1 * (T * Real.log ((N : ℝ) * T)) := by
            calc Real.log 2 ≤ 1 := hlog2le
              _ = 1 * 1 := (mul_one 1).symm
              _ ≤ 1 * (T * Real.log ((N : ℝ) * T)) :=
                  mul_le_mul_of_nonneg_left hTlog zero_le_one
          calc Real.log (Real.pi ^ 2 / 6) +
                (Real.log 2 + (T + 4) * Real.log (3 * (T + 4)))
              ≤ 1 * (T * Real.log ((N : ℝ) * T)) +
                (1 * (T * Real.log ((N : ℝ) * T)) + 12 * (T * Real.log ((N : ℝ) * T))) :=
                add_le_add h1 (add_le_add h2 hC12)
            _ = 14 * (T * Real.log ((N : ℝ) * T)) := by ring
            _ ≤ 30 * (T * Real.log ((N : ℝ) * T)) := by
                exact mul_le_mul_of_nonneg_right (by norm_num : (14 : ℝ) ≤ 30)
                  (mul_nonneg (by linarith) hlogNT0)
            _ = 30 * T * Real.log ((N : ℝ) * T) := by ring

/-- (N4) Jensen assembly, conditional only on a circle bound: with
`r = T+2`, `R = 2T+4` (so `R/r = 2`, `log (R/r) = log 2`), centre `2`,
`f = completedLFunction χ`, `sum_divisor_le` gives
`zeroCountN ≤ log (M / ‖f 2‖) / log 2`. -/
theorem zeroCount_le_of_circleBound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {T M : ℝ} (hT : 2 ≤ T) (hM1 : 1 ≤ M)
    (hM : ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
      ‖DirichletCharacter.completedLFunction χ z‖ ≤ M) :
    (zeroCountN χ hχ T : ℝ) ≤
      Real.log (M / ‖DirichletCharacter.completedLFunction χ 2‖) / Real.log 2 := by
  have hR : (0 : ℝ) < 2 * T + 4 := by linarith
  have hr : (0 : ℝ) < T + 2 := by linarith
  have hA := completedLFunction_analyticOnNhd χ hχ (R := 2 * T + 4)
  have h2 := completedLFunction_two_ne_zero χ hχ
  have hdiv := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ)) (r := T + 2) (R := 2 * T + 4)
    (f := DirichletCharacter.completedLFunction χ) (M := M)
    (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos hR]; linarith)
    hM1
    (by rw [abs_of_pos hR]; exact hA)
    h2
    (by rw [abs_of_pos hR]; exact hM)
  -- `hdiv` is stated with `|T+2|` / `|2T+4|` in the divisor ball; rewrite them.
  rw [abs_of_pos hr] at hdiv
  have hcast : (∑ᶠ u, (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ)) =
      ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.closedBall (2 : ℂ) (T + 2)) u : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
        (Metric.closedBall (2 : ℂ) (T + 2))).finiteSupport (isCompact_closedBall _ _))).symm
  calc (zeroCountN χ hχ T : ℝ)
      ≤ ∑ᶠ u, (MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) :=
        zeroCountN_le_divisor_finsum χ hχ
    _ = ((∑ᶠ u, MeromorphicOn.divisor (DirichletCharacter.completedLFunction χ)
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℤ) : ℝ) := hcast
    _ ≤ Real.log (M / ‖DirichletCharacter.completedLFunction χ 2‖) /
          Real.log ((2 * T + 4) / (T + 2)) := hdiv
    _ = Real.log (M / ‖DirichletCharacter.completedLFunction χ 2‖) / Real.log 2 := by
        rw [show (2 * T + 4) / (T + 2) = 2 by
          rw [div_eq_iff (by linarith : (T : ℝ) + 2 ≠ 0)]; ring]

/-- (N4) From a circle bound of the form `M = exp (K * T * log (N*T))`
to the final shape: `‖f 2‖ ≠ 0` is a `χ`-dependent positive constant,
absorbed into `C` using `1 ≤ T * log (N*T)` for `T ≥ 2`. -/
theorem zeroCount_bound_of_circleBound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hcirc : ∀ T : ℝ, 2 ≤ T → ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
      ‖DirichletCharacter.completedLFunction χ z‖ ≤
        Real.exp (K * T * Real.log (N * T))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (zeroCountN χ hχ T : ℝ) ≤ C * T * Real.log (N * T) := by
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) / Real.log 2,
    div_nonneg (by linarith [abs_nonneg (Real.log ‖DirichletCharacter.completedLFunction χ 2‖)])
      hlog2.le, ?_⟩
  intro T hT
  have hNT : (1 : ℝ) ≤ (N : ℝ) * T := by
    calc (1 : ℝ) ≤ 1 * 2 := by norm_num
      _ ≤ (N : ℝ) * T :=
          mul_le_mul hN1 hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ (N : ℝ))
  have hlogNT : (0 : ℝ) ≤ Real.log ((N : ℝ) * T) := Real.log_nonneg hNT
  have hlog2gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hTL : (1 : ℝ) ≤ T * Real.log ((N : ℝ) * T) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) * T := by
      calc (2 : ℝ) = 1 * 2 := by norm_num
        _ ≤ (N : ℝ) * T :=
            mul_le_mul hN1 hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ (N : ℝ))
    have hlogle : Real.log 2 ≤ Real.log ((N : ℝ) * T) :=
      Real.log_le_log (by norm_num) h2
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [hlog2gt]
      _ ≤ T * Real.log ((N : ℝ) * T) :=
          mul_le_mul hT hlogle (Real.log_pos (by norm_num)).le (by linarith)
  have hM1 : (1 : ℝ) ≤ Real.exp (K * T * Real.log ((N : ℝ) * T)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hK (by linarith)) hlogNT)
  have hle := zeroCount_le_of_circleBound χ hχ hT hM1 (hcirc T hT)
  have h2 := completedLFunction_two_ne_zero χ hχ
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (norm_pos_iff.mpr h2)),
    Real.log_exp] at hle
  -- `hle : zeroCountN ≤ (K * T * log (N*T) - log ‖f 2‖) / log 2`.
  have hnum : K * T * Real.log ((N : ℝ) * T) - Real.log ‖DirichletCharacter.completedLFunction χ 2‖
      ≤ (K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) *
        (T * Real.log ((N : ℝ) * T)) := by
    have h1 : -Real.log ‖DirichletCharacter.completedLFunction χ 2‖ ≤
        |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| := neg_le_abs _
    have h2' : |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| ≤
        |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| *
          (T * Real.log ((N : ℝ) * T)) := by
      calc |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|
          = |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| * 1 := (mul_one _).symm
        _ ≤ |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| *
            (T * Real.log ((N : ℝ) * T)) :=
          mul_le_mul_of_nonneg_left hTL (abs_nonneg _)
    calc K * T * Real.log ((N : ℝ) * T) - Real.log ‖DirichletCharacter.completedLFunction χ 2‖
        ≤ K * T * Real.log ((N : ℝ) * T) +
            |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| := by linarith
      _ ≤ K * (T * Real.log ((N : ℝ) * T)) +
            |Real.log ‖DirichletCharacter.completedLFunction χ 2‖| *
              (T * Real.log ((N : ℝ) * T)) := by
          have : K * T * Real.log ((N : ℝ) * T) = K * (T * Real.log ((N : ℝ) * T)) := by ring
          rw [this]
          exact add_le_add (le_refl _) h2'
      _ = (K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) *
            (T * Real.log ((N : ℝ) * T)) := by ring
  calc (zeroCountN χ hχ T : ℝ)
      ≤ (K * T * Real.log ((N : ℝ) * T) -
          Real.log ‖DirichletCharacter.completedLFunction χ 2‖) / Real.log 2 := hle
    _ ≤ ((K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) *
          (T * Real.log ((N : ℝ) * T))) / Real.log 2 :=
        div_le_div_of_nonneg_right hnum hlog2.le
    _ = ((K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) / Real.log 2) *
          (T * Real.log ((N : ℝ) * T)) := by
        rw [div_mul_eq_mul_div]
    _ = ((K + |Real.log ‖DirichletCharacter.completedLFunction χ 2‖|) / Real.log 2) *
          T * Real.log ((N : ℝ) * T) := by ring

/-- (N) Zero counting for primitive nontrivial `χ`.
This is the file's end point: its proof is two lines, and it is now
unconditional — `circle_bound` is proved, so no `sorry` is involved.
After the `Spec` swap (see the file header),
`zeroCountN` is `Spec.zeroCount` and this is `Spec.zeroCount_bound`
for primitive χ ≠ 1. -/
theorem zeroCount_bound_nonprincipal (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hprim : DirichletCharacter.IsPrimitive χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (zeroCountN χ hχ T : ℝ) ≤ C * T * Real.log (N * T) := by
  obtain ⟨K, hK, hcirc⟩ := circle_bound χ hχ hprim
  exact zeroCount_bound_of_circleBound χ hχ hK hcirc

end ExplicitFormulaCore

/-!
## TODOs not attempted in this file

* **Imprimitive χ.** `Spec.zeroCount_bound` has no primitivity hypothesis.
  The reduction: if `χ` is induced by the primitive character `χ₀` of
  conductor `q | N`, then `L(s, χ) = L(s, χ₀) · ∏_{p | N, p ∤ q}
  (1 - χ₀(p) p^{-s})` in the strip, and each Euler factor is nonzero for
  `Re s > 0` (since `|χ₀(p) p^{-s}| = p^{-Re s} < 1`), so `L(s, χ)` and
  `L(s, χ₀)` have the same zeros in the strip. The Euler-factor identity
  for `LFunction` is the missing lemma; the zero-count bound for `χ`
  then follows from the primitive case with `N` replaced by `q ≤ N`
  (so `log (qT) ≤ log (NT)`).
* **The ζ case (χ = 1, `N = 1`).** The completed function is
  `completedRiemannZeta`, which is entire; the same Jensen argument
  applies with centre `2` and `f(2) ≠ 0`, and the circle bound is the
  `N = 1` case of the same strip bound. It does NOT fall out for free
  from the lemmas above because they all assume `χ ≠ 1` (used for
  `differentiable_completedLFunction` and for `LFunction`'s analyticity
  on `univ`). What is needed: the `N = 1` analogues —
  differentiability of `completedRiemannZeta`, nonvanishing of
  `riemannZeta` at `2`, and the strip bound for `ζ` — each a short
  variant of the corresponding lemma above, plus a separate finiteness
  lemma for ζ-zeros (Mathlib already has
  `IsCompact.inter_riemannZetaZeros_finite` in `ZetaZeros.lean`).
* **The `Spec` swap.** Replace the sorry in `Spec.zeros_finite_of_isCompact`
  by the proof of `LZeros_finite_of_isCompact` in this file (same
  statement), delete `zerosUpToN`/`zeroCountN` in favour of
  `Spec.zerosUpTo`/`Spec.zeroCount`, and replace the sorry in
  `Spec.zeroCount_bound` by `zeroCount_bound_nonprincipal` (plus the
  imprimitive reduction). Do NOT add this file to
  `ExplicitFormulaCore.lean` (the proved-files root) until that swap
  is done and the file elaborates green.
-/
