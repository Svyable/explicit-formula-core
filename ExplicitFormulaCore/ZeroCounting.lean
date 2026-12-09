import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Spec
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

Burner 3CORE-2 (Dec 8, 2026). Status: **WRITTEN-ONLY — not Lean-checked.**

No Lean check has been run on this file in this cell: an execution-risk
flag blocks `lake`/`lean`/`git` invocations here, so every lemma below is
carefully-written Lean text whose Mathlib lemma names were verified by
READING the Mathlib sources (see `research/N-TRACE.md` for the per-name
audit), but none of it has elaborated. Do NOT claim any lemma here is
proved until `lake build` (or `lake env lean`) exits 0 on this file and
`#print axioms` on the main lemmas shows only
`[propext, Classical.choice, Quot.sound]`.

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

## The single `sorry` in this file

`circle_bound` is the ONLY sorry. It is the genuine mathematical gap:
a uniform bound for `‖completedLFunction χ‖` on the circle
`|s - 2| = 2T + 4`. See `research/GAMMA-BOUNDS-AUDIT.md` for the full
audit. Two corrections to `research/ZERO-COUNTING-DECOMPOSITION.md`:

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
   hypothesis). That bound must come from the completed function's own
   definition (Hurwitz theta-kernel Mellin representation), not from
   `L · γ`. It is the remaining unscoped input; see the audit.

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

/-- (N3) THE BLOCKED LEMMA — the circle bound. Status: `sorry`, and the
`sorry` is the whole content of this declaration; everything else in
this file is written as a complete proof (unverified) or conditional
on this lemma.

Claim: for primitive nontrivial `χ` there is `K ≥ 0` with
`‖completed χ z‖ ≤ exp (K * T * log (N * T))` for all `T ≥ 2` and all
`z` on the circle `|z - 2| = 2T + 4`.

Why this is not proved here, and exactly what is missing
(see `research/GAMMA-BOUNDS-AUDIT.md` for the full audit):

* The two boundary bounds needed are proved above:
  `‖completed‖ ≤ π²/3` on `Re s = 2` and `‖completed‖ ≤ N²·π²/3` on
  `Re s = -1`. Interpolating them across the strip `-1 ≤ Re s ≤ 2`
  with `PhragmenLindelof.vertical_strip` (which EXISTS in Mathlib)
  would give `‖completed z‖ ≤ N²·π²/3` for every `z` in the strip,
  hence on the whole circle (the circle lies in the strip
  `-2T-2 ≤ Re z ≤ 2T+6`? NO — the circle is NOT contained in the
  strip: points on the circle have `Re z` down to `-2T-2`. The PL
  step must be applied differently: the circle bound is needed only
  through `log M`, and the standard argument bounds `log|completed|`
  on the circle by the strip bound for the part of the circle inside
  the strip together with the functional equation for the part with
  `Re z < -1` (reflecting to `Re (1-z) > 2`, where the `Re = 2`
  boundary bound applies up to the conductor factor `N^{1/2 - Re z}`,
  contributing `O(T log N)`). The assembly of these two pieces into
  the stated `exp (K * T * log (N*T))` form is unwritten.
* The Phragmén–Lindelöf step itself needs one input that is NOT in
  this file and NOT in Mathlib in ready form: a crude a-priori growth
  bound for the completed function in the strip, e.g.
  `‖completed χ z‖ ≤ C * (1 + ‖z‖)^A` for `-1 ≤ Re z ≤ 2`
  (to feed PL's `IsBigO` hypothesis, `=O[·] exp (B * exp (c * |Im z|))`
  with `c < π/3`). Candidate route: the completed function's own
  definition via completed Hurwitz zeta functions as Mellin transforms
  of Jacobi theta kernels (`HurwitzZetaEven`, importing
  `JacobiTheta.Bounds`) — bound the Mellin integral directly. This is
  the remaining unscoped sub-project; it is NOT the gamma bound
  (the gamma bound needed here, `gamma_norm_le_two_of_re`, is
  elementary and is proved above).
* The factorwise gamma bound on the circle is FALSE (poles of `Γ(s/2)`
  at `s ∈ {0, -2, -4, …}` lie essentially on the circle); do not
  attempt to prove `circle_bound` by bounding `L` and `γ` separately
  on the circle. The completed function must be bounded as a whole.

With `K = 3` the numerology works once the strip bound
`‖completed‖ ≤ N²·π²/3` is in hand: on the circle, the FE-reflected
part contributes at most `N^{2T+5/2}` (from `N^{1/2 - Re z}` with
`Re z ≥ -2T-2`), so `log M ≤ (2T + 5/2) * log N + log (π²/3) ≤
3 * T * log (N * T)` for `T ≥ 2` (using `log N ≤ log (N*T)` and
`1 ≤ T * log (N*T)`). -/
theorem circle_bound (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hprim : DirichletCharacter.IsPrimitive χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
        ‖DirichletCharacter.completedLFunction χ z‖ ≤
          Real.exp (K * T * Real.log (N * T)) := by
  sorry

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

/-- (N) Zero counting for primitive nontrivial `χ`, modulo `circle_bound`.
This is the file's end point: its proof is two lines, and its only
dependence on a `sorry` is through `circle_bound`. It is therefore
BLOCKED, not proved. After the `Spec` swap (see the file header),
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
