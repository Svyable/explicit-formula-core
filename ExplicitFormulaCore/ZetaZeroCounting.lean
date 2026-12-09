import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.ZeroCounting
import ExplicitFormulaCore.CompletedGrowth
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory
open scoped Topology

/-!
# Explicit-formula core — zero counting for ζ and imprimitive characters (piece N, part 2)

Burner 3CORE-2 (N)-completion (Dec 9, 2026). Status: **proved pieces for
the two remaining cases of `Spec.zeroCount_bound`**, namely

* the **ζ case** (`χ = 1`): the zeros of `L(s, 1)` in the strip are the
  zeros of `riemannZeta`, counted by Jensen's inequality applied to the
  entire function `zetaXi s = s * (s - 1) * completedRiemannZeta₀ s + 1`
  (which equals `s * (s - 1) * completedRiemannZeta s`, so its zeros in
  the strip are exactly the ζ-zeros there);
* the **imprimitive case**: `LZeros χ = LZeros χ.primitiveCharacter`
  (the Euler factors relating `L(s, χ)` to `L(s, χ₀)` are nonzero in
  the strip, since `|χ₀(p) p^{-s}| = p^{-Re s} < 1` there), so the
  primitive bound from `ZeroCounting.lean` transfers.

The assembly into `Spec.lean` (finiteness for `χ = 1`, the two cases of
`Spec.zeroCount_bound`) lives in `Spec.lean` itself, which imports this
file. This file does NOT import `Spec` (no import cycle).

No GRH anywhere. Nothing here is a `sorry`.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- An Euler factor is nonzero in the strip: `|a * p^{-s}| < 1` when
`‖a‖ ≤ 1`, `p ≥ 2`, `Re s > 0`, since `‖p^{-s}‖ = p^{-Re s} < 1`. -/
theorem eulerFactor_ne_zero_of_mem_strip {a : ℂ} (ha : ‖a‖ ≤ 1) {p : ℕ}
    (hp : 2 ≤ p) {ρ : ℂ} (hρ0 : 0 < ρ.re) :
    (1 : ℂ) - a * (p : ℂ) ^ (-ρ) ≠ 0 := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hnorm : ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos]
    simp only [Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hpos : 0 < ‖(p : ℂ) ^ (-ρ)‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos]
    exact Real.rpow_pos_of_pos hppos _
  intro h
  have hx : a * (p : ℂ) ^ (-ρ) = 1 := (sub_eq_zero.mp h).symm
  have h1 : ‖a * (p : ℂ) ^ (-ρ)‖ = 1 := by rw [hx]; simp
  rw [norm_mul] at h1
  have hlt : ‖a‖ * ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
    calc ‖a‖ * ‖(p : ℂ) ^ (-ρ)‖ ≤ 1 * ‖(p : ℂ) ^ (-ρ)‖ :=
          mul_le_mul_of_nonneg_right ha hpos.le
      _ = ‖(p : ℂ) ^ (-ρ)‖ := one_mul _
      _ < 1 := hnorm
  linarith

/-- The nontrivial zeros of `L(s, χ)` in the strip are exactly those of
its primitive character `χ₀`: `L(s, χ) = L(s, χ₀) · ∏_{p | N}
(1 - χ₀(p) p^{-s})` (`LFunction_changeLevel`), and every Euler factor
is nonzero in the strip by `eulerFactor_ne_zero_of_mem_strip`. -/
theorem LZeros_eq_primitiveCharacter (χ : DirichletCharacter ℂ N)
    [NeZero χ.conductor] :
    LZeros χ = LZeros χ.primitiveCharacter := by
  have hq : χ.conductor ∣ N := DirichletCharacter.conductor_dvd_level χ
  have hfactor : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      ∏ p ∈ N.primeFactors,
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-ρ)) ≠ 0 := by
    intro ρ hρ0 hρ1
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact eulerFactor_ne_zero_of_mem_strip
      (DirichletCharacter.norm_le_one χ.primitiveCharacter p) hpprime.two_le hρ0
  have hchange : ∀ ρ : ℂ, ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ =
        DirichletCharacter.LFunction χ.primitiveCharacter ρ *
          ∏ p ∈ N.primeFactors,
            (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-ρ)) := by
    intro ρ hρ1
    have hρne : ρ ≠ 1 := by
      intro h
      rw [h] at hρ1
      simp at hρ1
    conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)]
    exact DirichletCharacter.LFunction_changeLevel hq χ.primitiveCharacter
      (Or.inr hρne)
  ext ρ
  constructor
  · intro hρ
    obtain ⟨h0, hpos, hlt⟩ := hρ
    refine ⟨?_, hpos, hlt⟩
    rw [hchange ρ hlt] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hfactor ρ hpos hlt)
  · intro hρ
    obtain ⟨h0, hpos, hlt⟩ := hρ
    refine ⟨?_, hpos, hlt⟩
    rw [hchange ρ hlt, h0, zero_mul]

/-- For `ρ` in the strip, `L(s, 1)` at level `N` vanishes iff `ζ` does:
`L(s, 1) = (∏_{p | N} (1 - p^{-s})) · ζ(s)` (`LFunctionTrivChar_eq_mul_riemannZeta`)
and every Euler factor is nonzero in the strip. -/
theorem LFunction_one_eq_zero_iff_of_mem_strip {ρ : ℂ} (hρ0 : 0 < ρ.re)
    (hρ1 : ρ.re < 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0 ↔
      riemannZeta ρ = 0 := by
  have hρne : ρ ≠ 1 := by
    intro h
    rw [h] at hρ1
    simp at hρ1
  have hprod : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    simpa using eulerFactor_ne_zero_of_mem_strip (a := (1 : ℂ)) (by simp)
      hpprime.two_le hρ0
  have hchange : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hρne
  rw [hchange]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hprod,
    fun h => by rw [h, mul_zero]⟩

/-- The zero set of `L(s, 1)` at level `N` is the zero set of `L(s, 1)`
at level `1`, i.e. of `riemannZeta`. -/
theorem LZeros_one_eq :
    LZeros (1 : DirichletCharacter ℂ N) = LZeros (1 : DirichletCharacter ℂ 1) := by
  ext ρ
  constructor
  · intro hρ
    obtain ⟨h0, hp, hl⟩ := hρ
    have hζ : riemannZeta ρ = 0 := (LFunction_one_eq_zero_iff_of_mem_strip hp hl).mp h0
    refine ⟨?_, hp, hl⟩
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hζ
  · intro hρ
    obtain ⟨h0, hp, hl⟩ := hρ
    have hζ : riemannZeta ρ = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq] at h0
      exact h0
    exact ⟨(LFunction_one_eq_zero_iff_of_mem_strip hp hl).mpr hζ, hp, hl⟩

/-- Finiteness for the principal character: the zeros of `L(s, 1)` in a
compact set are finite. By `LZeros_one_eq` they are the zeros of
`riemannZeta`, which are finite in compacts by
`IsCompact.inter_riemannZetaZeros_finite`. -/
theorem LZeros_finite_of_isCompact_one {K : Set ℂ} (hK : IsCompact K) :
    (LZeros (1 : DirichletCharacter ℂ N) ∩ K).Finite := by
  rw [LZeros_one_eq]
  apply (IsCompact.inter_riemannZetaZeros_finite hK).subset
  intro ρ hρ
  refine ⟨hρ.2, ?_⟩
  have h0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 := hρ.1.1
  rw [DirichletCharacter.LFunction_modOne_eq] at h0
  exact h0

/-- The entire function whose zeros in the strip are the ζ-zeros:
`zetaXi s = s * (s - 1) * completedRiemannZeta₀ s + 1`. The `+1` is
exactly what cancels the pole terms: `s * (s - 1) * completedRiemannZeta₀ s
+ 1 = s * (s - 1) * completedRiemannZeta s` (see
`zetaXi_eq_mul_completedRiemannZeta`). -/
noncomputable def zetaXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

/-- `zetaXi 2 = π / 3`: `completedRiemannZeta 2 = π/6` (from
`ζ(2) = π²/6` and `Gammaℝ 2 = 1/π`), hence
`completedRiemannZeta₀ 2 = π/6 - 1/2`, hence
`zetaXi 2 = 2 * 1 * (π/6 - 1/2) + 1 = π/3`. -/
theorem zetaXi_two : zetaXi 2 = (Real.pi : ℂ) / 3 := by
  unfold zetaXi
  have hΛ : completedRiemannZeta (2 : ℂ) = (Real.pi : ℂ) / 6 := by
    have hγ : Complex.Gammaℝ (2 : ℂ) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have h := riemannZeta_def_of_ne_zero (s := (2 : ℂ)) (by norm_num)
    rw [riemannZeta_two] at h
    have hγv : Complex.Gammaℝ (2 : ℂ) = (Real.pi : ℂ)⁻¹ := by
      rw [Complex.Gammaℝ_def]
      have e : (-(2 : ℂ) / 2) = (-1 : ℂ) := by norm_num
      rw [e, Complex.cpow_neg_one]
      norm_num [Complex.Gamma_one]
    rw [eq_div_iff hγ] at h
    rw [hγv] at h
    rw [← h]
    field_simp
  have h0 : completedRiemannZeta₀ (2 : ℂ) = (Real.pi : ℂ) / 6 - 1 / 2 := by
    have h := completedRiemannZeta_eq (2 : ℂ)
    rw [hΛ] at h
    norm_num at h
    linear_combination -h
  rw [h0]
  ring

/-- `zetaXi` does not vanish at `s = 2` (its value there is `π/3`). -/
theorem zetaXi_two_ne_zero : zetaXi 2 ≠ 0 := by
  rw [zetaXi_two]
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)

/-- `zetaXi` is entire (`completedRiemannZeta₀` is, by
`differentiable_completedZeta₀`). -/
theorem differentiable_zetaXi : Differentiable ℂ zetaXi := by
  unfold zetaXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

/-- `zetaXi` is analytic on every closed ball. -/
theorem zetaXi_analyticOnNhd {R : ℝ} :
    AnalyticOnNhd ℂ zetaXi (Metric.closedBall (2 : ℂ) R) := by
  intro x _
  exact Differentiable.analyticAt differentiable_zetaXi x

/-- In the strip, `zetaXi s = s * (s - 1) * completedRiemannZeta s`. -/
theorem zetaXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaXi s = s * (s - 1) * completedRiemannZeta s := by
  unfold zetaXi
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h := completedRiemannZeta_eq s
  rw [show completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) by
    linear_combination -h]
  field_simp
  ring

/-- In the critical strip, `zetaXi` and `riemannZeta` have the same zeros:
`zetaXi ρ = ρ * (ρ - 1) * Gammaℝ ρ * ζ(ρ)` with all three prefactors
nonzero there (`ρ ≠ 0`, `ρ ≠ 1`, `Gammaℝ ρ ≠ 0` for `Re ρ > 0`). -/
theorem zetaXi_eq_zero_iff_of_mem_strip {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    zetaXi ρ = 0 ↔ riemannZeta ρ = 0 := by
  have hρne0 : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ1
    simp at hρ1
  have hγ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hρ0
  have hζ : completedRiemannZeta ρ = Complex.Gammaℝ ρ * riemannZeta ρ := by
    have h := riemannZeta_def_of_ne_zero hρne0
    rw [eq_div_iff hγ] at h
    rw [mul_comm] at h
    exact h.symm
  rw [zetaXi_eq_mul_completedRiemannZeta hρne0 hρne1, hζ]
  have hρm1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρne1
  simp only [mul_eq_zero, hρne0, hρm1, hγ, or_false, false_or]

/-- Boundary bound for `completedRiemannZeta₀` on `Re s = 2`: from the
bound `‖completedRiemannZeta s‖ ≤ π²/3` (the `Re s = 2` bound for
`completedLFunction` at level 1) plus `|1/s| ≤ 1/2`, `|1/(1-s)| ≤ 1`. -/
theorem completedRiemannZeta₀_norm_le_on_re_two {s : ℂ} (hs : s.re = 2) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi ^ 2 / 3 + 3 / 2 := by
  have hΛ : ‖completedRiemannZeta s‖ ≤ Real.pi ^ 2 / 3 := by
    have h := completedLFunction_norm_le_on_re_two (1 : DirichletCharacter ℂ 1) hs
    rwa [DirichletCharacter.completedLFunction_modOne_eq] at h
  have h0 : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    linear_combination -h
  have hsnorm : (2 : ℝ) ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hs] at h
    simpa using h
  have h1snorm : (1 : ℝ) ≤ ‖1 - s‖ := by
    have h := Complex.abs_re_le_norm (1 - s)
    have hre : (1 - s).re = -1 := by
      simp only [Complex.sub_re, Complex.one_re, hs]
      norm_num
    rw [hre] at h
    simpa using h
  have h1s : ‖(1 : ℂ) / s‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hsnorm
  have h1ms : ‖(1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1snorm
    simpa using h
  rw [h0]
  have htri : ‖completedRiemannZeta s + 1 / s + 1 / (1 - s)‖
      ≤ ‖completedRiemannZeta s‖ + ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / (1 - s)‖ := by
    have h1 := norm_add_le (completedRiemannZeta s) ((1 : ℂ) / s)
    have h2 := norm_add_le (completedRiemannZeta s + (1 : ℂ) / s) ((1 : ℂ) / (1 - s))
    linarith
  calc ‖completedRiemannZeta s + 1 / s + 1 / (1 - s)‖
      ≤ ‖completedRiemannZeta s‖ + ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / (1 - s)‖ := htri
    _ ≤ Real.pi ^ 2 / 3 + 1 / 2 + 1 := add_le_add (add_le_add hΛ h1s) h1ms
    _ = Real.pi ^ 2 / 3 + 3 / 2 := by ring

/-- Boundary bound for `completedRiemannZeta₀` on `Re s = -1`, by the
functional equation `completedRiemannZeta₀_one_sub` from the `Re s = 2`
bound. -/
theorem completedRiemannZeta₀_norm_le_on_re_neg_one {s : ℂ} (hs : s.re = -1) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi ^ 2 / 3 + 3 / 2 := by
  have h1s : (1 - s).re = 2 := by
    simp only [Complex.sub_re, Complex.one_re, hs]
    norm_num
  rw [← completedRiemannZeta₀_one_sub s]
  exact completedRiemannZeta₀_norm_le_on_re_two h1s

/-- The `IsBigO` form `PhragmenLindelof.vertical_strip` consumes, for
`completedRiemannZeta₀`: the Hurwitz bound
(`completedHurwitzZetaEven₀_norm_le_of_mem_strip` at `a = 0`) says
`completedRiemannZeta₀` is bounded by a constant on the strip, hence
trivially `O(exp (exp |Im z|))`. -/
theorem completedRiemannZeta₀_isBigO_strip :
    ∃ c < Real.pi / 3, ∃ B : ℝ,
      completedRiemannZeta₀ =O[
        Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨K, hK, hKb⟩ := completedHurwitzZetaEven₀_norm_le_of_mem_strip (0 : UnitAddCircle)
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
  calc ‖completedRiemannZeta₀ z‖ ≤ K := hKb hz0 hz1
    _ ≤ max K 0 * Real.exp (Real.exp |z.im|) := by
        calc K ≤ max K 0 := le_max_left _ _
          _ = max K 0 * 1 := (mul_one _).symm
          _ ≤ max K 0 * Real.exp (Real.exp |z.im|) :=
              mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max K 0 * ‖Real.exp (1 * Real.exp (1 * |z.im|))‖ := by rw [hnorm]

/-- Strip bound for `completedRiemannZeta₀` via Phragmén–Lindelöf:
`‖completedRiemannZeta₀ z‖ ≤ π²/3 + 3/2` for `-1 ≤ Re z ≤ 2`. -/
theorem completedRiemannZeta₀_norm_le_strip {z : ℂ} (hz0 : -1 ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖completedRiemannZeta₀ z‖ ≤ Real.pi ^ 2 / 3 + 3 / 2 := by
  have hdiff : DiffContOnCl ℂ completedRiemannZeta₀ (Complex.re ⁻¹' Set.Ioo (-1) 2) :=
    differentiable_completedZeta₀.diffContOnCl
  obtain ⟨c, hc, B, hO⟩ := completedRiemannZeta₀_isBigO_strip
  have hB : ∃ c < Real.pi / (2 - -1), ∃ B : ℝ,
      completedRiemannZeta₀ =O[
        Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨c, ?_, B, hO⟩
    rw [show (2 : ℝ) - -1 = 3 by norm_num]
    exact hc
  exact PhragmenLindelof.vertical_strip hdiff hB
    (fun z hz => completedRiemannZeta₀_norm_le_on_re_neg_one hz)
    (fun z hz => completedRiemannZeta₀_norm_le_on_re_two hz) hz0 hz1

/-- The `completedRiemannZeta₀` bound for `Re w ≥ 2` (and `‖w‖ ≤ 2T+7`),
as a whole: `‖completedRiemannZeta₀ w‖ ≤ (π²/6) · 2·(3(T+4))^(T+4) + 2`,
from the `Re w ≥ 2` bound for `completedRiemannZeta` (level-1 case of
`completedLFunction_norm_le_of_two_le_re`) plus `|1/w| ≤ 1/2`,
`|1/(1-w)| ≤ 1`. -/
theorem completedRiemannZeta₀_norm_le_of_two_le_re {w : ℂ} (hw : 2 ≤ w.re) {T : ℝ}
    (hT : 2 ≤ T) (hwT : ‖w‖ ≤ 2 * T + 7) :
    ‖completedRiemannZeta₀ w‖ ≤
      (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 2 := by
  have h0 : completedRiemannZeta₀ w = completedRiemannZeta w + 1 / w + 1 / (1 - w) := by
    have h := completedRiemannZeta_eq w
    linear_combination -h
  have hΛ : ‖completedRiemannZeta w‖ ≤
      (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
    have h := completedLFunction_norm_le_of_two_le_re (1 : DirichletCharacter ℂ 1)
      hw hT hwT
    rwa [DirichletCharacter.completedLFunction_modOne_eq] at h
  have hwnorm : (2 : ℝ) ≤ ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.re)] at h
    linarith
  have h1wnorm : (1 : ℝ) ≤ ‖1 - w‖ := by
    have h := Complex.abs_re_le_norm (1 - w)
    have hle : (1 : ℝ) ≤ |(1 - w).re| := by
      rw [show (1 - w).re = 1 - w.re by simp,
        abs_of_nonpos (by linarith : (1 : ℝ) - w.re ≤ 0)]
      linarith
    exact le_trans hle h
  have h1w : ‖(1 : ℂ) / w‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hwnorm
  have h1mw : ‖(1 : ℂ) / (1 - w)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1wnorm
    simpa using h
  rw [h0]
  have htri : ‖completedRiemannZeta w + 1 / w + 1 / (1 - w)‖
      ≤ ‖completedRiemannZeta w‖ + ‖(1 : ℂ) / w‖ + ‖(1 : ℂ) / (1 - w)‖ := by
    have h1 := norm_add_le (completedRiemannZeta w) ((1 : ℂ) / w)
    have h2 := norm_add_le (completedRiemannZeta w + (1 : ℂ) / w) ((1 : ℂ) / (1 - w))
    linarith
  calc ‖completedRiemannZeta w + 1 / w + 1 / (1 - w)‖
      ≤ ‖completedRiemannZeta w‖ + ‖(1 : ℂ) / w‖ + ‖(1 : ℂ) / (1 - w)‖ := htri
    _ ≤ (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 1 / 2 + 1 :=
        add_le_add (add_le_add hΛ h1w) h1mw
    _ ≤ (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 2 := by linarith

/-- The circle bound for `zetaXi`, PROVED (Dec 9, 2026). Three cases on
the circle `|z - 2| = 2T + 4`, each assembled to `exp (30 * T * log T)`
(so `K = 30`, as in `circle_bound`):

* `-1 ≤ Re z ≤ 2`: the strip bound `completedRiemannZeta₀_norm_le_strip`
  (Phragmén–Lindelöf from the two boundary bounds +
  `completedRiemannZeta₀_isBigO_strip`); the prefactor `|z * (z - 1)|`
  is polynomial in `T`.
* `Re z < -1`: functional-equation reflection
  (`completedRiemannZeta₀_one_sub`), then the `Re > 2` bound for
  `completedRiemannZeta₀ (1 - z)`.
* `Re z > 2`: the `Re > 2` bound for `completedRiemannZeta₀` directly
  (`completedRiemannZeta₀_norm_le_of_two_le_re`).

The `log T` (rather than `log (N * T)`) is because this is the `N = 1`
case; the `log (N * T)` form for general `N` follows in `Spec.lean`
from `log T ≤ log (N * T)`. -/
theorem zetaXi_circle_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 2 ≤ T →
      ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
        ‖zetaXi z‖ ≤ Real.exp (K * T * Real.log T) := by
  refine ⟨30, by norm_num, ?_⟩
  intro T hT z hz
  have hT0 : (0 : ℝ) < T := by linarith
  have hT4pos : (0 : ℝ) < T + 4 := by linarith
  have hlogT0 : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
  have hlog2gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogTge : Real.log 2 ≤ Real.log T :=
    Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ T)
  have hTL : (1 : ℝ) ≤ T * Real.log T := by
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [hlog2gt]
      _ ≤ T * Real.log T :=
          mul_le_mul hT hlogTge (Real.log_pos (by norm_num)).le (by linarith)
  have hpi2 : Real.pi ^ 2 < 16 := by
    have h := mul_pos (sub_pos.mpr Real.pi_lt_four)
      (show (0 : ℝ) < Real.pi + 4 by linarith [Real.pi_pos])
    nlinarith [h]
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
  have hlog62 : Real.log 62 ≤ 5 := by
    have h1 : Real.log 62 ≤ Real.log 64 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    have h3 := Real.log_two_lt_d9
    linarith [h1, h2, h3]
  have hlog211 : Real.log 211 ≤ 6 := by
    have h1 : Real.log 211 ≤ Real.log 256 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
      norm_num
    have h3 := Real.log_two_lt_d9
    linarith [h1, h2, h3]
  have hT2log : Real.log (T ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]
    norm_num
  have hC12 : (T + 4) * Real.log (3 * (T + 4)) ≤ 16 * (T * Real.log T) := by
    have hle : Real.log (3 * (T + 4)) ≤ Real.log 15 + Real.log T := by
      have h1 : (3 : ℝ) * (T + 4) ≤ 15 * T := by linarith [hT]
      have h2 : Real.log (3 * (T + 4)) ≤ Real.log (15 * T) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (15 * T) = Real.log 15 + Real.log T :=
        Real.log_mul (by norm_num) (by linarith : T ≠ 0)
      rw [h3] at h2
      exact h2
    have h4 : (T + 4) * Real.log (3 * (T + 4)) ≤
        (T + 4) * (Real.log 15 + Real.log T) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have h5 : (T + 4) * Real.log 15 ≤ 13 * (T * Real.log T) := by
      have h9 : (9 : ℝ) / 13 ≤ Real.log T := by
        have h := Real.log_two_gt_d9
        linarith [hlogTge]
      have h13 : (9 : ℝ) ≤ 13 * Real.log T := by linarith [h9]
      calc (T + 4) * Real.log 15 ≤ (3 * T) * 3 :=
            mul_le_mul (by linarith : T + 4 ≤ 3 * T) hlog15
              (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 15))
              (by linarith : (0 : ℝ) ≤ 3 * T)
        _ = 9 * T := by ring
        _ ≤ 13 * (T * Real.log T) := by
            calc (9 : ℝ) * T = T * 9 := by ring
              _ ≤ T * (13 * Real.log T) :=
                  mul_le_mul_of_nonneg_left h13 (by linarith)
              _ = 13 * (T * Real.log T) := by ring
    have h6 : (T + 4) * Real.log T ≤ 3 * (T * Real.log T) := by
      calc (T + 4) * Real.log T ≤ (3 * T) * Real.log T :=
            mul_le_mul_of_nonneg_right (by linarith : T + 4 ≤ 3 * T) hlogT0
        _ = 3 * (T * Real.log T) := by ring
    calc (T + 4) * Real.log (3 * (T + 4))
        ≤ (T + 4) * (Real.log 15 + Real.log T) := h4
      _ = (T + 4) * Real.log 15 + (T + 4) * Real.log T := by ring
      _ ≤ 13 * (T * Real.log T) + 3 * (T * Real.log T) := add_le_add h5 h6
      _ = 16 * (T * Real.log T) := by ring
  have toExp : ∀ M : ℝ, 0 < M → Real.log M ≤ 30 * T * Real.log T →
      ‖zetaXi z‖ ≤ M →
      ‖zetaXi z‖ ≤ Real.exp (30 * T * Real.log T) := by
    intro M hMpos hlog hle
    calc ‖zetaXi z‖ ≤ M := hle
      _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp (30 * T * Real.log T) := Real.exp_le_exp.mpr hlog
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
  have hzz : ‖z * (z - 1)‖ ≤ 30 * T ^ 2 := by
    calc ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul _ _
      _ ≤ (2 * T + 6) * (2 * T + 7) := by
          apply mul_le_mul hznorm _ (norm_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * T + 6)
          calc ‖z - 1‖ ≤ ‖z‖ + 1 := by
                calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = ‖z‖ + 1 := by rw [norm_one]
            _ ≤ (2 * T + 6) + 1 := by linarith [hznorm]
            _ = 2 * T + 7 := by ring
      _ ≤ (5 * T) * (6 * T) := by
          apply mul_le_mul (by linarith : 2 * T + 6 ≤ 5 * T)
            (by linarith : 2 * T + 7 ≤ 6 * T) (by linarith) (by linarith)
      _ = 30 * T ^ 2 := by ring
  have hxi : ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := by
    unfold zetaXi
    calc ‖z * (z - 1) * completedRiemannZeta₀ z + 1‖
        ≤ ‖z * (z - 1) * completedRiemannZeta₀ z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := by
          rw [norm_mul, norm_one]
  -- Shared step for the two `Re z > 2`-type cases: from a bound on
  -- `‖completedRiemannZeta₀ z‖` to the circle bound for `zetaXi z`.
  have hcase : ‖completedRiemannZeta₀ z‖ ≤
      (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 2 →
      ‖zetaXi z‖ ≤ Real.exp (30 * T * Real.log T) := by
    intro hCz
    have hX : (1 : ℝ) ≤ (3 * (T + 4)) ^ (T + 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hAge : (2 : ℝ) ≤ (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
      have hpi : (2 : ℝ) ≤ Real.pi ^ 2 / 6 * 2 := by
        have h := Real.pi_gt_three
        nlinarith [h, Real.pi_pos]
      calc (2 : ℝ) ≤ (Real.pi ^ 2 / 6) * 2 := hpi
        _ = (Real.pi ^ 2 / 6) * 2 * 1 := by ring
        _ ≤ (Real.pi ^ 2 / 6) * 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by ring
    have hC0' : ‖completedRiemannZeta₀ z‖ ≤
        2 * ((Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ))) := by
      calc ‖completedRiemannZeta₀ z‖
          ≤ (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 2 := hCz
        _ ≤ (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) +
              (Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
            linarith [hAge]
        _ = 2 * ((Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ))) := by ring
    have hprod : ‖zetaXi z‖ ≤
        62 * T ^ 2 * ((Real.pi ^ 2 / 3) * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
      calc ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := hxi
        _ ≤ (30 * T ^ 2) * (2 * ((Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)))) + 1 :=
            add_le_add (mul_le_mul hzz hC0' (norm_nonneg _) (by positivity))
              (le_refl 1)
        _ ≤ 62 * T ^ 2 * ((Real.pi ^ 2 / 3) * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by
            have e1 : (30 * T ^ 2) * (2 * ((Real.pi ^ 2 / 6) * (2 * (3 * (T + 4)) ^ (T + 4 : ℝ)))) + 1
                = 20 * (Real.pi ^ 2 * T ^ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) + 1 := by ring
            have e2 : 62 * T ^ 2 * ((Real.pi ^ 2 / 3) * (3 * (T + 4)) ^ (T + 4 : ℝ))
                = (62 / 3) * (Real.pi ^ 2 * T ^ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ)) := by ring
            rw [e1, e2]
            have hpi2' : (9 : ℝ) < Real.pi ^ 2 := by
              nlinarith [Real.pi_gt_three, Real.pi_pos]
            have hT2 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [hT]
            have hY : (36 : ℝ) ≤ Real.pi ^ 2 * T ^ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) := by
              calc (36 : ℝ) = 9 * 4 * 1 := by norm_num
                _ ≤ Real.pi ^ 2 * T ^ 2 * (3 * (T + 4)) ^ (T + 4 : ℝ) :=
                    mul_le_mul (mul_le_mul hpi2'.le hT2 (by norm_num) (by positivity)) hX
                      (by norm_num) (by positivity)
            linarith [hY]
    apply toExp _ _ _ hprod
    · positivity
    · rw [Real.log_mul (by positivity : (62 : ℝ) * T ^ 2 ≠ 0) (by positivity),
        Real.log_mul (by norm_num : (62 : ℝ) ≠ 0) (by positivity : (T : ℝ) ^ 2 ≠ 0),
        Real.log_mul (by positivity : (Real.pi : ℝ) ^ 2 / 3 ≠ 0) (by positivity),
        hT2log, Real.log_rpow (by positivity : (0 : ℝ) < 3 * (T + 4))]
      have h1 : Real.log 62 ≤ 5 * (T * Real.log T) := by
        calc Real.log 62 ≤ 5 := hlog62
          _ = 5 * 1 := (mul_one 5).symm
          _ ≤ 5 * (T * Real.log T) := mul_le_mul_of_nonneg_left hTL (by norm_num)
      have h2 : (2 : ℝ) * Real.log T ≤ 2 * (T * Real.log T) := by
        calc (2 : ℝ) * Real.log T = 2 * (1 * Real.log T) := by ring
          _ ≤ 2 * (T * Real.log T) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              calc (1 : ℝ) * Real.log T = Real.log T := one_mul _
                _ ≤ T * Real.log T := by
                    calc Real.log T = 1 * Real.log T := (one_mul _).symm
                      _ ≤ T * Real.log T :=
                          mul_le_mul_of_nonneg_right (by linarith) hlogT0
      have h3 : Real.log (Real.pi ^ 2 / 3) ≤ 2 * (T * Real.log T) := by
        calc Real.log (Real.pi ^ 2 / 3) ≤ 2 := hlogpi3
          _ = 2 * 1 := (mul_one 2).symm
          _ ≤ 2 * (T * Real.log T) := mul_le_mul_of_nonneg_left hTL (by norm_num)
      calc Real.log 62 + 2 * Real.log T +
            (Real.log (Real.pi ^ 2 / 3) + (T + 4) * Real.log (3 * (T + 4)))
          ≤ 5 * (T * Real.log T) + 2 * (T * Real.log T) +
            (2 * (T * Real.log T) + 16 * (T * Real.log T)) :=
            add_le_add (add_le_add h1 h2) (add_le_add h3 hC12)
        _ = 25 * (T * Real.log T) := by ring
        _ ≤ 30 * (T * Real.log T) := by
            exact mul_le_mul_of_nonneg_right (by norm_num : (25 : ℝ) ≤ 30)
              (mul_nonneg (by linarith) hlogT0)
        _ = 30 * T * Real.log T := by ring
  rcases lt_or_ge z.re (-1) with hlt | hge
  · -- Case B: FE reflection (Re z < -1)
    have h1zre : 2 ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [hlt]
    have hFE : completedRiemannZeta₀ z = completedRiemannZeta₀ (1 - z) := by
      have h := completedRiemannZeta₀_one_sub (1 - z)
      rw [sub_sub_cancel] at h
      exact h
    apply hcase
    rw [hFE]
    exact completedRiemannZeta₀_norm_le_of_two_le_re h1zre hT h1z
  · rcases le_or_gt z.re 2 with hle | hgt
    · -- Case A: strip
      have hstrip := completedRiemannZeta₀_norm_le_strip hge hle
      have hC0 : Real.pi ^ 2 / 3 + 3 / 2 ≤ 7 := by linarith [hpi2]
      have hprod : ‖zetaXi z‖ ≤ 211 * T ^ 2 := by
        calc ‖zetaXi z‖ ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ + 1 := hxi
          _ ≤ (30 * T ^ 2) * 7 + 1 := by
              apply add_le_add _ (le_refl 1)
              exact mul_le_mul hzz
                (by linarith [hstrip, hC0] : ‖completedRiemannZeta₀ z‖ ≤ 7)
                (norm_nonneg _) (by positivity)
          _ ≤ 211 * T ^ 2 := by
              have hT2 : (1 : ℝ) ≤ T ^ 2 := by nlinarith [hT]
              nlinarith [hT2]
      apply toExp _ _ _ hprod
      · positivity
      · rw [Real.log_mul (by norm_num : (211 : ℝ) ≠ 0) (by positivity : (T : ℝ) ^ 2 ≠ 0),
          hT2log]
        have h1 : Real.log 211 ≤ 6 * (T * Real.log T) := by
          calc Real.log 211 ≤ 6 := hlog211
            _ = 6 * 1 := (mul_one 6).symm
            _ ≤ 6 * (T * Real.log T) := mul_le_mul_of_nonneg_left hTL (by norm_num)
        have h2 : (2 : ℝ) * Real.log T ≤ 2 * (T * Real.log T) := by
          calc (2 : ℝ) * Real.log T = 2 * (1 * Real.log T) := by ring
            _ ≤ 2 * (T * Real.log T) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                calc (1 : ℝ) * Real.log T = Real.log T := one_mul _
                  _ ≤ T * Real.log T := by
                      calc Real.log T = 1 * Real.log T := (one_mul _).symm
                        _ ≤ T * Real.log T :=
                            mul_le_mul_of_nonneg_right (by linarith) hlogT0
        calc Real.log 211 + 2 * Real.log T
            ≤ 6 * (T * Real.log T) + 2 * (T * Real.log T) := add_le_add h1 h2
          _ = 8 * (T * Real.log T) := by ring
          _ ≤ 30 * (T * Real.log T) := by
              exact mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 30)
                (mul_nonneg (by linarith) hlogT0)
          _ = 30 * T * Real.log T := by ring
    · -- Case C: Re z > 2, direct bound
      exact hcase (completedRiemannZeta₀_norm_le_of_two_le_re (le_of_lt hgt) hT
        (by linarith [hznorm] : ‖z‖ ≤ 2 * T + 7))

/-- The ζ-zeros with `|Im ρ| ≤ T`, as a finite set. Built on the proved
`LZeros_finite_of_isCompact_one` (at level 1), so it is `sorryAx`-free.
(After the swap into `Spec`, this coincides with
`Spec.zerosUpTo (1 : DirichletCharacter ℂ 1)` by proof irrelevance.) -/
noncomputable def zetaZerosUpTo (T : ℝ) : Finset ℂ :=
  let hfin : ({ρ | ρ ∈ LZeros (1 : DirichletCharacter ℂ 1) ∧ |ρ.im| ≤ T} : Set ℂ).Finite := by
    have hfin := LZeros_finite_of_isCompact_one (N := 1)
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

/-- Membership in `zetaZerosUpTo`. -/
theorem zetaZerosUpTo_mem (T : ℝ) (ρ : ℂ) :
    ρ ∈ zetaZerosUpTo T ↔ ρ ∈ LZeros (1 : DirichletCharacter ℂ 1) ∧ |ρ.im| ≤ T := by
  simp [zetaZerosUpTo]

/-- The zero-counting function `N(T, ζ)`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  (zetaZerosUpTo T).card

/-- Every counted ζ-zero contributes at least `1` to the divisor of
`zetaXi` on the disc of radius `T+2`: at a zero the analytic order is
a positive finite natural number. Finiteness of the order uses the
identity principle, as in `divisor_ge_one_of_mem_zerosUpToN`, with
`zetaXi_two_ne_zero` in place of `completedLFunction_two_ne_zero`. -/
theorem zetaXi_divisor_ge_one_of_mem {T : ℝ} (ρ : ℂ)
    (hρ : ρ ∈ zetaZerosUpTo T) :
    1 ≤ MeromorphicOn.divisor zetaXi (Metric.closedBall (2 : ℂ) (T + 2)) ρ := by
  have hρmem := (zetaZerosUpTo_mem T ρ).mp hρ
  have hρball : ρ ∈ Metric.closedBall (2 : ℂ) (T + 2) :=
    zeros_mem_closedBall_two (1 : DirichletCharacter ℂ 1) hρmem.1 hρmem.2
  have hA := zetaXi_analyticOnNhd (R := T + 2)
  have hzero : zetaXi ρ = 0 := by
    have hζ : riemannZeta ρ = 0 := by
      have h0 := hρmem.1.1
      rw [DirichletCharacter.LFunction_modOne_eq] at h0
      exact h0
    exact (zetaXi_eq_zero_iff_of_mem_strip hρmem.1.2.1 hρmem.1.2.2).mpr hζ
  have hne : analyticOrderAt zetaXi ρ ≠ 0 :=
    ((hA ρ hρball).analyticOrderAt_ne_zero).mpr hzero
  have htop : analyticOrderAt zetaXi ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ, zetaXi z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop).frequently
    have hT : (0 : ℝ) ≤ T := le_trans (abs_nonneg _) hρmem.2
    have hEq : Set.EqOn zetaXi 0 (Metric.closedBall (2 : ℂ) (T + 2)) :=
      hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (T + 2)).isPreconnected hρball hfreq
    exact zetaXi_two_ne_zero (by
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

/-- The number of counted ζ-zeros is at most the divisor sum of `zetaXi`
on the disc of radius `T+2` (divisors count with multiplicity, which
only helps for an upper bound). -/
theorem zetaZeroCount_le_divisor_finsum {T : ℝ} :
    (zetaZeroCount T : ℝ) ≤
      ∑ᶠ u, (MeromorphicOn.divisor zetaXi (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) := by
  classical
  have hA := zetaXi_analyticOnNhd (R := T + 2)
  have hfin : (MeromorphicOn.divisor zetaXi (Metric.closedBall (2 : ℂ) (T + 2))).support.Finite :=
    (MeromorphicOn.divisor zetaXi (Metric.closedBall (2 : ℂ) (T + 2))).finiteSupport
      (isCompact_closedBall _ _)
  have hsub : zetaZerosUpTo T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ne_of_gt (zetaXi_divisor_ge_one_of_mem ρ hρ)
  calc (zetaZeroCount T : ℝ) = ((zetaZerosUpTo T).card : ℝ) := rfl
    _ = ∑ _ρ ∈ zetaZerosUpTo T, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ ρ ∈ zetaZerosUpTo T, (MeromorphicOn.divisor zetaXi
          (Metric.closedBall (2 : ℂ) (T + 2)) ρ : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact_mod_cast zetaXi_divisor_ge_one_of_mem ρ hρ
    _ ≤ ∑ ρ ∈ hfin.toFinset, (MeromorphicOn.divisor zetaXi
          (Metric.closedBall (2 : ℂ) (T + 2)) ρ : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro ρ hρt _
        exact_mod_cast divisor_nonneg_of_analyticOnNhd hA
          ((MeromorphicOn.divisor zetaXi (Metric.closedBall (2 : ℂ) (T + 2))).supportWithinDomain
            ((Set.Finite.mem_toFinset hfin).mp hρt))
    _ = ∑ᶠ u, (MeromorphicOn.divisor zetaXi
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) := by
        rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
        intro x hx
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        rw [Function.mem_support] at hx
        exact Int.cast_ne_zero.mp hx

/-- Jensen assembly for `zetaXi`, conditional only on a circle bound:
with `r = T+2`, `R = 2T+4` (so `R/r = 2`, `log (R/r) = log 2`), centre
`2`, `f = zetaXi`, `sum_divisor_le` gives
`zetaZeroCount ≤ log (M / ‖zetaXi 2‖) / log 2`. -/
theorem zetaZeroCount_le_of_circleBound {T M : ℝ} (hT : 2 ≤ T) (hM1 : 1 ≤ M)
    (hM : ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4), ‖zetaXi z‖ ≤ M) :
    (zetaZeroCount T : ℝ) ≤
      Real.log (M / ‖zetaXi 2‖) / Real.log 2 := by
  have hR : (0 : ℝ) < 2 * T + 4 := by linarith
  have hr : (0 : ℝ) < T + 2 := by linarith
  have hA := zetaXi_analyticOnNhd (R := 2 * T + 4)
  have h2 := zetaXi_two_ne_zero
  have hdiv := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ)) (r := T + 2) (R := 2 * T + 4)
    (f := zetaXi) (M := M)
    (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos hR]; linarith)
    hM1
    (by rw [abs_of_pos hR]; exact hA)
    h2
    (by rw [abs_of_pos hR]; exact hM)
  rw [abs_of_pos hr] at hdiv
  have hcast : (∑ᶠ u, (MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ)) =
      ((∑ᶠ u, MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 : ℂ) (T + 2)) u : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor zetaXi
        (Metric.closedBall (2 : ℂ) (T + 2))).finiteSupport (isCompact_closedBall _ _))).symm
  calc (zetaZeroCount T : ℝ)
      ≤ ∑ᶠ u, (MeromorphicOn.divisor zetaXi
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℝ) :=
        zetaZeroCount_le_divisor_finsum
    _ = ((∑ᶠ u, MeromorphicOn.divisor zetaXi
          (Metric.closedBall (2 : ℂ) (T + 2)) u : ℤ) : ℝ) := hcast
    _ ≤ Real.log (M / ‖zetaXi 2‖) /
          Real.log ((2 * T + 4) / (T + 2)) := hdiv
    _ = Real.log (M / ‖zetaXi 2‖) / Real.log 2 := by
        rw [show (2 * T + 4) / (T + 2) = 2 by
          rw [div_eq_iff (by linarith : (T : ℝ) + 2 ≠ 0)]; ring]

/-- From a circle bound of the form `M = exp (K * T * log T)` to the
final shape: `‖zetaXi 2‖ = π/3 ≠ 0` is a positive constant, absorbed
into `C` using `1 ≤ T * log T` for `T ≥ 2`. -/
theorem zetaZeroCount_bound_of_circleBound {K : ℝ} (hK : 0 ≤ K)
    (hcirc : ∀ T : ℝ, 2 ≤ T → ∀ z ∈ Metric.sphere (2 : ℂ) (2 * T + 4),
      ‖zetaXi z‖ ≤ Real.exp (K * T * Real.log T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount T : ℝ) ≤ C * T * Real.log T := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K + |Real.log ‖zetaXi 2‖|) / Real.log 2,
    div_nonneg (by linarith [abs_nonneg (Real.log ‖zetaXi 2‖)])
      hlog2.le, ?_⟩
  intro T hT
  have hlogT : (0 : ℝ) ≤ Real.log T := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
  have hlog2gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hTL : (1 : ℝ) ≤ T * Real.log T := by
    have hlogTge : Real.log 2 ≤ Real.log T :=
      Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ T)
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [hlog2gt]
      _ ≤ T * Real.log T :=
          mul_le_mul hT hlogTge (Real.log_pos (by norm_num)).le (by linarith)
  have hM1 : (1 : ℝ) ≤ Real.exp (K * T * Real.log T) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hK (by linarith)) hlogT)
  have hle := zetaZeroCount_le_of_circleBound hT hM1 (hcirc T hT)
  have h2 := zetaXi_two_ne_zero
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (norm_pos_iff.mpr h2)),
    Real.log_exp] at hle
  have hnum : K * T * Real.log T - Real.log ‖zetaXi 2‖
      ≤ (K + |Real.log ‖zetaXi 2‖|) * (T * Real.log T) := by
    have h1 : -Real.log ‖zetaXi 2‖ ≤ |Real.log ‖zetaXi 2‖| := neg_le_abs _
    have h2' : |Real.log ‖zetaXi 2‖| ≤
        |Real.log ‖zetaXi 2‖| * (T * Real.log T) := by
      calc |Real.log ‖zetaXi 2‖|
          = |Real.log ‖zetaXi 2‖| * 1 := (mul_one _).symm
        _ ≤ |Real.log ‖zetaXi 2‖| * (T * Real.log T) :=
          mul_le_mul_of_nonneg_left hTL (abs_nonneg _)
    calc K * T * Real.log T - Real.log ‖zetaXi 2‖
        ≤ K * T * Real.log T + |Real.log ‖zetaXi 2‖| := by linarith
      _ ≤ K * (T * Real.log T) + |Real.log ‖zetaXi 2‖| * (T * Real.log T) := by
          have : K * T * Real.log T = K * (T * Real.log T) := by ring
          rw [this]
          exact add_le_add (le_refl _) h2'
      _ = (K + |Real.log ‖zetaXi 2‖|) * (T * Real.log T) := by ring
  calc (zetaZeroCount T : ℝ)
      ≤ (K * T * Real.log T - Real.log ‖zetaXi 2‖) / Real.log 2 := hle
    _ ≤ ((K + |Real.log ‖zetaXi 2‖|) * (T * Real.log T)) / Real.log 2 :=
        div_le_div_of_nonneg_right hnum hlog2.le
    _ = ((K + |Real.log ‖zetaXi 2‖|) / Real.log 2) * (T * Real.log T) := by
        rw [div_mul_eq_mul_div]
    _ = ((K + |Real.log ‖zetaXi 2‖|) / Real.log 2) * T * Real.log T := by ring

/-- (N) Zero counting for ζ: `N(T, ζ) ≪ T log T`, unconditional. From
`zetaXi_circle_bound` via the Jensen assembly above. -/
theorem zeroCount_bound_zeta :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount T : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨K, hK, hcirc⟩ := zetaXi_circle_bound
  exact zetaZeroCount_bound_of_circleBound hK hcirc

end ExplicitFormulaCore
