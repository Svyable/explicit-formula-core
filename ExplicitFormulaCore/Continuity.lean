import ExplicitFormulaCore.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Complex.Basic

open scoped Topology

/-!
# Explicit-formula core — continuity of the smoothed sum (P4)

Burner 3CORE (Dec 8, 2026). Status: **proved pieces, sorry-free**.

`ψ(x, χ)` itself is a step function, but the *smoothed* sum is
continuous in `x`: when `x` crosses an integer `n`, the new summand
enters with weight `(1 - n/x) = 0`. This is the (P4) input to the
Perron decomposition — Mellin inversion (`Complex.mellinInv_mellin_eq`)
needs `ContinuousAt` of the smoothed sum at every `x > 0`.

Proof shape: extend each summand by `0` for `x < n` (`smoothTerm`);
each extended summand is continuous by `continuous_if` (the two
branches agree at the junction `x = n`); the smoothed sum is locally
a fixed finite sum of these terms (on `x < ⌊x₀⌋₊ + 2` only
`n ≤ ⌊x₀⌋₊ + 1` can contribute).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- `Λ 0 = 0`: `0` is not a prime power. -/
theorem vonMangoldt_zero : ArithmeticFunction.vonMangoldt 0 = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  rintro ⟨p, k, hp, hk, hpk⟩
  exact pow_ne_zero k hp.ne_zero hpk

/-- The n-th summand of the smoothed sum, extended by `0` for `x < n`. -/
noncomputable def smoothTerm (χ : DirichletCharacter ℂ N) (n : ℕ) (x : ℝ) : ℂ :=
  if (n : ℝ) ≤ x then (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)
  else 0

omit [NeZero N] in
/-- Each extended summand is continuous in `x`: at the junction `x = n`
the two branches agree (both `0`). -/
theorem continuous_smoothTerm (χ : DirichletCharacter ℂ N) (n : ℕ) :
    Continuous (smoothTerm χ n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hfun : smoothTerm χ 0 = fun _ => 0 := by
      funext x
      unfold smoothTerm
      simp
    rw [hfun]
    exact continuous_const
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    unfold smoothTerm
    apply continuous_if
    · intro a ha
      have ha' : a ∈ frontier (Set.Ici (n : ℝ)) := ha
      rw [frontier_Ici, Set.mem_singleton_iff] at ha'
      subst ha'
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hcast : (((n : ℝ)) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
      rw [hcast, div_self hne, sub_self, mul_zero]
    · show ContinuousOn _ (closure (Set.Ici (n : ℝ)))
      rw [closure_Ici]
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.sub continuousOn_const ?_
      refine ContinuousOn.div continuousOn_const Complex.continuous_ofReal.continuousOn ?_
      intro x hx
      have hx1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hn1) hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
    · exact continuousOn_const

omit [NeZero N] in
/-- The smoothed sum is the finite sum of the extended summands over
`range (⌊x⌋₊ + 1)`: the `n = 0` term vanishes (`Λ 0 = 0`) and terms
with `n > ⌊x⌋₊` vanish (the `if` condition fails). -/
theorem chebPsiSmooth_eq_sum_smoothTerm (χ : DirichletCharacter ℂ N) (x : ℝ) :
    chebPsiSmooth χ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), smoothTerm χ n x := by
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    omega
  have hvan : ∀ n ∈ Finset.range (⌊x⌋₊ + 1), n ∉ Finset.Icc 1 ⌊x⌋₊ →
      (if (n : ℝ) ≤ x then (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)
        else 0) = 0 := by
    intro n hn hnIcc
    rw [Finset.mem_Icc] at hnIcc
    by_cases h0 : n = 0
    · subst h0
      simp
    · have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hgt : ⌊x⌋₊ < n := by
        by_contra hc
        push Not at hc
        exact hnIcc ⟨h1, hc⟩
      show (if (n : ℝ) ≤ x then (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 - n / x) else 0) = 0
      rw [ite_eq_right]
      intro hle2
      have hle3 : n ≤ ⌊x⌋₊ := Nat.le_floor hle2
      omega
  unfold chebPsiSmooth smoothTerm
  rw [← Finset.sum_subset hsub hvan]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [ite_eq_left]
  by_cases hx0 : 0 ≤ x
  · calc (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn.2
      _ ≤ x := Nat.floor_le hx0
  · push Not at hx0
    have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega

omit [NeZero N] in
/-- (P4) The smoothed sum is continuous in `x`. -/
theorem continuous_chebPsiSmooth (χ : DirichletCharacter ℂ N) :
    Continuous (chebPsiSmooth χ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsum : Continuous
      (fun x : ℝ => ∑ n ∈ Finset.range (⌊x₀⌋₊ + 2), smoothTerm χ n x) :=
    continuous_finsetSum _ (fun n _ => continuous_smoothTerm χ n)
  have hx₀lt : x₀ < (⌊x₀⌋₊ : ℝ) + 1 := by
    by_contra h
    push Not at h
    have hle : ⌊x₀⌋₊ + 1 ≤ ⌊x₀⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have hU : Set.Iio ((⌊x₀⌋₊ + 2 : ℕ) : ℝ) ∈ 𝓝 x₀ := by
    apply IsOpen.mem_nhds isOpen_Iio
    show x₀ < ((⌊x₀⌋₊ + 2 : ℕ) : ℝ)
    push_cast
    linarith
  have heq : (fun x : ℝ => ∑ n ∈ Finset.range (⌊x₀⌋₊ + 2), smoothTerm χ n x)
      =ᶠ[𝓝 x₀] chebPsiSmooth χ := by
    filter_upwards [hU] with x hx
    rw [Set.mem_Iio] at hx
    push_cast at hx
    rw [chebPsiSmooth_eq_sum_smoothTerm]
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_range] at hn ⊢
      have hle : ⌊x⌋₊ ≤ ⌊x₀⌋₊ + 1 := by
        by_contra h
        have h' : ⌊x₀⌋₊ + 1 < ⌊x⌋₊ := Nat.lt_of_not_le h
        have hx0 : 0 ≤ x := by
          by_contra hxneg
          have hlt : x < 0 := not_le.mp hxneg
          have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have h1 : (⌊x₀⌋₊ + 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
          exact_mod_cast (by omega : ⌊x₀⌋₊ + 2 ≤ ⌊x⌋₊)
        have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        linarith
      omega
    · intro n hn hnmem
      simp only [Finset.mem_range] at hn
      have hge : ⌊x⌋₊ + 1 ≤ n := by
        by_contra h
        exact hnmem (Finset.mem_range.mpr (Nat.lt_of_not_le h))
      show smoothTerm χ n x = 0
      unfold smoothTerm
      rw [ite_eq_right]
      intro hle2
      have hle3 : n ≤ ⌊x⌋₊ := Nat.le_floor hle2
      omega
  exact hsum.continuousAt.congr heq

end ExplicitFormulaCore
