import ExplicitFormulaCore.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Explicit-formula core — Chebyshev bounds (P2)

Burner 3CORE (Dec 8, 2026). Status: **proved pieces, sorry-free**.

The crude Chebyshev bound `‖ψ(x, χ)‖ ≤ x log x` (and the same for the
smoothed sum) is the input to the Mellin-convergence piece (P2) of the
Perron decomposition: it is what makes the Dirichlet series of
`-L'/L` converge absolutely at `Re s = 2`. The only ingredients are
`‖χ(n)‖ ≤ 1` (`DirichletCharacter.norm_le_one`) and `Λ(n) ≤ log n`
(`ArithmeticFunction.vonMangoldt_le_log`).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Pointwise bound on one summand of `ψ(x, χ)`: `‖χ(n) Λ(n)‖ ≤ log n`. -/
theorem norm_chi_mul_vonMangoldt_le_log (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log n := by
  have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ =
      (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_mul, hnorm]
  have h1 : ‖(χ n : ℂ)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod N)
  have h2 : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
    ArithmeticFunction.vonMangoldt_nonneg
  have h3 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log
  calc ‖(χ n : ℂ)‖ * (ArithmeticFunction.vonMangoldt n : ℝ)
      ≤ 1 * Real.log n := mul_le_mul h1 h3 h2 zero_le_one
    _ = Real.log n := one_mul _

omit [NeZero N] in
/-- (P2) Chebyshev bound: `‖ψ(x, χ)‖ ≤ x log x` for `x ≥ 1`. -/
theorem chebPsi_norm_le (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x) :
    ‖chebPsi χ x‖ ≤ x * Real.log x := by
  unfold chebPsi
  have hx0 : 0 ≤ x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n := by
        calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n :=
              Finset.sum_le_sum (fun n _ => norm_chi_mul_vonMangoldt_le_log χ n)
    _ ≤ (Finset.Icc 1 ⌊x⌋₊).card • Real.log x := by
        apply Finset.sum_le_card_nsmul
        intro n hn
        rw [Finset.mem_Icc] at hn
        apply Real.log_le_log (by exact_mod_cast hn.1)
        calc (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn.2
          _ ≤ x := hfloor
    _ = (⌊x⌋₊ : ℝ) * Real.log x := by
        rw [Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hfloor hlogx

/-- The smoothing weight satisfies `‖1 - n/x‖ ≤ 1` for `1 ≤ n ≤ x`. -/
theorem norm_one_sub_div_le_one {n : ℕ} {x : ℝ} (hx : 1 ≤ x) (hn : n ≤ ⌊x⌋₊) :
    ‖(1 : ℂ) - (n : ℂ) / (x : ℂ)‖ ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ) / x ≤ 1 := by
    rw [div_le_one hx0]
    calc (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
      _ ≤ x := Nat.floor_le hx0.le
  have hnn : 0 ≤ (n : ℝ) / x := by positivity
  have hcast : (1 : ℂ) - (n : ℂ) / (x : ℂ) = ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

omit [NeZero N] in
/-- (P2-smooth) The smoothed sum satisfies the same Chebyshev bound. -/
theorem chebPsiSmooth_norm_le (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x) :
    ‖chebPsiSmooth χ x‖ ≤ x * Real.log x := by
  unfold chebPsiSmooth
  have hx0 : 0 ≤ x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n := by
        calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - n / x)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n := by
              apply Finset.sum_le_sum
              intro n hn
              rw [Finset.mem_Icc] at hn
              rw [norm_mul]
              have h1 := norm_chi_mul_vonMangoldt_le_log χ n
              have h2 := norm_one_sub_div_le_one hx hn.2
              have h3 : (0 : ℝ) ≤ ‖(1 : ℂ) - (n : ℂ) / (x : ℂ)‖ := norm_nonneg _
              calc ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ *
                    ‖(1 : ℂ) - (n : ℂ) / (x : ℂ)‖
                  ≤ Real.log n * 1 := mul_le_mul h1 h2 h3 (Real.log_nonneg (by
                    exact_mod_cast hn.1 : (1 : ℝ) ≤ (n : ℝ)))
                _ = Real.log n := mul_one _
    _ ≤ (Finset.Icc 1 ⌊x⌋₊).card • Real.log x := by
        apply Finset.sum_le_card_nsmul
        intro n hn
        rw [Finset.mem_Icc] at hn
        apply Real.log_le_log (by exact_mod_cast hn.1)
        calc (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn.2
          _ ≤ x := hfloor
    _ = (⌊x⌋₊ : ℝ) * Real.log x := by
        rw [Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hfloor hlogx

end ExplicitFormulaCore
