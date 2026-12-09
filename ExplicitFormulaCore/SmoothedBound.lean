import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.ExplicitFormula
import ExplicitFormulaCore.LogDeriv
import ExplicitFormulaCore.Spec

/-!
# Smoothed explicit bound, χ ≠ 1, exponent 3 — unconditional (under GRH)

Burner 3CORE-2 (Dec 9, 2026). Status: **the exponent-3 theorem is PROVED
here**; the exponent-2 Spec target is NOT closed, and the two gaps that
stand between this file and `Spec.smoothed_explicit_bound` are stated
exactly as Lean `Prop` defs below, with proved combination theorems
showing each gap decomposition is sufficient.

What is proved (all exit 0, standard axioms only):

* `mainTermSmooth_eq_zero_of_ne_one` — for `χ ≠ 1`,
  `mainTermSmooth χ x = 0` (the `if χ = 1` in `Spec.mainTermSmooth`
  takes its `else` branch). So for `χ ≠ 1` the Spec LHS
  `‖chebPsiSmooth χ x - mainTermSmooth χ x‖` is just
  `‖chebPsiSmooth χ x‖`.
* `smoothed_explicit_bound_exp3_of_ne_one` — the unconditional
  (under the two GRH hypotheses) exponent-3 bound: apply the proved
  off-line bound `logDeriv_offLine_of_circle_bound` (B) to the
  conditional assembly `smoothed_explicit_bound_of_logDeriv_bound_offLine`.
  The hypothesis shapes match character-for-character: (B) delivers
  `∃ C₀ ≥ 0, ∀ ε ∈ (0,1], ∀ s, 1/2+ε ≤ Re s ≤ 2 →
  ‖(L'/L)(s)‖ ≤ (C₀/ε)·(log (N(|t|+2)))²`, which is exactly the
  assembly's `hL`.
* `smoothed_explicit_bound_exp3_specShape_of_ne_one` — the same bound
  in `Spec` shape (with `mainTermSmooth` subtracted).

What is NOT proved (stated exactly, not weakened):

* Exponent 2 for `χ ≠ 1`: the assembly loses one `log` because it
  takes `ε = 1/log x` in the contour shift, so the `C₀/ε` off-line
  constant costs a factor `log x`. The residue-sum route to `²`
  needs two missing pieces, stated as `smoothedExplicitResidueGap`
  (the smoothed explicit formula with the multiplicity-weighted zero
  sum and an `O(1)` archimedean/trivial-zero error) and
  `zeroSumMultiplicityBoundGap` (the multiplicity-weighted zero-sum
  bound `≪ √x·(log Nx)²`). The proved combination theorem
  `smoothed_explicit_bound_exp2_of_gaps` shows these two together
  imply the Spec exponent-2 statement for `χ ≠ 1`. Note the
  multiplicity subtlety: the proved (Z) bound `zeroSum_tsum_bound_aux`
  sums each distinct zero once, but the residue theorem weights each
  zero by its multiplicity `LZeroMultiplicity χ ρ` (the divisor of
  `LFunction χ`); the multiplicity-weighted version is the missing
  lemma, needing a bound `m_ρ ≪ log (q(|γ|+2))` via Jensen/local
  zero counting plus the dyadic summation of `ZeroSum.lean`.
* The `χ = 1` case: `mainTermSmooth 1 x = x/2` (proved here as
  `mainTermSmooth_eq_of_one`), and the pole at `s = 1` must be
  subtracted before any off-line bound can hold — the `χ ≠ 1`
  convexity bound (B2) is FALSE for `χ = 1`, and
  `logDeriv_offLine_of_circle_bound` requires `χ ≠ 1`. The missing
  pieces are `zetaLogDerivOffLineBound` (the pole-subtracted
  off-line bound for `ζ`) and `zetaSmoothedAssemblyGap` (the
  `ζ` contour-shift assembly picking up the residue `x/2`);
  `smoothed_explicit_bound_one_of_zeta_gaps` combines them into the
  `χ = 1` Spec-shaped statement at level 1. This is Bach-part-(3)
  territory; the sharp form is `Spec.bach_lemma1_part3`
  (`‖ψ_smooth(1,x) - x/2‖ ≤ √x/20 + 3`).

Note on imports: this file imports `Spec.lean` — the one exception to
the "lanes never import Spec" convention, because this file's entire
purpose is the wiring between the proved core and the Spec
statements. `Spec.lean` itself does not import `ExplicitFormula` or
`LogDeriv`, so there is no cycle.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- (1) Main-term check: for `χ ≠ 1` the main term vanishes, so the
Spec LHS is just `‖chebPsiSmooth χ x‖`. -/
theorem mainTermSmooth_eq_zero_of_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (x : ℝ) : mainTermSmooth χ x = 0 := by
  simp [mainTermSmooth, hχ]

omit [NeZero N] in
/-- (1) Main-term check, principal character: the pole at `s = 1`
contributes `x/2`. -/
theorem mainTermSmooth_eq_of_one (x : ℝ) :
    mainTermSmooth (1 : DirichletCharacter ℂ N) x = (x : ℂ) / 2 := by
  simp [mainTermSmooth]

/-- (2) The unconditional (under GRH) exponent-3 smoothed bound for
`χ ≠ 1`: (B) fed into the conditional assembly. -/
theorem smoothed_explicit_bound_exp3_of_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 3 := by
  obtain ⟨C₀, hC₀, hL⟩ := logDeriv_offLine_of_circle_bound hχ hGRH2
  exact smoothed_explicit_bound_of_logDeriv_bound_offLine χ hχ hGRH hC₀ hL

/-- (2) Same bound in `Spec` shape, with the main term subtracted
(which is `0` for `χ ≠ 1`). -/
theorem smoothed_explicit_bound_exp3_specShape_of_ne_one
    (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := smoothed_explicit_bound_exp3_of_ne_one χ hχ hGRH hGRH2
  refine ⟨C, hC0, fun x hx => ?_⟩
  rw [mainTermSmooth_eq_zero_of_ne_one χ hχ x, sub_zero]
  exact hC x hx

/-- Multiplicity of `ρ` as a zero of `L(s, χ)`: the divisor of
`LFunction χ` at `ρ` (the order of vanishing; `0` off the zero set).
The residue theorem weights each zero by this multiplicity, while
the proved (Z) bound `zeroSum_tsum_bound_aux` sums each distinct
zero once — the gap between the two is the multiplicity lemma. -/
noncomputable def LZeroMultiplicity (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℤ :=
  MeromorphicOn.divisor (DirichletCharacter.LFunction χ) Set.univ ρ

/-- The multiplicity-weighted zero-sum summand for the smoothed
explicit formula. -/
noncomputable def zeroSumMultTerm (χ : DirichletCharacter ℂ N) (x : ℝ)
    (ρ : LZeros χ) : ℂ :=
  (LZeroMultiplicity χ ρ.1 : ℂ) * (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))

/-- (3) Exponent-2 gap, part 1 (residue route): the smoothed explicit
formula as an identity — the smoothed sum is minus the
multiplicity-weighted zero sum, up to a bounded error absorbing the
archimedean terms (`(L'/L)(0)`, the `s = 0` pole of the kernel
`x^s/(s(s+1))`) and the trivial zeros. This is the smoothed analogue
of `Spec.explicitFormula_truncated`, with the zero sum left
untruncated and multiplicity-weighted. -/
def smoothedExplicitResidueGap (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) ∧
    ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ ≤ C

/-- (3) Exponent-2 gap, part 2 (residue route): the
multiplicity-weighted zero sum is `≪ √x·(log Nx)²`. Under GRH every
zero has `|x^ρ| = √x`, so this is a bound on
`∑_ρ m_ρ / |ρ(ρ+1)|`; the missing input is the multiplicity bound
`m_ρ ≪ log (N(|γ|+2))` plus dyadic summation as in `ZeroSum.lean`.
The proved (Z) bound is the multiplicity-1 special case. -/
def zeroSumMultiplicityBoundGap (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros χ => zeroSumMultTerm χ x ρ) ∧
    ‖∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ ≤
      C * Real.sqrt x * (Real.log (N * x)) ^ 2

/-- (3) The two residue-route gaps together imply the Spec exponent-2
statement for `χ ≠ 1` (the `O(1)` error is absorbed since
`√x·(log Nx)² ≥ (log 2)²` for `x ≥ 1`, `N ≥ 2`). So the `²` gap is
exactly `smoothedExplicitResidueGap` + `zeroSumMultiplicityBoundGap`. -/
theorem smoothed_explicit_bound_exp2_of_gaps (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1)
    (hRes : smoothedExplicitResidueGap χ)
    (hSum : zeroSumMultiplicityBoundGap χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 2 := by
  obtain ⟨C₁, hC₁, hR⟩ := hRes
  obtain ⟨C₂, hC₂, hS⟩ := hSum
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : (Real.log 2 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlog2pos)
  refine ⟨C₂ + C₁ / (Real.log 2) ^ 2,
    add_nonneg hC₂ (div_nonneg hC₁ (by positivity)), fun x hx => ?_⟩
  have hlogNx : Real.log 2 ≤ Real.log ((N : ℝ) * x) := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) * x := by
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ (N : ℝ) * x := mul_le_mul (by exact_mod_cast hN2) hx
            (by norm_num) (by linarith)
    exact Real.log_le_log (by norm_num) h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hsmall : (Real.log 2) ^ 2 ≤
      Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
    calc (Real.log 2) ^ 2 = 1 * (Real.log 2) ^ 2 := by ring
      _ ≤ Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
          mul_le_mul hsqrt (pow_le_pow_left₀ hlog2pos.le hlogNx 2)
            (by positivity) (by positivity)
  obtain ⟨_, hRx⟩ := hR x hx
  obtain ⟨_, hSx⟩ := hS x hx
  rw [mainTermSmooth_eq_zero_of_ne_one χ hχ x, sub_zero]
  calc ‖chebPsiSmooth χ x‖
      = ‖(chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ)
          - ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖chebPsiSmooth χ x + ∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖
          + ‖∑' ρ : LZeros χ, zeroSumMultTerm χ x ρ‖ := norm_sub_le _ _
    _ ≤ C₁ + C₂ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
        add_le_add hRx hSx
    _ ≤ (C₁ / (Real.log 2) ^ 2) * (Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2)
          + C₂ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
        apply add_le_add _ le_rfl
        calc C₁ = (C₁ / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 :=
              (div_mul_cancel₀ C₁ hlog2ne).symm
          _ ≤ (C₁ / (Real.log 2) ^ 2) *
              (Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsmall (div_nonneg hC₁ (by positivity))
    _ = (C₂ + C₁ / (Real.log 2) ^ 2) * Real.sqrt x *
          (Real.log ((N : ℝ) * x)) ^ 2 := by ring

/-- (4) `χ = 1` gap, part 1: the pole-subtracted off-line bound for
`ζ = L(s, 1)`. The plain off-line bound is FALSE for `χ = 1` (the
pole at `s = 1` makes `(ζ'/ζ)(s) ~ -1/(s-1)`), so the bound must be
stated for `(ζ'/ζ)(s) + 1/(s-1)`, the log-derivative with its polar
part removed. Stated at level 1, where `ζ` lives. -/
def zetaLogDerivOffLineBound : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ,
    1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s
        + 1 / (s - 1)‖
      ≤ (C₀ / ε) * (Real.log (|s.im| + 2)) ^ 2

/-- (4) `χ = 1` gap, part 2: the `ζ` contour-shift assembly — from the
pole-subtracted off-line bound, the smoothed sum is `x/2` up to
`O(√x·(log x)²)`. The `χ ≠ 1` assembly does not apply (it needs
`χ ≠ 1` throughout, and the `s = 1` pole contributes the residue
`x/2` when the contour is shifted). The sharp form of this statement
is `Spec.bach_lemma1_part3` (`‖ψ_smooth(1,x) - x/2‖ ≤ √x/20 + 3`). -/
def zetaSmoothedAssemblyGap : Prop :=
  zetaLogDerivOffLineBound →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖ ≤
        C * Real.sqrt x * (Real.log x) ^ 2

/-- (4) The two `χ = 1` gaps together give the `χ = 1` instance of
the Spec exponent-2 statement at level 1 (where the principal
character is primitive). -/
theorem smoothed_explicit_bound_one_of_zeta_gaps
    (hB : zetaLogDerivOffLineBound) (hA : zetaSmoothedAssemblyGap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x
          - mainTermSmooth (1 : DirichletCharacter ℂ 1) x‖ ≤
        C * Real.sqrt x * (Real.log ((1 : ℕ) * x)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hA hB
  refine ⟨C, hC0, fun x hx => ?_⟩
  rw [mainTermSmooth_eq_of_one x]
  simpa using hC x hx

end ExplicitFormulaCore

#print axioms ExplicitFormulaCore.mainTermSmooth_eq_zero_of_ne_one
#print axioms ExplicitFormulaCore.mainTermSmooth_eq_of_one
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_exp3_of_ne_one
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_exp3_specShape_of_ne_one
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_exp2_of_gaps
#print axioms ExplicitFormulaCore.smoothed_explicit_bound_one_of_zeta_gaps
