import ExplicitFormulaCore.Exp2Assembly
import ExplicitFormulaCore.Imprimitive
import ExplicitFormulaCore.SmoothedBound

/-!
# Explicit-formula core — imprimitive exponent-2 bound (3CORE-4, burner B2)

Burner 3CORE-4 (Dec 9, 2026). Status: **proved, sorry-free**.

The exponent-2 smoothed bound for an arbitrary non-principal character
`χ ≠ 1`, as a corollary of the merged primitive bound
(`smoothed_explicit_bound_exp2_of_primitive`, 3CORE-2) and B1's
finite-sum lemma (`chebPsiSmooth_sub_primitiveCharacter_norm_le`):
the imprimitive character `χ` of level `N` and its inducing primitive
character `χ₀` of level `q = χ.conductor` differ by at most
`ω(N) * log x`, and `q ≤ N` lets the primitive bound's `log (q * x)`
be replaced by `log (N * x)`. The correction `ω(N) * log x` is
absorbed into the same `√x * (log (N * x))²` shape: `ω(N) ≤
log N / log 2`, `log N ≤ log (N * x)`, `log x ≤ log (N * x)`, and
`1 ≤ √x` for `x ≥ 1`. The constant taken is `C₀ + 1 / log 2`.

No new analytic input: GRH enters only through the explicit
hypothesis `hGRH` of the primitive bound.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- (3CORE-4 B2) The exponent-2 smoothed bound for `χ ≠ 1` at any
level `N`: the imprimitive extension of the primitive bound, via
B1's finite-sum lemma. -/
theorem smoothed_explicit_bound_exp2_of_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
  -- (c) `χ ≠ 1` forces `N ≥ 2` (`N = 1` makes `χ = 1` by Subsingleton).
  have hN2 : 2 ≤ N := by
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact (NeZero.ne 0) rfl
    · exact hχ (Subsingleton.elim χ 1)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2nn : (0 : ℝ) ≤ 1 / Real.log 2 := div_nonneg zero_le_one hlog2pos.le
  -- (a) The inducing primitive character is non-principal: if
  -- `χ₀ = 1` then `χ = changeLevel 1 = 1`.
  have hχ₀ : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ), h]
    exact DirichletCharacter.changeLevel_one _
  -- (b) `χ₀` is primitive.
  have hprim : χ.primitiveCharacter.IsPrimitive :=
    DirichletCharacter.primitiveCharacter_isPrimitive χ
  -- (d) `NeZero` instance for the conductor, needed to apply the
  -- primitive bound at level `χ.conductor`.
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  -- (e) The merged primitive bound at `χ₀`.
  obtain ⟨C₀, hC₀, hC₀'⟩ :=
    smoothed_explicit_bound_exp2_of_primitive χ.primitiveCharacter hχ₀ hprim hGRH
  refine ⟨C₀ + 1 / Real.log 2, add_nonneg hC₀ hlog2nn, ?_⟩
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsqrt : (1 : ℝ) ≤ Real.sqrt x := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
    nlinarith [Real.sqrt_nonneg x, hsq]
  -- `q = χ.conductor ≤ N`.
  have hqN : χ.conductor ≤ N :=
    Nat.le_of_dvd (NeZero.pos N) (DirichletCharacter.conductor_dvd_level χ)
  have hqpos : (0 : ℝ) < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  have hq1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (DirichletCharacter.conductor_ne_zero χ)
  -- (g) `log (q * x) ≤ log (N * x)`.
  have hlogqx : Real.log ((χ.conductor : ℝ) * x) ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log (mul_pos hqpos hx0)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqN) hx0.le
  have hlogqx_nonneg : 0 ≤ Real.log ((χ.conductor : ℝ) * x) :=
    Real.log_nonneg (by
      calc (1 : ℝ) ≤ (χ.conductor : ℝ) * 1 := by simpa using hq1
        _ ≤ (χ.conductor : ℝ) * x := mul_le_mul_of_nonneg_left hx hqpos.le)
  have hlogNx_nonneg : 0 ≤ Real.log ((N : ℝ) * x) :=
    Real.log_nonneg (by
      calc (1 : ℝ) ≤ (N : ℝ) * 1 := by simpa using hN1r
        _ ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_left hx hNpos.le)
  have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log hNpos
    exact le_mul_of_one_le_right hNpos.le hx
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  have hlogx_le : Real.log x ≤ Real.log ((N : ℝ) * x) := by
    apply Real.log_le_log hx0
    exact le_mul_of_one_le_left hx0.le hN1r
  -- (f) Both main terms vanish (`χ ≠ 1` and `χ₀ ≠ 1`).
  rw [mainTermSmooth_eq_zero_of_ne_one χ hχ x, sub_zero]
  have htri : ‖chebPsiSmooth χ x‖ ≤
      ‖chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x‖ +
        ‖chebPsiSmooth χ.primitiveCharacter x‖ := by
    calc ‖chebPsiSmooth χ x‖
        = ‖(chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x) +
            chebPsiSmooth χ.primitiveCharacter x‖ := by rw [sub_add_cancel]
      _ ≤ ‖chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x‖ +
            ‖chebPsiSmooth χ.primitiveCharacter x‖ := norm_add_le _ _
  -- The primitive piece, with `log (q * x)` upgraded to `log (N * x)`.
  have hprim' : ‖chebPsiSmooth χ.primitiveCharacter x‖ ≤
      C₀ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
    have h := hC₀' x hx
    rw [mainTermSmooth_eq_zero_of_ne_one χ.primitiveCharacter hχ₀ x, sub_zero] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀ (Real.sqrt_nonneg x))
    exact pow_le_pow_left₀ hlogqx_nonneg hlogqx 2
  -- (h) The B1 correction fits in the same shape.
  have hcorr : ‖chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x‖ ≤
      (1 / Real.log 2) * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
    have h1 := chebPsiSmooth_sub_primitiveCharacter_norm_le χ hx
    have h2 := primeFactors_card_le_log_div N hN2
    have h3 : (N.primeFactors.card : ℝ) * Real.log x ≤
        (1 / Real.log 2) * (Real.log ((N : ℝ) * x)) ^ 2 := by
      calc (N.primeFactors.card : ℝ) * Real.log x
          ≤ (Real.log (N : ℝ) / Real.log 2) * Real.log x :=
            mul_le_mul_of_nonneg_right h2 hlogx
        _ = (1 / Real.log 2) * (Real.log (N : ℝ) * Real.log x) := by ring
        _ ≤ (1 / Real.log 2) *
              (Real.log ((N : ℝ) * x) * Real.log ((N : ℝ) * x)) := by
            apply mul_le_mul_of_nonneg_left _ hlog2nn
            exact mul_le_mul hlogN hlogx_le hlogx hlogNx_nonneg
        _ = (1 / Real.log 2) * (Real.log ((N : ℝ) * x)) ^ 2 := by ring
    have h4 : (1 / Real.log 2) * (Real.log ((N : ℝ) * x)) ^ 2 ≤
        (1 / Real.log 2) * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
      have hle : (Real.log ((N : ℝ) * x)) ^ 2 ≤
          Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hsqrt
      calc (1 / Real.log 2) * (Real.log ((N : ℝ) * x)) ^ 2
          ≤ (1 / Real.log 2) * (Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2) :=
            mul_le_mul_of_nonneg_left hle hlog2nn
        _ = (1 / Real.log 2) * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by ring
    exact le_trans (le_trans h1 h3) h4
  calc ‖chebPsiSmooth χ x‖
      ≤ (1 / Real.log 2) * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 +
          C₀ * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
        le_trans htri (add_le_add hcorr hprim')
    _ = (C₀ + 1 / Real.log 2) * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by ring

/-- Spec-closure record: this closes `Spec.smoothed_explicit_bound`
for primitive `χ ≠ 1` (the `hχ`/`hGRH` hypotheses are the ones Spec's
statement carries; the proof itself only needs `χ ≠ 1` and the
`GRHZerosOnLine` hypothesis). The `χ = 1` case of
`Spec.smoothed_explicit_bound` is the separate ζ case and is NOT
covered here. -/
theorem smoothed_explicit_bound_of_primitive_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 :=
  smoothed_explicit_bound_exp2_of_ne_one χ hχ1 hGRH2

#print axioms smoothed_explicit_bound_exp2_of_ne_one
#print axioms smoothed_explicit_bound_of_primitive_ne_one

end ExplicitFormulaCore
