import ExplicitFormulaCore.TrivialZeros

/-!
# Explicit-formula core — Stage F2/F3: local factorizations + pole data (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 continuation. Status: see `research/E-TRACE-RECT.md` (Stage F section).

Target: `perronPoleData_of_primitive` — `perronPoleData χ x M T` for
primitive `χ ≠ 1`. F1 (trivial-zero classification, simple orders) and
the F2 bridge at nontrivial zeros are proved in `TrivialZeros.lean`.
This file proves the F2 per-pole factorizations
(`∃ h, DifferentiableAt ℂ h ρ ∧ (f - pp ρ) =ᶠ[𝓝[≠] ρ] h`) and the F3
assembly.

What is proved here (chunk 1): the analytic-slope helper, the analytic
form of the corrected log-derivative, and the unified simple-pole
factorization (nontrivial zeros + trivial zeros, `ρ ≠ 0, -1`).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## F2 helpers: the analytic slope and the corrected log-derivative -/

/-- The kernel `K(z) = x^z / (z (z+1))` of the Perron integrand. -/
noncomputable def perronKernel (x : ℝ) (z : ℂ) : ℂ := (x : ℂ) ^ z / (z * (z + 1))

/-- The slope of an analytic function is analytic: `dslope F ρ` is
analytic at `ρ` (via `has_fpower_series_dslope_fslope`), and off `ρ`
it is `(F z - F ρ) / (z - ρ)`. -/
theorem analyticAt_dslope {F : ℂ → ℂ} {ρ : ℂ} (hF : AnalyticAt ℂ F ρ) :
    AnalyticAt ℂ (dslope F ρ) ρ := by
  obtain ⟨p, hp⟩ := hF
  exact ⟨p.fslope, HasFPowerSeriesAt.has_fpower_series_dslope_fslope hp⟩

/-- Off `ρ`, `dslope F ρ z = (F z - F ρ) / (z - ρ)`. -/
theorem dslope_eq_div {F : ℂ → ℂ} {ρ z : ℂ} (hz : z ≠ ρ) :
    dslope F ρ z = (F z - F ρ) / (z - ρ) := by
  rw [dslope_of_ne _ hz]
  simp only [slope, smul_eq_mul, vsub_eq_sub]
  rw [inv_mul_eq_div]

/-- The corrected log-derivative in analytic form: if `f` is analytic
at `ρ` with a zero of order `m ≥ 1`, then `(deriv f / f) - m/(·-ρ)`
agrees off `ρ` with an analytic function. (Stage D's
`logDeriv_corrected_differentiableAt` gives only `DifferentiableAt`;
here we keep the `deriv g / g` form, which is analytic since `g` is
analytic and nonzero at `ρ`.) -/
theorem logDeriv_corrected_analyticAt {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m)
    (hf : AnalyticAt ℂ f ρ) (hord : analyticOrderAt f ρ = (m : ℕ∞)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
      (fun z => deriv f z / f z - (m : ℂ) / (z - ρ)) =ᶠ[𝓝[≠] ρ] h := by
  obtain ⟨g, hgA, hg0, heq⟩ := logDeriv_sub_order_div_eventuallyEq hm hf hord
  exact ⟨fun z => deriv g z / g z, hgA.deriv.div hgA hg0, heq⟩

/-- The kernel is analytic wherever its denominator is nonzero. -/
theorem analyticAt_perronKernel {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ + 1 ≠ 0) :
    AnalyticAt ℂ (perronKernel x) ρ := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  unfold perronKernel
  exact ((differentiable_id.const_cpow (Or.inl hx0)).analyticAt _).div
    ((analyticAt_id.mul (analyticAt_id.add analyticAt_const)))
    (mul_ne_zero hρ0 hρ1)

/-- The Perron integrand factors through the kernel:
`f z = -(L'/L z) * K z`. -/
theorem perronIntegrand_eq_neg_mul_kernel (χ : DirichletCharacter ℂ N) (x : ℝ)
    (z : ℂ) :
    perronIntegrand χ x z
      = -(deriv (DirichletCharacter.LFunction χ) z
          / DirichletCharacter.LFunction χ z) * perronKernel x z := by
  unfold perronIntegrand perronKernel
  ring

/-! ## F2: the unified simple-pole factorization -/

/-- Unified simple-pole factorization: at a point `ρ ≠ 0, -1` where
`L` has a zero of order `m ≥ 1` (so `L'/L = m/(·-ρ) + h₁` with `h₁`
analytic at `ρ`), with the residue and double coefficient matching
`-m * K ρ` and `0`, the Perron integrand minus its principal part
agrees off `ρ` with a function differentiable at `ρ`. -/
theorem poleFactor_simple {χ : DirichletCharacter ℂ N} {x : ℝ} (hx : 1 ≤ x)
    (hχ : χ ≠ 1)
    (T : ℝ) {ρ : ℂ} {m : ℕ} (hm : 0 < m)
    (hord : analyticOrderAt (DirichletCharacter.LFunction χ) ρ = (m : ℕ∞))
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ -1)
    (hres : perronResidue χ x T ρ = -(m : ℂ) * perronKernel x ρ)
    (hD : perronDoubleCoeff χ x ρ = 0) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T ρ z)
        =ᶠ[𝓝[≠] ρ] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hρ1' : ρ + 1 ≠ 0 := by
    intro h
    apply hρ1
    linear_combination h
  have hLA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt _
  obtain ⟨h₁, h₁A, h₁eq⟩ :=
    logDeriv_corrected_analyticAt hm hLA hord
  have hKA : AnalyticAt ℂ (perronKernel x) ρ :=
    analyticAt_perronKernel hx0 hρ0 hρ1'
  have hSA : AnalyticAt ℂ (dslope (perronKernel x) ρ) ρ :=
    analyticAt_dslope hKA
  refine ⟨fun z => -(h₁ z * perronKernel x z) - (m : ℂ) * dslope (perronKernel x) ρ z,
    ((h₁A.mul hKA).differentiableAt.neg).sub
      ((differentiableAt_const _).mul hSA.differentiableAt), ?_⟩
  filter_upwards [h₁eq, self_mem_nhdsWithin] with z hz hzρ
  have hzρ' : z ≠ ρ := hzρ
  have hzne : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ'
  -- `L'/L z = h₁ z + m / (z - ρ)` off `ρ`.
  have hLL : deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z
      = h₁ z + (m : ℂ) / (z - ρ) := by
    rw [sub_eq_iff_eq_add] at hz
    exact hz
  rw [perronIntegrand_eq_neg_mul_kernel, hLL]
  unfold perronPrincipalPart
  rw [hres, hD, zpow_neg_one]
  simp only [zero_mul, add_zero]
  -- `K z = K ρ + (z - ρ) * dslope K ρ z` off `ρ`.
  have hK : perronKernel x z
      = perronKernel x ρ + (z - ρ) * dslope (perronKernel x) ρ z := by
    have h := dslope_eq_div (F := perronKernel x) (ρ := ρ) (z := z) hzρ'
    have h2 : perronKernel x z - perronKernel x ρ
        = dslope (perronKernel x) ρ z * (z - ρ) :=
      (div_eq_iff hzne).mp h.symm
    linear_combination h2
  rw [hK]
  field_simp
  ring

/-! ## F2: instantiations at the simple poles -/

/-- The per-pole factorization at a nontrivial zero `ρ₀` in the
rectangle: the order `m` comes from the F2 bridge, the residue from
E2 `perronResidue_at_nontrivialZero` (`-zeroSumMultTerm`). -/
theorem poleFactor_nontrivialZero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {ρ₀ : LZeros χ} (hρ₀ : ρ₀ ∈ zerosInRect χ T) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ₀.1 ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T ρ₀.1 z)
        =ᶠ[𝓝[≠] ρ₀.1] h := by
  obtain ⟨m, hmpos, hord, hmult⟩ :=
    analyticOrderAt_LFunction_nontrivialZero hχ ρ₀
  obtain ⟨-, hre0, -⟩ := ρ₀.2
  have hρ0 : ρ₀.1 ≠ 0 := by
    intro h
    have hre : ρ₀.1.re = 0 := by rw [h]; simp
    linarith
  have hρ1 : ρ₀.1 ≠ -1 := by
    intro h
    have hre : ρ₀.1.re = -1 := by rw [h]; simp
    linarith
  have hD : perronDoubleCoeff χ x ρ₀.1 = 0 := by
    unfold perronDoubleCoeff
    simp [hρ0, hρ1]
  have hres : perronResidue χ x T ρ₀.1
      = -(m : ℂ) * perronKernel x ρ₀.1 := by
    rw [perronResidue_at_nontrivialZero χ x T hρ₀]
    unfold zeroSumMultTerm perronKernel
    rw [hmult]
    push_cast
    ring
  exact poleFactor_simple hx hχ T hmpos hord hρ0 hρ1 hres hD

/-- The per-pole factorization at an even trivial zero `-2k`, `k ≥ 1`:
order `1` (F1d), residue the uniform trivial-zero formula. -/
theorem poleFactor_trivial_even {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Even)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-(2 * (k : ℤ)) : ℂ) ∧
      (fun z => perronIntegrand χ x z
          - perronPrincipalPart χ x T (-(2 * (k : ℤ)) : ℂ) z)
        =ᶠ[𝓝[≠] (-(2 * (k : ℤ)) : ℂ)] h := by
  have hρeq : (-(2 * (k : ℤ)) : ℂ) = -(((2 * k : ℕ)) : ℂ) := by
    push_cast
    ring
  have hρ0 : (-(2 * (k : ℤ)) : ℂ) ≠ 0 := by
    rw [hρeq, ne_eq, neg_eq_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hρ1 : (-(2 * (k : ℤ)) : ℂ) ≠ -1 := by
    rw [hρeq]
    intro h
    have h2 : (((2 * k : ℕ)) : ℂ) = 1 := by linear_combination -h
    rw [Nat.cast_eq_one] at h2
    omega
  have hD : perronDoubleCoeff χ x (-(2 * (k : ℤ)) : ℂ) = 0 := by
    unfold perronDoubleCoeff
    rw [if_neg (fun h => hρ0 h.1), if_neg (fun h => hρ1 h.1)]
  have hpar1 : χ (-1) = 1 := hpar
  have hmem : (-(2 * (k : ℤ)) : ℂ) ∈ perronTrivialPoles χ (2 * k) := by
    unfold perronTrivialPoles
    rw [ite_eq_left hpar1]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  have hres : perronResidue χ x T (-(2 * (k : ℤ)) : ℂ)
      = -((1 : ℕ) : ℂ) * perronKernel x (-(2 * (k : ℤ)) : ℂ) := by
    rw [perronResidue_of_mem_trivialPoles χ x T hmem]
    unfold perronKernel
    simp only [neg_div, Nat.cast_one, neg_one_mul]
  have hord := analyticOrderAt_LFunction_trivial_even hprim hχ1 hpar k
  rw [← hρeq] at hord
  exact poleFactor_simple hx hχ1 T (by norm_num : 0 < 1) hord hρ0 hρ1 hres hD

/-- The per-pole factorization at an odd trivial zero `-(2k+1)`, `k ≥ 1`. -/
theorem poleFactor_trivial_odd {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Odd)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-(2 * (k : ℤ) + 1) : ℂ) ∧
      (fun z => perronIntegrand χ x z
          - perronPrincipalPart χ x T (-(2 * (k : ℤ) + 1) : ℂ) z)
        =ᶠ[𝓝[≠] (-(2 * (k : ℤ) + 1) : ℂ)] h := by
  have hρeq : (-(2 * (k : ℤ) + 1) : ℂ) = -(((2 * k + 1 : ℕ)) : ℂ) := by
    push_cast
    ring
  have hρ0 : (-(2 * (k : ℤ) + 1) : ℂ) ≠ 0 := by
    rw [hρeq, ne_eq, neg_eq_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hρ1 : (-(2 * (k : ℤ) + 1) : ℂ) ≠ -1 := by
    rw [hρeq]
    intro h
    have h2 : (((2 * k + 1 : ℕ)) : ℂ) = 1 := by linear_combination -h
    rw [Nat.cast_eq_one] at h2
    omega
  have hD : perronDoubleCoeff χ x (-(2 * (k : ℤ) + 1) : ℂ) = 0 := by
    unfold perronDoubleCoeff
    rw [if_neg (fun h => hρ0 h.1), if_neg (fun h => hρ1 h.1)]
  have hmem : (-(2 * (k : ℤ) + 1) : ℂ) ∈ perronTrivialPoles χ (2 * k + 1) := by
    unfold perronTrivialPoles
    rw [ite_eq_right (by rw [hpar]; norm_num : χ (-1) ≠ 1)]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  have hres : perronResidue χ x T (-(2 * (k : ℤ) + 1) : ℂ)
      = -((1 : ℕ) : ℂ) * perronKernel x (-(2 * (k : ℤ) + 1) : ℂ) := by
    rw [perronResidue_of_mem_trivialPoles χ x T hmem]
    unfold perronKernel
    simp only [neg_div, Nat.cast_one, neg_one_mul]
  have hord := analyticOrderAt_LFunction_trivial_odd hprim hχ1 hpar k
  rw [← hρeq] at hord
  exact poleFactor_simple hx hχ1 T (by norm_num : 0 < 1) hord hρ0 hρ1 hres hD

/-! ## F2: the simple kernel poles at `s = 0` (odd `χ`) and `s = -1` (even `χ`) -/

/-- `L(0, χ) ≠ 0` for odd `χ` (primitive `χ ≠ 1`): `0` is not an odd
trivial zero. -/
theorem LFunction_ne_zero_zero_of_odd {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hpar : χ.Odd) :
    DirichletCharacter.LFunction χ 0 ≠ 0 := by
  apply LFunction_ne_zero_of_re_nonpos_of_not_trivial_odd hχ hprim hpar
    (by simp)
  intro n h
  have h2 : (((2 * n + 1 : ℕ)) : ℂ) = 0 := neg_eq_zero.mp h.symm
  rw [Nat.cast_eq_zero] at h2
  omega

/-- `L(-1, χ) ≠ 0` for even `χ`: `-1` is not an even trivial zero. -/
theorem LFunction_ne_zero_neg_one_of_even {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hpar : χ.Even) :
    DirichletCharacter.LFunction χ (-1) ≠ 0 := by
  apply LFunction_ne_zero_of_re_nonpos_of_not_trivial_even hχ hprim hpar
    (by simp)
  intro n h
  have h2 : (((2 * n : ℕ)) : ℂ) = 1 := (neg_inj.mp h).symm
  rw [Nat.cast_eq_one] at h2
  omega

/-- The log-derivative `L'/L` is analytic at a point where `L ≠ 0`. -/
theorem analyticAt_logDeriv {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ ≠ 0) :
    AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) ρ := by
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt _
  exact hA.deriv.div hA hL

/-- The per-pole factorization at `s = 0` for odd `χ`: `L` is nonzero
there, so the only pole is the kernel's; `f - pp 0 = -dslope (H·A) 0`
with `A(z) = x^z/(z+1)`. -/
theorem poleFactor_zero_of_odd {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Odd)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T 0 z)
        =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hL0 : DirichletCharacter.LFunction χ 0 ≠ 0 :=
    LFunction_ne_zero_zero_of_odd hχ1 hprim hpar
  have hHA : AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) 0 := analyticAt_logDeriv hχ1 hL0
  have hAA : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ z / (z + 1)) 0 := by
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id.add analyticAt_const
    · simp
  have hprodA : AnalyticAt ℂ (fun z => (deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / (z + 1))) 0 :=
    hHA.mul hAA
  have hne1 : χ (-1) ≠ 1 := by rw [hpar]; norm_num
  have hres : perronResidue χ x T 0
      = -(deriv (DirichletCharacter.LFunction χ) 0
        / DirichletCharacter.LFunction χ 0) := by
    unfold perronResidue
    rw [ite_eq_left rfl, ite_eq_right hne1]
  have hD : perronDoubleCoeff χ x 0 = 0 := by
    unfold perronDoubleCoeff
    rw [if_neg (fun h => hne1 h.2), if_neg (fun h => absurd h.1 (by norm_num))]
  have hA0 : (x : ℂ) ^ (0 : ℂ) / (0 + 1) = 1 := by simp
  refine ⟨fun z => -dslope (fun z => (deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / (z + 1))) 0 z,
    (analyticAt_dslope hprodA).differentiableAt.neg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  have hzne : z - 0 ≠ 0 := sub_ne_zero.mpr hz0
  rw [perronIntegrand_eq_neg_mul_kernel]
  unfold perronPrincipalPart
  rw [hres, hD, zpow_neg_one]
  simp only [zero_mul, add_zero, sub_zero]
  have hK : perronKernel x z = ((x : ℂ) ^ z / (z + 1)) / z := by
    unfold perronKernel
    field_simp
  -- `(H·A) z - (H·A) 0 = z * dslope (H·A) 0 z`.
  have hS2 : dslope (fun z => (deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / (z + 1))) 0 z
      = ((deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / (z + 1))
        - (deriv (DirichletCharacter.LFunction χ) 0
        / DirichletCharacter.LFunction χ 0) * ((x : ℂ) ^ (0 : ℂ) / (0 + 1))) / z := by
    rw [dslope_eq_div (F := fun z => (deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / (z + 1)))
        (ρ := (0 : ℂ)) (z := z) hz0]
    simp only [sub_zero]
  rw [hK, hS2, hA0, mul_one]
  field_simp
  ring

/-- The per-pole factorization at `s = -1` for even `χ`: `L` is nonzero
there, so the only pole is the kernel's; `f - pp (-1) = -dslope (H·B) (-1)`
with `B(z) = x^z/z`. -/
theorem poleFactor_neg_one_of_even {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Even)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-1) ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T (-1) z)
        =ᶠ[𝓝[≠] (-1 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hL1 : DirichletCharacter.LFunction χ (-1) ≠ 0 :=
    LFunction_ne_zero_neg_one_of_even hχ1 hprim hpar
  have hHA : AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) (-1) := analyticAt_logDeriv hχ1 hL1
  have hBA : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ z / z) (-1) := by
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id
    · norm_num
  have hprodA : AnalyticAt ℂ (fun z => (deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / z)) (-1) :=
    hHA.mul hBA
  have hpar1 : χ (-1) = 1 := hpar
  have hres : perronResidue χ x T (-1)
      = (deriv (DirichletCharacter.LFunction χ) (-1)
        / DirichletCharacter.LFunction χ (-1)) / (x : ℂ) := by
    unfold perronResidue
    rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 0), ite_eq_left rfl,
      ite_eq_left hpar1]
  have hD : perronDoubleCoeff χ x (-1) = 0 := by
    unfold perronDoubleCoeff
    rw [if_neg (fun h => absurd h.1 (by norm_num)),
      if_neg (fun h => h.2 hpar1)]
  -- `B(-1) = -x⁻¹`, so `-H(-1)·B(-1) = H(-1)/x = R`.
  have hB1 : (x : ℂ) ^ (-1 : ℂ) / (-1) = -((x : ℂ))⁻¹ := by
    rw [Complex.cpow_neg_one, div_neg, div_one]
  refine ⟨fun z => -dslope (fun z => (deriv (DirichletCharacter.LFunction χ) z
      / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / z)) (-1) z,
    (analyticAt_dslope hprodA).differentiableAt.neg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z ≠ -1 := hz
  have hzne : z - (-1) ≠ 0 := sub_ne_zero.mpr hz1
  rw [perronIntegrand_eq_neg_mul_kernel]
  unfold perronPrincipalPart
  rw [hres, hD, zpow_neg_one]
  simp only [zero_mul, add_zero]
  have hK : perronKernel x z = ((x : ℂ) ^ z / z) / (z + 1) := by
    unfold perronKernel
    field_simp
  have hS2 : dslope (fun z => (deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / z)) (-1) z
      = ((deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / z)
        - (deriv (DirichletCharacter.LFunction χ) (-1)
        / DirichletCharacter.LFunction χ (-1)) * ((x : ℂ) ^ (-1 : ℂ) / (-1)))
        / (z - (-1)) := by
    rw [dslope_eq_div (F := fun z => (deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z) * ((x : ℂ) ^ z / z))
        (ρ := (-1 : ℂ)) (z := z) hz1]
  rw [hK, hS2, hB1]
  by_cases hz0 : z = 0
  · subst hz0
    simp [perronKernel, hB1, dslope_eq_div]
    rw [div_eq_mul_inv]
  · have hu : z + 1 ≠ 0 := by simpa using hzne
    field_simp [hu, hz0]
    ring

/-! ## F2: the double pole at `s = 0` (even `χ`) -/

/-- The corrected log-derivative at `0` for even `χ` takes the value
`a₀ = logDerivConstTermZero χ` at `0`: the regularized function
`s ↦ s·(L'/L)(s)` (with value `1` at `0`) agrees near `0` with
`s ↦ 1 + s·h₁(s)`, whose derivative at `0` is `h₁(0)`. -/
theorem correctedLogDeriv_zero_of_even {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Even) :
    ∃ h₁ : ℂ → ℂ, AnalyticAt ℂ h₁ 0 ∧ h₁ 0 = logDerivConstTermZero χ ∧
      (fun z => deriv (DirichletCharacter.LFunction χ) z
          / DirichletCharacter.LFunction χ z - (1 : ℂ) / (z - 0))
        =ᶠ[𝓝[≠] (0 : ℂ)] h₁ := by
  have hord0 : analyticOrderAt (DirichletCharacter.LFunction χ) (0 : ℂ)
      = ((1 : ℕ) : ℕ∞) := by
    simpa using analyticOrderAt_LFunction_trivial_even hprim hχ1 hpar 0
  have hLA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (0 : ℂ) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  obtain ⟨h₁, h₁A, h₁eq⟩ :=
    logDeriv_corrected_analyticAt (m := 1) (by norm_num) hLA hord0
  simp only [Nat.cast_one] at h₁eq
  refine ⟨h₁, h₁A, ?_, h₁eq⟩
  -- The regularized function agrees with `1 + s·h₁ s` near `0`.
  have heqN : (fun s : ℂ => if s = 0 then (1 : ℂ)
        else s * (deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s))
      =ᶠ[𝓝 (0 : ℂ)] (fun s => 1 + s * h₁ s) := by
    have hball := eventually_nhdsWithin_iff.mp h₁eq
    obtain ⟨ε, hε, hball2⟩ := Metric.eventually_nhds_iff_ball.mp hball
    refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · have h1 := hball2 z hz hz0
      have hzsub : z - 0 = z := sub_zero z
      show (if z = 0 then (1 : ℂ) else z * (deriv (DirichletCharacter.LFunction χ) z
          / DirichletCharacter.LFunction χ z)) = 1 + z * h₁ z
      rw [if_neg hz0]
      have hLL : deriv (DirichletCharacter.LFunction χ) z
            / DirichletCharacter.LFunction χ z = h₁ z + (1 : ℂ) / (z - 0) := by
        rw [sub_eq_iff_eq_add] at h1
        exact h1
      rw [hLL, hzsub]
      field_simp
      ring
  have hd : deriv (fun s : ℂ => 1 + s * h₁ s) 0 = h₁ 0 := by
    have hm : HasDerivAt (fun s : ℂ => s * h₁ s) (1 * h₁ 0 + 0 * deriv h₁ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul h₁A.differentiableAt.hasDerivAt
    have hm2 : HasDerivAt (fun s : ℂ => s * h₁ s) (h₁ 0) 0 := by
      convert hm using 1
      simp
    have h := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hm2).deriv
    have e : (fun _ : ℂ => (1 : ℂ)) + (fun s => s * h₁ s)
        = (fun s : ℂ => 1 + s * h₁ s) := funext fun s => rfl
    rw [e, zero_add] at h
    exact h
  unfold logDerivConstTermZero
  rw [heqN.deriv_eq, hd]

/-- The derivative of `A(z) = x^z/(z+1)` at `0` is `log x - 1`. -/
theorem deriv_kernelA_zero {x : ℝ} (hx : 1 ≤ x) :
    deriv (fun z : ℂ => (x : ℂ) ^ z / (z + 1)) 0 = (Real.log x : ℂ) - 1 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z)
      ((x : ℂ) ^ (0 : ℂ) * Complex.log (x : ℂ) * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl hxC)
  have hdiv : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z / (z + 1))
      ((((x : ℂ) ^ (0 : ℂ) * Complex.log (x : ℂ) * 1) * (0 + 1)
        - (x : ℂ) ^ (0 : ℂ) * 1) / (0 + 1) ^ 2) 0 :=
    hpow.div ((hasDerivAt_id (0 : ℂ)).add_const 1) (by simp)
  rw [hdiv.deriv]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log (le_of_lt hx0)).symm
  rw [Complex.cpow_zero, hlog]
  norm_num

/-- The per-pole factorization at the double pole `s = 0` for even `χ`:
with `A(z) = x^z/(z+1)` and `N(z) = dslope A 0 z + h₁ z·A z + R`,
`N(0) = 0` (since `A'(0) = log x - 1` and `h₁(0) = a₀`), and
`f - pp 0 = -dslope N 0`. -/
theorem poleFactor_zero_of_even {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Even)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T 0 z)
        =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  obtain ⟨h₁, h₁A, h₁0eq, h₁eq⟩ :=
    correctedLogDeriv_zero_of_even hprim hχ1 hpar
  have hpar1 : χ (-1) = 1 := hpar
  have hres : perronResidue χ x T 0
      = -((Real.log x : ℂ) - 1 + logDerivConstTermZero χ) := by
    unfold perronResidue
    rw [ite_eq_left rfl, ite_eq_left hpar1]
  have hD : perronDoubleCoeff χ x 0 = -1 := by
    unfold perronDoubleCoeff
    rw [if_pos ⟨rfl, hpar1⟩]
  set A : ℂ → ℂ := fun z : ℂ => (x : ℂ) ^ z / (z + 1) with hAdef
  have hAA : AnalyticAt ℂ A 0 := by
    rw [hAdef]
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id.add analyticAt_const
    · simp
  have hA0 : A 0 = 1 := by simp [hAdef]
  have hderivA : deriv A 0 = (Real.log x : ℂ) - 1 := deriv_kernelA_zero hx
  set N : ℂ → ℂ := fun z : ℂ => dslope A 0 z + h₁ z * A z
      + perronResidue χ x T 0 with hNdef
  have hNA : AnalyticAt ℂ N 0 := by
    rw [hNdef]
    exact ((analyticAt_dslope hAA).add (h₁A.mul hAA)).add analyticAt_const
  have hN0 : N 0 = 0 := by
    show dslope A 0 0 + h₁ 0 * A 0 + perronResidue χ x T 0 = 0
    rw [dslope_same, hderivA, h₁0eq, hA0, hres]
    ring
  refine ⟨fun z => -dslope N 0 z, (analyticAt_dslope hNA).differentiableAt.neg, ?_⟩
  filter_upwards [h₁eq, self_mem_nhdsWithin] with z hz hzρ
  have hz0 : z ≠ 0 := hzρ
  have hzne : z - 0 ≠ 0 := sub_ne_zero.mpr hz0
  have hLL : deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z
      = h₁ z + (1 : ℂ) / (z - 0) := by
    rw [sub_eq_iff_eq_add] at hz
    exact hz
  have hK : perronKernel x z = A z / z := by
    rw [hAdef]
    unfold perronKernel
    field_simp
  have hdsA : dslope A 0 z = (A z - 1) / z := by
    rw [dslope_eq_div hz0, hA0]
    simp only [sub_zero]
  have hdsN : dslope N 0 z = N z / z := by
    rw [dslope_eq_div hz0, hN0]
    simp only [sub_zero]
  have h2 : (z - (0 : ℂ)) ^ (-2 : ℤ) = (z ^ 2)⁻¹ := by
    rw [sub_zero, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg,
      zpow_natCast]
  rw [perronIntegrand_eq_neg_mul_kernel, hLL, hK]
  unfold perronPrincipalPart
  rw [hres, hD, zpow_neg_one, h2, hdsN, hNdef]
  simp only []
  rw [hdsA, hres]
  simp only [sub_zero]
  field_simp
  ring

/-! ## F2: the double pole at `s = -1` (odd `χ`) -/

/-- The corrected log-derivative at `-1` for odd `χ` takes the value
`b₀ = logDerivConstTermMinusOne χ` at `-1`. -/
theorem correctedLogDeriv_neg_one_of_odd {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Odd) :
    ∃ h₁ : ℂ → ℂ, AnalyticAt ℂ h₁ (-1) ∧
      h₁ (-1) = logDerivConstTermMinusOne χ ∧
      (fun z => deriv (DirichletCharacter.LFunction χ) z
          / DirichletCharacter.LFunction χ z - (1 : ℂ) / (z - (-1)))
        =ᶠ[𝓝[≠] (-1 : ℂ)] h₁ := by
  have hord1 : analyticOrderAt (DirichletCharacter.LFunction χ) (-1 : ℂ)
      = ((1 : ℕ) : ℕ∞) := by
    simpa using analyticOrderAt_LFunction_trivial_odd hprim hχ1 hpar 0
  have hLA : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (-1 : ℂ) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  obtain ⟨h₁, h₁A, h₁eq⟩ :=
    logDeriv_corrected_analyticAt (m := 1) (by norm_num) hLA hord1
  simp only [Nat.cast_one] at h₁eq
  refine ⟨h₁, h₁A, ?_, h₁eq⟩
  have heqN : (fun s : ℂ => if s = -1 then (1 : ℂ)
        else (s + 1) * (deriv (DirichletCharacter.LFunction χ) s
          / DirichletCharacter.LFunction χ s))
      =ᶠ[𝓝 (-1 : ℂ)] (fun s => 1 + (s + 1) * h₁ s) := by
    have hball := eventually_nhdsWithin_iff.mp h₁eq
    obtain ⟨ε, hε, hball2⟩ := Metric.eventually_nhds_iff_ball.mp hball
    refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun z hz => ?_⟩
    by_cases hz1 : z = -1
    · subst hz1
      simp
    · have h1 := hball2 z hz hz1
      have hz1' : z + 1 ≠ 0 := by
        intro h
        apply hz1
        linear_combination h
      show (if z = -1 then (1 : ℂ) else (z + 1)
          * (deriv (DirichletCharacter.LFunction χ) z
            / DirichletCharacter.LFunction χ z)) = 1 + (z + 1) * h₁ z
      rw [if_neg hz1]
      have hLL : deriv (DirichletCharacter.LFunction χ) z
            / DirichletCharacter.LFunction χ z
          = h₁ z + (1 : ℂ) / (z - (-1)) := by
        rw [sub_eq_iff_eq_add] at h1
        exact h1
      rw [hLL]
      have hsub : z - (-1) = z + 1 := by ring
      rw [hsub]
      field_simp
      ring
  have hd : deriv (fun s : ℂ => 1 + (s + 1) * h₁ s) (-1) = h₁ (-1) := by
    have hm : HasDerivAt (fun s : ℂ => (s + 1) * h₁ s)
        (1 * h₁ (-1) + (-1 + 1) * deriv h₁ (-1)) (-1) :=
      ((hasDerivAt_id (-1 : ℂ)).add_const 1).mul h₁A.differentiableAt.hasDerivAt
    have hm2 : HasDerivAt (fun s : ℂ => (s + 1) * h₁ s) (h₁ (-1)) (-1) := by
      convert hm using 1
      simp
    have h := ((hasDerivAt_const (-1 : ℂ) (1 : ℂ)).add hm2).deriv
    have e : (fun _ : ℂ => (1 : ℂ)) + (fun s => (s + 1) * h₁ s)
        = (fun s : ℂ => 1 + (s + 1) * h₁ s) := funext fun s => rfl
    rw [e, zero_add] at h
    exact h
  unfold logDerivConstTermMinusOne
  rw [heqN.deriv_eq, hd]

/-- The derivative of `B(z) = x^z/z` at `-1` is `-x⁻¹·(log x + 1)`. -/
theorem deriv_kernelB_neg_one {x : ℝ} (hx : 1 ≤ x) :
    deriv (fun z : ℂ => (x : ℂ) ^ z / z) (-1)
      = -((x : ℂ))⁻¹ * ((Real.log x : ℂ) + 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z)
      ((x : ℂ) ^ (-1 : ℂ) * Complex.log (x : ℂ) * 1) (-1) :=
    (hasDerivAt_id (-1 : ℂ)).const_cpow (Or.inl hxC)
  have hdiv : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z / z)
      ((((x : ℂ) ^ (-1 : ℂ) * Complex.log (x : ℂ) * 1) * (-1)
        - (x : ℂ) ^ (-1 : ℂ) * 1) / (-1) ^ 2) (-1) :=
    hpow.div (hasDerivAt_id (-1 : ℂ)) (by norm_num)
  rw [hdiv.deriv]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log (le_of_lt hx0)).symm
  rw [Complex.cpow_neg_one, hlog]
  field_simp
  ring

/-- The per-pole factorization at the double pole `s = -1` for odd `χ`:
with `B(z) = x^z/z` and `N(z) = dslope B (-1) z + h₁ z·B z + R`,
`N(-1) = 0` (since `B'(-1) = -x⁻¹(log x + 1)` and `h₁(-1) = b₀`), and
`f - pp (-1) = -dslope N (-1)`. -/
theorem poleFactor_neg_one_of_odd {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ1 : χ ≠ 1) (hpar : χ.Odd)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-1) ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T (-1) z)
        =ᶠ[𝓝[≠] (-1 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  obtain ⟨h₁, h₁A, h₁m1eq, h₁eq⟩ :=
    correctedLogDeriv_neg_one_of_odd hprim hχ1 hpar
  have hne1 : χ (-1) ≠ 1 := by rw [hpar]; norm_num
  have hres : perronResidue χ x T (-1)
      = ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ) := by
    unfold perronResidue
    rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 0), ite_eq_left rfl,
      ite_eq_right hne1]
  have hD : perronDoubleCoeff χ x (-1) = (x : ℂ)⁻¹ := by
    unfold perronDoubleCoeff
    rw [if_neg (fun h => absurd h.1 (by norm_num)), if_pos ⟨rfl, hne1⟩]
  have hB1 : (x : ℂ) ^ (-1 : ℂ) / (-1) = -((x : ℂ))⁻¹ := by
    rw [Complex.cpow_neg_one, div_neg, div_one]
  set B : ℂ → ℂ := fun z : ℂ => (x : ℂ) ^ z / z with hBdef
  have hBA : AnalyticAt ℂ B (-1) := by
    rw [hBdef]
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id
    · norm_num
  have hBm1 : B (-1) = -((x : ℂ))⁻¹ := by simp [hBdef, hB1]
  have hderivB : deriv B (-1) = -((x : ℂ))⁻¹ * ((Real.log x : ℂ) + 1) :=
    deriv_kernelB_neg_one hx
  set N : ℂ → ℂ := fun z : ℂ => dslope B (-1) z + h₁ z * B z
      + perronResidue χ x T (-1) with hNdef
  have hNA : AnalyticAt ℂ N (-1) := by
    rw [hNdef]
    exact ((analyticAt_dslope hBA).add (h₁A.mul hBA)).add analyticAt_const
  have hN0 : N (-1) = 0 := by
    show dslope B (-1) (-1) + h₁ (-1) * B (-1)
        + perronResidue χ x T (-1) = 0
    rw [dslope_same, hderivB, h₁m1eq, hBm1, hres, div_eq_mul_inv]
    ring
  refine ⟨fun z => -dslope N (-1) z, (analyticAt_dslope hNA).differentiableAt.neg, ?_⟩
  filter_upwards [h₁eq, self_mem_nhdsWithin] with z hz hzρ
  have hz1 : z ≠ -1 := hzρ
  have hzne : z - (-1) ≠ 0 := sub_ne_zero.mpr hz1
  have hz1' : z + 1 ≠ 0 := by
    intro h
    apply hz1
    linear_combination h
  have hLL : deriv (DirichletCharacter.LFunction χ) z
        / DirichletCharacter.LFunction χ z
      = h₁ z + (1 : ℂ) / (z - (-1)) := by
    rw [sub_eq_iff_eq_add] at hz
    exact hz
  have hK : perronKernel x z = B z / (z + 1) := by
    rw [hBdef]
    unfold perronKernel
    field_simp
  have hdsB : dslope B (-1) z = (B z - -((x : ℂ))⁻¹) / (z + 1) := by
    rw [dslope_eq_div hz1, hBm1]
    simp only [sub_neg_eq_add]
  have hdsN : dslope N (-1) z = N z / (z - (-1)) := by
    rw [dslope_eq_div hz1, hN0]
    simp only [sub_neg_eq_add, sub_zero]
  have h2 : (z - (-1 : ℂ)) ^ (-2 : ℤ) = ((z + 1) ^ 2)⁻¹ := by
    rw [show z - (-1 : ℂ) = z + 1 by ring,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [perronIntegrand_eq_neg_mul_kernel, hLL, hK]
  unfold perronPrincipalPart
  rw [hres, hD, zpow_neg_one, h2, hdsN, hNdef]
  simp only []
  rw [hdsB, hres]
  simp only [sub_neg_eq_add]
  by_cases hz0 : z = 0
  · subst hz0
    have hB0 : B 0 = 0 := by simp [hBdef]
    simp [hB1, dslope_eq_div, hB0] <;> ring
  · field_simp [hz1', hz0]
    ring

/-! ## F3a: `L` does not vanish off the poles, and the per-pole data -/

/-- `L` does not vanish at a point of the closed rectangle that is not
a pole (primitive `χ ≠ 1`, `T` avoiding every zero ordinate): `Re ≤ 0`
is the F1c classification (trivial zeros in the rectangle are exactly
the trivial poles, plus `0`/`-1`); `0 < Re < 1` is `LZeros` (the
`|Im| < T` case lands in `zerosInRect`, the `= T` case contradicts
`havoid`); `Re ≥ 1` is Mathlib nonvanishing. -/
theorem LFunction_ne_zero_of_rect_not_pole {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) {M : ℕ} {T : ℝ}
    (havoid : ∀ ρ : LZeros χ, |ρ.1.im| ≠ T) {z : ℂ}
    (hre1 : -(M + 1 / 2 : ℝ) ≤ z.re) (hre2 : z.re ≤ 2)
    (him1 : -T ≤ z.im) (him2 : z.im ≤ T)
    (hz : z ∉ perronPoles χ M T) :
    DirichletCharacter.LFunction χ z ≠ 0 := by
  intro hL
  apply hz
  unfold perronPoles
  by_cases hre0 : z.re ≤ 0
  · rcases χ.even_or_odd with hpar | hpar
    · have hpar1 : χ (-1) = 1 := hpar
      rcases (LFunction_eq_zero_iff_of_re_nonpos hχ hprim hre0).mp hL with
        ⟨-, n, rfl⟩ | ⟨hparO, -, -⟩
      · -- `z = -2n`: `n = 0` is the pole `0`; `n ≥ 1` is a trivial pole.
        by_cases hn : n = 0
        · subst hn
          simp only [Nat.cast_zero, mul_zero, neg_zero]
          exact Finset.mem_union_right _ (Finset.mem_insert_self 0 {-1})
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
          have hle : ((2 * n : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by
            have hre : (-((2 * n : ℕ) : ℂ)).re = -((2 * n : ℕ) : ℝ) := by
              simp
            rw [hre] at hre1
            linarith
          have h2n : 2 * n ≤ M := by
            have hlt : ((2 * n : ℕ) : ℝ) < (M : ℝ) + 1 := by linarith
            have hlt' : 2 * n < M + 1 := by exact_mod_cast hlt
            omega
          have hmem : (-((2 * n : ℕ) : ℂ)) ∈ perronTrivialPoles χ M := by
            unfold perronTrivialPoles
            rw [ite_eq_left hpar1]
            apply Finset.mem_image.mpr
            refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, ?_⟩, ?_⟩
            · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
              omega
            · push_cast
              ring
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
      · have hcon : (1 : ℂ) = -1 := hpar1.symm.trans hparO
        norm_num at hcon
    · have hne1 : χ (-1) ≠ 1 := by rw [hpar]; norm_num
      rcases (LFunction_eq_zero_iff_of_re_nonpos hχ hprim hre0).mp hL with
        ⟨hparE, -, -⟩ | ⟨-, n, rfl⟩
      · have hcon : (1 : ℂ) = -1 := hparE.symm.trans hpar
        norm_num at hcon
      · by_cases hn : n = 0
        · subst hn
          simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one]
          exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self (-1)))
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
          have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by
            have hre : (-((2 * n + 1 : ℕ) : ℂ)).re
                = -((2 * n + 1 : ℕ) : ℝ) := by simp
            rw [hre] at hre1
            linarith
          have h2n : 2 * n + 1 ≤ M := by
            have hlt : ((2 * n + 1 : ℕ) : ℝ) < (M : ℝ) + 1 := by linarith
            have hlt' : 2 * n + 1 < M + 1 := by exact_mod_cast hlt
            omega
          have hmem : (-((2 * n + 1 : ℕ) : ℂ)) ∈ perronTrivialPoles χ M := by
            unfold perronTrivialPoles
            rw [ite_eq_right hne1]
            apply Finset.mem_image.mpr
            refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, ?_⟩, ?_⟩
            · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
              omega
            · push_cast
              ring
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
  · have hre0' : 0 < z.re := lt_of_not_ge hre0
    by_cases hre1' : z.re < 1
    · have hLZ : z ∈ LZeros χ := ⟨hL, hre0', hre1'⟩
      have habs : |z.im| < T := by
        have hle : |z.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
        exact lt_of_le_of_ne hle (havoid ⟨z, hLZ⟩)
      have hmem : (⟨z, hLZ⟩ : LZeros χ) ∈ zerosInRect χ T := by
        rw [zerosInRect_mem]
        exact habs
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z, hLZ⟩, hmem, rfl⟩))
    · have hre1'' : 1 ≤ z.re := not_lt.mp hre1'
      exact absurd hL (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inl hχ) hre1'')

/-- The per-pole factorization at every pole of the rectangle. -/
theorem poleFactor_of_mem {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {M : ℕ} {ρ : ℂ}
    (hρ : ρ ∈ perronPoles χ M T) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T ρ z)
        =ᶠ[𝓝[≠] ρ] h := by
  unfold perronPoles at hρ
  rcases Finset.mem_union.mp hρ with hρ | hρ
  · rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hρ
      exact poleFactor_nontrivialZero hχ hx T hρ₀
    · rcases χ.even_or_odd with hpar | hpar
      · have hpar1 : χ (-1) = 1 := hpar
        unfold perronTrivialPoles at hρ
        rw [ite_eq_left hpar1] at hρ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        rw [Finset.mem_Icc] at hk
        exact poleFactor_trivial_even hprim hχ hpar hx T hk.1
      · have hne1 : χ (-1) ≠ 1 := by rw [hpar]; norm_num
        unfold perronTrivialPoles at hρ
        rw [ite_eq_right hne1] at hρ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        rw [Finset.mem_Icc] at hk
        exact poleFactor_trivial_odd hprim hχ hpar hx T hk.1
  · rw [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl
    · rcases χ.even_or_odd with hpar | hpar
      · exact poleFactor_zero_of_even hprim hχ hpar hx T
      · exact poleFactor_zero_of_odd hprim hχ hpar hx T
    · rcases χ.even_or_odd with hpar | hpar
      · exact poleFactor_neg_one_of_even hprim hχ hpar hx T
      · exact poleFactor_neg_one_of_odd hprim hχ hpar hx T

/-! ## F3b: assembly of `perronPoleData` -/

/-- The principal part at `σ` is differentiable wherever `z ≠ σ`. -/
theorem differentiableAt_perronPrincipalPart {χ : DirichletCharacter ℂ N}
    (x : ℝ) (T : ℝ) {σ z : ℂ} (hz : z ≠ σ) :
    DifferentiableAt ℂ (perronPrincipalPart χ x T σ) z := by
  unfold perronPrincipalPart
  apply DifferentiableAt.add
  · exact (differentiableAt_const _).mul
      (DifferentiableAt.zpow ((differentiableAt_id).sub_const σ)
        (Or.inl (sub_ne_zero.mpr hz)))
  · exact (differentiableAt_const _).mul
      (DifferentiableAt.zpow ((differentiableAt_id).sub_const σ)
        (Or.inl (sub_ne_zero.mpr hz)))

/-- A finite sum of principal parts is differentiable at a point
different from every summand pole. -/
theorem differentiableAt_sum_perronPrincipalPart {χ : DirichletCharacter ℂ N}
    (x : ℝ) (T : ℝ) {s : Finset ℂ} {z : ℂ} (hz : ∀ σ ∈ s, σ ≠ z) :
    DifferentiableAt ℂ (fun w => ∑ σ ∈ s, perronPrincipalPart χ x T σ w) z :=
  DifferentiableAt.fun_sum (fun σ hσ =>
    differentiableAt_perronPrincipalPart x T (hz σ hσ).symm)

/-- The assembly: `perronPoleData` for primitive `χ ≠ 1`. The corrected
function is `f - Σ pp` off the poles and the `F2` regularized value
`h_ρ - Σ_{σ≠ρ} pp σ` at each pole `ρ`. -/
theorem perronPoleData_of_primitive {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 1 ≤ T) :
    perronPoleData χ x M T := by
  intro havoid
  have hx0 : (0 : ℝ) < x := by linarith
  have hchoice : ∀ ρ ∈ perronPoles χ M T, ∃ h : ℂ → ℂ,
      DifferentiableAt ℂ h ρ ∧
        (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T ρ z)
          =ᶠ[𝓝[≠] ρ] h :=
    fun ρ hρ => poleFactor_of_mem hχ hprim hx T hρ
  set S := perronPoles χ M T with hSdef
  -- The per-pole regularized function, chosen once per pole.
  let f : (ρ : ℂ) → ρ ∈ S → (ℂ → ℂ) :=
    fun ρ hρ => Classical.choose (hchoice ρ hρ)
  have hf : ∀ ρ (hρ : ρ ∈ S), DifferentiableAt ℂ (f ρ hρ) ρ ∧
      (fun z => perronIntegrand χ x z - perronPrincipalPart χ x T ρ z)
        =ᶠ[𝓝[≠] ρ] f ρ hρ :=
    fun ρ hρ => Classical.choose_spec (hchoice ρ hρ)
  -- Bounds of the closed rectangle.
  have hrect : ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T),
      -(M + 1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 2 ∧ -T ≤ z.im ∧ z.im ≤ T := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨hre, him⟩ := hz
    have ha : -(M + 1 / 2 : ℝ) ≤ 2 := by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
    have hb : (-T : ℝ) ≤ T := by linarith
    rw [Set.mem_uIcc] at hre him
    rcases hre with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases him with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- `f` is differentiable at every non-pole point of the closed rectangle.
  have hf_diff : ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T),
      z ∉ S → DifferentiableAt ℂ (perronIntegrand χ x) z := by
    intro z hz hzS
    obtain ⟨hre1, hre2, him1, him2⟩ := hrect z hz
    have hL : DirichletCharacter.LFunction χ z ≠ 0 :=
      LFunction_ne_zero_of_rect_not_pole hχ hprim havoid hre1 hre2 him1 him2 hzS
    have hz0 : z ≠ 0 := fun h => hzS (h ▸ Finset.mem_union_right _
      (Finset.mem_insert_self 0 {-1}))
    have hz1 : z + 1 ≠ 0 := fun h => hzS (by
      have hze : z = -1 := by linear_combination h
      rw [hze]
      exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (-1))))
    exact differentiableAt_perronIntegrand hχ hx0 hL hz0 hz1
  -- A ball around a point avoids a finite set not containing it.
  have hball_avoid : ∀ (s : Finset ℂ) (z : ℂ), z ∉ s →
      ∃ ε > 0, ∀ w ∈ Metric.ball z ε, w ∉ s := by
    intro s z hz
    have hopen : IsOpen (s : Set ℂ)ᶜ := s.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    exact ⟨ε, hε, fun w hw => hball hw⟩
  refine ⟨fun z => if hz : z ∈ S then f z hz z
      - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
    else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z,
    ?_, ?_, ?_⟩
  · -- Continuity on the closed rectangle.
    intro z₀ hz₀
    apply ContinuousAt.continuousWithinAt
    by_cases hz₀S : z₀ ∈ S
    · -- At a pole, `g` agrees near `z₀` with the continuous `h_ρ - Σ_{σ≠ρ} pp σ`.
      have hsumcont : ContinuousAt (fun w => ∑ σ ∈ S.erase z₀,
          perronPrincipalPart χ x T σ w) z₀ :=
        (differentiableAt_sum_perronPrincipalPart x T (fun σ hσ =>
          (Finset.mem_erase.mp hσ).1)).continuousAt
      have hHcont : ContinuousAt (fun w => f z₀ hz₀S w
          - ∑ σ ∈ S.erase z₀, perronPrincipalPart χ x T σ w) z₀ := by
        refine ContinuousAt.sub ?_ ?_
        · exact (hf z₀ hz₀S).1.continuousAt
        · exact hsumcont
      have heq : (fun w => f z₀ hz₀S w
            - ∑ σ ∈ S.erase z₀, perronPrincipalPart χ x T σ w)
          =ᶠ[𝓝 z₀] (fun z => if hz : z ∈ S then f z hz z
            - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
          else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z) := by
        have hF2 := eventually_nhdsWithin_iff.mp (hf z₀ hz₀S).2
        obtain ⟨ε₁, hε₁, hball₁⟩ := hball_avoid (S.erase z₀) z₀
          (by intro h; exact (Finset.mem_erase.mp h).1 rfl)
        obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hF2
        refine Metric.eventually_nhds_iff_ball.mpr
          ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw => ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hw1 : w ∈ Metric.ball z₀ ε₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hw (min_le_left _ _)
        have hw2 : w ∈ Metric.ball z₀ ε₂ := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hw (min_le_right _ _)
        by_cases hw0 : w = z₀
        · subst w
          show f z₀ hz₀S z₀ - ∑ σ ∈ S.erase z₀, perronPrincipalPart χ x T σ z₀
              = (if hz : z₀ ∈ S then f z₀ hz z₀
                - ∑ σ ∈ S.erase z₀, perronPrincipalPart χ x T σ z₀
              else perronIntegrand χ x z₀ - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z₀)
          rw [dite_eq_left hz₀S]
        · have hwS : w ∉ S := by
            intro hwS
            exact hball₁ w hw1 (Finset.mem_erase.mpr ⟨hw0, hwS⟩)
          have hFw := hball₂ w hw2 hw0
          show f z₀ hz₀S w - ∑ σ ∈ S.erase z₀, perronPrincipalPart χ x T σ w
              = (if hz : w ∈ S then f w hz w
                - ∑ σ ∈ S.erase w, perronPrincipalPart χ x T σ w
              else perronIntegrand χ x w - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w)
          rw [dite_eq_right hwS]
          have hsum := Finset.add_sum_erase S
            (fun σ => perronPrincipalPart χ x T σ w) hz₀S
          linear_combination -hFw - hsum
      exact hHcont.congr heq
    · -- Off the poles, `g = f - Σ pp` near `z₀` and `f` is differentiable there.
      have hg_eq : (fun w => perronIntegrand χ x w
            - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w)
          =ᶠ[𝓝 z₀] (fun z => if hz : z ∈ S then f z hz z
            - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
          else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z) := by
        obtain ⟨ε, hε, hball⟩ := hball_avoid S z₀ hz₀S
        refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw => ?_⟩
        have hwS : w ∉ S := hball w hw
        show perronIntegrand χ x w - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w
            = (if hz : w ∈ S then f w hz w
              - ∑ σ ∈ S.erase w, perronPrincipalPart χ x T σ w
            else perronIntegrand χ x w - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w)
        rw [dite_eq_right hwS]
      have hcont : ContinuousAt (fun w => perronIntegrand χ x w
          - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w) z₀ := by
        refine ContinuousAt.sub ?_ ?_
        · exact (hf_diff z₀ hz₀ hz₀S).continuousAt
        · exact (differentiableAt_sum_perronPrincipalPart x T (fun σ hσ => by
            intro h; subst h; exact hz₀S hσ)).continuousAt
      exact hcont.congr hg_eq
  · -- Differentiability on the open rectangle minus the poles.
    intro z hz
    rw [Set.mem_sdiff] at hz
    obtain ⟨hzopen, hzS⟩ := hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hzopen
    obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hzopen
    have hzclosed : z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) := by
      rw [Complex.mem_reProdIm]
      exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩
    have hzS' : z ∉ S := by rwa [Finset.mem_coe] at hzS
    have hg_eq : (fun w => perronIntegrand χ x w
          - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w)
        =ᶠ[𝓝 z] (fun z => if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
        else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z) := by
      obtain ⟨ε, hε, hball⟩ := hball_avoid S z hzS'
      refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw => ?_⟩
      have hwS : w ∉ S := hball w hw
      show perronIntegrand χ x w - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w
          = (if hz : w ∈ S then f w hz w
            - ∑ σ ∈ S.erase w, perronPrincipalPart χ x T σ w
          else perronIntegrand χ x w - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w)
      rw [dite_eq_right hwS]
    have hdiff : DifferentiableAt ℂ (fun w => perronIntegrand χ x w
        - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ w) z := by
      refine DifferentiableAt.sub ?_ ?_
      · exact hf_diff z hzclosed hzS'
      · exact differentiableAt_sum_perronPrincipalPart x T (fun σ hσ => by
          intro h; subst h; exact hzS' hσ)
    exact hdiff.congr_of_eventuallyEq hg_eq.symm
  · -- The defining identity off the poles.
    intro z hz hzS
    have hg : (fun z => if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
        else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z) z
        = perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z := by
      show (if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, perronPrincipalPart χ x T σ z
        else perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z)
        = perronIntegrand χ x z - ∑ ρ ∈ S, perronPrincipalPart χ x T ρ z
      rw [dite_eq_right hzS]
    rw [hg]
    exact (sub_add_cancel (perronIntegrand χ x z)
      (∑ ρ ∈ S, perronPrincipalPart χ x T ρ z)).symm

end ExplicitFormulaCore
