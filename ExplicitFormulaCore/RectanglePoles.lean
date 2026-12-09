import ExplicitFormulaCore.Rectangle

/-!
# Explicit-formula core — Stage E: pole data for the Perron integrand (3CORE-2, Dec 9, 2026)

Continuation burner. Status: see `research/E-TRACE-RECT.md` (Stage E section).

Target: `(R)` `rectangleResidueIdentity χ` — the finite-rectangle residue
identity for the Perron integrand on `[-(M+1/2), 2] × [-T, T]`, as stated
in `Residue.lean`. This file supplies the concrete pole data (pole set,
principal parts, residues) and the conditional reduction
`rectangleResidueIdentity_of_poleData`: `(R)` follows from the single
remaining analytic input `perronPoleData` (the existence of the corrected
function `g`).

What is proved here: E1 defs only (`perronTrivialPoles`, `perronPoles`,
`perronDoubleCoeff`, `perronResidue`, `perronPrincipalPart`,
`perronPoleData`). The E2 lemmas below are PLANNED, not yet proved:

* `perronPoles_interior` — every pole in `perronPoles χ M T` is strictly
  interior to the rectangle (`M ≥ 1`, `T ≥ 1`).
* `perronPrincipalPart_continuousOn` — each principal part is continuous
  on the rectangle minus its pole.
* `perronPrincipalPart_boundary_integral` — the boundary integral of
  `perronPrincipalPart χ x T ρ` is `2πi * perronResidue χ x T ρ`
  (single-pole computation + Stage B vanishing of the `(z-ρ)⁻²` piece).
* `perronResidue_at_nontrivialZero` / `perronResidue_at_trivialZero` —
  the residue values at each pole kind.
* `perronResidue_sum` — the residue sum over `perronPoles χ M T` is
  `archimedeanResidue χ x M - ∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ`.
* `rectangleResidueIdentity_of_poleData` — Stage C
  (`rectBoundaryIntegral_eq_two_pi_I_of_principalParts`) + the lemmas
  above give `(R)` from `perronPoleData` alone.

What is NOT proved here: `perronPoleData` itself — the existence of the
corrected function for the Perron integrand. That needs the trivial-zero
classification for Dirichlet `L`-functions (which does not exist in this
Mathlib rev: `L(-n, χ) = 0` exactly at the negative integers of the
right parity, all simple; `L ≠ 0` elsewhere in the closed rectangle),
plus the local factorizations at each pole (Stage D supplies the
nontrivial-zero case). See `research/E-TRACE-RECT.md` for the exact
missing facts. GRH is not used anywhere in this file.
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## Stage E1: the pole data -/

/-- The trivial zeros of `L(s, χ)` inside the rectangle `[-(M+1/2), 2]`,
excluding `s = 0` and `s = -1`, which are handled as separate poles
(their residues combine the `L`-zero and kernel contributions).
For even `χ` (`χ(-1) = 1`) the trivial zeros are `-2k`, `k ≥ 1`;
for odd `χ` they are `-(2k+1)`, `k ≥ 1`. -/
noncomputable def perronTrivialPoles (χ : DirichletCharacter ℂ N) (M : ℕ) : Finset ℂ :=
  if χ (-1) = 1 then
    (Finset.Icc 1 (M / 2)).image (fun k : ℕ => (-(2 * (k : ℤ)) : ℂ))
  else
    (Finset.Icc 1 ((M - 1) / 2)).image (fun k : ℕ => (-(2 * (k : ℤ) + 1) : ℂ))

/-- The full pole set of the Perron integrand inside the rectangle
`[-(M+1/2), 2] × [-T, T]`: the nontrivial zeros with `|Im ρ| < T`,
the trivial zeros `perronTrivialPoles χ M`, and the two fixed points
`s = 0` and `s = -1`. The three pieces are pairwise disjoint:
nontrivial zeros have `0 < Re ρ < 1`, trivial poles have `Re ρ ≤ -2`. -/
noncomputable def perronPoles (χ : DirichletCharacter ℂ N) (M : ℕ) (T : ℝ) : Finset ℂ :=
  (zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1)
    ∪ perronTrivialPoles χ M ∪ {0, -1}

/-- The `(z-ρ)⁻²` coefficient of the principal part of the Perron
integrand at `ρ`: `-1` at `s = 0` for even `χ` (double pole:
`(L'/L)(s) ~ 1/s` and the kernel `x^s/(s(s+1)) ~ 1/s`, with the outer
minus sign); `(x : ℂ)⁻¹` at `s = -1` for odd `χ` (double pole:
`(L'/L)(s) ~ 1/(s+1)` and the kernel `~ -x⁻¹/(s+1)`, the outer minus
giving `+x⁻¹/(s+1)²`); `0` elsewhere (all other poles are simple). -/
noncomputable def perronDoubleCoeff (χ : DirichletCharacter ℂ N) (x : ℝ) (ρ : ℂ) : ℂ :=
  if ρ = 0 ∧ χ (-1) = 1 then -1
  else if ρ = -1 ∧ χ (-1) ≠ 1 then (x : ℂ)⁻¹
  else 0

/-- The residue of the Perron integrand at `ρ`. At `s = 0` and `s = -1`
this is the fixed archimedean term of `archimedeanResidue`; at a
nontrivial zero it is `-zeroSumMultTerm χ x ρ₀` (the value depends
only on `ρ₀.1 = ρ`, so the `Classical.choose` is well-defined — see
`perronResidue_at_nontrivialZero`); at any other point it is the
uniform trivial-zero formula `-(x^ρ)/(ρ(ρ+1))`, which equals
`trivialZeroTerm χ x k` at `ρ = -2k` / `-(2k+1)` (see
`perronResidue_at_trivialZero`). -/
noncomputable def perronResidue (χ : DirichletCharacter ℂ N) (x : ℝ) (T : ℝ) (ρ : ℂ) : ℂ := by
  classical
  exact if ρ = 0 then
    if χ (-1) = 1 then -((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
    else -(deriv (DirichletCharacter.LFunction χ) 0 / DirichletCharacter.LFunction χ 0)
  else if ρ = -1 then
    if χ (-1) = 1 then
      (deriv (DirichletCharacter.LFunction χ) (-1)
        / DirichletCharacter.LFunction χ (-1)) / (x : ℂ)
    else ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ)
  else if h : ∃ ρ₀ : LZeros χ, ρ₀.1 = ρ then
    -zeroSumMultTerm χ x (Classical.choose h)
  else -((x : ℂ) ^ ρ) / (ρ * (ρ + 1))

/-- The principal part of the Perron integrand at the pole `ρ`:
the simple-pole term with coefficient `perronResidue` plus, at the
two double poles, the `(z-ρ)⁻²` term with coefficient
`perronDoubleCoeff`. The `(z-ρ)⁻²` piece has vanishing boundary
integral (Stage B), so the boundary integral of the principal part
is `2πi * perronResidue χ x T ρ`. -/
noncomputable def perronPrincipalPart (χ : DirichletCharacter ℂ N) (x : ℝ) (T : ℝ)
    (ρ : ℂ) (z : ℂ) : ℂ :=
  perronResidue χ x T ρ * (z - ρ) ^ (-1 : ℤ)
    + perronDoubleCoeff χ x ρ * (z - ρ) ^ (-2 : ℤ)

/-- (R-input) The exact remaining analytic input for the rectangle
residue identity: the corrected function `g`. Given that `T` avoids
every zero ordinate (so no zero lies on the horizontal boundary —
Stage C needs pointwise agreement on the closed rectangle), there is
a function `g`, continuous on the closed rectangle and differentiable
on the open rectangle minus the poles, such that the Perron integrand
agrees off the poles with `g` plus the sum of the principal parts.
Proving this needs the trivial-zero classification for Dirichlet `L`
(not in this Mathlib rev) plus the local factorizations at each pole
(Stage D covers the nontrivial-zero case). -/
def perronPoleData (χ : DirichletCharacter ℂ N) (x : ℝ) (M : ℕ) (T : ℝ) : Prop :=
  (∀ ρ : LZeros χ, |ρ.1.im| ≠ T) →
    ∃ g : ℂ → ℂ,
      ContinuousOn g (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) ∧
      (∀ z ∈ (Set.Ioo (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.Ioo (-T) T)
          \ ↑(perronPoles χ M T), DifferentiableAt ℂ g z) ∧
      ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T),
        z ∉ perronPoles χ M T →
          perronIntegrand χ x z
            = g z + ∑ ρ ∈ perronPoles χ M T, perronPrincipalPart χ x T ρ z

end ExplicitFormulaCore

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## Stage E2: proved pieces (Dec 9, 2026, continuation burner) -/

/-- Every pole in `perronPoles χ M T` is strictly interior to the
rectangle `[-(M+1/2), 2] × [-T, T]` (`M ≥ 1`, `T ≥ 1`): nontrivial
zeros have `0 < Re < 1` and `|Im| < T`; trivial poles have
`Re ≤ -2` and `Im = 0`; `0` and `-1` likewise. -/
theorem perronPoles_interior (χ : DirichletCharacter ℂ N) {M : ℕ} (hM : 1 ≤ M)
    {T : ℝ} (hT : 1 ≤ T) {ρ : ℂ} (hρ : ρ ∈ perronPoles χ M T) :
    -(M + 1 / 2 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  unfold perronPoles at hρ
  rcases Finset.mem_union.mp hρ with hρ | hρ
  · rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hρ
      rw [zerosInRect_mem] at hρ₀
      obtain ⟨-, hre0, hre1⟩ := ρ₀.2
      rw [abs_lt] at hρ₀
      exact ⟨by linarith, by linarith, hρ₀.1, hρ₀.2⟩
    · -- trivial pole
      unfold perronTrivialPoles at hρ
      by_cases hpar : χ (-1) = 1
      · rw [ite_eq_left hpar] at hρ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        rw [Finset.mem_Icc] at hk
        have hkM : 2 * k ≤ M := by omega
        have hkM' : (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        have hρeq : (-(2 * (k : ℤ)) : ℂ) = ((-2 * (k : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hρeq]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [ite_eq_right hpar] at hρ
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        rw [Finset.mem_Icc] at hk
        have hkM : 2 * k + 1 ≤ M := by omega
        have hkM' : (2 : ℝ) * (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hkM
        have hρeq : (-(2 * (k : ℤ) + 1) : ℂ) = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hρeq]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl
    · simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨by linarith, by norm_num, by linarith, by linarith⟩
    · simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
      refine ⟨by linarith, by norm_num, by linarith, by linarith⟩


/-- Each principal part is continuous on the rectangle minus its pole
(the `zpow` factors are continuous away from `z = ρ`). -/
theorem perronPrincipalPart_continuousOn (χ : DirichletCharacter ℂ N) (x : ℝ) (T : ℝ)
    {M : ℕ} {ρ : ℂ} (_hρ : ρ ∈ perronPoles χ M T) :
    ContinuousOn (perronPrincipalPart χ x T ρ)
      ((Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) \ {ρ}) := by
  have hne : ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) \ {ρ},
      z - ρ ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr (fun h => hz.2 (Set.mem_singleton_iff.mpr h))
  unfold perronPrincipalPart
  apply ContinuousOn.add
  · exact ContinuousOn.mul continuousOn_const
      (ContinuousOn.zpow₀ (continuous_sub_right ρ).continuousOn (-1)
        (fun z hz => Or.inl (hne z hz)))
  · exact ContinuousOn.mul continuousOn_const
      (ContinuousOn.zpow₀ (continuous_sub_right ρ).continuousOn (-2)
        (fun z hz => Or.inl (hne z hz)))


/-- The boundary integral of one principal part is `2πi` times its
residue: the `(-1:ℤ)` piece is the single-pole computation
`boundary_rect_inv_sub_eq_two_pi_I`, the `(-2:ℤ)` piece vanishes
by Stage B (`boundary_rect_zpow_eq_zero`). Stated in exactly Stage
C's four-term form, so it plugs into
`rectBoundaryIntegral_eq_two_pi_I_of_principalParts`. -/
theorem perronPrincipalPart_boundary_integral (χ : DirichletCharacter ℂ N) (x : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 1 ≤ T) {ρ : ℂ} (hρ : ρ ∈ perronPoles χ M T) :
    (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        perronPrincipalPart χ x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
          perronPrincipalPart χ x T ρ ((σ : ℂ) + T * Complex.I))
      + Complex.I • (∫ t : ℝ in -T..T,
          perronPrincipalPart χ x T ρ (((2 : ℝ) : ℂ) + t * Complex.I))
      - Complex.I • (∫ t : ℝ in -T..T,
          perronPrincipalPart χ x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I))
      = 2 * Real.pi * Complex.I * perronResidue χ x T ρ := by
  obtain ⟨hre1, hre2, him1, him2⟩ := perronPoles_interior χ hM hT hρ
  have hTpos : (0 : ℝ) < T := by linarith
  have h1 := boundary_rect_inv_sub_eq_two_pi_I (a := -(M + 1 / 2 : ℝ)) (b := 2)
    (y₁ := -T) (y₂ := T) ⟨hre1, hre2⟩ ⟨him1, him2⟩
  have h2 := boundary_rect_zpow_eq_zero (a := -(M + 1 / 2 : ℝ)) (b := 2)
    (y₁ := -T) (y₂ := T) (n := -2) (by norm_num) ⟨hre1, hre2⟩ ⟨him1, him2⟩
  simp only [smul_eq_mul] at h1 h2
  have hS : ∀ ρ' ∈ ({ρ} : Finset ℂ),
      -(M + 1 / 2 : ℝ) < ρ'.re ∧ ρ'.re < 2 ∧ -T < ρ'.im ∧ ρ'.im < T := by
    intro ρ' hρ'
    rw [Finset.mem_singleton] at hρ'
    rw [hρ']
    exact ⟨hre1, hre2, him1, him2⟩
  have hcont : ∀ n : ℤ, ∀ ρ' ∈ ({ρ} : Finset ℂ),
      ContinuousOn ((fun _ z => (z - ρ) ^ n) ρ')
        ((Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) \ {ρ'}) := by
    intro n ρ' hρ'
    rw [Finset.mem_singleton] at hρ'
    rw [hρ']
    exact ContinuousOn.zpow₀ (continuous_sub_right ρ).continuousOn n
      (fun z hz => Or.inl (sub_ne_zero.mpr (fun h => hz.2 (Set.mem_singleton_iff.mpr h))))
  have hy1mem : (-T) ∈ Set.uIcc (-T) T :=
    Set.mem_uIcc.mpr (Or.inl ⟨le_refl _, by linarith⟩)
  have hy2mem : T ∈ Set.uIcc (-T) T :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_refl _⟩)
  have hamem : (-(M + 1 / 2 : ℝ)) ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2 :=
    Set.mem_uIcc.mpr (Or.inl ⟨le_refl _, by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith⟩)
  have hbmem : (2 : ℝ) ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2 :=
    Set.mem_uIcc.mpr (Or.inl ⟨by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith, le_refl _⟩)
  have hint1_bot : IntervalIntegrable
      (fun σ : ℝ => (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-1 : ℤ)))
      MeasureTheory.volume (-(M + 1 / 2 : ℝ)) 2 :=
    intervalIntegrable_pp_horizontal hS (hcont (-1)) (Finset.mem_singleton_self ρ)
      hy1mem (Or.inl rfl)
  have hint1_top : IntervalIntegrable
      (fun σ : ℝ => (((σ : ℂ) + T * Complex.I - ρ) ^ (-1 : ℤ)))
      MeasureTheory.volume (-(M + 1 / 2 : ℝ)) 2 :=
    intervalIntegrable_pp_horizontal hS (hcont (-1)) (Finset.mem_singleton_self ρ)
      hy2mem (Or.inr rfl)
  have hint1_right : IntervalIntegrable
      (fun t : ℝ => ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)))
      MeasureTheory.volume (-T) T :=
    intervalIntegrable_pp_vertical hS (hcont (-1)) (Finset.mem_singleton_self ρ)
      hbmem (Or.inr rfl)
  have hint1_left : IntervalIntegrable
      (fun t : ℝ => (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)))
      MeasureTheory.volume (-T) T :=
    intervalIntegrable_pp_vertical hS (hcont (-1)) (Finset.mem_singleton_self ρ)
      hamem (Or.inl rfl)
  have hint2_bot : IntervalIntegrable
      (fun σ : ℝ => (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-2 : ℤ)))
      MeasureTheory.volume (-(M + 1 / 2 : ℝ)) 2 :=
    intervalIntegrable_pp_horizontal hS (hcont (-2)) (Finset.mem_singleton_self ρ)
      hy1mem (Or.inl rfl)
  have hint2_top : IntervalIntegrable
      (fun σ : ℝ => (((σ : ℂ) + T * Complex.I - ρ) ^ (-2 : ℤ)))
      MeasureTheory.volume (-(M + 1 / 2 : ℝ)) 2 :=
    intervalIntegrable_pp_horizontal hS (hcont (-2)) (Finset.mem_singleton_self ρ)
      hy2mem (Or.inr rfl)
  have hint2_right : IntervalIntegrable
      (fun t : ℝ => ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ)))
      MeasureTheory.volume (-T) T :=
    intervalIntegrable_pp_vertical hS (hcont (-2)) (Finset.mem_singleton_self ρ)
      hbmem (Or.inr rfl)
  have hint2_left : IntervalIntegrable
      (fun t : ℝ => (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ)))
      MeasureTheory.volume (-T) T :=
    intervalIntegrable_pp_vertical hS (hcont (-2)) (Finset.mem_singleton_self ρ)
      hamem (Or.inl rfl)
  have ebot : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        perronPrincipalPart χ x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = perronResidue χ x T ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-1 : ℤ)))
        + perronDoubleCoeff χ x ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-2 : ℤ))) := by
    have hpt : ∀ σ ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2,
        perronPrincipalPart χ x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          = perronResidue χ x T ρ
              * (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-1 : ℤ))
            + perronDoubleCoeff χ x ρ
              * (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-2 : ℤ)) := by
      intro σ _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add
        (hint1_bot.const_mul (perronResidue χ x T ρ))
        (hint2_bot.const_mul (perronDoubleCoeff χ x ρ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have etop : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        perronPrincipalPart χ x T ρ ((σ : ℂ) + T * Complex.I))
      = perronResidue χ x T ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + T * Complex.I - ρ) ^ (-1 : ℤ)))
        + perronDoubleCoeff χ x ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + T * Complex.I - ρ) ^ (-2 : ℤ))) := by
    have hpt : ∀ σ ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2,
        perronPrincipalPart χ x T ρ ((σ : ℂ) + T * Complex.I)
          = perronResidue χ x T ρ * (((σ : ℂ) + T * Complex.I - ρ) ^ (-1 : ℤ))
            + perronDoubleCoeff χ x ρ
              * (((σ : ℂ) + T * Complex.I - ρ) ^ (-2 : ℤ)) := by
      intro σ _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add
        (hint1_top.const_mul (perronResidue χ x T ρ))
        (hint2_top.const_mul (perronDoubleCoeff χ x ρ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have eright : (∫ t : ℝ in -T..T,
        perronPrincipalPart χ x T ρ (((2 : ℝ) : ℂ) + t * Complex.I))
      = perronResidue χ x T ρ
          * (∫ t : ℝ in -T..T, ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)))
        + perronDoubleCoeff χ x ρ
          * (∫ t : ℝ in -T..T, ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ))) := by
    have hpt : ∀ t ∈ Set.uIcc (-T) T,
        perronPrincipalPart χ x T ρ (((2 : ℝ) : ℂ) + t * Complex.I)
          = perronResidue χ x T ρ * ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ))
            + perronDoubleCoeff χ x ρ
              * ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ)) := by
      intro t _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add
        (hint1_right.const_mul (perronResidue χ x T ρ))
        (hint2_right.const_mul (perronDoubleCoeff χ x ρ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have eleft : (∫ t : ℝ in -T..T,
        perronPrincipalPart χ x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I))
      = perronResidue χ x T ρ
          * (∫ t : ℝ in -T..T,
              (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)))
        + perronDoubleCoeff χ x ρ
          * (∫ t : ℝ in -T..T,
              (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ))) := by
    have hpt : ∀ t ∈ Set.uIcc (-T) T,
        perronPrincipalPart χ x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I)
          = perronResidue χ x T ρ
              * (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ))
            + perronDoubleCoeff χ x ρ
              * (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-2 : ℤ)) := by
      intro t _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add
        (hint1_left.const_mul (perronResidue χ x T ρ))
        (hint2_left.const_mul (perronDoubleCoeff χ x ρ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [ebot, etop, eright, eleft, smul_eq_mul, smul_eq_mul]
  simp only [zpow_neg_one]
  linear_combination perronResidue χ x T ρ * h1 + perronDoubleCoeff χ x ρ * h2


/-- The residue at a nontrivial zero is `-zeroSumMultTerm χ x ρ₀`
(the `Classical.choose` in `perronResidue` is well-defined because
`zeroSumMultTerm` depends only on `ρ₀.1`). -/
theorem perronResidue_at_nontrivialZero (χ : DirichletCharacter ℂ N) (x : ℝ) (T : ℝ)
    {ρ₀ : LZeros χ} (_hρ₀ : ρ₀ ∈ zerosInRect χ T) :
    perronResidue χ x T ρ₀.1 = -zeroSumMultTerm χ x ρ₀ := by
  obtain ⟨-, hre0, -⟩ := ρ₀.2
  have hne0 : ρ₀.1 ≠ 0 := by
    intro h
    have hre : ρ₀.1.re = 0 := by rw [h]; simp
    linarith
  have hne1 : ρ₀.1 ≠ -1 := by
    intro h
    have hre : ρ₀.1.re = -1 := by rw [h]; simp
    linarith
  have hex : ∃ ρ₁ : LZeros χ, ρ₁.1 = ρ₀.1 := ⟨ρ₀, rfl⟩
  unfold perronResidue
  rw [ite_eq_right hne0, ite_eq_right hne1, dite_eq_left hex]
  have hchoose : Classical.choose hex = ρ₀ := Subtype.ext (Classical.choose_spec hex)
  rw [hchoose]

/-- The residue at a trivial pole is the uniform formula
`-(x^ρ)/(ρ(ρ+1))`: a trivial pole has `Re ≤ -2`, so it is not `0`
or `-1`, and no nontrivial zero (which has `Re > 0`) equals it. -/
theorem perronResidue_of_mem_trivialPoles (χ : DirichletCharacter ℂ N) (x : ℝ) (T : ℝ)
    {M : ℕ} {ρ : ℂ} (hρ : ρ ∈ perronTrivialPoles χ M) :
    perronResidue χ x T ρ = -((x : ℂ) ^ ρ) / (ρ * (ρ + 1)) := by
  have hre : ρ.re ≤ -2 := by
    unfold perronTrivialPoles at hρ
    by_cases hpar : χ (-1) = 1
    · rw [ite_eq_left hpar] at hρ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
      rw [Finset.mem_Icc] at hk
      have hρeq : (-(2 * (k : ℤ)) : ℂ) = ((-2 * (k : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hρeq]
      simp only [Complex.ofReal_re]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    · rw [ite_eq_right hpar] at hρ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
      rw [Finset.mem_Icc] at hk
      have hρeq : (-(2 * (k : ℤ) + 1) : ℂ) = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hρeq]
      simp only [Complex.ofReal_re]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hne0 : ρ ≠ 0 := by
    intro h
    have hre' : ρ.re = 0 := by rw [h]; simp
    linarith
  have hne1 : ρ ≠ -1 := by
    intro h
    have hre' : ρ.re = -1 := by rw [h]; simp
    linarith
  have hnex : ¬ ∃ ρ₀ : LZeros χ, ρ₀.1 = ρ := by
    rintro ⟨ρ₀, hρ₀⟩
    obtain ⟨-, hre0, -⟩ := ρ₀.2
    rw [hρ₀] at hre0
    linarith
  unfold perronResidue
  rw [ite_eq_right hne0, ite_eq_right hne1, dite_eq_right hnex]

/-- At an even trivial zero `-2k` (`k ≥ 1`) the uniform formula is
`trivialZeroTerm χ x k`. -/
theorem perronResidue_trivialZeroTerm_even (χ : DirichletCharacter ℂ N) {x : ℝ}
    (_hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) (hpar : χ (-1) = 1) (T : ℝ) :
    perronResidue χ x T (-(2 * (k : ℤ)) : ℂ) = trivialZeroTerm χ x k := by
  have hmem : (-(2 * (k : ℤ)) : ℂ) ∈ perronTrivialPoles χ (2 * k) := by
    unfold perronTrivialPoles
    rw [ite_eq_left hpar]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  rw [perronResidue_of_mem_trivialPoles χ x T hmem]
  have hnum : (x : ℂ) ^ ((-(2 * (k : ℤ)) : ℂ)) = ((x : ℂ) ^ (2 * k))⁻¹ := by
    have hexp : ((-(2 * (k : ℤ)) : ℂ)) = -(((2 * k : ℕ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]
  have hden : ((-(2 * (k : ℤ)) : ℂ)) * (((-(2 * (k : ℤ)) : ℂ)) + 1)
      = ((2 * (k : ℝ) * (2 * (k : ℝ) - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hnum, hden]
  unfold trivialZeroTerm
  rw [ite_eq_left hpar, ite_eq_right (by omega : k ≠ 0), neg_div]

/-- At an odd trivial zero `-(2k+1)` (`k ≥ 1`) the uniform formula is
`trivialZeroTerm χ x k`. -/
theorem perronResidue_trivialZeroTerm_odd (χ : DirichletCharacter ℂ N) {x : ℝ}
    (_hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) (hpar : χ (-1) ≠ 1) (T : ℝ) :
    perronResidue χ x T (-(2 * (k : ℤ) + 1) : ℂ) = trivialZeroTerm χ x k := by
  have hmem : (-(2 * (k : ℤ) + 1) : ℂ) ∈ perronTrivialPoles χ (2 * k + 1) := by
    unfold perronTrivialPoles
    rw [ite_eq_right hpar]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  rw [perronResidue_of_mem_trivialPoles χ x T hmem]
  have hnum : (x : ℂ) ^ ((-(2 * (k : ℤ) + 1) : ℂ)) = ((x : ℂ) ^ (2 * k + 1))⁻¹ := by
    have hexp : ((-(2 * (k : ℤ) + 1) : ℂ)) = -(((2 * k + 1 : ℕ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]
  have hden : ((-(2 * (k : ℤ) + 1) : ℂ)) * (((-(2 * (k : ℤ) + 1) : ℂ)) + 1)
      = ((2 * (k : ℝ) * (2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hnum, hden]
  unfold trivialZeroTerm
  rw [ite_eq_right hpar, ite_eq_right (by omega : k ≠ 0), neg_div]


/-- Every trivial pole has real part `≤ -2`. -/
theorem perronTrivialPoles_re_le (χ : DirichletCharacter ℂ N) {M : ℕ}
    {ρ : ℂ} (hρ : ρ ∈ perronTrivialPoles χ M) : ρ.re ≤ -2 := by
  unfold perronTrivialPoles at hρ
  by_cases hpar : χ (-1) = 1
  · rw [ite_eq_left hpar] at hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    rw [Finset.mem_Icc] at hk
    have hρeq : (-(2 * (k : ℤ)) : ℂ) = ((-2 * (k : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hρeq]
    simp only [Complex.ofReal_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  · rw [ite_eq_right hpar] at hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    rw [Finset.mem_Icc] at hk
    have hρeq : (-(2 * (k : ℤ) + 1) : ℂ) = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hρeq]
    simp only [Complex.ofReal_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

/-- The residue sum over all poles is the archimedean residue minus
the multiplicity-weighted finite zero sum. The three pieces of
`perronPoles` are pairwise disjoint (nontrivial zeros have
`0 < Re < 1`, trivial poles have `Re ≤ -2`, `0`/`-1` have
`Re ∈ {0, -1}`); the trivial-zero piece is the `range` sum of
`archimedeanResidue` (the `k = 0` term is `0`). -/
theorem perronResidue_sum (χ : DirichletCharacter ℂ N) (x : ℝ) (hx : 1 ≤ x)
    {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (_hT : 1 ≤ T) :
    ∑ ρ ∈ perronPoles χ M T, perronResidue χ x T ρ
      = archimedeanResidue χ x M - ∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ := by
  have hdisjAB : Disjoint ((zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1))
      (perronTrivialPoles χ M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨ρ₀, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, hre0, -⟩ := ρ₀.2
    have hre := perronTrivialPoles_re_le χ hb
    linarith
  have hdisjAC : Disjoint ((zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1))
      ({0, -1} : Finset ℂ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨ρ₀, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, hre0, -⟩ := ρ₀.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h0 | h1
    · rw [h0] at hre0
      simp only [Complex.zero_re] at hre0
      linarith
    · rw [h1] at hre0
      simp only [Complex.neg_re, Complex.one_re] at hre0
      linarith
  have hdisjBC : Disjoint (perronTrivialPoles χ M) ({0, -1} : Finset ℂ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hre := perronTrivialPoles_re_le χ ha
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h0 | h1
    · rw [h0] at hre
      simp only [Complex.zero_re] at hre
      linarith
    · rw [h1] at hre
      simp only [Complex.neg_re, Complex.one_re] at hre
      linarith
  have hdisjABC : Disjoint
      ((zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1) ∪ perronTrivialPoles χ M)
      ({0, -1} : Finset ℂ) :=
    Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩
  have hsumA : ∑ ρ ∈ (zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1),
        perronResidue χ x T ρ
      = -∑ ρ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ := by
    calc ∑ ρ ∈ (zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1),
            perronResidue χ x T ρ
        = ∑ ρ₀ ∈ zerosInRect χ T, -zeroSumMultTerm χ x ρ₀ := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          exact Finset.sum_congr rfl
            (fun ρ₀ hρ₀ => perronResidue_at_nontrivialZero χ x T hρ₀)
      _ = -∑ ρ₀ ∈ zerosInRect χ T, zeroSumMultTerm χ x ρ₀ := by
          rw [Finset.sum_neg_distrib]
  have h0 : trivialZeroTerm χ x 0 = 0 := by simp [trivialZeroTerm]
  have hrange : ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k
      = ∑ k ∈ Finset.Icc 1 (M / 2), trivialZeroTerm χ x k := by
    have hsplit : Finset.range (M / 2 + 1) = {0} ∪ Finset.Icc 1 (M / 2) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (M / 2)) :=
      Finset.disjoint_singleton_left.mpr (fun h => by
        rw [Finset.mem_Icc] at h; omega)
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, h0, zero_add]
  have hrange_odd : ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k
      = ∑ k ∈ Finset.Icc 1 ((M - 1) / 2), trivialZeroTerm χ x k := by
    have hsplit : Finset.range ((M - 1) / 2 + 1)
        = {0} ∪ Finset.Icc 1 ((M - 1) / 2) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 ((M - 1) / 2)) :=
      Finset.disjoint_singleton_left.mpr (fun h => by
        rw [Finset.mem_Icc] at h; omega)
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, h0, zero_add]
  have hsumB_even (hpar : χ (-1) = 1) :
      ∑ ρ ∈ perronTrivialPoles χ M, perronResidue χ x T ρ
        = ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm χ x k := by
    have hB : perronTrivialPoles χ M
        = (Finset.Icc 1 (M / 2)).image (fun k : ℕ => (-(2 * (k : ℤ)) : ℂ)) := by
      unfold perronTrivialPoles
      rw [ite_eq_left hpar]
    rw [hB, Finset.sum_image (fun a _ b _ h => by
      have h2 : (-(2 * (a : ℤ)) : ℤ) = -(2 * (b : ℤ)) := by exact_mod_cast h
      omega), hrange]
    exact Finset.sum_congr rfl (fun k hk =>
      perronResidue_trivialZeroTerm_even χ hx (Finset.mem_Icc.mp hk).1 hpar T)
  have hsumB_odd (hpar : χ (-1) ≠ 1) :
      ∑ ρ ∈ perronTrivialPoles χ M, perronResidue χ x T ρ
        = ∑ k ∈ Finset.range ((M - 1) / 2 + 1), trivialZeroTerm χ x k := by
    have hB : perronTrivialPoles χ M
        = (Finset.Icc 1 ((M - 1) / 2)).image
          (fun k : ℕ => (-(2 * (k : ℤ) + 1) : ℂ)) := by
      unfold perronTrivialPoles
      rw [ite_eq_right hpar]
    rw [hB, Finset.sum_image (fun a _ b _ h => by
      have h2 : (-(2 * (a : ℤ) + 1) : ℤ) = -(2 * (b : ℤ) + 1) := by
        exact_mod_cast h
      omega), hrange_odd]
    exact Finset.sum_congr rfl (fun k hk =>
      perronResidue_trivialZeroTerm_odd χ hx (Finset.mem_Icc.mp hk).1 hpar T)
  have hsumC : ∑ ρ ∈ ({0, -1} : Finset ℂ), perronResidue χ x T ρ
      = perronResidue χ x T 0 + perronResidue χ x T (-1) :=
    Finset.sum_pair (by norm_num)
  have hres0 : perronResidue χ x T 0 =
      if χ (-1) = 1 then -((Real.log x : ℂ) - 1 + logDerivConstTermZero χ)
      else -(deriv (DirichletCharacter.LFunction χ) 0
        / DirichletCharacter.LFunction χ 0) := by
    unfold perronResidue
    rw [ite_eq_left rfl]
  have hresm1 : perronResidue χ x T (-1) =
      if χ (-1) = 1 then
        (deriv (DirichletCharacter.LFunction χ) (-1)
          / DirichletCharacter.LFunction χ (-1)) / (x : ℂ)
      else ((Real.log x : ℂ) + 1 + logDerivConstTermMinusOne χ) / (x : ℂ) := by
    unfold perronResidue
    rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 0), ite_eq_left rfl]
  have htot : ∑ ρ ∈ perronPoles χ M T, perronResidue χ x T ρ
      = (∑ ρ ∈ (zerosInRect χ T).image (fun ρ : LZeros χ => ρ.1),
            perronResidue χ x T ρ)
        + (∑ ρ ∈ perronTrivialPoles χ M, perronResidue χ x T ρ)
        + ∑ ρ ∈ ({0, -1} : Finset ℂ), perronResidue χ x T ρ := by
    unfold perronPoles
    rw [Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
  rw [htot, hsumA, hsumC]
  by_cases hpar : χ (-1) = 1
  · rw [ite_eq_left hpar] at hres0 hresm1
    rw [hsumB_even hpar, hres0, hresm1]
    unfold archimedeanResidue
    rw [ite_eq_left hpar]
    ring
  · rw [ite_eq_right hpar] at hres0 hresm1
    rw [hsumB_odd hpar, hres0, hresm1]
    unfold archimedeanResidue
    rw [ite_eq_right hpar]
    ring


/-- (R) follows from the single remaining analytic input
`perronPoleData`: Stage C
(`rectBoundaryIntegral_eq_two_pi_I_of_principalParts`) applied to
the Perron integrand with the pole data above, plus
`perronResidue_sum`. The four-term boundary form of Stage C is
exactly the four-term form of `rectangleResidueIdentity` (the
bottom/left sides differ only by the cast form of `-T` /
`-(M+1/2)`, handled by `intervalIntegral.integral_congr`). -/
theorem rectangleResidueIdentity_of_poleData (χ : DirichletCharacter ℂ N)
    (hdata : ∀ x : ℝ, 1 ≤ x → ∀ M : ℕ, 1 ≤ M → ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : LZeros χ, |ρ.1.im| ≠ T) → perronPoleData χ x M T) :
    rectangleResidueIdentity χ := by
  unfold rectangleResidueIdentity
  intro x hx M hM T hT havoid
  obtain ⟨g, hgcont, hgdiff, hfg⟩ := hdata x hx M hM T hT havoid havoid
  have hC := rectBoundaryIntegral_eq_two_pi_I_of_principalParts
    (a := -(M + 1 / 2 : ℝ)) (b := 2) (y₁ := -T) (y₂ := T)
    (f := perronIntegrand χ x) (g := g) (S := perronPoles χ M T)
    (res := perronResidue χ x T) (pp := perronPrincipalPart χ x T)
    (by have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith)
    (by linarith)
    (fun ρ hρ => by
      obtain ⟨hre1, hre2, him1, him2⟩ := perronPoles_interior χ hM hT hρ
      exact ⟨hre1, hre2, him1, him2⟩)
    (fun ρ hρ => perronPrincipalPart_continuousOn χ x T hρ)
    (fun ρ hρ => perronPrincipalPart_boundary_integral χ x hM hT hρ)
    hgcont hgdiff hfg
  rw [perronResidue_sum χ x hx hM hT] at hC
  have ebot : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        perronIntegrand χ x (σ - T * Complex.I))
      = ∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
          perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro σ _
    show perronIntegrand χ x ((σ : ℂ) - T * Complex.I)
        = perronIntegrand χ x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    have harg : (σ : ℂ) - T * Complex.I
        = (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
  have eright : (∫ t : ℝ in -T..T, perronIntegrand χ x (2 + t * Complex.I))
      = ∫ t : ℝ in -T..T,
          perronIntegrand χ x (((2 : ℝ) : ℂ) + t * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    show perronIntegrand χ x ((2 : ℂ) + t * Complex.I)
        = perronIntegrand χ x ((((2 : ℝ) : ℂ) + t * Complex.I))
    have harg : (2 : ℂ) + t * Complex.I
        = (((2 : ℝ) : ℂ) + t * Complex.I) := by
      push_cast
      ring
    rw [harg]
  have eleft : (∫ t : ℝ in -T..T,
        perronIntegrand χ x ((-(M + 1 / 2 : ℝ)) + t * Complex.I))
      = ∫ t : ℝ in -T..T,
          perronIntegrand χ x ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    show perronIntegrand χ x (((-(M + 1 / 2 : ℝ)) : ℂ) + t * Complex.I)
        = perronIntegrand χ x ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I)
    have harg : ((-(M + 1 / 2 : ℝ)) : ℂ) + t * Complex.I
        = ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I) := by
      push_cast
      ring
    rw [harg]
  rw [ebot, eright, eleft]
  exact hC

end ExplicitFormulaCore
