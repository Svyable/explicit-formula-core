import ExplicitFormulaCore.PoleData
import ExplicitFormulaCore.ZetaResidue
import ExplicitFormulaCore.ZetaInterval
import ExplicitFormulaCore.ZetaZeroSum

/-!
# Explicit-formula core — the ζ pole data (3CORE-3, B4, Dec 9, 2026)

Burner B4. Status: see `research/E-TRACE-3CORE3-ZPOLE.md`.

Target: (Rζ) `zetaRectangleResidueIdentity` — the finite-rectangle residue
identity for the ζ Perron integrand on `[-(M+1/2), 2] × [-T, T]`, as stated
in `ZetaResidue.lean`. This file supplies the ζ-specific pole data and proves
(Rζ) unconditionally (given the avoidance hypothesis), mirroring Stages E/F
(`RectanglePoles.lean`, `PoleData.lean`) at χ = 1.

Why ζ needs its own pole data (Stage F0): `perronPoleData` is FALSE for
χ = 1 as stated — ζ(0) = -1/2 ≠ 0, so the integrand has only a SIMPLE pole
at s = 0 (kernel pole), residue -(ζ'/ζ)(0), while `archimedeanResidue`'s
even branch claims -(log x - 1 + a₀); and ζ has a pole at s = 1 inside the
rectangle, not in `perronPoles`. So here the pole set is
nontrivial zeros ∪ trivial zeros {-2k} ∪ {0, -1, 1}, all simple poles
(no double coefficient), with residues: s = 1: x/2; s = 0: -(ζ'/ζ)(0);
s = -1: (ζ'/ζ)(-1)/x; nontrivial ρ: -zeroSumMultTerm; trivial -2k:
trivialZeroTerm (same values as the even-χ case). GRH enters nowhere.

What is proved here (chunk 1): the ζ pole-data defs and the E2 lemmas
(interior, principal-part continuity / boundary integral, residue values,
residue sum). The F2 pole factors, F3 assembly and the rectangle identity
follow in later chunks of this file.
-/

namespace ExplicitFormulaCore

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-- The trivial character at level 1 is even. -/
theorem even_one : (1 : DirichletCharacter ℂ 1).Even := by
  rw [DirichletCharacter.Even]
  have h : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h]
  simp

/-! ## ζ pole-data defs -/

/-- The trivial zeros of ζ inside the rectangle `[-(M+1/2), 2]`, excluding
`s = 0` and `s = -1` (handled as separate poles): `-2k`, `k ≥ 1`. -/
noncomputable def zetaPerronTrivialPoles (M : ℕ) : Finset ℂ :=
  (Finset.Icc 1 (M / 2)).image (fun k : ℕ => (-(2 * (k : ℤ)) : ℂ))

/-- The full pole set of the ζ Perron integrand inside the rectangle:
the nontrivial zeros with `|Im ρ| < T`, the trivial zeros
`zetaPerronTrivialPoles M`, and the three fixed points `s = 0, -1, 1`.
All poles are simple. -/
noncomputable def zetaPerronPoles (M : ℕ) (T : ℝ) : Finset ℂ :=
  (zerosInRect (1 : DirichletCharacter ℂ 1) T).image (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1)
    ∪ zetaPerronTrivialPoles M ∪ {0, -1, 1}

/-- The residue of the ζ Perron integrand at `ρ`: `x/2` at `s = 1`,
`-(ζ'/ζ)(0)` at `s = 0`, `(ζ'/ζ)(-1)/x` at `s = -1`, `-zeroSumMultTerm`
at a nontrivial zero, and the uniform trivial-zero formula
`-(x^ρ)/(ρ(ρ+1))` elsewhere (which equals `trivialZeroTerm 1 x k` at
`ρ = -2k`). -/
noncomputable def zetaPerronResidue (x : ℝ) (T : ℝ) (ρ : ℂ) : ℂ := by
  classical
  exact if ρ = 1 then (x : ℂ) / 2
  else if ρ = 0 then
    -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
  else if ρ = -1 then
    (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)
  else if h : ∃ ρ₀ : LZeros (1 : DirichletCharacter ℂ 1), ρ₀.1 = ρ then
    -zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x (Classical.choose h)
  else -((x : ℂ) ^ ρ) / (ρ * (ρ + 1))

/-- The principal part of the ζ Perron integrand at the (simple) pole `ρ`. -/
noncomputable def zetaPerronPrincipalPart (x : ℝ) (T : ℝ) (ρ : ℂ) (z : ℂ) : ℂ :=
  zetaPerronResidue x T ρ * (z - ρ) ^ (-1 : ℤ)

/-- (Rζ-input) The exact remaining analytic input for the ζ rectangle
residue identity: the corrected function `g`. Given that `T` avoids every
zero ordinate, there is a function `g`, continuous on the closed rectangle
and differentiable on the open rectangle minus the poles, such that the ζ
Perron integrand agrees off the poles with `g` plus the sum of the
principal parts. -/
def zetaPerronPoleData (x : ℝ) (M : ℕ) (T : ℝ) : Prop :=
  (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1), |ρ.1.im| ≠ T) →
    ∃ g : ℂ → ℂ,
      ContinuousOn g (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) ∧
      (∀ z ∈ (Set.Ioo (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.Ioo (-T) T)
          \ ↑(zetaPerronPoles M T), DifferentiableAt ℂ g z) ∧
      ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T),
        z ∉ zetaPerronPoles M T →
          perronIntegrand (1 : DirichletCharacter ℂ 1) x z
            = g z + ∑ ρ ∈ zetaPerronPoles M T, zetaPerronPrincipalPart x T ρ z

/-! ## E2-ζ: interior, principal parts, residue values and sum -/

/-- Every pole in `zetaPerronPoles M T` is strictly interior to the
rectangle (`M ≥ 1`, `T ≥ 1`). -/
theorem zetaPerronPoles_interior {M : ℕ} (hM : 1 ≤ M)
    {T : ℝ} (hT : 1 ≤ T) {ρ : ℂ} (hρ : ρ ∈ zetaPerronPoles M T) :
    -(M + 1 / 2 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -T < ρ.im ∧ ρ.im < T := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  unfold zetaPerronPoles at hρ
  rcases Finset.mem_union.mp hρ with hρ | hρ
  · rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hρ
      rw [zerosInRect_mem] at hρ₀
      obtain ⟨-, hre0, hre1⟩ := ρ₀.2
      rw [abs_lt] at hρ₀
      exact ⟨by linarith, by linarith, hρ₀.1, hρ₀.2⟩
    · unfold zetaPerronTrivialPoles at hρ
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
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl | rfl
    · simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨by linarith, by norm_num, by linarith, by linarith⟩
    · simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
      refine ⟨by linarith, by norm_num, by linarith, by linarith⟩
    · simp only [Complex.one_re, Complex.one_im]
      exact ⟨by linarith, by norm_num, by linarith, by linarith⟩

/-- Each principal part is continuous on the rectangle minus its pole. -/
theorem zetaPerronPrincipalPart_continuousOn (x : ℝ) (T : ℝ)
    {M : ℕ} {ρ : ℂ} (_hρ : ρ ∈ zetaPerronPoles M T) :
    ContinuousOn (zetaPerronPrincipalPart x T ρ)
      ((Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) \ {ρ}) := by
  have hne : ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) \ {ρ},
      z - ρ ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr (fun h => hz.2 (Set.mem_singleton_iff.mpr h))
  unfold zetaPerronPrincipalPart
  exact ContinuousOn.mul continuousOn_const
    (ContinuousOn.zpow₀ (continuous_sub_right ρ).continuousOn (-1)
      (fun z hz => Or.inl (hne z hz)))

/-- The boundary integral of one principal part is `2πi` times its
residue (single-pole computation `boundary_rect_inv_sub_eq_two_pi_I`). -/
theorem zetaPerronPrincipalPart_boundary_integral (x : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 1 ≤ T) {ρ : ℂ} (hρ : ρ ∈ zetaPerronPoles M T) :
    (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        zetaPerronPrincipalPart x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
          zetaPerronPrincipalPart x T ρ ((σ : ℂ) + T * Complex.I))
      + Complex.I • (∫ t : ℝ in -T..T,
          zetaPerronPrincipalPart x T ρ (((2 : ℝ) : ℂ) + t * Complex.I))
      - Complex.I • (∫ t : ℝ in -T..T,
          zetaPerronPrincipalPart x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I))
      = 2 * Real.pi * Complex.I * zetaPerronResidue x T ρ := by
  obtain ⟨hre1, hre2, him1, him2⟩ := zetaPerronPoles_interior hM hT hρ
  have h1 := boundary_rect_inv_sub_eq_two_pi_I (a := -(M + 1 / 2 : ℝ)) (b := 2)
    (y₁ := -T) (y₂ := T) ⟨hre1, hre2⟩ ⟨him1, him2⟩
  simp only [smul_eq_mul] at h1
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
  have ebot : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        zetaPerronPrincipalPart x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      = zetaPerronResidue x T ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-1 : ℤ))) := by
    have hpt : ∀ σ ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2,
        zetaPerronPrincipalPart x T ρ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
          = zetaPerronResidue x T ρ
              * (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - ρ) ^ (-1 : ℤ)) := by
      intro σ _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_const_mul]
  have etop : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        zetaPerronPrincipalPart x T ρ ((σ : ℂ) + T * Complex.I))
      = zetaPerronResidue x T ρ
          * (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
              (((σ : ℂ) + T * Complex.I - ρ) ^ (-1 : ℤ))) := by
    have hpt : ∀ σ ∈ Set.uIcc (-(M + 1 / 2 : ℝ)) 2,
        zetaPerronPrincipalPart x T ρ ((σ : ℂ) + T * Complex.I)
          = zetaPerronResidue x T ρ * (((σ : ℂ) + T * Complex.I - ρ) ^ (-1 : ℤ)) := by
      intro σ _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_const_mul]
  have eright : (∫ t : ℝ in -T..T,
        zetaPerronPrincipalPart x T ρ (((2 : ℝ) : ℂ) + t * Complex.I))
      = zetaPerronResidue x T ρ
          * (∫ t : ℝ in -T..T, ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ))) := by
    have hpt : ∀ t ∈ Set.uIcc (-T) T,
        zetaPerronPrincipalPart x T ρ (((2 : ℝ) : ℂ) + t * Complex.I)
          = zetaPerronResidue x T ρ * ((((2 : ℝ) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)) := by
      intro t _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_const_mul]
  have eleft : (∫ t : ℝ in -T..T,
        zetaPerronPrincipalPart x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I))
      = zetaPerronResidue x T ρ
          * (∫ t : ℝ in -T..T,
              (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ))) := by
    have hpt : ∀ t ∈ Set.uIcc (-T) T,
        zetaPerronPrincipalPart x T ρ ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I)
          = zetaPerronResidue x T ρ
              * (((((-((M + 1 / 2 : ℝ)) : ℝ)) : ℂ) + t * Complex.I - ρ) ^ (-1 : ℤ)) := by
      intro t _
      rfl
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_const_mul]
  rw [ebot, etop, eright, eleft, smul_eq_mul, smul_eq_mul]
  simp only [zpow_neg_one]
  linear_combination zetaPerronResidue x T ρ * h1

/-- The residue at `s = 1` is `x/2`. -/
theorem zetaPerronResidue_at_one (x : ℝ) (T : ℝ) :
    zetaPerronResidue x T 1 = (x : ℂ) / 2 := by
  unfold zetaPerronResidue
  rw [ite_eq_left rfl]

/-- The residue at `s = 0` is `-(ζ'/ζ)(0)`. -/
theorem zetaPerronResidue_at_zero (x : ℝ) (T : ℝ) :
    zetaPerronResidue x T 0
      = -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0) := by
  unfold zetaPerronResidue
  rw [ite_eq_right (by norm_num : (0 : ℂ) ≠ 1), ite_eq_left rfl]

/-- The residue at `s = -1` is `(ζ'/ζ)(-1)/x`. -/
theorem zetaPerronResidue_at_neg_one (x : ℝ) (T : ℝ) :
    zetaPerronResidue x T (-1)
      = (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ) := by
  unfold zetaPerronResidue
  rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1),
    ite_eq_right (by norm_num : (-1 : ℂ) ≠ 0), ite_eq_left rfl]

/-- The residue at a nontrivial zero is `-zeroSumMultTerm`. -/
theorem zetaPerronResidue_at_nontrivialZero (x : ℝ) (T : ℝ)
    {ρ₀ : LZeros (1 : DirichletCharacter ℂ 1)} (_hρ₀ : ρ₀ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T) :
    zetaPerronResidue x T ρ₀.1 = -zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ₀ := by
  obtain ⟨-, hre0, hre1⟩ := ρ₀.2
  have hne1 : ρ₀.1 ≠ 1 := by
    intro h
    have hre : ρ₀.1.re = 1 := by rw [h]; simp
    linarith
  have hne0 : ρ₀.1 ≠ 0 := by
    intro h
    have hre : ρ₀.1.re = 0 := by rw [h]; simp
    linarith
  have hnem1 : ρ₀.1 ≠ -1 := by
    intro h
    have hre : ρ₀.1.re = -1 := by rw [h]; simp
    linarith
  have hex : ∃ ρ₁ : LZeros (1 : DirichletCharacter ℂ 1), ρ₁.1 = ρ₀.1 := ⟨ρ₀, rfl⟩
  unfold zetaPerronResidue
  rw [ite_eq_right hne1, ite_eq_right hne0, ite_eq_right hnem1, dite_eq_left hex]
  have hchoose : Classical.choose hex = ρ₀ := Subtype.ext (Classical.choose_spec hex)
  rw [hchoose]

/-- Every trivial pole has real part `≤ -2`. -/
theorem zetaPerronTrivialPoles_re_le {M : ℕ}
    {ρ : ℂ} (hρ : ρ ∈ zetaPerronTrivialPoles M) : ρ.re ≤ -2 := by
  unfold zetaPerronTrivialPoles at hρ
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
  rw [Finset.mem_Icc] at hk
  have hρeq : (-(2 * (k : ℤ)) : ℂ) = ((-2 * (k : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hρeq]
  simp only [Complex.ofReal_re]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  linarith

/-- The residue at a trivial pole is the uniform formula
`-(x^ρ)/(ρ(ρ+1))`. -/
theorem zetaPerronResidue_of_mem_trivialPoles (x : ℝ) (T : ℝ)
    {M : ℕ} {ρ : ℂ} (hρ : ρ ∈ zetaPerronTrivialPoles M) :
    zetaPerronResidue x T ρ = -((x : ℂ) ^ ρ) / (ρ * (ρ + 1)) := by
  have hre := zetaPerronTrivialPoles_re_le hρ
  have hne1 : ρ ≠ 1 := by
    intro h
    have hre' : ρ.re = 1 := by rw [h]; simp
    linarith
  have hne0 : ρ ≠ 0 := by
    intro h
    have hre' : ρ.re = 0 := by rw [h]; simp
    linarith
  have hnem1 : ρ ≠ -1 := by
    intro h
    have hre' : ρ.re = -1 := by rw [h]; simp
    linarith
  have hnex : ¬ ∃ ρ₀ : LZeros (1 : DirichletCharacter ℂ 1), ρ₀.1 = ρ := by
    rintro ⟨ρ₀, hρ₀⟩
    obtain ⟨-, hre0, -⟩ := ρ₀.2
    rw [hρ₀] at hre0
    linarith
  unfold zetaPerronResidue
  rw [ite_eq_right hne1, ite_eq_right hne0, ite_eq_right hnem1, dite_eq_right hnex]

/-- At a trivial zero `-2k` (`k ≥ 1`) the uniform formula is
`trivialZeroTerm 1 x k`. -/
theorem zetaPerronResidue_trivialZeroTerm_even {x : ℝ}
    (_hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    zetaPerronResidue x T (-(2 * (k : ℤ)) : ℂ)
      = trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k := by
  have hmem : (-(2 * (k : ℤ)) : ℂ) ∈ zetaPerronTrivialPoles (2 * k) := by
    unfold zetaPerronTrivialPoles
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  rw [zetaPerronResidue_of_mem_trivialPoles x T hmem]
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) = 1 := even_one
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

/-- The residue sum over all poles is `x/2 + zetaArchimedeanResidue −
the multiplicity-weighted finite zero sum`. -/
theorem zetaPerronResidue_sum (x : ℝ) (hx : 1 ≤ x)
    {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (_hT : 1 ≤ T) :
    ∑ ρ ∈ zetaPerronPoles M T, zetaPerronResidue x T ρ
      = (x : ℂ) / 2 + zetaArchimedeanResidue x M
        - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T,
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ := by
  have hdisjAB : Disjoint ((zerosInRect (1 : DirichletCharacter ℂ 1) T).image
        (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1))
      (zetaPerronTrivialPoles M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨ρ₀, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, hre0, -⟩ := ρ₀.2
    have hre := zetaPerronTrivialPoles_re_le hb
    linarith
  have hdisjAC : Disjoint ((zerosInRect (1 : DirichletCharacter ℂ 1) T).image
        (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1))
      ({0, -1, 1} : Finset ℂ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨ρ₀, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨-, hre0, hre1⟩ := ρ₀.2
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h0 | h1 | h2
    · rw [h0] at hre0
      simp only [Complex.zero_re] at hre0
      linarith
    · rw [h1] at hre0
      simp only [Complex.neg_re, Complex.one_re] at hre0
      linarith
    · rw [h2] at hre1
      simp only [Complex.one_re] at hre1
      linarith
  have hdisjBC : Disjoint (zetaPerronTrivialPoles M) ({0, -1, 1} : Finset ℂ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hre := zetaPerronTrivialPoles_re_le ha
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with h0 | h1 | h2
    · rw [h0] at hre
      simp only [Complex.zero_re] at hre
      linarith
    · rw [h1] at hre
      simp only [Complex.neg_re, Complex.one_re] at hre
      linarith
    · rw [h2] at hre
      simp only [Complex.one_re] at hre
      linarith
  have hdisjABC : Disjoint
      ((zerosInRect (1 : DirichletCharacter ℂ 1) T).image
          (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1)
        ∪ zetaPerronTrivialPoles M)
      ({0, -1, 1} : Finset ℂ) :=
    Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩
  have hsumA : ∑ ρ ∈ (zerosInRect (1 : DirichletCharacter ℂ 1) T).image
        (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1),
        zetaPerronResidue x T ρ
      = -∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T,
          zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ := by
    calc ∑ ρ ∈ (zerosInRect (1 : DirichletCharacter ℂ 1) T).image
            (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1),
            zetaPerronResidue x T ρ
        = ∑ ρ₀ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T,
            -zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ₀ := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          exact Finset.sum_congr rfl
            (fun ρ₀ hρ₀ => zetaPerronResidue_at_nontrivialZero x T hρ₀)
      _ = -∑ ρ₀ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T,
            zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ₀ := by
          rw [Finset.sum_neg_distrib]
  have h0 : trivialZeroTerm (1 : DirichletCharacter ℂ 1) x 0 = 0 := by
    simp [trivialZeroTerm]
  have hrange : ∑ k ∈ Finset.range (M / 2 + 1),
        trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k
      = ∑ k ∈ Finset.Icc 1 (M / 2), trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k := by
    have hsplit : Finset.range (M / 2 + 1) = {0} ∪ Finset.Icc 1 (M / 2) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (M / 2)) :=
      Finset.disjoint_singleton_left.mpr (fun h => by
        rw [Finset.mem_Icc] at h; omega)
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, h0, zero_add]
  have hsumB :
      ∑ ρ ∈ zetaPerronTrivialPoles M, zetaPerronResidue x T ρ
        = ∑ k ∈ Finset.range (M / 2 + 1),
            trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k := by
    rw [zetaPerronTrivialPoles, Finset.sum_image (fun a _ b _ h => by
      have h2 : (-(2 * (a : ℤ)) : ℤ) = -(2 * (b : ℤ)) := by exact_mod_cast h
      omega), hrange]
    exact Finset.sum_congr rfl (fun k hk =>
      zetaPerronResidue_trivialZeroTerm_even hx (Finset.mem_Icc.mp hk).1 T)
  have h01 : (0 : ℂ) ∉ ({-1, 1} : Finset ℂ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> norm_num at h
  have hm1 : (-1 : ℂ) ∉ ({1} : Finset ℂ) := by
    intro h
    rw [Finset.mem_singleton] at h
    norm_num at h
  have hsumC : ∑ ρ ∈ ({0, -1, 1} : Finset ℂ), zetaPerronResidue x T ρ
      = zetaPerronResidue x T 0 + zetaPerronResidue x T (-1)
        + zetaPerronResidue x T 1 := by
    rw [Finset.sum_insert h01, Finset.sum_insert hm1,
      Finset.sum_singleton, add_assoc]
  have htot : ∑ ρ ∈ zetaPerronPoles M T, zetaPerronResidue x T ρ
      = (∑ ρ ∈ (zerosInRect (1 : DirichletCharacter ℂ 1) T).image
            (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) => ρ.1),
            zetaPerronResidue x T ρ)
        + (∑ ρ ∈ zetaPerronTrivialPoles M, zetaPerronResidue x T ρ)
        + ∑ ρ ∈ ({0, -1, 1} : Finset ℂ), zetaPerronResidue x T ρ := by
    unfold zetaPerronPoles
    rw [Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
  rw [htot, hsumA, hsumB, hsumC, zetaPerronResidue_at_zero x T,
    zetaPerronResidue_at_neg_one x T, zetaPerronResidue_at_one x T]
  unfold zetaArchimedeanResidue
  ring

/-! ## F1-ζ: the completed function and the trivial-zero classification for ζ -/

/-- The completed ζ-function does not vanish for `Re s ≤ 0`, `s ≠ 0`:
via the functional equation `completedRiemannZeta_one_sub` and
nonvanishing at `Re ≥ 1` (`Gammaℝ ≠ 0`, `ζ ≠ 0` there). -/
theorem completedLFunction_one_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0)
    (hs0 : s ≠ 0) :
    DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  have h1s : (1 : ℝ) ≤ (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h1s0 : (1 - s) ≠ 0 := by
    intro h
    have hre : (1 - s).re = 0 := by rw [h]; simp
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have h1s1 : (1 - s) ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
  have hγ : Complex.Gammaℝ (1 - s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by
      simp only [Complex.sub_re, Complex.one_re]
      linarith)
  have hζ : riemannZeta (1 - s) ≠ 0 := by
    have h := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ 1) (Or.inr h1s1) h1s
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hΛ : completedRiemannZeta (1 - s)
      = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) := by
    have hdef := riemannZeta_def_of_ne_zero h1s0
    rw [eq_div_iff hγ] at hdef
    rw [← hdef, mul_comm]
  rw [DirichletCharacter.completedLFunction_modOne_eq, ← completedRiemannZeta_one_sub,
    hΛ]
  exact mul_ne_zero hγ hζ

/-- ζ is nonzero at `Re s ≤ 0` off the trivial zeros `-2n`. -/
theorem riemannZeta_ne_zero_of_re_nonpos_of_not_trivial {s : ℂ} (hs : s.re ≤ 0)
    (hnot : ∀ n : ℕ, s ≠ -((2 * n : ℕ) : ℂ)) :
    riemannZeta s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [riemannZeta_zero]
    norm_num
  · have hγ : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
      gammaFactor_ne_zero_of_even even_one hnot
    have hξ : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
      completedLFunction_one_ne_zero_of_re_nonpos hs hs0
    rw [completedLFunction_eq_mul_gammaFactor (1 : DirichletCharacter ℂ 1)
      (Or.inl hs0) hγ] at hξ
    rw [DirichletCharacter.LFunction_modOne_eq] at hξ
    intro hL
    exact hξ (by rw [hL, zero_mul])

/-- ζ vanishes at the trivial zeros `-2n`, `n ≥ 1` (via
`LFunction_eq_completed_div_gammaFactor`, which holds at the gamma poles). -/
theorem riemannZeta_eq_zero_of_trivial (n : ℕ) (hn : 0 < n) :
    riemannZeta (-((2 * n : ℕ) : ℂ)) = 0 := by
  have hs0 : (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    rw [ne_eq, neg_eq_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hγ : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1)
      (-((2 * n : ℕ) : ℂ)) = 0 := by
    rw [gammaFactor_eq_zero_iff_of_even even_one]
    exact ⟨n, rfl⟩
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    (1 : DirichletCharacter ℂ 1) (-((2 * n : ℕ) : ℂ)) (Or.inl hs0)
  rw [hγ, div_zero] at h
  rwa [DirichletCharacter.LFunction_modOne_eq] at h

/-- ζ has a simple zero at each trivial zero `-2n`, `n ≥ 1` (adaptation
of TrivialZeros F1d: the gamma-factor local form is reused, the
completed function is `completedRiemannZeta`, whose nonvanishing at
`s₀` is the FE argument above; `s₀ ≠ 0` replaces `N ≠ 1`). -/
theorem analyticOrderAt_LFunction_one_trivial (n : ℕ) (hn : 0 < n) :
    analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
        (-((2 * n : ℕ) : ℂ)) = ((1 : ℕ) : ℕ∞) := by
  have hs0 : (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    rw [ne_eq, neg_eq_zero]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hs1 : (-((2 * n : ℕ) : ℂ)) ≠ 1 := by
    intro h
    have hre : (-((2 * n : ℕ) : ℂ)).re = 1 := by rw [h]; simp
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨η, hηA, hη0, hηeq⟩ :=
    gammaFactor_inv_eventuallyEq_mul_even (χ := (1 : DirichletCharacter ℂ 1)) even_one n
  have hξA : AnalyticAt ℂ
      (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1))
      (-((2 * n : ℕ) : ℂ)) := by
    rw [DirichletCharacter.completedLFunction_modOne_eq]
    have hD : DifferentiableOn ℂ completedRiemannZeta
        (Metric.ball (-((2 * n : ℕ) : ℂ)) 1) := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have hs0' : s ≠ 0 := by
        intro h0
        rw [h0] at hs
        have hnorm : ‖(0 : ℂ) - -((2 * n : ℕ) : ℂ)‖ = ((2 * n : ℕ) : ℝ) := by
          rw [zero_sub, norm_neg, norm_neg]
          exact Complex.norm_natCast _
        rw [hnorm] at hs
        have h2n : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
          exact_mod_cast (show (2 : ℕ) ≤ 2 * n by omega)
        linarith
      have hs1' : s ≠ 1 := by
        intro h1
        rw [h1] at hs
        have hnorm : ‖(1 : ℂ) - -((2 * n : ℕ) : ℂ)‖ = ((2 * n + 1 : ℕ) : ℝ) := by
          have e : (1 : ℂ) - -((2 * n : ℕ) : ℂ) = (((2 * n + 1 : ℕ)) : ℂ) := by
            push_cast
            ring
          rw [e]
          exact Complex.norm_natCast _
        rw [hnorm] at hs
        have h3n : (3 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (3 : ℕ) ≤ 2 * n + 1 by omega)
        linarith
      exact (differentiableAt_completedZeta hs0' hs1').differentiableWithinAt
    exact hD.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hξ0 : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1)
      (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    apply completedLFunction_one_ne_zero_of_re_nonpos _ hs0
    simp only [Complex.neg_re, Complex.natCast_re]
    have hnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by positivity
    linarith
  have hgA : AnalyticAt ℂ
      (fun s => DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s * η s)
      (-((2 * n : ℕ) : ℂ)) :=
    hξA.mul hηA
  have hg0 : (fun s => DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s
        * η s) (-((2 * n : ℕ) : ℂ)) ≠ 0 := by
    show DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1)
        (-((2 * n : ℕ) : ℂ)) * η (-((2 * n : ℕ) : ℂ)) ≠ 0
    exact mul_ne_zero hξ0 hη0
  have hloc : ∀ᶠ z in 𝓝 (-((2 * n : ℕ) : ℂ)),
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z
        = (z - -((2 * n : ℕ) : ℂ))
          * (DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) z * η z) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hηeq
    refine Metric.eventually_nhds_iff_ball.mpr ⟨min ε 1, lt_min hε one_pos,
      fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzε : z ∈ Metric.ball (-((2 * n : ℕ) : ℂ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hz (min_le_left ε 1)
    have hψ : (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) z)⁻¹
        = (z - -((2 * n : ℕ) : ℂ)) * η z :=
      hball z hzε
    by_cases hzs : z = -((2 * n : ℕ) : ℂ)
    · subst hzs
      rw [DirichletCharacter.LFunction_modOne_eq,
        riemannZeta_eq_zero_of_trivial n hn]
      simp
    · have hz0 : z ≠ 0 := by
        intro h0
        rw [h0] at hz
        have hnorm : ‖(0 : ℂ) - -((2 * n : ℕ) : ℂ)‖ = ((2 * n : ℕ) : ℝ) := by
          rw [zero_sub, norm_neg, norm_neg]
          exact Complex.norm_natCast _
        have h2n : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
          have : (2 : ℕ) ≤ 2 * n := by omega
          exact_mod_cast this
        have hz1 : ‖(0 : ℂ) - -((2 * n : ℕ) : ℂ)‖ < 1 :=
          lt_of_lt_of_le hz (min_le_right ε 1)
        rw [hnorm] at hz1
        linarith
      have hγ : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) z ≠ 0 := by
        rw [Ne, gammaFactor_eq_zero_iff_of_even even_one]
        push Not
        intro m hm
        apply hzs
        have hre : |(z - -((2 * n : ℕ) : ℂ)).re| ≤ ‖z - -((2 * n : ℕ) : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hreeq : (z - -((2 * n : ℕ) : ℂ)).re = 2 * ((n : ℝ) - (m : ℝ)) := by
          rw [hm]
          simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
          push_cast
          ring
        rw [hreeq] at hre
        have hz1 : ‖z - -((2 * n : ℕ) : ℂ)‖ < 1 := lt_of_lt_of_le hz (min_le_right ε 1)
        have hlt : |(2:ℝ) * ((n:ℝ) - (m:ℝ))| < 1 := lt_of_le_of_lt hre hz1
        rw [abs_mul] at hlt
        have h2abs : |(2:ℝ)| = 2 := by norm_num
        rw [h2abs] at hlt
        have hnm : n = m := by
          by_contra hne
          have hlt2 : |(n:ℝ) - (m:ℝ)| < 1 / 2 := by linarith
          have hge : (1:ℝ) ≤ |(n:ℝ) - (m:ℝ)| := by
            rcases lt_or_gt_of_ne hne with h | h
            · have hle : (n:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast h
              rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ) - (n:ℝ))]
              linarith
            · have hle : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ) - (m:ℝ))]
              linarith
          linarith
        subst hnm
        exact hm
      have hξ : DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) z
          = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z
            * DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) z :=
        completedLFunction_eq_mul_gammaFactor (1 : DirichletCharacter ℂ 1)
          (Or.inl hz0) hγ
      have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z
          = DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) z
            * (DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) z)⁻¹ := by
        rw [hξ, mul_inv_cancel_right₀ hγ]
      rw [hL, hψ]
      ring
  have hLfA : AnalyticAt ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))
      (-((2 * n : ℕ) : ℂ)) := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact analyticOn_riemannZeta _ (Set.mem_compl_singleton_iff.mpr hs1)
  exact (hLfA.analyticOrderAt_eq_natCast (n := 1)).mpr
    ⟨fun s => DirichletCharacter.completedLFunction (1 : DirichletCharacter ℂ 1) s * η s,
      hgA, hg0, by
      filter_upwards [hloc] with z hz
      rw [pow_one, smul_eq_mul]
      exact hz⟩

/-- At a nontrivial ζ-zero, the analytic order of `L(s, 1)` is a positive
finite natural number `m`, and the divisor multiplicity is exactly `m`
(adaptation of the TrivialZeros F2 bridge: finiteness via the identity
principle for the entire `zetaPoleRemoved`, against `ζ(2) = π²/6 ≠ 0` —
the χ ≠ 1 ball argument about `2` fails here because the ball contains
`s = 1`, where ζ is not analytic). -/
theorem analyticOrderAt_LFunction_one_nontrivialZero
    (ρ₀ : LZeros (1 : DirichletCharacter ℂ 1)) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ₀.1
        = (m : ℕ∞) ∧ LZeroMultiplicity (1 : DirichletCharacter ℂ 1) ρ₀.1 = (m : ℤ) := by
  have hρ1 : ρ₀.1 ≠ 1 := by
    intro h
    have hre1 := ρ₀.2.2
    rw [h] at hre1
    simp at hre1
  have hAζ : AnalyticAt ℂ riemannZeta ρ₀.1 :=
    analyticOn_riemannZeta ρ₀.1 (Set.mem_compl_singleton_iff.mpr hρ1)
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ₀.1 := by
    rwa [DirichletCharacter.LFunction_modOne_eq]
  have hzero : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ₀.1 = 0 := ρ₀.2.1
  have hne0 : analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ₀.1 ≠ 0 :=
    hA.analyticOrderAt_ne_zero.mpr hzero
  have hEq : zetaPoleRemoved =ᶠ[𝓝 ρ₀.1] (fun s : ℂ => s - 1) * riemannZeta := by
    show ∀ᶠ s in 𝓝 ρ₀.1, zetaPoleRemoved s = ((fun s : ℂ => s - 1) * riemannZeta) s
    rw [Metric.eventually_nhds_iff_ball]
    refine ⟨‖ρ₀.1 - 1‖, norm_pos_iff.mpr (sub_ne_zero.mpr hρ1), fun s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs1 : s ≠ 1 := by
      intro h1
      have h2 : ‖s - ρ₀.1‖ = ‖ρ₀.1 - 1‖ := by rw [h1]; exact norm_sub_rev _ _
      have hpos : (0 : ℝ) < ‖ρ₀.1 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ1)
      linarith
    exact zetaPoleRemoved_eq_of_ne_one hs1
  have hord : analyticOrderAt riemannZeta ρ₀.1 = analyticOrderAt zetaPoleRemoved ρ₀.1 := by
    have h0 : analyticOrderAt (fun s : ℂ => s - 1) ρ₀.1 = 0 :=
      ((by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ₀.1).analyticOrderAt_eq_zero).mpr
        (sub_ne_zero.mpr hρ1)
    calc analyticOrderAt riemannZeta ρ₀.1
        = 0 + analyticOrderAt riemannZeta ρ₀.1 := by rw [zero_add]
      _ = analyticOrderAt (fun s : ℂ => s - 1) ρ₀.1 + analyticOrderAt riemannZeta ρ₀.1 := by
          rw [h0]
      _ = analyticOrderAt ((fun s : ℂ => s - 1) * riemannZeta) ρ₀.1 :=
          (analyticOrderAt_mul (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ₀.1)
            hAζ).symm
      _ = analyticOrderAt zetaPoleRemoved ρ₀.1 := (analyticOrderAt_congr hEq).symm
  have hmod : analyticOrderAt riemannZeta ρ₀.1
      = analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ₀.1 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  have htop : analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ₀.1 ≠ ⊤ := by
    intro htop
    have htop' : analyticOrderAt zetaPoleRemoved ρ₀.1 = ⊤ := by
      rw [← hord, hmod]
      exact htop
    rw [analyticOrderAt_eq_top] at htop'
    have hAball : AnalyticOnNhd ℂ zetaPoleRemoved
        (Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)) := by
      intro x _
      exact Differentiable.analyticAt differentiable_zetaPoleRemoved x
    have hρball : ρ₀.1 ∈ Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (lt_add_one _).le
    have hfreq : ∃ᶠ z in 𝓝[≠] ρ₀.1, zetaPoleRemoved z = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds htop').frequently
    have hEq2 : Set.EqOn zetaPoleRemoved 0 (Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)) :=
      hAball.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1)).isPreconnected hρball hfreq
    have h2 : zetaPoleRemoved 2 = 0 := by
      have h2mem : (2 : ℂ) ∈ Metric.closedBall (2 : ℂ) (‖ρ₀.1 - 2‖ + 1) := by
        rw [Metric.mem_closedBall, dist_self]
        exact add_nonneg (norm_nonneg _) zero_le_one
      exact hEq2 h2mem
    have h2ne : zetaPoleRemoved 2 ≠ 0 := by
      rw [zetaPoleRemoved_eq_of_ne_one (by norm_num : (2 : ℂ) ≠ 1), riemannZeta_two]
      norm_num
    exact h2ne h2
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply hne0
      rw [← hm, h]
      exact Nat.cast_zero
    · exact h
  refine ⟨m, hmpos, hm.symm, ?_⟩
  have hρball2 : ρ₀.1 ∈ Metric.closedBall (2 + ρ₀.1.im * Complex.I) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : ρ₀.1 - (2 + ρ₀.1.im * Complex.I) = ((ρ₀.1.re - 2 : ℝ) : ℂ) := by
      rw [Complex.ext_iff]
      constructor <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |ρ₀.1.re - 2| = 2 - ρ₀.1.re := by
      rw [abs_of_nonpos (by linarith [ρ₀.2.2.2])]
      ring
    rw [h2]
    linarith [ρ₀.2.2.1]
  rw [zetaLZeroMultiplicity_eq_divisor_ball (ρ := ρ₀.1) ρ₀.2,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun x _ => Differentiable.analyticAt differentiable_zetaPoleRemoved x) hρball2,
    ← hord, hmod, ← hm]
  simp only [ENat.map, WithTop.map_coe, WithTop.untop₀_coe]

/-! ## F2-ζ: local factorizations at each pole kind -/

/-- The log-derivative `(ζ'/ζ)` is analytic at a point where `ζ ≠ 0`
(and `≠ 1`). -/
theorem analyticAt_logDeriv_zeta {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ ≠ 0) :
    AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) ρ := by
  have hA : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρ1)
  have hL' : riemannZeta ρ ≠ 0 := by
    rwa [DirichletCharacter.LFunction_modOne_eq] at hL
  have heq : (fun z => deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z)
      = fun z => deriv riemannZeta z / riemannZeta z := by
    funext z
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [heq]
  exact hA.deriv.div hA hL'

/-- `ζ(0) ≠ 0` (in fact `ζ(0) = -1/2`). -/
theorem zeta_ne_zero_zero :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0 ≠ 0 := by
  rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_zero]
  norm_num

/-- `ζ(-1) ≠ 0` (from the Re ≤ 0 classification; `-1` is not a trivial zero). -/
theorem zeta_ne_zero_neg_one :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1) ≠ 0 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  apply riemannZeta_ne_zero_of_re_nonpos_of_not_trivial (by simp)
  intro n h
  have hre : (-1 : ℂ).re = (-((2 * n : ℕ) : ℂ)).re := by rw [h]
  simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
  have h2 : 2 * n = 1 := by
    exact_mod_cast (show ((2 * n : ℕ) : ℝ) = 1 by linarith)
  omega

/-- Unified simple-pole factorization at ζ: at `ρ ≠ 0, -1, 1` where ζ has
a zero of order `m ≥ 1`, with the residue matching `-m * K ρ`, the ζ
Perron integrand minus its principal part agrees off `ρ` with a function
differentiable at `ρ` (mirror of `poleFactor_simple`, with the
ζ log-derivative correction from `riemannZeta`). -/
theorem poleFactor_simple_zeta {x : ℝ} (hx : 1 ≤ x)
    (T : ℝ) {ρ : ℂ} {m : ℕ} (hm : 0 < m)
    (hord : analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ = (m : ℕ∞))
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ -1) (hρone : ρ ≠ 1)
    (hres : zetaPerronResidue x T ρ = -(m : ℂ) * perronKernel x ρ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T ρ z)
        =ᶠ[𝓝[≠] ρ] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hρ1' : ρ + 1 ≠ 0 := by
    intro h
    apply hρ1
    linear_combination h
  have hLA : AnalyticAt ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρone)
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
  have hLL : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z
      = h₁ z + (m : ℂ) / (z - ρ) := by
    rw [sub_eq_iff_eq_add] at hz
    exact hz
  rw [perronIntegrand_eq_neg_mul_kernel, hLL]
  unfold zetaPerronPrincipalPart
  rw [hres, zpow_neg_one]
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

/-- The per-pole factorization at a nontrivial zero `ρ₀` in the
rectangle: the order `m` comes from the ζ bridge, the residue from
`zetaPerronResidue_at_nontrivialZero`. -/
theorem poleFactor_nontrivialZero_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ)
    {ρ₀ : LZeros (1 : DirichletCharacter ℂ 1)}
    (hρ₀ : ρ₀ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ₀.1 ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T ρ₀.1 z)
        =ᶠ[𝓝[≠] ρ₀.1] h := by
  obtain ⟨m, hmpos, hord, hmult⟩ :=
    analyticOrderAt_LFunction_one_nontrivialZero ρ₀
  obtain ⟨-, hre0, hre1⟩ := ρ₀.2
  have hρ0 : ρ₀.1 ≠ 0 := by
    intro h
    have hre : ρ₀.1.re = 0 := by rw [h]; simp
    linarith
  have hρ1 : ρ₀.1 ≠ -1 := by
    intro h
    have hre : ρ₀.1.re = -1 := by rw [h]; simp
    linarith
  have hρone : ρ₀.1 ≠ 1 := by
    intro h
    have hre : ρ₀.1.re = 1 := by rw [h]; simp
    linarith
  have hres : zetaPerronResidue x T ρ₀.1
      = -(m : ℂ) * perronKernel x ρ₀.1 := by
    rw [zetaPerronResidue_at_nontrivialZero x T hρ₀]
    unfold zeroSumMultTerm perronKernel
    rw [hmult]
    push_cast
    ring
  exact poleFactor_simple_zeta hx T hmpos hord hρ0 hρ1 hρone hres

/-- The per-pole factorization at a trivial zero `-2k`, `k ≥ 1`:
order `1` (F1-ζ), residue the uniform trivial-zero formula. -/
theorem poleFactor_trivial_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-(2 * (k : ℤ)) : ℂ) ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T (-(2 * (k : ℤ)) : ℂ) z)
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
  have hρone : (-(2 * (k : ℤ)) : ℂ) ≠ 1 := by
    intro h
    rw [hρeq] at h
    have hre : (-(((2 * k : ℕ)) : ℂ)).re = 1 := by rw [h]; simp
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hnn : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
    linarith
  have hmem : (-(2 * (k : ℤ)) : ℂ) ∈ zetaPerronTrivialPoles (2 * k) := by
    unfold zetaPerronTrivialPoles
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, rfl⟩
  have hres : zetaPerronResidue x T (-(2 * (k : ℤ)) : ℂ)
      = -((1 : ℕ) : ℂ) * perronKernel x (-(2 * (k : ℤ)) : ℂ) := by
    rw [zetaPerronResidue_of_mem_trivialPoles x T hmem]
    unfold perronKernel
    simp only [neg_div, Nat.cast_one, neg_one_mul]
  have hord := analyticOrderAt_LFunction_one_trivial k hk
  rw [← hρeq] at hord
  exact poleFactor_simple_zeta hx T (by norm_num : 0 < 1) hord hρ0 hρ1 hρone hres

/-- The per-pole factorization at `s = 0` for ζ: ζ is nonzero there, so
the only pole is the kernel's; `f - pp 0 = -dslope (H·A) 0` with
`A(z) = x^z/(z+1)` (mirror of `poleFactor_zero_of_odd`). -/
theorem poleFactor_zero_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 0 ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T 0 z)
        =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0 ≠ 0 :=
    zeta_ne_zero_zero
  have hHA : AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) 0 :=
    analyticAt_logDeriv_zeta (by norm_num) hL0
  have hAA : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ z / (z + 1)) 0 := by
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id.add analyticAt_const
    · simp
  have hprodA : AnalyticAt ℂ (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / (z + 1))) 0 :=
    hHA.mul hAA
  have hres : zetaPerronResidue x T 0
      = -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0) :=
    zetaPerronResidue_at_zero x T
  have hA0 : (x : ℂ) ^ (0 : ℂ) / (0 + 1) = 1 := by simp
  refine ⟨fun z => -dslope (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / (z + 1))) 0 z,
    (analyticAt_dslope hprodA).differentiableAt.neg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  have hzne : z - 0 ≠ 0 := sub_ne_zero.mpr hz0
  rw [perronIntegrand_eq_neg_mul_kernel]
  unfold zetaPerronPrincipalPart
  rw [hres, zpow_neg_one]
  simp only [sub_zero]
  have hK : perronKernel x z = ((x : ℂ) ^ z / (z + 1)) / z := by
    unfold perronKernel
    field_simp
  have hS2 : dslope (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / (z + 1))) 0 z
      = ((deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / (z + 1))
        - (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0) * ((x : ℂ) ^ (0 : ℂ) / (0 + 1))) / z := by
    rw [dslope_eq_div (F := fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / (z + 1)))
        (ρ := (0 : ℂ)) (z := z) hz0]
    simp only [sub_zero]
  rw [hK, hS2, hA0, mul_one]
  field_simp
  ring

/-- The per-pole factorization at `s = -1` for ζ: ζ is nonzero there, so
the only pole is the kernel's; `f - pp (-1) = -dslope (H·B) (-1)` with
`B(z) = x^z/z` (mirror of `poleFactor_neg_one_of_even`). -/
theorem poleFactor_neg_one_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h (-1) ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T (-1) z)
        =ᶠ[𝓝[≠] (-1 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hL1 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1) ≠ 0 :=
    zeta_ne_zero_neg_one
  have hHA : AnalyticAt ℂ (fun z => deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) (-1) :=
    analyticAt_logDeriv_zeta (by norm_num) hL1
  have hBA : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ z / z) (-1) := by
    apply AnalyticAt.div
    · exact (differentiable_id.const_cpow (Or.inl hxC)).analyticAt _
    · exact analyticAt_id
    · norm_num
  have hprodA : AnalyticAt ℂ (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / z)) (-1) :=
    hHA.mul hBA
  have hres : zetaPerronResidue x T (-1)
      = (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ) :=
    zetaPerronResidue_at_neg_one x T
  have hB1 : (x : ℂ) ^ (-1 : ℂ) / (-1) = -((x : ℂ))⁻¹ := by
    rw [Complex.cpow_neg_one, div_neg, div_one]
  refine ⟨fun z => -dslope (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / z)) (-1) z,
    (analyticAt_dslope hprodA).differentiableAt.neg, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z ≠ -1 := hz
  have hzne : z - (-1) ≠ 0 := sub_ne_zero.mpr hz1
  rw [perronIntegrand_eq_neg_mul_kernel]
  unfold zetaPerronPrincipalPart
  rw [hres, zpow_neg_one]
  have hK : perronKernel x z = ((x : ℂ) ^ z / z) / (z + 1) := by
    unfold perronKernel
    field_simp
  have hS2 : dslope (fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / z)) (-1) z
      = ((deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / z)
        - (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) * ((x : ℂ) ^ (-1 : ℂ) / (-1)))
        / (z - (-1)) := by
    rw [dslope_eq_div (F := fun z => (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z) * ((x : ℂ) ^ z / z))
        (ρ := (-1 : ℂ)) (z := z) hz1]
  rw [hK, hS2, hB1]
  by_cases hz0 : z = 0
  · subst hz0
    simp
    rw [div_eq_mul_inv]
  · have hu : z + 1 ≠ 0 := by simpa using hzne
    field_simp [hu, hz0]
    ring

/-- The per-pole factorization at `s = 1` for ζ: with `g = zetaPoleRemoved`
(entire, `g(1) = 1`) and `H = g'/g` analytic at 1, `(ζ'/ζ) = H - 1/(·-1)`
off 1 (ζ is nonzero near 1, from `riemannZeta_residue_one`), so
`f - pp 1 = dslope K 1 - H·K` with `K(1) = x/2`. -/
theorem poleFactor_one_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h 1 ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T 1 z)
        =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
  have hHA : AnalyticAt ℂ (fun z => deriv zetaPoleRemoved z / zetaPoleRemoved z) 1 :=
    (differentiable_zetaPoleRemoved.analyticAt 1).deriv.div
      (differentiable_zetaPoleRemoved.analyticAt 1)
      (by rw [zetaPoleRemoved_one]; norm_num)
  have hKA : AnalyticAt ℂ (perronKernel x) 1 :=
    analyticAt_perronKernel hx0 (by norm_num) (by norm_num)
  have hK1 : perronKernel x 1 = (x : ℂ) / 2 := by
    unfold perronKernel
    rw [Complex.cpow_one]
    norm_num
  have hgood : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), ‖(s - 1) * riemannZeta s - 1‖ < 1 / 2 := by
      have h := riemannZeta_residue_one.eventually
        (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      exact h.mono (fun s hs => by rwa [dist_eq_norm] at hs)
    filter_upwards [h1] with s hs
    intro hζ
    rw [hζ] at hs
    simp at hs
    norm_num at hs
  refine ⟨fun z => dslope (perronKernel x) 1 z
      - (deriv zetaPoleRemoved z / zetaPoleRemoved z) * perronKernel x z,
    (analyticAt_dslope hKA).differentiableAt.sub ((hHA.mul hKA).differentiableAt), ?_⟩
  filter_upwards [hgood, self_mem_nhdsWithin] with z hzζ hz1
  have hz1ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hderiv_g : deriv zetaPoleRemoved z
      = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have hEq : zetaPoleRemoved =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta u := by
      show ∀ᶠ u in 𝓝 z, zetaPoleRemoved u = (u - 1) * riemannZeta u
      rw [Metric.eventually_nhds_iff_ball]
      refine ⟨‖z - 1‖, norm_pos_iff.mpr hz1ne, fun u hu => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hu1 : u ≠ 1 := by
        intro h1
        have h2 : ‖u - z‖ = ‖z - 1‖ := by rw [h1]; exact norm_sub_rev _ _
        have hpos : (0 : ℝ) < ‖z - 1‖ := norm_pos_iff.mpr hz1ne
        linarith
      exact zetaPoleRemoved_eq_of_ne_one hu1
    have hmul : HasDerivAt (fun u : ℂ => (u - 1) * riemannZeta u)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
      ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
    rw [hEq.deriv_eq, hmul.deriv]
    simp
  have hlog : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) z
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z
      = deriv zetaPoleRemoved z / zetaPoleRemoved z - (1 : ℂ) / (z - 1) := by
    rw [DirichletCharacter.LFunction_modOne_eq, zetaPoleRemoved_eq_of_ne_one hz1, hderiv_g]
    field_simp
    ring
  rw [perronIntegrand_eq_neg_mul_kernel, hlog]
  unfold zetaPerronPrincipalPart
  rw [zetaPerronResidue_at_one x T, zpow_neg_one]
  have hK : perronKernel x z
      = perronKernel x 1 + (z - 1) * dslope (perronKernel x) 1 z := by
    have h := dslope_eq_div (F := perronKernel x) (ρ := (1 : ℂ)) (z := z) hz1
    have h2 : perronKernel x z - perronKernel x 1
        = dslope (perronKernel x) 1 z * (z - 1) :=
      (div_eq_iff hz1ne).mp h.symm
    linear_combination h2
  rw [hK, hK1]
  field_simp
  ring

/-- The per-pole factorization at every pole of the ζ rectangle. -/
theorem poleFactor_of_mem_zeta {x : ℝ} (hx : 1 ≤ x) (T : ℝ) {M : ℕ} {ρ : ℂ}
    (hρ : ρ ∈ zetaPerronPoles M T) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T ρ z)
        =ᶠ[𝓝[≠] ρ] h := by
  unfold zetaPerronPoles at hρ
  rcases Finset.mem_union.mp hρ with hρ | hρ
  · rcases Finset.mem_union.mp hρ with hρ | hρ
    · obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hρ
      exact poleFactor_nontrivialZero_zeta hx T hρ₀
    · unfold zetaPerronTrivialPoles at hρ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
      rw [Finset.mem_Icc] at hk
      exact poleFactor_trivial_zeta hx T hk.1
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl | rfl
    · exact poleFactor_zero_zeta hx T
    · exact poleFactor_neg_one_zeta hx T
    · exact poleFactor_one_zeta hx T

/-! ## F3-ζ: ζ does not vanish off the poles, and the assembly -/

/-- ζ does not vanish at a point of the closed rectangle that is not a
pole (`T` avoiding every zero ordinate): `Re ≤ 0` is the ζ classification
(trivial zeros in the rectangle are exactly the trivial poles, plus `0`);
`0 < Re < 1` is `LZeros` (the `|Im| < T` case lands in `zerosInRect`, the
`= T` case contradicts `havoid`); `Re ≥ 1` is Mathlib nonvanishing
(`z = 1` is itself a pole). -/
theorem LFunction_one_ne_zero_of_rect_not_pole {M : ℕ} {T : ℝ}
    (havoid : ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1), |ρ.1.im| ≠ T) {z : ℂ}
    (hre1 : -(M + 1 / 2 : ℝ) ≤ z.re) (hre2 : z.re ≤ 2)
    (him1 : -T ≤ z.im) (him2 : z.im ≤ T)
    (hz : z ∉ zetaPerronPoles M T) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z ≠ 0 := by
  intro hL
  apply hz
  unfold zetaPerronPoles
  by_cases hre0 : z.re ≤ 0
  · by_cases hz0 : z = 0
    · subst hz0
      exact Finset.mem_union_right _ (Finset.mem_insert_self 0 {-1, 1})
    · have hζ : riemannZeta z = 0 := by
        rwa [DirichletCharacter.LFunction_modOne_eq] at hL
      have hnot : ∃ n : ℕ, z = -((2 * n : ℕ) : ℂ) := by
        by_contra hcon
        push Not at hcon
        exact riemannZeta_ne_zero_of_re_nonpos_of_not_trivial hre0 hcon hζ
      obtain ⟨n, hn⟩ := hnot
      have hn0 : n ≠ 0 := by
        intro h
        subst h
        simp at hn
        exact hz0 hn
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hre2' : z.re = -((2 * n : ℕ) : ℝ) := by
        rw [hn]
        simp
      have hle : ((2 * n : ℕ) : ℝ) ≤ (M : ℝ) + 1 / 2 := by linarith
      have h2n : 2 * n ≤ M := by
        have hlt : ((2 * n : ℕ) : ℝ) < (M : ℝ) + 1 := by linarith
        have hlt' : 2 * n < M + 1 := by exact_mod_cast hlt
        omega
      have hmem : (-((2 * n : ℕ) : ℂ)) ∈ zetaPerronTrivialPoles M := by
        unfold zetaPerronTrivialPoles
        apply Finset.mem_image.mpr
        refine ⟨n, Finset.mem_Icc.mpr ⟨hn1, ?_⟩, ?_⟩
        · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
          omega
        · push_cast
          ring
      rw [← hn] at hmem
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
  · have hre0' : 0 < z.re := lt_of_not_ge hre0
    by_cases hre1' : z.re < 1
    · have hLZ : z ∈ LZeros (1 : DirichletCharacter ℂ 1) := ⟨hL, hre0', hre1'⟩
      have habs : |z.im| < T := by
        have hle : |z.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
        exact lt_of_le_of_ne hle (havoid ⟨z, hLZ⟩)
      have hmem : (⟨z, hLZ⟩ : LZeros (1 : DirichletCharacter ℂ 1))
          ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T := by
        rw [zerosInRect_mem]
        exact habs
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z, hLZ⟩, hmem, rfl⟩))
    · have hre1'' : 1 ≤ z.re := not_lt.mp hre1'
      by_cases hz1 : z = 1
      · subst hz1
        exact Finset.mem_union_right _ (by simp)
      · exact absurd hL (DirichletCharacter.LFunction_ne_zero_of_one_le_re
          (1 : DirichletCharacter ℂ 1) (Or.inr hz1) hre1'')

/-- The principal part at `σ` is differentiable wherever `z ≠ σ`. -/
theorem differentiableAt_zetaPerronPrincipalPart (x : ℝ) (T : ℝ) {σ z : ℂ} (hz : z ≠ σ) :
    DifferentiableAt ℂ (zetaPerronPrincipalPart x T σ) z := by
  unfold zetaPerronPrincipalPart
  exact (differentiableAt_const _).mul
    (DifferentiableAt.zpow ((differentiableAt_id).sub_const σ)
      (Or.inl (sub_ne_zero.mpr hz)))

/-- A finite sum of principal parts is differentiable at a point
different from every summand pole. -/
theorem differentiableAt_sum_zetaPerronPrincipalPart (x : ℝ) (T : ℝ) {s : Finset ℂ} {z : ℂ}
    (hz : ∀ σ ∈ s, σ ≠ z) :
    DifferentiableAt ℂ (fun w => ∑ σ ∈ s, zetaPerronPrincipalPart x T σ w) z :=
  DifferentiableAt.fun_sum (fun σ hσ =>
    differentiableAt_zetaPerronPrincipalPart x T (hz σ hσ).symm)

/-- The assembly: `zetaPerronPoleData` for ζ. The corrected function is
`f - Σ pp` off the poles and the `F2-ζ` regularized value
`h_ρ - Σ_{σ≠ρ} pp σ` at each pole `ρ` (mirror of
`perronPoleData_of_primitive`). -/
theorem zetaPerronPoleData_of {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) {T : ℝ}
    (hT : 1 ≤ T) :
    zetaPerronPoleData x M T := by
  intro havoid
  have hx0 : (0 : ℝ) < x := by linarith
  have hchoice : ∀ ρ ∈ zetaPerronPoles M T, ∃ h : ℂ → ℂ,
      DifferentiableAt ℂ h ρ ∧
        (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
            - zetaPerronPrincipalPart x T ρ z)
          =ᶠ[𝓝[≠] ρ] h :=
    fun ρ hρ => poleFactor_of_mem_zeta hx T hρ
  set S := zetaPerronPoles M T with hSdef
  let f : (ρ : ℂ) → ρ ∈ S → (ℂ → ℂ) :=
    fun ρ hρ => Classical.choose (hchoice ρ hρ)
  have hf : ∀ ρ (hρ : ρ ∈ S), DifferentiableAt ℂ (f ρ hρ) ρ ∧
      (fun z => perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - zetaPerronPrincipalPart x T ρ z)
        =ᶠ[𝓝[≠] ρ] f ρ hρ :=
    fun ρ hρ => Classical.choose_spec (hchoice ρ hρ)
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
  have hf_diff : ∀ z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T),
      z ∉ S → DifferentiableAt ℂ (perronIntegrand (1 : DirichletCharacter ℂ 1) x) z := by
    intro z hz hzS
    obtain ⟨hre1, hre2, him1, him2⟩ := hrect z hz
    have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z ≠ 0 :=
      LFunction_one_ne_zero_of_rect_not_pole havoid hre1 hre2 him1 him2 hzS
    have hz0 : z ≠ 0 := fun h => hzS (h ▸ Finset.mem_union_right _
      (Finset.mem_insert_self 0 {-1, 1}))
    have hz1 : z + 1 ≠ 0 := fun h => hzS (by
      have hze : z = -1 := by linear_combination h
      rw [hze]
      exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self (-1) {1})))
    have hz1z : z ≠ 1 := fun h => hzS (h ▸ Finset.mem_union_right _
      (show (1 : ℂ) ∈ ({0, -1, 1} : Finset ℂ) by simp))
    exact differentiableAt_perronIntegrand_zeta hx0 hz1z hL hz0 hz1
  have hball_avoid : ∀ (s : Finset ℂ) (z : ℂ), z ∉ s →
      ∃ ε > 0, ∀ w ∈ Metric.ball z ε, w ∉ s := by
    intro s z hz
    have hopen : IsOpen (s : Set ℂ)ᶜ := s.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    exact ⟨ε, hε, fun w hw => hball hw⟩
  refine ⟨fun z => if hz : z ∈ S then f z hz z
      - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
    else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
      - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z,
    ?_, ?_, ?_⟩
  · intro z₀ hz₀
    apply ContinuousAt.continuousWithinAt
    by_cases hz₀S : z₀ ∈ S
    · have hsumcont : ContinuousAt (fun w => ∑ σ ∈ S.erase z₀,
          zetaPerronPrincipalPart x T σ w) z₀ :=
        (differentiableAt_sum_zetaPerronPrincipalPart x T (fun σ hσ =>
          (Finset.mem_erase.mp hσ).1)).continuousAt
      have hHcont : ContinuousAt (fun w => f z₀ hz₀S w
          - ∑ σ ∈ S.erase z₀, zetaPerronPrincipalPart x T σ w) z₀ := by
        refine ContinuousAt.sub ?_ ?_
        · exact (hf z₀ hz₀S).1.continuousAt
        · exact hsumcont
      have heq : (fun w => f z₀ hz₀S w
            - ∑ σ ∈ S.erase z₀, zetaPerronPrincipalPart x T σ w)
          =ᶠ[𝓝 z₀] (fun z => if hz : z ∈ S then f z hz z
            - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
          else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
            - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z) := by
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
          show f z₀ hz₀S z₀ - ∑ σ ∈ S.erase z₀, zetaPerronPrincipalPart x T σ z₀
              = (if hz : z₀ ∈ S then f z₀ hz z₀
                - ∑ σ ∈ S.erase z₀, zetaPerronPrincipalPart x T σ z₀
              else perronIntegrand (1 : DirichletCharacter ℂ 1) x z₀
                - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z₀)
          rw [dite_eq_left hz₀S]
        · have hwS : w ∉ S := by
            intro hwS
            exact hball₁ w hw1 (Finset.mem_erase.mpr ⟨hw0, hwS⟩)
          have hFw := hball₂ w hw2 hw0
          show f z₀ hz₀S w - ∑ σ ∈ S.erase z₀, zetaPerronPrincipalPart x T σ w
              = (if hz : w ∈ S then f w hz w
                - ∑ σ ∈ S.erase w, zetaPerronPrincipalPart x T σ w
              else perronIntegrand (1 : DirichletCharacter ℂ 1) x w
                - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w)
          rw [dite_eq_right hwS]
          have hsum := Finset.add_sum_erase S
            (fun σ => zetaPerronPrincipalPart x T σ w) hz₀S
          linear_combination -hFw - hsum
      exact hHcont.congr heq
    · have hg_eq : (fun w => perronIntegrand (1 : DirichletCharacter ℂ 1) x w
            - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w)
          =ᶠ[𝓝 z₀] (fun z => if hz : z ∈ S then f z hz z
            - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
          else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
            - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z) := by
        obtain ⟨ε, hε, hball⟩ := hball_avoid S z₀ hz₀S
        refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw => ?_⟩
        have hwS : w ∉ S := hball w hw
        show perronIntegrand (1 : DirichletCharacter ℂ 1) x w
            - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w
            = (if hz : w ∈ S then f w hz w
              - ∑ σ ∈ S.erase w, zetaPerronPrincipalPart x T σ w
            else perronIntegrand (1 : DirichletCharacter ℂ 1) x w
              - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w)
        rw [dite_eq_right hwS]
      have hcont : ContinuousAt (fun w => perronIntegrand (1 : DirichletCharacter ℂ 1) x w
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w) z₀ := by
        refine ContinuousAt.sub ?_ ?_
        · exact (hf_diff z₀ hz₀ hz₀S).continuousAt
        · exact (differentiableAt_sum_zetaPerronPrincipalPart x T (fun σ hσ => by
            intro h; subst h; exact hz₀S hσ)).continuousAt
      exact hcont.congr hg_eq
  · intro z hz
    rw [Set.mem_sdiff] at hz
    obtain ⟨hzopen, hzS⟩ := hz
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hzopen
    obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hzopen
    have hzclosed : z ∈ (Set.uIcc (-(M + 1 / 2 : ℝ)) 2 ×ℂ Set.uIcc (-T) T) := by
      rw [Complex.mem_reProdIm]
      exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩
    have hzS' : z ∉ S := by rwa [Finset.mem_coe] at hzS
    have hg_eq : (fun w => perronIntegrand (1 : DirichletCharacter ℂ 1) x w
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w)
        =ᶠ[𝓝 z] (fun z => if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
        else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z) := by
      obtain ⟨ε, hε, hball⟩ := hball_avoid S z hzS'
      refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw => ?_⟩
      have hwS : w ∉ S := hball w hw
      show perronIntegrand (1 : DirichletCharacter ℂ 1) x w
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w
          = (if hz : w ∈ S then f w hz w
            - ∑ σ ∈ S.erase w, zetaPerronPrincipalPart x T σ w
          else perronIntegrand (1 : DirichletCharacter ℂ 1) x w
            - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w)
      rw [dite_eq_right hwS]
    have hdiff : DifferentiableAt ℂ (fun w => perronIntegrand (1 : DirichletCharacter ℂ 1) x w
        - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ w) z := by
      refine DifferentiableAt.sub ?_ ?_
      · exact hf_diff z hzclosed hzS'
      · exact differentiableAt_sum_zetaPerronPrincipalPart x T (fun σ hσ => by
          intro h; subst h; exact hzS' hσ)
    exact hdiff.congr_of_eventuallyEq hg_eq.symm
  · intro z hz hzS
    have hg : (fun z => if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
        else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z) z
        = perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z := by
      show (if hz : z ∈ S then f z hz z
          - ∑ σ ∈ S.erase z, zetaPerronPrincipalPart x T σ z
        else perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z)
        = perronIntegrand (1 : DirichletCharacter ℂ 1) x z
          - ∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z
      rw [dite_eq_right hzS]
    rw [hg]
    exact (sub_add_cancel (perronIntegrand (1 : DirichletCharacter ℂ 1) x z)
      (∑ ρ ∈ S, zetaPerronPrincipalPart x T ρ z)).symm

/-! ## (Rζ): the ζ rectangle residue identity -/

/-- (Rζ) follows from the ζ pole data above: Stage C
(`rectBoundaryIntegral_eq_two_pi_I_of_principalParts`) applied to the ζ
Perron integrand with the ζ pole data, plus `zetaPerronResidue_sum`.
Unconditional given the avoidance hypothesis; GRH enters nowhere. -/
theorem zetaRectangleResidueIdentity_of_zetaPoleData :
    zetaRectangleResidueIdentity := by
  unfold zetaRectangleResidueIdentity
  intro x hx M hM T hT havoid
  obtain ⟨g, hgcont, hgdiff, hfg⟩ := zetaPerronPoleData_of hx hM hT havoid
  have hC := rectBoundaryIntegral_eq_two_pi_I_of_principalParts
    (a := -(M + 1 / 2 : ℝ)) (b := 2) (y₁ := -T) (y₂ := T)
    (f := perronIntegrand (1 : DirichletCharacter ℂ 1) x) (g := g)
    (S := zetaPerronPoles M T)
    (res := zetaPerronResidue x T) (pp := zetaPerronPrincipalPart x T)
    (by have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith)
    (by linarith)
    (fun ρ hρ => by
      obtain ⟨hre1, hre2, him1, him2⟩ := zetaPerronPoles_interior hM hT hρ
      exact ⟨hre1, hre2, him1, him2⟩)
    (fun ρ hρ => zetaPerronPrincipalPart_continuousOn x T hρ)
    (fun ρ hρ => zetaPerronPrincipalPart_boundary_integral x hM hT hρ)
    hgcont hgdiff hfg
  rw [zetaPerronResidue_sum x hx hM hT] at hC
  have ebot : (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T * Complex.I))
      = ∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2,
          perronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro σ _
    show perronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) - T * Complex.I)
        = perronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    have harg : (σ : ℂ) - T * Complex.I
        = (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
  have eright : (∫ t : ℝ in -T..T,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
      = ∫ t : ℝ in -T..T,
          perronIntegrand (1 : DirichletCharacter ℂ 1) x
            (((2 : ℝ) : ℂ) + t * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    show perronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + t * Complex.I)
        = perronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((((2 : ℝ) : ℂ) + t * Complex.I))
    have harg : (2 : ℂ) + t * Complex.I
        = (((2 : ℝ) : ℂ) + t * Complex.I) := by
      push_cast
      ring
    rw [harg]
  have eleft : (∫ t : ℝ in -T..T,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x
          ((-(M + 1 / 2 : ℝ)) + t * Complex.I))
      = ∫ t : ℝ in -T..T,
          perronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    show perronIntegrand (1 : DirichletCharacter ℂ 1) x
          (((-(M + 1 / 2 : ℝ)) : ℂ) + t * Complex.I)
        = perronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I)
    have harg : ((-(M + 1 / 2 : ℝ)) : ℂ) + t * Complex.I
        = ((((-(M + 1 / 2 : ℝ) : ℝ)) : ℂ) + t * Complex.I) := by
      push_cast
      ring
    rw [harg]
  rw [ebot, eright, eleft]
  exact hC

end ExplicitFormulaCore
