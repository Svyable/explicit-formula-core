import ExplicitFormulaCore.Residue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Analytic.Order

/-!
# Explicit-formula core — the rectangle residue identity (3CORE-2, Dec 9, 2026)

Burner 3CORE-2 (rectangle). Status: see `research/E-TRACE-RECT.md`.

Target: `(R)` `rectangleResidueIdentity χ` — the finite-rectangle residue
identity for the Perron integrand on `[-(M+1/2), 2] × [-T, T]`, as stated
in `Residue.lean`. Route: rectangle Cauchy
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, exists in
Mathlib) applied to the integrand minus its principal parts, plus the
single-pole computation `boundary_rect_inv_sub_eq_two_pi_I` (proved in
`ExplicitFormula.lean`).

What is proved here (all exit 0, standard axioms only — see the trace):

* Stage A — FTC for integer powers on segments
  (`integral_zpow_add_const`, `integral_zpow_mul_I_add_const`).
* Stage B — the boundary integral of `(z - ρ)^n` over a rectangle
  containing `ρ` vanishes for `n ≤ -2` (`boundary_rect_zpow_eq_zero`).
* Stage C — the general finite-rectangle residue theorem
  (`rectBoundaryIntegral_eq_two_pi_I_of_principalParts`): if `f` agrees
  off a finite set `S` of interior poles with `g + Σ ρ ∈ S, pp ρ`, where
  `g` is continuous on the closed rectangle and differentiable on the
  open rectangle minus `S`, and each principal part `pp ρ` has boundary
  integral `2πi * res ρ`, then the boundary integral of `f` is
  `2πi * Σ ρ ∈ S, res ρ`.
* Stage D — the log-derivative local lemma: if `f` is analytic at `ρ`
  with a zero of order `m ≥ 1` there, then `(deriv f / f) - m/(· - ρ)`
  agrees off `ρ` near `ρ` with the differentiable function
  `deriv g / g` (`logDeriv_sub_order_div_eventuallyEq`), hence the
  corrected function is differentiable at `ρ`
  (`logDeriv_corrected_differentiableAt`).
* Stage E — the pole data for the Perron integrand: the concrete pole
  set `perronPoles`, principal parts `perronPrincipalPart`, residues
  `perronResidue` (and double-pole coefficients `perronDoubleCoeff`),
  the boundary integral of each principal part
  (`perronPrincipalPart_boundary_integral`), the residue-sum identity
  (`perronResidue_sum`), and the conditional reduction
  `rectangleResidueIdentity_of_poleData`: `(R)` follows from the single
  remaining analytic input `perronPoleData` (the existence of the
  corrected function `g`).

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

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory

/-! ## Stage A: FTC for integer powers on segments -/

/-- FTC for `fun t => ((t : ℂ) + c) ^ n` with `n ≠ -1`, on a segment
avoiding `-c`. The antiderivative is `((t + c) ^ (n+1)) / (n+1)`. -/
theorem integral_zpow_add_const {a b : ℝ} {c : ℂ} {n : ℤ} (hn : n ≠ -1)
    (hc : ∀ t ∈ Set.uIcc a b, ((t : ℂ) + c) ≠ 0) :
    (∫ t : ℝ in a..b, (((t : ℂ) + c) ^ n))
      = ((((b : ℂ) + c) ^ (n + 1) - ((a : ℂ) + c) ^ (n + 1)) / ((n : ℂ) + 1)) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
    exact Int.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (((t : ℂ) + c) ^ (n + 1)) / ((n : ℂ) + 1))
        ((((t : ℂ) + c) ^ n)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 t := by
      simpa using (hasDerivAt_ofReal_coe t).add_const c
    have h2 := (hasDerivAt_zpow (n + 1) ((t : ℂ) + c) (Or.inl (hc t ht))).comp t h1
    have h3 := h2.div_const ((n : ℂ) + 1)
    refine h3.congr_deriv ?_
    rw [show (n + 1 - 1 : ℤ) = n by omega, mul_one]
    push_cast
    exact mul_div_cancel_left₀ _ hn1
  have hint : IntervalIntegrable (fun t : ℝ => (((t : ℂ) + c) ^ n))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.zpow₀
    · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) + c)).continuousOn
    · intro t ht
      exact Or.inl (hc t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h, div_sub_div_same]

/-- FTC for `fun t => ((t : ℂ) * I + d) ^ n` with `n ≠ -1`, on a segment
avoiding `-d/I`. The antiderivative is
`((t * I + d) ^ (n+1)) / ((n+1) * I)`. -/
theorem integral_zpow_mul_I_add_const {a b : ℝ} {d : ℂ} {n : ℤ} (hn : n ≠ -1)
    (hd : ∀ t ∈ Set.uIcc a b, ((t : ℂ) * Complex.I + d) ≠ 0) :
    (∫ t : ℝ in a..b, (((t : ℂ) * Complex.I + d) ^ n))
      = ((((b : ℂ) * Complex.I + d) ^ (n + 1)
          - ((a : ℂ) * Complex.I + d) ^ (n + 1)) / (((n : ℂ) + 1) * Complex.I)) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
    exact Int.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (((t : ℂ) * Complex.I + d) ^ (n + 1))
          / (((n : ℂ) + 1) * Complex.I))
        ((((t : ℂ) * Complex.I + d) ^ n)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I + d) Complex.I t := by
      have h := (hasDerivAt_ofReal_coe t).mul_const Complex.I
      simpa using h.add_const d
    have h2 := (hasDerivAt_zpow (n + 1) ((t : ℂ) * Complex.I + d)
      (Or.inl (hd t ht))).comp t h1
    have h3 := h2.div_const (((n : ℂ) + 1) * Complex.I)
    refine h3.congr_deriv ?_
    rw [show (n + 1 - 1 : ℤ) = n by omega]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => (((t : ℂ) * Complex.I + d) ^ n))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.zpow₀
    · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) * Complex.I + d)).continuousOn
    · intro t ht
      exact Or.inl (hd t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h, div_sub_div_same]

/-! ## Stage B: the boundary integral of `(z - ρ)^n`, `n ≤ -2`, vanishes -/

/-- The boundary integral of `(z - ρ)^n` over a rectangle containing `ρ`
vanishes for `n ≤ -2`: on each side the antiderivative
`(z - ρ)^(n+1) / (n+1)` (resp. `/ ((n+1) * I)`) telescopes, and the four
corner values cancel. -/
theorem boundary_rect_zpow_eq_zero {a b y₁ y₂ : ℝ} {ρ : ℂ} {n : ℤ} (hn : n ≤ -2)
    (hρre : a < ρ.re ∧ ρ.re < b) (hρim : y₁ < ρ.im ∧ ρ.im < y₂) :
    (∫ x : ℝ in a..b, (((x : ℂ) + y₁ * Complex.I - ρ) ^ n))
      - (∫ x : ℝ in a..b, (((x : ℂ) + y₂ * Complex.I - ρ) ^ n))
      + Complex.I • (∫ y : ℝ in y₁..y₂, (((b : ℂ) + y * Complex.I - ρ) ^ n))
      - Complex.I • (∫ y : ℝ in y₁..y₂, (((a : ℂ) + y * Complex.I - ρ) ^ n))
      = 0 := by
  have hn1 : n ≠ -1 := by omega
  have hn1c : ((n : ℂ) + 1) ≠ 0 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
    exact Int.cast_ne_zero.mpr (by omega)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hbot : ∀ t ∈ Set.uIcc a b, ((t : ℂ) + (y₁ * Complex.I - ρ)) ≠ 0 := by
    intro t _
    have him : (((t : ℂ) + (y₁ * Complex.I - ρ)).im) = y₁ - ρ.im := by simp
    intro hzero
    rw [hzero, Complex.zero_im] at him
    linarith [hρim.1]
  have htop : ∀ t ∈ Set.uIcc a b, ((t : ℂ) + (y₂ * Complex.I - ρ)) ≠ 0 := by
    intro t _
    have him : (((t : ℂ) + (y₂ * Complex.I - ρ)).im) = y₂ - ρ.im := by simp
    intro hzero
    rw [hzero, Complex.zero_im] at him
    linarith [hρim.2]
  have hright : ∀ t ∈ Set.uIcc y₁ y₂,
      ((t : ℂ) * Complex.I + ((b : ℂ) - ρ)) ≠ 0 := by
    intro t _
    have hre : (((t : ℂ) * Complex.I + ((b : ℂ) - ρ)).re) = b - ρ.re := by simp
    intro hzero
    rw [hzero, Complex.zero_re] at hre
    linarith [hρre.2]
  have hleft : ∀ t ∈ Set.uIcc y₁ y₂,
      ((t : ℂ) * Complex.I + ((a : ℂ) - ρ)) ≠ 0 := by
    intro t _
    have hre : (((t : ℂ) * Complex.I + ((a : ℂ) - ρ)).re) = a - ρ.re := by simp
    intro hzero
    rw [hzero, Complex.zero_re] at hre
    linarith [hρre.1]
  have ebot : (∫ x : ℝ in a..b, (((x : ℂ) + y₁ * Complex.I - ρ) ^ n))
      = ((((b : ℂ) + y₁ * Complex.I - ρ) ^ (n + 1)
          - ((a : ℂ) + y₁ * Complex.I - ρ) ^ (n + 1)) / ((n : ℂ) + 1)) := by
    have h := integral_zpow_add_const (a := a) (b := b) (c := y₁ * Complex.I - ρ) hn1 hbot
    have efun : (fun x : ℝ => (((x : ℂ) + y₁ * Complex.I - ρ) ^ n))
        = fun x : ℝ => (((x : ℂ) + (y₁ * Complex.I - ρ)) ^ n) := by
      funext x; congr 1; ring
    have e1 : ((b : ℂ) + (y₁ * Complex.I - ρ)) = (b : ℂ) + y₁ * Complex.I - ρ := by ring
    have e2 : ((a : ℂ) + (y₁ * Complex.I - ρ)) = (a : ℂ) + y₁ * Complex.I - ρ := by ring
    rw [efun, h, e1, e2]
  have etop : (∫ x : ℝ in a..b, (((x : ℂ) + y₂ * Complex.I - ρ) ^ n))
      = ((((b : ℂ) + y₂ * Complex.I - ρ) ^ (n + 1)
          - ((a : ℂ) + y₂ * Complex.I - ρ) ^ (n + 1)) / ((n : ℂ) + 1)) := by
    have h := integral_zpow_add_const (a := a) (b := b) (c := y₂ * Complex.I - ρ) hn1 htop
    have efun : (fun x : ℝ => (((x : ℂ) + y₂ * Complex.I - ρ) ^ n))
        = fun x : ℝ => (((x : ℂ) + (y₂ * Complex.I - ρ)) ^ n) := by
      funext x; congr 1; ring
    have e1 : ((b : ℂ) + (y₂ * Complex.I - ρ)) = (b : ℂ) + y₂ * Complex.I - ρ := by ring
    have e2 : ((a : ℂ) + (y₂ * Complex.I - ρ)) = (a : ℂ) + y₂ * Complex.I - ρ := by ring
    rw [efun, h, e1, e2]
  have eright : (∫ y : ℝ in y₁..y₂, (((b : ℂ) + y * Complex.I - ρ) ^ n))
      = ((((b : ℂ) + y₂ * Complex.I - ρ) ^ (n + 1)
          - ((b : ℂ) + y₁ * Complex.I - ρ) ^ (n + 1)) / (((n : ℂ) + 1) * Complex.I)) := by
    have h := integral_zpow_mul_I_add_const (a := y₁) (b := y₂) (d := (b : ℂ) - ρ) hn1 hright
    have efun : (fun y : ℝ => (((b : ℂ) + y * Complex.I - ρ) ^ n))
        = fun y : ℝ => (((y : ℂ) * Complex.I + ((b : ℂ) - ρ)) ^ n) := by
      funext y; congr 1; ring
    have e1 : ((y₂ : ℂ) * Complex.I + ((b : ℂ) - ρ)) = (b : ℂ) + y₂ * Complex.I - ρ := by ring
    have e2 : ((y₁ : ℂ) * Complex.I + ((b : ℂ) - ρ)) = (b : ℂ) + y₁ * Complex.I - ρ := by ring
    rw [efun, h, e1, e2]
  have eleft : (∫ y : ℝ in y₁..y₂, (((a : ℂ) + y * Complex.I - ρ) ^ n))
      = ((((a : ℂ) + y₂ * Complex.I - ρ) ^ (n + 1)
          - ((a : ℂ) + y₁ * Complex.I - ρ) ^ (n + 1)) / (((n : ℂ) + 1) * Complex.I)) := by
    have h := integral_zpow_mul_I_add_const (a := y₁) (b := y₂) (d := (a : ℂ) - ρ) hn1 hleft
    have efun : (fun y : ℝ => (((a : ℂ) + y * Complex.I - ρ) ^ n))
        = fun y : ℝ => (((y : ℂ) * Complex.I + ((a : ℂ) - ρ)) ^ n) := by
      funext y; congr 1; ring
    have e1 : ((y₂ : ℂ) * Complex.I + ((a : ℂ) - ρ)) = (a : ℂ) + y₂ * Complex.I - ρ := by ring
    have e2 : ((y₁ : ℂ) * Complex.I + ((a : ℂ) - ρ)) = (a : ℂ) + y₁ * Complex.I - ρ := by ring
    rw [efun, h, e1, e2]
  rw [ebot, etop, eright, eleft, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-! ## Stage C: the general finite-rectangle residue theorem -/

/-- A point `↑x + ↑y * I` lies in the closed rectangle
`uIcc a b ×ℂ uIcc y₁ y₂` when its coordinates do. -/
theorem mem_rect_of_re_im {a b y₁ y₂ : ℝ} {x y : ℝ}
    (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc y₁ y₂) :
    ((x : ℂ) + y * Complex.I) ∈ (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂) := by
  rw [Complex.mem_reProdIm]
  refine ⟨?_, ?_⟩
  · have hre : (((x : ℂ) + y * Complex.I).re) = x := by simp
    rw [hre]; exact hx
  · have him : (((x : ℂ) + y * Complex.I).im) = y := by simp
    rw [him]; exact hy

/-- A point on a horizontal edge of the rectangle is not a pole, since
every pole has imaginary part strictly between `y₁` and `y₂`. -/
theorem notMem_poles_of_horizontal {a b y₁ y₂ : ℝ} {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    {x y : ℝ} (hyn : y = y₁ ∨ y = y₂) :
    ((x : ℂ) + y * Complex.I) ∉ S := by
  intro hmem
  obtain ⟨-, -, hy1, hy2⟩ := hS _ hmem
  have him : (((x : ℂ) + y * Complex.I).im) = y := by simp
  rcases hyn with rfl | rfl
  · rw [him] at hy1; exact (lt_irrefl _) hy1
  · rw [him] at hy2; exact (lt_irrefl _) hy2

/-- A point on a vertical edge of the rectangle is not a pole, since
every pole has real part strictly between `a` and `b`. -/
theorem notMem_poles_of_vertical {a b y₁ y₂ : ℝ} {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    {x y : ℝ} (hxn : x = a ∨ x = b) :
    ((x : ℂ) + y * Complex.I) ∉ S := by
  intro hmem
  obtain ⟨hx1, hx2, -, -⟩ := hS _ hmem
  have hre : (((x : ℂ) + y * Complex.I).re) = x := by simp
  rcases hxn with rfl | rfl
  · rw [hre] at hx1; exact (lt_irrefl _) hx1
  · rw [hre] at hx2; exact (lt_irrefl _) hx2

/-- Integrability of a continuous-on-the-rectangle function along a
horizontal side. -/
theorem intervalIntegrable_on_horizontal {a b y₁ y₂ : ℝ}
    {g : ℂ → ℂ} (hg : ContinuousOn g (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂)) {y : ℝ}
    (hy' : y ∈ Set.uIcc y₁ y₂) :
    IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + y * Complex.I))
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hg.comp _ _
  · exact (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I)).continuousOn
  · intro x hx
    exact mem_rect_of_re_im hx hy'

/-- Integrability of a continuous-on-the-rectangle function along a
vertical side. -/
theorem intervalIntegrable_on_vertical {a b y₁ y₂ : ℝ}
    {g : ℂ → ℂ} (hg : ContinuousOn g (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂)) {x : ℝ}
    (hx : x ∈ Set.uIcc a b) :
    IntervalIntegrable (fun y : ℝ => g ((x : ℂ) + y * Complex.I))
      MeasureTheory.volume y₁ y₂ := by
  apply ContinuousOn.intervalIntegrable
  apply hg.comp _ _
  · exact (by fun_prop : Continuous (fun y : ℝ => (x : ℂ) + y * Complex.I)).continuousOn
  · intro y hy'
    exact mem_rect_of_re_im hx hy'

/-- Integrability of a principal part along a horizontal side (the side
avoids the pole). -/
theorem intervalIntegrable_pp_horizontal {a b y₁ y₂ : ℝ} {S : Finset ℂ}
    {pp : ℂ → ℂ → ℂ}
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    (hpp_cont : ∀ ρ ∈ S, ContinuousOn (pp ρ)
      ((Set.uIcc a b ×ℂ Set.uIcc y₁ y₂) \ {ρ}))
    {ρ : ℂ} (hρ : ρ ∈ S) {y : ℝ} (hy' : y ∈ Set.uIcc y₁ y₂)
    (hyn : y = y₁ ∨ y = y₂) :
    IntervalIntegrable (fun x : ℝ => pp ρ ((x : ℂ) + y * Complex.I))
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (hpp_cont ρ hρ).comp _ _
  · exact (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I)).continuousOn
  · intro x hx
    refine ⟨mem_rect_of_re_im hx hy', ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    have hmem' : ((x : ℂ) + y * Complex.I) = ρ := hmem
    exact notMem_poles_of_horizontal hS hyn (hmem' ▸ hρ)

/-- Integrability of a principal part along a vertical side (the side
avoids the pole). -/
theorem intervalIntegrable_pp_vertical {a b y₁ y₂ : ℝ} {S : Finset ℂ}
    {pp : ℂ → ℂ → ℂ}
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    (hpp_cont : ∀ ρ ∈ S, ContinuousOn (pp ρ)
      ((Set.uIcc a b ×ℂ Set.uIcc y₁ y₂) \ {ρ}))
    {ρ : ℂ} (hρ : ρ ∈ S) {x : ℝ} (hx : x ∈ Set.uIcc a b)
    (hxn : x = a ∨ x = b) :
    IntervalIntegrable (fun y : ℝ => pp ρ ((x : ℂ) + y * Complex.I))
      MeasureTheory.volume y₁ y₂ := by
  apply ContinuousOn.intervalIntegrable
  apply (hpp_cont ρ hρ).comp _ _
  · exact (by fun_prop : Continuous (fun y : ℝ => (x : ℂ) + y * Complex.I)).continuousOn
  · intro y hy'
    refine ⟨mem_rect_of_re_im hx hy', ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    have hmem' : ((x : ℂ) + y * Complex.I) = ρ := hmem
    exact notMem_poles_of_vertical hS hxn (hmem' ▸ hρ)

/-- The finite sum of interval-integrable functions is interval integrable
(the Pi-sum form of `IntervalIntegrable.sum`, converted pointwise). -/
theorem intervalIntegrable_sum {ι : Type*} {s : Finset ι} {a b : ℝ}
    {μ : MeasureTheory.Measure ℝ} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) μ a b) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, f i x) μ a b := by
  have hsum_eq : (∑ i ∈ s, f i) = fun x : ℝ => ∑ i ∈ s, f i x :=
    Finset.sum_fn s f
  rw [← hsum_eq]
  exact IntervalIntegrable.sum s h

/-- The general finite-rectangle residue theorem. If `f` agrees, off a
finite set `S` of interior poles, with `g + Σ ρ ∈ S, pp ρ`, where `g` is
continuous on the closed rectangle and differentiable on the open
rectangle minus `S`, and each principal part `pp ρ` has boundary
integral `2πi * res ρ`, then the boundary integral of `f` is
`2πi * Σ ρ ∈ S, res ρ`. The proof is the rectangle Cauchy theorem
applied to `g` (via the off-countable version, with exceptional set
`S`), plus linearity on each side. -/
theorem rectBoundaryIntegral_eq_two_pi_I_of_principalParts
    {a b y₁ y₂ : ℝ} (hab : a < b) (hy : y₁ < y₂)
    {f g : ℂ → ℂ} {S : Finset ℂ} {res : ℂ → ℂ} {pp : ℂ → ℂ → ℂ}
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ y₁ < ρ.im ∧ ρ.im < y₂)
    (hpp_cont : ∀ ρ ∈ S, ContinuousOn (pp ρ)
      ((Set.uIcc a b ×ℂ Set.uIcc y₁ y₂) \ {ρ}))
    (hpp : ∀ ρ ∈ S,
      (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I))
        - (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I))
        + Complex.I • (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I))
        - Complex.I • (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I))
        = 2 * Real.pi * Complex.I * res ρ)
    (hgcont : ContinuousOn g (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂))
    (hgdiff : ∀ z ∈ (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂) \ ↑S, DifferentiableAt ℂ g z)
    (hfg : ∀ z ∈ (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂), z ∉ S →
      f z = g z + ∑ ρ ∈ S, pp ρ z) :
    (∫ x : ℝ in a..b, f ((x : ℂ) + y₁ * Complex.I))
      - (∫ x : ℝ in a..b, f ((x : ℂ) + y₂ * Complex.I))
      + Complex.I • (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + y * Complex.I))
      - Complex.I • (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + y * Complex.I))
      = 2 * Real.pi * Complex.I * ∑ ρ ∈ S, res ρ := by
  -- Cauchy for `g`.
  set z : ℂ := (a : ℂ) + y₁ * Complex.I with hz
  set w : ℂ := (b : ℂ) + y₂ * Complex.I with hw
  have hzre : z.re = a := by simp [hz]
  have hwre : w.re = b := by simp [hw]
  have hzim : z.im = y₁ := by simp [hz]
  have hwim : w.im = y₂ := by simp [hw]
  have hgcont' : ContinuousOn g (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rwa [hzre, hwre, hzim, hwim]
  have hgdiff' : ∀ x ∈ Set.Ioo (min z.re w.re) (max z.re w.re)
        ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im) \ ↑S,
      DifferentiableAt ℂ g x := by
    intro x hx
    rw [hzre, hwre, hzim, hwim, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_left hy.le, max_eq_right hy.le] at hx
    exact hgdiff x hx
  have hg0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g z w (↑S) (Finset.countable_toSet S) hgcont' hgdiff'
  rw [hzre, hwre, hzim, hwim, smul_eq_mul, smul_eq_mul] at hg0
  -- The four side decompositions.
  have hy1mem : y₁ ∈ Set.uIcc y₁ y₂ := Set.mem_uIcc.mpr (Or.inl ⟨le_refl _, hy.le⟩)
  have hy2mem : y₂ ∈ Set.uIcc y₁ y₂ := Set.mem_uIcc.mpr (Or.inl ⟨hy.le, le_refl _⟩)
  have hamem : a ∈ Set.uIcc a b := Set.mem_uIcc.mpr (Or.inl ⟨le_refl _, hab.le⟩)
  have hbmem : b ∈ Set.uIcc a b := Set.mem_uIcc.mpr (Or.inl ⟨hab.le, le_refl _⟩)
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + y₁ * Complex.I))
      = (∫ x : ℝ in a..b, g ((x : ℂ) + y₁ * Complex.I))
        + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I)) := by
    have hpt : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + y₁ * Complex.I)
        = g ((x : ℂ) + y₁ * Complex.I) + ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₁ * Complex.I) := by
      intro x hx
      exact hfg _ (mem_rect_of_re_im hx hy1mem)
        (notMem_poles_of_horizontal hS (Or.inl rfl))
    have hint_g := intervalIntegrable_on_horizontal hgcont hy1mem
    have hint_sum : IntervalIntegrable
        (fun x : ℝ => ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₁ * Complex.I))
        MeasureTheory.volume a b :=
      intervalIntegrable_sum (fun ρ hρ =>
        intervalIntegrable_pp_horizontal hS hpp_cont hρ hy1mem (Or.inl rfl))
    calc (∫ x : ℝ in a..b, f ((x : ℂ) + y₁ * Complex.I))
        = ∫ x : ℝ in a..b, (g ((x : ℂ) + y₁ * Complex.I)
            + ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₁ * Complex.I)) :=
          intervalIntegral.integral_congr hpt
      _ = (∫ x : ℝ in a..b, g ((x : ℂ) + y₁ * Complex.I))
            + ∫ x : ℝ in a..b, ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₁ * Complex.I) :=
          intervalIntegral.integral_add hint_g hint_sum
      _ = (∫ x : ℝ in a..b, g ((x : ℂ) + y₁ * Complex.I))
            + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I)) := by
          rw [intervalIntegral.integral_finsetSum
            (fun ρ hρ => intervalIntegrable_pp_horizontal hS hpp_cont hρ hy1mem
              (Or.inl rfl))]
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + y₂ * Complex.I))
      = (∫ x : ℝ in a..b, g ((x : ℂ) + y₂ * Complex.I))
        + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I)) := by
    have hpt : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + y₂ * Complex.I)
        = g ((x : ℂ) + y₂ * Complex.I) + ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₂ * Complex.I) := by
      intro x hx
      exact hfg _ (mem_rect_of_re_im hx hy2mem)
        (notMem_poles_of_horizontal hS (Or.inr rfl))
    have hint_g := intervalIntegrable_on_horizontal hgcont hy2mem
    have hint_sum : IntervalIntegrable
        (fun x : ℝ => ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₂ * Complex.I))
        MeasureTheory.volume a b :=
      intervalIntegrable_sum (fun ρ hρ =>
        intervalIntegrable_pp_horizontal hS hpp_cont hρ hy2mem (Or.inr rfl))
    calc (∫ x : ℝ in a..b, f ((x : ℂ) + y₂ * Complex.I))
        = ∫ x : ℝ in a..b, (g ((x : ℂ) + y₂ * Complex.I)
            + ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₂ * Complex.I)) :=
          intervalIntegral.integral_congr hpt
      _ = (∫ x : ℝ in a..b, g ((x : ℂ) + y₂ * Complex.I))
            + ∫ x : ℝ in a..b, ∑ ρ ∈ S, pp ρ ((x : ℂ) + y₂ * Complex.I) :=
          intervalIntegral.integral_add hint_g hint_sum
      _ = (∫ x : ℝ in a..b, g ((x : ℂ) + y₂ * Complex.I))
            + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I)) := by
          rw [intervalIntegral.integral_finsetSum
            (fun ρ hρ => intervalIntegrable_pp_horizontal hS hpp_cont hρ hy2mem
              (Or.inr rfl))]
  have hright : (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + y * Complex.I))
      = (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + y * Complex.I))
        + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I)) := by
    have hpt : ∀ y ∈ Set.uIcc y₁ y₂, f ((b : ℂ) + y * Complex.I)
        = g ((b : ℂ) + y * Complex.I) + ∑ ρ ∈ S, pp ρ ((b : ℂ) + y * Complex.I) := by
      intro y hy'
      exact hfg _ (mem_rect_of_re_im hbmem hy')
        (notMem_poles_of_vertical hS (Or.inr rfl))
    have hint_g := intervalIntegrable_on_vertical hgcont hbmem
    have hint_sum : IntervalIntegrable
        (fun y : ℝ => ∑ ρ ∈ S, pp ρ ((b : ℂ) + y * Complex.I))
        MeasureTheory.volume y₁ y₂ :=
      intervalIntegrable_sum (fun ρ hρ =>
        intervalIntegrable_pp_vertical hS hpp_cont hρ hbmem (Or.inr rfl))
    calc (∫ y : ℝ in y₁..y₂, f ((b : ℂ) + y * Complex.I))
        = ∫ y : ℝ in y₁..y₂, (g ((b : ℂ) + y * Complex.I)
            + ∑ ρ ∈ S, pp ρ ((b : ℂ) + y * Complex.I)) :=
          intervalIntegral.integral_congr hpt
      _ = (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + y * Complex.I))
            + ∫ y : ℝ in y₁..y₂, ∑ ρ ∈ S, pp ρ ((b : ℂ) + y * Complex.I) :=
          intervalIntegral.integral_add hint_g hint_sum
      _ = (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + y * Complex.I))
            + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I)) := by
          rw [intervalIntegral.integral_finsetSum
            (fun ρ hρ => intervalIntegrable_pp_vertical hS hpp_cont hρ hbmem
              (Or.inr rfl))]
  have hleft : (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + y * Complex.I))
      = (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + y * Complex.I))
        + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I)) := by
    have hpt : ∀ y ∈ Set.uIcc y₁ y₂, f ((a : ℂ) + y * Complex.I)
        = g ((a : ℂ) + y * Complex.I) + ∑ ρ ∈ S, pp ρ ((a : ℂ) + y * Complex.I) := by
      intro y hy'
      exact hfg _ (mem_rect_of_re_im hamem hy')
        (notMem_poles_of_vertical hS (Or.inl rfl))
    have hint_g := intervalIntegrable_on_vertical hgcont hamem
    have hint_sum : IntervalIntegrable
        (fun y : ℝ => ∑ ρ ∈ S, pp ρ ((a : ℂ) + y * Complex.I))
        MeasureTheory.volume y₁ y₂ :=
      intervalIntegrable_sum (fun ρ hρ =>
        intervalIntegrable_pp_vertical hS hpp_cont hρ hamem (Or.inl rfl))
    calc (∫ y : ℝ in y₁..y₂, f ((a : ℂ) + y * Complex.I))
        = ∫ y : ℝ in y₁..y₂, (g ((a : ℂ) + y * Complex.I)
            + ∑ ρ ∈ S, pp ρ ((a : ℂ) + y * Complex.I)) :=
          intervalIntegral.integral_congr hpt
      _ = (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + y * Complex.I))
            + ∫ y : ℝ in y₁..y₂, ∑ ρ ∈ S, pp ρ ((a : ℂ) + y * Complex.I) :=
          intervalIntegral.integral_add hint_g hint_sum
      _ = (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + y * Complex.I))
            + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I)) := by
          rw [intervalIntegral.integral_finsetSum
            (fun ρ hρ => intervalIntegrable_pp_vertical hS hpp_cont hρ hamem
              (Or.inl rfl))]
  -- Combine: the `g` part vanishes by Cauchy, the `pp` parts give `2πi * res ρ`.
  have hpp_sum : ∑ ρ ∈ S, ((∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I))
        - (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I))
        + Complex.I * (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I))
        - Complex.I * (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I)))
      = 2 * Real.pi * Complex.I * ∑ ρ ∈ S, res ρ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun ρ hρ => hpp ρ hρ)
  have hsplit : ((∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I)))
        - (∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I)))
        + Complex.I * (∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I)))
        - Complex.I * (∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I))))
      = ∑ ρ ∈ S, ((∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I))
        - (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I))
        + Complex.I * (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I))
        - Complex.I * (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hmain : ((∫ x : ℝ in a..b, g ((x : ℂ) + y₁ * Complex.I))
        + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I)))
      - ((∫ x : ℝ in a..b, g ((x : ℂ) + y₂ * Complex.I))
        + ∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I)))
      + Complex.I * ((∫ y : ℝ in y₁..y₂, g ((b : ℂ) + y * Complex.I))
        + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I)))
      - Complex.I * ((∫ y : ℝ in y₁..y₂, g ((a : ℂ) + y * Complex.I))
        + ∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I)))
      = ((∫ x : ℝ in a..b, g ((x : ℂ) + y₁ * Complex.I))
        - (∫ x : ℝ in a..b, g ((x : ℂ) + y₂ * Complex.I))
        + Complex.I * (∫ y : ℝ in y₁..y₂, g ((b : ℂ) + y * Complex.I))
        - Complex.I * (∫ y : ℝ in y₁..y₂, g ((a : ℂ) + y * Complex.I)))
        + ((∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₁ * Complex.I)))
          - (∑ ρ ∈ S, (∫ x : ℝ in a..b, pp ρ ((x : ℂ) + y₂ * Complex.I)))
          + Complex.I * (∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((b : ℂ) + y * Complex.I)))
          - Complex.I * (∑ ρ ∈ S, (∫ y : ℝ in y₁..y₂, pp ρ ((a : ℂ) + y * Complex.I)))) := by
    ring
  rw [hbot, htop, hright, hleft, smul_eq_mul, smul_eq_mul, hmain, hsplit, hg0, hpp_sum,
    zero_add]

/-! ## Stage D: the log-derivative local lemma -/

/-- If `f` is analytic at `ρ` with a zero of order `m ≥ 1` there, then
`(deriv f / f) - m/(· - ρ)` agrees, off `ρ` near `ρ`, with the
differentiable function `deriv g / g`, where `f = (· - ρ)^m * g` near
`ρ` and `g ρ ≠ 0`. This is the local input for the principal-part
subtraction at a nontrivial zero of `L`. -/
theorem logDeriv_sub_order_div_eventuallyEq {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m)
    (hf : AnalyticAt ℂ f ρ) (hord : analyticOrderAt f ρ = (m : ℕ∞)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      (fun z => deriv f z / f z - (m : ℂ) / (z - ρ)) =ᶠ[𝓝[≠] ρ] (fun z => deriv g z / g z) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g, hgA, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  have hg_ne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hgA.continuousAt.eventually_ne hg0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  obtain ⟨εg, hεg, hballg⟩ := Metric.eventually_nhds_iff_ball.mp hg_ne
  obtain ⟨rg, hrgpos, hrgA⟩ := hgA.exists_ball_analyticOnNhd
  have hmem : Metric.ball ρ (min (min ε εg) rg) \ {ρ} ∈ 𝓝[≠] ρ := by
    have h1 : Metric.ball ρ (min (min ε εg) rg) ∈ 𝓝[≠] ρ :=
      mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds ρ (lt_min (lt_min hε hεg) hrgpos))
    rw [Set.sdiff_eq]
    exact inter_mem h1 self_mem_nhdsWithin
  refine ⟨g, hgA, hg0, ?_⟩
  filter_upwards [hmem] with z hz
  obtain ⟨hzball, hzρ⟩ := hz
  have hzρ' : z ≠ ρ := by simpa using hzρ
  have hzε : z ∈ Metric.ball ρ ε := by
    rw [Metric.mem_ball] at hzball ⊢
    exact lt_of_lt_of_le (lt_of_lt_of_le hzball (min_le_left _ _)) (min_le_left _ _)
  have hzεg : z ∈ Metric.ball ρ εg := by
    rw [Metric.mem_ball] at hzball ⊢
    exact lt_of_lt_of_le (lt_of_lt_of_le hzball (min_le_left _ _)) (min_le_right _ _)
  have hzrg : z ∈ Metric.ball ρ rg := by
    rw [Metric.mem_ball] at hzball ⊢
    exact lt_of_lt_of_le hzball (min_le_right _ _)
  have hz : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ'
  have hgz : g z ≠ 0 := hballg z hzεg
  have hfz : f z = (z - ρ) ^ (k + 1) * g z := by
    have h := hball z hzε
    rwa [smul_eq_mul] at h
  have hderiv : deriv f z
      = ((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * g z + (z - ρ) ^ (k + 1) * deriv g z := by
    have hU : Metric.ball ρ ε ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzε
    have heqz : (fun w => (w - ρ) ^ (k + 1) * g w) =ᶠ[𝓝 z] f := by
      filter_upwards [hU] with w hw
      simpa [smul_eq_mul] using (hball w hw).symm
    have hder_eq : deriv (fun w => (w - ρ) ^ (k + 1) * g w) z = deriv f z :=
      heqz.deriv.self_of_nhds
    have hd1 : DifferentiableAt ℂ (fun w => (w - ρ) ^ (k + 1)) z := by fun_prop
    have hd2 : DifferentiableAt ℂ g z := (hrgA z hzrg).differentiableAt
    have hder : deriv (fun w => (w - ρ) ^ (k + 1) * g w) z
        = deriv (fun w => (w - ρ) ^ (k + 1)) z * g z + (z - ρ) ^ (k + 1) * deriv g z :=
      deriv_mul hd1 hd2
    have hd_pow : deriv (fun w : ℂ => (w - ρ) ^ (k + 1)) z
        = ((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k := by
      have h := ((hasDerivAt_id z).sub_const ρ).pow (k + 1)
      have h2 := h.deriv
      rw [show (k + 1 - 1 : ℕ) = k by omega, mul_one] at h2
      exact h2
    rw [← hder_eq, hder, hd_pow]
  rw [hderiv, hfz]
  have hpow : (z - ρ) ^ (k + 1) = (z - ρ) ^ k * (z - ρ) := pow_succ _ _
  rw [hpow]
  have hpowk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hz
  field_simp
  ring

/-- The corrected log-derivative is differentiable at `ρ`: the function
`deriv f / f - m/(· - ρ)` agrees off `ρ` near `ρ` with the differentiable
function `deriv g / g`. -/
theorem logDeriv_corrected_differentiableAt {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m)
    (hf : AnalyticAt ℂ f ρ) (hord : analyticOrderAt f ρ = (m : ℕ∞)) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ρ ∧
      (fun z => deriv f z / f z - (m : ℂ) / (z - ρ)) =ᶠ[𝓝[≠] ρ] h := by
  obtain ⟨g, hgA, hg0, heq⟩ := logDeriv_sub_order_div_eventuallyEq hm hf hord
  exact ⟨fun z => deriv g z / g z,
    (hgA.deriv.differentiableAt).div hgA.differentiableAt hg0, heq⟩

end ExplicitFormulaCore
