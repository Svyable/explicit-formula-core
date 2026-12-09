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
