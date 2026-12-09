import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.ZeroCounting
import ExplicitFormulaCore.ZetaZeroCounting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Explicit-formula core — specification (target theorems, sorry-marked)

Burner 3CORE (Dec 8, 2026). Status: **specification — most theorems in
this file are `sorry` TODOs, honestly labeled; two are proved:**
`zeros_finite_of_isCompact` and `zeroCount_bound` (piece (N), Dec 9,
2026, unconditional, for all characters). Nothing else here is claimed
proved. Proved pieces live in `Basic.lean` (sorry-free); when a theorem
below is proved, it moves there and the `sorry` disappears.

The target (Sven, Dec 8): the COMPLETE core — explicit formula for
`ψ(x, χ)` under GRH (truncated and full), zero counting `N(T, χ)`, and
the Perron/Mellin pieces, all proved, as a reusable library. "A few
thousand lines is nothing we have done millions."

GRH honesty: the GRH content enters ONLY as the two explicit hypotheses
below (`GRHNonvanishing`, `GRHZerosOnLine`), restated in Mathlib terms,
copied verbatim from grh-compact's `src/Statements.lean` (verified
firsthand Dec 8). The import (`lsernau/grh-lean`, Alpöge's archive,
independently compiled by Sutherland) proves both; wiring the import in
is a separate step. **Never claim ZFC-unconditional.**
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- GRH, nonvanishing form (grh-compact `DirichletLNonvanishingRightOfHalf`).
No zero of any Dirichlet `L`-function with `Re s > 1/2` (except the pole
of the principal character at `s = 1`). -/
def GRHNonvanishing : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- GRH, zero-location form (grh-compact `DirichletLZerosOnLine`). Every
zero in the critical strip lies on `Re s = 1/2`. Follows from
`GRHNonvanishing` + the functional equation (proved in grh-compact's
`New.zeros_on_line`). -/
def GRHZerosOnLine : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Zeros of `L(s, χ)` in a compact set are finite. For `χ ≠ 1` this is
`LZeros_finite_of_isCompact` (isolated zeros of the analytic function
`LFunction χ`); for `χ = 1` it is `LZeros_finite_of_isCompact_one`
(the zeros are the ζ-zeros, finite in compacts). PROVED Dec 9, 2026. -/
theorem zeros_finite_of_isCompact (χ : DirichletCharacter ℂ N) {K : Set ℂ}
    (hK : IsCompact K) : (LZeros χ ∩ K).Finite := by
  by_cases hχ : χ = 1
  · subst hχ
    exact LZeros_finite_of_isCompact_one hK
  · exact LZeros_finite_of_isCompact χ hχ hK

/-- The zeros of `L(s, χ)` with `|Im ρ| ≤ T`, as a finite set. Finiteness
is `zeros_finite_of_isCompact` applied to the closed ball of radius
`1 + T` (every zero in the strip has `‖ρ‖ ≤ |Re ρ| + |Im ρ| ≤ 1 + T`). -/
noncomputable def zerosUpTo (χ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℂ :=
  let hfin : ({ρ ∈ LZeros χ | |ρ.im| ≤ T} : Set ℂ).Finite := by
    have hfin := zeros_finite_of_isCompact χ (K := Metric.closedBall 0 (1 + T))
      (isCompact_closedBall 0 (1 + T))
    apply hfin.subset
    intro ρ hρ
    refine ⟨hρ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    have h2 : |ρ.re| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hρ.1.2.1], hρ.1.2.2.le⟩
    linarith [h1, h2, hρ.2]
  hfin.toFinset

/-- The zero-counting function `N(T, χ)`: the number of nontrivial zeros
with `|Im ρ| ≤ T`. -/
noncomputable def zeroCount (χ : DirichletCharacter ℂ N) (T : ℝ) : ℕ :=
  (zerosUpTo χ T).card

/-- Membership in `zerosUpTo`. -/
theorem zerosUpTo_mem (χ : DirichletCharacter ℂ N) (T : ℝ) (ρ : ℂ) :
    ρ ∈ zerosUpTo χ T ↔ ρ ∈ LZeros χ ∧ |ρ.im| ≤ T := by
  simp [zerosUpTo]

open Classical in
/-- Main term of the smoothed sum: the pole at `s = 1` contributes `x/2`
for the principal character, nothing otherwise. -/
noncomputable def mainTermSmooth (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  if χ = 1 then (x : ℂ) / 2 else 0

open Classical in
/-- Main term of the unsmoothed sum: `x` for the principal character. -/
noncomputable def mainTerm (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  if χ = 1 then (x : ℂ) else 0

-- (P) Smoothed Perron formula: PROVED in `ExplicitFormulaCore/Perron.lean`
-- (unconditional `smoothedPerron`, Lean green Dec 9, 2026).

/-- (N) Zero counting, unconditional (needs no GRH): `N(T, χ) ≪ T log (qT)`.
Route to proof: Jensen's formula (`AnalyticOnNhd.circleAverage_log_norm`,
in Mathlib) applied to `completedLFunction χ`, plus a bound on
`log|LFunction χ|` on the circle (functional equation + gamma bounds).
PROVED Dec 9, 2026, for ALL characters: `χ = 1` via `zeroCount_bound_zeta`
(Jensen on `zetaXi`), `χ ≠ 1` via `zeroCount_bound_nonprincipal` applied
to the primitive character `χ₀` (the zero sets agree by
`LZeros_eq_primitiveCharacter`, and `log (qT) ≤ log (NT)` since `q | N`). -/
theorem zeroCount_bound (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (zeroCount χ T : ℝ) ≤ C * T * Real.log (N * T) := by
  by_cases hχ : χ = 1
  · subst hχ
    obtain ⟨C, hC0, hC⟩ := zeroCount_bound_zeta
    refine ⟨C, hC0, ?_⟩
    intro T hT
    have hcount : zeroCount (1 : DirichletCharacter ℂ N) T = zetaZeroCount T := by
      have hfin : zerosUpTo (1 : DirichletCharacter ℂ N) T = zetaZerosUpTo T := by
        ext ρ
        rw [zerosUpTo_mem, zetaZerosUpTo_mem, LZeros_one_eq]
      unfold zeroCount zetaZeroCount
      rw [hfin]
    rw [hcount]
    calc (zetaZeroCount T : ℝ) ≤ C * T * Real.log T := hC T hT
      _ ≤ C * T * Real.log (N * T) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC0 (by linarith))
          apply Real.log_le_log (by positivity : (0 : ℝ) < T)
          exact le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ T)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  · have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    have hχ0 : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply hχ
      rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ), h]
      exact DirichletCharacter.changeLevel_one _
    have hprim : DirichletCharacter.IsPrimitive χ.primitiveCharacter :=
      DirichletCharacter.primitiveCharacter_isPrimitive χ
    obtain ⟨C, hC0, hC⟩ := zeroCount_bound_nonprincipal χ.primitiveCharacter hχ0 hprim
    refine ⟨C, hC0, ?_⟩
    intro T hT
    have hcount : zeroCount χ T = zeroCountN χ.primitiveCharacter hχ0 T := by
      have hfin : zerosUpTo χ T = zerosUpToN χ.primitiveCharacter hχ0 T := by
        ext ρ
        rw [zerosUpTo_mem, zerosUpToN_mem, LZeros_eq_primitiveCharacter]
      unfold zeroCount zeroCountN
      rw [hfin]
    rw [hcount]
    have hqN : χ.conductor ≤ N :=
      Nat.le_of_dvd (NeZero.pos N) (DirichletCharacter.conductor_dvd_level χ)
    have hqpos : (0 : ℝ) < (χ.conductor : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
    have hlog : Real.log (χ.conductor * T) ≤ Real.log (N * T) := by
      apply Real.log_le_log _ _
      · exact mul_pos hqpos (by linarith)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqN) (by linarith)
    calc (zeroCountN χ.primitiveCharacter hχ0 T : ℝ)
        ≤ C * T * Real.log (χ.conductor * T) := hC T hT
      _ ≤ C * T * Real.log (N * T) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg hC0 (by linarith))

/-- (Z) Zero-sum estimate (Bach (4), the step where GRH is used). Under
GRH every zero has `|x^ρ| = √x` (`zero_abs_pow`, proved in `Basic.lean`);
zero counting (N) controls the tail. Stated as a `tsum` over the zero
set; the truncated form follows by partial summation given (N).
TARGET. -/
theorem zeroSum_tsum_bound {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      Summable (fun ρ : LZeros χ => (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))) ∧
      ‖∑' ρ : LZeros χ, (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ ≤ C * Real.sqrt x * Real.log p := by
  sorry

/-- (E) Truncated explicit formula (LLS Lemma 2.1 shape). Under GRH, the
unsmoothed sum equals the main term minus the zero sum truncated at
height `T`, with an explicit error term. The error's `x·log²/T` piece is
the tail of the zero sum; the `log` piece is the archimedean terms.
TARGET — needs (P) + (N) + (Z). -/
theorem explicitFormula_truncated (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ T : ℝ, 1 ≤ x → 1 ≤ T →
      ‖chebPsi χ x - mainTerm χ x
        + ∑ ρ ∈ zerosUpTo χ T, (x : ℂ) ^ ρ / ρ‖ ≤
        C * (x * (Real.log (N * x)) ^ 2 / T + Real.log (N * x)) := by
  sorry

/-- (E-smooth) Smoothed explicit bound (the usable form for 770/985/695):
under GRH the smoothed sum is the main term up to `O(√x·log²(qx))`.
This is what LLS Lemmas 2.1–2.4 and Bach Lemma 1 consume. TARGET —
needs (P) + (N) + (Z). -/
theorem smoothed_explicit_bound (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log (N * x)) ^ 2 := by
  sorry

/-- (Bach 3) The principal-character case: `|∑_{n<x} Λ(n)(1-n/x) - x/2|
≤ √x/20 + 3`. Same shape as (4) with `χ = 1` (ζ case); the pole at
`s = 1` contributes `x/2`. TARGET — needs (P) + (N for ζ) + (Z for ζ). -/
theorem bach_lemma1_part3 {x : ℝ} (hx : 1 ≤ x) (hGRH : GRHZerosOnLine) :
    ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2‖ ≤
      Real.sqrt x / 20 + 3 := by
  sorry

/-- (Bach 4) The non-principal case: `|∑_{n<x} Λ(n)χ(n)(1-n/x)| ≤
C·√x·log p`. The explicit constant `c(p,x)` (MTT16, `≤ 7/9` for
`p ≥ 10^9`, `x ≥ 1099` — the (E) constants, certifiable separately) is
folded into the absolute `C` here; the sharp-constant refinement is a
follow-up lemma, not part of the core. TARGET — needs (P) + (N) + (Z). -/
theorem bach_lemma1_part4 {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hGRH : GRHNonvanishing) (hGRH2 : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x‖ ≤ C * Real.sqrt x * Real.log p := by
  sorry

end ExplicitFormulaCore
