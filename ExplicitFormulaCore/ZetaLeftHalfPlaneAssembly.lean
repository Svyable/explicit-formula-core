import ExplicitFormulaCore.ZetaLeftHalfPlane
import ExplicitFormulaCore.ZetaZeroAvoiding
import ExplicitFormulaCore.ZetaGoodHeight
import ExplicitFormulaCore.ZetaPoleData
import ExplicitFormulaCore.ZetaResidue
import ExplicitFormulaCore.ZetaZeroSum
import ExplicitFormulaCore.ZetaRectangle

/-!
# Explicit-formula core — the ζ left-half-plane bound, assembled (3CORE-3, Dec 9, 2026)

Assembly of (Gζ) `zetaLogDerivLeftHalfPlaneBound` from its three proved
pieces, all unconditional, standard axioms only (see
`research/E-TRACE-3CORE3-ZASM.md`):

* vertical bound + nonvanishing — `zetaLogDerivLeftHalfPlaneVerticalBound`
  (`ZetaLeftHalfPlane.lean`, burner B1);
* quantitative zero-avoiding sequence — `zetaQuantitativeZeroAvoidingSequence`
  (`ZetaZeroAvoiding.lean`, burner B2);
* good-height bound — `zetaLogDerivBoundAtGoodHeight`
  (`ZetaGoodHeight.lean`, burner B3).

The single constant is `max C₁ C₂` of the vertical and good-height
constants; the horizontal clause is the good-height bound applied at
the sequence heights (mirroring `logDerivHorizontalBound_of_goodHeightBound`
in `HorizontalBound.lean`).

Corollaries (both GRH-conditional, via the already-proved
`zetaResidueGapCorrected_of_identities` and
`zetaSmoothedAssemblyGapCorrected_of_gaps`):

* `zetaResidueGapCorrected_of_GRH` — the corrected ζ residue gap, from
  (Rζ) (`zetaRectangleResidueIdentity_of_zetaPoleData`, burner B4) + (Gζ).
* `zetaSmoothedAssemblyGapCorrected_of_GRH` — the corrected ζ smoothed
  assembly `‖ψ_smooth(1,x) − x/2‖ ≤ C·√x·(log x + 1)²`.

This closes the ζ side of the explicit-formula core: with (Rζ) + (Gζ)
proved, the only remaining pieces of `Spec.smoothed_explicit_bound` are
the imprimitive-χ extension (Euler-factor terms) and the truncated
formula + Bach (3)/(4). `Spec.lean` is untouched (its χ = 1 statement
is Lean-proved false as stated; that needs a statement-correction
decision, not a proof attempt).
-/

namespace ExplicitFormulaCore

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory Topology

/-- (Gζ) assembled: the vertical bound + nonvanishing (B1), the
quantitative zero-avoiding sequence (B2), and the good-height bound
(B3). Unconditional. -/
theorem zetaLogDerivLeftHalfPlaneBound_of_goodHeight :
    zetaLogDerivLeftHalfPlaneBound := by
  obtain ⟨C₁, hC₁, hvert, hnonvan⟩ := zetaLogDerivLeftHalfPlaneVerticalBound
  obtain ⟨K, hK0, T, hTlim, hTb, hTgap⟩ := zetaQuantitativeZeroAvoidingSequence
  obtain ⟨C₂, hC₂, hCb⟩ := zetaLogDerivBoundAtGoodHeight K hK0
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_, hnonvan, T, hTlim, ?_, ?_, ?_⟩
  · intro M t
    exact le_trans (hvert M t)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro n
    have h := (hTb n).1
    linarith
  · intro n ρ hEq
    have h := hTgap n ρ
    rw [hEq] at h
    simp only [sub_self, abs_zero] at h
    have hpos : (0 : ℝ) < 1 / ((K + 1) * Real.log (T n + 2)) := by
      apply one_div_pos.mpr
      apply mul_pos (by linarith [hK0])
      apply Real.log_pos
      have hTn := (hTb n).1
      linarith
    linarith [h, hpos]
  · intro n σ hσ1 hσ2
    have hT1 : (1 : ℝ) ≤ T n := by have h := (hTb n).1; linarith
    have hσ1' : -(T n + 1 / 2) ≤ σ := by
      have h := (hTb n).1
      linarith [hσ1]
    have hbound := hCb (T n) hT1 (hTgap n) σ hσ1' hσ2
    constructor
    · exact le_trans hbound.1
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    · exact le_trans hbound.2
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- The corrected ζ residue gap, under GRH: (Rζ) + (Gζ) close it. -/
theorem zetaResidueGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
    zetaResidueGapCorrected :=
  zetaResidueGapCorrected_of_identities hGRH
    zetaRectangleResidueIdentity_of_zetaPoleData
    zetaLogDerivLeftHalfPlaneBound_of_goodHeight

/-- The corrected ζ smoothed assembly, under GRH:
`‖ψ_smooth(1,x) − x/2‖ ≤ C·√x·(log x + 1)²`. -/
theorem zetaSmoothedAssemblyGapCorrected_of_GRH (hGRH : GRHZerosOnLine) :
    zetaSmoothedAssemblyGapCorrected :=
  zetaSmoothedAssemblyGapCorrected_of_gaps
    (zetaResidueGapCorrected_of_GRH hGRH)
    (zetaZeroSumMultiplicityBoundGapCorrected_of_GRH hGRH)

#print axioms zetaLogDerivLeftHalfPlaneBound_of_goodHeight
#print axioms zetaResidueGapCorrected_of_GRH
#print axioms zetaSmoothedAssemblyGapCorrected_of_GRH

end ExplicitFormulaCore
