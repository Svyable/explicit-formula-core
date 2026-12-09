import ExplicitFormulaCore.Multiplicity
import ExplicitFormulaCore.ResidueCorrected
import ExplicitFormulaCore.RectanglePoles
import ExplicitFormulaCore.PoleData

/-!
# Explicit-formula core — exponent-2 assembly (3CORE-2, Dec 9, 2026)

The first end-to-end (E) payoff of the core: the exponent-2 smoothed
bound for primitive `χ ≠ 1`, conditional on GRH (which enters only as
the explicit hypothesis `hGRH`). Pure assembly — no new proof work:

* `hSum` from `zeroSumMultiplicityBoundGap_of_GRH` (Multiplicity.lean);
* `hR` from `rectangleResidueIdentity_of_poleData` (RectanglePoles.lean),
  with the pole data discharged by `perronPoleData_of_primitive`
  (PoleData.lean) — it takes the avoidance hypothesis as an intro, so
  any `T` works and no quantitative sequence is needed here;
* `hRes` from `smoothedExplicitResidueGapCorrected_of_corrected_identities`
  (ResidueCorrected.lean);
* conclusion from `smoothed_explicit_bound_exp2_of_corrected_gaps`
  (Multiplicity.lean).
-/

namespace ExplicitFormulaCore

variable {N : ℕ} [NeZero N]

/-- The exponent-2 smoothed bound for primitive `χ ≠ 1`, under GRH.
GRH-conditional: `hGRH` is an explicit hypothesis of the theorem. -/
theorem smoothed_explicit_bound_exp2_of_primitive (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (hGRH : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖chebPsiSmooth χ x - mainTermSmooth χ x‖ ≤
        C * Real.sqrt x * (Real.log ((N : ℝ) * x)) ^ 2 := by
  have hR : rectangleResidueIdentity χ :=
    rectangleResidueIdentity_of_poleData χ (fun x hx M hM T hT _havoid =>
      perronPoleData_of_primitive hχ hprim hx hM hT)
  have hRes : smoothedExplicitResidueGapCorrected χ :=
    smoothedExplicitResidueGapCorrected_of_corrected_identities χ hprim hχ hGRH hR
  have hSum : zeroSumMultiplicityBoundGap χ :=
    zeroSumMultiplicityBoundGap_of_GRH χ hχ hGRH
  exact smoothed_explicit_bound_exp2_of_corrected_gaps χ hχ hRes hSum

#print axioms smoothed_explicit_bound_exp2_of_primitive

end ExplicitFormulaCore
