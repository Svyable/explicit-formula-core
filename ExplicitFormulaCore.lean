-- Root module: the proved core only. `Spec.lean` is the work list, not a
-- dependency — lanes never import it.
import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Chebyshev
import ExplicitFormulaCore.Continuity
import ExplicitFormulaCore.Perron
import ExplicitFormulaCore.CompletedGrowth
import ExplicitFormulaCore.ZeroCounting
import ExplicitFormulaCore.ZetaZeroCounting
import ExplicitFormulaCore.ZeroSum
import ExplicitFormulaCore.ExplicitFormula
import ExplicitFormulaCore.Digamma
import ExplicitFormulaCore.LogDeriv
import ExplicitFormulaCore.SmoothedBound
import ExplicitFormulaCore.Multiplicity
import ExplicitFormulaCore.ZetaBound
import ExplicitFormulaCore.ZetaInterval
import ExplicitFormulaCore.ZetaAssembly
import ExplicitFormulaCore.Residue
import ExplicitFormulaCore.ZetaRectangle
import ExplicitFormulaCore.ZetaZeroSum
import ExplicitFormulaCore.LeftHalfPlane
import ExplicitFormulaCore.ZetaResidue
import ExplicitFormulaCore.HorizontalBound
import ExplicitFormulaCore.Rectangle
import ExplicitFormulaCore.RectanglePoles
