import ExplicitFormulaCore.Residue
import ExplicitFormulaCore.ZetaZeroSum
import ExplicitFormulaCore.ZetaRectangle

/-!
# Explicit-formula core — the ζ residue identity (3CORE-2, ZRES burner, Dec 9, 2026)

Burner 3CORE-2 (zeta residue). Status: **CONDITIONAL REDUCTION, not a full
proof** — see `research/E-TRACE-ZRES.md` for the trace and the exact
verdict. The corrected ζ residue gap `zetaResidueGapCorrected` (def in
`ZetaRectangle.lean`: `‖ψ_smooth(1,x) − x/2 + ∑' ρ, m_ρ·x^ρ/(ρ(ρ+1))‖
≤ C·(log x + 1)`) is reduced here to two exact analytic inputs, both
stated as `Prop` defs below:

* `zetaLogDerivLeftHalfPlaneBound` (Gζ) — the `(ζ'/ζ)` growth bound on
  the left half-plane, in the **corrected** form with `M` inside the
  logarithm: `‖(ζ'/ζ)(-(M+1/2)+it)‖ ≤ C·(log (M+|t|+2))²`, plus
  nonvanishing of `ζ` on those lines, plus a sequence `Tₙ → ∞` with
  `Tₙ ≥ n`, avoiding all zero ordinates, carrying the horizontal bound
  `O(log²(Tₙ+2))` for `σ ∈ [-(n+1/2), 2]`. The `M`-independent form
  (as in `Residue.lean`'s `logDerivLeftHalfPlaneBound`) is FALSE:
  `(ζ'/ζ)(-(M+1/2)) ~ -log M` (functional equation + digamma
  reflection; see the LHP burner's `LeftHalfPlane.lean` header and
  `research/E-TRACE-LHP.md`). The corrected form is what the parallel
  LHP burner is proving (vertical clause proved there for primitive
  `χ ≠ 1`; the ζ case and the horizontal clause are still open).
* `zetaRectangleResidueIdentity` (Rζ) — the finite-rectangle residue
  identity for the ζ Perron integrand on `[-(M+1/2), 2] × [-T, T]`:
  the four-term boundary integral equals `2πi` times (the `s = 1`
  pole term `x/2` + the archimedean residues `zetaArchimedeanResidue`
  − the multiplicity-weighted finite zero sum). The `s = 1` pole term
  is the proved limit `perronIntegrand_residue_one` (`ZetaBound.lean`:
  `(s−1)·perronIntegrand → x/2`). Unlike even `χ ≠ 1` there is no
  double pole at `s = 0` (`ζ(0) = −1/2 ≠ 0`): the `s = 0` residue is
  the constant `−(ζ'/ζ)(0)`, the `s = −1` residue is `(ζ'/ζ)(−1)/x`,
  and the trivial zeros `−2k` contribute the `trivialZeroTerm` sum
  (same values as the even-`χ` case in `Residue.lean`).

What IS proved in this file (all exit 0, standard axioms only):

* The ζ differentiability of the Perron integrand away from `s = 1`
  (`differentiableAt_perronIntegrand_zeta`, via Mathlib's
  `differentiableAt_riemannZeta`), and continuity on `Re s = 2` and
  on the far-left lines.
* Integrability of the ζ Perron integrand on `Re s = 2`
  (`perronIntegrand_zeta_integrable_re_two`) and on the far-left
  lines (`zetaPerronIntegrand_integrable_re_neg`, fixed `M`).
* The far-left pointwise bounds (`zetaPerronIntegrand_norm_le_re_neg`,
  denominator `(1/4)(1+t²)`; `zetaPerronIntegrand_norm_le_re_neg_decayM`,
  denominator `M²/2`) and the far-left vanishing, full
  (`zetaFarLeftIntegral_tendsto_zero`) and truncated
  (`zetaFarLeftTruncIntegral_tendsto_zero`). The corrected (Gζ) makes
  the `Residue.lean` dominated-convergence argument fail (the
  majorant `log²(M+|t|+2)/(1+t²)` is `M`-dependent), so the vanishing
  is proved by splitting at `|t| = M`: the `|t| ≤ M` piece uses the
  `M²/2` denominator bound, the `|t| > M` piece is the tail of the
  `M`-independent majorant `log²(2(|t|+2))/(1+t²)`.
* The archimedean bound (`zetaArchimedeanResidue_bound`,
  `O(log x + 1)` uniformly in `M`), the archimedean limit
  (`zetaArchimedeanResidue_tendsto_limit`) and its bound
  (`zetaArchimedeanLimit_bound`).
* The assembly `zetaResidueGapCorrected_of_identities`: (Rζ) + (Gζ)
  + GRH imply `zetaResidueGapCorrected`. The horizontal vanishing is
  the reused χ-general `horizontalIntegral_tendsto_zero_left`
  (`Residue.lean`, at `N = 1`); summability is the proved
  `zetaZeroSumMultiplicityBoundGapCorrected_of_GRH` (`ZetaZeroSum.lean`).

Note on the route in the task: the rectangle `[1/2+ε, 2] × [−T, T]`
does NOT give this gap. Under GRH it contains no zero (all zeros are
on `Re s = 1/2`), so it only yields `ψ − x/2 = O(x^{1/2+ε})` — the
zero sum never appears and the `O(log x + 1)` form is unreachable
that way. The residue gap needs the shift to `Re s → −∞` (the
`Residue.lean` route), which is what is implemented here; the §3
estimates of `ZetaRectangle.lean` are the vertical/horizontal inputs
for the `[1/2+ε, 2]` rectangle, not for this route.

No other file is modified. `Spec.lean` is untouched (its level-1
instance is false as stated; that needs a statement-correction
decision from the parent/Sven, not from this burner).
-/

namespace ExplicitFormulaCore

open Real Filter Topology MeasureTheory
open scoped BigOperators MeasureTheory Topology

/-! ## The two exact missing inputs -/

/-- (Gζ) The `(ζ'/ζ)` growth bound on the left half-plane, in the exact
form the contour shift consumes, with the **corrected** vertical clause:
`M` is inside the logarithm. The `M`-independent form is false
(`(ζ'/ζ)(-(M+1/2)) ~ -log M` by the functional equation + digamma
reflection — see the LHP burner). The horizontal clause is stated with
`log²(Tₙ+2)`; it follows from the natural functional-equation bound
`log²(n+Tₙ+2)` up to a constant, since `Tₙ ≥ n` gives
`log(n+Tₙ+2) ≤ log 2 + log(Tₙ+2)` and `log(Tₙ+2) ≥ log 2`. -/
def zetaLogDerivLeftHalfPlaneBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2) ∧
    (∀ M : ℕ, ∀ t : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0) ∧
    ∃ T : ℕ → ℝ, Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, (n : ℝ) ≤ T n) ∧
      (∀ n : ℕ, ∀ ρ : LZeros (1 : DirichletCharacter ℂ 1), |ρ.1.im| ≠ T n) ∧
      ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ + T n * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ + T n * Complex.I)‖
          ≤ C * (Real.log (T n + 2)) ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ - T n * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ - T n * Complex.I)‖
          ≤ C * (Real.log (T n + 2)) ^ 2

/-- The archimedean residue contribution inside the rectangle
`[-(M+1/2), 2] × [-T, T]` for ζ: the residues of the Perron integrand
at `s = 0` (simple pole of the kernel, `(ζ'/ζ)(0)` finite since
`ζ(0) = -1/2 ≠ 0`: residue `-(ζ'/ζ)(0)`), at `s = -1` (simple pole of
the kernel, residue `(ζ'/ζ)(-1)/x`), and at the trivial zeros `-2k ≤ M`
(residue `-x^{-2k}/(2k(2k-1))`, i.e. `trivialZeroTerm`). The `s = 1`
pole (residue `x/2`) is kept separate in the identity (Rζ). -/
noncomputable def zetaArchimedeanResidue (x : ℝ) (M : ℕ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
    + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)
    + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k

/-- The limit of `zetaArchimedeanResidue x M` as `M → ∞`: the fixed
`s = 0` / `s = -1` terms plus the full trivial-zero series. -/
noncomputable def zetaArchimedeanLimit (x : ℝ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
    + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)
    + ∑' k : ℕ, trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k

/-- (Rζ) The finite-rectangle residue identity for the ζ Perron
integrand on `[-(M+1/2), 2] × [-T, T]`, in exactly the four-term
boundary form of `Residue.lean`'s `rectangleResidueIdentity`: the
boundary integral equals `2πi` times (the `s = 1` pole term `x/2`
+ the archimedean residues − the multiplicity-weighted finite zero
sum). The residue of the integrand at a nontrivial zero `ρ` is
`-zeroSumMultTerm 1 x ρ` (the `(ζ'/ζ)` residue is the multiplicity
`m_ρ`, the kernel contributes `x^ρ/(ρ(ρ+1))`); the `s = 1` residue
`x/2` is the proved limit `perronIntegrand_residue_one`. `T` must
avoid every zero ordinate so that no zero lies on the horizontal
boundary. -/
def zetaRectangleResidueIdentity : Prop :=
  ∀ x : ℝ, 1 ≤ x → ∀ M : ℕ, 1 ≤ M → ∀ T : ℝ, 1 ≤ T →
    (∀ ρ : LZeros (1 : DirichletCharacter ℂ 1), |ρ.1.im| ≠ T) →
    (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T * Complex.I))
      - (∫ σ : ℝ in (-(M + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ + T * Complex.I))
      + Complex.I • (∫ t : ℝ in -T..T, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
      - Complex.I • (∫ t : ℝ in -T..T,
          perronIntegrand (1 : DirichletCharacter ℂ 1) x ((-(M + 1 / 2 : ℝ)) + t * Complex.I))
      = 2 * Real.pi * Complex.I *
          ((x : ℂ) / 2 + zetaArchimedeanResidue x M
            - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) T, zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)

/-! ## §1. Differentiability and continuity for the ζ integrand -/

/-- The ζ Perron integrand is differentiable wherever `ζ` does not
vanish and `s ≠ 0, -1, 1` (mirror of `differentiableAt_perronIntegrand`,
with `differentiableAt_riemannZeta` in place of
`DirichletCharacter.differentiable_LFunction`). -/
theorem differentiableAt_perronIntegrand_zeta {x : ℝ} (hx : 0 < x) {s : ℂ} (hs1 : s ≠ 1)
    (hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0)
    (hs0 : s ≠ 0) (hs1' : s + 1 ≠ 0) :
    DifferentiableAt ℂ (perronIntegrand (1 : DirichletCharacter ℂ 1) x) s := by
  have hLdiff : DifferentiableAt ℂ
      (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact differentiableAt_riemannZeta hs1
  have hLderiv : DifferentiableAt ℂ
      (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))) s := by
    have ha : AnalyticAt ℂ riemannZeta s :=
      analyticOn_riemannZeta s (Set.mem_compl_singleton_iff.mpr hs1)
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact ha.deriv.differentiableAt
  unfold perronIntegrand
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul
    · apply DifferentiableAt.neg
      apply DifferentiableAt.div
      · exact hLderiv
      · exact hLdiff
      · exact hL
    · exact (differentiable_id.const_cpow
        (Or.inl (by exact_mod_cast (ne_of_gt hx)))).differentiableAt
  · fun_prop
  · exact mul_ne_zero hs0 hs1'

/-- The ζ Perron integrand is continuous on the line `Re s = 2`. -/
theorem continuous_perronIntegrand_zeta_re_two {x : ℝ} (hx : 1 ≤ x) :
    Continuous (fun t : ℝ => perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I)) := by
  have hx0 : (0:ℝ) < x := by linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs1 : (2:ℂ) + t * Complex.I ≠ 1 := by
    intro h
    have hre : ((2:ℂ) + t * Complex.I).re = 1 := by rw [h]; simp
    simp at hre
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (2 + t * Complex.I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1)
      (Or.inr hs1) (by simp)
  have hs0 : (2:ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have hre : ((2:ℂ) + t * Complex.I).re = 0 := by rw [h]; simp
    simp at hre
  have hs1' : (2:ℂ) + t * Complex.I + 1 ≠ 0 := by
    intro h
    have hre : ((2:ℂ) + t * Complex.I + 1).re = 0 := by rw [h]; simp
    simp at hre
    norm_num at hre
  have hinner : ContinuousAt (fun t : ℝ => (2:ℂ) + t * Complex.I) t :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  have hcomp : ContinuousAt (perronIntegrand (1 : DirichletCharacter ℂ 1) x ∘ (fun t : ℝ => (2:ℂ) + t * Complex.I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (2:ℂ) + t * Complex.I)
      ((differentiableAt_perronIntegrand_zeta hx0 hs1 hL hs0 hs1').continuousAt) hinner
  simpa [Function.comp_def] using hcomp

/-- Integrability of the ζ Perron integrand on `Re s = 2`. -/
theorem perronIntegrand_zeta_integrable_re_two {x : ℝ} (hx : 1 ≤ x) :
    MeasureTheory.Integrable (fun t : ℝ => perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I)) := by
  refine MeasureTheory.Integrable.mono'
    (integrable_inv_one_add_sq.const_mul (logDerivBound (1 : DirichletCharacter ℂ 1) * x ^ 2))
    ((continuous_perronIntegrand_zeta_re_two hx).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => perronIntegrand_norm_le_of_re_two (1 : DirichletCharacter ℂ 1) hx)

/-- Continuity of the ζ Perron integrand on the far-left vertical line
`Re s = -(M+1/2)`, conditional on the nonvanishing clause of (Gζ).
The points `s = 0`, `s = -1` and `s = 1` are not on this line
(`M : ℕ` forces `Re s = -(M+1/2)`, a negative half-integer). -/
theorem continuous_perronIntegrand_zeta_re_neg (hG : zetaLogDerivLeftHalfPlaneBound)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} :
    Continuous (fun t : ℝ => perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)) := by
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG
  have hx0 : (0:ℝ) < x := by linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-(M + 1 / 2 : ℝ) + t * Complex.I) ≠ 0 :=
    hnonvan M t
  have hs1 : (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) ≠ 1 := by
    intro h
    have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re = 1 := by rw [h]; simp
    have hre2 : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re = -((M : ℝ) + 1 / 2) := by simp
    rw [hre2] at hre
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hs0 : (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re = 0 := by rw [h]; simp
    have hre2 : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)).re = -((M : ℝ) + 1 / 2) := by simp
    rw [hre2] at hre
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hs1' : (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1 ≠ 0 := by
    intro h
    have hre : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1).re = 0 := by rw [h]; simp
    have hre2 : ((-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ) + 1).re = 1 / 2 - (M : ℝ) := by simp; ring
    rw [hre2] at hre
    have hcast : (M : ℝ) = 1 / 2 := by linarith
    have h2r : ((2 * M : ℕ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 2 * M = 1 := by exact_mod_cast h2r
    omega
  have hinner : ContinuousAt
      (fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ)) t := by
    fun_prop
  have hcomp : ContinuousAt
      (perronIntegrand (1 : DirichletCharacter ℂ 1) x ∘ (fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ))) t :=
    ContinuousAt.comp (f := fun t : ℝ => (-(M + 1 / 2 : ℝ) + t * Complex.I : ℂ))
      ((differentiableAt_perronIntegrand_zeta hx0 hs1 hL hs0 hs1').continuousAt) hinner
  simpa [Function.comp_def] using hcomp

/-! ## §2. Pointwise bounds on the far-left line -/

/-- Pointwise bound for the ζ Perron integrand on the far-left vertical
line `Re s = -(M+1/2)`, conditional on the corrected (Gζ) vertical
clause. The denominator bound `‖s‖·‖s+1‖ ≥ (1/4)(1+t²)` is the one
from `Residue.lean`'s `perronIntegrand_norm_le_re_neg`; only the
`(ζ'/ζ)` input changes (the `M`-dependent logarithm). -/
theorem zetaPerronIntegrand_norm_le_re_neg {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} {t : ℝ} :
    ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 := hG M t
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (-(M + 1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x) s, hsre]
  have hden : (1/4 : ℝ) * (1 + t ^ 2) ≤ ‖s * (s + 1)‖ := by
    have hsq1 : ‖s‖ ^ 2 = (M + 1 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hsq2 : ‖s + 1‖ ^ 2 = (M - 1 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hs]
      ring
    have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hsqMp : (1/4 : ℝ) ≤ (M + 1 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (M : ℝ), hM0]
    have hsqMm : (1/4 : ℝ) ≤ (M - 1 / 2 : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · subst h0; norm_num
      · have h1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hpos
        nlinarith [mul_nonneg (show (0:ℝ) ≤ (M : ℝ) - 1 by linarith) hM0]
    have h1 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s‖ := by
      have h1a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq1]
        nlinarith [sq_nonneg t, hsqMp]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1a
    have h2 : (1/2 : ℝ) * Real.sqrt (1 + t ^ 2) ≤ ‖s + 1‖ := by
      have h2a : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) ^ 2 ≤ ‖s + 1‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), hsq2]
        nlinarith [sq_nonneg t, hsqMm]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h2a
    have hsqrt : ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2))
        * ((1/2 : ℝ) * Real.sqrt (1 + t ^ 2)) = (1/4) * (1 + t ^ 2) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2)]
      ring
    calc (1/4 : ℝ) * (1 + t ^ 2)
        = ((1/2) * Real.sqrt (1 + t ^ 2)) * ((1/2) * Real.sqrt (1 + t ^ 2)) :=
          hsqrt.symm
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg]
  have hnum : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ * x ^ (-(M + 1 / 2 : ℝ))
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * x ^ (-(M + 1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hLbound
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
  have hdenpos : (0:ℝ) < (1/4) * (1 + t ^ 2) := by positivity
  have htarget : C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
        / ((1/4) * (1 + t ^ 2))
      = C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * x ^ (-(M + 1 / 2 : ℝ))
          * (4 * (1 + t ^ 2)⁻¹) := by
    field_simp
  rw [← htarget]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg hC (sq_nonneg _))
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _))
    hnum hdenpos hden

/-- Pointwise decay of the far-left ζ integrand in `M`: the denominator
`‖s‖·‖s+1‖ ≥ (M+1/2)(M-1/2) ≥ M²/2` (via `|Re s| ≤ ‖s‖`) gives the
`O(log²(M+|t|+2)/M²)` bound. This is the bound the `|t| ≤ M` piece of
the far-left vanishing uses; the `Residue.lean` `O(1/M)` bound is too
weak once integrated over a length-`2M` interval. -/
theorem zetaPerronIntegrand_norm_le_re_neg_decayM {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ M : ℕ, ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-(M + 1 / 2 : ℝ) + t * Complex.I)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) {t : ℝ} :
    ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ (2 * C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2) / (M : ℝ) ^ 2 := by
  set s : ℂ := -(M + 1 / 2 : ℝ) + t * Complex.I with hs
  have hsre : s.re = -(M + 1 / 2 : ℝ) := by simp [hs]
  have hLbound : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 := hG M t
  have hpow : ‖(x : ℂ) ^ s‖ = x ^ (-(M + 1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < x) s, hsre]
  have hM1 : (1:ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hden : (M : ℝ) ^ 2 / 2 ≤ ‖s * (s + 1)‖ := by
    have h1 : (M + 1 / 2 : ℝ) ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hsre, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (M : ℝ) + 1 / 2)] at h
      exact h
    have h2 : (M - 1 / 2 : ℝ) ≤ ‖s + 1‖ := by
      have h := Complex.abs_re_le_norm (s + 1)
      have hre : (s + 1).re = -((M : ℝ) - 1 / 2) := by simp [hs]; ring
      rw [hre, abs_neg] at h
      exact le_trans (le_abs_self _) h
    have hprod : (M : ℝ) ^ 2 / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := by
      nlinarith [hM1]
    calc (M : ℝ) ^ 2 / 2 ≤ (M + 1 / 2 : ℝ) * (M - 1 / 2 : ℝ) := hprod
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      _ = ‖s * (s + 1)‖ := (norm_mul _ _).symm
  have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hnum : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
      / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ * x ^ (-(M + 1 / 2 : ℝ))
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 := by
    calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ * x ^ (-(M + 1 / 2 : ℝ))
        ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * 1 :=
          mul_le_mul hLbound hxpow (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)
            (mul_nonneg hC (sq_nonneg _))
      _ = C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 := mul_one _
  have htarget : (2 * C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2) / (M : ℝ) ^ 2
      = (C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2) / ((M : ℝ) ^ 2 / 2) := by
    field_simp
  unfold perronIntegrand
  rw [norm_div, norm_mul, hpow, norm_neg, htarget]
  exact div_le_div₀ (mul_nonneg hC (sq_nonneg _)) hnum (by positivity) hden

/-! ## §3. Integrability on the far-left line (fixed `M`) -/

/-- Integrability of the ζ Perron integrand on the far-left vertical
line, conditional on (Gζ). At fixed `M` the majorant is
`log²(M+|t|+2)/(1+t²)`, integrable since
`log(M+|t|+2) ≤ log(M+2) + log(|t|+2)`. -/
theorem zetaPerronIntegrand_integrable_re_neg (hG : zetaLogDerivLeftHalfPlaneBound)
    {x : ℝ} (hx : 1 ≤ x) {M : ℕ} :
    MeasureTheory.Integrable
      (fun t : ℝ => perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)) := by
  have hG' := hG
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG'
  have hM0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hdom : MeasureTheory.Integrable (fun t : ℝ =>
      ((C * 8) * (Real.log ((M : ℝ) + 2)) ^ 2) * (1 + t ^ 2)⁻¹
        + (C * 8) * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹)) :=
    (integrable_inv_one_add_sq.const_mul _).add
      (integrable_log_sq_div_one_add_sq.const_mul _)
  refine MeasureTheory.Integrable.mono' hdom
    ((continuous_perronIntegrand_zeta_re_neg hG hx).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  have hA := zetaPerronIntegrand_norm_le_re_neg hC hbound hx (M := M) (t := t)
  have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hlog1 : Real.log ((M : ℝ) + |t| + 2)
      ≤ Real.log ((M : ℝ) + 2) + Real.log (|t| + 2) := by
    have hle : (M : ℝ) + |t| + 2 ≤ ((M : ℝ) + 2) * (|t| + 2) := by
      have habs := abs_nonneg t
      nlinarith [mul_nonneg hM0 habs]
    have hpos : (0:ℝ) < (M : ℝ) + |t| + 2 := by
      have habs := abs_nonneg t
      linarith
    calc Real.log ((M : ℝ) + |t| + 2)
        ≤ Real.log (((M : ℝ) + 2) * (|t| + 2)) := Real.log_le_log hpos hle
      _ = Real.log ((M : ℝ) + 2) + Real.log (|t| + 2) :=
          Real.log_mul (by positivity : ((M : ℝ) + 2) ≠ 0)
            (by positivity : (|t| + 2) ≠ 0)
  have hlog2 : (Real.log ((M : ℝ) + |t| + 2)) ^ 2
      ≤ 2 * (Real.log ((M : ℝ) + 2)) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2 := by
    have hb : (0:ℝ) ≤ Real.log ((M : ℝ) + 2) := by
      apply Real.log_nonneg
      linarith
    have hc : (0:ℝ) ≤ Real.log (|t| + 2) := by
      apply Real.log_nonneg
      have habs := abs_nonneg t
      linarith
    have ha : (0:ℝ) ≤ Real.log ((M : ℝ) + |t| + 2) := by
      apply Real.log_nonneg
      have habs := abs_nonneg t
      linarith
    nlinarith [hlog1, hb, hc, ha, sq_nonneg (Real.log ((M : ℝ) + 2) - Real.log (|t| + 2))]
  calc ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ C * (Real.log ((M : ℝ) + |t| + 2)) ^ 2 * 1 * (4 * (1 + t ^ 2)⁻¹) := by
        exact le_trans hA (by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hxpow (mul_nonneg hC (sq_nonneg _)))
    _ = (C * 4) * ((Real.log ((M : ℝ) + |t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
    _ ≤ (C * 4) * ((2 * (Real.log ((M : ℝ) + 2)) ^ 2 + 2 * (Real.log (|t| + 2)) ^ 2) * (1 + t ^ 2)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    _ = ((C * 8) * (Real.log ((M : ℝ) + 2)) ^ 2) * (1 + t ^ 2)⁻¹
          + (C * 8) * ((Real.log (|t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by ring

/-! ## §4. Far-left vanishing -/

/-- Real-analysis input: `4C·log²(2M+2)/M → 0` as `M → ∞` (natural
numbers), from the proved `tendsto_log_sq_div_atTop` at `N = 1`
composed with `T = 2M`. -/
theorem tendsto_four_mul_log_sq_two_mul_add_two_div {C : ℝ} (_hC : 0 ≤ C) :
    Filter.Tendsto (fun M : ℕ => (4 * C) * (Real.log (2 * (M:ℝ) + 2)) ^ 2 / (M:ℝ))
      Filter.atTop (𝓝 0) := by
  have hcomp := (tendsto_log_sq_div_atTop (N := 1) le_rfl).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  have hmul := hcomp.const_mul (8 * C)
  have hmul0 : Filter.Tendsto
      (fun M : ℕ => (8 * C) * ((Real.log (2 * (M:ℝ) + 2)) ^ 2 / (2 * (M:ℝ))))
      Filter.atTop (𝓝 0) := by
    simpa only [Nat.cast_one, one_mul, mul_zero, Function.comp_apply] using hmul
  refine hmul0.congr (fun M => ?_)
  by_cases hM : (M:ℝ) = 0
  · simp [hM]
  · field_simp
    ring

/-- The far-left vertical integral vanishes as `M → ∞`, conditional on
(Gζ). The `Residue.lean` dominated-convergence proof fails here: the
corrected (Gζ) majorant `log²(M+|t|+2)/(1+t²)` is `M`-dependent. So
split at `|t| = M`: the `|t| ≤ M` piece uses the `M²/2` denominator
bound (`zetaPerronIntegrand_norm_le_re_neg_decayM`), giving
`4C·log²(2M+2)/M → 0`; the `|t| > M` piece is the tail of the
`M`-independent majorant `log²(2(|t|+2))/(1+t²)`, vanishing by the
reused `majorantTailIntegral_tendsto_zero` at `N = 2`. Works even at
`x = 1`, where the `x^{-(M+1/2)}` decay does not help. -/
theorem zetaFarLeftIntegral_tendsto_zero (hG : zetaLogDerivLeftHalfPlaneBound)
    {x : ℝ} (hx : 1 ≤ x) :
    Filter.Tendsto (fun M : ℕ => ∫ t : ℝ,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) := by
  have hG' := hG
  obtain ⟨C, hC, hbound, hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG'
  have htail0 : Filter.Tendsto (fun M : ℕ => ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ,
      (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
      Filter.atTop (𝓝 0) := by
    have h := (majorantTailIntegral_tendsto_zero (N := 2) hC
      (show (1:ℕ) ≤ 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr (fun M => ?_)
    simp
  refine squeeze_zero_norm (a := fun M : ℕ => (4 * C) * (Real.log (2 * (M:ℝ) + 2)) ^ 2 / (M:ℝ)
      + ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ,
          (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) ?_ ?_
  · intro M
    have hdecomp : (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
        = (∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
          + ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I) := by
      have hint := zetaPerronIntegrand_integrable_re_neg hG hx (M := M)
      have h1 : ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)
          = (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
            - ∫ t : ℝ in Set.Ioc (-(M:ℝ)) (M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I) :=
        MeasureTheory.setIntegral_compl measurableSet_Ioc hint
      have h2 : ∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)
          = ∫ t : ℝ in Set.Ioc (-(M:ℝ)) (M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I) :=
        intervalIntegral.integral_of_le (by have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M; linarith)
      rw [h2]
      linear_combination -h1
    have hfirst : ‖∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ (4 * C) * (Real.log (2 * (M:ℝ) + 2)) ^ 2 / (M:ℝ) := by
      by_cases hM0 : M = 0
      · subst hM0
        simp
      · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
        have hpt : ∀ t ∈ Set.uIcc (-(M:ℝ)) (M:ℝ),
            ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
              ≤ (2 * C * (Real.log (2 * (M:ℝ) + 2)) ^ 2) / (M:ℝ) ^ 2 := by
          intro t ht
          have htM : |t| ≤ (M:ℝ) := by
            rw [Set.uIcc_of_le (by have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M; linarith)] at ht
            rw [abs_le]
            constructor <;> linarith [ht.1, ht.2]
          have hle : (Real.log ((M:ℝ) + |t| + 2)) ^ 2 ≤ (Real.log (2 * (M:ℝ) + 2)) ^ 2 := by
            apply sq_le_sq' _ _
            · have h1 : (0:ℝ) < Real.log (2 * (M:ℝ) + 2) := by
                apply Real.log_pos
                have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
                linarith
              have h2 : (0:ℝ) < Real.log ((M:ℝ) + |t| + 2) := by
                apply Real.log_pos
                have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
                have habs := abs_nonneg t
                linarith
              linarith [h1, h2]
            · apply Real.log_le_log (by
                have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
                have habs := abs_nonneg t
                linarith)
              have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
              linarith [htM]
          have hdec := zetaPerronIntegrand_norm_le_re_neg_decayM hC hbound hx hM1 (t := t)
          calc ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
              ≤ (2 * C * (Real.log ((M:ℝ) + |t| + 2)) ^ 2) / (M:ℝ) ^ 2 := hdec
            _ ≤ (2 * C * (Real.log (2 * (M:ℝ) + 2)) ^ 2) / (M:ℝ) ^ 2 := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2 * C)
        have hbound2 := intervalIntegral_bound_of_pointwise
          (f := fun t : ℝ => perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
          (show (-(M:ℝ)) ≤ (M:ℝ) by have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M; linarith) hpt
        calc ‖∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
            ≤ ((M:ℝ) - (-(M:ℝ))) * ((2 * C * (Real.log (2 * (M:ℝ) + 2)) ^ 2) / (M:ℝ) ^ 2) := hbound2
          _ = (4 * C) * (Real.log (2 * (M:ℝ) + 2)) ^ 2 / (M:ℝ) := by
              have hMne : (M:ℝ) ≠ 0 := by exact_mod_cast hM0
              field_simp
              ring
    have htail : ‖∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc.compl,
          ← MeasureTheory.integral_indicator measurableSet_Ioc.compl]
      have hgint : MeasureTheory.Integrable (fun t : ℝ => (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) := by
        have h := (integrable_log_sq_N_div_one_add_sq (show (1:ℕ) ≤ 2 by norm_num)).const_mul (C * 4)
        simpa only [Nat.cast_ofNat, Function.comp_apply] using h
      refine MeasureTheory.norm_integral_le_of_norm_le
        (hgint.indicator measurableSet_Ioc.compl) ?_
      filter_upwards with t
      by_cases ht : t ∈ (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        have hA := zetaPerronIntegrand_norm_le_re_neg hC hbound hx (M := M) (t := t)
        have hxpow : x ^ (-(M + 1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hx (by
            have h0 : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            linarith)
        have htM : (M:ℝ) ≤ |t| := by
          rw [Set.mem_compl_iff, Set.mem_Ioc] at ht
          push Not at ht
          by_cases h1 : (-(M:ℝ)) < t
          · have h2 := ht h1
            rw [abs_of_pos (by linarith : (0:ℝ) < t)]
            linarith
          · push Not at h1
            rw [abs_of_nonpos (by linarith : t ≤ 0)]
            linarith
        have hlogcmp : (Real.log ((M:ℝ) + |t| + 2)) ^ 2 ≤ (Real.log (2 * (|t| + 2))) ^ 2 := by
          apply sq_le_sq' _ _
          · have h1 : (0:ℝ) < Real.log (2 * (|t| + 2)) := by
              apply Real.log_pos
              have habs := abs_nonneg t
              linarith
            have h2 : (0:ℝ) < Real.log ((M:ℝ) + |t| + 2) := by
              apply Real.log_pos
              have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
              have habs := abs_nonneg t
              linarith
            linarith [h1, h2]
          · apply Real.log_le_log (by
              have h0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
              have habs := abs_nonneg t
              linarith)
            have habs := abs_nonneg t
            linarith [htM]
        calc ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
            ≤ C * (Real.log ((M:ℝ) + |t| + 2)) ^ 2 * 1 * (4 * (1 + t ^ 2)⁻¹) := by
              exact le_trans hA (by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hxpow (mul_nonneg hC (sq_nonneg _)))
          _ = (C * 4) * ((Real.log ((M:ℝ) + |t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
          _ ≤ (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hlogcmp (by positivity)
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero]
    calc ‖∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
        = ‖(∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I))
            + ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖ := by
          rw [hdecomp]
      _ ≤ ‖∫ t : ℝ in (-(M:ℝ))..(M:ℝ), perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖
            + ‖∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(M + 1 / 2 : ℝ) + t * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ (4 * C) * (Real.log (2 * (M:ℝ) + 2)) ^ 2 / (M:ℝ)
            + ∫ t : ℝ in (Set.Ioc (-(M:ℝ)) (M:ℝ))ᶜ, (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
          add_le_add hfirst htail
  · exact (by simpa using (tendsto_four_mul_log_sq_two_mul_add_two_div hC).add htail0)

/-- The truncated far-left integral along the (Gζ)-sequence `Tₙ` vanishes
as `n → ∞`, conditional on (Gζ): split into the full integral (vanishes
by `zetaFarLeftIntegral_tendsto_zero`) and the tail (vanishes by the
majorant tail). Mirrors `Residue.lean`'s `farLeftTruncIntegral_tendsto_zero`. -/
theorem zetaFarLeftTruncIntegral_tendsto_zero (hG : zetaLogDerivLeftHalfPlaneBound)
    {x : ℝ} (hx : 1 ≤ x)
    (T : ℕ → ℝ) (hTlim : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTn : ∀ n : ℕ, (n : ℝ) ≤ T n) :
    Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) := by
  have hG' := hG
  obtain ⟨C, hC, hbound, _hnonvan, _T, _hTlim, _hTn, _hTavoid, _hTbound⟩ := hG'
  have hfull : Filter.Tendsto (fun n : ℕ => ∫ t : ℝ,
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I))
      Filter.atTop (𝓝 0) :=
    zetaFarLeftIntegral_tendsto_zero hG hx
  have hfullnorm : Filter.Tendsto (fun n : ℕ => ‖∫ t : ℝ,
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
      Filter.atTop (𝓝 0) := by
    simpa using hfull.norm
  have htail : Filter.Tendsto (fun n : ℕ => ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
      (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
      Filter.atTop (𝓝 0) := by
    have h := (majorantTailIntegral_tendsto_zero (N := 2) hC
      (show (1:ℕ) ≤ 2 by norm_num)).comp hTlim
    refine h.congr (fun n => ?_)
    simp
  have hdecomp : ∀ n : ℕ, ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)
      = (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I))
        - ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
            perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I) := by
    intro n
    have hTn0 : (0:ℝ) ≤ T n := le_trans (Nat.cast_nonneg n) (hTn n)
    have hint := zetaPerronIntegrand_integrable_re_neg hG hx (M := n)
    have h1 : ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)
        = (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          - ∫ t : ℝ in Set.Ioc (-(T n)) (T n),
              perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I) :=
      MeasureTheory.setIntegral_compl measurableSet_Ioc hint
    have h2 : ∫ t : ℝ in (-(T n))..(T n),
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)
        = ∫ t : ℝ in Set.Ioc (-(T n)) (T n),
            perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I) :=
      intervalIntegral.integral_of_le (by linarith)
    rw [h2]
    linear_combination h1
  have htailF : ∀ n : ℕ, ‖∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
          (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro n
    have hgOn : MeasureTheory.IntegrableOn
        (fun t : ℝ => (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
        (Set.Ioc (-(T n)) (T n))ᶜ MeasureTheory.volume := by
      have h := (integrable_log_sq_N_div_one_add_sq (show (1:ℕ) ≤ 2 by norm_num)).const_mul (C * 4)
      have h2 : MeasureTheory.Integrable (fun t : ℝ => (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹)) := by
        simpa only [Nat.cast_ofNat, Function.comp_apply] using h
      exact h2.integrableOn
    refine MeasureTheory.norm_integral_le_of_norm_le
      (μ := MeasureTheory.volume.restrict (Set.Ioc (-(T n)) (T n))ᶜ)
      hgOn ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc.compl]
    filter_upwards with t ht
    have htM : (n:ℝ) ≤ |t| := by
      have hTn' : (n:ℝ) ≤ T n := hTn n
      have habs : (T n) ≤ |t| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc] at ht
        push Not at ht
        by_cases h1 : (-(T n)) < t
        · have h2 := ht h1
          rw [abs_of_pos (by linarith : (0:ℝ) < t)]
          linarith
        · push Not at h1
          rw [abs_of_nonpos (by linarith : t ≤ 0)]
          linarith
      linarith [hTn', habs]
    have hA := zetaPerronIntegrand_norm_le_re_neg hC hbound hx (M := n) (t := t)
    have hxpow : x ^ (-(n + 1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx (by
        have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)
    have hlogcmp : (Real.log ((n : ℝ) + |t| + 2)) ^ 2 ≤ (Real.log (2 * (|t| + 2))) ^ 2 := by
      apply sq_le_sq' _ _
      · have h1 : (0:ℝ) < Real.log (2 * (|t| + 2)) := by
          apply Real.log_pos
          have habs := abs_nonneg t
          linarith
        have h2 : (0:ℝ) < Real.log ((n : ℝ) + |t| + 2) := by
          apply Real.log_pos
          have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs := abs_nonneg t
          linarith
        linarith [h1, h2]
      · apply Real.log_le_log (by
          have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have habs := abs_nonneg t
          linarith)
        have habs := abs_nonneg t
        linarith [htM]
    calc ‖perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ C * (Real.log ((n : ℝ) + |t| + 2)) ^ 2 * 1 * (4 * (1 + t ^ 2)⁻¹) := by
          exact le_trans hA (by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hxpow (mul_nonneg hC (sq_nonneg _)))
      _ = (C * 4) * ((Real.log ((n : ℝ) + |t| + 2)) ^ 2 * (1 + t ^ 2)⁻¹) := by ring
      _ ≤ (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hlogcmp (by positivity)
  have hbound_trunc : ∀ n : ℕ, ‖∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      ≤ ‖∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
            (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) := by
    intro n
    rw [hdecomp n]
    calc ‖(∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I))
          - ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
        ≤ ‖∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ‖∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ ‖∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
          + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
              (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹) :=
          add_le_add_right (htailF n) _
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n : ℕ => ‖∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖)
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => ‖∫ t : ℝ,
        perronIntegrand (1 : DirichletCharacter ℂ 1) x (-(n + 1 / 2 : ℝ) + t * Complex.I)‖
      + ∫ t : ℝ in (Set.Ioc (-(T n)) (T n))ᶜ,
          (C * 4) * ((Real.log (2 * (|t| + 2))) ^ 2 * (1 + t ^ 2)⁻¹))
    tendsto_const_nhds
    (by simpa using hfullnorm.add htail)
    (Filter.Eventually.of_forall fun n => norm_nonneg _)
    (Filter.Eventually.of_forall fun n => hbound_trunc n)

/-! ## §5. The archimedean bound and limit -/

/-- (Aζ) The archimedean residue term is `O(log x + 1)`, uniformly in
`M`: the `s = 0` term is a constant, the `s = -1` term is `O(1/x)`,
and the trivial-zero sum is `≤ 2`. Unlike the `χ ≠ 1` case (where
`log (N·x) ≥ log 2` from `N ≥ 2`), at level 1 the absorbing factor
is `log x + 1 ≥ 1`. -/
theorem zetaArchimedeanResidue_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ M : ℕ, 1 ≤ M →
      ‖zetaArchimedeanResidue x M‖ ≤ C * (Real.log x + 1) := by
  refine ⟨‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
      + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2,
    by positivity, fun x hx M hM => ?_⟩
  have hx0 : (0:ℝ) < x := by linarith
  have hlog1 : (1:ℝ) ≤ Real.log x + 1 := by
    have h := Real.log_nonneg hx
    linarith
  have hsum := trivialZeroSum_norm_le (χ := (1 : DirichletCharacter ℂ 1)) hx (M / 2 + 1)
  have hnormx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  have h1 : ‖-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
        + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)‖
      ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
        + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ := by
    calc ‖-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
            + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)‖
        ≤ ‖-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)‖
            + ‖(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
            + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ / x := by
          rw [norm_neg, norm_div, norm_div, hnormx]
      _ ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
            + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ := by
          have hle : ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ / x
              ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                  / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ := by
            calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                  / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ / x
                ≤ ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                    / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ / 1 :=
                  div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hx
              _ = ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                    / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ := div_one _
          linarith [hle]
  calc ‖zetaArchimedeanResidue x M‖
      = ‖(-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
          + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ))
          + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k‖ := by
        rfl
    _ ≤ ‖-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
            + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
              / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ)‖
          + ‖∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k‖ :=
        norm_add_le _ _
    _ ≤ (‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
          + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖) + 2 :=
        add_le_add h1 hsum
    _ = ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
          + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2 := by ring
    _ ≤ (‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
          + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2)
          * (Real.log x + 1) := by
        calc ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
              + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2
            = (‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
              + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2) * 1 := by ring
          _ ≤ (‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0‖
              + ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
                / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)‖ + 2)
              * (Real.log x + 1) :=
              mul_le_mul_of_nonneg_left hlog1 (by positivity)

/-- The archimedean residue term converges as `M → ∞` to
`zetaArchimedeanLimit` (the partial sums are the range sums of a
summable series). -/
theorem zetaArchimedeanResidue_tendsto_limit {x : ℝ} (hx : 1 ≤ x) :
    Filter.Tendsto (fun M : ℕ => zetaArchimedeanResidue x M) Filter.atTop
      (𝓝 (zetaArchimedeanLimit x)) := by
  have hsumm := trivialZeroTerm_summable (χ := (1 : DirichletCharacter ℂ 1)) hx
  have hdiv : Filter.Tendsto (fun M : ℕ => M / 2 + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨2 * B, fun M hM => ?_⟩
    have h1 : B ≤ M / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      omega
    omega
  have hsum := (hsumm.tendsto_sum_tsum_nat).comp hdiv
  have heq : (fun M : ℕ => zetaArchimedeanResidue x M)
      = fun M : ℕ => (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
          + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ))
          + ∑ k ∈ Finset.range (M / 2 + 1), trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k := by
    funext M
    rfl
  have heq2 : zetaArchimedeanLimit x
      = (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) 0
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) 0)
          + (deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (-1)
            / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (-1)) / (x : ℂ))
          + ∑' k : ℕ, trivialZeroTerm (1 : DirichletCharacter ℂ 1) x k := by
    rfl
  rw [heq, heq2]
  exact tendsto_const_nhds.add hsum

/-- The archimedean limit obeys the same `O(log x + 1)` bound as the
partial sums (norm is continuous; the bound passes to the limit). -/
theorem zetaArchimedeanLimit_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖zetaArchimedeanLimit x‖ ≤ C * (Real.log x + 1) := by
  obtain ⟨C, hC, hbound⟩ := zetaArchimedeanResidue_bound
  refine ⟨C, hC, fun x hx => ?_⟩
  have hlim := zetaArchimedeanResidue_tendsto_limit (x := x) hx
  have hnorm : Filter.Tendsto (fun M : ℕ => ‖zetaArchimedeanResidue x M‖) Filter.atTop
      (𝓝 ‖zetaArchimedeanLimit x‖) := hlim.norm
  have hev : (fun M : ℕ => ‖zetaArchimedeanResidue x M‖) ≤ᶠ[Filter.atTop]
      (fun _ => C * (Real.log x + 1)) :=
    (Filter.eventually_ge_atTop 1).mono (fun M hM => hbound x hx M hM)
  exact le_of_tendsto_of_tendsto hnorm tendsto_const_nhds hev

/-! ## §6. The assembly: (Rζ) + (Gζ) + GRH imply the corrected ζ residue gap -/

/-- The assembly: the corrected ζ residue gap, conditional on the
rectangle identity (Rζ) and the left-half-plane bound (Gζ), under GRH.
Apply (Rζ) at `(M, T) = (n, Tₙ)` for `n ≥ 1`, and take `n → ∞`: the
horizontal integrals vanish (reused `horizontalIntegral_tendsto_zero_left`
at `N = 1`), the left truncated vertical integral vanishes (Stage 4),
the right truncated vertical integral tends to the full Perron integral
(real-height truncation), the finite zero sums tend to the `tsum`
(Stage 2), and the archimedean residues tend to `zetaArchimedeanLimit`.
`tendsto_nhds_unique` identifies the two limits of the right vertical
integral, giving `ψ − x/2 + ∑' ρ = archimedeanLimit`, whose norm is
`≤ C · (log x + 1)` (Stage 5). Summability is the proved
`zetaZeroSumMultiplicityBoundGapCorrected_of_GRH`. -/
theorem zetaResidueGapCorrected_of_identities (hGRH : GRHZerosOnLine)
    (hR : zetaRectangleResidueIdentity) (hG : zetaLogDerivLeftHalfPlaneBound) :
    zetaResidueGapCorrected := by
  show ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    Summable (fun ρ : LZeros (1 : DirichletCharacter ℂ 1) =>
      zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) ∧
    ‖chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
        + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1),
          zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ‖
      ≤ C * (Real.log x + 1)
  obtain ⟨Carch, hCarch, harchbound⟩ := zetaArchimedeanLimit_bound
  obtain ⟨Csum, hCsum, hsumbound⟩ := zetaZeroSumMultiplicityBoundGapCorrected_of_GRH hGRH
  refine ⟨Carch, hCarch, fun x hx => ?_⟩
  obtain ⟨hsumm, -⟩ := hsumbound x hx
  refine ⟨hsumm, ?_⟩
  have hG' := hG
  obtain ⟨CG, hCG, _hbound, _hnonvan, T, hTlim, hTn, hTavoid, hTbound⟩ := hG'
  -- The per-`n` rectangle identity at `(M, T) = (n, Tₙ)`.
  have hrect : ∀ n : ℕ, 1 ≤ n →
      (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T n * Complex.I))
        - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ + T n * Complex.I))
        + Complex.I • (∫ t : ℝ in (-(T n))..(T n), perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
        - Complex.I • (∫ t : ℝ in (-(T n))..(T n),
            perronIntegrand (1 : DirichletCharacter ℂ 1) x ((-(n + 1 / 2 : ℝ)) + t * Complex.I))
        = 2 * Real.pi * Complex.I *
            ((x : ℂ) / 2 + zetaArchimedeanResidue x n
              - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) (T n), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) := by
    intro n hn
    have hT1 : (1:ℝ) ≤ T n := le_trans (by exact_mod_cast hn) (hTn n)
    exact hR x hx n hn (T n) hT1 (hTavoid n)
  -- The right truncated vertical integrals tend to the full Perron integral.
  have hP : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I)) Filter.atTop
      (𝓝 (Complex.I • ∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))) :=
    ((intervalIntegral_trunc_tendsto_of_integrable_real
      (perronIntegrand_zeta_integrable_re_two hx)).comp hTlim).const_smul Complex.I
  -- The left truncated vertical integrals vanish.
  have hL : Filter.Tendsto (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
      perronIntegrand (1 : DirichletCharacter ℂ 1) x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)) Filter.atTop (𝓝 0) := by
    have h0 := zetaFarLeftTruncIntegral_tendsto_zero hG hx T hTlim hTn
    have h0' := h0.const_smul Complex.I
    simpa using h0'
  -- The horizontal difference vanishes.
  have hH : Filter.Tendsto (fun n : ℕ =>
      (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T n * Complex.I))
        - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ + T n * Complex.I)))
      Filter.atTop (𝓝 0) := by
    have hTbound' : ∀ n : ℕ, ∀ σ : ℝ, -(n + 1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ + T n * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ + T n * Complex.I)‖
          ≤ CG * (Real.log (((1 : ℕ) : ℝ) * (T n + 2))) ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (σ - T n * Complex.I)
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (σ - T n * Complex.I)‖
          ≤ CG * (Real.log (((1 : ℕ) : ℝ) * (T n + 2))) ^ 2 := by
      intro n σ hσ1 hσ2
      have h := hTbound n σ hσ1 hσ2
      rw [Nat.cast_one, one_mul]
      exact h
    have htop := (horizontalIntegral_tendsto_zero_left (1 : DirichletCharacter ℂ 1) hCG hx le_rfl T hTlim hTn hTbound').1
    have hbot := (horizontalIntegral_tendsto_zero_left (1 : DirichletCharacter ℂ 1) hCG hx le_rfl T hTlim hTn hTbound').2
    simpa using hbot.sub htop
  -- The archimedean residues and finite zero sums converge.
  have hA : Filter.Tendsto (fun n : ℕ => zetaArchimedeanResidue x n) Filter.atTop
      (𝓝 (zetaArchimedeanLimit x)) :=
    zetaArchimedeanResidue_tendsto_limit (x := x) hx
  have hS : Filter.Tendsto (fun n : ℕ => ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) (T n), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)
      Filter.atTop (𝓝 (∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)) :=
    (finiteZeroSum_tendsto_tsum (1 : DirichletCharacter ℂ 1) hsumm).comp hTlim
  -- Rearranging (Rζ): `i·Pₙ = 2πi·(x/2 + Aₙ − Sₙ) − (H₋ₙ − H₊ₙ) + i·Lₙ` eventually.
  have hEq : (fun n : ℕ => (2 * Real.pi * Complex.I *
          ((x : ℂ) / 2 + (zetaArchimedeanResidue x n - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) (T n), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))
          - ((∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T n * Complex.I))
            - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ + T n * Complex.I)))
          + Complex.I • (∫ t : ℝ in (-(T n))..(T n),
              perronIntegrand (1 : DirichletCharacter ℂ 1) x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)))
        =ᶠ[Filter.atTop] (fun n : ℕ => Complex.I • ∫ t : ℝ in (-(T n))..(T n),
          perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hr := hrect n hn
    linear_combination -hr
  have hRHS : Filter.Tendsto (fun n : ℕ => (2 * Real.pi * Complex.I *
          ((x : ℂ) / 2 + (zetaArchimedeanResidue x n - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) (T n), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))
          - ((∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ - T n * Complex.I))
            - (∫ σ : ℝ in (-(n + 1 / 2 : ℝ))..2, perronIntegrand (1 : DirichletCharacter ℂ 1) x (σ + T n * Complex.I)))
          + Complex.I • (∫ t : ℝ in (-(T n))..(T n),
              perronIntegrand (1 : DirichletCharacter ℂ 1) x ((-(n + 1 / 2 : ℝ)) + t * Complex.I)))
        Filter.atTop (𝓝 (2 * Real.pi * Complex.I * ((x : ℂ) / 2 + (zetaArchimedeanLimit x
          - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2 * Real.pi * Complex.I) *
          ((x : ℂ) / 2 + (zetaArchimedeanResidue x n
            - ∑ ρ ∈ zerosInRect (1 : DirichletCharacter ℂ 1) (T n), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))
        Filter.atTop (𝓝 ((2 * Real.pi * Complex.I) *
          ((x : ℂ) / 2 + (zetaArchimedeanLimit x
            - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))) := by
      exact ((tendsto_const_nhds (x := (x : ℂ) / 2)).add (hA.sub hS)).const_mul _
    have h2 := h1.sub hH
    have h3 := h2.add hL
    simpa using h3
  have hlim := hRHS.congr' hEq
  have huniq := tendsto_nhds_unique hP hlim
  -- Cancel `i`: the full Perron integral is `2π·(x/2 + archimedeanLimit − tsum)`.
  have hI : Complex.I * (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
      = Complex.I * (2 * (Real.pi : ℂ) * ((x : ℂ) / 2 + (zetaArchimedeanLimit x
        - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ))) := by
    have h := huniq
    simp only [smul_eq_mul] at h
    linear_combination h
  have hPeq : (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
      = 2 * (Real.pi : ℂ) * ((x : ℂ) / 2 + (zetaArchimedeanLimit x
        - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)) :=
    mul_left_cancel₀ Complex.I_ne_zero hI
  -- The smoothed Perron formula, in `perronIntegrand` form.
  have hperron : (∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I))
      = ∫ t : ℝ, (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) (2 + t * Complex.I)
        / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (2 + t * Complex.I)))
        * (x : ℂ) ^ (2 + t * Complex.I) / ((2 + t * Complex.I) * (3 + t * Complex.I)) := by
    congr 1
    ext t
    unfold perronIntegrand
    congr 1
    ring
  have hpsi : chebPsiSmooth (1 : DirichletCharacter ℂ 1) x
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, perronIntegrand (1 : DirichletCharacter ℂ 1) x (2 + t * Complex.I) := by
    rw [smoothedPerron (1 : DirichletCharacter ℂ 1) hx, hperron]
  -- Hence `ψ − x/2 + tsum = archimedeanLimit`, and the bound follows.
  have hfinal : chebPsiSmooth (1 : DirichletCharacter ℂ 1) x - (x : ℂ) / 2
        + ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ
      = zetaArchimedeanLimit x := by
    have hpi2 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
      have h : ((2 : ℝ) * Real.pi) ≠ 0 :=
        mul_ne_zero (by norm_num) Real.pi_ne_zero
      exact_mod_cast h
    have hmul : (1 / (2 * (Real.pi : ℂ))) *
          (2 * (Real.pi : ℂ) * ((x : ℂ) / 2 + (zetaArchimedeanLimit x
            - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ)))
        = (x : ℂ) / 2 + (zetaArchimedeanLimit x
          - ∑' ρ : LZeros (1 : DirichletCharacter ℂ 1), zeroSumMultTerm (1 : DirichletCharacter ℂ 1) x ρ) := by
      rw [← mul_assoc, one_div_mul_cancel hpi2, one_mul]
    rw [hpsi, hPeq, hmul]
    ring
  rw [hfinal]
  exact harchbound x hx

/-! ### Axiom audit -/

#print axioms zetaResidueGapCorrected_of_identities
#print axioms zetaFarLeftIntegral_tendsto_zero
#print axioms zetaFarLeftTruncIntegral_tendsto_zero
#print axioms zetaArchimedeanLimit_bound
#print axioms perronIntegrand_zeta_integrable_re_two
#print axioms zetaPerronIntegrand_integrable_re_neg
#print axioms differentiableAt_perronIntegrand_zeta

end ExplicitFormulaCore
