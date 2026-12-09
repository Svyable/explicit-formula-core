# E-TRACE-RECT — rectangle residue identity (3CORE-2, RECT burner)

Date: Wed 2026-12-09. Branch: `3core-2/left-half-plane` (commit `3fccef9`).
Toolchain: Lean v4.35.0-rc2, Mathlib rev 0653561. `lake` via `export PATH="$HOME/.elan/bin:$PATH"`.

> **Coordinator's note:** the RECT burner errored mid-session (model response
> truncated: output token cap reached) and delivered no report and no trace.
> This file is the coordinator's reconstruction from the delivered
> `ExplicitFormulaCore/Rectangle.lean` (613 lines) plus firsthand
> verification (`lake build` exit 0, axiom probe, see below). The burner's
> own header comment in the file describes the intended Stages A–E; Stages
> A–D are in the file and verified. Stage E exists only as a plan in that
> header comment, not as code.

## Target

`(R)` `rectangleResidueIdentity` (exact Prop def in `Residue.lean`, χ ≠ 1):
the contour integral of `perronIntegrand χ x` around the rectangle
`[-(M+1/2), 2] × [-T, T]` equals `2πi` times (main term + archimedean
residues − finite zero sum). `(R)` itself is **not** proved. What is proved
is the general machinery it needs (Stages A–D below).

## Deliverable

`ExplicitFormulaCore/Rectangle.lean` (613 lines, 14 theorems, 0 sorry /
admit / axiom). GRH is not used anywhere in this file.

### Stage A — FTC for integer powers on segments
- `integral_zpow_add_const` (`n ≠ -1`, antiderivative `((t+c)^(n+1))/(n+1)`)
- `integral_zpow_mul_I_add_const`

### Stage B — boundary integral of `(z - ρ)^n` vanishes for `n ≤ -2`
- `boundary_rect_zpow_eq_zero`

### Stage C — general finite-rectangle residue theorem
- `rectBoundaryIntegral_eq_two_pi_I_of_principalParts`: if `f` agrees off a
  finite set `S` of interior poles with `g + Σ ρ ∈ S, pp ρ`, where `g` is
  continuous on the closed rectangle and differentiable on the open rectangle
  minus `S`, and each principal part `pp ρ` has boundary integral `2πi * res ρ`,
  then the boundary integral of `f` is `2πi * Σ ρ ∈ S, res ρ`.
- Supporting: `mem_rect_of_re_im`, `notMem_poles_of_horizontal`,
  `notMem_poles_of_vertical`, `intervalIntegrable_on_horizontal`,
  `intervalIntegrable_on_vertical`, `intervalIntegrable_pp_horizontal`,
  `intervalIntegrable_pp_vertical`, `intervalIntegrable_sum`.
- Route: rectangle Cauchy (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
  in Mathlib) applied to the integrand minus its principal parts, plus the
  single-pole computation `boundary_rect_inv_sub_eq_two_pi_I` (proved in
  `ExplicitFormula.lean`).

### Stage D — the log-derivative local lemma
- `logDeriv_sub_order_div_eventuallyEq`: if `f` is analytic at `ρ` with a
  zero of order `m ≥ 1` there, then `(deriv f / f) - m/(· - ρ)` agrees off `ρ`
  near `ρ` with the differentiable function `deriv g / g`.
- `logDeriv_corrected_differentiableAt`: the corrected function is
  differentiable at `ρ`.

## Verification (coordinator, firsthand)

```
cd ~/workspace/erdos-cook/grh-conditional/explicit-formula-core
export PATH="$HOME/.elan/bin:$PATH"
lake build ExplicitFormulaCore.Rectangle   # exit 0, 0 sorryAx
```
Axiom probe (`#print axioms` on all 14 theorems): standard axioms only
`[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 errors.
`grep` for `sorry`/`admit`/`axiom` in the file: no hits (0 tactic sorries,
0 axioms). The burner's own final check is unknown (no report delivered);
the coordinator verified with `lake build`, the authoritative check under
`lakefile.toml` `autoImplicit = false`.

## What remains

### Stage E — pole data for the Perron integrand (planned, not written)
Per the file header's plan: the concrete pole set `perronPoles`, principal
parts `perronPrincipalPart`, residues `perronResidue` (and double-pole
coefficients `perronDoubleCoeff`), the boundary integral of each principal
part (`perronPrincipalPart_boundary_integral`), the residue-sum identity
(`perronResidue_sum`), and the conditional reduction
`rectangleResidueIdentity_of_poleData`: `(R)` follows from the single
remaining analytic input `perronPoleData` (the existence of the corrected
function `g`).

### `perronPoleData` — the exact missing input (not proved)
The existence of the corrected function for the Perron integrand. Needs:
- The **trivial-zero classification for Dirichlet L-functions**, which does
  NOT exist in this Mathlib rev: `L(-n, χ) = 0` exactly at the negative
  integers of the right parity, all simple; `L ≠ 0` elsewhere in the closed
  rectangle. This is the genuinely new analysis; it must be built (via the
  functional equation + `completedLFunction` / gamma-factor nonvanishing,
  both already in the core — see `LeftHalfPlane.lean`'s `logDeriv_FE` and
  the gamma-factor lemmas) or stated as an exact Prop def and proved
  separately.
- The local factorizations at each pole (Stage D supplies the nontrivial-zero
  case; the trivial-zero and `s = 0, -1, 1` cases still need their
  factorizations).
- Note the double pole at `s = 0` for even χ (the residue-gap falsity in
  `E-TRACE-2MUL.md` §3): the principal part there has a `(z-ρ)⁻²` term, so
  Stage B's `n ≤ -2` vanishing is what kills it on the boundary — the
  residue itself still needs the `log x - 1 + a₀` computation.

## Constraints observed

- Worked only in `ExplicitFormulaCore/Rectangle.lean` (this trace added by
  the coordinator). No other file modified; no git commands run by the burner.
- No `sorry`/`admit`/`axiom` in the proved file. GRH enters nowhere.
