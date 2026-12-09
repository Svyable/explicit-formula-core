# Crude growth bound for the completed L-function in the strip (3CORE-2, N5 burner)

Burner 3CORE-2 / N5 (Dec 8, 2026). Mathlib rev `0653561`, toolchain
`leanprover/lean4:v4.35.0-rc2`. Every Mathlib claim below was checked
firsthand by reading the Mathlib sources in
`~/workspace/erdos-cook/erdos-514/.lake/packages/mathlib/Mathlib/`
(paths below are relative to that checkout). Lean-check status of the
new file `ExplicitFormulaCore/CompletedGrowth.lean` is recorded in
`research/N5-TRACE.md`; nothing in this doc is claimed Lean-checked
unless the trace says so.

## Verdict in one paragraph

The crude growth bound **is provable from Mathlib as it stands**, by
the Mellin route the audit sketched — and it is *stronger and easier
than the audit asked for*: the completed function is bounded by a
**constant** (depending on `χ`, i.e. on `N`) on the whole closed strip
`-1 ≤ Re s ≤ 2`, not merely polynomially. The reason is that the
Mellin integrand's norm `‖t^(s-1)‖ = t^(Re s - 1)` depends only on
`Re s`, so the Mellin integral of the rapidly-decaying theta kernel is
uniform in `Im s`. The right object is the **entire** variant
`completedLFunction₀` (pole terms removed), whose even part is the
Mellin transform of the *modified* kernel `f_modif` — Mathlib's
`WeakFEPair` machinery already proves the two-sided power decay of
`f_modif` (`hf_top`/`hf_zero` for the strong modified pair), so the
remaining work is real-analysis assembly: turn eventual `IsBigO`
decay into global power bounds, bound the split Mellin integral, and
assemble over the finite sum over `ZMod N`. Estimated size:
**~300 lines** of Lean in `ExplicitFormulaCore/CompletedGrowth.lean`.

## 1. The exact `PhragmenLindelof.vertical_strip` hypothesis (read firsthand)

`Mathlib/Analysis/Complex/PhragmenLindelof.lean`, `namespace
PhragmenLindelof`, variables `{a b C : ℝ} {f : ℂ → E}`:

```lean
theorem vertical_strip (hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo a b))
    (hB : ∃ c < π / (b - a), ∃ B, f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      fun z ↦ expR (B * expR (c * |z.im|)))
    (hle_a : ∀ z : ℂ, re z = a → ‖f z‖ ≤ C) (hle_b : ∀ z, re z = b → ‖f z‖ ≤ C)
    (hza : a ≤ re z) (hzb : re z ≤ b) : ‖f z‖ ≤ C
```

For the circle bound's strip `a = -1`, `b = 2`: `π / (b - a) = π / 3`.
So the growth hypothesis to supply is, with `f = completedLFunction χ`:

```
∃ c < π / 3, ∃ B : ℝ,
  completedLFunction χ =O[comap (fun z => |z.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1) 2)]
    fun z => Real.exp (B * Real.exp (c * |z.im|))
```

**It suffices to take `c = 1`, `B = 1` (any `c < π/3` works)**, because
the lemma proved below is the uniform constant bound
`‖completedLFunction χ z‖ ≤ K` for `-1 ≤ Re z ≤ 2`, and
`K ≤ K * exp (exp |Im z|)` since `exp (exp |Im z|) ≥ 1`. The `IsBigO`
is then immediate from `Asymptotics.IsBigO.of_bound` (to be verified
at elaboration; the eventual statement is trivially true since the
bound holds everywhere in the strip).

The other two `vertical_strip` inputs are already written in
`ZeroCounting.lean`: `DiffContOnCl` from
`differentiable_completedLFunction` (`χ ≠ 1`), and the boundary
bounds `completedLFunction_norm_le_on_re_two` /
`completedLFunction_norm_le_on_re_neg_one` (with `C = N²·π²/3`).

## 2. The exact Mellin definitions (read firsthand)

`Mathlib/Analysis/MellinTransform.lean:91`:

```lean
def mellin (f : ℝ → E) (s : ℂ) : E := ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • f t
def HasMellin (f : ℝ → E) (s : ℂ) (m : E) : Prop := MellinConvergent f s ∧ mellin f s = m
```

`MellinConvergent f s` is `IntegrableOn (fun t => (t:ℂ)^(s-1) • f t) (Ioi 0)`.

`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean` — `WeakFEPair`
structure fields (relevant): `f g : ℝ → E`, `k : ℝ`, `ε : ℂ`,
`f₀ g₀ : E`, `hf_int/hg_int : LocallyIntegrableOn`, `hk : 0 < k`,
`h_feq : ∀ x ∈ Ioi 0, f (1/x) = (ε * ↑(x^k)) • g x`,
`hf_top (r : ℝ) : (f · - f₀) =O[atTop] (· ^ r)`,
`hg_top` similarly. Key derived objects:

```lean
def f_modif : ℝ → E := (Ioi 1).indicator (fun x ↦ P.f x - P.f₀)
  + (Ioo 0 1).indicator (fun x ↦ P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀)
def toStrongFEPair : WeakFEPair E   -- f := P.f_modif, g := P.symm.f_modif, f₀ = g₀ = 0
def Λ₀ : ℂ → E := mellin P.f_modif
def Λ (s : ℂ) : E := P.Λ₀ s - (1 / s) • P.f₀ - (P.ε / (P.k - s)) • P.g₀
lemma isStrongFEPair_toStrongFEPair : IsStrongFEPair P.toStrongFEPair
```

`IsStrongFEPair` (namespace, `AbstractFuncEq.lean:206-238`):

```lean
lemma hf_top (r : ℝ) : P.f =O[atTop] (· ^ r)        -- needs hP : IsStrongFEPair P
lemma hf_zero (r : ℝ) : P.f =O[𝓝[>] 0] (· ^ r)
theorem hasMellin (s : ℂ) : HasMellin P.f s (P.Λ s)  -- global, for strong pairs
lemma Λ_eq : P.Λ = mellin P.f
```

Applied to `P.toStrongFEPair`, these give for **every** `r : ℝ`:

```
(hurwitzEvenFEPair a).toStrongFEPair.f = f_modif =O[atTop] (· ^ r)
f_modif =O[𝓝[>] 0] (· ^ r)
HasMellin f_modif s (Λ₀ s)   for all s : ℂ
```

i.e. the modified kernel decays faster than any power at **both**
ends, and `Λ₀ s` is its Mellin transform **everywhere**.

## 3. The completed functions, exactly as defined (read firsthand)

`Mathlib/NumberTheory/LSeries/HurwitzZetaEven.lean`:

```lean
def hurwitzEvenFEPair (a : UnitAddCircle) : WeakFEPair ℂ where
  f := ofReal ∘ evenKernel a; g := ofReal ∘ cosKernel a
  k := 1 / 2; ε := 1; f₀ := if a = 0 then 1 else 0; g₀ := 1; ...
def completedHurwitzZetaEven (a : UnitAddCircle) (s : ℂ) : ℂ :=
  ((hurwitzEvenFEPair a).Λ (s / 2)) / 2
def completedHurwitzZetaEven₀ (a : UnitAddCircle) (s : ℂ) : ℂ :=
  ((hurwitzEvenFEPair a).Λ₀ (s / 2)) / 2
lemma completedHurwitzZetaEven_eq (a : UnitAddCircle) (s : ℂ) :
  completedHurwitzZetaEven a s = completedHurwitzZetaEven₀ a s
    - (if a = 0 then 1 else 0) / s - 1 / (1 - s)
lemma differentiable_completedHurwitzZetaEven₀ (a : UnitAddCircle) :
  Differentiable ℂ (completedHurwitzZetaEven₀ a)
```

`Mathlib/NumberTheory/LSeries/HurwitzZetaOdd.lean` — the odd pair is
**already strong**:

```lean
def hurwitzOddFEPair (a : UnitAddCircle) : WeakFEPair ℂ where
  f := ofReal ∘ oddKernel a; g := ofReal ∘ sinKernel a
  k := 3 / 2; ε := 1; f₀ := 0; g₀ := 0; ...
lemma isStrong_hurwitzOddFEPair (a : UnitAddCircle) :
  IsStrongFEPair (hurwitzOddFEPair a)
def completedHurwitzZetaOdd (a : UnitAddCircle) (s : ℂ) : ℂ :=
  ((hurwitzOddFEPair a).Λ ((s + 1) / 2)) / 2
```

So `(isStrong_hurwitzOddFEPair a).Λ_eq` gives
`completedHurwitzZetaOdd a s = mellin (ofReal ∘ oddKernel a) ((s+1)/2) / 2`
globally, and `hf_top`/`hf_zero` give two-sided power decay of
`oddKernel a` directly (no modification needed).

`Mathlib/NumberTheory/LSeries/ZMod.lean:295,335,346`:

```lean
noncomputable def completedLFunction (Φ : ZMod N → ℂ) (s : ℂ) : ℂ :=
  N ^ (-s) * ∑ j, Φ j * completedHurwitzZetaEven (toAddCircle j) s
  + N ^ (-s) * ∑ j, Φ j * completedHurwitzZetaOdd (toAddCircle j) s
noncomputable def completedLFunction₀ (Φ : ZMod N → ℂ) (s : ℂ) : ℂ :=
  N ^ (-s) * ∑ j : ZMod N, Φ j * completedHurwitzZetaEven₀ (toAddCircle j) s
  + N ^ (-s) * ∑ j : ZMod N, Φ j * completedHurwitzZetaOdd (toAddCircle j) s
lemma completedLFunction_eq (Φ : ZMod N → ℂ) (s : ℂ) :
  completedLFunction Φ s = completedLFunction₀ Φ s
    - N ^ (-s) * Φ 0 / s - N ^ (-s) * (∑ j, Φ j) / (1 - s)
```

`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:224`:
`DirichletCharacter.completedLFunction χ s := ZMod.completedLFunction χ s`
(χ coerced to `ZMod N → ℂ`). Pole cancellation for `χ ≠ 1` is
already proved in Mathlib, in the form used by
`differentiable_completedLFunction` (`DirichletContinuation.lean:250`):

* `χ.map_zero' (hn : N ≠ 1) : χ 0 = 0`
  (`NumberTheory/DirichletCharacter/Basic.lean:217`); `N ≠ 1` follows
  from `χ ≠ 1` (cf. `DirichletContinuation.lean:252`, which uses
  `hχ ∘ level_one' _`).
* `χ.sum_eq_zero_of_ne_one : χ ≠ 1 → ∑ j, χ j = 0`
  (`MulChar.sum_eq_zero_of_ne_one`, used as `χ.sum_eq_zero_of_ne_one hχ`
  in `NumberTheory/GaussSum.lean:181`).

Hence for `χ ≠ 1`: `completedLFunction χ s = completedLFunction₀ χ s`
for **all** `s` (both correction terms vanish identically — no
division-by-zero subtlety, since the numerators are `0`).

## 4. The route (R), step by step

### Step 1 — Eventual decay → global power bounds (generic, ~60 lines)

Two conversion lemmas, proved once and used four times:

* **(A∞)** If `f : ℝ → ℂ` satisfies `f =O[atTop] (· ^ (-3 : ℝ))` and
  `‖f ·‖` is bounded above on every `Icc 1 T₀`, then
  `∃ C, ∀ t ≥ 1, ‖f t‖ ≤ C * t ^ (-3 : ℝ)`.
  Proof: `Asymptotics.isBigO_iff` gives `∃ c, ∀ᶠ t in atTop,
  ‖f t‖ ≤ c * ‖t^(-3:ℝ)‖`; `eventually_atTop` gives `T₀ ≥ 1` with
  the bound for `t ≥ T₀`; on `Icc 1 T₀` use the boundedness
  hypothesis `M` and `t^(-3:ℝ) ≥ T₀^(-3:ℝ)` (t ≤ T₀, exponent
  negative); take `C = max c (M * T₀^(3:ℝ))`.
* **(A0)** If `f =O[𝓝[>] 0] (· ^ (3 : ℝ))` and `‖f ·‖` is bounded
  above on every `Icc δ 1` (`0 < δ`), then
  `∃ C, ∀ t ∈ Ioc 0 1, ‖f t‖ ≤ C * t ^ (3 : ℝ)`.
  Proof: `isBigO_iff` + `eventually_nhdsWithin_iff` + a `δ`-ball
  gives the bound for `t ∈ (0, δ)`; on `Icc δ 1` use boundedness
  `M` and `t^3 ≥ δ^3`; take `C = max c (M / δ^3)`.

Boundedness-on-compacts inputs (each ~10 lines, from
`IsCompact.bddAbove_image`, `Topology/Order/Compact.lean:332`, plus
continuity):

* `oddKernel a`: `continuousOn_oddKernel a` (`HurwitzZetaOdd.lean`)
  — continuous on all of `Ioi 0`.
* `f_modif` of the even pair: **not** continuous at `t = 1`
  (indicators), but its values on `Icc 1 T₀` are `f(t) - f₀`
  (`t > 1`) or `0` (`t = 1`), and on `Icc δ 1` are
  `f(t) - (ε * t^(-k)) • g₀` (`t < 1`) or `0` (`t = 1`); both clean
  functions are continuous on `Ioi 0` (`continuousOn_evenKernel`,
  `t ↦ t^(-k:ℝ)` continuous away from `0`), hence bounded on the
  compacts, and `0 ≤ M` absorbs the `t = 1` value. The exact
  pointwise identities are the definition of `f_modif`
  (`AbstractFuncEq.lean`, §2 above): for `t > 1`,
  `f_modif t = f t - f₀`; for `0 < t < 1`,
  `f_modif t = f t - (ε * ↑(t^(-k))) • g₀` — these follow from
  `Set.indicator_of_mem` / `indicator_of_notMem` and need no
  measure theory.

### Step 2 — Mellin integral bound (generic, ~80 lines)

One generic lemma. Let `f : ℝ → ℂ` be locally integrable on
`Ioi 0` with `MellinConvergent f w` for the `w` in question, and

```
(G∞) ∀ t ≥ 1, ‖f t‖ ≤ C∞ * t ^ (-3 : ℝ)
(G0) ∀ t ∈ Ioc 0 1, ‖f t‖ ≤ C₀ * t ^ (3 : ℝ)
```

Then for every `w : ℂ` with `-1/2 ≤ w.re ≤ 3/2`:

```
‖mellin f w‖ ≤ C₀ / 2 + C∞
```

Proof outline (all steps are standard Mathlib API, names verified
in §6 except where marked †):

1. `‖mellin f w‖ ≤ ∫ t in Ioi 0, ‖(t:ℂ)^(w-1) • f t‖`
   (`norm_integral_le_integral_norm`, unconditional).
2. Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`
   (`Set.Ioc_union_Ioi_eq_Ioi zero_le_one`,
   `MeasureTheory.setIntegral_union` with disjointness; needs
   `IntegrableOn` of the norm integrand on each piece — from
   `MellinConvergent` via `.norm`, restricted by `.mono_set`).
3. Pointwise norm computation, `Complex.norm_cpow_eq_rpow_re_of_pos`:
   `‖(t:ℂ)^(w-1)‖ = t^(w.re - 1)` for `t > 0`.
4. On `Ioc 0 1`: `w.re - 1 ≥ -3/2`, so `t^(w.re-1) ≤ t^(-3/2:ℝ)`
   (`Real.rpow_le_rpow_of_exponent_ge`, `t ≤ 1`); hence integrand
   `≤ C₀ * t^(3/2:ℝ) ≤ C₀ * t` (as `t^(3/2) ≤ t` on `(0,1]`);
   `∫ x in Ioc 0 1, x = 1/2` via
   `intervalIntegral.integral_of_le` + `intervalIntegral.integral_pow` †.
   Needs `IntegrableOn (fun t => C₀ * t) (Ioc 0 1)` (continuous on
   `Icc 0 1`) for `setIntegral_mono_on` †.
5. On `Ioi 1`: `w.re - 1 ≤ 1/2`, so `t^(w.re-1) ≤ t^(1/2:ℝ)`
   (`Real.rpow_le_rpow_of_exponent_le`, `t ≥ 1`); hence integrand
   `≤ C∞ * t^(-5/2:ℝ) ≤ C∞ * t^(-2:ℝ)`; `∫ t in Ioi 1, t^(-2:ℝ) = 1`
   by `integral_Ioi_rpow_of_lt` (`a = -2 < -1`, value
   `-1^(-1)/(-1) = 1`). Needs `IntegrableOn` of `t^(-2:ℝ)` on
   `Ioi 1` (`integrableOn_Ioi_rpow_of_lt`).

The exponent choices `3`/`-3` are not tight: any pair `r₀ > 3/2`
at `0` and `r∞ < -3/2` at `∞` works against the `w`-range
`[-1/2, 3/2]`; `3`/`-3` keep the arithmetic trivial.

### Step 3 — The two Hurwitz bounds (~70 lines)

* **Even:** for `a : UnitAddCircle`, `s : ℂ` with `-1 ≤ s.re ≤ 2`,
  put `w = s/2`, so `-1/2 ≤ w.re ≤ 1 ⊆ [-1/2, 3/2]`. Apply Step 2
  to `f = (hurwitzEvenFEPair a).toStrongFEPair.f = f_modif`
  (note: `WeakFEPair.Λ₀ = mellin P.f_modif` by definition, and
  `HasMellin` for the strong modified pair is
  `(isStrongFEPair_toStrongFEPair).hasMellin`), with (G∞)/(G0)
  from Step 1 applied to `hf_top (-3)` / `hf_zero (3)` of the
  strong modified pair. Conclude
  `‖completedHurwitzZetaEven₀ a s‖ ≤ (C₀ a + 2 * C∞ a) / 2`
  (the extra `/2` is the definition's division by `2`).
* **Odd:** for `a : UnitAddCircle`, `s` as above, put
  `w = (s+1)/2`, so `0 ≤ w.re ≤ 3/2`. Apply Step 2 to
  `f = ofReal ∘ oddKernel a` with (G∞)/(G0) from Step 1 applied to
  `hf_top`/`hf_zero` of `isStrong_hurwitzOddFEPair a`. Conclude
  `‖completedHurwitzZetaOdd a s‖ ≤ (C₀' a + 2 * C∞' a) / 2`
  via `(isStrong_hurwitzOddFEPair a).Λ_eq`.

### Step 4 — Assembly to `completedLFunction χ` (~60 lines)

For `χ : DirichletCharacter ℂ N`, `hχ : χ ≠ 1`, `-1 ≤ s.re ≤ 2`:

1. `completedLFunction χ s = completedLFunction₀ χ s`
   (`ZMod.completedLFunction_eq` + `χ.map_zero'` + `χ.sum_eq_zero_of_ne_one`;
   `N ≠ 1` from `hχ` via `level_one'` as in
   `DirichletContinuation.lean:252`).
2. `‖(N:ℂ)^(-s)‖ = (N:ℝ)^(-s.re) ≤ (N:ℝ)^1`
   (`Complex.norm_cpow_eq_rpow_re_of_pos`, `N ≥ 1`, `-s.re ≤ 1`;
   if `N = 1` the factor is `1` — handle `N = 1` by noting then
   `χ = 1`, contradicting `hχ`, so in fact `N ≥ 2`; either way the
   bound `(N:ℝ)` is valid).
3. `‖χ j‖ ≤ 1` (`DirichletCharacter.norm_le_one`, used in
   `ZeroCounting.lean`).
4. Finite sum: `∑ j : ZMod N, ...` — take `K := N * (max over j of
   the even bound + max over j of the odd bound)`; in Lean use
   `Finset.sum_le_card_nsmul` / `Finset.sum_le_sum` with
   `Finset.univ` and `Fintype.card (ZMod N) = N`, or simply
   `‖∑ j, χ j * ...‖ ≤ ∑ j, ‖...‖ ≤ N * maxⱼ bound` via
   `Finset.sum_le_card_nsmul`. The per-`a` constants `C₀ a, C∞ a`
   depend on `a = toAddCircle j`; finiteness of `ZMod N` absorbs
   them (take a max over the finite type, or bound the sum by
   `∑ j, (C₀ (toAddCircle j) / 2 + C∞ (toAddCircle j))` and note
   this is a fixed real number depending on `χ`).

Main lemma (exact form for `circle_bound`'s PL step):

```lean
theorem completedLFunction_norm_le_of_mem_strip (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 →
      ‖DirichletCharacter.completedLFunction χ s‖ ≤ K
```

### Step 5 — The `IsBigO` form PL consumes (~30 lines)

```lean
theorem completedLFunction_isBigO_strip (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ c < Real.pi / 3, ∃ B : ℝ,
      DirichletCharacter.completedLFunction χ =O[
        Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (-1) 2)]
        fun z => Real.exp (B * Real.exp (c * |z.im|))
```

Take `c = 1`, `B = 1`, `K` from Step 4; for `z` in the open strip,
`‖f z‖ ≤ K ≤ K * exp (exp |z.im|)` since `exp (exp _) ≥ 1`; conclude
by `Asymptotics.IsBigO.of_bound` † (or `isBigO_iff` directly).
Note `π / 3 > 1` (`Real.pi_gt_three`, `1 < π/3` since `π > 3`).

## 5. What is NOT needed

* **No Stirling, no `log|Γ|` bound.** The gamma factor never
  appears: the bound comes from the theta-kernel Mellin integral,
  where the `Γ` is *inside* the completed function by construction.
* **No explicit theta-sum bounds.** `HurwitzKernelBounds.F_nat_zero_le`
  etc. give global bounds, but they are not needed: the `IsBigO`
  decay lemmas (`isBigO_atTop_evenKernel_sub`,
  `isBigO_atTop_cosKernel_sub`, `isBigO_atTop_oddKernel`,
  `isBigO_atTop_sinKernel`, all already in Mathlib and already
  consumed by the `WeakFEPair` fields `hf_top`/`hg_top`) plus the
  generic conversion lemmas of Step 1 suffice. The exponential rate
  `p` is allowed to depend on `a` (hence on `χ`); only the *form*
  `O(t^r)` for arbitrary `r` matters.
* **No `f_modif` continuity.** Only boundedness on compacts, via the
  clean formulas on `(1, ∞)` and `(0, 1)` plus the value `0` at
  `t = 1`.
* **No GRH.** Zero counting is unconditional; nothing here assumes it.
* **No new facts about `L` or `γ` separately.** The factorwise
  approach is false on the circle (audit §4) and is not used.

## 6. Verified lemma-name inventory (firsthand, this rev)

| Lemma | Location | Used for |
|---|---|---|
| `PhragmenLindelof.vertical_strip` | `Analysis/Complex/PhragmenLindelof.lean` | PL hypothesis form, §1 |
| `mellin`, `HasMellin`, `MellinConvergent` | `Analysis/MellinTransform.lean:91,160` | §2 |
| `WeakFEPair.f_modif`, `toStrongFEPair`, `Λ₀`, `Λ`, `isStrongFEPair_toStrongFEPair` | `Analysis/.../AbstractFuncEq.lean` | §2 |
| `IsStrongFEPair.hf_top/hf_zero/hasMellin/Λ_eq` | `AbstractFuncEq.lean:206-238` | Steps 1–3 |
| `hurwitzEvenFEPair` (k=1/2, ε=1, f₀=if a=0 then 1 else 0, g₀=1), `completedHurwitzZetaEven₀`, `completedHurwitzZetaEven_eq`, `differentiable_completedHurwitzZetaEven₀`, `continuousOn_evenKernel` | `NumberTheory/LSeries/HurwitzZetaEven.lean` | Step 3 even |
| `hurwitzOddFEPair` (k=3/2, f₀=g₀=0), `isStrong_hurwitzOddFEPair`, `completedHurwitzZetaOdd`, `continuousOn_oddKernel` | `NumberTheory/LSeries/HurwitzZetaOdd.lean` | Step 3 odd |
| `ZMod.completedLFunction`, `completedLFunction₀`, `completedLFunction_eq` | `NumberTheory/LSeries/ZMod.lean:295,335,346` | Step 4 |
| `DirichletCharacter.completedLFunction` def | `NumberTheory/LSeries/DirichletContinuation.lean:224` | Step 4 |
| `DirichletCharacter.map_zero'`, `MulChar.sum_eq_zero_of_ne_one` (as `χ.sum_eq_zero_of_ne_one`) | `DirichletCharacter/Basic.lean:217`, `GaussSum.lean:181` | Step 4 |
| `Asymptotics.isBigO_iff` | `Analysis/Asymptotics/Defs.lean:96` | Step 1 |
| `IsCompact.bddAbove_image` | `Topology/Order/Compact.lean:332` | Step 1 |
| `Set.Ioc_union_Ioi_eq_Ioi` | `Order/Interval/Set/LinearOrder.lean:190` | Step 2 |
| `MeasureTheory.setIntegral_union` | `MeasureTheory/Integral/Bochner/Set.lean:87` | Step 2 |
| `norm_integral_le_integral_norm` | `MeasureTheory/Integral/Bochner/Basic.lean:967` | Step 2 |
| `integrableOn_Ioi_rpow_of_lt`, `integral_Ioi_rpow_of_lt` | `Analysis/SpecialFunctions/ImproperIntegrals.lean:130,178` | Step 2 |
| `Complex.norm_cpow_eq_rpow_re_of_pos` | `Analysis/SpecialFunctions/Pow/Real.lean` | Steps 2, 4 |
| `DirichletCharacter.norm_le_one` | (used in `ZeroCounting.lean`) | Step 4 |
| `Real.pi_gt_three` | (standard) | Step 5 |

Names marked † (to be verified at elaboration, not yet read
firsthand): `Asymptotics.IsBigO.of_bound`, `setIntegral_mono_on`,
`intervalIntegral.integral_of_le`, `intervalIntegral.integral_pow`,
`Real.rpow_le_rpow_of_exponent_ge`, `Real.rpow_le_rpow_of_exponent_le`,
`eventually_nhdsWithin_iff`, `Finset.sum_le_card_nsmul`. If any †
name is wrong, the surrounding step is still routine — the
mathematics does not depend on it.

## 7. Estimate

~300 lines of Lean in `ExplicitFormulaCore/CompletedGrowth.lean`:
Step 1 ~60, Step 2 ~80, Step 3 ~70, Step 4 ~60, Step 5 ~30. No new
Mathlib needed. Main risk is fiddliness in Step 2 (integral
splitting/monotonicity boilerplate), not missing mathematics. If the
full assembly resists, the shippable fragments in decreasing order
are: Step 3 even bound, Step 3 odd bound, Step 2 generic Mellin
bound, Step 1 conversion lemmas — each is independently useful, and
Steps 1+2 alone already discharge the analytic content; Steps 3–5
are bookkeeping.
