# Z-trace (3CORE-2, zero-sum estimate) — Dec 9, 2026

Burner log for piece (Z). Parent brief: prove `Spec.zeroSum_tsum_bound`
(Bach (4), the step where GRH is used) — absolute convergence of
`∑' ρ : LZeros χ, x^ρ / (ρ (ρ + 1))` and the bound `‖∑' …‖ ≤ C · √x · log p`
— as the next item after (N), which is complete for all characters.
Repo: `Svyable/explicit-formula-core`, branch `3core-2/n-completion`,
head `7530818` at start (Spec sorries 7 → 5). **No commit/push** (coordinator
handles branches; proof work never goes to main directly).

## 0. Deliverables

* `ExplicitFormulaCore/ZeroSum.lean` (NEW, 512 lines, 0 sorry terms — the
  only `sorry` mention is doc text) — the dyadic-block proof, ending in
  `zeroSum_tsum_bound_aux` (exact statement of `Spec.zeroSum_tsum_bound`).
* `ExplicitFormulaCore/Spec.lean` — the `zeroSum_tsum_bound` sorry replaced
  by `exact zeroSum_tsum_bound_aux χ hχ hGRH`; `import
  ExplicitFormulaCore.ZeroSum` added; header updated (three proved).
* `ExplicitFormulaCore/Basic.lean` — `GRHNonvanishing` +
  `GRHZerosOnLine` moved here VERBATIM from `Spec.lean` (same name,
  namespace, statement text) to break the import cycle; header note
  updated. No statement changed anywhere.
* This trace (`research/Z-TRACE.md`).

## 1. Final Lean status (Dec 9)

* `lake env lean ExplicitFormulaCore/ZeroSum.lean` → **exit 0** (~23 s).
  Only output: the benign manifest warning
  (`manifest out of date: git revision of dependency 'mathlib' changed`).
  No other warnings (deprecation warnings fixed, see §4).
* `lake build ExplicitFormulaCore.ZeroSum` → exit 0 (3729 jobs).
* `lake env lean ExplicitFormulaCore/Spec.lean` → **exit 0** (~41 s).
  Only warnings: the 4 remaining `declaration uses 'sorry'` warnings for
  the (E)/(Bach) targets, plus the benign manifest warning.
* `lake build ExplicitFormulaCore.Spec` → exit 0 (3730 jobs).
* Full `lake build` → **exit 0** (3734 jobs) — the `Basic.lean` move
  rebuilds every dependent cleanly.
* Spec sorry count: **5 → 4** (remaining: `explicitFormula_truncated`,
  `smoothed_explicit_bound`, `bach_lemma1_part3`, `bach_lemma1_part4`).
* `grep` for `sorry`/`admit` as terms in `ZeroSum.lean`: none in code;
  the single `sorry` mention is doc text ("discharge the
  `zeroSum_tsum_bound` sorry").
* `#print axioms` (via temp `zaxioms.lean`, run after the Spec build,
  file deleted afterwards) — exit 0, verbatim:
  ```
  'ExplicitFormulaCore.zeroSum_tsum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroSum_tsum_bound_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroBlock_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroBlock_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroTerm_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ExplicitFormulaCore.zeroTerm_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  No `sorryAx` anywhere.

## 2. Route (dyadic blocks)

For each zero, GRH gives `Re ρ = 1/2`, so `|x^ρ| = √x`
(`zero_abs_pow`, `Basic.lean`) and
`‖x^ρ / (ρ(ρ+1))‖ = √x / (‖ρ‖·‖ρ+1‖)` (`zeroTerm_norm`). Split the
zeros by height `|Im ρ|` into dyadic blocks, indexed by
`zeroBlockIdx χ ρ = if |Im ρ| < 2 then 0 else (⌊|Im ρ|⌋₊).log2`:

* Block `0` (`|Im ρ| < 2`): finitely many zeros; each term is
  `√x · (‖ρ‖·‖ρ+1‖)⁻¹`, so the block sum is exactly `√x · S₀` where
  `S₀ = ∑ ρ : ↥(zeroBlock χ 0), (‖ρ‖·‖ρ+1‖)⁻¹` is a finite constant
  (may depend on `χ` — no uniform lower bound on `‖ρ‖` is needed).
* Block `k ≥ 1` (`2^k ≤ |Im ρ| < 2^(k+1)`): each term has norm
  `≤ √x / 4^k` (`zeroTerm_norm_le`, since `‖ρ‖, ‖ρ+1‖ ≥ |Im ρ|`),
  and the block has `≤ N(2^(k+1)) ≤ C_N · 2^(k+1) · log (p·2^(k+1))`
  zeros (`zeroBlock_card_le`, from `zeroCount_bound_nonprincipal`
  applied to the primitive character, via
  `LZeros_eq_primitiveCharacter` and `log (qT) ≤ log (pT)` since
  `q | p`). Hence block `k` contributes
  `≤ √x · C_N · 2 · (log p + (k+1) log 2) / 2^k`.
* `∑_k (log p + (k+1) log 2) / 2^k = 2 log p + 4 log 2`, using
  `tsum_geometric_two` and `tsum_coe_mul_geometric_of_norm_lt_one`
  (`∑ k (1/2)^k = 2`). The majorant
  `g k = √x·S₀·(1/2)^k + √x·C_N·2·(log p + (k+1) log 2)·(1/2)^k`
  is summable, so `∑' k, blockSum k ≤ √x·(2S₀ + 4C_N log p + 8C_N log 2)`.
* Summability of the norm family follows from the same block estimate
  via `summable_partition` (the blocks partition `LZeros χ` by
  construction — `zeroBlockIdx` is the index function, so `∃!` is
  trivial); `Summable.of_norm` gives summability of the terms, and
  `‖∑' f‖ ≤ ∑' ‖f‖` (`norm_tsum_le_tsum_norm`) plus the block
  decomposition of the norm tsum (`Set.sigmaEquiv` +
  `Summable.tsum_sigma`) gives the bound. Final constant:
  `C = 4·C_N + (2·S₀ + 8·C_N·log 2) / log p ≥ 0` (uses `log p > 0`
  for prime `p ≥ 2`).

## 3. Design decisions (why this shape)

* **No `Spec.zeroCount_bound` in `ZeroSum.lean`.** `Spec.lean` imports
  this file, so importing `Spec` back would be a cycle. The count bound
  used is `zeroCount_bound_nonprincipal` (primitive character) from
  `ZeroCounting.lean`, bridged through `LZeros_eq_primitiveCharacter`
  from `ZetaZeroCounting.lean`, exactly as `Spec.zeroCount_bound` does.
  The (N)-completion burner's `zerosUpToN`/`zeroCountN` are the counting
  functions used throughout.
* **GRH defs moved, not copied.** `GRHZerosOnLine` (and
  `GRHNonvanishing`, for the (E) targets, to save a second refactor)
  moved VERBATIM from `Spec.lean` into `Basic.lean`, same as the (N)
  precedent moved `LZeros`. `Spec.lean` still uses them via its
  `Basic` import; `ZeroSum.lean` imports only `Basic` +
  `ZeroCounting` + `ZetaZeroCounting`.
* **Blocks as fibers of an index function.** `zeroBlock χ k =
  {ρ | zeroBlockIdx χ ρ = k}` makes the partition proof trivial
  (`∃! k, ρ ∈ zeroBlock χ k` with witness `zeroBlockIdx χ ρ`).
  The dyadic property `2^k ≤ |Im ρ| < 2^(k+1)` for `k ≥ 1` comes
  from `Nat.log2_lt` (the core `Nat.pow_log2_le_self` /
  `Nat.lt_pow_succ_log2_self` names do NOT exist in this toolchain —
  both facts are derived from `Nat.log2_lt` in 2–3 lines each,
  `pow_two_log2_le` / `lt_pow_succ_log2`).
* **The low block is handled by a finite sum, not a uniform bound.**
  `‖ρ‖` has no uniform positive lower bound over the low block that
  is visible from the hypotheses, so `S₀` absorbs it honestly as a
  `χ`-dependent constant. The final `C` may depend on `p` and `χ`,
  which the statement allows.
* **The norm tsum is decomposed, not the term tsum.** The final bound
  goes through `∑' ρ, ‖f ρ‖ = ∑' k, ∑' ρ : s k, ‖f ρ‖` (sigma
  equiv + `Summable.tsum_sigma` + a per-fiber `rfl`), then
  `Summable.tsum_le_tsum` against the majorant. The majorant's tsum
  is computed exactly (`2` and `2` for the geometric and `k`-geometric
  series), so the final constant is explicit.

## 4. Errors encountered and fixes (in order)

### 4.1 Stale olean after the `Basic.lean` move (the big one)

Symptom: `GRHZerosOnLine` reported as unknown / "of sort `Sort u_1`" /
"Local variable `GRHZerosOnLine` has no definition", and a scratch
`#check @ExplicitFormulaCore.GRZHerosOnLine` failed with "Unknown
constant" — even though `Basic.lean` itself checked green. Cause:
`lake env lean` does not compile dependencies on the fly; the
`Basic` olean was stale (pre-move), so the new defs did not exist in
the loaded environment, and the unknown identifier was auto-bound as
a fresh type variable (hence `Sort u_1`). Fix (same lesson as
N-TRACE §1): `lake build ExplicitFormulaCore.Basic
ExplicitFormulaCore.ZeroCounting ExplicitFormulaCore.ZetaZeroCounting`
before checking dependents; later also `lake build
ExplicitFormulaCore.Spec` (its olean was stale the same way and
conflicted with the new `Basic` olean:
"environment already contains 'ExplicitFormulaCore.GRHNonvanishing'
from ExplicitFormulaCore.Basic").

### 4.2 `NeZero p` not synthesized from `Fact p.Prime`

The first draft omitted `[Fact p.Prime]` on `zeroBlockIdx`,
`zeroBlock`, and the block-index lemmas, so `LZeros χ` at level `p`
could not find `NeZero p`. Fix: add `[Fact p.Prime]` to every binder
mentioning level `p` (the instance `Fact p.Prime → NeZero p` is then
found, as in `Spec.zeroSum_tsum_bound` itself).

### 4.3 `GRHZerosOnLine` is a `def`, not a `∀` — cannot apply directly

`hGRH p χ ρ.1 …` fails with "Function expected … has type
`GRHZerosOnLine`". Fix: unfold once via a type ascription in
`zeroTerm_norm`:
`have hGRH' : ∀ (M : ℕ) [NeZero M] (χ : …) (s : ℂ), 0 < s.re → … := hGRH`.

### 4.4 `zeroBlock_card_le` signature needs `[NeZero χ.conductor]`

`zeroCountN χ.primitiveCharacter hχ0 T` in the `hcount` hypothesis
type requires the instance at signature-elaboration time, before any
proof `have` runs. Fix: add `[NeZero χ.conductor]` as an
instance-implicit binder on the lemma (callers supply it with `have`).

### 4.5 Metavariable finset in `zeroBlock_finite`

`apply Set.Finite.subset (Finset.finite_toSet _)` left the finset a
metavariable, which stuck the `NeZero ?m` search in the following
`rw [zerosUpToN_mem]`. Fix: name the finset explicitly
(`zerosUpToN χ.primitiveCharacter hχ0 (2^(k+1))`).

### 4.6 `Fintype.card_coe` needs the Finset coe-sort

The injection's target was written as `↥(↑(zerosUpToN …) : Set ℂ)`,
for which `Fintype.card_coe` does not apply (the coercion is
Finset→Set→Type). Fix: target `↥(zerosUpToN …)` directly (Finset
coe-sort); the final step is `rw [Fintype.card_coe]; rfl` (the `rfl`
unfolds `zeroCountN`).

### 4.7 Injectivity proof: `congrArg Subtype.val` / `Subtype.ext_iff` ambiguity

Both unify the wrong way (the expected type drives `?a := ↑a`).
Fix: `congrArg` with an explicitly typed function
`(Subtype.val : ↥(zerosUpToN …) → ℂ)`.

### 4.8 `le_of_not_lt` does not exist

Fix: `not_lt.mp h2`.

### 4.9 `mul_le_mul` argument order

`mul_le_mul him him (abs_nonneg _) (by positivity)` has the
`0 ≤ c` / `0 ≤ b` arguments swapped relative to the goal. Fix:
`mul_le_mul him him (by positivity) (abs_nonneg _)`.

### 4.10 `Finset.sum_le_card_nsmul` takes a two-argument bound

`hterm : ∀ ρ, …` does not match `∀ x ∈ s, …`. Fix: pass
`(fun ρ _ => hterm ρ)`.

### 4.11 `field_simp` already closes the goal

In `hblockk`'s final algebra, `field_simp; ring` failed with "No
goals to be solved" — `field_simp` closed both goals itself. Fix:
drop the trailing `ring` in those two spots (the final `hC` step
still needs `field_simp; ring`).

### 4.12 `∑'` body precedence (`r:67`) — the subtlest trap

`∑' k, A + B` parses as `(∑' k, A) + B`: the `∑'` notation parses
its body at precedence 67, and `+` is precedence 65, so `B` falls
outside the binder ("Unknown identifier `k`" in `B`). This hit
`hgsum`'s statement, the `hgsum`/`hform` calc first lines, and the
final calc's majorant tsum. Fix: parenthesize the body:
`∑' k, (A + B)`. (Lambda bodies `fun k => A + B` are unaffected.)

### 4.13 Lambda binders and `(k : ℝ)` ascriptions

In `hsplit` / `hsplit_form`, the RHS `(fun k => … (k : ℝ) * …)`
elaborated `k : ℝ` (the ascription forced the binder's type).
Fix: explicit binder type `(fun k : ℕ => …)` on every split lambda.

### 4.14 `Summable.tsum_mul_left (a) (hf)` argument order

`Summable.tsum_mul_left _ hs1` leaves `a` a metavariable (the
rewrite pattern becomes `∑' i, ?a * f i` and fails to match).
Fix: pass the scalar explicitly, e.g.
`Summable.tsum_mul_left (Real.log p) hgeom`, and for the
already-multiplied functions use the un-multiplied summability
(`hgeom`, `hsum_k`, `hform_sum`) as `hf`.

### 4.15 `Summable.of_finite` takes no explicit argument

`Summable.of_finite _` fails ("Function expected … has type
`Summable ?m ?m`"). Fix: bare `exact Summable.of_finite`.

### 4.16 `have e := …` is opaque — the fiber `rfl` cannot unfold it

In `htsum`, `e ⟨k, ρ⟩` must reduce to `↑ρ` for the per-fiber
equality, but `have` introduces an opaque fvar. Fix: drop the local
`e` entirely and write `Set.sigmaEquiv (zeroBlock χ) hpart` as a
concrete term everywhere in `htsum`; the per-fiber `rfl` then unfolds
the definition (delta + iota) as needed.

### 4.17 Minor cleanups

* `hlog`: after `rw [Real.log_mul, Real.log_pow]` the goal is
  `log p + ↑(k+1) * log 2 = log p + (↑k + 1) * log 2`; fix with
  `simp only [Nat.cast_add, Nat.cast_one]`.
* `haveI : Fintype …` → `have : Fintype …` (linter; TC still finds
  the instance — same as the (N) burner).
* `if_neg`/`if_pos`/`push_neg` deprecations → `ite_eq_right` /
  `ite_eq_left` / `push Not` (verified firsthand in the Lean core
  sources, `Init/Core.lean:1179,1188`).
* Two `funext k; push_cast; ring` steps: `push_cast` did nothing
  (linter) — dropped, `ring` alone closes them.
* `import Mathlib` in a scratch file timed out at 600 s under cell
  load (cold full import); all scratch checks used the repo's own
  imports instead (6–25 s each).

## 5. Mathlib names verified firsthand (local checkout, before writing)

* `summable_partition` (root namespace, `InfiniteSum/Real.lean:77`):
  `0 ≤ f → (∀ i, ∃! j, i ∈ s j) → (Summable f ↔ (∀ j, Summable
  fun i : s j ↦ f i) ∧ Summable fun j ↦ ∑' i : s j, f i)`.
* `Set.sigmaEquiv` (`Data/Set/Lattice/Disjoint.lean:114`):
  `(Σ i, s i) ≃ β`, `toFun | ⟨_, b⟩ => b` — the `rfl` in §4.16
  relies on this being a pattern match.
* `Equiv.tsum_eq`, `Equiv.hasSum_iff`, `Equiv.summable_iff`,
  `Summable.tsum_sigma`, `Summable.of_norm`,
  `Summable.of_norm_bounded`, `Summable.tsum_le_tsum`,
  `Summable.of_nonneg_of_le` (`InfiniteSum/ENNReal.lean:532`),
  `Summable.of_finite`, `Summable.tsum_add`,
  `Summable.tsum_mul_left (a) (hf)` (`InfiniteSum/Ring.lean:55`),
  `tsum_fintype`, `tsum_nonneg`, `norm_tsum_le_tsum_norm` — all
  `#check`ed in a scratch file (see §4.17 for the two that timed out
  on `import Mathlib` and were re-checked with repo imports).
* `summable_pow_mul_geometric_of_norm_lt_one 1`,
  `tsum_coe_mul_geometric_of_norm_lt_one`
  (`SpecificLimits/Normed.lean:660,703`), `tsum_geometric_two`,
  `tsum_geometric_of_lt_one`, `summable_geometric_of_lt_one`
  (`SpecificLimits/Basic.lean:326`), `Nat.log2_lt`
  (`n ≠ 0 → (n.log2 < k ↔ n < 2 ^ k)`), `Nat.le_floor`,
  `Nat.floor_le`, `Nat.lt_floor_add_one`, `Real.log_mul`,
  `Real.log_pow`, `div_le_div_of_nonneg_left`,
  `mul_div_mul_left (a b) (hc : c ≠ 0) : c * a / (c * b) = a / b`
  (`GroupWithZero/Units/Basic.lean:461`), `Set.Finite.of_finite_image`,
  `Fintype.card_le_of_injective`, `Fintype.card_coe`,
  `Finset.sum_le_card_nsmul`, `Complex.abs_im_le_norm`.

## 6. What remains (not this burner)

* The (E) targets (`explicitFormula_truncated`,
  `smoothed_explicit_bound`) and the Bach targets
  (`bach_lemma1_part3`, `bach_lemma1_part4`) — all still sorry in
  `Spec.lean` (4 left). They consume (P) + (N) + (Z); (Z) is now done.
* `ExplicitFormulaCore.lean` (root module) does not import `ZeroSum`
  (nor `Spec`) — coordinator-owned wiring, as with the (N) swap.
* Scratch files (`zcheck*.lean`, `zaxioms.lean`) deleted from the
  repo root after use; nothing committed or pushed.
