# E-TRACE-3CORE4-LEMMA — finite-sum lemma: imprimitive vs primitive smoothed sum (3CORE-4 B1, Dec 9, 2026)

Burner 3CORE-4 B1 (load-bearing lemma). Status: **proved, exit 0, standard axioms only, zero sorry**.

## Target

`ExplicitFormulaCore/Imprimitive.lean`, imported by `ExplicitFormulaCore.lean`:

```lean
theorem chebPsiSmooth_sub_primitiveCharacter_norm_le (χ : DirichletCharacter ℂ N) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x‖ ≤
      (N.primeFactors.card : ℝ) * Real.log x
```

plus the helper the bound burner needs, in the same file:

```lean
theorem primeFactors_card_le_log_div (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2
```

No GRH anywhere. No fallback was needed: the sharp per-prime `log x` bound
proved as stated — no `2·log x`, no silent weakening.

## Proof route (as executed)

1. **One sum.** `chebPsiSmooth χ x - chebPsiSmooth χ₀ x` is rewritten as a
   single sum over `Finset.Icc 1 ⌊x⌋₊` via `Finset.sum_sub_distrib` + `ring`
   per term; `norm_sum_le` moves the norm inside.
2. **Support.** The difference term at `n` vanishes unless `n` is a prime
   power `p^k` with `p ∣ N` and `p ∤ χ.conductor`
   (`sub_primitiveCharacter_term_eq_zero_of_not_mem`):
   - `Λ n = 0` unless `IsPrimePow n` (`vonMangoldt_eq_zero_iff`).
   - For `n = p^k`: if `p ∣ q` then both characters vanish
     (`DirichletCharacter.apply_eq_zero_iff` + `¬ IsCoprime (p^k : ℤ) m`
     from `Nat.coprime_pow_left_iff` + `Nat.Prime.coprime_iff_not_dvd`);
     if `p ∤ N` then `χ₀ n = χ n`
     (`DirichletCharacter.primitiveCharacter_apply_of_isCoprime`).
   - The surviving case is exactly `p ∣ N`, `p ∤ q`, where `χ n = 0`.
3. **Pointwise bound on the support**
   (`norm_sub_primitiveCharacter_term_le_log`): `‖χ₀ n‖ ≤ 1`
   (`DirichletCharacter.norm_le_one`), `Λ (p^k) = log p`
   (`vonMangoldt_apply_pow` + `vonMangoldt_apply_prime`),
   `‖1 - n/x‖ ≤ 1` (`norm_one_sub_div_le_one` from Chebyshev.lean), so
   the term is `≤ log p = log n.minFac`.
4. **Grouping by prime** (`sum_log_minFac_filter_le`): the support is the
   biUnion over `p ∈ S.filter (· ≤ ⌊x⌋₊)` (with `S = N.primeFactors.filter
   (¬ · ∣ q)`) of the images of `k ↦ p^k` on `Icc 1 (p.log ⌊x⌋₊)` —
   adapted from Mathlib's `psi_eq_sum_mul_log_prime` proof (same biUnion /
   `sum_biUnion` / `sum_image` skeleton, disjointness via
   `Nat.Prime.pow_inj'`). Each prime contributes
   `(p.log ⌊x⌋₊) * log p ≤ log x` because `p ^ p.log ⌊x⌋₊ ≤ ⌊x⌋₊ ≤ x`
   (`Nat.pow_log_le_self`, `Nat.floor_le`, `Real.log_pow`,
   `Real.log_le_log`). Summing over at most `ω(N)` primes gives the bound.
5. **Helper.** `2^ω(N) ≤ ∏_{p | N} p ≤ N` (`Finset.prod_le_prod` with
   each prime `≥ 2`, `Nat.prod_primeFactors_dvd`, `Nat.le_of_dvd`); take
   logs (`Real.log_pow`, `le_div_iff₀`).

## Supporting lemmas in the file

- `minFac_pow_eq_of_prime`: `(p ^ k).minFac = p` for `p` prime, `k ≠ 0`
  (Mathlib has no `Nat.minFac_pow`; proved via `Nat.minFac_prime` +
  `Nat.Prime.dvd_of_dvd_pow` + `Nat.prime_dvd_prime_iff_eq`).
- `not_isCoprime_pow_of_prime_dvd`, `isCoprime_pow_of_prime_not_dvd`:
  `IsCoprime ((p^k : ℕ) : ℤ) (m : ℤ)` iff `¬ p ∣ m`.
- `dirichletCharacter_apply_natCast`: `χ n = χ (n : ℤ)` for `n : ℕ`
  (`push_cast; rfl`); the `((p ^ k : ℕ))` ascription is needed wherever
  `χ (p ^ k)` is written, or Lean elaborates `p ^ k` in `ZMod` and the
  cast form `(↑p)^k` no longer matches `↑(p^k)`.

## Verification — DONE Dec 9, ~17:00 CT

- `lake build ExplicitFormulaCore.Imprimitive` — exit 0
  (`✔ [3654/3654] Built ExplicitFormulaCore.Imprimitive`).
- `lake build ExplicitFormulaCore` (root, with the new import) — exit 0
  (`✔ [3776/3777] Built ExplicitFormulaCore`).
- `#print axioms` on all five theorems in the file
  (`chebPsiSmooth_sub_primitiveCharacter_norm_le`,
  `primeFactors_card_le_log_div`, `sum_log_minFac_filter_le`,
  `norm_sub_primitiveCharacter_term_le_log`,
  `sub_primitiveCharacter_term_eq_zero_of_not_mem`):
  each depends only on `[propext, Classical.choice, Quot.sound]`.
- `grep` for `sorry` / `admit` / `axiom` in `Imprimitive.lean`: the only
  hit is the doc comment "proved, sorry-free" — zero actual sorries.
- Toolchain: Lean rc2, Mathlib rev `0653561` (unchanged); branch
  `3core-4/imprimitive` at main `ab3f8e5`; `git fetch` before work; only
  own files committed (`ExplicitFormulaCore/Imprimitive.lean`,
  `ExplicitFormulaCore.lean`, this trace). No `git add -A`, no merge —
  merge is the coordinator's/parent's tap.

## Notes for the bound burner (B2)

- The bound is stated for `χ.primitiveCharacter` at level `χ.conductor`;
  the assembly step should combine it with the primitive bound for
  `χ₀` (already proved for primitive `χ ≠ 1` in Exp2Assembly) plus
  `primeFactors_card_le_log_div` to control `ω(N)`.
- `sum_log_minFac_filter_le` is the reusable piece if the grouping
  argument is needed again with a different weight.
