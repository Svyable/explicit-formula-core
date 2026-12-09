import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.Chebyshev
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Explicit-formula core — imprimitive characters (3CORE-4, burner B1)

Burner 3CORE-4 (Dec 9, 2026). Status: **proved, sorry-free**.

Sven's shortcut: an imprimitive character `χ` of level `N` and its inducing
primitive character `χ₀` of level `q = χ.conductor` differ only at prime
powers `p^k` with `p ∣ N` and `p ∤ q`, and each such prime contributes at
most `log x` to the smoothed Chebyshev sum. Hence

  `‖ψ_smooth(x, χ) - ψ_smooth(x, χ₀)‖ ≤ ω(N) * log x`,

where `ω(N) = N.primeFactors.card`. The per-prime `log x` bound comes from
counting exponents: `#{k ≥ 1 : p^k ≤ x} * log p ≤ log x`, since
`p^(#{k}) ≤ x`. The helper `primeFactors_card_le_log_div` (`ω(N) ≤
log N / log 2`) is the crude prime-count bound the assembly burner needs
next to it.

No GRH is used anywhere in this file.
-/

namespace ExplicitFormulaCore

/-- `ω(N) ≤ log N / log 2`: from `2^ω(N) ≤ ∏_{p | N} p ≤ N`, taking logs. -/
theorem primeFactors_card_le_log_div (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
  have hN0 : N ≠ 0 := by omega
  have hprod_dvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  have hle : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by omega) hprod_dvd
  have h2 : (2 : ℕ) ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have hlog : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have h1 : (((2 ^ N.primeFactors.card : ℕ)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans h2 hle
    have h2' : Real.log (((2 : ℕ) ^ N.primeFactors.card : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2'
    exact h2'
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hlog

variable {N : ℕ} [NeZero N]

open ArithmeticFunction

/-- `minFac` of a prime power is the prime. -/
theorem minFac_pow_eq_of_prime {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).minFac = p := by
  have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk p)
  have hmin : ((p ^ k).minFac).Prime := Nat.minFac_prime (by omega)
  have hdvd : (p ^ k).minFac ∣ p := hmin.dvd_of_dvd_pow (Nat.minFac_dvd _)
  exact (Nat.prime_dvd_prime_iff_eq hmin hp).mp hdvd

/-- If `p ∣ m` then `p^k` is not coprime to `m` (as integers). -/
theorem not_isCoprime_pow_of_prime_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpm : p ∣ m) : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (m : ℤ) := by
  rw [Nat.isCoprime_iff_coprime]
  intro hcop
  have h1 : Nat.Coprime p m := (Nat.coprime_pow_left_iff hk p m).mp hcop
  exact (hp.coprime_iff_not_dvd.mp h1) hpm

/-- If `p ∤ m` then `p^k` is coprime to `m` (as integers). -/
theorem isCoprime_pow_of_prime_not_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpm : ¬ p ∣ m) : IsCoprime ((p ^ k : ℕ) : ℤ) (m : ℤ) := by
  rw [Nat.isCoprime_iff_coprime, Nat.coprime_pow_left_iff hk]
  exact hp.coprime_iff_not_dvd.mpr hpm

omit [NeZero N] in
/-- A Dirichlet character applied to a natural number is the same as applied
to its image in `ℤ`. -/
theorem dirichletCharacter_apply_natCast (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ n = χ (n : ℤ) := by
  push_cast
  rfl

/-- The difference term vanishes off the support: if `n` is not a prime power
whose least prime factor divides `N` but not the conductor, the `χ` and `χ₀`
contributions at `n` agree (both zero, or equal). -/
theorem sub_primitiveCharacter_term_eq_zero_of_not_mem {χ : DirichletCharacter ℂ N}
    {x : ℝ} {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊)
    (hnot : ¬ (IsPrimePow n ∧
      n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor))) :
    ((χ n : ℂ) - (χ.primitiveCharacter n : ℂ)) * (ArithmeticFunction.vonMangoldt n : ℂ)
        * (1 - (n : ℂ) / (x : ℂ)) = 0 := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmin : (p ^ k).minFac = p := minFac_pow_eq_of_prime hp hk.ne'
    have hpS : p ∉ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor) := by
      intro h
      apply hnot
      exact ⟨hpp, by rw [hmin]; exact h⟩
    have hpN : ¬ p ∣ N ∨ p ∣ χ.conductor := by
      by_contra hcon
      push Not at hcon
      apply hpS
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hcon.1, NeZero.ne N⟩, hcon.2⟩
    rcases hpN with hpn | hpq
    · -- `p ∤ N`: `χ₀` and `χ` agree at `p^k`.
      have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (N : ℤ) :=
        isCoprime_pow_of_prime_not_dvd hp hk hpn
      have heq : (χ.primitiveCharacter ((p ^ k : ℕ)) : ℂ) = (χ ((p ^ k : ℕ)) : ℂ) := by
        rw [dirichletCharacter_apply_natCast, dirichletCharacter_apply_natCast]
        exact DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcop
      rw [heq, sub_self, zero_mul, zero_mul]
    · -- `p ∣ q`: both characters vanish at `p^k`.
      have h1 : (χ ((p ^ k : ℕ)) : ℂ) = 0 := by
        have h := (DirichletCharacter.apply_eq_zero_iff χ (((p ^ k : ℕ)) : ℤ)).mpr
          (not_isCoprime_pow_of_prime_dvd hp hk (dvd_trans hpq χ.conductor_dvd_level))
        rw [dirichletCharacter_apply_natCast]
        exact h
      have h2 : (χ.primitiveCharacter ((p ^ k : ℕ)) : ℂ) = 0 := by
        have h := (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter
          (((p ^ k : ℕ)) : ℤ)).mpr (not_isCoprime_pow_of_prime_dvd hp hk hpq)
        rw [dirichletCharacter_apply_natCast]
        exact h
      rw [h1, h2, sub_self, zero_mul, zero_mul]
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    rw [hΛ]
    simp

omit [NeZero N] in
/-- On the support, one term is at most `log p`: `χ` vanishes there,
`‖χ₀‖ ≤ 1`, `Λ(p^k) = log p`, and the smoothing weight has norm `≤ 1`. -/
theorem norm_sub_primitiveCharacter_term_le_log {χ : DirichletCharacter ℂ N} {x : ℝ}
    (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊)
    (hmem : IsPrimePow n ∧
      n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)) :
    ‖((χ n : ℂ) - (χ.primitiveCharacter n : ℂ)) * (ArithmeticFunction.vonMangoldt n : ℂ)
        * (1 - (n : ℂ) / (x : ℂ))‖ ≤ Real.log n.minFac := by
  obtain ⟨hpp, hminS⟩ := hmem
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  have hmin : (p ^ k).minFac = p := minFac_pow_eq_of_prime hp hk.ne'
  rw [hmin, Finset.mem_filter, Nat.mem_primeFactors] at hminS
  obtain ⟨⟨-, hpN, -⟩, _hpq⟩ := hminS
  have hχ0 : (χ ((p ^ k : ℕ)) : ℂ) = 0 := by
    have h := (DirichletCharacter.apply_eq_zero_iff χ (((p ^ k : ℕ)) : ℤ)).mpr
      (not_isCoprime_pow_of_prime_dvd hp hk hpN)
    rw [dirichletCharacter_apply_natCast]
    exact h
  have hΛ : ‖(ArithmeticFunction.vonMangoldt (p ^ k) : ℂ)‖ = Real.log p := by
    rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hnM : p ^ k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
  have hw : ‖(1 : ℂ) - ((p ^ k : ℕ) : ℂ) / (x : ℂ)‖ ≤ 1 :=
    norm_one_sub_div_le_one hx hnM
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [hmin]
  calc ‖((χ ((p ^ k : ℕ)) : ℂ) - (χ.primitiveCharacter ((p ^ k : ℕ)) : ℂ))
          * (ArithmeticFunction.vonMangoldt (p ^ k) : ℂ)
          * (1 - ((p ^ k : ℕ) : ℂ) / (x : ℂ))‖
      = ‖(χ.primitiveCharacter ((p ^ k : ℕ)) : ℂ)‖
          * ‖(ArithmeticFunction.vonMangoldt (p ^ k) : ℂ)‖
          * ‖(1 : ℂ) - ((p ^ k : ℕ) : ℂ) / (x : ℂ)‖ := by
        rw [hχ0]
        simp only [zero_sub, neg_mul, norm_neg, norm_mul]
    _ ≤ 1 * Real.log p * 1 := by
        apply mul_le_mul
        · apply mul_le_mul
          · exact DirichletCharacter.norm_le_one _ _
          · exact le_of_eq hΛ
          · exact norm_nonneg _
          · exact zero_le_one
        · exact hw
        · exact norm_nonneg _
        · exact mul_nonneg zero_le_one hlogp
    _ = Real.log p := by simp

/-- The support sum, grouped by prime: each `p` in the support contributes
`(p.log ⌊x⌋₊) * log p ≤ log x`, and there are at most `ω(N)` such primes. -/
theorem sum_log_minFac_filter_le (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => IsPrimePow n ∧ n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
      Real.log n.minFac
      ≤ (N.primeFactors.card : ℝ) * Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hM1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hM0 : ⌊x⌋₊ ≠ 0 := by omega
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hset : ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n => IsPrimePow n ∧ n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)))
      = ((N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊)).biUnion
        (fun p => (Finset.Icc 1 (p.log ⌊x⌋₊)).image (p ^ ·)) := by
    ext n
    constructor
    · intro hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hnIcc, hpp, hminS⟩ := hn
      obtain ⟨h1n, hMn⟩ := Finset.mem_Icc.mp hnIcc
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hmin : (p ^ k).minFac = p := minFac_pow_eq_of_prime hp hk.ne'
      rw [hmin, Finset.mem_filter, Nat.mem_primeFactors] at hminS
      obtain ⟨⟨-, hpN, -⟩, hpq⟩ := hminS
      rw [Finset.mem_biUnion]
      refine ⟨p, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨⟨hp, hpN, NeZero.ne N⟩, hpq⟩, le_trans (Nat.le_self_pow hk.ne' p) hMn⟩
      · rw [Finset.mem_image]
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hMn⟩, rfl⟩
    · intro h
      obtain ⟨p, hpS, hkmem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨k, hk, hpk⟩ := Finset.mem_image.mp hkmem
      subst hpk
      rw [Finset.mem_filter] at hpS
      obtain ⟨hpS', hpM⟩ := hpS
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hpS'
      obtain ⟨⟨hpprime, hpN, -⟩, hpq⟩ := hpS'
      obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact pow_pos hpprime.pos k
      · exact le_trans (Nat.pow_le_pow_right hpprime.pos hkM)
          (Nat.pow_log_le_self p hM0)
      · exact (isPrimePow_nat_iff _).mpr ⟨p, k, hpprime, hk1, rfl⟩
      · rw [minFac_pow_eq_of_prime hpprime (by omega : k ≠ 0), Finset.mem_filter,
          Nat.mem_primeFactors]
        exact ⟨⟨hpprime, hpN, NeZero.ne N⟩, hpq⟩
  rw [hset, Finset.sum_biUnion ?disj]
  · calc ∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊),
            ∑ q ∈ (Finset.Icc 1 (p.log ⌊x⌋₊)).image (p ^ ·), Real.log q.minFac
        = ∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊),
            ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), Real.log (p ^ k).minFac := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors] at hp
          obtain ⟨⟨⟨hpprime, -, -⟩, -⟩, -⟩ := hp
          exact Finset.sum_image (Nat.pow_right_injective hpprime.two_le).injOn
      _ = ∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊),
            ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), Real.log p := by
          apply Finset.sum_congr rfl
          intro p hp
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors] at hp
          obtain ⟨⟨⟨hpprime, -, -⟩, -⟩, -⟩ := hp
          obtain ⟨hk1, -⟩ := Finset.mem_Icc.mp hk
          rw [minFac_pow_eq_of_prime hpprime (by omega : k ≠ 0)]
      _ = ∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊),
            (p.log ⌊x⌋₊ : ℝ) * Real.log p := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊),
            Real.log x := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_primeFactors] at hp
          obtain ⟨⟨⟨hpprime, -, -⟩, -⟩, -⟩ := hp
          have hpow : p ^ p.log ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self p hM0
          have hle : ((p ^ p.log ⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
            calc ((p ^ p.log ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpow
              _ ≤ x := Nat.floor_le hx0
          have hpos : (0 : ℝ) < ((p ^ p.log ⌊x⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast pow_pos hpprime.pos _
          calc (p.log ⌊x⌋₊ : ℝ) * Real.log p
              = Real.log ((p : ℝ) ^ p.log ⌊x⌋₊) := by rw [Real.log_pow]
            _ = Real.log ((p ^ p.log ⌊x⌋₊ : ℕ) : ℝ) := by rw [Nat.cast_pow]
            _ ≤ Real.log x := Real.log_le_log hpos hle
      _ = (((N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)).filter (· ≤ ⌊x⌋₊)).card : ℝ)
            * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N.primeFactors.card : ℝ) * Real.log x := by
          apply mul_le_mul_of_nonneg_right _ hlogx
          exact_mod_cast le_trans (Finset.card_filter_le _ _)
            (Finset.card_filter_le _ _)
  · -- the prime-power families for distinct primes are disjoint
    intro p₁ hp₁ p₂ hp₂ hne
    show Disjoint (Finset.image (p₁ ^ ·) (Finset.Icc 1 (p₁.log ⌊x⌋₊)))
      (Finset.image (p₂ ^ ·) (Finset.Icc 1 (p₂.log ⌊x⌋₊)))
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨k₂, hk₂, h⟩ := Finset.mem_image.mp hm₂
    have hp₁prime : p₁.Prime := by
      have hmem : p₁ ∈ N.primeFactors :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).1
      exact (Nat.mem_primeFactors.mp hmem).1
    have hp₂prime : p₂.Prime := by
      have hmem : p₂ ∈ N.primeFactors :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).1
      exact (Nat.mem_primeFactors.mp hmem).1
    obtain ⟨hk₁1, -⟩ := Finset.mem_Icc.mp hk₁
    obtain ⟨hk₂1, -⟩ := Finset.mem_Icc.mp hk₂
    obtain ⟨hpq, -⟩ :=
      Nat.Prime.pow_inj' hp₁prime hp₂prime (by omega : k₁ ≠ 0) (by omega : k₂ ≠ 0) h.symm
    exact hne hpq

/-- (3CORE-4 B1) The smoothed Chebyshev sum of an imprimitive character
differs from that of its inducing primitive character by at most
`ω(N) * log x`. -/
theorem chebPsiSmooth_sub_primitiveCharacter_norm_le (χ : DirichletCharacter ℂ N) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x‖ ≤
      (N.primeFactors.card : ℝ) * Real.log x := by
  have hdiff : chebPsiSmooth χ x - chebPsiSmooth χ.primitiveCharacter x
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (((χ n : ℂ) - (χ.primitiveCharacter n : ℂ)) * (ArithmeticFunction.vonMangoldt n : ℂ)
            * (1 - (n : ℂ) / (x : ℂ))) := by
    unfold chebPsiSmooth
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hdiff]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((χ n : ℂ) - (χ.primitiveCharacter n : ℂ))
            * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ)))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖((χ n : ℂ) - (χ.primitiveCharacter n : ℂ))
            * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n => IsPrimePow n ∧ n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
          ‖((χ n : ℂ) - (χ.primitiveCharacter n : ℂ))
            * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))‖ := by
        symm
        apply Finset.sum_subset
        · exact Finset.filter_subset _ _
        · intro n hn hnnot
          have h0 := sub_primitiveCharacter_term_eq_zero_of_not_mem hn (fun hmem =>
            hnnot (Finset.mem_filter.mpr ⟨hn, hmem⟩))
          rw [h0]
          simp
    _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n => IsPrimePow n ∧ n.minFac ∈ N.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
          Real.log n.minFac := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_filter] at hn
        exact norm_sub_primitiveCharacter_term_le_log hx hn.1 hn.2
    _ ≤ (N.primeFactors.card : ℝ) * Real.log x := sum_log_minFac_filter_le χ hx

end ExplicitFormulaCore
