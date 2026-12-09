import ExplicitFormulaCore.Basic
import ExplicitFormulaCore.ZeroCounting
import ExplicitFormulaCore.ZetaZeroCounting
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Explicit-formula core — the zero-sum estimate (Z), Bach (4)

Burner 3CORE-2 (Z) (Dec 9, 2026). Status: **proved — Lean exit 0, standard
axioms only** (see `research/Z-TRACE.md` for the check record).

Target: `Spec.zeroSum_tsum_bound` — under GRH, the sum
`∑' ρ : LZeros χ, x^ρ / (ρ (ρ + 1))` is absolutely convergent and
`‖∑' …‖ ≤ C · √x · log p`. This is the step where GRH is used: every zero
has `Re ρ = 1/2`, so `|x^ρ| = √x` (`zero_abs_pow`, `Basic.lean`), and the
tail is controlled by zero counting (N).

## Route (dyadic blocks)

Split the zeros by the height `|Im ρ|`: block `0` is `|Im ρ| < 2`
(finitely many zeros, each term `√x / (‖ρ‖·‖ρ+1‖)` — the finite sum of
`1/(‖ρ‖·‖ρ+1‖)` over this block is the constant `S₀`, which may depend
on `χ`); block `k ≥ 1` is `2^k ≤ |Im ρ| < 2^(k+1)`. On block `k ≥ 1` each
term has norm `≤ √x / 4^k` (since `‖ρ‖, ‖ρ+1‖ ≥ |Im ρ| ≥ 2^k`), and the
block has `≤ N(2^(k+1)) ≪ 2^k · log (p·2^k)` zeros by (N) applied to the
primitive character (the zero sets agree by
`LZeros_eq_primitiveCharacter`, and `log (qT) ≤ log (pT)` since `q | p`).
Hence block `k` contributes `≪ √x · log (p·2^k) / 2^k`, and
`∑_k log (p·2^k) / 2^k = 2 log p + 4 log 2 < ∞`. Summability follows
from the same block estimate via `summable_partition` (the blocks
partition `LZeros χ` by construction).

## Import cycle

`Spec.lean` imports this file, so this file cannot import `Spec` — in
particular it cannot use `Spec.zeroCount_bound`. The count bound used
here is `zeroCount_bound_nonprincipal` (primitive character) from
`ZeroCounting.lean`, bridged through `LZeros_eq_primitiveCharacter`
from `ZetaZeroCounting.lean`, exactly as `Spec.zeroCount_bound` does.
`GRHZerosOnLine` / `GRHNonvanishing` live in `Basic.lean` (moved
verbatim from `Spec.lean`, Dec 9, 2026) for the same reason.
-/

namespace ExplicitFormulaCore

/-- `2 ^ log₂ m ≤ m` for `m ≠ 0`, from `Nat.log2_lt`. -/
theorem pow_two_log2_le {m : ℕ} (hm : m ≠ 0) : 2 ^ m.log2 ≤ m := by
  by_contra h
  have hlt : m < 2 ^ m.log2 := lt_of_not_ge h
  exact lt_irrefl _ ((Nat.log2_lt hm).mpr hlt)

/-- `m < 2 ^ (log₂ m + 1)` for `m ≠ 0`, from `Nat.log2_lt`. -/
theorem lt_pow_succ_log2 {m : ℕ} (hm : m ≠ 0) : m < 2 ^ (m.log2 + 1) :=
  (Nat.log2_lt hm).mp (Nat.lt_succ_self _)

/-- Dyadic block index of a zero: `0` for `|Im ρ| < 2`, else
`log₂ ⌊|Im ρ|⌋₊`. The blocks `zeroBlock χ k` partition `LZeros χ`. -/
noncomputable def zeroBlockIdx {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (ρ : LZeros χ) : ℕ :=
  if |ρ.1.im| < 2 then 0 else (⌊|ρ.1.im|⌋₊).log2

/-- The `k`-th dyadic block of zeros of `L(s, χ)`. -/
def zeroBlock {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (k : ℕ) :
    Set (LZeros χ) :=
  {ρ | zeroBlockIdx χ ρ = k}

/-- Block `0` means `|Im ρ| < 2`: if `|Im ρ| ≥ 2` then
`⌊|Im ρ|⌋₊ ≥ 2`, so its `log₂` is `≥ 1`. -/
theorem zeroBlockIdx_im_lt_two {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {ρ : LZeros χ}
    (h : zeroBlockIdx χ ρ = 0) : |ρ.1.im| < 2 := by
  unfold zeroBlockIdx at h
  by_cases h2 : |ρ.1.im| < 2
  · exact h2
  · exfalso
    rw [ite_eq_right h2] at h
    have hm2 : 2 ≤ ⌊|ρ.1.im|⌋₊ := Nat.le_floor (by exact_mod_cast not_lt.mp h2)
    have hm0 : ⌊|ρ.1.im|⌋₊ ≠ 0 := by omega
    have hlt := lt_pow_succ_log2 hm0
    rw [h] at hlt
    simp at hlt
    omega

/-- On block `k ≥ 1`, `2^k ≤ |Im ρ| < 2^(k+1)`. -/
theorem zeroBlockIdx_im_bounds {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {ρ : LZeros χ}
    {k : ℕ} (hk : k ≠ 0) (h : zeroBlockIdx χ ρ = k) :
    (2 : ℝ) ^ k ≤ |ρ.1.im| ∧ |ρ.1.im| < (2 : ℝ) ^ (k + 1) := by
  have hge2 : (2 : ℝ) ≤ |ρ.1.im| := by
    by_contra hc
    push Not at hc
    have : zeroBlockIdx χ ρ = 0 := by
      unfold zeroBlockIdx
      rw [ite_eq_left (by linarith)]
    rw [this] at h
    exact hk h.symm
  have hidx : (⌊|ρ.1.im|⌋₊).log2 = k := by
    unfold zeroBlockIdx at h
    rwa [ite_eq_right (by linarith : ¬ |ρ.1.im| < 2)] at h
  have hm2 : 2 ≤ ⌊|ρ.1.im|⌋₊ := Nat.le_floor hge2
  have hm0 : ⌊|ρ.1.im|⌋₊ ≠ 0 := by omega
  constructor
  · calc (2 : ℝ) ^ k = ((2 ^ (⌊|ρ.1.im|⌋₊).log2 : ℕ) : ℝ) := by
          rw [hidx]; push_cast; ring
      _ ≤ (⌊|ρ.1.im|⌋₊ : ℝ) := by exact_mod_cast pow_two_log2_le hm0
      _ ≤ |ρ.1.im| := Nat.floor_le (abs_nonneg _)
  · have hle : (⌊|ρ.1.im|⌋₊ : ℝ) + 1 ≤
        ((2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) : ℕ) : ℝ) := by
      have h1 : ⌊|ρ.1.im|⌋₊ + 1 ≤ 2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) := lt_pow_succ_log2 hm0
      exact_mod_cast h1
    calc |ρ.1.im| < (⌊|ρ.1.im|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((2 ^ ((⌊|ρ.1.im|⌋₊).log2 + 1) : ℕ) : ℝ) := hle
      _ = (2 : ℝ) ^ (k + 1) := by rw [hidx]; push_cast; ring

/-- Every zero in block `k` has `|Im ρ| < 2^(k+1)`. -/
theorem zeroBlock_im_lt {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) {k : ℕ}
    {ρ : LZeros χ} (hρ : ρ ∈ zeroBlock χ k) : |ρ.1.im| < (2 : ℝ) ^ (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have h := zeroBlockIdx_im_lt_two χ hρ
    calc |ρ.1.im| < 2 := h
      _ = (2 : ℝ) ^ (0 + 1) := by norm_num
  · exact (zeroBlockIdx_im_bounds χ hk hρ).2

/-- Each dyadic block is finite: its image under `Subtype.val` lies in
`zerosUpToN χ₀ (2^(k+1))` for the primitive character `χ₀`
(the zero sets agree by `LZeros_eq_primitiveCharacter`). -/
theorem zeroBlock_finite {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (k : ℕ) : (zeroBlock χ k).Finite := by
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hχ0 : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ), h]
    exact DirichletCharacter.changeLevel_one _
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  apply Set.Finite.subset (Finset.finite_toSet
    (zerosUpToN χ.primitiveCharacter hχ0 ((2 : ℝ) ^ (k + 1))))
  intro z hz
  obtain ⟨ρ, hρ, rfl⟩ := hz
  rw [Finset.mem_coe, zerosUpToN_mem]
  refine ⟨?_, ?_⟩
  · rw [← LZeros_eq_primitiveCharacter χ]
    exact ρ.2
  · exact (zeroBlock_im_lt χ hρ).le

/-- Block `k` has at most `C · 2^(k+1) · log (p · 2^(k+1))` zeros, from
the (N) bound for the primitive character (with `log (qT) ≤ log (pT)`). -/
theorem zeroBlock_card_le {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (_hχ : χ ≠ 1) (hχ0 : χ.primitiveCharacter ≠ 1) [NeZero χ.conductor]
    {C : ℝ} (hC : 0 ≤ C)
    (hcount : ∀ T : ℝ, 2 ≤ T →
      (zeroCountN χ.primitiveCharacter hχ0 T : ℝ) ≤
        C * T * Real.log (χ.conductor * T))
    (k : ℕ) [Fintype ↥(zeroBlock χ k)] :
    (Fintype.card ↥(zeroBlock χ k) : ℝ) ≤
      C * (2 : ℝ) ^ (k + 1) * Real.log (p * (2 : ℝ) ^ (k + 1)) := by
  have hT2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact_mod_cast hp
  have hqpos : (0 : ℝ) < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
  have hqN : χ.conductor ≤ p :=
    Nat.le_of_dvd (by exact_mod_cast (Fact.out : p.Prime).pos)
      (DirichletCharacter.conductor_dvd_level χ)
  -- injection of the block into the primitive counting finset
  let f : ↥(zeroBlock χ k) →
      ↥(zerosUpToN χ.primitiveCharacter hχ0 ((2 : ℝ) ^ (k + 1))) :=
    fun ρ => ⟨ρ.1.1, by
      rw [zerosUpToN_mem]
      refine ⟨?_, ?_⟩
      · rw [← LZeros_eq_primitiveCharacter χ]
        exact ρ.1.2
      · exact (zeroBlock_im_lt χ ρ.2).le⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h2 : (f a : ℂ) = (f b : ℂ) :=
      congrArg (Subtype.val :
        ↥(zerosUpToN χ.primitiveCharacter hχ0 ((2 : ℝ) ^ (k + 1))) → ℂ) hab
    exact Subtype.ext (Subtype.ext h2)
  calc (Fintype.card ↥(zeroBlock χ k) : ℝ)
      ≤ (Fintype.card ↥(zerosUpToN χ.primitiveCharacter hχ0
          ((2 : ℝ) ^ (k + 1))) : ℝ) := by
        exact_mod_cast Fintype.card_le_of_injective f hf
    _ = (zeroCountN χ.primitiveCharacter hχ0 ((2 : ℝ) ^ (k + 1)) : ℝ) := by
        rw [Fintype.card_coe]; rfl
    _ ≤ C * (2 : ℝ) ^ (k + 1) *
          Real.log (χ.conductor * (2 : ℝ) ^ (k + 1)) := hcount _ hT2
    _ ≤ C * (2 : ℝ) ^ (k + 1) * Real.log (p * (2 : ℝ) ^ (k + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hTpos.le)
        apply Real.log_le_log (mul_pos hqpos hTpos)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqN) hTpos.le

/-- Under GRH, the norm of one summand is `√x / (‖ρ‖ · ‖ρ+1‖)`. -/
theorem zeroTerm_norm {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 0 < x) (ρ : LZeros χ) :
    ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ =
      Real.sqrt x / (‖ρ.1‖ * ‖ρ.1 + 1‖) := by
  have hGRH' : ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
    hGRH
  have hre : ρ.1.re = 1 / 2 := hGRH' p χ ρ.1 ρ.2.2.1 ρ.2.2.2 ρ.2.1
  rw [norm_div, norm_mul, zero_abs_pow hx hre]

/-- For `|Im ρ| ≥ 1`, the summand has norm `≤ √x / |Im ρ|²`. -/
theorem zeroTerm_norm_le {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hGRH : GRHZerosOnLine) {x : ℝ} (hx : 1 ≤ x) {ρ : LZeros χ}
    (hρ : 1 ≤ |ρ.1.im|) :
    ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ ≤ Real.sqrt x / |ρ.1.im| ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hprod : |ρ.1.im| ^ 2 ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := by
    have h1 : |ρ.1.im| ≤ ‖ρ.1‖ := Complex.abs_im_le_norm _
    have h2 : |ρ.1.im| ≤ ‖ρ.1 + 1‖ := by
      have h := Complex.abs_im_le_norm (ρ.1 + 1)
      rwa [Complex.add_im, Complex.one_im, add_zero] at h
    calc |ρ.1.im| ^ 2 = |ρ.1.im| * |ρ.1.im| := by rw [pow_two]
      _ ≤ ‖ρ.1‖ * ‖ρ.1 + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  rw [zeroTerm_norm χ hGRH hx0 ρ]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x)
    (pow_pos (by linarith : (0 : ℝ) < |ρ.1.im|) 2) hprod

/-- (Z) The zero-sum estimate, Bach (4): under GRH the sum over the zeros
converges absolutely and is `O(√x · log p)`. The constant may depend on
`p` (and `χ`). Proved here as `zeroSum_tsum_bound_aux`; `Spec.lean`
applies it to discharge the `zeroSum_tsum_bound` sorry. -/
theorem zeroSum_tsum_bound_aux {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) (hGRH : GRHZerosOnLine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      Summable (fun ρ : LZeros χ => (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))) ∧
      ‖∑' ρ : LZeros χ, (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ ≤
        C * Real.sqrt x * Real.log p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).two_le
  have hlogp : (0 : ℝ) < Real.log p := Real.log_pos (by linarith)
  have hlogp_ne : Real.log p ≠ 0 := ne_of_gt hlogp
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hχ0 : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter (χ := χ), h]
    exact DirichletCharacter.changeLevel_one _
  have hprim : DirichletCharacter.IsPrimitive χ.primitiveCharacter :=
    DirichletCharacter.primitiveCharacter_isPrimitive χ
  obtain ⟨CN, hCN, hcount⟩ :=
    zeroCount_bound_nonprincipal χ.primitiveCharacter hχ0 hprim
  -- the low-block constant: the finite sum of `1/(‖ρ‖·‖ρ+1‖)` over block 0
  have : Fintype ↥(zeroBlock χ 0) := (zeroBlock_finite χ hχ 0).fintype
  set S₀ : ℝ := ∑ ρ : ↥(zeroBlock χ 0), (‖ρ.1.1‖ * ‖ρ.1.1 + 1‖)⁻¹ with hS₀
  have hS₀0 : 0 ≤ S₀ := by
    apply Finset.sum_nonneg
    intro ρ _
    positivity
  refine ⟨4 * CN + (2 * S₀ + 8 * CN * Real.log 2) / Real.log p, ?_, ?_⟩
  · exact add_nonneg (by linarith [hCN]) (div_nonneg (by
      have h1 : (0 : ℝ) ≤ 2 * S₀ := by linarith [hS₀0]
      have h2 : (0 : ℝ) ≤ 8 * CN * Real.log 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hCN) hlog2.le
      linarith) hlogp.le)
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  -- the dyadic blocks partition `LZeros χ`
  have hpart : ∀ ρ : LZeros χ, ∃! k, ρ ∈ zeroBlock χ k := by
    intro ρ
    refine ⟨zeroBlockIdx χ ρ, rfl, ?_⟩
    intro j hj
    exact hj.symm
  -- block 0: exact value `√x * S₀`
  have hblock0 : ∑' ρ : ↥(zeroBlock χ 0),
        ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ = Real.sqrt x * S₀ := by
    rw [tsum_fintype, hS₀, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [zeroTerm_norm χ hGRH hx0 ρ.1, div_eq_mul_inv]
  -- block k ≥ 1: `≤ √x * CN * 2 * (log p + (k+1) log 2) / 2^k`
  have hblockk : ∀ k : ℕ, k ≠ 0 →
      ∑' ρ : ↥(zeroBlock χ k),
        ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ ≤
        Real.sqrt x * CN * 2 * (Real.log p + (k + 1) * Real.log 2) / (2 : ℝ) ^ k := by
    intro k hk
    have : Fintype ↥(zeroBlock χ k) := (zeroBlock_finite χ hχ k).fintype
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow2 : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)
        = 2 / (2 : ℝ) ^ k := by
      rw [pow_succ]
      exact mul_div_mul_left 2 ((2 : ℝ) ^ k) h2k
    have hlog : Real.log (p * (2 : ℝ) ^ (k + 1))
        = Real.log p + (k + 1) * Real.log 2 := by
      rw [Real.log_mul (by positivity : (p : ℝ) ≠ 0)
        (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0), Real.log_pow]
      simp only [Nat.cast_add, Nat.cast_one]
    have hterm : ∀ ρ : ↥(zeroBlock χ k),
        ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ ≤
          Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      intro ρ
      have him : (2 : ℝ) ^ k ≤ |ρ.1.1.im| := (zeroBlockIdx_im_bounds χ hk ρ.2).1
      have h1 : (1 : ℝ) ≤ |ρ.1.1.im| := by
        calc (1 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc (1 : ℝ) = (2 : ℝ) ^ 0 := by simp
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ |ρ.1.1.im| := him
      calc ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖
          ≤ Real.sqrt x / |ρ.1.1.im| ^ 2 := zeroTerm_norm_le χ hGRH hx h1
        _ ≤ Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
            apply div_le_div_of_nonneg_left hsqrt _ _
            · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)
                (pow_pos (by norm_num : (0 : ℝ) < 2) k)
            · calc (2 : ℝ) ^ k * (2 : ℝ) ^ k ≤ |ρ.1.1.im| * |ρ.1.1.im| :=
                    mul_le_mul him him (by positivity) (abs_nonneg _)
                _ = |ρ.1.1.im| ^ 2 := by rw [pow_two]
    rw [tsum_fintype]
    calc ∑ ρ : ↥(zeroBlock χ k),
          ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖
        ≤ (Fintype.card ↥(zeroBlock χ k) : ℝ) *
            (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          have h := Finset.sum_le_card_nsmul Finset.univ
            (fun ρ : ↥(zeroBlock χ k) =>
              ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖)
            (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) (fun ρ _ => hterm ρ)
          rwa [Finset.card_univ, nsmul_eq_mul] at h
      _ ≤ (CN * (2 : ℝ) ^ (k + 1) * Real.log (p * (2 : ℝ) ^ (k + 1))) *
            (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact zeroBlock_card_le χ hχ hχ0 hCN hcount k
      _ = Real.sqrt x * CN * 2 * (Real.log p + (k + 1) * Real.log 2) / (2 : ℝ) ^ k := by
          rw [hlog]
          have hreg : (CN * (2 : ℝ) ^ (k + 1) * (Real.log p + (k + 1) * Real.log 2)) *
                (Real.sqrt x / ((2 : ℝ) ^ k * (2 : ℝ) ^ k))
              = Real.sqrt x * CN * (Real.log p + (k + 1) * Real.log 2) *
                ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) := by
            field_simp
          rw [hreg, hpow2]
          field_simp
  -- the summable majorant for the block sums
  have hgeom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_k : Summable (fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    simpa using h
  have hg2 : Summable (fun k : ℕ => (Real.sqrt x * CN * 2) *
      ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)) := by
    have hsplit : (fun k : ℕ => (Real.sqrt x * CN * 2) *
          ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k))
        = (fun k : ℕ => (Real.sqrt x * CN * 2 * Real.log p) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * 2 * Real.log 2) * ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            (Real.sqrt x * CN * 2 * Real.log 2) * ((1 : ℝ) / 2) ^ k) := by
      funext k; ring
    rw [hsplit]
    apply Summable.add
    · apply Summable.add
      · exact hgeom.mul_left _
      · exact hsum_k.mul_left _
    · exact hgeom.mul_left _
  have hg_summable : Summable (fun k : ℕ =>
      (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * 2) *
          ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)) :=
    (hgeom.mul_left _).add hg2
  have hle : ∀ k : ℕ, (∑' ρ : ↥(zeroBlock χ k),
        ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖)
      ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * 2) *
          ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hblock0]
      simp only [pow_zero, mul_one]
      apply le_add_of_nonneg_right
      positivity
    · have hb := hblockk k hk
      have hconv : Real.sqrt x * CN * 2 * (Real.log p + (k + 1) * Real.log 2) / (2 : ℝ) ^ k
          = (Real.sqrt x * CN * 2) *
            ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k) := by
        rw [div_pow, one_pow, mul_one_div]; ring
      rw [hconv] at hb
      calc (∑' ρ : ↥(zeroBlock χ k),
            ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖)
          ≤ (Real.sqrt x * CN * 2) *
              ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k) := hb
        _ ≤ (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
            (Real.sqrt x * CN * 2) *
              ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k) := by
          apply le_add_of_nonneg_left
          positivity
  have hblock_summable : Summable (fun k : ℕ => ∑' ρ : ↥(zeroBlock χ k),
      ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖) :=
    Summable.of_nonneg_of_le
      (fun k => tsum_nonneg (fun ρ => norm_nonneg _)) hle hg_summable
  -- absolute convergence, via the partition
  have hnorm_summable : Summable (fun ρ : LZeros χ =>
      ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖) := by
    refine (summable_partition (fun ρ => norm_nonneg _) hpart).mpr ⟨?_, ?_⟩
    · intro k
      have : Fintype ↥(zeroBlock χ k) := (zeroBlock_finite χ hχ k).fintype
      exact Summable.of_finite
    · exact hblock_summable
  have hsum_f : Summable (fun ρ : LZeros χ =>
      (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))) :=
    Summable.of_norm hnorm_summable
  refine ⟨hsum_f, ?_⟩
  -- the value of the norm sum, by blocks
  have htsum : (∑' ρ : LZeros χ, ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖)
      = ∑' k : ℕ, ∑' ρ : ↥(zeroBlock χ k),
          ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ := by
    have hsig : Summable (fun y : (Σ k, ↥(zeroBlock χ k)) =>
        ‖(x : ℂ) ^ ((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 /
          (((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 *
            (((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 + 1))‖) :=
      (Equiv.summable_iff (Set.sigmaEquiv (zeroBlock χ) hpart)).mpr hnorm_summable
    have hfib : ∀ k : ℕ, (∑' ρ : ↥(zeroBlock χ k),
          ‖(x : ℂ) ^ ((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 /
            (((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 *
              (((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 + 1))‖)
        = ∑' ρ : ↥(zeroBlock χ k),
          ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ := by
      intro k
      apply tsum_congr
      intro ρ
      rfl
    calc (∑' ρ : LZeros χ, ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖)
        = ∑' y : (Σ k, ↥(zeroBlock χ k)),
            ‖(x : ℂ) ^ ((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 /
              (((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 *
                (((Set.sigmaEquiv (zeroBlock χ) hpart) y).1 + 1))‖ :=
          (Equiv.tsum_eq (Set.sigmaEquiv (zeroBlock χ) hpart) _).symm
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlock χ k),
            ‖(x : ℂ) ^ ((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 /
              (((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 *
                (((Set.sigmaEquiv (zeroBlock χ) hpart) ⟨k, ρ⟩).1 + 1))‖ :=
          Summable.tsum_sigma hsig
      _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlock χ k),
            ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ := by
          apply tsum_congr
          intro k
          exact hfib k
  -- the majorant's tsum: `∑ (1/2)^k = 2`, `∑ k (1/2)^k = 2`
  have hgeom2 : (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) = 2 := tsum_geometric_two
  have hkgeom : (∑' k : ℕ, (k : ℝ) * ((1 : ℝ) / 2) ^ k) = 2 := by
    have h := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 : ℝ) / 2)
      (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
    rw [h]; norm_num
  have hgsum : (∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
        (Real.sqrt x * CN * 2) *
          ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)))
      = Real.sqrt x * (2 * S₀ + 4 * CN * Real.log p + 8 * CN * Real.log 2) := by
    have hs1 : Summable (fun k : ℕ => Real.log p * ((1 : ℝ) / 2) ^ k) :=
      hgeom.mul_left _
    have hs2 : Summable (fun k : ℕ =>
        Real.log 2 * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) := hsum_k.mul_left _
    have hs3 : Summable (fun k : ℕ => Real.log 2 * ((1 : ℝ) / 2) ^ k) :=
      hgeom.mul_left _
    have hsplit_form : (fun k : ℕ => (Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)
        = (fun k : ℕ => Real.log p * ((1 : ℝ) / 2) ^ k +
            Real.log 2 * ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
            Real.log 2 * ((1 : ℝ) / 2) ^ k) := by
      funext k; ring
    have hform_sum : Summable (fun k : ℕ => (Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k) := by
      rw [hsplit_form]
      exact (hs1.add hs2).add hs3
    have hform : (∑' k : ℕ, (Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)
        = 2 * Real.log p + 4 * Real.log 2 := by
      rw [hsplit_form]
      calc (∑' k : ℕ, (Real.log p * ((1 : ℝ) / 2) ^ k +
              Real.log 2 * ((k : ℝ) * ((1 : ℝ) / 2) ^ k) +
              Real.log 2 * ((1 : ℝ) / 2) ^ k))
          = (∑' k : ℕ, Real.log p * ((1 : ℝ) / 2) ^ k) +
              (∑' k : ℕ, Real.log 2 * ((k : ℝ) * ((1 : ℝ) / 2) ^ k)) +
              (∑' k : ℕ, Real.log 2 * ((1 : ℝ) / 2) ^ k) := by
            rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
        _ = Real.log p * 2 + Real.log 2 * 2 + Real.log 2 * 2 := by
            rw [Summable.tsum_mul_left (Real.log p) hgeom,
              Summable.tsum_mul_left (Real.log 2) hsum_k,
              Summable.tsum_mul_left (Real.log 2) hgeom, hgeom2, hkgeom]
        _ = 2 * Real.log p + 4 * Real.log 2 := by ring
    calc (∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * 2) *
            ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)))
        = (∑' k : ℕ, (Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k) +
            (∑' k : ℕ, (Real.sqrt x * CN * 2) *
              ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)) :=
          Summable.tsum_add (hgeom.mul_left _) hg2
      _ = Real.sqrt x * S₀ * 2 +
            Real.sqrt x * CN * 2 * (2 * Real.log p + 4 * Real.log 2) := by
          rw [Summable.tsum_mul_left (Real.sqrt x * S₀) hgeom,
            hgeom2,
            Summable.tsum_mul_left (Real.sqrt x * CN * 2) hform_sum,
            hform]
      _ = Real.sqrt x * (2 * S₀ + 4 * CN * Real.log p + 8 * CN * Real.log 2) := by ring
  calc ‖∑' ρ : LZeros χ, (x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖
      ≤ ∑' ρ : LZeros χ, ‖(x : ℂ) ^ ρ.1 / (ρ.1 * (ρ.1 + 1))‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ = ∑' k : ℕ, ∑' ρ : ↥(zeroBlock χ k),
          ‖(x : ℂ) ^ ρ.1.1 / (ρ.1.1 * (ρ.1.1 + 1))‖ := htsum
    _ ≤ ∑' k : ℕ, ((Real.sqrt x * S₀) * ((1 : ℝ) / 2) ^ k +
          (Real.sqrt x * CN * 2) *
            ((Real.log p + (k + 1) * Real.log 2) * ((1 : ℝ) / 2) ^ k)) :=
        Summable.tsum_le_tsum hle hblock_summable hg_summable
    _ = Real.sqrt x * (2 * S₀ + 4 * CN * Real.log p + 8 * CN * Real.log 2) := hgsum
    _ ≤ (4 * CN + (2 * S₀ + 8 * CN * Real.log 2) / Real.log p) *
          Real.sqrt x * Real.log p := by
        have hC : (4 * CN + (2 * S₀ + 8 * CN * Real.log 2) / Real.log p) *
              Real.sqrt x * Real.log p
            = Real.sqrt x * (2 * S₀ + 4 * CN * Real.log p + 8 * CN * Real.log 2) := by
          field_simp
          ring
        rw [hC]
