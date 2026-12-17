import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace Stacked

open Filter Finset
open scoped Topology

private noncomputable def x : ℝ := 1000 / 293
private noncomputable def rate : ℝ := (x + 1) ^ (75 / 58 : ℝ) / x

private theorem rate_pos : 0 < rate := by unfold rate x; positivity

private theorem rate_lt_two : rate < 2 := by
  have hv : (0 : ℝ) ≤ x + 1 := by unfold x; positivity
  have he : rate ^ 58 = (1293 : ℝ) ^ 75 / ((293 : ℝ) ^ 17 * (1000 : ℝ) ^ 58) := by
    unfold rate
    rw [div_pow, ← Real.rpow_natCast ((x + 1) ^ (75 / 58 : ℝ)),
      ← Real.rpow_mul hv, show (75 / 58 : ℝ) * ((58 : ℕ) : ℝ) = (75 : ℕ) by norm_num,
      Real.rpow_natCast]
    rw [show x + 1 = 1293 / 293 by unfold x; norm_num]
    unfold x
    simp only [div_pow]
    have h293 : (293 : ℝ) ^ 75 = (293 : ℝ) ^ 58 * (293 : ℝ) ^ 17 := by
      exact pow_add (293 : ℝ) 58 17
    rw [h293]
    field_simp
  have hp : (1293 : ℕ) ^ 75 < 2 ^ 58 * (293 ^ 17 * 1000 ^ 58) := by
    decide +kernel
  have hp' : (1293 : ℝ) ^ 75 < 2 ^ 58 * ((293 : ℝ) ^ 17 * (1000 : ℝ) ^ 58) := by exact_mod_cast hp
  have hh : rate ^ 58 < (2 : ℝ) ^ 58 := by
    rw [he]
    exact (div_lt_iff₀ (by positivity)).mpr hp'
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 58)) hh

private theorem upper_choose (n m : ℕ) (hn : n ≤ m)
    (hm : (m : ℝ) ≤ (1293 / 1000 : ℝ) * n) :
    (m.choose n : ℝ) ≤ rate ^ n := by
  have hx : 0 < x := by unfold x; positivity
  have ha : (m.choose n : ℝ) * x ^ n ≤ (x + 1) ^ m := by
    rw [add_pow]
    calc
      _ = x ^ n * (1 : ℝ) ^ (m - n) * m.choose n := by ring
      _ ≤ ∑ i ∈ range (m + 1), x ^ i * (1 : ℝ) ^ (m - i) * m.choose i :=
        single_le_sum
          (f := fun i => x ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
          (fun i _ => by positivity) (mem_range.mpr (by omega))
  have hb : (x + 1) ^ m ≤ ((x + 1) ^ (75 / 58 : ℝ)) ^ n := by
    rw [← Real.rpow_natCast (x + 1), ← Real.rpow_natCast ((x + 1) ^ (75 / 58 : ℝ)),
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hm.trans (by
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)))
  rw [rate, div_pow]
  exact (le_div_iff₀ (pow_pos hx n)).mpr (ha.trans hb)

theorem asymptotic_from_choose :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m →
      (2 : ℝ) ^ n ≤ (16 : ℝ) * (n : ℝ) ^ 3 * m.choose n →
      (1293 / 1000 : ℝ) * n ≤ m := by
  have hr : 0 ≤ rate / 2 := div_nonneg rate_pos.le (by norm_num)
  have hlt : rate / 2 < 1 := (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr rate_lt_two
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 3 hr hlt
  have he : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 * (rate / 2) ^ n < 1 / 16 :=
    (tendsto_order.mp ht).2 _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun n m hn hnm hcount => ?_⟩
  by_contra! hm
  have hu := upper_choose n m hnm hm.le
  have hc : (2 : ℝ) ^ n ≤ 16 * (n : ℝ) ^ 3 * rate ^ n :=
    hcount.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hden : 0 < (2 : ℝ) ^ n := by positivity
  have hd : 1 ≤ 16 * (n : ℝ) ^ 3 * (rate / 2) ^ n := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ hden).mpr (by simpa using hc)
  linarith [hN n hn]

end Stacked
