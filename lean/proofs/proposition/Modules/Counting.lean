import Target
import Binomial
import Mathlib.Data.Fintype.CardEmbedding

namespace Stacked

open Nat

private theorem factorial_split (n : ℕ) (hn : 4 ≤ n) :
    n.factorial = (n - 3).factorial * (n * (n - 1) * (n - 2)) := by
  have h0 : n = (n - 3) + 3 := by omega
  calc
    n.factorial = ((n - 3) + 3).factorial := congrArg Nat.factorial h0
    _ = (n - 3).factorial * (((n - 3) + 3) * (((n - 3) + 2)) * ((n - 3) + 1)) := by
      simp only [Nat.factorial_succ]
      ring
    _ = _ := by
      rw [show (n - 3) + 3 = n by omega, show (n - 3) + 2 = n - 1 by omega,
        show (n - 3) + 1 = n - 2 by omega]

private theorem choose_lower (n m : ℕ) (hn : 4 ≤ n)
    (hm : 2^(n-4) * (n-3).factorial ≤ m.descFactorial n) :
    (2 : ℝ)^n ≤ 16 * (n : ℝ)^3 * m.choose n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, factorial_split n hn] at hm
  have hc : 2^(n-4) ≤ n * (n-1) * (n-2) * m.choose n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-3))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
  have hn' : (2 : ℕ)^n ≤ 16 * n^3 * m.choose n := calc
    _ = 16 * 2^(n-4) := by
      rw [← show (2 : ℕ)^4 = 16 by decide, ← pow_add, show 4 + (n-4) = n by omega]
    _ ≤ 16 * (n * (n-1) * (n-2) * m.choose n) := Nat.mul_le_mul_left 16 hc
    _ ≤ _ := by
      have hb : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
        rw [pow_succ, pow_succ, pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 16
        (Nat.mul_le_mul_right (m.choose n) hb)
  exact_mod_cast hn'

theorem asymptotic_from_injections
    (H : ∀ n : ℕ, 4 ≤ n → ∀ P : Finset Pt45,
      (∀ G : SimpleGraph (Fin n), stacked45 G →
        ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P) →
      n ≤ P.card ∧ 2^(n-4) * (n-3).factorial ≤ P.card.descFactorial n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset Pt45,
      (∀ G : SimpleGraph (Fin n), stacked45 G →
        ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P) →
      (1293 / 1000 : ℝ) * n ≤ P.card := by
  obtain ⟨N, hN⟩ := asymptotic_from_choose
  refine ⟨max N 4, fun n hn P hP => ?_⟩
  have h₄ : 4 ≤ n := (le_max_right N 4).trans hn
  obtain ⟨hnP, hcount⟩ := H n h₄ P hP
  exact hN n P.card ((le_max_left N 4).trans hn) hnP (choose_lower n P.card h₄ hcount)

end Stacked
