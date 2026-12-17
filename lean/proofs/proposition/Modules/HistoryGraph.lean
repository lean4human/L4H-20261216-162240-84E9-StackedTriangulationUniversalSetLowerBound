import Histories

namespace Stacked

open Finset

private lemma pair_subset_shape {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {X : Finset ℕ} :
    X ∈ ({a,b,c} : Finset ℕ).powersetCard 2 ↔
      X = {a,b} ∨ X = {a,c} ∨ X = {b,c} := by
  rw [mem_powersetCard]
  constructor
  · rintro ⟨hX, hc⟩
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hc
    have hu := hX (mem_insert_self u ({v} : Finset ℕ))
    have hv := hX (mem_insert_of_mem (mem_singleton_self v))
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with h | h | h <;> subst v
    all_goals first | exact (huv rfl).elim | simp [Finset.pair_comm]
  · rintro (rfl | rfl | rfl) <;> simp [insert_subset_iff, hab, hac, hbc]

private lemma children_eq {k a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    children k {a,b,c} = {{a,b,k}, {a,c,k}, {b,c,k}} := by
  ext C
  simp only [children, mem_image, pair_subset_shape hab hac hbc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rcases hX with rfl | rfl | rfl
    · exact Or.inl (by ext z; simp only [mem_insert, mem_singleton]; tauto)
    · exact Or.inr (Or.inl (by ext z; simp only [mem_insert, mem_singleton]; tauto))
    · exact Or.inr (Or.inr (by ext z; simp only [mem_insert, mem_singleton]; tauto))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{a,b}, Or.inl rfl, by ext z; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨{a,c}, Or.inr (Or.inl rfl), by ext z; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨{b,c}, Or.inr (Or.inr rfl), by ext z; simp only [mem_insert, mem_singleton]; tauto⟩

def graphOf (k : ℕ) (h : (stage k).Trace) : SimpleGraph (Fin (k+4)) where
  Adj i j := i ≠ j ∧ Shadow ((stage k).faces h) i.val j.val
  symm := ⟨fun _ _ ⟨he, T, hT, hl, hr⟩ => ⟨he.symm, T, hT, hr, hl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graphOf_injective (k : ℕ) : Function.Injective (graphOf k) := by
  intro h g he
  apply trace_recovered k h g
  intro i j hi hj hij
  let I : Fin (k+4) := ⟨i, hi⟩
  let J : Fin (k+4) := ⟨j, hj⟩
  have hn : I ≠ J := fun e => hij (congrArg Fin.val e)
  have hc : (graphOf k h).Adj I J ↔ (graphOf k g).Adj I J := by rw [he]
  change (I ≠ J ∧ Shadow ((stage k).faces h) i j) ↔
    (I ≠ J ∧ Shadow ((stage k).faces g) i j) at hc
  exact ⟨fun he => (hc.mp ⟨hn, he⟩).2, fun he => (hc.mpr ⟨hn, he⟩).2⟩

def history (k : ℕ) (h : (stage k).Trace) (j : ℕ) : Set (Finset ℕ) :=
  match k with
  | 0 => ↑initial
  | m+1 => if j = m+5 then ↑((stage (m+1)).faces h) else history m h.1 j

theorem history_last (k : ℕ) (h : (stage k).Trace) :
    history k h (k+4) = ↑((stage k).faces h) := by
  cases k with
  | zero => rfl
  | succ k => simp [history, Nat.add_assoc, Nat.add_comm 1 4]

private theorem history_first (k : ℕ) (h : (stage k).Trace) :
    history k h 4 = (↑initial : Set (Finset ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : (4 : ℕ) ≠ k + 5 := by omega
    simp only [history, hne, ite_false]
    exact ih h.1

private theorem history_step (k : ℕ) (h : (stage k).Trace) (j : ℕ) (h₄ : 4 ≤ j)
    (hj : j < k+4) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < j ∧ {a,b,c} ∈ history k h j ∧
      history k h (j+1) = (history k h j \ {{a,b,c}}) ∪ {{a,b,j},{a,c,j},{b,c,j}} := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hlast : j = k + 4
    · subst j
      have htc := (bounded k h.1 h.2 h.2.property).1
      obtain ⟨a,b,c, hab, hac, hbc, ht⟩ := card_eq_three.mp htc
      have sorted : ∃ u v w : ℕ, u < v ∧ v < w ∧ (h.2 : Finset ℕ) = {u,v,w} := by
        rcases lt_or_gt_of_ne hab with hab' | hab' <;>
          rcases lt_or_gt_of_ne hac with hac' | hac' <;>
          rcases lt_or_gt_of_ne hbc with hbc' | hbc' <;>
          first
          | omega
          | refine ⟨a,b,c, by omega, by omega, ?_⟩
          | refine ⟨a,c,b, by omega, by omega, ?_⟩
          | refine ⟨b,a,c, by omega, by omega, ?_⟩
          | refine ⟨b,c,a, by omega, by omega, ?_⟩
          | refine ⟨c,a,b, by omega, by omega, ?_⟩
          | refine ⟨c,b,a, by omega, by omega, ?_⟩
        all_goals
          rw [ht]
          all_goals
            ext x
            simp only [mem_insert, mem_singleton]
            all_goals tauto
      obtain ⟨u,v,w,huv,hvw,he⟩ := sorted
      have hwk := (bounded k h.1 h.2 h.2.property).2 w (by simp [he])
      have hprev : history (k+1) h (k+4) = ↑((stage k).faces h.1) := by
        have hne : (k+4 : ℕ) ≠ k+5 := by omega
        simp only [history, hne, ite_false, history_last]
      refine ⟨u,v,w,huv,hvw,hwk, ?_, ?_⟩
      · rw [hprev, ← he]
        exact h.2.property
      · rw [show k+4+1 = (k+1)+4 by omega, history_last, hprev]
        change (↑(subdivide (k+4) ((stage k).faces h.1) h.2) : Set (Finset ℕ)) = _
        simp only [subdivide, he, children_eq huv.ne (huv.trans hvw).ne hvw.ne,
          coe_union, coe_erase, coe_insert, coe_singleton]
    · have hj' : j < k+4 := by omega
      have hne₀ : j ≠ k+5 := by omega
      have hne₁ : j+1 ≠ k+5 := by omega
      simpa only [history, hne₀, hne₁, ite_false] using ih h.1 hj'

theorem graphOf_stacked (k : ℕ) (h : (stage k).Trace) : stacked45 (graphOf k h) := by
  refine ⟨by omega, history k h, Equiv.refl _, ?_, ?_, ?_⟩
  · simpa [initial] using history_first k h
  · intro j h₄ hj
    exact history_step k h j h₄ hj
  · intro i j
    rw [history_last]
    rfl

end Stacked
