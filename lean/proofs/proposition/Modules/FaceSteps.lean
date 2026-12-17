import Counting

namespace Stacked

open Finset

abbrev Faces := Finset (Finset ℕ)

def initial : Faces := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

def children (k : ℕ) (triangle : Finset ℕ) : Faces :=
  (triangle.powersetCard 2).image (insert k)

def subdivide (k : ℕ) (F : Faces) (triangle : Finset ℕ) : Faces :=
  (F.erase triangle) ∪ children k triangle

def Bounded (k : ℕ) (F : Faces) : Prop :=
  ∀ T ∈ F, T.card = 3 ∧ ∀ v ∈ T, v < k

lemma initial_bounded : Bounded 4 initial := by
  intro T hT
  simp only [initial, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> decide

lemma initial_card : initial.card = 4 := by decide

private lemma new_mem {k : ℕ} {T C : Finset ℕ} (h : C ∈ children k T) : k ∈ C := by
  obtain ⟨X, _, rfl⟩ := mem_image.mp h
  exact mem_insert_self _ _

lemma child_shape {k : ℕ} {T C : Finset ℕ} (h : C ∈ children k T) :
    ∃ X ⊆ T, X.card = 2 ∧ C = insert k X := by
  obtain ⟨X, hX, e⟩ := mem_image.mp h
  exact ⟨X, (mem_powersetCard.mp hX).1, (mem_powersetCard.mp hX).2, e.symm⟩

private lemma erased_insertion {k : ℕ} {T X : Finset ℕ}
    (h : k ∉ T) (hXT : X ⊆ T) : (insert k X).erase k = X := by
  simp [hXT.mt h]

lemma children_card {k : ℕ} {T : Finset ℕ} (h : k ∉ T) (hT : T.card = 3) :
    (children k T).card = 3 := by
  rw [children, card_image_of_injOn, card_powersetCard, hT]
  · decide
  · intro X hX Y hY e
    have hXT := (mem_powersetCard.mp hX).1
    have hYT := (mem_powersetCard.mp hY).1
    simpa only [erased_insertion h hXT, erased_insertion h hYT] using congrArg (fun C : Finset ℕ => C.erase k) e

lemma subdivide_bounded {k : ℕ} {F : Faces} {T : Finset ℕ}
    (hF : Bounded k F) (hT : T ∈ F) : Bounded (k+1) (subdivide k F T) := by
  intro C hC
  obtain hc | hc := mem_union.mp hC
  · obtain ⟨hcard, hv⟩ := hF C (mem_erase.mp hc).2
    exact ⟨hcard, fun v h => Nat.lt_succ_of_lt (hv v h)⟩
  · obtain ⟨X, hXT, hX, rfl⟩ := child_shape hc
    have hTk : k ∉ T := fun h => lt_irrefl _ ((hF _ hT).2 _ h)
    refine ⟨by rw [card_insert_of_notMem (hXT.mt hTk), hX], ?_⟩
    intro v hv
    obtain rfl | hx := mem_insert.mp hv
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt ((hF _ hT).2 _ (hXT hx))

lemma subdivide_card {k : ℕ} {F : Faces} {T : Finset ℕ}
    (hF : Bounded k F) (hT : T ∈ F) : (subdivide k F T).card = F.card + 2 := by
  have hDis : Disjoint (F.erase T) (children k T) := by
    refine disjoint_left.mpr (fun C hC hCh => ?_)
    exact lt_irrefl _ ((hF C (mem_erase.mp hC).2).2 k (new_mem hCh))
  have hTk : k ∉ T := fun h => lt_irrefl _ ((hF _ hT).2 _ h)
  have hp : 0 < F.card := card_pos.mpr ⟨T, hT⟩
  unfold subdivide
  rw [card_union_of_disjoint hDis, card_erase_of_mem hT, children_card hTk (hF _ hT).1]
  omega

def Shadow (F : Faces) (i j : ℕ) : Prop := ∃ T ∈ F, i ∈ T ∧ j ∈ T

lemma shadow_old {k i j : ℕ} {F : Faces} {T : Finset ℕ}
    (hT : T ∈ F) (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    Shadow (subdivide k F T) i j ↔ Shadow F i j := by
  constructor
  · rintro ⟨C, hC, hCi, hCj⟩
    rcases mem_union.mp hC with hc | hc
    · exact ⟨C, (mem_erase.mp hc).2, hCi, hCj⟩
    · obtain ⟨X, ht, _, rfl⟩ := child_shape hc
      exact ⟨T, hT, ht ((mem_insert.mp hCi).resolve_left hi.ne),
        ht ((mem_insert.mp hCj).resolve_left hj.ne)⟩
  · rintro ⟨C, hC, hCi, hCj⟩
    by_cases hCT : C = T
    · subst C
      have hp : ({i,j} : Finset ℕ) ∈ T.powersetCard 2 :=
        mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hCi, hCj], by simp [hne]⟩
      refine ⟨insert k {i,j}, mem_union_right _ (mem_image_of_mem _ hp), by simp, by simp⟩
    · exact ⟨C, mem_union_left _ (mem_erase.mpr ⟨hCT, hC⟩), hCi, hCj⟩

lemma shadow_new {k j : ℕ} {F : Faces} {T : Finset ℕ}
    (hF : Bounded k F) (hT : T ∈ F) (hj : j < k) :
    Shadow (subdivide k F T) k j ↔ j ∈ T := by
  constructor
  · rintro ⟨C, hC, hCk, hCj⟩
    rcases mem_union.mp hC with hc | hc
    · exact (lt_irrefl _ ((hF C (mem_erase.mp hc).2).2 k hCk)).elim
    · obtain ⟨X, hXT, _, rfl⟩ := child_shape hc
      exact hXT ((mem_insert.mp hCj).resolve_left hj.ne)
  · intro hjT
    have hT3 := (hF _ hT).1
    have hex : ∃ v ∈ T, v ∉ ({j} : Finset ℕ) :=
      exists_mem_notMem_of_card_lt_card (s := {j}) (t := T) (by simp [hT3])
    obtain ⟨v, hv, hne⟩ := hex
    have hne' : j ≠ v := fun e => hne (by simp [e])
    have hp : ({j,v} : Finset ℕ) ∈ T.powersetCard 2 :=
      mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hjT, hv], by simp [hne']⟩
    exact ⟨insert k {j,v}, mem_union_right _ (mem_image_of_mem _ hp), by simp, by simp⟩

end Stacked
