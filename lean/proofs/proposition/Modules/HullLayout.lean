import FaceSplit

namespace Stacked

open Set Finset

structure HullLayout {n : ℕ} (p : Fin n → Pt45) (F : Faces) (O : Finset ℕ) : Prop where
  outer : O ∈ F
  vertices : ∀ x, p x ∈ faceHull p O
  contained : ∀ T ∈ F, faceHull p T ⊆ faceHull p O
  cover : ∀ z ∈ faceHull p O, ∃ T ∈ F, T ≠ O ∧ z ∈ faceHull p T
  separated : ∀ T U, T ∈ F → U ∈ F → T ≠ O → U ≠ O → T ≠ U →
    ∀ z, z ∈ faceHull p U → z ∉ interior (faceHull p T)
  empty_inner : ∀ T ∈ F, T ≠ O → ∀ x, p x ∉ interior (faceHull p T)

theorem eq_of_only_neighbors_in_face {k : ℕ} {h : (stage (k+1)).Trace} {T : Finset ℕ}
    (hT : T ∈ (stage k).faces h.1)
    (hneighbors : ∀ i : Fin (k+4), (graphOf (k+1) h).Adj (last k) (past k i) → i.val ∈ T) :
    (h.2 : Finset ℕ) = T := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    let j : Fin (k+4) := ⟨v, (bounded k h.1 _ h.2.property).2 v hv⟩
    exact hneighbors j ((graphOf_spoke k h j).mpr hv)
  · rw [(bounded k h.1 T hT).1, (bounded k h.1 _ h.2.property).1]

theorem insertion_face_of_position {k : ℕ} {h : (stage (k+1)).Trace}
    {p : Fin (k+1+4) → Pt45} (hp : Strict45 (graphOf (k+1) h) p)
    {O : Finset ℕ} (L : HullLayout (p ∘ past k) ((stage k).faces h.1) O) :
    ((h.2 : Finset ℕ) = O ∧ p (last k) ∉ faceHull p O) ∨
      ((h.2 : Finset ℕ) ≠ O ∧ p (last k) ∈ interior (faceHull p h.2)) := by
  have hclique {T : Finset ℕ} (hT : T ∈ (stage k).faces h.1)
      {u v : Fin (k+1+4)} (hu : u.val ∈ T) (hv : v.val ∈ T) (huv : u ≠ v) :
      (graphOf (k+1) h).Adj u v := by
    have hu' := (bounded k h.1 T hT).2 _ hu
    have hv' := (bounded k h.1 T hT).2 _ hv
    let a : Fin (k+4) := ⟨u.val, hu'⟩
    let b : Fin (k+4) := ⟨v.val, hv'⟩
    exact (graphOf_past k h a b).mpr (faceClique hT hu hv (fun e => huv (congrArg (past k) e)))
  have hboundary {T : Finset ℕ} (hT : T ∈ (stage k).faces h.1) :
      p (last k) ∉ frontier (faceHull p T) := by
    have hb := bounded k h.1 T hT
    intro hh
    have ht := (faceHull_frontier_iff hp hb.1 (fun v hv => Nat.lt_succ_of_lt (hb.2 v hv))
      (hclique hT)).mp hh
    exact (Nat.lt_irrefl (k+4)) (hb.2 _ ht)
  have hprev {T : Finset ℕ} (hT : T ∈ (stage k).faces h.1) :
      faceHull (p ∘ past k) T = faceHull p T :=
    faceHull_past k p (bounded k h.1 T hT).2
  by_cases hq : p (last k) ∈ faceHull p O
  · obtain ⟨T, hT, hTO, hqT⟩ := L.cover _ ((hprev L.outer).symm ▸ hq)
    rw [hprev hT] at hqT
    have hqi : p (last k) ∈ interior (faceHull p T) := by
      by_contra hn
      apply hboundary hT
      rw [(faceHull_closed p T).frontier_eq]
      exact ⟨hqT, hn⟩
    have he := eq_of_only_neighbors_in_face hT (h := h) (fun i hi => by
      by_contra hn
      have hb := bounded k h.1 T hT
      have hh := faceHull_adj_inside hp hb.1
        (fun v hv => Nat.lt_succ_of_lt (hb.2 v hv)) (hclique hT) hi
        (fun hh => (Nat.lt_irrefl (k+4)) (hb.2 _ hh)) hn hqi
      rw [← hprev hT] at hh
      exact L.empty_inner T hT hTO i hh)
    exact Or.inr ⟨he.trans_ne hTO, he.symm ▸ hqi⟩
  · refine Or.inl ⟨eq_of_only_neighbors_in_face L.outer (h := h) (fun i hi => ?_), hq⟩
    by_contra hn
    have hb := bounded k h.1 O L.outer
    have hpi : p (past k i) ∈ interior (faceHull p O) := by
      by_contra hh
      apply hn
      apply (faceHull_frontier_iff (x := past k i) hp hb.1
        (fun v hv => Nat.lt_succ_of_lt (hb.2 v hv)) (hclique L.outer)).mp
      rw [(faceHull_closed p O).frontier_eq]
      exact ⟨hprev L.outer ▸ L.vertices i, hh⟩
    have hh := faceHull_adj_inside hp hb.1
      (fun v hv => Nat.lt_succ_of_lt (hb.2 v hv)) (hclique L.outer) hi.symm hn
      (fun hh => (Nat.lt_irrefl (k+4)) (hb.2 _ hh)) hpi
    exact hq (interior_subset hh)

end Stacked
