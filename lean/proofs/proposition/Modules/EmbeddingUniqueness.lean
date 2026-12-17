import LayoutOutside

namespace Stacked

open Set

theorem exists_layout (k : ℕ) (h : (stage k).Trace) (p : Fin (k+4) → Pt45)
    (hp : Strict45 (graphOf k h) p) : ∃ O, HullLayout p ((stage k).faces h) O := by
  induction k with
  | zero => exact layout_initial h hp
  | succ k ih =>
    obtain ⟨O, L⟩ := ih h.1 (p ∘ past k) (restrict_graphOf hp)
    rcases insertion_face_of_position hp L with ⟨he, hq⟩ | ⟨hne, hq⟩
    · exact layout_step_outside hp L he hq
    · exact ⟨O, layout_step_inside hp L hne hq⟩

theorem selected_face_unique {k : ℕ} {h g : (stage (k+1)).Trace}
    (he : h.1 = g.1) {p : Fin (k+1+4) → Pt45}
    (hp : Strict45 (graphOf (k+1) h) p) (hg : Strict45 (graphOf (k+1) g) p) :
    (h.2 : Finset ℕ) = g.2 := by
  obtain ⟨O, L⟩ := exists_layout k h.1 (p ∘ past k) (restrict_graphOf hp)
  have Lg : HullLayout (p ∘ past k) ((stage k).faces g.1) O := he ▸ L
  have hT := h.2.property
  have hU : (g.2 : Finset ℕ) ∈ (stage k).faces h.1 := he.symm ▸ g.2.property
  rcases insertion_face_of_position hp L with ⟨hTo, hqo⟩ | ⟨hTo, hqt⟩ <;>
    rcases insertion_face_of_position hg Lg with ⟨hUo, hqo'⟩ | ⟨hUo, hqu⟩
  · exact hTo.trans hUo.symm
  · have hcontain := L.contained g.2 hU
    rw [faceHull_past k p (bounded k h.1 _ hU).2, faceHull_past k p (bounded k h.1 _ L.outer).2] at hcontain
    exact False.elim (hqo (hcontain (interior_subset hqu)))
  · have hcontain := L.contained h.2 hT
    rw [faceHull_past k p (bounded k h.1 _ hT).2, faceHull_past k p (bounded k h.1 _ L.outer).2] at hcontain
    exact False.elim (hqo' (hcontain (interior_subset hqt)))
  · by_contra hne
    have hsep := L.separated h.2 g.2 hT hU hTo hUo hne (p (last k))
    rw [faceHull_past k p (bounded k h.1 _ hU).2, faceHull_past k p (bounded k h.1 _ hT).2] at hsep
    exact hsep (interior_subset hqu) hqt

theorem graph_embedding_unique (k : ℕ) (h g : (stage k).Trace) (p : Fin (k+4) → Pt45)
    (hp : Strict45 (graphOf k h) p) (hg : Strict45 (graphOf k g) p) :
    graphOf k h = graphOf k g := by
  induction k with
  | zero => rw [initial_complete h, initial_complete g]
  | succ k ih =>
    have he : h.1 = g.1 := graphOf_injective k
      (ih h.1 g.1 (p ∘ past k) (restrict_graphOf hp) (restrict_graphOf hg))
    have hf := selected_face_unique he hp hg
    have hg' : h = g := by
      cases h with
      | mk h T =>
        cases g with
        | mk g U =>
          change h = g at he
          subst g
          have hTU : T = U := Subtype.ext hf
          subst U
          rfl
    rw [hg']

end Stacked
