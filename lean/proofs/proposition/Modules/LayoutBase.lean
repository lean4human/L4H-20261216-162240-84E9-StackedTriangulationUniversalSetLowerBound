import Tetrahedron

namespace Stacked

open Set Finset

theorem initial_as_faces : initial = ({0, 1, 2, 3} : Finset ℕ).powersetCard 3 := by decide

theorem initial_complete (h : (stage 0).Trace) : graphOf 0 h = ⊤ := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [graphOf, stage, initial, Shadow, SimpleGraph.top_adj]

theorem layout_initial (h : (stage 0).Trace) {p : Fin (0+4) → Pt45}
    (hp : Strict45 (graphOf 0 h) p) : ∃ O, HullLayout p ((stage 0).faces h) O := by
  let S : Finset ℕ := {0,1,2,3}
  have hS : S.card = 4 := by decide
  have hb : ∀ v ∈ S, v < 4 := by decide
  have hclique {u v : Fin 4} (_ : u.val ∈ S) (_ : v.val ∈ S) (hne : u ≠ v) :
      (graphOf 0 h).Adj u v := by simpa [initial_complete h] using hne
  obtain ⟨x, hx, hi⟩ := four_corners_outer hp hS hb hclique
  let O := S.erase x.val
  have hc : O.card = 3 := by rw [Finset.card_erase_of_mem hx, hS]
  have hxe : x.val ∉ O := Finset.notMem_erase _ _
  have hf : (stage 0).faces h = insert O (children x.val O) :=
    initial_as_faces.trans (tetra_faces_eq hS hx rfl)
  have hsub : O ⊆ S := Finset.erase_subset _ _
  have hv (y : Fin 4) : y.val = x.val ∨ y.val ∈ O := by
    have hy : y.val ∈ S := by fin_cases y <;> decide
    by_cases he : y.val = x.val
    · exact Or.inl he
    · exact Or.inr (Finset.mem_erase.mpr ⟨he, hy⟩)
  have hs := child_hull_cover hc (fun v hv => hb v (hsub hv)) hp
    (fun hu hv hne => hclique (hsub hu) (hsub hv) hne) hi
  refine ⟨O, ?_⟩
  rw [hf]
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rcases hv y with he | hy
    · have h : y = x := Fin.ext he
      exact h.symm ▸ interior_subset hi
    · exact faceHull_vertex hy
  · intro U hU z hz
    rcases Finset.mem_insert.mp hU with rfl | hh
    · exact hz
    · exact (hs z).1.mpr ⟨U, hh, hz⟩
  · intro z hz
    obtain ⟨U, hU, h⟩ := (hs z).1.mp hz
    exact ⟨U, Finset.mem_insert_of_mem hU, children_not_outer hxe hU, h⟩
  · intro T U hT hU hTO hUO hTU z hz hiT
    exact (hs z).2 T U ((Finset.mem_insert.mp hT).resolve_left hTO)
      ((Finset.mem_insert.mp hU).resolve_left hUO) hTU (interior_subset hiT) hz hiT
  · intro T hT hTO y hiy
    have ht := (Finset.mem_insert.mp hT).resolve_left hTO
    obtain ⟨U, hU, hUy⟩ := vertex_on_child hc (hv y)
    have hy : p y ∈ faceHull p U := faceHull_vertex hUy
    by_cases he : T = U
    · subst U
      have hT0 : T ∈ (stage 0).faces h := hf.symm ▸ hT
      have hb := (faceHull_graph_frontier_iff hp hT0).mpr hUy
      rw [(faceHull_closed p T).frontier_eq] at hb
      exact hb.2 hiy
    · exact (hs _).2 T U ht hU he (interior_subset hiy) hy hiy

end Stacked
