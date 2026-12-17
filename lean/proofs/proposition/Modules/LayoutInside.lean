import LayoutBase

namespace Stacked

open Set Finset

theorem old_face_clique {k : ℕ} {h : (stage (k+1)).Trace}
    {T : Finset ℕ} (hT : T ∈ (stage k).faces h.1)
    {u v : Fin (k+1+4)} (hu : u.val ∈ T) (hv : v.val ∈ T) (huv : u ≠ v) :
    (graphOf (k+1) h).Adj u v := by
  let a : Fin (k+4) := ⟨u.val, (bounded k h.1 T hT).2 _ hu⟩
  let b : Fin (k+4) := ⟨v.val, (bounded k h.1 T hT).2 _ hv⟩
  exact (graphOf_past k h a b).mpr (faceClique hT hu hv (fun e => huv (congrArg (past k) e)))

theorem face_step_mem {k : ℕ} {h : (stage (k+1)).Trace} {U : Finset ℕ} :
    U ∈ (stage (k+1)).faces h ↔
      (U ∈ (stage k).faces h.1 ∧ U ≠ (h.2 : Finset ℕ)) ∨ U ∈ children (k+4) h.2 := by
  change U ∈ subdivide (k+4) ((stage k).faces h.1) h.2 ↔ _
  rw [subdivide, Finset.mem_union, Finset.mem_erase, and_comm]

theorem children_contain_apex {a : ℕ} {T U : Finset ℕ} (hU : U ∈ children a T) : a ∈ U := by
  obtain ⟨X, _, _, rfl⟩ := child_shape hU
  exact Finset.mem_insert_self _ _

theorem layout_step_inside {k : ℕ} {h : (stage (k+1)).Trace}
    {p : Fin (k+1+4) → Pt45} (hp : Strict45 (graphOf (k+1) h) p)
    {O : Finset ℕ} (L : HullLayout (p ∘ past k) ((stage k).faces h.1) O)
    (hTO : (h.2 : Finset ℕ) ≠ O) (hqi : p (last k) ∈ interior (faceHull p h.2)) :
    HullLayout p ((stage (k+1)).faces h) O := by
  let T : Finset ℕ := h.2
  have hT : T ∈ (stage k).faces h.1 := h.2.property
  have hprev {U : Finset ℕ} (hU : U ∈ (stage k).faces h.1) :
      faceHull (p ∘ past k) U = faceHull p U :=
    faceHull_past k p (bounded k h.1 U hU).2
  have hs (z : Pt45) := child_hull_cover (bounded k h.1 T hT).1
    (fun v hv => Nat.lt_succ_of_lt ((bounded k h.1 T hT).2 v hv)) hp (old_face_clique hT) hqi z
  have hchild {U : Finset ℕ} (hU : U ∈ children (k+4) T) :
      faceHull p U ⊆ faceHull p T := fun _ hz => (hs _).1.mpr ⟨U, hU, hz⟩
  have hcontained {U : Finset ℕ} (hU : U ∈ (stage k).faces h.1) :
      faceHull p U ⊆ faceHull p O := by
    rw [← hprev hU, ← hprev L.outer]
    exact L.contained U hU
  have hsep {U V : Finset ℕ} (hU : U ∈ (stage k).faces h.1) (hV : V ∈ (stage k).faces h.1)
      (hUO : U ≠ O) (hVO : V ≠ O) (hUV : U ≠ V) (z : Pt45) :
      z ∈ faceHull p V → z ∉ interior (faceHull p U) := by
    rw [← hprev hU, ← hprev hV]
    exact L.separated U V hU hV hUO hVO hUV z
  refine ⟨face_step_mem.mpr (Or.inl ⟨L.outer, hTO.symm⟩), ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases vertex_cases k u with rfl | ⟨i, rfl⟩
    · exact hcontained hT (interior_subset hqi)
    · exact hprev L.outer ▸ L.vertices i
  · intro U hU z hz
    rcases face_step_mem.mp hU with ⟨hU, _⟩ | hU
    · exact hcontained hU hz
    · exact hcontained hT (hchild hU hz)
  · intro z hz
    obtain ⟨U, hU, hUO, hzU⟩ := L.cover z ((hprev L.outer).symm ▸ hz)
    have hh : z ∈ faceHull p U := hprev hU ▸ hzU
    by_cases he : U = T
    · subst U
      obtain ⟨V, hV, hv⟩ := (hs z).1.mp hh
      have hVO : V ≠ O := by
        intro he
        have hm : k+4 ∈ O := he ▸ children_contain_apex hV
        exact Nat.lt_irrefl (k+4) ((bounded k h.1 O L.outer).2 _ hm)
      exact ⟨V, face_step_mem.mpr (Or.inr hV), hVO, hv⟩
    · exact ⟨U, face_step_mem.mpr (Or.inl ⟨hU, he⟩), hUO, hh⟩
  · intro U V hU hV hUO hVO hUV z hz hi
    rcases face_step_mem.mp hU with ⟨hU, hUT⟩ | hU <;>
      rcases face_step_mem.mp hV with ⟨hV, hVT⟩ | hV
    · exact hsep hU hV hUO hVO hUV z hz hi
    · exact hsep hU hT hUO hTO hUT z (hchild hV hz) hi
    · exact hsep hT hV hTO hVO hVT.symm z hz (interior_mono (hchild hU) hi)
    · exact (hs z).2 U V hU hV hUV (interior_subset hi) hz hi
  · intro U hU hUO u hi
    rcases face_step_mem.mp hU with ⟨hUold, hUT⟩ | hUchild
    · rcases vertex_cases k u with rfl | ⟨i, rfl⟩
      · exact hsep hT hUold hTO hUO hUT.symm _ (interior_subset hi) hqi
      · exact L.empty_inner U hUold hUO i ((hprev hUold).symm ▸ hi)
    · rcases vertex_cases k u with rfl | ⟨i, rfl⟩
      · have hm : (last k).val ∈ U := children_contain_apex hUchild
        have hb := (faceHull_graph_frontier_iff (x := last k) hp hU).mpr hm
        rw [(faceHull_closed p U).frontier_eq] at hb
        exact hb.2 hi
      · exact L.empty_inner T hT hTO i ((hprev hT).symm ▸ interior_mono (hchild hUchild) hi)

end Stacked
