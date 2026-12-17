import OuterChange

namespace Stacked

open Set Finset

theorem layout_step_outside {k : ℕ} {h : (stage (k+1)).Trace}
    {p : Fin (k+1+4) → Pt45} (hp : Strict45 (graphOf (k+1) h) p)
    {O : Finset ℕ} (L : HullLayout (p ∘ past k) ((stage k).faces h.1) O)
    (he : (h.2 : Finset ℕ) = O) (hq : p (last k) ∉ faceHull p O) :
    ∃ O', HullLayout p ((stage (k+1)).faces h) O' := by
  have hq' : p (last k) ∉ faceHull p h.2 := by rwa [he]
  obtain ⟨y, hy, hyi⟩ := exterior_tetrahedron hp hq'
  rw [he] at hy hyi
  let O' := (insert (k+4) O).erase y.val
  have hib : p y ∈ interior (faceHull p O') := hyi
  have hOb := bounded k h.1 O L.outer
  have hnew : k+4 ∉ O := fun hv => (Nat.lt_irrefl _) (hOb.2 _ hv)
  obtain ⟨hO'child, hOchild, hchild⟩ := exterior_children hOb.1 hnew hy
  have hO' : O' ∈ (stage (k+1)).faces h := by
    apply face_step_mem.mpr
    exact Or.inr (he.symm ▸ hO'child)
  have hO'new : k+4 ∈ O' := children_contain_apex hO'child
  have hs (z : Pt45) := child_hull_cover (bounded (k+1) h O' hO').1
    (bounded (k+1) h O' hO').2 hp (faceClique hO') hib z
  have hprev {U : Finset ℕ} (hU : U ∈ (stage k).faces h.1) :
      faceHull (p ∘ past k) U = faceHull p U :=
    faceHull_past k p (bounded k h.1 U hU).2
  have hinO {U : Finset ℕ} (hU : U ∈ (stage k).faces h.1) :
      faceHull p U ⊆ faceHull p O := by
    rw [← hprev hU, ← hprev L.outer]
    exact L.contained U hU
  have hinO' {U : Finset ℕ} (hU : U ∈ children y.val O') :
      faceHull p U ⊆ faceHull p O' := fun z hz => (hs z).1.mpr ⟨U, hU, hz⟩
  have hform {U : Finset ℕ} (hU : U ∈ (stage (k+1)).faces h) (hUO' : U ≠ O') :
      (U ∈ (stage k).faces h.1 ∧ U ≠ O) ∨ (U ∈ children y.val O' ∧ U ≠ O) := by
    rcases face_step_mem.mp hU with ⟨hU0, hU0'⟩ | hUchild
    · exact Or.inl ⟨hU0, by rwa [he] at hU0'⟩
    · exact Or.inr (((hchild U).mp (he ▸ hUchild)).resolve_left hUO')
  have hchildSep {U V : Finset ℕ}
      (hU : U ∈ children y.val O') (hV : V ∈ children y.val O') (hUV : U ≠ V) (z : Pt45)
      (hVZ : z ∈ faceHull p V) : z ∉ interior (faceHull p U) :=
    fun hi => (hs z).2 U V hU hV hUV (interior_subset hi) hVZ hi
  refine ⟨O', hO', ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases vertex_cases k u with rfl | ⟨i, rfl⟩
    · exact faceHull_vertex hO'new
    · exact hinO' hOchild (hprev L.outer ▸ L.vertices i)
  · intro U hU
    by_cases hu : U = O'
    · subst U
      exact Subset.rfl
    · rcases hform hU hu with ⟨hU0, _⟩ | ⟨hU1, _⟩
      · exact (hinO hU0).trans (hinO' hOchild)
      · exact hinO' hU1
  · intro z hz
    obtain ⟨U, hU, hzu⟩ := (hs z).1.mp hz
    by_cases hu : U = O
    · subst U
      obtain ⟨V, hV, hVO, hzV⟩ := L.cover z ((hprev L.outer).symm ▸ hzu)
      have hVO' : V ≠ O' := by
        intro eq
        have hm : k+4 ∈ V := eq.symm ▸ hO'new
        exact Nat.lt_irrefl _ ((bounded k h.1 V hV).2 _ hm)
      exact ⟨V, face_step_mem.mpr (Or.inl ⟨hV, he.symm ▸ hVO⟩), hVO', hprev hV ▸ hzV⟩
    · have hUold : U ∈ children (k+4) O := (hchild U).mpr (Or.inr ⟨hU, hu⟩)
      have hyO' : y.val ∉ O' := Finset.notMem_erase _ _
      exact ⟨U, face_step_mem.mpr (Or.inr (he.symm ▸ hUold)), children_not_outer hyO' hU, hzu⟩
  · intro U V hU hV hUO' hVO' hUV z hz hi
    rcases hform hU hUO' with ⟨hU0, hUO⟩ | ⟨hU1, hUO⟩ <;>
      rcases hform hV hVO' with ⟨hV0, hVO⟩ | ⟨hV1, hVO⟩
    · exact L.separated U V hU0 hV0 hUO hVO hUV z
        ((hprev hV0).symm ▸ hz) ((hprev hU0).symm ▸ hi)
    · exact hchildSep hOchild hV1 hVO.symm z hz (interior_mono (hinO hU0) hi)
    · exact hchildSep hU1 hOchild hUO z (hinO hV0 hz) hi
    · exact hchildSep hU1 hV1 hUV z hz hi
  · intro U hU hUO' u hi
    rcases hform hU hUO' with ⟨hU0, hUO⟩ | ⟨hU1, hUO⟩
    · rcases vertex_cases k u with rfl | ⟨i, rfl⟩
      · exact hq (hinO hU0 (interior_subset hi))
      · exact L.empty_inner U hU0 hUO i ((hprev hU0).symm ▸ hi)
    · rcases vertex_cases k u with rfl | ⟨i, rfl⟩
      · have hm := (faceHull_graph_frontier_iff (x := last k) hp hO').mpr hO'new
        rw [(faceHull_closed p O').frontier_eq] at hm
        exact hm.2 (interior_mono (hinO' hU1) hi)
      · exact hchildSep hU1 hOchild hUO _ (hprev L.outer ▸ L.vertices i) hi

end Stacked
