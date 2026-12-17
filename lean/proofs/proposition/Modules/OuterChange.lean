import LayoutInside

namespace Stacked

open Set Finset

theorem exterior_tetrahedron {k : ℕ} {h : (stage (k+1)).Trace}
    {p : Fin (k+1+4) → Pt45} (hp : Strict45 (graphOf (k+1) h) p)
    (hq : p (last k) ∉ faceHull p h.2) :
    ∃ y : Fin (k+1+4), y.val ∈ (h.2 : Finset ℕ) ∧
      p y ∈ interior (faceHull p ((insert (k+4) (h.2 : Finset ℕ)).erase y.val)) := by
  let T : Finset ℕ := h.2
  let S := insert (k+4) T
  have hT := bounded k h.1 T h.2.property
  have hnew : k+4 ∉ T := fun hv => (Nat.lt_irrefl _) (hT.2 _ hv)
  have hS : S.card = 4 := by rw [Finset.card_insert_of_notMem hnew, hT.1]
  have hb : ∀ v ∈ S, v < k+1+4 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · omega
    · exact Nat.lt_succ_of_lt (hT.2 _ hv)
  have hc {u v : Fin (k+1+4)} (hu : u.val ∈ S) (hv : v.val ∈ S) (hne : u ≠ v) :
      (graphOf (k+1) h).Adj u v := by
    rcases Finset.mem_insert.mp hu with hq | hu <;> rcases Finset.mem_insert.mp hv with hr | hv
    · exact False.elim (hne (Fin.ext (hq.trans hr.symm)))
    · have he : u = last k := Fin.ext hq
      subst u
      exact (graphOf_spoke k h ⟨v.val, hT.2 _ hv⟩).mpr hv
    · have he : v = last k := Fin.ext hr
      subst v
      exact ((graphOf_spoke k h ⟨u.val, hT.2 _ hu⟩).mpr hu).symm
    · exact old_face_clique h.2.property hu hv hne
  obtain ⟨y, hy, hi⟩ := four_corners_outer hp hS hb hc
  rcases Finset.mem_insert.mp hy with he | hy
  · have he' : y = last k := Fin.ext he
    subst y
    exfalso
    apply hq
    have he' : S.erase (last k).val = T := Finset.erase_insert hnew
    change p (last k) ∈ faceHull p T
    rw [← he']
    exact interior_subset hi
  · exact ⟨y, hy, hi⟩

theorem exterior_children {q y : ℕ} {O : Finset ℕ}
    (hO : O.card = 3) (hq : q ∉ O) (hy : y ∈ O) :
    let O' := (insert q O).erase y
    O' ∈ children q O ∧ O ∈ children y O' ∧
      (∀ U, U ∈ children q O ↔ U = O' ∨ U ∈ children y O' ∧ U ≠ O) := by
  let S := insert q O
  let O' := S.erase y
  have hs : S.card = 4 := by rw [Finset.card_insert_of_notMem hq, hO]
  have hyq : y ≠ q := fun e => hq (e ▸ hy)
  have hOut : O' = insert q (O.erase y) :=
    Finset.erase_insert_of_ne hyq.symm
  have hmem : O' ∈ children q O := (children_iff_erase hO).mpr ⟨y, hy, hOut⟩
  have hne : O' ≠ O := children_not_outer hq hmem
  have hA : S.powersetCard 3 = insert O (children q O) :=
    tetra_faces_eq hs (Finset.mem_insert_self _ _) (Finset.erase_insert hq).symm
  have hB : S.powersetCard 3 = insert O' (children y O') :=
    tetra_faces_eq hs (Finset.mem_insert_of_mem hy) rfl
  have hM (U : Finset ℕ) : U = O ∨ U ∈ children q O ↔ U = O' ∨ U ∈ children y O' := by
    simpa only [Finset.mem_insert] using
      (show U ∈ insert O (children q O) ↔ U ∈ insert O' (children y O') from hA.symm.trans hB ▸ Iff.rfl)
  have hOmem : O ∈ children y O' := ((hM O).mp (Or.inl rfl)).resolve_left hne.symm
  refine ⟨hmem, hOmem, fun U => ⟨?_, ?_⟩⟩
  · intro hU
    rcases (hM U).mp (Or.inr hU) with he | hU'
    · exact Or.inl he
    · exact Or.inr ⟨hU', children_not_outer hq hU⟩
  · rintro (rfl | ⟨hU', hUO⟩)
    · exact hmem
    · exact ((hM U).mpr (Or.inr hU')).resolve_left hUO

end Stacked
