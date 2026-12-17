import HullLayout

namespace Stacked

open Set Finset

theorem four_corners_outer {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {S : Finset ℕ} (hS : S.card = 4) (hbound : ∀ v ∈ S, v < n)
    (hclique : ∀ {i j : Fin n}, i.val ∈ S → j.val ∈ S → i ≠ j → G.Adj i j) :
    ∃ x : Fin n, x.val ∈ S ∧ p x ∈ interior (faceHull p (S.erase x.val)) := by
  let e := Finset.equivFinOfCardEq hS
  let f : Fin 4 ↪ Fin n :=
    ⟨fun i => ⟨(e.symm i).val, hbound _ (e.symm i).property⟩,
     fun _ _ h => e.symm.injective (Subtype.ext (congrArg Fin.val h))⟩
  have hf (i : Fin 4) : (f i).val ∈ S := (e.symm i).property
  have hsurj (v : Fin n) (hv : v.val ∈ S) : ∃ i, f i = v := by
    refine ⟨e ⟨v.val, hv⟩, Fin.ext ?_⟩
    change (e.symm (e ⟨v.val, hv⟩)).val = v.val
    rw [Equiv.symm_apply_apply]
  have hK : Strict45 (⊤ : SimpleGraph (Fin 4)) (p ∘ f) :=
    strict_of_restrict f
      (fun {u v} hu => hclique (hf u) (hf v) (f.injective.ne ((SimpleGraph.top_adj _ _).mp hu))) hp
  obtain ⟨i, hi⟩ := k4_inner_vertex (p ∘ f) hK
  have he : (p ∘ f) '' ({i} : Set (Fin 4))ᶜ = p '' faceVertices (S.erase (f i).val) := by
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨f j, Finset.mem_erase.mpr ⟨fun hv => hj (f.injective (Fin.ext hv)), hf j⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hvne, hvS⟩ := Finset.mem_erase.mp hv
      obtain ⟨j, rfl⟩ := hsurj v hvS
      exact ⟨j, fun e => hvne (congrArg (fun x => (f x).val) e), rfl⟩
  rw [he] at hi
  refine ⟨f i, hf i, ?_⟩
  by_contra hin
  have hf' : p (f i) ∈ frontier (faceHull p (S.erase (f i).val)) := by
    rw [(faceHull_closed p _).frontier_eq]
    exact ⟨hi, hin⟩
  have hc : (S.erase (f i).val).card = 3 := by
    rw [Finset.card_erase_of_mem (hf i), hS]
  have hm := (faceHull_frontier_iff hp hc
    (fun v hv => hbound v (Finset.mem_of_mem_erase hv))
    (fun ha hb hab => hclique (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)).mp hf'
  exact (Finset.notMem_erase _ _) hm

theorem tetra_faces_eq {S O : Finset ℕ} {x : ℕ} (hS : S.card = 4) (hx : x ∈ S) (hO : O = S.erase x) :
    S.powersetCard 3 = insert O (children x O) := by
  have hxO : x ∉ O := hO.symm ▸ Finset.notMem_erase x S
  have hOS : O ⊆ S := hO.symm ▸ Finset.erase_subset x S
  have hxs : insert x O = S := by rw [hO, Finset.insert_erase hx]
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨hTS, hc⟩ := Finset.mem_powersetCard.mp hT
    by_cases ht : x ∈ T
    · apply Finset.mem_insert_of_mem
      have hto : T.erase x ⊆ O := by
        intro a ha
        rw [hO]
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, hTS (Finset.mem_of_mem_erase ha)⟩
      have hcard : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem ht, hc]
      exact Finset.mem_image.mpr
        ⟨T.erase x, Finset.mem_powersetCard.mpr ⟨hto, hcard⟩, Finset.insert_erase ht⟩
    · apply Finset.mem_insert.mpr
      left
      apply Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by
        rw [hc, hO, Finset.card_erase_of_mem hx, hS])
      rw [hO]
      exact Finset.mem_erase.mpr ⟨fun e => ht (e ▸ ha), hTS ha⟩
  · rintro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_powersetCard.mpr ⟨hOS, by rw [hO, Finset.card_erase_of_mem hx, hS]⟩
    · obtain ⟨X, hX, hc, rfl⟩ := child_shape h
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem (hX.mt hxO), hc]⟩
      rw [← hxs]
      exact Finset.insert_subset_insert x hX

theorem children_not_outer {x : ℕ} {T U : Finset ℕ} (hx : x ∉ T) (hU : U ∈ children x T) :
    U ≠ T := by
  rintro rfl
  obtain ⟨X, _, _, hX⟩ := child_shape hU
  exact hx (hX.symm ▸ Finset.mem_insert_self _ _)

theorem vertex_on_child {x v : ℕ} {T : Finset ℕ} (hT : T.card = 3)
    (hv : v = x ∨ v ∈ T) : ∃ U ∈ children x T, v ∈ U := by
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {v}) (t := T) (by simp [hT])
  refine ⟨insert x (T.erase a), (children_iff_erase hT).mpr ⟨a, ha, rfl⟩, ?_⟩
  exact Finset.mem_insert.mpr (hv.imp id fun h => Finset.mem_erase.mpr
    ⟨fun e => hav (by simp [e]), h⟩)

end Stacked
