import FaceHull

namespace Stacked

open Set Affine

theorem children_iff_erase {k : ℕ} {T U : Finset ℕ} (hT : T.card = 3) :
    U ∈ children k T ↔ ∃ a ∈ T, U = insert k (T.erase a) := by
  constructor
  · intro h
    obtain ⟨X, hXT, hX, rfl⟩ := child_shape h
    obtain ⟨a, haT, haX⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := X) (t := T) (by omega)
    refine ⟨a, haT, congrArg (insert k) (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
      rw [Finset.card_erase_of_mem haT, hT, hX]))⟩
    exact Finset.mem_erase.mpr ⟨fun e => haX (e ▸ hx), hXT hx⟩
  · rintro ⟨a, ha, rfl⟩
    apply Finset.mem_image_of_mem (insert k)
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem ha, hT]⟩

theorem hull_of_child {n : ℕ} {p : Fin n → Pt45} {T : Finset ℕ}
    (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n)
    {G : SimpleGraph (Fin n)} (hp : Strict45 G p)
    (hclique : ∀ {i j : Fin n}, i.val ∈ T → j.val ∈ T → i ≠ j → G.Adj i j)
    {x : Fin n} (hx : p x ∈ interior (faceHull p T)) :
    ∃ (H : Fin 3 → Finset ℕ),
      (∀ U, U ∈ children x.val T ↔ U ∈ Set.range H) ∧
      (∀ z, z ∈ faceHull p T ↔ ∃ i : Fin 3, z ∈ faceHull p (H i)) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ z, z ∈ faceHull p (H i) → z ∈ faceHull p (H j) →
        z ∉ interior (faceHull p (H i))) := by
  let f := faceEnum hT hbound
  have hmem (v : Fin n) : v ∈ Set.range f ↔ v.val ∈ T := by
    change v ∈ Set.range (faceEnum hT hbound) ↔ v ∈ faceVertices T
    rw [faceEnum_range hT hbound]
  have hf (i j : Fin 3) (h : i ≠ j) : G.Adj (f i) (f j) :=
    hclique ((hmem _).mp ⟨i, rfl⟩) ((hmem _).mp ⟨j, rfl⟩) (f.injective.ne h)
  let t : Simplex ℝ Pt45 2 := ⟨p ∘ f, clique_triangle_independent hp f hf⟩
  let b := triangleBasis t
  have hb : convexHull ℝ (Set.range b) = faceHull p T := faceEnum_hull hT hbound p
  have hx' : p x ∈ interior (convexHull ℝ (Set.range b)) := hb.symm ▸ hx
  let H : Fin 3 → Finset ℕ := fun i => insert x.val (T.erase (f i).val)
  have hH (i : Fin 3) : convexHull ℝ (Set.range (splitBasis b hx' i)) = faceHull p (H i) := by
    unfold faceHull
    congr 1
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      rw [splitBasis_apply]
      by_cases hji : j = i
      · subst j
        exact ⟨x, Finset.mem_insert_self _ _, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne hji]
        exact ⟨f j, Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun hv => hji (f.injective (Fin.ext hv)),
            (hmem _).mp ⟨j, rfl⟩⟩), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      change v.val ∈ H i at hv
      rcases Finset.mem_insert.mp hv with he | ht
      · exact ⟨i, by rw [splitBasis_apply, Function.update_self]; exact congrArg p (Fin.ext he.symm)⟩
      · obtain ⟨j, rfl⟩ := (hmem v).mpr (Finset.mem_erase.mp ht).2
        have hji : j ≠ i := fun e => (Finset.mem_erase.mp ht).1 (congrArg (fun t => (f t).val) e)
        exact ⟨j, by rw [splitBasis_apply, Function.update_of_ne hji]; rfl⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro U
    rw [children_iff_erase hT]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      let v : Fin n := ⟨a, hbound _ ha⟩
      obtain ⟨i, hi⟩ := (hmem v).mpr ha
      exact ⟨i, congrArg (fun v : Fin n => insert x.val (T.erase v.val)) hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(f i).val, (hmem _).mp ⟨i,rfl⟩, rfl⟩
  · intro z
    simpa only [hb, hH] using split_hull_cover b hx' z
  · intro i j hij z hi hj
    rw [← hH] at hi hj ⊢
    have hfront := split_hull_overlap b hx' hij hi hj
    rw [((Set.finite_range _).isClosed_convexHull ℝ).frontier_eq] at hfront
    exact hfront.2

theorem child_hull_cover {n : ℕ} {p : Fin n → Pt45} {T : Finset ℕ}
    (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n)
    {G : SimpleGraph (Fin n)} (hp : Strict45 G p)
    (hclique : ∀ {i j : Fin n}, i.val ∈ T → j.val ∈ T → i ≠ j → G.Adj i j)
    {x : Fin n} (hx : p x ∈ interior (faceHull p T)) (z : Pt45) :
    (z ∈ faceHull p T ↔ ∃ U ∈ children x.val T, z ∈ faceHull p U) ∧
    (∀ U V, U ∈ children x.val T → V ∈ children x.val T → U ≠ V →
      z ∈ faceHull p U → z ∈ faceHull p V → z ∉ interior (faceHull p U)) := by
  obtain ⟨H, hH, hcover, hoverlap⟩ := hull_of_child hT hbound hp hclique hx
  constructor
  · simp only [hH, hcover, Set.mem_range]
    aesop
  · intro U V hU hV hne hu hv
    obtain ⟨i, rfl⟩ := (hH _).mp hU
    obtain ⟨j, rfl⟩ := (hH _).mp hV
    exact hoverlap i j (fun e => hne (congrArg H e)) z hu hv

end Stacked
