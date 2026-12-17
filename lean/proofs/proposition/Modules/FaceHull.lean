import TriangleDrawing

namespace Stacked

open Set Affine
open scoped BigOperators

def faceVertices {n : ℕ} (T : Finset ℕ) : Set (Fin n) := {i | i.val ∈ T}

def faceHull {n : ℕ} (p : Fin n → Pt45) (T : Finset ℕ) : Set Pt45 :=
  convexHull ℝ (p '' faceVertices T)

noncomputable def faceEnum {n : ℕ} {T : Finset ℕ}
    (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n) : Fin 3 ↪ Fin n where
  toFun i := ⟨((Finset.equivFinOfCardEq hT).symm i).val,
    hbound _ ((Finset.equivFinOfCardEq hT).symm i).property⟩
  inj' _ _ hij := (Finset.equivFinOfCardEq hT).symm.injective
    (Subtype.ext (congrArg Fin.val hij))

theorem faceEnum_range {n : ℕ} {T : Finset ℕ}
    (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n) :
    Set.range (faceEnum hT hbound) = (faceVertices T : Set (Fin n)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Finset.equivFinOfCardEq hT).symm i).property
  · intro hx
    refine ⟨Finset.equivFinOfCardEq hT ⟨x.val, hx⟩, ?_⟩
    apply Fin.ext
    change ((Finset.equivFinOfCardEq hT).symm (Finset.equivFinOfCardEq hT ⟨x.val, hx⟩)).val = x.val
    rw [Equiv.symm_apply_apply]

theorem faceEnum_hull {n : ℕ} {T : Finset ℕ}
    (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n) (p : Fin n → Pt45) :
    convexHull ℝ (Set.range (p ∘ faceEnum hT hbound)) = faceHull p T := by
  rw [Set.range_comp, faceEnum_range hT hbound]
  rfl

theorem faceHull_closed {n : ℕ} (p : Fin n → Pt45) (T : Finset ℕ) :
    IsClosed (faceHull p T) :=
  ((Set.toFinite (faceVertices T)).image p).isClosed_convexHull ℝ

theorem faceHull_vertex {n : ℕ} {p : Fin n → Pt45} {T : Finset ℕ}
    {i : Fin n} (hi : i.val ∈ T) : p i ∈ faceHull p T :=
  subset_convexHull _ _ ⟨i, hi, rfl⟩

theorem faceHull_frontier_iff {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {T : Finset ℕ} (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n)
    (hclique : ∀ {i j : Fin n}, i.val ∈ T → j.val ∈ T → i ≠ j → G.Adj i j) {x : Fin n} :
    p x ∈ frontier (faceHull p T) ↔ x.val ∈ T := by
  let f := faceEnum hT hbound
  have hmem (v : Fin n) : v ∈ Set.range f ↔ v.val ∈ T := by
    change v ∈ Set.range (faceEnum hT hbound) ↔ v ∈ faceVertices T
    rw [faceEnum_range hT hbound]
  have hf (i j : Fin 3) (h : i ≠ j) : G.Adj (f i) (f j) :=
    hclique ((hmem _).mp (Set.mem_range_self i)) ((hmem _).mp (Set.mem_range_self j)) (f.injective.ne h)
  rw [← faceEnum_hull hT hbound p]
  refine ⟨fun hx => (hmem _).mp (triangle_frontier_vertex hp hf hx), fun hx => ?_⟩
  have hx' : x ∈ Set.range f := (hmem _).mpr hx
  obtain ⟨i, rfl⟩ := hx'
  let t : Simplex ℝ Pt45 2 := ⟨p ∘ f, clique_triangle_independent hp f hf⟩
  let b := triangleBasis t
  change b i ∈ frontier (convexHull ℝ (Set.range b))
  rw [((Set.finite_range _).isClosed_convexHull ℝ).frontier_eq]
  exact ⟨subset_convexHull _ _ ⟨i, rfl⟩, basis_vertex_not_inner i⟩

theorem faceHull_adj_inside {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {T : Finset ℕ} (hT : T.card = 3) (hbound : ∀ v ∈ T, v < n)
    (hclique : ∀ {i j : Fin n}, i.val ∈ T → j.val ∈ T → i ≠ j → G.Adj i j)
    {x y : Fin n} (hxy : G.Adj x y) (hx : x.val ∉ T) (hy : y.val ∉ T)
    (h : p x ∈ interior (faceHull p T)) : p y ∈ interior (faceHull p T) := by
  let f := faceEnum hT hbound
  have hmem (v : Fin n) : v ∈ Set.range f ↔ v.val ∈ T := by
    change v ∈ Set.range (faceEnum hT hbound) ↔ v ∈ faceVertices T
    rw [faceEnum_range hT hbound]
  have hf (i j : Fin 3) (h : i ≠ j) : G.Adj (f i) (f j) :=
    hclique ((hmem _).mp (Set.mem_range_self i)) ((hmem _).mp (Set.mem_range_self j)) (f.injective.ne h)
  rw [← faceEnum_hull hT hbound p] at h ⊢
  exact adj_in_triangle_of_inner hp hf hxy (fun h => hx ((hmem _).mp h)) h (fun h => hy ((hmem _).mp h))

theorem faceHull_past (k : ℕ) (p : Fin (k+1+4) → Pt45)
    {T : Finset ℕ} (hT : ∀ v ∈ T, v < k+4) :
    faceHull (p ∘ past k) T = faceHull p T := by
  unfold faceHull
  congr 1
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨past k i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hT i.val hi⟩, hi, rfl⟩

theorem faceHull_mono {n : ℕ} (p : Fin n → Pt45) {T U : Finset ℕ} (h : T ⊆ U) :
    faceHull p T ⊆ faceHull p U :=
  convexHull_mono (Set.image_mono (fun _ hi => h hi))

theorem faceClique {k : ℕ} {h : (stage k).Trace} {T : Finset ℕ}
    (hT : T ∈ (stage k).faces h) {i j : Fin (k+4)} (hi : i.val ∈ T) (hj : j.val ∈ T) (hne : i ≠ j) :
    (graphOf k h).Adj i j :=
  ⟨hne, T, hT, hi, hj⟩

theorem faceHull_graph_frontier_iff {k : ℕ} {h : (stage k).Trace} {p : Fin (k+4) → Pt45}
    (hp : Strict45 (graphOf k h) p) {T : Finset ℕ} (hT : T ∈ (stage k).faces h) {x : Fin (k+4)} :
    p x ∈ frontier (faceHull p T) ↔ x.val ∈ T :=
  faceHull_frontier_iff hp (bounded _ _ _ hT).1 (bounded _ _ _ hT).2 (faceClique hT)

theorem vertex_cases (k : ℕ) (v : Fin (k+1+4)) :
    v = last k ∨ ∃ w, v = past k w := by
  by_cases hv : v.val < k+4
  · exact Or.inr ⟨⟨v.val, hv⟩, rfl⟩
  · exact Or.inl (Fin.ext (by change v.val = k+4; omega))

end Stacked
