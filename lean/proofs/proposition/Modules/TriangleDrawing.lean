import TriangleSplit

namespace Stacked

open Set Affine

theorem clique_triangle_independent {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (hp : Strict45 G p) (f : Fin 3 → Fin n)
    (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : AffineIndependent ℝ (p ∘ f) := by
  have he : p ∘ f = ![p (f 0), p (f 1), p (f 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact triangle_independent hp (hf 0 1 (by decide)) (hf 1 2 (by decide)) (hf 2 0 (by decide))

theorem triangle_frontier_vertex {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {f : Fin 3 → Fin n} (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    {x : Fin n} (hx : p x ∈ frontier (convexHull ℝ (Set.range (p ∘ f)))) :
    x ∈ Set.range f := by
  let t : Simplex ℝ Pt45 2 := ⟨p ∘ f, clique_triangle_independent hp f hf⟩
  obtain ⟨i, j, hij, he⟩ := triangle_frontier_covered t hx
  rcases hp.2 (f i) (f j) (hf i j hij) x he with h | h
  · exact ⟨i, h.symm⟩
  · exact ⟨j, h.symm⟩

theorem edge_avoids_triangle_frontier {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {f : Fin 3 → Fin n} (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    {x y : Fin n} (hxy : G.Adj x y)
    (hx : x ∉ Set.range f) (hy : y ∉ Set.range f) :
    Disjoint (segment ℝ (p x) (p y)) (frontier (convexHull ℝ (Set.range (p ∘ f)))) := by
  apply Set.disjoint_left.mpr
  intro z hz hfront
  let t : Simplex ℝ Pt45 2 := ⟨p ∘ f, clique_triangle_independent hp f hf⟩
  obtain ⟨i, j, hij, he⟩ := triangle_frontier_covered t hfront
  have hpair : s(x,y) ≠ s(f i,f j) := by
    intro hpairs
    have hx' := Sym2.mem_mk_left x y
    rw [hpairs, Sym2.mem_iff] at hx'
    exact hx (hx'.elim (fun h => ⟨i, h.symm⟩) (fun h => ⟨j, h.symm⟩))
  obtain ⟨w, hw, _⟩ := hp.1.2 x y (f i) (f j) hxy (hf i j hij) hpair ⟨hz, he⟩
  have hmem : w ∈ Set.range f := by
    rcases Set.mem_insert_iff.mp hw.2 with hw | hw
    · exact ⟨i, hw.symm⟩
    · exact ⟨j, (Set.mem_singleton_iff.mp hw).symm⟩
  rcases Set.mem_insert_iff.mp hw.1 with rfl | hw
  · exact hx hmem
  · exact hy (Set.mem_singleton_iff.mp hw ▸ hmem)

theorem adj_in_triangle_of_inner {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {f : Fin 3 → Fin n} (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    {x y : Fin n} (hxy : G.Adj x y) (hx : x ∉ Set.range f)
    (h : p x ∈ interior (convexHull ℝ (Set.range (p ∘ f)))) (hy : y ∉ Set.range f) :
    p y ∈ interior (convexHull ℝ (Set.range (p ∘ f))) :=
  segment_in_open_of_avoids_frontier ((Set.finite_range _).isClosed_convexHull ℝ) h
    (edge_avoids_triangle_frontier hp hf hxy hx hy)

theorem basis_vertex_not_inner {b : AffineBasis (Fin 3) ℝ Pt45} (i : Fin 3) :
    b i ∉ interior (convexHull ℝ (Set.range b)) := by
  intro h
  let j : Fin 3 := i + 1
  have hj : j ≠ i := by
    fin_cases i <;> decide
  have h0 := coord_pos_of_inner h j
  rw [b.coord_apply_ne hj] at h0
  exact (lt_irrefl _) h0

end Stacked
