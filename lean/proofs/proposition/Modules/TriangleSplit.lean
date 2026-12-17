import TriangleCoordinates

namespace Stacked

open Set Affine

theorem inner_outside_opposite_span (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i : Fin 3) :
    q ∉ affineSpan ℝ (b '' ({i} : Set (Fin 3))ᶜ) := by
  intro h
  have hc : (b.coord i) '' (b '' ({i} : Set (Fin 3))ᶜ) ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr (b.coord_apply_ne (Ne.symm hj))
  have hs : (affineSpan ℝ (b '' ({i} : Set (Fin 3))ᶜ)).map (b.coord i) ≤ affineSpan ℝ ({0} : Set ℝ) := by
    rw [AffineSubspace.map_span]
    exact affineSpan_mono ℝ hc
  have hh := hs (AffineSubspace.mem_map.mpr ⟨q, h, rfl⟩)
  have hsmall : affineSpan ℝ ({0} : Set ℝ) ≤ ({0} : AffineSubspace ℝ ℝ) :=
    affineSpan_le.mpr (by simp)
  exact (ne_of_gt (coord_pos_of_inner hq i)) (AffineSubspace.eq_of_mem_singleton (hsmall hh))

noncomputable def splitBasis (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i : Fin 3) : AffineBasis (Fin 3) ℝ Pt45 :=
  triangleBasis
    ⟨Function.update b i q, b.ind.affineIndependent_update_of_notMem_affineSpan
      (inner_outside_opposite_span b hq i)⟩

theorem splitBasis_apply (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i j : Fin 3) :
    splitBasis b hq i j = Function.update b i q j := rfl

private theorem coords_of_split (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i : Fin 3) (z : Pt45) :
    (splitBasis b hq i).coord i z = b.coord i z / b.coord i q ∧
    ∀ j ≠ i, (splitBasis b hq i).coord j z =
      b.coord j z - (b.coord i z / b.coord i q) * b.coord j q := by
  let c := splitBasis b hq i
  have hc (j : Fin 3) := updated_coord b i c (splitBasis_apply b hq i) z j
  have he := hc i
  simp only [ite_true, add_zero] at he
  have hi : c.coord i z = b.coord i z / b.coord i q :=
    (eq_div_iff (ne_of_gt (coord_pos_of_inner hq i))).mpr he.symm
  refine ⟨hi, fun j hj => ?_⟩
  simpa only [ite_false, hj, hi, add_comm, eq_sub_iff_add_eq] using (hc j).symm

theorem split_hull_iff (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i : Fin 3) (z : Pt45) :
    z ∈ convexHull ℝ (Set.range (splitBasis b hq i)) ↔
      0 ≤ b.coord i z / b.coord i q ∧
      ∀ j, b.coord i z / b.coord i q ≤ b.coord j z / b.coord j q := by
  rw [mem_hull_iff_coords]
  obtain ⟨hi, hrest⟩ := coords_of_split b hq i z
  constructor
  · intro h
    refine ⟨hi ▸ h i, fun j => ?_⟩
    by_cases hj : j = i
    · simp [hj]
    · exact (le_div_iff₀ (coord_pos_of_inner hq j)).mpr
        (sub_nonneg.mp (hrest j hj ▸ h j))
  · rintro ⟨h0, hmin⟩ j
    by_cases hj : j = i
    · subst j
      rwa [hi]
    · rw [hrest j hj]
      exact sub_nonneg.mpr ((le_div_iff₀ (coord_pos_of_inner hq j)).mp (hmin j))

theorem split_hull_cover (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (z : Pt45) :
    z ∈ convexHull ℝ (Set.range b) ↔
      ∃ i : Fin 3, z ∈ convexHull ℝ (Set.range (splitBasis b hq i)) := by
  rw [mem_hull_iff_coords]
  constructor
  · intro h
    let r := fun i => b.coord i z / b.coord i q
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨i, (split_hull_iff b hq i z).mpr
      ⟨div_nonneg (h i) (coord_pos_of_inner hq i).le, fun j => hi j (Finset.mem_univ j)⟩⟩
  · rintro ⟨i, hi⟩ j
    obtain ⟨h0, hmin⟩ := (split_hull_iff b hq i z).mp hi
    have hj := (le_div_iff₀ (coord_pos_of_inner hq j)).mp (h0.trans (hmin j))
    simpa only [zero_mul] using hj

theorem split_hull_overlap (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) {i j : Fin 3} (hij : i ≠ j) {z : Pt45}
    (hi : z ∈ convexHull ℝ (Set.range (splitBasis b hq i)))
    (hj : z ∈ convexHull ℝ (Set.range (splitBasis b hq j))) :
    z ∈ frontier (convexHull ℝ (Set.range (splitBasis b hq i))) := by
  let c := splitBasis b hq i
  have hclosed : IsClosed (convexHull ℝ (Set.range c)) :=
    (Set.finite_range _).isClosed_convexHull ℝ
  rw [hclosed.frontier_eq]
  refine ⟨hi, fun hint => ?_⟩
  have hpos := coord_pos_of_inner hint j
  have he := (coords_of_split b hq i z).2 j hij.symm
  rw [he] at hpos
  have hle := ((split_hull_iff b hq j z).mp hj).2 i
  have hh := (div_le_iff₀ (coord_pos_of_inner hq j)).mp hle
  linarith

end Stacked
