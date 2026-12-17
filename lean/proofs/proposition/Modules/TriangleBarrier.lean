import Frontier

namespace Stacked

open Set
open Affine

private lemma simplex_points_image (t : Simplex ℝ Pt45 2) (i : Fin 3) :
    Set.range (t.faceOpposite i).points = t.points '' ({i} : Set (Fin 3))ᶜ := by
  rw [t.range_faceOpposite_points]

theorem triangle_frontier_covered (t : Simplex ℝ Pt45 2) {z : Pt45}
    (hz : z ∈ frontier (convexHull ℝ (Set.range t.points))) :
    ∃ i j : Fin 3, i ≠ j ∧ z ∈ segment ℝ (t.points i) (t.points j) := by
  classical
  let b : AffineBasis (Fin 3) ℝ Pt45 :=
    ⟨t.points, t.independent,
      (t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
        rw [finrank_euclideanSpace_fin]
        decide)⟩
  have hclosed : IsClosed (convexHull ℝ (Set.range t.points)) := by
    rw [t.convexHull_eq_closedInterior]
    exact t.isCompact_closedInterior.isClosed
  rw [hclosed.frontier_eq] at hz
  have h0 : z ∈ t.closedInterior := t.convexHull_eq_closedInterior ▸ hz.1
  have hn : z ∉ t.interior := by
    intro hi
    apply hz.2
    have hh : z ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      have hid : ∑ i, b.coord i z = 1 := b.sum_coord_apply_eq_one z
      have hcomb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ t.points (fun i => b.coord i z) = z :=
        b.affineCombination_coord_eq_self z
      rw [← hcomb, t.affineCombination_mem_interior_iff hid] at hi
      exact fun i => (hi i).1
    exact hh
  have hmem : z ∈ ⋃ i : Fin 3, (t.faceOpposite i).closedInterior :=
    t.closedInterior_sdiff_interior ▸ (show z ∈ t.closedInterior \ t.interior from ⟨h0, hn⟩)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  let f := t.faceOpposite i
  have hf : z ∈ f.closedInterior := hi
  have hr : Set.range f.points = {f.points 0, f.points 1} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← f.convexHull_eq_closedInterior, hr, convexHull_pair] at hf
  have hj (j : Fin 2) : ∃ v : Fin 3, f.points j = t.points v := by
    have h : f.points j ∈ t.points '' ({i} : Set (Fin 3))ᶜ := by
      rw [← simplex_points_image t i]
      exact ⟨j, rfl⟩
    obtain ⟨v, _, hv⟩ := h
    exact ⟨v, hv.symm⟩
  obtain ⟨a, ha⟩ := hj 0
  obtain ⟨c, hc⟩ := hj 1
  have hac : a ≠ c := by
    rintro rfl
    have he : f.points 0 = f.points 1 := ha.trans hc.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (f.independent.injective he)
  exact ⟨a, c, hac, by simpa only [ha, hc] using hf⟩

end Stacked
