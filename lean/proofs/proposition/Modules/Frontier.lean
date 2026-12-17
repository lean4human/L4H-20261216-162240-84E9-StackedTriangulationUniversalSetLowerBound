import RadonK4
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

namespace Stacked

open Set

theorem segment_meets_frontier {C : Set Pt45} (hC : IsClosed C)
    {x y : Pt45} (hx : x ∈ C) (hy : y ∉ interior C) :
    (segment ℝ x y ∩ frontier C).Nonempty := by
  rw [hC.frontier_eq]
  by_contra h
  have hnot : ∀ z ∈ segment ℝ x y, z ∈ C → z ∈ interior C := by
    intro z hz hzC
    by_contra hzi
    exact h ⟨z, hz, hzC, hzi⟩
  have hx' := hnot x (left_mem_segment ℝ x y) hx
  have hy' : y ∈ Cᶜ := fun hyC => hy (hnot y (right_mem_segment ℝ x y) hyC)
  have hsub : segment ℝ x y ⊆ interior C ∪ Cᶜ := by
    intro z hz
    by_cases hzC : z ∈ C
    · exact Or.inl (hnot z hz hzC)
    · exact Or.inr hzC
  have hpre : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  obtain ⟨z, _, hzi, hzo⟩ := hpre _ _ isOpen_interior hC.isOpen_compl hsub
    ⟨x, left_mem_segment ℝ x y, hx'⟩ ⟨y, right_mem_segment ℝ x y, hy'⟩
  exact hzo (interior_subset hzi)

theorem segment_in_open_of_avoids_frontier {C : Set Pt45} (hC : IsClosed C)
    {x y : Pt45} (hx : x ∈ interior C)
    (havoid : Disjoint (segment ℝ x y) (frontier C)) : y ∈ interior C := by
  by_contra hy
  exact Set.not_nonempty_empty
    (Set.disjoint_iff_inter_eq_empty.mp havoid ▸ segment_meets_frontier hC (interior_subset hx) hy)

end Stacked
