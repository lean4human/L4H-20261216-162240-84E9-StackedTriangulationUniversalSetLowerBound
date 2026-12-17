import TriangleBarrier
import Mathlib.Analysis.Convex.Between

namespace Stacked

open Set Affine
open scoped BigOperators

theorem triangle_independent {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p) {a b c : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    AffineIndependent ℝ ![p a, p b, p c] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (hp.2 c a hca b (by simpa only [segment_symm ℝ (p a) (p c)] using h.mem_segment)).elim
      (fun e => hbc.ne e) (fun e => hab.ne e.symm)
  · exact (hp.2 a b hab c (by simpa only [segment_symm ℝ (p b) (p a)] using h.mem_segment)).elim
      (fun e => hca.ne e) (fun e => hbc.ne e.symm)
  · exact (hp.2 b c hbc a (by simpa only [segment_symm ℝ (p c) (p b)] using h.mem_segment)).elim
      (fun e => hab.ne e) (fun e => hca.ne e.symm)

noncomputable def triangleBasis (t : Simplex ℝ Pt45 2) : AffineBasis (Fin 3) ℝ Pt45 :=
  ⟨t.points, t.independent,
    (t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
      rw [finrank_euclideanSpace_fin]
      decide)⟩

theorem coord_pos_of_inner {b : AffineBasis (Fin 3) ℝ Pt45} {q : Pt45}
    (hq : q ∈ interior (convexHull ℝ (Set.range b))) (i : Fin 3) : 0 < b.coord i q := by
  rw [b.interior_convexHull] at hq
  exact hq i

theorem mem_hull_iff_coords (b : AffineBasis (Fin 3) ℝ Pt45) (z : Pt45) :
    z ∈ convexHull ℝ (Set.range b) ↔ ∀ i, 0 ≤ b.coord i z := by
  rw [b.convexHull_eq_nonneg_coord]
  rfl

theorem updated_coord (b : AffineBasis (Fin 3) ℝ Pt45) {q : Pt45}
    (i : Fin 3) (b' : AffineBasis (Fin 3) ℝ Pt45)
    (hb' : ∀ j, b' j = Function.update b i q j) (z : Pt45) (j : Fin 3) :
    b.coord j z =
      b'.coord i z * b.coord j q + if j = i then 0 else b'.coord j z := by
  classical
  have hsum := b'.sum_coord_apply_eq_one z
  have h := (Finset.univ : Finset (Fin 3)).map_affineCombination b' (fun l => b'.coord l z)
    hsum (b.coord j)
  rw [b'.affineCombination_coord_eq_self z,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  have heq (l : Fin 3) (hl : l ∈ (Finset.univ : Finset (Fin 3)).erase i) :
      b'.coord l z * b.coord j (b' l) = if j = l then b'.coord l z else 0 := by
    rw [hb', Function.update_of_ne (Finset.ne_of_mem_erase hl), b.coord_apply]
    split <;> simp_all
  have hi : b' i = q := by rw [hb', Function.update_self]
  simp only [Function.comp_apply, hi, smul_eq_mul] at h
  rw [Finset.sum_congr rfl (fun l hl => by simpa only [smul_eq_mul, Function.comp_apply] using heq l hl)] at h
  simp only [Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true] at h
  by_cases hji : j = i
  · simpa [hji] using h
  · simpa [hji, add_comm] using h

end Stacked
