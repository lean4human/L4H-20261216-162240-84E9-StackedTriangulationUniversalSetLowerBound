import DrawingRestriction
import Mathlib.Analysis.Convex.Radon

namespace Stacked

open Finset Set

theorem k4_inner_vertex (p : Fin 4 → Pt45) (hp : Strict45 (⊤ : SimpleGraph (Fin 4)) p) :
    ∃ i : Fin 4, p i ∈ convexHull ℝ (p '' ({i} : Set (Fin 4))ᶜ) := by
  classical
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℝ Pt45 := Submodule.finrank_le _
      _ = 2 := finrank_euclideanSpace_fin
  have hdep : ¬ AffineIndependent ℝ p :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ p (by decide : Fintype.card (Fin 4) = 2+2)).mp hdim
  obtain ⟨S, z, hzS, hzC⟩ := Convex.radon_partition hdep
  have hfin : S.Finite := Set.toFinite _
  let T := hfin.toFinset
  have hT : (T : Set (Fin 4)) = S := hfin.coe_toFinset
  have hTC : (↑Tᶜ : Set (Fin 4)) = Sᶜ := by rw [Finset.coe_compl, hT]
  have hc : Tᶜ.card = 4 - T.card := by simp [Finset.card_compl]
  have hTle : T.card ≤ 4 := by simpa using Finset.card_le_univ T
  have hTnz : T.card ≠ 0 := by
    intro he
    have h0 : S = ∅ := hT.symm.trans (by simp [Finset.card_eq_zero.mp he])
    simp [h0] at hzS
  have hCnz : Tᶜ.card ≠ 0 := by
    intro he
    have h0 : Sᶜ = ∅ := hTC.symm.trans (by simp [Finset.card_eq_zero.mp he])
    simp [h0] at hzC
  have hcases : T.card = 1 ∨ Tᶜ.card = 1 ∨ (T.card = 2 ∧ Tᶜ.card = 2) := by omega
  rcases hcases with h1 | h1 | ⟨h2, h2c⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hs : S = {i} := hT.symm.trans (by simp [hi])
    rw [hs, Set.image_singleton, convexHull_singleton] at hzS
    obtain rfl := Set.mem_singleton_iff.mp hzS
    exact ⟨i, by simpa [hs] using hzC⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hc' : Sᶜ = {i} := hTC.symm.trans (by simp [hi])
    have hs : S = ({i} : Set (Fin 4))ᶜ := by rw [← hc', compl_compl]
    rw [hc', Set.image_singleton, convexHull_singleton] at hzC
    obtain rfl := Set.mem_singleton_iff.mp hzC
    exact ⟨i, by simpa [hs] using hzS⟩
  · obtain ⟨a, b, hab, ht⟩ := Finset.card_eq_two.mp h2
    obtain ⟨c, d, hcd, htc⟩ := Finset.card_eq_two.mp h2c
    have hs : S = {a,b} := hT.symm.trans (by simp [ht])
    have hsc : Sᶜ = {c,d} := hTC.symm.trans (by simp [htc])
    have hdis : Disjoint ({a,b} : Set (Fin 4)) {c,d} := by rw [← hs, ← hsc]; exact disjoint_compl_right
    have hpairs : s(a,b) ≠ s(c,d) := by
      intro he
      have := Sym2.mem_mk_left a b
      rw [he] at this
      have hc : a ∈ ({c,d} : Set (Fin 4)) := by simpa [Sym2.mem_iff] using this
      exact Set.disjoint_left.mp hdis (by simp) hc
    have hz₁ : z ∈ segment ℝ (p a) (p b) := by
      simpa [hs, Set.image_insert_eq, convexHull_pair] using hzS
    have hz₂ : z ∈ segment ℝ (p c) (p d) := by
      simpa [hsc, Set.image_insert_eq, convexHull_pair] using hzC
    have hza := hp.1.2 a b c d (by simpa using hab) (by simpa using hcd) hpairs ⟨hz₁,hz₂⟩
    obtain ⟨i, hi, _⟩ := hza
    exact (Set.disjoint_left.mp hdis hi.1 hi.2).elim

end Stacked
