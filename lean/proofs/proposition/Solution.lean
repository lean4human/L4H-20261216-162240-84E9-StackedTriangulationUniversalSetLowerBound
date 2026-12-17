import Target
import EmbeddingUniqueness

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨N, hN⟩ := Stacked.lower_of_graph_embedding_unique Stacked.graph_embedding_unique
  intro ε hε
  refine ⟨N, fun n hn P hP => ?_⟩
  have hb := hN n hn P hP
  exact (mul_le_mul_of_nonneg_right (by linarith : (1293 / 1000 : ℝ) - ε ≤ 1293 / 1000)
    (Nat.cast_nonneg n)).trans hb
