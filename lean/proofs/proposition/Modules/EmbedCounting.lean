import HistoryGraph

namespace Stacked

theorem lower_of_graph_embedding_unique
    (geometry : ∀ (k : ℕ) (h g : (stage k).Trace) (p : Fin (k+4) → Pt45),
      Strict45 (graphOf k h) p → Strict45 (graphOf k g) p → graphOf k h = graphOf k g) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset Pt45,
      (∀ G : SimpleGraph (Fin n), stacked45 G →
        ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P) →
      (1293 / 1000 : ℝ) * n ≤ P.card := by
  apply asymptotic_from_injections
  intro n hn P hP
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
  classical
  have existsDrawing (h : (stage k).Trace) :=
    hP (graphOf k h) (graphOf_stacked k h)
  choose p hp hpP using existsDrawing
  let e (h : (stage k).Trace) : Fin (k+4) ↪ (↥P) :=
    ⟨fun i => ⟨p h i, hpP h i⟩, fun _ _ he => (hp h).1.1 (congrArg Subtype.val he)⟩
  have he : Function.Injective e := by
    intro h g hEq
    have hEqPt : p h = p g := by
      funext i
      exact congrArg (fun f : Fin (k+4) ↪ (↥P) => (f i).val) hEq
    apply graphOf_injective k
    exact geometry k h g (p h) (hp h) (hEqPt.symm ▸ hp g)
  have hex : Nonempty (stage k).Trace := Fintype.card_pos_iff.mp (by
    rw [trace_count]
    positivity)
  obtain ⟨h⟩ := hex
  constructor
  · simpa using Fintype.card_le_of_injective (e h) (e h).injective
  · have hcount := Fintype.card_le_of_injective e he
    rw [trace_count, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] at hcount
    simpa using hcount

end Stacked
