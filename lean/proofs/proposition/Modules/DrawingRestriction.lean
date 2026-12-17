import EmbedCounting

namespace Stacked

open Finset

lemma strict_of_restrict {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    {p : Fin n → Pt45} (e : Fin m ↪ Fin n)
    (hAdj : ∀ {u v}, G.Adj u v → H.Adj (e u) (e v))
    (hp : Strict45 H p) : Strict45 G (p ∘ e) := by
  refine ⟨⟨hp.1.1.comp e.injective, ?_⟩, ?_⟩
  · intro u v x y huv hxy hne a ha
    have hpairs : s(e u,e v) ≠ s(e x,e y) := by
      intro he
      apply hne
      let : Nonempty (Fin m) := ⟨u⟩
      obtain ⟨l, hl⟩ := Function.Injective.hasLeftInverse e.injective
      have hh := congrArg (Sym2.map l) he
      simp only [Sym2.map_mk] at hh
      rw [hl u, hl v, hl x, hl y] at hh
      exact hh
    have hc := hp.1.2 (e u) (e v) (e x) (e y) (hAdj huv) (hAdj hxy) hpairs ha
    obtain ⟨z, hz, rfl⟩ := hc
    have h₀ : z ∈ ({e u, e v} : Set (Fin n)) := hz.1
    have h₁ : z ∈ ({e x, e y} : Set (Fin n)) := hz.2
    obtain rfl | hz₀ := Set.mem_insert_iff.mp h₀
    · refine ⟨u, ⟨by simp, ?_⟩, rfl⟩
      rcases Set.mem_insert_iff.mp h₁ with hu | hu
      · simp [e.injective hu]
      · simp [e.injective (Set.mem_singleton_iff.mp hu)]
    · have hz₀ := Set.mem_singleton_iff.mp hz₀
      subst z
      refine ⟨v, ⟨by simp, ?_⟩, rfl⟩
      rcases Set.mem_insert_iff.mp h₁ with hv | hv
      · simp [e.injective hv]
      · simp [e.injective (Set.mem_singleton_iff.mp hv)]
  · intro u v h w hw
    rcases hp.2 _ _ (hAdj h) _ hw with e' | e'
    · exact Or.inl (e.injective e')
    · exact Or.inr (e.injective e')

def past (k : ℕ) : Fin (k+4) ↪ Fin (k+1+4) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun i : Fin (k+1+4) => i.val) h)⟩

def last (k : ℕ) : Fin (k+1+4) := ⟨k+4, by omega⟩

theorem graphOf_past (k : ℕ) (h : (stage (k+1)).Trace) (u v : Fin (k+4)) :
    (graphOf (k+1) h).Adj (past k u) (past k v) ↔ (graphOf k h.1).Adj u v := by
  change (past k u ≠ past k v ∧ Shadow (subdivide (k+4) ((stage k).faces h.1) h.2)
    u.val v.val) ↔ (u ≠ v ∧ Shadow ((stage k).faces h.1) u.val v.val)
  by_cases he : u = v
  · simp [he]
  · have hh : u.val ≠ v.val := fun e => he (Fin.ext e)
    rw [shadow_old h.2.property u.isLt v.isLt hh]
    exact and_congr_left' ⟨fun e heq => e (congrArg (past k) heq),
      fun e heq => e ((past k).injective heq)⟩

theorem graphOf_spoke (k : ℕ) (h : (stage (k+1)).Trace) (u : Fin (k+4)) :
    (graphOf (k+1) h).Adj (last k) (past k u) ↔ u.val ∈ (h.2 : Finset ℕ) := by
  have hu : last k ≠ past k u := by
    intro he
    have he' : k+4 = u.val := congrArg Fin.val he
    omega
  exact and_iff_right hu |>.trans (shadow_new (bounded k h.1) h.2.property u.isLt)

theorem restrict_graphOf {k : ℕ} {h : (stage (k+1)).Trace}
    {p : Fin (k+1+4) → Pt45} (hp : Strict45 (graphOf (k+1) h) p) :
    Strict45 (graphOf k h.1) (p ∘ past k) :=
  strict_of_restrict (past k) (fun {u v} => (graphOf_past k h u v).mpr) hp

end Stacked
