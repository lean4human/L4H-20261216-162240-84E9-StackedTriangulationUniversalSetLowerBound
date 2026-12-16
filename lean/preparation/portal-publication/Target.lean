import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic

abbrev Pt45 := EuclideanSpace ℝ (Fin 2)

def Drawing45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Function.Injective p ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆
        p '' (({u,v} : Set (Fin n)) ∩ {x,y})

def Strict45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Drawing45 G p ∧ ∀ u v, G.Adj u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v

def planar45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p, Strict45 G p

def stacked45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∃ (F : ℕ → Set (Finset ℕ)) (σ : Equiv.Perm (Fin n)),
    F 4 = {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} ∧
    (∀ k, 4 ≤ k → k < n → ∃ a b c : ℕ,
      a < b ∧ b < c ∧ c < k ∧ {a,b,c} ∈ F k ∧
      F (k+1) = (F k \ {{a,b,c}}) ∪ {{a,b,k}, {a,c,k}, {b,c,k}}) ∧
    ∀ i j, G.Adj i j ↔ i ≠ j ∧
      ∃ T ∈ F n, (σ i).val ∈ T ∧ (σ j).val ∈ T

def wishpool_target_prop : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset Pt45,
      (∀ G : SimpleGraph (Fin n), stacked45 G →
        ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P) →
      (1293 / 1000 - ε) * (n : ℝ) ≤ (P.card : ℝ)