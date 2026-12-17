import FaceSteps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

namespace Stacked

open Finset

structure Stage where
  Trace : Type
  enumeration : Fintype Trace
  faces : Trace → Faces

instance (s : Stage) : Fintype s.Trace := s.enumeration

def stage : ℕ → Stage
  | 0 => ⟨Unit, inferInstance, fun _ => initial⟩
  | k+1 =>
    let prev := stage k
    ⟨Σ h : prev.Trace, {T // T ∈ prev.faces h},
     inferInstance, fun p => subdivide (k+4) (prev.faces p.1) p.2⟩

theorem bounded (k : ℕ) (h : (stage k).Trace) : Bounded (k+4) ((stage k).faces h) := by
  induction k with
  | zero => exact initial_bounded
  | succ k ih => exact subdivide_bounded (ih h.1) h.2.property

theorem face_count (k : ℕ) (h : (stage k).Trace) : ((stage k).faces h).card = 2*k+4 := by
  induction k with
  | zero => exact initial_card
  | succ k ih =>
    change (subdivide (k+4) ((stage k).faces h.1) h.2).card = _
    rw [subdivide_card (bounded k h.1) h.2.property, ih h.1]
    omega

theorem trace_count (k : ℕ) : Fintype.card (stage k).Trace = 2^k * (k+1).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Σ h : (stage k).Trace, {T // T ∈ (stage k).faces h}) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe, face_count, sum_const_nat, card_univ, ih,
      pow_succ, Nat.factorial_succ (k + 1)]
    ring

theorem trace_recovered (k : ℕ) (h g : (stage k).Trace)
    (hs : ∀ i j : ℕ, i < k+4 → j < k+4 → i ≠ j →
      (Shadow ((stage k).faces h) i j ↔ Shadow ((stage k).faces g) i j)) : h = g := by
  induction k with
  | zero =>
    change Unit at h g
    cases h
    cases g
    rfl
  | succ k ih =>
    have he : h.1 = g.1 := by
      apply ih
      intro i j hi hj hij
      have hh := hs i j (by omega) (by omega) hij
      change Shadow (subdivide (k+4) ((stage k).faces h.1) h.2) i j ↔
        Shadow (subdivide (k+4) ((stage k).faces g.1) g.2) i j at hh
      simpa only [shadow_old h.2.property hi hj hij, shadow_old g.2.property hi hj hij] using hh
    cases h with
    | mk h T =>
      cases g with
      | mk g U =>
        change h = g at he
        subst g
        have hTU : T = U := by
          apply Subtype.ext
          ext j
          by_cases hj : j < k+4
          · have hh := hs (k+4) j (by omega) (by omega) (by omega)
            change Shadow (subdivide (k+4) ((stage k).faces h) T) (k+4) j ↔
              Shadow (subdivide (k+4) ((stage k).faces h) U) (k+4) j at hh
            simpa only [shadow_new (bounded k h) T.property hj,
              shadow_new (bounded k h) U.property hj] using hh
          · exact iff_of_false (fun hT => hj ((bounded k h _ T.property).2 _ hT))
              (fun hU => hj ((bounded k h _ U.property).2 _ hU))
        subst U
        rfl

end Stacked
