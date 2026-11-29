import OMAReductions.R_oeis_a005251_R1
import Mathlib

-- READY step oeis-a005251.R1.H2 | PR 97142 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1a5251

open OMA.S_oeis_a005251

theorem ra (n : ℕ) : a (n + 3) = 2 * a (n + 2) - a (n + 1) + a n := rfl
theorem rb (n : ℕ) : b (n + 3) = -2 * b (n + 2) - b (n + 1) - b n := rfl
theorem rc (n : ℕ) : c (n + 3) = 2 * c (n + 2) - c (n + 1) + c n := rfl

theorem iden : ∀ n : ℕ,
    a (n + 1) + (-1) ^ n * b n = 2 * c (n + 1) ∧
    a (n + 2) + (-1) ^ (n + 1) * b (n + 1) = 2 * c (n + 2) ∧
    a (n + 3) + (-1) ^ (n + 2) * b (n + 2) = 2 * c (n + 3) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> norm_num [a, b, c]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have e1 : (-1 : ℤ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    have e2 : (-1 : ℤ) ^ (k + 2) = (-1) ^ k := by rw [pow_add]; norm_num
    have e3 : (-1 : ℤ) ^ (k + 1 + 2) = -(-1) ^ k := by
      rw [show k + 1 + 2 = k + 3 by ring, pow_add]; norm_num
    rw [e1] at h2
    rw [e2] at h3
    rw [e3, show k + 1 + 3 = k + 4 by ring, show k + 1 + 2 = k + 3 by ring,
      show k + 4 = (k + 1) + 3 by ring, ra (k + 1), rb k, rc (k + 1)]
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring]
    linear_combination 2 * h3 - h2 + h1

theorem pos : ∀ n : ℕ, 0 ≤ (-1) ^ n * b n ∧
    (-1) ^ n * b n ≤ (-1) ^ (n + 1) * b (n + 1) ∧
    (-1) ^ (n + 1) * b (n + 1) ≤ (-1) ^ (n + 2) * b (n + 2) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> norm_num [b]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by linarith, h3, ?_⟩
    have e3 : (-1 : ℤ) ^ (k + 1 + 2) = -(-1) ^ k := by
      rw [show k + 1 + 2 = k + 3 by ring, pow_add]; norm_num
    have e1 : (-1 : ℤ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    have e2 : (-1 : ℤ) ^ (k + 2) = (-1) ^ k := by rw [pow_add]; norm_num
    rw [e1, e2] at h3
    rw [e1] at h2
    rw [e3, show k + 1 + 1 = k + 2 by ring, e2, show k + 1 + 2 = k + 3 by ring, rb k]
    nlinarith

theorem gen : ∀ n : ℕ, a (n + 1) + |b n| = 2 * c (n + 1) := by
  intro n
  have h := (iden n).1
  have hp := (pos n).1
  rcases neg_one_pow_eq_or ℤ n with hs | hs
  · rw [hs, one_mul] at h hp
    rw [abs_of_nonneg hp]; exact h
  · rw [hs] at h hp
    rw [abs_of_nonpos (by linarith)]; linarith

end LB1a5251
theorem OMA.solution : OMA.R_oeis_a005251_R1.H2 := fun n _ => LB1a5251.gen n
