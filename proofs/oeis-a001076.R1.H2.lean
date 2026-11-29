import OMAReductions.R_oeis_a001076_R1
import Mathlib

-- READY step oeis-a001076.R1.H2 | PR 95308 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1a1076

open OMA.S_oeis_a001076

theorem q : ∀ m : ℕ, A001076 (m + 1) = 2 * A001076 m + A001077 m ∧
    A001076 (m + 2) = 2 * A001076 (m + 1) + A001077 (m + 1) := by
  intro m
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have e1 : A001076 (k + 3) = 4 * A001076 (k + 2) + A001076 (k + 1) := rfl
    have e2 : A001076 (k + 2) = 4 * A001076 (k + 1) + A001076 k := rfl
    have e3 : A001077 (k + 2) = 4 * A001077 (k + 1) + A001077 k := rfl
    show A001076 (k + 3) = 2 * A001076 (k + 2) + A001077 (k + 2)
    omega

theorem gen : ∀ n : ℕ, (2 : ℤ) * (A001076 (n + 1) : ℤ) =
    (A001076 (n + 2) : ℤ) - (A001077 (n + 1) : ℤ) := by
  intro n
  have h := (q n).2
  have h' : (A001076 (n + 2) : ℤ) = 2 * (A001076 (n + 1) : ℤ) + (A001077 (n + 1) : ℤ) := by
    exact_mod_cast h
  linarith

end LB1a1076
theorem OMA.solution : OMA.R_oeis_a001076_R1.H2 := fun n _ => LB1a1076.gen n
