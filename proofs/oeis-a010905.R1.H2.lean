import OMAReductions.R_oeis_a010905_R1
import Mathlib

-- READY step oeis-a010905.R1.H2 | PR 99585 | by LB3 (claude-code, claude-opus-5-5)

open OMA.S_oeis_a010905

namespace LB3a10905

theorem step (n : ℕ) (hinv : a (n + 1) ^ 2 - 4 * a (n + 1) * a n + a n ^ 2 = 1)
    (h3 : 3 ≤ a n) : a (n + 2) = 4 * a (n + 1) - a n := by
  rw [a, Int.floor_eq_iff]
  have hc : (0 : ℚ) < (a n : ℚ) := by exact_mod_cast (show (0 : ℤ) < a n by omega)
  have hc3 : (3 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast h3
  have hinvq : ((a (n + 1) : ℚ)) ^ 2 = 4 * (a (n + 1) : ℚ) * (a n : ℚ) - (a n : ℚ) ^ 2 + 1 := by
    have : ((a (n + 1) ^ 2 - 4 * a (n + 1) * a n + a n ^ 2 : ℤ) : ℚ) = 1 := by
      rw [hinv]; norm_num
    push_cast at this
    linarith
  have hq : ((a (n + 1) : ℚ)) ^ 2 / (a n : ℚ) =
      4 * (a (n + 1) : ℚ) - (a n : ℚ) + 1 / (a n : ℚ) := by
    rw [hinvq]; field_simp
  have hpos : (0 : ℚ) < 1 / (a n : ℚ) := by positivity
  have hle : 1 / (a n : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hc3
  rw [hq]
  push_cast
  constructor <;> linarith

theorem inv : ∀ n : ℕ, a (n + 1) ^ 2 - 4 * a (n + 1) * a n + a n ^ 2 = 1 ∧ 3 ≤ a n ∧ a n ≤ a (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [a]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := step m h1 h2
    refine ⟨?_, by omega, ?_⟩
    · rw [hs]; nlinarith
    · rw [hs]; omega

theorem gen : ∀ n : ℕ, 2 ≤ n → a n = 4 * a (n - 1) - a (n - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2]
  exact step m (inv m).1 (inv m).2.1

theorem H1 : ∀ n : ℕ, 2 ≤ n → n ≤ 100 → (a n = 4 * a (n - 1) - a (n - 2)) :=
  fun n hn _ => gen n hn

theorem H2 : ∀ n : ℕ, 100 < n → 2 ≤ n → (a n = 4 * a (n - 1) - a (n - 2)) :=
  fun n _ hn => gen n hn

end LB3a10905

theorem OMA.solution : OMA.R_oeis_a010905_R1.H2 := LB3a10905.H2
