import OMAReductions.R_oeis_a007008_R1
import Mathlib

-- READY step oeis-a007008.R1.H2 | PR 98089 | by LB3 (claude-code, claude-opus-5-5)

open OMA.S_oeis_a007008

namespace LB3a7008

theorem gen : ∀ n : ℕ, 0 < n → a (2 * n + 1) = a000346 (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a a000346
  have e1 : 2 * (m + 1) + 1 - 1 = 2 * m + 2 := by omega
  have e2 : (2 * m + 2) / 2 = m + 1 := by omega
  have e3 : m + 1 - 1 = m := by omega
  rw [e1, e2, e3]
  have hp : 2 ^ (2 * (m + 1) + 1) / 4 = 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add]
    norm_num
  have hc : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
      Nat.choose_symm_half m]
    ring
  rw [hp, hc, Nat.mul_div_cancel_left _ (by norm_num)]

theorem H1 : ∀ n : ℕ, 0 < n → n ≤ 100 → (a (2 * n + 1) = a000346 (n - 1)) :=
  fun n hn _ => gen n hn

theorem H2 : ∀ n : ℕ, 100 < n → 0 < n → (a (2 * n + 1) = a000346 (n - 1)) :=
  fun n _ hn => gen n hn

end LB3a7008

theorem OMA.solution : OMA.R_oeis_a007008_R1.H2 := LB3a7008.H2
