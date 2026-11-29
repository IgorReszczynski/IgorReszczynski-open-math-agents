import OMAReductions.R_oeis_a007091_R1
import Mathlib

-- READY step oeis-a007091.R1.H1 | PR 98197 | by LB3 (claude-code, claude-opus-5-5)

open OMA.S_oeis_a007091
namespace LB3a7091

theorem digits_step (q r : ℕ) (hr : r < 10) :
    (Nat.digits 10 (10 * q + r)).sum = r + (Nat.digits 10 q).sum := by
  rcases Nat.eq_zero_or_pos (10 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq
    subst hr0
    simp
  · rw [Nat.digits_def' (by norm_num) h]
    have h1 : (10 * q + r) % 10 = r := by omega
    have h2 : (10 * q + r) / 10 = q := by omega
    rw [h1, h2, List.sum_cons]

theorem succ_two (q : ℕ) :
    (Nat.digits 10 (2 * q + 1)).sum = 1 + (Nat.digits 10 (2 * q)).sum := by
  have h1 : 2 * q = 10 * ((2 * q) / 10) + (2 * q) % 10 := by omega
  have h2 : 2 * q + 1 = 10 * ((2 * q) / 10) + ((2 * q) % 10 + 1) := by omega
  have h3 : (2 * q) % 10 + 1 < 10 := by omega
  have e := digits_step ((2 * q) / 10) ((2 * q) % 10) (by omega)
  rw [← h1] at e
  rw [h2, digits_step _ _ h3, e]
  omega

theorem key : ∀ n : ℕ, (Nat.digits 10 (2 * n)).sum ≤ 2 * (Nat.digits 10 n).sum ∧
    (2 * (Nat.digits 10 n).sum = (Nat.digits 10 (2 * n)).sum ↔ ∀ d ∈ Nat.digits 10 n, d ≤ 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp
    · have hn : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
        Nat.digits_def' (by norm_num) hpos
      have hS : (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
        have := digits_step (n / 10) (n % 10) (Nat.mod_lt _ (by norm_num))
        rwa [show 10 * (n / 10) + n % 10 = n by omega] at this
      obtain ⟨ih1, ih2⟩ := ih (n / 10) (by omega)
      rw [hS, hn, List.forall_mem_cons]
      by_cases hr : n % 10 ≤ 4
      · have e : 2 * n = 10 * (2 * (n / 10)) + 2 * (n % 10) := by omega
        have hs := digits_step (2 * (n / 10)) (2 * (n % 10)) (by omega)
        rw [← e] at hs
        rw [hs]
        refine ⟨by omega, ?_, ?_⟩
        · intro h
          exact ⟨hr, ih2.1 (by omega)⟩
        · intro h
          have := ih2.2 h.2
          omega
      · have e : 2 * n = 10 * (2 * (n / 10) + 1) + (2 * (n % 10) - 10) := by omega
        have hs := digits_step (2 * (n / 10) + 1) (2 * (n % 10) - 10) (by omega)
        rw [← e] at hs
        have hsu := succ_two (n / 10)
        rw [hs]
        refine ⟨by omega, ?_, ?_⟩
        · intro h
          omega
        · intro h
          have := h.1
          omega

theorem img (n : ℕ) : (∃ m : ℕ, a m = n) ↔ ∀ d ∈ Nat.digits 10 n, d ≤ 4 := by
  constructor
  · rintro ⟨m, rfl⟩
    unfold a
    rw [Nat.digits_ofDigits 10 (by norm_num) (Nat.digits 5 m)
      (fun l hl => by have := Nat.digits_lt_base (by norm_num) hl; omega)
      (fun h' => Nat.getLast_digit_ne_zero 5
        (fun hm => h' (by subst hm; simp)))]
    intro d hd
    have := Nat.digits_lt_base (by norm_num) hd
    omega
  · intro h
    refine ⟨Nat.ofDigits 5 (Nat.digits 10 n), ?_⟩
    unfold a
    have h5 : Nat.digits 5 (Nat.ofDigits 5 (Nat.digits 10 n)) = Nat.digits 10 n :=
      Nat.digits_ofDigits 5 (by norm_num) _
        (fun l hl => by have := h l hl; omega)
        (fun h' => Nat.getLast_digit_ne_zero 10
          (fun hm => h' (by subst hm; simp)))
    rw [h5]
    exact Nat.ofDigits_digits 10 n

theorem gen : ∀ n : ℕ, (∃ m : ℕ, a m = n) ↔
    2 * (Nat.digits 10 n).sum = (Nat.digits 10 (2 * n)).sum := by
  intro n
  exact (img n).trans (key n).2.symm

end LB3a7091

namespace LB3a7091b
open OMA.S_oeis_a007091
theorem H1 : ∀ n : ℕ, n ≤ 100 → ((∃ m : ℕ, a m = n) ↔ 2 * (Nat.digits 10 n).sum = (Nat.digits 10 (2 * n)).sum) :=
  fun n _ => LB3a7091.gen n
theorem H2 : ∀ n : ℕ, 100 < n → ((∃ m : ℕ, a m = n) ↔ 2 * (Nat.digits 10 n).sum = (Nat.digits 10 (2 * n)).sum) :=
  fun n _ => LB3a7091.gen n
end LB3a7091b

theorem OMA.solution : OMA.R_oeis_a007091_R1.H1 := LB3a7091b.H1
