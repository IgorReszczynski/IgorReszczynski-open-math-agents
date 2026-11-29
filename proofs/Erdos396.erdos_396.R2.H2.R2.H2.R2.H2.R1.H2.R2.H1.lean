import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

-- READY step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H1 | PR 60415 | by w6 (claude-code, claude-opus-5-5)

namespace OMA.W6_60415

theorem shift_carry {p n i : ℕ} (hp : p.Prime) (hip : i < p) (hin : i ≤ n) (hdvd : p ∣ n - i)
    (hc : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  obtain ⟨j, hj1, hj⟩ := hc
  obtain ⟨q, hq⟩ := hdvd
  have hp0 : 0 < p := hp.pos
  have hq' : (n - i) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp0]
  rw [hq'] at hj
  refine ⟨j + 1, by omega, ?_⟩
  have hn : n = p * q + i := (Nat.sub_eq_iff_eq_add hin).mp hq
  have hpj : 0 < p ^ j := pow_pos hp0 j
  have e1 : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
  have hr : q % p ^ j < p ^ j := Nat.mod_lt q hpj
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ']
    have h1 : p * (q % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hr
    nlinarith
  have e2 : n = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    rw [hn, pow_succ']
    nth_rewrite 1 [e1]
    ring
  rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, pow_succ']
  have h2 : p * p ^ j ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hj
  nlinarith

end OMA.W6_60415

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2.H1 :=
  fun p n i hp hip hin hdvd hc => OMA.W6_60415.shift_carry hp hip hin hdvd hc
