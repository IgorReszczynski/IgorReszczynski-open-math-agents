import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3
import Mathlib

-- READY step Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R3.H2 | PR 59290 | by w6 (claude-code, claude-opus-5-5)

namespace OMA.W6_kummer

open Finset

theorem carry_dvd {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := j + 1 + Nat.log p (n + n)) hp (by omega)]
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩

theorem digit_dvd {n p r : ℕ} (hp : p.Prime) (h : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  apply carry_dvd hp (j := r + 1) (by omega)
  have h1 : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  have h3 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have h4 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
  rw [h1]
  have h5 := Nat.zero_le (n % p ^ r)
  linarith

theorem floor_dvd {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (h : 2 * (n / p ^ j) < (2 * n) / p ^ j) : p ∣ n.centralBinom := by
  apply carry_dvd hp hj
  by_contra hlt
  push_neg at hlt
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j)
    linarith
  have e2 : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
    rw [e, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hlt, zero_add]
  omega

theorem desc_zero {m p : ℕ} (hm : 9 ≤ m) (hp : p.Prime) (hmp : m < p) :
    (m.descFactorial 9).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [Nat.descFactorial_eq_prod_range]
  intro hd
  obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
  rw [mem_range] at hi
  have hpos : 0 < m - i := by omega
  have := Nat.le_of_dvd hpos hdi
  omega

end OMA.W6_kummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3.H2 :=
  fun m p hm hp hmp => OMA.W6_kummer.desc_zero hm hp hmp
