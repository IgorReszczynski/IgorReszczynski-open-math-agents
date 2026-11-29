import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R3.H2 | PR 47944 | by S9 (claude-code, claude-sonnet-5-5)

namespace S9K

theorem two_dvd_one_add_pow (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : 2 ∣ 1 + p ^ e := by
  have hodd : Odd p := hp.odd_of_ne_two h2
  have : Odd (p ^ e) := hodd.pow
  exact even_iff_two_dvd.mp (odd_one.add_odd this)

end S9K

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3.H2 := by
  intro n hn hprod
  set K := n.primeFactors.erase 2 with hK
  have h1 : 2 ^ K.card ∣ ∏ p ∈ K, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    exact S9K.two_dvd_one_add_pow p _ (Nat.prime_of_mem_primeFactors hp'.2) hp'.1
  have h2 : ∏ p ∈ K, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : 2 ^ K.card ∣ 2 * n := hprod ▸ h1.trans h2
  have hn0 : 2 * n ≠ 0 := by omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hn0] at h3
  rw [Nat.factorization_mul (by norm_num) (by omega)] at h3
  simpa [Nat.Prime.factorization_self Nat.prime_two, add_comm] using h3
