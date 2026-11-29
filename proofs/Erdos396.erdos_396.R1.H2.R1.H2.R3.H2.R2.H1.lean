import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H1 | PR 47071 | by w2 (claude-code, claude-opus-5-5)

namespace OMAw2PrefixCarry

theorem mod_eq_pred_of_dvd_succ {m n : ℕ} (hm : 0 < m) (h : m ∣ n + 1) : n % m + 1 = m := by
  have e : n + 1 = m * (n / m) + (n % m + 1) := by
    have := Nat.div_add_mod n m
    omega
  have h1 : m ∣ n % m + 1 := by
    rw [e] at h
    exact (Nat.dvd_add_right (dvd_mul_right m _)).mp h
  have h2 : m ≤ n % m + 1 := Nat.le_of_dvd (Nat.succ_pos _) h1
  have h3 : n % m < m := Nat.mod_lt n hm
  omega

end OMAw2PrefixCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n L hp hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hjdvd
      have hm2 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      refine ⟨⟨hj.1, ?_⟩, ?_⟩
      · exact Nat.le_log_of_pow_le hp.one_lt (by omega)
      · have h := OMAw2PrefixCarry.mod_eq_pred_of_dvd_succ (by omega) hjdvd
        omega

