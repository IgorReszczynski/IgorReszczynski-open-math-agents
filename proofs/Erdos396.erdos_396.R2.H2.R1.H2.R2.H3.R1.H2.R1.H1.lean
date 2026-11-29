import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- READY step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R1.H2.R1.H1 | PR 57451 | by w6 (claude-code, claude-opus-5-5)

namespace OMA.W6_57451H1

theorem div_shift : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n p i r hip hin hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le i) hip
  have hn : n = p * q + i := (Nat.sub_eq_iff_eq_add hin).mp hq
  have h1 : n / p = q := by
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt hip, add_zero]
  have h2 : (n - i) / p = q := by
    rw [hq, Nat.mul_div_cancel_left q hp]
  rw [h2, pow_succ', ← Nat.div_div_eq_div_mul, h1]

end OMA.W6_57451H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R1_H2_R1.H1 :=
  OMA.W6_57451H1.div_shift
