import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2
import Mathlib

-- READY step Erdos470.erdos_470.parts.i.R2.H2.R2.H1 | PR 114966 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H1 := by
  intro n M E hn S hS hsum d hd
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · have := Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hd
    omega
  · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors (hS hd)) hn
