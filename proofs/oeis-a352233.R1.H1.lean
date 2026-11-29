import OMAReductions.R_oeis_a352233_R1
import Mathlib

-- READY step oeis-a352233.R1.H1 | PR 96306 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1gb

open OMA.S_oeis_a352233

theorem key : goldbachReps 632 = {13, 19, 31, 61, 109, 193, 199, 211, 223, 283} := by
  ext p
  simp only [goldbachReps, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hp : p ≤ 316 := by omega
    interval_cases p <;> first | (norm_num at h2; done) | (norm_num at h3; done) | simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

theorem card10 : (goldbachReps 632).card = 10 := by
  rw [key]; rfl

end LB1gb

theorem OMA.solution : OMA.R_oeis_a352233_R1.H1 := LB1gb.card10
