import OMAReductions.R_Erdos683_erdos_683_R2
import Mathlib

-- READY step Erdos683.erdos_683.R2.H1 | PR 115040 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R2.H1 := by
  rintro ⟨m, hm, h⟩
  refine ⟨(m : ℝ)⁻¹, by positivity, fun n k hk => ?_⟩
  rcases h n k hk with h1 | h2
  · exact (min_le_left _ _).trans (by exact_mod_cast h1)
  · refine (min_le_right _ _).trans ?_
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e1 : (k : ℝ) ^ (1 + (m : ℝ)⁻¹) = ((k : ℝ) ^ (m + 1)) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
      congr 1
      push_cast
      rw [add_mul, mul_inv_cancel₀ hm0, one_mul]
    rw [e1]
    have h2' : ((k : ℝ) ^ (m + 1)) ≤ ((Erdos683.P n k : ℝ)) ^ m := by exact_mod_cast h2
    calc ((k : ℝ) ^ (m + 1)) ^ ((m : ℝ)⁻¹) ≤ (((Erdos683.P n k : ℝ)) ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h2' (by positivity)
      _ = (Erdos683.P n k : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
