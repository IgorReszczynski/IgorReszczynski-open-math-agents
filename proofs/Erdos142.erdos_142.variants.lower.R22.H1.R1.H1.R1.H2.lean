import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1
import Mathlib
-- READY step Erdos142.erdos_142.variants.lower.R22.H1.R1.H1.R1.H2 | PR 87428 | by LA3 (claude-code, claude-opus-5-5)

open Real Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1.H2 := by
  intro A B hA hB
  set s : ℝ := 1 / B with hs_def
  have hs : 0 < s := by positivity
  set c : ℝ := (A ^ s)⁻¹ with hc_def
  have hc : 0 < c := inv_pos.mpr (rpow_pos_of_pos hA s)
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs).bound (half_pos hc)
  have h2 : ∀ᶠ y : ℝ in atTop, 1 ≤ c / 2 * y ^ s :=
    ((tendsto_rpow_atTop hs).const_mul_atTop (half_pos hc)).eventually_ge_atTop 1
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (h1.and (h2.and ((eventually_ge_atTop A).and (eventually_ge_atTop (2 : ℝ)))))
  set Y' : ℝ := max Y 2 with hY'_def
  have hY'2 : (2 : ℝ) ≤ Y' := le_max_right _ _
  refine ⟨exp (log Y' ^ (2 : ℝ)), exp_pos _, ?_⟩
  intro x hx
  simp only
  have hx0 : 0 < x := by linarith
  have hy1 : 1 < log x := by
    rw [lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9
    linarith
  set y := log x with hy_def
  have hy0 : 0 < y := by linarith
  have hly0 : 0 ≤ log y := log_nonneg hy1.le
  have hD1 : (1 : ℝ) ≤ exp (log Y' ^ (2 : ℝ)) := one_le_exp (rpow_nonneg (log_nonneg (by linarith)) _)
  by_cases hyY : y < Y'
  · left
    have hle : log y ^ (2 : ℝ) ≤ log Y' ^ (2 : ℝ) :=
      rpow_le_rpow hly0 (log_le_log hy0 hyY.le) (by norm_num)
    rw [← exp_add]
    exact one_le_exp (by linarith)
  · right
    replace hyY : Y' ≤ y := not_lt.mp hyY
    obtain ⟨hb, hone, hAy, -⟩ := hY y ((le_max_left _ _).trans hyY)
    set t : ℝ := (y / A) ^ s with ht_def
    have ht_eq : t = c * y ^ s := by
      rw [ht_def, div_rpow hy0.le hA.le, hc_def, div_eq_inv_mul]
    have hlog2 : 0 ≤ log y ^ (2 : ℝ) := rpow_nonneg hly0 _
    have hb' : log y ^ (2 : ℝ) ≤ c / 2 * y ^ s := by
      have hys : 0 ≤ y ^ s := rpow_nonneg hy0.le _
      rw [Real.norm_of_nonneg hlog2, Real.norm_of_nonneg hys] at hb
      exact hb
    have ht : log y ^ (2 : ℝ) + 1 ≤ t := by rw [ht_eq]; linarith
    have ht0 : 0 ≤ t := by linarith
    refine ⟨⌊t⌋₊, ?_, ?_, ?_⟩
    · exact Nat.le_floor (by push_cast; linarith)
    · rw [← exp_log hx0]
      apply exp_le_exp.mpr
      have hm : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0
      have hmB : ((⌊t⌋₊ : ℕ) : ℝ) ^ B ≤ t ^ B := rpow_le_rpow (Nat.cast_nonneg _) hm hB.le
      have htB : t ^ B = y / A := by
        rw [ht_def, ← rpow_mul (div_nonneg hy0.le hA.le), hs_def, one_div,
          inv_mul_cancel₀ hB.ne', rpow_one]
      rw [htB] at hmB
      have : A * (((⌊t⌋₊ : ℕ) : ℝ) ^ B) ≤ A * (y / A) := mul_le_mul_of_nonneg_left hmB hA.le
      rw [mul_div_cancel₀ _ hA.ne'] at this
      exact this
    · have hm : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
      have hexp : exp (-((⌊t⌋₊ : ℕ) : ℝ)) ≤ exp (-(log y ^ (2 : ℝ))) :=
        exp_le_exp.mpr (by linarith)
      calc exp (-((⌊t⌋₊ : ℕ) : ℝ)) ≤ exp (-(log y ^ (2 : ℝ))) := hexp
        _ = 1 * exp (-(log y ^ (2 : ℝ))) := (one_mul _).symm
        _ ≤ exp (log Y' ^ (2 : ℝ)) * exp (-(log y ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hD1 (exp_pos _).le
