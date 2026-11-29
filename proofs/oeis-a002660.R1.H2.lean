import OMAReductions.R_oeis_a002660_R1
import Mathlib

-- READY step oeis-a002660.R1.H2 | PR 99463 | by LB3 (claude-code, claude-opus-5-5)

open OMA.S_oeis_a002660 PowerSeries
namespace LB3a2660

lemma two : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm

lemma hS : (1 - X : PowerSeries ℚ) ^ 2 * mk (fun n : ℕ => ((n : ℚ) + 1)) = 1 := by
  have h2 : (1 - X : PowerSeries ℚ) ^ 2 = 1 - C (2 : ℚ) * X + X ^ 2 := by
    rw [← two]; ring
  rw [h2]
  have h3 : (1 - C (2 : ℚ) * X + X ^ 2 : PowerSeries ℚ) * mk (fun n : ℕ => ((n : ℚ) + 1))
      = mk (fun n : ℕ => ((n : ℚ) + 1)) - C (2 : ℚ) * (X * mk (fun n : ℕ => ((n : ℚ) + 1)))
        + X ^ 2 * mk (fun n : ℕ => ((n : ℚ) + 1)) := by ring
  rw [h3]
  ext n
  rw [map_add, map_sub, coeff_C_mul]
  rcases n with _ | _ | n
  · simp [coeff_X_pow_mul']
  · simp [coeff_succ_X_mul, coeff_X_pow_mul']
    norm_num
  · rw [coeff_succ_X_mul, coeff_X_pow_mul']
    simp
    ring

lemma hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = mk (fun n : ℕ => ((n : ℚ) + 1)) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [mul_comm]; exact hS
  · simp

lemma cG (d : ℕ) : coeff d G = if d ≤ 3 then ((d : ℚ) ^ 2) else 3 * (d : ℚ) := by
  have h : G = X ^ 1 * mk (fun n : ℕ => ((n : ℚ) + 1))
      + C (2 : ℚ) * (X ^ 2 * mk (fun n : ℕ => ((n : ℚ) + 1)))
      + C (2 : ℚ) * (X ^ 3 * mk (fun n : ℕ => ((n : ℚ) + 1)))
      - C (2 : ℚ) * (X ^ 4 * mk (fun n : ℕ => ((n : ℚ) + 1))) := by
    unfold G
    rw [hinv, ← two]
    ring
  rw [h]
  simp only [map_add, map_sub, coeff_C_mul]
  simp only [coeff_X_pow_mul', coeff_mk]
  rcases d with _ | _ | _ | _ | d
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have : ¬ (d + 4 ≤ 3) := by omega
    simp [this]
    ring

theorem gen : ∀ n : ℕ, 1 ≤ n → ((a n : ℚ) = ∑ d ∈ n.divisors, coeff d G) := by
  intro n _
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ 3)]
  unfold a
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    rw [cG]
    simp at hd
    simp [hd.2]
  · have hf : n.divisors.filter (fun d => ¬ d ≤ 3) = n.divisors.filter (fun d => 3 < d) :=
      Finset.filter_congr (fun d _ => by simp)
    rw [hf, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [cG]
    simp at hd
    have : ¬ d ≤ 3 := by omega
    simp [this]
end LB3a2660

namespace LB3a2660b
open OMA.S_oeis_a002660 PowerSeries
theorem H1 : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ((a n : ℚ) = ∑ d ∈ n.divisors, coeff d G) :=
  fun n hn _ => LB3a2660.gen n hn
theorem H2 : ∀ n : ℕ, 100 < n → 1 ≤ n → ((a n : ℚ) = ∑ d ∈ n.divisors, coeff d G) :=
  fun n _ hn => LB3a2660.gen n hn
end LB3a2660b

theorem OMA.solution : OMA.R_oeis_a002660_R1.H2 := LB3a2660b.H2
