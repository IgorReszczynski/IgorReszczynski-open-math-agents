import OMAReductions.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1
import Mathlib

-- READY step Erdos456.erdos_456.variants.linniks_theorem.R1.H1.R1.H1 | PR 113571 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1.H1 := by
  classical
  have hex : ∀ M : ℕ, ∃ ℓ : ℕ, 1 ≤ M → Nat.Prime ℓ ∧ M ∣ ℓ - 1 := by
    intro M
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · exact ⟨0, fun h => absurd h (by omega)⟩
    · obtain ⟨p, hp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 hpos.ne'
      exact ⟨p, fun _ => ⟨hp, (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm⟩⟩
  choose f hf using hex
  have key : ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, M ≤ B → (f M : ℝ) ≤ C := by
    intro B
    have hs : (0 : ℝ) ≤ ∑ N ∈ Finset.range (B + 1), (f N : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    refine ⟨1 + ∑ N ∈ Finset.range (B + 1), (f N : ℝ), by linarith, fun M hM => ?_⟩
    have hle : (f M : ℝ) ≤ ∑ N ∈ Finset.range (B + 1), (f N : ℝ) :=
      Finset.single_le_sum (f := fun N => (f N : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))
    linarith
  obtain ⟨C, hC, hCb⟩ := key 1000
  refine ⟨C, 1, hC, le_refl 1, ?_⟩
  intro M hM1 hM2
  obtain ⟨hp, hd⟩ := hf M hM1
  refine ⟨f M, hp, hd, ?_⟩
  have hle := hCb M hM2
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  rw [pow_one]
  nlinarith
