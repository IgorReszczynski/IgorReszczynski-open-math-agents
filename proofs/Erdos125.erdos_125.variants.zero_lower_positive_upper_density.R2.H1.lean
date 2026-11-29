import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2
import Mathlib

-- READY step Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R2.H1 | PR 114341 | by LB3 (claude-code, claude-opus-5-5)

open Filter Nat Pointwise in
theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2.H1 := by
  rintro ⟨h1, m, hm, h2⟩
  set S : Set ℕ := { x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
    { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} } with hS
  have hI : ∀ N : ℕ, (Set.Iio N).ncard = N := fun N => by
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hpd : ∀ N : ℕ, S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N; simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
  have hnn : ∀ N : ℕ, 0 ≤ S.partialDensity Set.univ N := fun N => by positivity
  have hle1 : ∀ N : ℕ, S.partialDensity Set.univ N ≤ 1 := fun N => Set.partialDensity_le_one _ _ _
  have hbb : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => S.partialDensity Set.univ N) :=
    isBoundedUnder_of ⟨0, fun N => hnn N⟩
  have hba : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => S.partialDensity Set.univ N) :=
    isBoundedUnder_of ⟨1, fun N => hle1 N⟩
  have hlow : ∀ k : ℕ, S.lowerDensity ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    apply Filter.liminf_le_of_frequently_le _ hbb
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨N, hN, hN1, hc⟩ := h1 k N₀
    refine ⟨N, hN, ?_⟩
    rw [hpd]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hcR : ((k : ℝ) + 1) * ((S ∩ Set.Iio N).ncard : ℝ) ≤ N := by exact_mod_cast hc
    rw [div_le_div_iff₀ hNpos (by positivity)]
    linarith
  refine ⟨le_antisymm ?_ (Set.lowerDensity_nonneg _ _), ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hcon
    have := hlow k
    linarith
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hup : 1 / (m : ℝ) ≤ S.upperDensity := by
      apply Filter.le_limsup_of_frequently_le _ hba
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hN, hN1, hc⟩ := h2 N₀
      refine ⟨N, hN, ?_⟩
      rw [hpd]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hcR : (N : ℝ) ≤ (m : ℝ) * ((S ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hc
      rw [div_le_div_iff₀ hmR hNpos]
      linarith
    exact lt_of_lt_of_le (by positivity) hup
