import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2
import Mathlib

-- READY step Erdos101.erdos_101.R9.H2.R2.H1 | PR 55459 | by w6 (claude-code, claude-opus-5-5)

namespace OMA.W6_R9H2R2H1

open scoped Classical
open OMA.R_Erdos101_erdos_101_R9_H2_R2

theorem bucket : OMA.R_Erdos101_erdos_101_R9_H2_R2.H1 := by
  intro ε hε
  set M : ℕ := ⌈1 / ε⌉₊ + 1 with hMdef
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
  have hMge : 1 / ε ≤ (M : ℝ) := by
    have := Nat.le_ceil (1 / ε)
    rw [hMdef]; push_cast; linarith
  refine ⟨ε / (2 * M), by positivity, 1, ?_⟩
  intro V W hN hV0 hVind hW4 hWind hdense
  set n := V.card with hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hN
  let deg : (Fin 3 → ℝ) → ℕ := fun v =>
    (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
  have hsum : ∑ v ∈ V, deg v = 4 * W.card := central_plane_sum_deg hW4
  have hcap : ∀ v ∈ V, 3 * deg v ≤ n - 1 := fun v hv =>
    central_plane_star_cap hV0 hVind hW4 hWind hv
  have hεn : 0 < ε * n := mul_pos hε hnpos
  set D0 : ℕ := ⌈ε * n⌉₊ with hD0def
  have hD0ge : ε * n ≤ D0 := Nat.le_ceil _
  have hD0lt : (D0 : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one hεn.le
  have hD0pos : 0 < D0 := Nat.ceil_pos.mpr hεn
  have hsplit := Finset.sum_filter_add_sum_filter_not V (fun v => deg v < D0) deg
  set Hs := V.filter (fun v => ¬ deg v < D0) with hHs
  have hlow : ∑ v ∈ V with deg v < D0, deg v ≤ n * (D0 - 1) := by
    calc ∑ v ∈ V with deg v < D0, deg v
        ≤ (V.filter (fun v => deg v < D0)).card • (D0 - 1) :=
          Finset.sum_le_card_nsmul _ _ _ (fun v hv => by
            have := (Finset.mem_filter.mp hv).2
            omega)
      _ ≤ n * (D0 - 1) := by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hlowR : ((∑ v ∈ V with deg v < D0, deg v : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have hc : ((D0 - 1 : ℕ) : ℝ) = (D0 : ℝ) - 1 := by
      rw [Nat.cast_sub hD0pos]
      simp
    have h1 : ((∑ v ∈ V with deg v < D0, deg v : ℕ) : ℝ) ≤ (n : ℝ) * ((D0 : ℝ) - 1) := by
      calc ((∑ v ∈ V with deg v < D0, deg v : ℕ) : ℝ) ≤ ((n * (D0 - 1) : ℕ) : ℝ) := by
            exact_mod_cast hlow
        _ = (n : ℝ) * ((D0 : ℝ) - 1) := by rw [Nat.cast_mul, hc]
    have h2 : (D0 : ℝ) - 1 ≤ ε * n := by linarith
    calc ((∑ v ∈ V with deg v < D0, deg v : ℕ) : ℝ) ≤ (n : ℝ) * ((D0 : ℝ) - 1) := h1
      _ ≤ n * (ε * n) := mul_le_mul_of_nonneg_left h2 hnpos.le
      _ = ε * (n : ℝ) ^ 2 := by ring
  have hhigh : 3 * ε * (n : ℝ) ^ 2 < ((∑ v ∈ Hs, deg v : ℕ) : ℝ) := by
    have h4 : ((∑ v ∈ V, deg v : ℕ) : ℝ) = 4 * (W.card : ℝ) := by
      rw [hsum]
      push_cast
      ring
    have hs' : ((∑ v ∈ V with deg v < D0, deg v : ℕ) : ℝ) + ((∑ v ∈ Hs, deg v : ℕ) : ℝ) =
        ((∑ v ∈ V, deg v : ℕ) : ℝ) := by
      rw [← hsplit]
      push_cast
      ring
    linarith
  let g : (Fin 3 → ℝ) → ℕ := fun v => Nat.log 2 (deg v / D0)
  have hnM : (n : ℝ) ≤ M * D0 := by
    calc (n : ℝ) = (1 / ε) * (ε * n) := by field_simp
      _ ≤ M * D0 := mul_le_mul hMge hD0ge hεn.le hMpos.le
  have hx0 : ∀ v ∈ Hs, deg v / D0 ≠ 0 := by
    intro v hv
    have hvD := (Finset.mem_filter.mp hv).2
    have : 1 ≤ deg v / D0 := (Nat.le_div_iff_mul_le hD0pos).mpr (by omega)
    omega
  have hmaps : ∀ v ∈ Hs, g v ∈ Finset.range M := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hdn : deg v < n := by
      have := hcap v hvV
      omega
    have hdM : deg v < M * D0 := by
      have : (deg v : ℝ) < M * D0 := lt_of_lt_of_le (by exact_mod_cast hdn) hnM
      exact_mod_cast this
    have hx : deg v / D0 < M := (Nat.div_lt_iff_lt_mul hD0pos).mpr hdM
    have h1 := Nat.pow_log_le_self 2 (hx0 v hv)
    have h2 : Nat.log 2 (deg v / D0) < 2 ^ Nat.log 2 (deg v / D0) := Nat.lt_two_pow_self
    rw [Finset.mem_range]
    show Nat.log 2 (deg v / D0) < M
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps deg
  have hpig : ∃ j ∈ Finset.range M, ((∑ v ∈ Hs, deg v : ℕ) : ℝ) / M ≤
      ((∑ v ∈ Hs with g v = j, deg v : ℕ) : ℝ) := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum, hfib,
      mul_div_cancel₀ _ hMpos.ne']
  obtain ⟨j, -, hj⟩ := hpig
  set B := Hs.filter (fun v => g v = j) with hB
  set D := D0 * 2 ^ j with hD
  have hBdeg : ∀ v ∈ B, D ≤ deg v ∧ deg v < 2 * D := by
    intro v hv
    obtain ⟨hvH, hgv⟩ := Finset.mem_filter.mp hv
    have hgv' : Nat.log 2 (deg v / D0) = j := hgv
    have h1 : 2 ^ j ≤ deg v / D0 := by
      rw [← hgv']
      exact Nat.pow_log_le_self 2 (hx0 v hvH)
    have h2 : deg v / D0 < 2 ^ (j + 1) := by
      rw [← hgv']
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h1' := (Nat.le_div_iff_mul_le hD0pos).mp h1
    have h2' := (Nat.div_lt_iff_lt_mul hD0pos).mp h2
    constructor
    · calc D = 2 ^ j * D0 := by rw [hD, Nat.mul_comm]
        _ ≤ deg v := h1'
    · calc deg v < 2 ^ (j + 1) * D0 := h2'
        _ = 2 * D := by rw [hD, pow_succ]; ring
  have hSj_le : ((∑ v ∈ B, deg v : ℕ) : ℝ) ≤ (B.card : ℝ) * (2 * D) := by
    have := Finset.sum_le_card_nsmul B deg (2 * D) (fun v hv => (hBdeg v hv).2.le)
    rw [smul_eq_mul] at this
    exact_mod_cast this
  have hSj_gt : 3 * ε * (n : ℝ) ^ 2 / M < ((∑ v ∈ B, deg v : ℕ) : ℝ) :=
    lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hMpos).mpr hhigh) hj
  have hpos3 : 0 < 3 * ε * (n : ℝ) ^ 2 / M := by positivity
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h0 : ((∑ v ∈ B, deg v : ℕ) : ℝ) = 0 := by
      rw [hE]
      simp
    linarith
  obtain ⟨v0, hv0⟩ := hBne
  have h3D : 3 * D ≤ n := by
    have h1 := (hBdeg v0 hv0).1
    have hv0V : v0 ∈ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hv0).1).1
    have h2 := hcap v0 hv0V
    omega
  have hDR : (3 : ℝ) * D ≤ n := by exact_mod_cast h3D
  have hBD : 3 * (ε / (2 * M) * (n : ℝ) ^ 2) < (B.card : ℝ) * D := by
    have he : 3 * (ε / (2 * M) * (n : ℝ) ^ 2) = (3 * ε * (n : ℝ) ^ 2 / M) / 2 := by
      field_simp
    rw [he]
    linarith
  have hcn2 : 0 ≤ ε / (2 * M) * (n : ℝ) ^ 2 := by positivity
  have hcε : ε / (2 * M) ≤ ε := by
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hb0 : (0 : ℝ) ≤ B.card := by positivity
  refine ⟨B, D, ?_, ?_, ?_, h3D, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · have hm := mul_le_mul_of_nonneg_left hDR hb0
    have hBn : ε / (2 * M) * n * n ≤ (B.card : ℝ) * n := by
      have : ε / (2 * M) * n * n = ε / (2 * M) * (n : ℝ) ^ 2 := by ring
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_right hBn hnpos
  · have h1 : ε * (n : ℝ) ≤ D := by
      calc ε * (n : ℝ) ≤ D0 := hD0ge
        _ ≤ D := by exact_mod_cast Nat.le_mul_of_pos_right D0 (by positivity)
    have h2 : ε / (2 * M) * (n : ℝ) ≤ ε * n := mul_le_mul_of_nonneg_right hcε hnpos.le
    linarith
  · linarith
  · exact hBdeg

end OMA.W6_R9H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2.H1 := OMA.W6_R9H2R2H1.bucket
