import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3
import Mathlib

-- READY step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R3.H2 | PR 47485 | by w2 (claude-code, claude-opus-5-5)

open EuclideanGeometry Finset
open scoped Classical

namespace OMAw2Incidence

theorem card_filter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨-, h4⟩ := h
  rw [← h4, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

theorem eq_of_two_common {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {x y : ℝ²}
    (hxy : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) : L = M := by
  obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hL
  obtain ⟨⟨c, -, d, -, -, rfl⟩, -⟩ := hM
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy,
    affineSpan_pair_eq_of_mem_of_mem_of_ne hxM hyM hxy]

end OMAw2Incidence

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R3.H2 := by
  intro S A hA
  constructor
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ L ∈ A, 4 :=
          Finset.sum_congr rfl (fun L hL => OMAw2Incidence.card_filter_eq_four (hA L hL))
      _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    have hcard3 : ∀ L ∈ A.filter (fun L => p ∈ L),
        ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
      intro L hL
      rw [Finset.mem_filter] at hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL.2⟩),
        OMAw2Incidence.card_filter_eq_four (hA L hL.1)]
    have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ M ∈ A.filter (fun L => p ∈ L), L ≠ M →
        Disjoint ((S.filter (fun x => x ∈ L)).erase p) ((S.filter (fun x => x ∈ M)).erase p) := by
      intro L hL M hM hLM
      rw [Finset.mem_filter] at hL hM
      rw [Finset.disjoint_left]
      intro x hxL hxM
      rw [Finset.mem_erase, Finset.mem_filter] at hxL hxM
      exact hLM (OMAw2Incidence.eq_of_two_common (hA L hL.1) (hA M hM.1) hxL.1
        hxL.2.2 hL.2 hxM.2.2 hM.2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨L, -, hx⟩ := hx
      rw [Finset.mem_erase, Finset.mem_filter] at hx
      exact Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at h1
    omega

