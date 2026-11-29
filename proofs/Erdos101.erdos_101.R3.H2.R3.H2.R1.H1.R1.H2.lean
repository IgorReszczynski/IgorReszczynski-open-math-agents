import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1
import Mathlib

-- READY step Erdos101.erdos_101.R3.H2.R3.H2.R1.H1.R1.H2 | PR 50771 | by N6 (claude-code, claude-sonnet-5-5)

namespace OMA.N6_R50771

open EuclideanGeometry
open scoped EuclideanGeometry
open scoped Classical

lemma vertical_line_mem {x y : ℝ²} (hxy0 : x 0 = y 0) (hne : x ≠ y) :
    ∀ p : ℝ², p ∈ line[ℝ, x, y] ↔ p 0 = x 0 := by
  have param (p : ℝ²) : p ∈ line[ℝ, x, y] ↔
      ∃ t : ℝ, ∀ i, p i = x i + t * (y i - x i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  intro p
  rw [param p]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht 0, hxy0]
    ring
  · intro hp
    have hy1 : y 1 - x 1 ≠ 0 := by
      intro h
      have hy1eq : y 1 = x 1 := by linarith
      apply hne
      ext i
      fin_cases i
      · exact hxy0
      · exact hy1eq.symm
    refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
    rw [Fin.forall_fin_two]
    constructor
    · rw [hp, hxy0]
      ring
    · field_simp [hy1]
      ring

end OMA.N6_R50771

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H1_R1.H2 := by
  intro T L1 L2 hL1 hL2 hvx hvy hne
  obtain ⟨x, hx, y, hy, hxy, hxy0, hL1eq⟩ := hvx
  obtain ⟨x', hx', y', hy', hxy', hxy0', hL2eq⟩ := hvy
  subst L1
  subst L2
  rw [Set.disjoint_left]
  intro p hp1 hp2
  apply hne
  have hp0 : p 0 = x 0 := (OMA.N6_R50771.vertical_line_mem hxy0 hxy p).mp hp1.1
  have hp0' : p 0 = x' 0 := (OMA.N6_R50771.vertical_line_mem hxy0' hxy' p).mp hp2.1
  have hxx' : x 0 = x' 0 := hp0.symm.trans hp0'
  ext q
  rw [OMA.N6_R50771.vertical_line_mem hxy0 hxy q, OMA.N6_R50771.vertical_line_mem hxy0' hxy' q, hxx']
