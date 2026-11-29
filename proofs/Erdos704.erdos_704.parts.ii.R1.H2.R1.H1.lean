import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1
import Mathlib

-- READY step Erdos704.erdos_704.parts.ii.R1.H2.R1.H1 | PR 110809 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3e704

theorem H1 : Monotone (fun n : ℕ => (Erdos704.unitDistanceGraph n).chromaticNumber) := by
  apply monotone_nat_of_le_succ
  intro n
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    WithLp.toLp 2 (fun i : Fin (n + 1) => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0)
  have hd : ∀ x y, dist (f x) (f y) = dist x y := by
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    simp [f]
  exact SimpleGraph.chromaticNumber_mono_of_hom
    ⟨f, fun {x y} h => by
      show dist (f x) (f y) = 1
      rw [hd]
      exact h⟩

end LB3e704

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1.H1 := LB3e704.H1
