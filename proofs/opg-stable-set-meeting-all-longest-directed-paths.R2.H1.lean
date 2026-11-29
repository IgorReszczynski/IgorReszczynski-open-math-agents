import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2

-- Step opg-stable-set-meeting-all-longest-directed-paths.R2.H1: hypothesis H1 of reduction opg-stable-set-meeting-all-longest-directed-paths.R2
-- Credit: @IgorReszczynski
-- Acyclic case: the sources form a stable set, and every longest directed path starts at a source.

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

theorem OMA.solution : OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1 := by
  intro N D hacyc
  refine ⟨{v | ∀ u, ¬ D.Adj u v}, ?_, ?_⟩
  · intro u _ v hv _ h
    exact hv u h
  · intro n p hp hmax
    refine ⟨0, ?_⟩
    intro u hu
    have reach : ∀ k (hk : k < n + 1), Relation.ReflTransGen D.Adj (p 0) (p ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).tail ?_
        exact hp.2 ⟨k, by omega⟩
    by_cases hmem : u ∈ Set.range p
    · obtain ⟨j, rfl⟩ := hmem
      exact hacyc (p j) (Relation.TransGen.head' hu (reach j.1 j.2))
    · have hq : IsDirectedPath D (Fin.cons u p : Fin (n + 2) → Fin N) := by
        refine ⟨Fin.cons_injective_iff.mpr ⟨hmem, hp.1⟩, ?_⟩
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using hu
        · have := hp.2 k
          simpa [← Fin.succ_castSucc] using this
      have := hmax (n + 1) _ hq
      omega
