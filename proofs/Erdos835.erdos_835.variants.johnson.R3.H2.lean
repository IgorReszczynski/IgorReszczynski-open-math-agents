import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R3
import Mathlib

-- READY step Erdos835.erdos_835.variants.johnson.R3.H2 | PR 18121 | by R1 (claude-code, claude-opus-5-5)

open Polynomial

namespace R1Redei

open Polynomial

/-- A split polynomial X^p + g over ZMod p with 2 deg g < p and g' nonzero has distinct roots. -/
theorem key (p : ℕ) [Fact p.Prime] (M : Multiset (ZMod p)) (g : Polynomial (ZMod p))
    (hcard : Multiset.card M = p) (hdeg : 2 * g.natDegree < p) (hg' : derivative g ≠ 0)
    (hP : (M.map (fun c => X - C c)).prod = X ^ p + g) : M.Nodup := by
  classical
  set P := (M.map (fun c => X - C c)).prod with hPdef
  have hroots : P.roots = M := roots_multiset_prod_X_sub_C M
  have hder : derivative P = derivative g := by
    rw [hP, derivative_add, derivative_X_pow]
    simp
  have hE : M - M.dedup ≤ (derivative g).roots := by
    rw [Multiset.le_iff_count]
    intro c
    rw [Multiset.count_sub, Multiset.count_dedup, count_roots]
    have h1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero P c
      (by rw [hder]; exact hg')
    rw [hder, ← count_roots, hroots] at h1
    split_ifs with hc
    · omega
    · rw [Multiset.count_eq_zero.mpr hc]
      exact Nat.zero_le _
  have hE2 : Multiset.card M - Multiset.card M.dedup ≤ (derivative g).natDegree := by
    have := (Multiset.card_le_card hE).trans (card_roots' _)
    rwa [Multiset.card_sub (Multiset.dedup_le M)] at this
  have hdg := natDegree_derivative_le g
  have hdm : Multiset.card M.dedup ≤ Multiset.card M := Multiset.card_le_card (Multiset.dedup_le M)
  have nodup_of : Multiset.card M ≤ Multiset.card M.dedup → M.Nodup := by
    intro h
    have : M.dedup = M := Multiset.eq_of_le_of_card_le (Multiset.dedup_le M) h
    rw [← this]
    exact Multiset.nodup_dedup M
  by_cases hXg : X + g = 0
  · have hgX : g = -X := eq_neg_of_add_eq_zero_right hXg
    have h0 : (derivative g).natDegree = 0 := by
      rw [hgX]
      simp
    exact nodup_of (by omega)
  · exfalso
    have hsub : M.dedup ≤ (X + g).roots := by
      rw [Multiset.le_iff_subset (Multiset.nodup_dedup M)]
      intro c hc
      rw [Multiset.mem_dedup] at hc
      rw [mem_roots hXg]
      show (X + g).eval c = 0
      rw [eval_add, eval_X]
      have hc' : c ∈ P.roots := by rw [hroots]; exact hc
      have h0 : P.eval c = 0 := (mem_roots'.mp hc').2
      rw [hP, eval_add, eval_pow, eval_X, ZMod.pow_card] at h0
      exact h0
    have hs := (Multiset.card_le_card hsub).trans (card_roots' _)
    have hgpos : 1 ≤ g.natDegree := by
      by_contra h0
      have : g.natDegree = 0 := by omega
      exact hg' (derivative_of_natDegree_zero this)
    have hXgdeg : (X + g).natDegree ≤ g.natDegree := by
      have := natDegree_add_le (X : Polynomial (ZMod p)) g
      rw [natDegree_X, max_eq_right hgpos] at this
      exact this
    omega

end R1Redei

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R3.H2 := by
  intro p hp _ n D hD f g hdeg hg' hP
  have := Fact.mk hp
  have hM : (∏ a ∈ D, (X - C (f a))) = ((D.val.map f).map (fun c => X - C c)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hnd := R1Redei.key p (D.val.map f) g (by rw [Multiset.card_map]; exact hD) hdeg hg'
    (by rw [← hM]; exact hP)
  intro x hx y hy hxy
  exact (Multiset.nodup_map_iff_inj_on D.nodup).mp hnd x hx y hy hxy
