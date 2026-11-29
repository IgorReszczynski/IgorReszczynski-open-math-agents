import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2
import Mathlib

-- READY step opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R2.H1 | PR 113009 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3sub

open QuotientGroup in
theorem lemSZ {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (J : Subgroup (G ⧸ K)) (hc : (Nat.card J).Coprime (Nat.card K)) :
    ∃ H : Subgroup G, H.map (QuotientGroup.mk' K) = J ∧ ∀ h ∈ H, h ∈ K → h = 1 := by
  classical
  set P : Subgroup G := J.comap (QuotientGroup.mk' K) with hP
  have hKP : K ≤ P := by
    intro k hk
    simp only [hP, Subgroup.mem_comap, QuotientGroup.mk'_apply]
    have : (k : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff k).2 hk
    rw [this]; exact J.one_mem
  let φ : P →* J := (QuotientGroup.mk' K).subgroupComap J
  have hφval : ∀ p : P, ((φ p : J) : G ⧸ K) = ((p : G) : G ⧸ K) := fun p => rfl
  have hφs : Function.Surjective φ := by
    intro j
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (j : G ⧸ K)
    refine ⟨⟨g, ?_⟩, ?_⟩
    · simp only [hP, Subgroup.mem_comap, QuotientGroup.mk'_apply]; rw [hg]; exact j.2
    · apply Subtype.ext; rw [hφval]; exact hg
  let N : Subgroup P := K.subgroupOf P
  have hker : φ.ker = N := by
    ext p
    simp only [MonoidHom.mem_ker, N, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      have : ((p : G) : G ⧸ K) = 1 := by
        rw [← hφval, h]; rfl
      exact (QuotientGroup.eq_one_iff _).1 this
    · intro h
      apply Subtype.ext
      have : ((p : G) : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff _).2 h
      rw [hφval, this]; rfl
  have : N.Normal := by rw [← hker]; infer_instance
  have hNcard : Nat.card N = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKP).toEquiv
  have hidx : N.index = Nat.card J := by
    rw [← hker, Subgroup.index]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφs).toEquiv
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hNcard, hidx]; exact hc.symm
  obtain ⟨H', hH'⟩ := Subgroup.exists_left_complement'_of_coprime hcop
  refine ⟨H'.map P.subtype, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨g, ⟨h, hh, rfl⟩, rfl⟩
      exact h.2
    · intro hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have hgP : g ∈ P := hy
      have hmem : (⟨g, hgP⟩ : P) ∈ H' ⊔ N := by rw [hH'.sup_eq_top]; trivial
      have h2 : (⟨g, hgP⟩ : P) ∈ ((H' ⊔ N : Subgroup P) : Set P) := hmem
      rw [Subgroup.mul_normal] at h2
      obtain ⟨h, hh, n, hn, hhn⟩ := h2
      refine ⟨(h : G), ⟨h, hh, rfl⟩, ?_⟩
      have hn' : (n : G) ∈ K := hn
      have : (g : G) = (h : G) * (n : G) := by
        have := congrArg Subtype.val hhn
        simpa using this.symm
      simp only [QuotientGroup.mk'_apply]
      rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hn', mul_one]
  · rintro g ⟨h, hh, rfl⟩ hK
    have h1 : h ∈ N := hK
    have h2 : h ∈ H' ⊓ N := ⟨hh, h1⟩
    rw [hH'.disjoint.eq_bot] at h2
    have : h = 1 := (Subgroup.mem_bot).1 h2
    simp [this]


theorem LB3sub_H1 : ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal] (n : ℕ),
    0 < n → (Nat.card K).Coprime n →
    {y : G ⧸ K | y ^ n = 1}.ncard ≤ {x : G | x ^ n = 1}.ncard ∧
    ∀ J : Subgroup (G ⧸ K), Nat.card J = n → ∃ H : Subgroup G, Nat.card H = n := by
  intro G _ _ K _ n hn hcop
  refine ⟨?_, ?_⟩
  · have hsub : {y : G ⧸ K | y ^ n = 1} ⊆ (QuotientGroup.mk : G → G ⧸ K) '' {x : G | x ^ n = 1} := by
      intro y hy
      have hy' : y ^ n = 1 := hy
      have hc : (Nat.card (Subgroup.zpowers y)).Coprime (Nat.card K) := by
        rw [Nat.card_zpowers]
        exact (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hy') hcop.symm)
      obtain ⟨H, hH, hH1⟩ := lemSZ K (Subgroup.zpowers y) hc
      have hyJ : y ∈ H.map (QuotientGroup.mk' K) := by rw [hH]; exact Subgroup.mem_zpowers y
      obtain ⟨h, hh, rfl⟩ := hyJ
      refine ⟨h, ?_, rfl⟩
      show h ^ n = 1
      apply hH1 _ (H.pow_mem hh n)
      have : ((h ^ n : G) : G ⧸ K) = 1 := by
        rw [QuotientGroup.mk_pow]; exact hy'
      exact (QuotientGroup.eq_one_iff _).1 this
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  · intro J hJ
    obtain ⟨H, hH, hH1⟩ := lemSZ K J (by rw [hJ]; exact hcop.symm)
    refine ⟨H, ?_⟩
    rw [← hJ]
    let g : H →* J := ((QuotientGroup.mk' K).comp H.subtype).codRestrict J (by
      intro x
      have : (QuotientGroup.mk' K) x.1 ∈ H.map (QuotientGroup.mk' K) := ⟨x.1, x.2, rfl⟩
      rw [hH] at this
      exact this)
    refine Nat.card_eq_of_bijective g ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      have hx' : (x : G) ∈ K := by
        have h1 : ((x : G) : G ⧸ K) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hx)
        exact (QuotientGroup.eq_one_iff _).1 h1
      have := hH1 _ x.2 hx'
      exact Subtype.ext this
    · intro j
      have : (j : G ⧸ K) ∈ H.map (QuotientGroup.mk' K) := by rw [hH]; exact j.2
      obtain ⟨h, hh, hhj⟩ := this
      exact ⟨⟨h, hh⟩, Subtype.ext hhj⟩


end LB3sub

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := LB3sub.LB3sub_H1
