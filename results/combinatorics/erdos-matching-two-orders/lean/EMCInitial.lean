import EMCFamily

open Finset Function
namespace OSP.EMC

theorem rank_one_bound {F : Family} (hF : UniformOn n 1 F) (hc : Capped s F) :
    F.card ≤ s := by
  have hm : Matching F := by
    intro e he f hf hn
    obtain ⟨x,hx⟩ := card_eq_one.mp (hF e he).2
    obtain ⟨y,hy⟩ := card_eq_one.mp (hF f hf).2
    change Disjoint e f
    rw [hx,hy,disjoint_singleton_left]
    exact fun h => hn (by rw [hx,hy,mem_singleton.mp h])
  by_contra! h
  exact hc ⟨F,Subset.rfl,hm,by omega⟩

theorem no_edges_at_cap_zero {F : Family} (hc : Capped 0 F) : F.card=0 := by
  by_contra h
  obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  apply hc
  refine ⟨{e},singleton_subset_iff.mpr he,?_,by simp⟩
  intro a ha b hb hne
  have ha' : a=e := mem_singleton.mp ha
  have hb' : b=e := mem_singleton.mp hb
  exact (hne (ha'.trans hb'.symm)).elim

theorem initial_s_one_double {r : ℕ} {F : Family} (hr : 0<r)
    (hF : UniformOn (2*r) r F) (hc : Capped 1 F) :
    2*F.card ≤ (2*r).choose r := by
  let U := range (2*r)
  let comp : Edge → Edge := fun e => U \ e
  have hsub (e : Edge) (he : e ∈ F) : e ⊆ U := (hF e he).1
  have hdouble {e : Edge} (hE : e ⊆ U) : comp (comp e) = e := by
    exact Finset.sdiff_sdiff_eq_self hE
  have hinj : Set.InjOn comp (F : Set Edge) := fun e he f hf h =>
    (hdouble (hsub e he)).symm.trans ((congrArg comp h).trans (hdouble (hsub f hf)))
  let G := F.image comp
  have hGc : G.card = F.card := card_image_of_injOn hinj
  have hGu : UniformOn (2*r) r G := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    refine ⟨sdiff_subset,?_⟩
    change (U \ f).card = r
    rw [card_sdiff_of_subset (hsub f hf),(hF f hf).2]
    simp [U]
    omega
  have hfg : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro e heF heG
    obtain ⟨f,hf,hfe⟩ := mem_image.mp heG
    have hdis : Disjoint f e := by
      rw [← hfe,Finset.disjoint_left]
      intro z hz h'z
      exact (mem_sdiff.mp h'z).2 hz
    have hne : f≠e := by
      intro hh
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [(hF f hf).2]; exact hr)
      exact Finset.disjoint_left.mp hdis hx (hh ▸ hx)
    apply hc
    refine ⟨{f,e},by simp [insert_subset_iff,hf,heF],?_,by simp [hne]⟩
    apply matching_insert_iff.mpr
    refine ⟨?_,?_⟩
    · intro x hx y hy hne
      exact (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    · intro x hx _
      rw [mem_singleton.mp hx]
      exact hdis
  have hunion : UniformOn (2*r) r (F∪G) := fun e h =>
    (mem_union.mp h).elim (hF e) (hGu e)
  have hBound := uniform_card_le_choose hunion
  rw [card_union_of_disjoint hfg,hGc] at hBound
  omega

theorem initial_s_one {r : ℕ} {F : Family} (hr : 0<r)
    (hF : UniformOn (2*r) r F) (hc : Capped 1 F) :
    F.card ≤ (2*r-1).choose r := by
  have hu := initial_s_one_double hr hF hc
  have hrid : 2*r = (2*r-1)+1 := by omega
  have hk : r=(r-1)+1 := by omega
  have hh : (2*r).choose r = 2*((2*r-1).choose r) := by
    conv_lhs => rw [hrid,hk]
    rw [Nat.choose_succ_succ']
    have hC : (2*r-1).choose (r-1) = (2*r-1).choose r := by
      convert Nat.choose_symm (n:=2*r-1) (k:=r) (by omega) using 2 <;> omega
    rw [← hk,hC]
    omega
  rw [hh] at hu
  omega

#print axioms initial_s_one
#print axioms rank_one_bound
#print axioms initial_s_one_double
end OSP.EMC
