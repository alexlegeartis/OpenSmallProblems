import BorsukSevenSmallWeightTable
open scoped BigOperators
namespace OSP.Borsuk.ThickCertificate

def smallQlo (i : Fin 14) : Rat := 1-7*p0 i
def smallBoxesFor (i : Fin 14) : List SmallWeightBox := smallWeightBoxes.filter (fun x=>x.band==i)
def qCoverOK (i : Fin 14) : Bool :=
  if p0 i≤1/8 then true else
    !(smallBoxesFor i).isEmpty &&
    decide (intervalChain (smallQlo i) ((smallBoxesFor i).map (fun x=>(x.ql,x.qh)))=some (1/8))

theorem qCoverCheck : (List.finRange 14).all qCoverOK = true := by decide +kernel

theorem select_small_weight_box (i : Fin 14) {q p : ℝ} (hP : p<(p0 i:ℝ))
    (hp₀ : 1/8≤p) (hq₀ : 1-7*p≤q) (hq₁ : q≤1/8) :
    ∃ x∈smallWeightBoxes, x.band=i ∧ (x.ql:ℝ)≤q ∧ q≤x.qh := by
  have hP' : (1/8:Rat)<p0 i := by
    have h0 : ((1/8:Rat):ℝ)<p0 i := by push_cast; exact hp₀.trans_lt hP
    exact_mod_cast h0
  have h := List.all_eq_true.mp qCoverCheck i (List.mem_finRange i)
  simp only [qCoverOK,if_neg (not_le.mpr hP'),Bool.and_eq_true,Bool.not_eq_true,decide_eq_true_eq] at h
  obtain ⟨hne,hc⟩ := h
  have hqA : ((smallQlo i:Rat):ℝ)≤q := by
    unfold smallQlo
    push_cast
    linarith only [hP,hq₀]
  have hy : (smallBoxesFor i).map (fun x=>(x.ql,x.qh))≠[] := by
    intro e
    have hh := List.map_eq_nil_iff.mp e
    simp [hh] at hne
  have hqB : q≤((1/8:Rat):ℝ) := by push_cast; exact hq₁
  obtain ⟨ab,hab,hl,hu⟩ := select_interval_inclusive hc hy hqA hqB
  obtain ⟨box,hb,rfl⟩ := List.mem_map.mp hab
  have hm := List.mem_filter.mp hb
  exact ⟨box,hm.1,beq_iff_eq.mp hm.2,hl,hu⟩

theorem global_small_weight_bounds {w : Fin 8 → ℝ} {i : Fin 8}
    (hW : ∑ j,w j=1) (hm : ∀ j,w i≤w j) (hp : ∀ j,w j≤w 0) :
    1/8≤w 0 ∧ w i≤1/8 ∧ 1-7*w 0≤w i ∧ (1-w i)/7≤w 0 := by
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hp j)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hm j)
  have h₃ := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>hp j)
  have H := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) w (Finset.mem_univ i)
  rw [hW] at H
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at h₃
  norm_num [hW,nsmul_eq_mul] at h₁ h₂ h₃
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₂]
  constructor
  · linarith only [h₃,H]
  · linarith only [h₃,H]

#print axioms select_small_weight_box
#print axioms global_small_weight_bounds
end OSP.Borsuk.ThickCertificate
