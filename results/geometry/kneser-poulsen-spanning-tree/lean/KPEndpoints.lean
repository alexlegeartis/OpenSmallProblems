import KPShift
import Mathlib.Order.Preorder.Finite

namespace OSP.KP
open Set Filter
open scoped Topology
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma endpoint_new_edge (o : ι) (P Q : ι → E) (v : E) (a : ℝ)
    (ha : a∈shiftFeasible o P Q v) (hn : shiftFeasible o P Q v ∉ 𝓝 a) :
    ∃ i j, tight P (shift o P Q v a) i j ∧ ¬tight P Q i j := by
  by_contra! H
  apply hn (shiftFeasible_nhds o P Q v a ha ?_)
  intro i j
  by_cases ht : tight P (shift o P Q v a) i j
  · exact Or.inl (reach_iff_of_tight P Q o i j (H i j ht))
  · exact Or.inr (lt_of_le_of_ne (ha i j) ht)

theorem feasible_endpoints (o j : ι) (P Q : ι → E) (hq : contraction P Q) (v : E)
    (hv : v≠0) (hj : ¬reach P Q o j) :
    ∃ a b : ℝ, a<0 ∧ 0<b ∧ a∈shiftFeasible o P Q v ∧ b∈shiftFeasible o P Q v ∧
      (∃ i j, tight P (shift o P Q v a) i j ∧ ¬tight P Q i j) ∧
      (∃ i j, tight P (shift o P Q v b) i j ∧ ¬tight P Q i j) := by
  let S := shiftFeasible o P Q v
  have hS := shiftFeasible_compact o j P Q v hv hj
  have hzN := zero_shiftFeasible_nhds o P Q v hq
  have hn : S.Nonempty := ⟨0, mem_of_mem_nhds hzN⟩
  obtain ⟨a,ha⟩ := hS.exists_isLeast hn
  obtain ⟨b,hb⟩ := hS.exists_isGreatest hn
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hzN
  have hza : a<0 := (ha.2 (hsub ⟨by linarith,by linarith⟩ : l/2∈S)).trans_lt (by linarith)
  have hzb : 0<b := (show 0<u/2 by linarith).trans_le (hb.2 (hsub ⟨by linarith,by linarith⟩ : u/2∈S))
  have haN : S∉𝓝 a := by
    intro hn
    obtain ⟨x,y,⟨hx,hy⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    have he := ha.2 (hh ⟨by linarith,by linarith⟩ : (x+a)/2 ∈ S)
    linarith
  have hbN : S∉𝓝 b := by
    intro hn
    obtain ⟨x,y,⟨hx,hy⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    have he := hb.2 (hh ⟨by linarith,by linarith⟩ : (b+y)/2 ∈ S)
    linarith
  exact ⟨a,b,hza,hzb,ha.1,hb.1,endpoint_new_edge _ _ _ _ _ ha.1 haN,
    endpoint_new_edge _ _ _ _ _ hb.1 hbN⟩

theorem extreme_iff_tightConnected [Nontrivial E] (o : ι) (P Q : ι → E)
    (hq : Q∈anchored o P) : midpointExtreme (anchored o P) Q ↔ tightConnected P Q o := by
  classical
  refine ⟨?_,tightConnected_extreme o P Q hq⟩
  intro hE
  by_contra! hd
  change ¬ (∀ j, reach P Q o j) at hd
  push_neg at hd
  obtain ⟨j,hj⟩ := hd
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (zero_shiftFeasible_nhds o P Q v hq.2)
  let r := min (-l) u /2
  have hr : 0<r := div_pos (lt_min (neg_pos.mpr hl) hu) (by norm_num)
  have hrL := min_le_left (-l) u
  have hrU := min_le_right (-l) u
  have hU : shift o P Q v r∈anchored o P :=
    ⟨(shift_anchor _ _ _ _ _).trans hq.1, hsub ⟨by linarith,by dsimp [r]; linarith⟩⟩
  have hV : shift o P Q v (-r)∈anchored o P :=
    ⟨(shift_anchor _ _ _ _ _).trans hq.1, hsub ⟨by dsimp [r]; linarith,by linarith⟩⟩
  have eq : (1/2:ℝ) • (shift o P Q v r+shift o P Q v (-r))=Q := by
    rw [smul_add,shift_mid _ _ _ _ _ _ _ _ (by norm_num),show (1/2:ℝ)*r+1/2*(-r)=0 by ring,shift_zero]
  have hh := congrFun (hE.2 _ hU _ hV eq) j
  simp only [shift,if_neg hj,add_right_inj,neg_smul] at hh
  have h0 : (2*r) • v=0 := by
    rw [two_mul,add_smul]
    calc
      r • v + r • v = -(r • v)+r • v := congrArg (fun t : E => t+r • v) hh
      _ = 0 := neg_add_cancel _
  exact hv ((smul_eq_zero.mp h0).resolve_left (by positivity))

open Classical in
def tightPairs (P Q : ι → E) : Finset (ι×ι) :=
  Finset.univ.filter (fun ij => tight P Q ij.1 ij.2)

lemma tightPairs_grow (o : ι) (P Q : ι → E) (v : E) (a : ℝ)
    (h : ∃ i j, tight P (shift o P Q v a) i j ∧ ¬tight P Q i j) :
    (tightPairs P Q).card < (tightPairs P (shift o P Q v a)).card := by
  classical
  obtain ⟨i,j,hij,hij'⟩ := h
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [tightPairs,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact shift_tight _ _ _ _ _ _ _ hx
  · intro he
    have hh : (i,j)∈tightPairs P (shift o P Q v a) := by simp [tightPairs,hij]
    rw [←he] at hh
    simpa [tightPairs,hij'] using hh

theorem connected_min_for_concave [Nontrivial E] (o : ι) (P Q : ι → E)
    (hq : Q∈anchored o P) (F : (ι→E)→ℝ) (hF : ConcaveOn ℝ (anchored o P) F) :
    ∃ T∈anchored o P, tightConnected P T o ∧ F T≤F Q := by
  classical
  let S : Set ℕ := (fun T => (tightPairs P T).card) '' {T | T∈anchored o P ∧ F T≤F Q}
  have hs : S.Nonempty := ⟨_,⟨Q,⟨hq,le_rfl⟩,rfl⟩⟩
  have hfin : S.Finite := (Set.finite_Iic (Fintype.card (ι×ι))).subset (by
    rintro _ ⟨T,_,rfl⟩
    exact Finset.card_le_univ _)
  obtain ⟨n,hn,hmax⟩ := Set.exists_max_image S id hfin hs
  obtain ⟨T,hT,rfl⟩ := hn
  have ht₁ : T∈anchored o P := hT.1
  have ht₂ : F T≤F Q := hT.2
  refine ⟨T,ht₁,?_,ht₂⟩
  by_contra! hnc
  change ¬ (∀ j, reach P T o j) at hnc
  push_neg at hnc
  obtain ⟨j,hj⟩ := hnc
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  obtain ⟨a,b,ha,hb,haf,hbf,hae,hbe⟩ := feasible_endpoints o j P T ht₁.2 v hv hj
  let x := b/(b-a)
  let y := -a/(b-a)
  have hba : 0<b-a := by linarith
  have hx : 0<x := div_pos hb hba
  have hy : 0<y := div_pos (by linarith) hba
  have hxy : x+y=1 := by dsimp [x,y]; rw [←add_div]; field_simp; ring
  have he : x*a+y*b=0 := by dsimp [x,y]; field_simp; ring
  have haT : shift o P T v a∈anchored o P := ⟨(shift_anchor _ _ _ _ _).trans ht₁.1,haf⟩
  have hbT : shift o P T v b∈anchored o P := ⟨(shift_anchor _ _ _ _ _).trans ht₁.1,hbf⟩
  have hc := hF.2 haT hbT hx.le hy.le hxy
  rw [shift_mid _ _ _ _ _ _ _ _ hxy,he,shift_zero] at hc
  change x*F (shift o P T v a)+y*F (shift o P T v b) ≤ F T at hc
  have hchoice : F (shift o P T v a)≤F T ∨ F (shift o P T v b)≤F T := by
    by_contra! hbad
    nlinarith [mul_pos hx (sub_pos.mpr hbad.1),mul_pos hy (sub_pos.mpr hbad.2),
      congrArg (fun w : ℝ => w * F T) hxy]
  rcases hchoice with h | h
  · have hh := hmax _ ⟨_,⟨haT,h.trans ht₂⟩,rfl⟩
    exact (not_lt_of_ge hh) (tightPairs_grow _ _ _ _ _ hae)
  · have hh := hmax _ ⟨_,⟨hbT,h.trans ht₂⟩,rfl⟩
    exact (not_lt_of_ge hh) (tightPairs_grow _ _ _ _ _ hbe)

#print axioms extreme_iff_tightConnected
#print axioms connected_min_for_concave
end
end OSP.KP
