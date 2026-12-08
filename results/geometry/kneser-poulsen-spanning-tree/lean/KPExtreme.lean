import KPSpanningTree
import Mathlib.Analysis.Convex.Extreme
namespace OSP.KP
open Set
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma midpointExtreme_iff_mem_extremePoints (C : Set (ι→E)) (hc : Convex ℝ C) (Q : ι→E) :
    midpointExtreme C Q ↔ Q∈C.extremePoints ℝ := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hQ,hM⟩
    refine ⟨hQ,?_⟩
    intro U hU V hV h
    obtain ⟨a,b,ha,hb,hab,hQ'⟩ := h
    let r := min a b /2
    have hr : 0<r := div_pos (lt_min ha hb) (by norm_num)
    have hra : r≤a := by dsimp [r]; linarith [min_le_left a b]
    have hrb : r≤b := by dsimp [r]; linarith [min_le_right a b]
    let L := (a+r) • U + (b-r) • V
    let R := (a-r) • U + (b+r) • V
    have hL : L∈C := hc hU hV (by linarith) (by linarith) (by linarith)
    have hR : R∈C := hc hU hV (by linarith) (by linarith) (by linarith)
    have hMid : (1/2:ℝ) • (L+R)=Q := by
      rw [←hQ']
      dsimp [L,R]
      module
    have heq := hM L hL R hR hMid
    have he : (2*r) • (U-V) = L-R := by dsimp [L,R]; module
    have huv : U=V := sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [he,heq,sub_self])).resolve_left (by positivity)
    have hu : Q=U := by rw [←hQ',←huv,←add_smul,hab,one_smul]
    exact ⟨hu.symm,huv.symm.trans hu.symm⟩
  · rintro ⟨hQ,hE⟩
    refine ⟨hQ,?_⟩
    intro U hU V hV he
    have h : Q∈openSegment ℝ U V := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by rwa [←smul_add]⟩
    obtain ⟨hu,hv⟩ := hE U hU V hV h
    exact hu.trans hv.symm

theorem kp_mathematical_extreme_iff_connected [Nontrivial E] (o : ι) (P Q : ι→E)
    (hq : Q∈anchored o P) : Q∈(anchored o P).extremePoints ℝ ↔ (tightGraph P Q).Connected :=
  (midpointExtreme_iff_mem_extremePoints _ (anchored_convex o P) Q).symm.trans
    (extreme_iff_connected_graph o P Q hq)

#print axioms kp_mathematical_extreme_iff_connected
end
end OSP.KP
