import BorsukSevenSmallWeightCoverage
open scoped BigOperators
namespace OSP.Borsuk.ThickCertificate
open BorsukSevenWidthSimplex (centeredEnergy)

theorem small_weight_gap {box : SmallWeightBox} (hx : box∈smallWeightBoxes)
    {q p q₂ l u A : ℝ} {d e : Fin 7 → ℝ}
    (hqL : (box.ql:ℝ)≤q) (hqH : q≤box.qh)
    (hp₀ : 1/8≤p) (hpH : p≤box.ph) (hpq : (1-q)/7≤p)
    (hl : l≤box.ell) (hp : p≤l) (hPl : p≤1)
    (hq₂₀ : q≤q₂) (hq₂₁ : 1-q-6*p≤q₂) (hq₂₂ : q₂≤l)
    (hu₀ : 0≤u) (hu₁ : u≤box.u) (hA₀ : 0≤A) (hA₁ : A≤box.ub)
    (hd₀ : ∀ i,0≤d i) (he₀ : ∀ i,0≤e i)
    (hd : ∑ i,d i≤A*(l-p)/q)
    (he : ∑ i,e i≤(1-p)/q*u+A*(l-p)/q) :
    2*centeredEnergy (Fin.cases 0 (fun j=>-u-d j+e j) : Fin 8 → ℝ) <
      1-Real.sqrt ((l/q-1)*(l/q₂-1)) := by
  have h := List.all_eq_true.mp all_small_box_envelopes box hx
  simp only [smallBoxEnvelopeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hql,hq2,hqe,hq2max,hpmin,_,_,huMax,hV,hAM,hUM⟩,h0⟩,h1⟩ := h
  have hqL0 : (0:ℝ)<box.ql := by exact_mod_cast hql
  have hq0 := hqL0.trans_le hqL
  have hq₂0 := hq0.trans_le hq₂₀
  have hqLB : (0:ℝ)<box.q2 := hqL0.trans_le (by exact_mod_cast hq2)
  have hqCut : (box.q2:ℝ)≤q₂ := by
    have H : (box.q2:ℝ)≤max (box.ql:ℝ) (1-(box.qh:ℝ)-6*box.ph) := by exact_mod_cast hq2max
    exact H.trans (max_le (hqL.trans hq₂₀) ((by linarith only [hqH,hpH] :
      1-(box.qh:ℝ)-6*box.ph≤1-q-6*p).trans hq₂₁))
  have hpL : (box.pl:ℝ)≤p := by
    have H : (box.pl:ℝ)≤max (1/8) ((1-(box.qh:ℝ))/7) := by
      have h := (Rat.cast_le (K:=ℝ)).2 hpmin
      push_cast at h
      exact h
    exact H.trans (max_le hp₀ ((by linarith only [hqH] :
      (1-(box.qh:ℝ))/7≤(1-q)/7).trans hpq))
  have hl0 : 0≤l := by linarith only [hp₀,hp]
  have hlq : 0≤l/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq0).2 (by linarith only [hq₂₀,hq₂₂]))
  have hlq₂ : 0≤l/q₂-1 := sub_nonneg.mpr ((le_div_iff₀ hq₂0).2 (by simpa using hq₂₂))
  have hUle : (l/q-1)*(l/q₂-1)≤(box.U:ℝ) := by
    unfold SmallWeightBox.U
    push_cast
    have ha := sub_le_sub_right ((div_le_div_of_nonneg_left hl0 hqL0 hqL).trans
      (div_le_div_of_nonneg_right hl hqL0.le)) 1
    have hb := sub_le_sub_right ((div_le_div_of_nonneg_left hl0 hqLB hqCut).trans
      (div_le_div_of_nonneg_right hl hqLB.le)) 1
    exact mul_le_mul ha hb hlq₂ (hlq.trans ha)
  have hVpos : (0:ℝ)<box.V := by exact_mod_cast hV
  have hApos : (0:ℝ)≤box.A := by exact_mod_cast hAM
  have hAreal : (1-p)/q≤(box.A:ℝ) := by
    unfold SmallWeightBox.A
    push_cast
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hPl) hqL0 hqL).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left hpL 1) hqL0.le)
  have hvreal : A*(l-p)/q≤(box.V:ℝ) := by
    unfold SmallWeightBox.V
    push_cast
    have hnum := mul_le_mul hA₁ (show l-p≤(box.ell:ℝ)-box.pl by linarith only [hl,hpL])
      (sub_nonneg.mpr hp) (hA₀.trans hA₁)
    exact (div_le_div_of_nonneg_left (mul_nonneg hA₀ (sub_nonneg.mpr hp)) hqL0 hqL).trans
      (div_le_div_of_nonneg_right hnum hqL0.le)
  have hX : 0<(box.A:ℝ)*u+box.V := add_pos_of_nonneg_of_pos (mul_nonneg hApos hu₀) hVpos
  have hUreal : (0:ℝ)≤box.U := by exact_mod_cast hUM
  have hureal : (0:ℝ)<box.u := by exact_mod_cast huMax
  have hVx := BorsukEightCoarseCheck.all_vertices_at h0 h1 hureal hUM hu₀ hu₁
  exact (BorsukEightWidthAssembly.centered_width hVpos hX hd₀ he₀ (hd.trans hvreal)
    (he.trans (add_le_add (mul_le_mul_of_nonneg_right hAreal hu₀) hvreal)) hVx).trans_le
    (sub_le_sub_left (Real.sqrt_le_sqrt hUle) 1)

#print axioms small_weight_gap
end OSP.Borsuk.ThickCertificate
