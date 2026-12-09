import BorsukSevenThickCapJoin
open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

noncomputable def realHeightEnvelope (R t B s : ℝ) : ℝ :=
  2*R^2+2*t*(1/(2*R)-R)+2*(17/200)*B*s

theorem real_height_data {box : ThickBox} (hx : box∈boxes) :
    (651/1000:ℝ)≤box.r ∧ (box.R:ℝ)≤6576/10000 ∧
    (box.U:ℝ)≤49/100 ∧ 0<(box.T:ℝ) ∧ (box.T:ℝ)≤box.U ∧
    0≤(box.b:ℝ) ∧ (box.R:ℝ)^2-(1/(2*(box.R:ℝ))-(box.R:ℝ))^2≤(box.b:ℝ)^2 ∧
    0<(box.s:ℝ) ∧ 0<(box.su:ℝ) ∧
    (box.R:ℝ)^2-(box.T:ℝ)^2≤(box.s:ℝ)^2 ∧ (box.R:ℝ)^2-(box.U:ℝ)^2≤(box.su:ℝ)^2 ∧
    (17/200:ℝ)*box.b*box.T≤(1/(2*(box.R:ℝ))-(box.R:ℝ))*box.s ∧
    (17/200:ℝ)*box.b*box.U≤(1/(2*(box.R:ℝ))-(box.R:ℝ))*box.su ∧
    realHeightEnvelope box.R box.T box.b box.s≤99999/100000 ∧
    2*(box.R:ℝ)^2-2*(box.T:ℝ)*box.U+2*(box.s:ℝ)*box.su≤99999/100000 := by
  have h := List.all_eq_true.mp height_check box hx
  unfold heightOK at h
  obtain ⟨hr,hR,hU,hs,hsu,htSlope,huSlope,hEnv,hJoin⟩ := of_decide_eq_true h
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,_,hT,hTU,_,_,_,_,_,_,hB,hBs,_,hS,_,hSu,_⟩ := of_decide_eq_true hk
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := (Rat.cast_le (K:=ℝ)).2 hr
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K:=ℝ)).2 hR
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K:=ℝ)).2 hU
    push_cast at h
    exact h
  · exact_mod_cast hT
  · exact_mod_cast hTU
  · exact_mod_cast hB
  · exact_mod_cast hBs
  · exact_mod_cast hs
  · exact_mod_cast hsu
  · exact_mod_cast hS
  · exact_mod_cast hSu
  · have h := (Rat.cast_le (K:=ℝ)).2 htSlope
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K:=ℝ)).2 huSlope
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K:=ℝ)).2 hEnv
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K:=ℝ)).2 hJoin
    push_cast at h
    exact h

theorem box_b_nonneg_le {r : ℝ} (hr : 651/1000≤r) (hR : r≤6576/10000) :
    0≤1/(2*r)-r ∧ 1/(2*r)-r≤1171/10000 := by
  have hden : 0<2*r := by linarith only [hr]
  have hn : 0≤r := by linarith only [hr]
  have hrr := (sq_le_sq₀ hn (by norm_num : (0:ℝ)≤6576/10000)).2 hR
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hden).2 (by nlinarith only [hrr])),?_⟩
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2*(651/1000)) (show 2*(651/1000:ℝ)≤2*r by linarith only [hr])
  have h' := (show (1:ℝ)/(2*(651/1000)) = 500/651 by norm_num) ▸ h
  linarith only [h',hr]

theorem rim_monotone {r R : ℝ} (hr : 0<r) (hR : r≤R) :
    r^2-(1/(2*r)-r)^2≤R^2-(1/(2*R)-R)^2 := by
  have hr2 : 0<2*r := by positivity
  have hR0 := hr.trans_le hR
  have hR2 : 0<2*R := by positivity
  have hInv := one_div_le_one_div_of_le hr2 (show 2*r≤2*R by linarith only [hR])
  have hp := (sq_le_sq₀ (by positivity : 0≤1/(2*R)) (by positivity : 0≤1/(2*r))).2 hInv
  have h1 (x : ℝ) (h : x≠0) : x^2-(1/(2*x)-x)^2=1-(1/(2*x))^2 := by
    field_simp
    <;> ring
  rw [h1 r hr.ne',h1 R hR0.ne']
  linarith only [hp]

theorem box_height_bridges {box : ThickBox} (hx : box∈boxes)
    {e x : E7} (he : ‖e‖=1) {r b B : ℝ}
    (hr : (box.r:ℝ)≤r) (hR : r≤box.R) (hN : ‖x‖≤r)
    (hb : b=1/(2*r)-r) (hB : B^2=r^2-b^2) (hB0 : 0≤B)
    (hH : 0≤⟪e,x⟫) :
    let A := ⟪e,x⟫
    let s := ‖radialHorizontal e x‖
    let f := ‖x‖^2+r^2+2*A*b+2*(17/200)*s*B
    (A≤box.T → f≤99999/100000) ∧
    (A≤box.U → 99999/100000<f → r^2-‖x‖^2≤realHeightEnvelope box.R box.U box.b box.su-1+1/100000) := by
  obtain ⟨hr₀,hR₀,hU,hT,hTU,hB₀,hBR,hsT,hsU,hST,hSU,hslopeT,hslopeU,hEnv,hJoin⟩ := real_height_data hx
  have hr1 := hr₀.trans hr
  have hr2 : 0<r := by linarith only [hr1]
  have hnorm := (sq_le_sq₀ (norm_nonneg _) hr2.le).2 hN
  have hsum := radial_horizontal_norm_sq (x:=x) he
  have H (t s : ℝ) (ht : ⟪e,x⟫≤t) (htU : t≤49/100)
      (hs : 0<s) (hS : (box.R:ℝ)^2-t^2≤s^2)
      (hsl : (17/200:ℝ)*box.b*t≤(1/(2*(box.R:ℝ))-(box.R:ℝ))*s) :=
    middle_radius_height_envelope (S:=‖radialHorizontal e x‖) (L:=‖x‖^2) hr1 hR hR₀ hH ht htU
      (by linarith only [hsum]) hnorm (norm_nonneg _) hb hB hB0 hB₀ hBR hs hS hsl
  dsimp
  constructor
  · intro ht
    have hh := H box.T box.s ht (hTU.trans hU) hsT hST hslopeT
    simp only [radialHorizontal_apply] at hh
    unfold realHeightEnvelope at hEnv
    linarith only [hh,hEnv,hnorm]
  · intro ht hf
    have hh := H box.U box.su ht hU hsU hSU hslopeU
    simp only [radialHorizontal_apply] at hh
    unfold realHeightEnvelope
    linarith only [hh,hf]

#print axioms real_height_data
#print axioms rim_monotone
#print axioms box_height_bridges
end OSP.Borsuk.ThickCertificate
