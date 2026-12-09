import AxialityBodyCaps
namespace OSP.Axiality
open MeasureTheory
open scoped ENNReal

/-- Goenka, Moore, Sun and White, Pacific J. Math. 341 (2026), p. 280,
constraint (8) and the preceding proof, on reflection through CF. -/
def GoenkaHorizontal : Prop :=
  ∀ (S : ℝ) (K : Set Point), 0≤S → S≤1 → Convex ℝ K → IsCompact K →
    hexChartClosed S⊆K → VertexSupports S K →
    3*horizontal (measuredCaps S K) ≤ (volume (K∩flipY ⁻¹' K)).toReal

lemma axis_horizontal_eq : axisMirrorAt (0,0) (1,0) = flipY := by
  funext p
  rw [flipY_coords]
  apply Prod.ext <;> simp [axisMirrorAt,axisMirror,dot2,smul_eq_mul] <;> ring

lemma axis_vertical_eq (c : ℝ) : axisMirrorAt (c,0) (0,1) = xReflection c := by
  funext p
  apply Prod.ext <;> simp [axisMirrorAt,axisMirror,dot2,xReflection,smul_eq_mul] <;> ring

lemma diagChart_flipY (a b : ℝ) (p : Point) :
    diagChart a b (0,0) (flipY p) = flipY (diagChart a b (0,0) p) := by
  simp [diagChart,flipY_coords]

lemma diagonal_reflection_pull {L H : ℝ} (hL : 0<L) (hH : H≠0)
    {K : Set Point} (hK : MeasurableSet K)
    {g h : Point → Point} (hh : Measurable h)
    (hCom : ∀ p, diagChart L H (0,0) (g p)=h (diagChart L H (0,0) p)) :
    let Q := diagChart L H (0,0) ⁻¹' K
    (volume (Q∩g ⁻¹' Q)).toReal=(L*|H|)⁻¹*(volume (K∩h ⁻¹' K)).toReal := by
  dsimp only
  have he : (diagChart L H (0,0) ⁻¹' K ∩ g ⁻¹' diagChart L H (0,0) ⁻¹' K) =
      diagChart L H (0,0) ⁻¹' (K∩h ⁻¹' K) := by
    ext p
    change (_∈K ∧ diagChart L H (0,0) (g p)∈K) ↔ (_∈K ∧ h (diagChart L H (0,0) p)∈K)
    rw [hCom]
  rw [he,diagChart_preimage_volume hL.ne' hH _ (hK.inter (hK.preimage hh)),
    abs_inv,abs_inv,abs_of_pos hL,← mul_inv]

theorem no_small_axiality_in_selected_chart
    (area : TriangleAreaFormula) (buda : BudaMislowTriangle) (goenka : GoenkaHorizontal)
    {S L H : ℝ} (hS : 0≤S) (hS' : S≤1) (hL : 0<L) (hH : H≠0)
    {K : Set Point} (hK : MeasurableSet K) (hk : volume K≠⊤)
    (hQconv : Convex ℝ (diagChart L H (0,0) ⁻¹' K))
    (hQcomp : IsCompact (diagChart L H (0,0) ⁻¹' K))
    (hHex : hexChartClosed S ⊆ diagChart L H (0,0) ⁻¹' K)
    (hSupp : VertexSupports S (diagChart L H (0,0) ⁻¹' K))
    (hChoose : (measuredCaps S (diagChart L H (0,0) ⁻¹' K)).c≤
      (measuredCaps S (diagChart L H (0,0) ⁻¹' K)).d) :
    ∃ O v : Point, v≠0 ∧ (5/7)*(volume K).toReal <
      (volume (K∩axisMirrorAt O v ⁻¹' K)).toReal := by
  by_contra! bad
  let Q := diagChart L H (0,0) ⁻¹' K
  let C := measuredCaps S Q
  have hQm : MeasurableSet Q := hQcomp.isClosed.measurableSet
  have hQf : volume Q≠⊤ := diagChart_preimage_finite hL.ne' hH _ hK hk
  have hj : 0<L*|H| := mul_pos hL (abs_pos.mpr hH)
  have volQ := diagChart_preimage_volume hL.ne' hH (0,0) hK
  rw [abs_inv,abs_inv,abs_of_pos hL,← mul_inv] at volQ
  have vQ := measuredCaps_total hS hS' hQm hQf hHex hSupp
  change (volume Q).toReal = 3*(1+total C) at vQ
  have vK : (volume K).toReal=3*(L*|H|)*(1+total C) := by
    calc
      _ = (L*|H|)*((L*|H|)⁻¹*(volume K).toReal) := by
        rw [← mul_assoc,mul_inv_cancel₀ hj.ne',one_mul]
      _ = _ := by rw [← volQ,vQ]; ring
  have hBadNorm {g h : Point → Point} {O v : Point} (hv : v≠0) (he : h=axisMirrorAt O v)
      (hm : Measurable h) (hComm : ∀ p, diagChart L H (0,0) (g p)=h (diagChart L H (0,0) p)) :
      (volume (Q∩g ⁻¹' Q)).toReal ≤ 3*(5/7)*(1+total C) := by
    have e := diagonal_reflection_pull hL hH hK hm hComm
    dsimp only at e
    change (volume (Q∩g ⁻¹' Q)).toReal = _ at e
    rw [e,he]
    have h1 := mul_le_mul_of_nonneg_left (bad O v hv) (inv_nonneg.mpr hj.le)
    rw [vK] at h1
    rw [show (5/7:ℝ)*(3*(L * |H|)*(1+total C)) =
      (L * |H|)*(3*(5/7)*(1+total C)) by ring,
      ← mul_assoc,inv_mul_cancel₀ hj.ne',one_mul] at h1
    exact h1
  have hHor := goenka S Q hS hS' hQconv hQcomp hHex hSupp
  have hG := hBadNorm (g:=flipY) (O:=(0,0)) (v:=(1,0))
    (by intro h; have h' := congrArg Prod.fst h; norm_num at h') axis_horizontal_eq.symm
    flipY_measurable (diagChart_flipY L H)
  have hHori : horizontal C ≤ (5/7)*(1+total C) := by
    change 3*horizontal C≤_ at hHor
    linarith only [hHor,hG]
  have hpar := both_physical_parity_bounds area buda hS hS' hL hH hK hk hHex
  dsimp only at hpar
  obtain ⟨⟨O1,v1,hv1,p1⟩,⟨O2,v2,hv2,p2⟩⟩ := hpar
  have hp1 := p1.trans (bad O1 v1 hv1)
  have hp2 := p2.trans (bad O2 v2 hv2)
  rw [vK] at hp1 hp2
  have hp1L : 3*parity₁ C (shapeK S) =
      3*(3*parityMu S/2-1)+2*((volume (Q∩aFull S)).toReal+
        (volume (Q∩capC_set S)).toReal+(volume (Q∩capE_set S)).toReal) := by
    rw [← parityK_eq_shapeK]
    simp only [parity₁,C,measuredCaps]
    ring
  have hp2L : 3*parity₂ C (shapeK S) =
      3*(3*parityMu S/2-1)+2*((volume (Q∩capB_set S)).toReal+
        (volume (Q∩capD_set S)).toReal+(volume (Q∩capFparam (2-S))).toReal) := by
    rw [← parityK_eq_shapeK]
    simp only [parity₂,C,measuredCaps]
    ring
  have hpR : (5/7:ℝ)*(3*(L * |H|)*(1+total C))=(L * |H|)*(3*(5/7)*(1+total C)) := by ring
  have p1' : parity₁ C (shapeK S)≤(5/7)*(1+total C) := by
    change (L * |H|)*_≤_ at hp1
    rw [hpR] at hp1
    have h := (mul_le_mul_iff_of_pos_left hj).mp hp1
    change 3*(3*parityMu S/2-1)+2*((volume (Q∩aFull S)).toReal+
        (volume (Q∩capC_set S)).toReal+(volume (Q∩capE_set S)).toReal) ≤ _ at h
    rw [← hp1L] at h
    linarith only [h]
  have p2' : parity₂ C (shapeK S)≤(5/7)*(1+total C) := by
    change (L * |H|)*_≤_ at hp2
    rw [hpR] at hp2
    have h := (mul_le_mul_iff_of_pos_left hj).mp hp2
    change 3*(3*parityMu S/2-1)+2*((volume (Q∩capB_set S)).toReal+
        (volume (Q∩capD_set S)).toReal+(volume (Q∩capFparam (2-S))).toReal) ≤ _ at h
    rw [← hp2L] at h
    linarith only [h]
  obtain ⟨ha0,hb0,hc0,hd0,he0,hf0⟩ := measuredCaps_nonneg S Q
  obtain ⟨habd,hcef,hdef,hab,hde⟩ := measuredCaps_sums area hS hS' hQm hSupp
  have ha := measuredCaps_a_le hS' area Q
  obtain ⟨hC,_,_,_⟩ := hSupp (vertC S) (by simp)
  obtain ⟨hE,_,_,_⟩ := hSupp vertE (by simp)
  obtain ⟨_,n,hn,hN⟩ := hSupp vertD (by simp)
  let x := -coval vertD n (vertC S)
  let y := -coval vertD n vertE
  let z := y/(x+y)
  obtain ⟨hx,hy,hxy,hz,hz',hd,he⟩ := measuredCaps_d_e hS area hn hC hE hN
  apply scalar_all_cases (C:=C) (S:=S) (z:=z) hS hS' hz hz'
    ha0 hb0 hc0 hd0 he0 hf0 hChoose habd hcef hdef hab hde ha hd he hHori p1' p2'
  intro hSp hzp hw beta
  have hy' : 0<y := by
    have heq : 0<y/(x+y) := hzp
    exact (div_pos_iff_of_pos_right (show 0<x+y from hxy)).mp heq
  have hBW := hBadNorm (g:=xReflection beta) (h:=xReflection (L*beta)) (O:=(L*beta,0)) (v:=(0,1))
    (by intro h; have h' := congrArg Prod.snd h; norm_num at h') (axis_vertical_eq _).symm
    (by unfold xReflection; fun_prop) (by
      intro p
      simpa only [Prod.fst_zero,zero_add] using diagChart_vertical L H beta (0,0) p)
  have hm : (1-5/7)*(1+total C)≤((volume (Q∩aFull S)).toReal+
      (volume (Q∩capD_set S)).toReal+(volume (Q∩capE_set S)).toReal)/3 := by
    have e : C.a+C.d+C.e=((volume (Q∩aFull S)).toReal+
      (volume (Q∩capD_set S)).toReal+(volume (Q∩capE_set S)).toReal)/3 := by
      dsimp [C,measuredCaps]
      ring
    rwa [e] at hw
  exact actual_quad_obstruction hSp hS' hx hy' (neg_neg _).symm (neg_neg _).symm
    hQm hQf hN ((hex_sub_hex_closed S).trans hHex) hm hBW

#print axioms no_small_axiality_in_selected_chart

lemma flipY_preimage_convex {Q : Set Point} (hQ : Convex ℝ Q) :
    Convex ℝ (flipY ⁻¹' Q) := by
  intro x hx y hy a b ha hb hab
  have h := hQ (show flipY x∈Q from hx) (show flipY y∈Q from hy) ha hb hab
  have he : flipY (a • x+b • y)=a • flipY x+b • flipY y := by
    apply Prod.ext <;> simp [flipY_coords,smul_eq_mul] <;> ring
  change flipY (a • x+b • y)∈Q
  rw [he]
  exact h

lemma flipY_preimage_compact {Q : Set Point} (hQ : IsCompact Q) :
    IsCompact (flipY ⁻¹' Q) := by
  have he : flipY ⁻¹' Q=flipY '' Q := by
    ext x
    constructor
    · intro hx; exact ⟨flipY x,hx,flipY_flipY x⟩
    · rintro ⟨p,hp,rfl⟩
      change flipY (flipY p)∈Q
      rwa [flipY_flipY]
  rw [he]
  exact hQ.image (by unfold flipY diagChart; fun_prop)

theorem no_small_axiality_in_chart
    (area : TriangleAreaFormula) (buda : BudaMislowTriangle) (goenka : GoenkaHorizontal)
    {S L H : ℝ} (hS : 0≤S) (hS' : S≤1) (hL : 0<L) (hH : H≠0)
    {K : Set Point} (hK : MeasurableSet K) (hk : volume K≠⊤)
    (hQconv : Convex ℝ (diagChart L H (0,0) ⁻¹' K))
    (hQcomp : IsCompact (diagChart L H (0,0) ⁻¹' K))
    (hHex : hexChartClosed S ⊆ diagChart L H (0,0) ⁻¹' K)
    (hSupp : VertexSupports S (diagChart L H (0,0) ⁻¹' K)) :
    ∃ O v : Point, v≠0 ∧ (5/7)*(volume K).toReal <
      (volume (K∩axisMirrorAt O v ⁻¹' K)).toReal := by
  let Q := diagChart L H (0,0) ⁻¹' K
  by_cases h : (measuredCaps S Q).c≤(measuredCaps S Q).d
  · exact no_small_axiality_in_selected_chart area buda goenka hS hS' hL hH hK hk
      hQconv hQcomp hHex hSupp h
  · have eq : diagChart L (-H) (0,0) ⁻¹' K = flipY ⁻¹' Q := by
      ext p
      change diagChart L (-H) (0,0) p∈K ↔ diagChart L H (0,0) (flipY p)∈K
      rw [flipY_nat]
    have h' : hexChartClosed S⊆flipY ⁻¹' Q := by
      nth_rw 1 [← flipY_hex_closed S]
      exact Set.preimage_mono hHex
    apply no_small_axiality_in_selected_chart area buda goenka hS hS' hL (neg_ne_zero.mpr hH) hK hk
    · rw [eq]; exact flipY_preimage_convex hQconv
    · rw [eq]; exact flipY_preimage_compact hQcomp
    · rwa [eq]
    · rw [eq]; exact vertex_supports_flipY hSupp
    · rw [eq,measuredCaps_flip hQcomp.isClosed.measurableSet]
      exact le_of_not_ge h

#print axioms no_small_axiality_in_chart
end OSP.Axiality
