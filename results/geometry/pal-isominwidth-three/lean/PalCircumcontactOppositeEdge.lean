import PalCircumcontactFrustum
import Mathlib.Analysis.Convex.Topology

namespace OSP.PalCircumcontact
open Set MeasureTheory
noncomputable section

abbrev RP := ℝ×ℝ
def det2 (v w : RP) : ℝ := v.1*w.2-v.2*w.1
def tri (a b c : RP) : Set RP := convexHull ℝ {a,b,c}

def PlanarTriangleArea : Prop :=
  ∀ a b c : RP, volume (tri a b c)=ENNReal.ofReal (|det2 (b-a) (c-a)|/2)

theorem affineLine_zero (a b : RP) (hab : a≠b) :
    volume {x : RP | det2 (b-a) (x-a)=0}=0 := by
  let S : Set RP := {x | det2 (b-a) (x-a)=0}
  have hm : MeasurableSet S := by
    apply IsClosed.measurableSet
    apply isClosed_eq ?_ continuous_const
    unfold det2
    fun_prop
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) S=0
  by_cases h : b.1-a.1=0
  · have h2 : b.2-a.2≠0 := by
      intro he
      exact hab (Prod.ext (by linarith only [h]) (by linarith only [he]))
    rw [Measure.prod_apply_symm hm]
    have H (z : ℝ) : (fun x : ℝ => (x,z)) ⁻¹' S ⊆ {a.1} := by
      intro w hw
      change (b.1-a.1)*(z-a.2)-(b.2-a.2)*(w-a.1)=0 at hw
      rw [h,zero_mul,zero_sub,neg_eq_zero] at hw
      exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left h2)
    have hZ (z : ℝ) : volume ((fun x : ℝ => (x,z)) ⁻¹' S)=0 :=
      le_antisymm ((measure_mono (H z)).trans_eq (measure_singleton _)) bot_le
    simp_rw [hZ,lintegral_zero]
  · rw [Measure.prod_apply hm]
    have H (z : ℝ) : (fun x : ℝ => (z,x)) ⁻¹' S ⊆ {a.2+(b.2-a.2)*(z-a.1)/(b.1-a.1)} := by
      intro w hw
      change (b.1-a.1)*(w-a.2)-(b.2-a.2)*(z-a.1)=0 at hw
      change w=a.2+(b.2-a.2)*(z-a.1)/(b.1-a.1)
      exact (sub_eq_iff_eq_add'.1 ((eq_div_iff h).2 (by linarith only [hw,show (w-a.2)*(b.1-a.1)=(b.1-a.1)*(w-a.2) by ring])))
    have hZ (z : ℝ) : volume ((fun x : ℝ => (z,x)) ⁻¹' S)=0 :=
      le_antisymm ((measure_mono (H z)).trans_eq (measure_singleton _)) bot_le
    simp_rw [hZ,lintegral_zero]

theorem tri_sign (a b c : RP) (h : 0≤det2 (b-a) (c-a)) :
    tri a b c ⊆ {x : RP | 0≤det2 (b-a) (x-a)} := by
  apply convexHull_min
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · simp [det2]
    · change 0≤(x.1-a.1)*(x.2-a.2)-(x.2-a.2)*(x.1-a.1); nlinarith
    · exact h
  · intro x hx y hy s t hs ht hst
    change 0≤det2 (b-a) (x-a) at hx
    change 0≤det2 (b-a) (y-a) at hy
    change 0≤det2 (b-a) (s • x+t • y-a)
    have he : det2 (b-a) (s • x+t • y-a) = s*det2 (b-a) (x-a)+t*det2 (b-a) (y-a) := by
      change (b.1-a.1)*(s*x.2+t*y.2-a.2)-(b.2-a.2)*(s*x.1+t*y.1-a.1) =
        s*((b.1-a.1)*(x.2-a.2)-(b.2-a.2)*(x.1-a.1))+
        t*((b.1-a.1)*(y.2-a.2)-(b.2-a.2)*(y.1-a.1))
      linear_combination (((b.1-a.1)*a.2-(b.2-a.2)*a.1))*hst
    rw [he]
    positivity

theorem tri_sign' (a b c : RP) (h : det2 (b-a) (c-a)≤0) :
    tri a b c ⊆ {x : RP | det2 (b-a) (x-a)≤0} := by
  apply convexHull_min
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · simp [det2]
    · change (x.1-a.1)*(x.2-a.2)-(x.2-a.2)*(x.1-a.1)≤0; nlinarith
    · exact h
  · intro x hx y hy s t hs ht hst
    change det2 (b-a) (x-a)≤0 at hx
    change det2 (b-a) (y-a)≤0 at hy
    change det2 (b-a) (s • x+t • y-a)≤0
    have he : det2 (b-a) (s • x+t • y-a) = s*det2 (b-a) (x-a)+t*det2 (b-a) (y-a) := by
      change (b.1-a.1)*(s*x.2+t*y.2-a.2)-(b.2-a.2)*(s*x.1+t*y.1-a.1) =
        s*((b.1-a.1)*(x.2-a.2)-(b.2-a.2)*(x.1-a.1))+
        t*((b.1-a.1)*(y.2-a.2)-(b.2-a.2)*(y.1-a.1))
      linear_combination (((b.1-a.1)*a.2-(b.2-a.2)*a.1))*hst
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)

theorem tri_union_area (a b c d : RP) (hab : a≠b)
    (hc : 0≤det2 (b-a) (c-a)) (hd : det2 (b-a) (d-a)≤0) :
    volume (tri a b c ∪ tri a b d)=volume (tri a b c)+volume (tri a b d) := by
  have hsub : tri a b c ∩ tri a b d ⊆ {x | det2 (b-a) (x-a)=0} :=
    fun x hx => le_antisymm (tri_sign' a b d hd hx.2) (tri_sign a b c hc hx.1)
  have h0 : volume (tri a b c ∩ tri a b d)=0 :=
    le_antisymm ((measure_mono hsub).trans_eq (affineLine_zero a b hab)) bot_le
  have hf : ({a,b,d}: Set RP).Finite := by simp
  have H := measure_union_add_inter (μ:=volume) (tri a b c) (hf.isCompact_convexHull (𝕜:=ℝ)).measurableSet
  change volume (tri a b c ∪ tri a b d)+volume (tri a b c ∩ tri a b d)=_ at H
  rwa [h0,add_zero] at H

theorem two_segments_area (hTri : PlanarTriangleArea) (S : Set RP) (hS : Convex ℝ S)
    (a b c d : RP) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) :
    ENNReal.ofReal (|det2 (b-a) (d-c)|/2)≤volume S := by
  by_cases hab : a=b
  · subst b; simp [det2]
  let X := det2 (b-a) (c-a)
  let Y := det2 (b-a) (d-a)
  have he : det2 (b-a) (d-c)=Y-X := by
    dsimp [det2,X,Y]
    ring
  have h1 : tri a b c ⊆ S := by
    apply convexHull_min _ hS
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have h2 : tri a b d ⊆ S := by
    apply convexHull_min _ hS
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hX : ENNReal.ofReal (|X|/2)≤volume S := by
    rw [←hTri a b c]; exact measure_mono h1
  have hY : ENNReal.ofReal (|Y|/2)≤volume S := by
    rw [←hTri a b d]; exact measure_mono h2
  rw [he]
  by_cases hx : 0≤X
  · by_cases hy : 0≤Y
    · by_cases h : X≤Y
      · apply le_trans (ENNReal.ofReal_le_ofReal _) hY
        rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg hy]
        linarith only [hx]
      · apply le_trans (ENNReal.ofReal_le_ofReal _) hX
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),abs_of_nonneg hx]
        linarith only [hy]
    · have hn : Y≤0 := le_of_not_ge hy
      calc
        ENNReal.ofReal (|Y-X|/2) = ENNReal.ofReal (|X|/2)+ENNReal.ofReal (|Y|/2) := by
          rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [abs_of_nonpos (sub_nonpos.mpr (hn.trans hx)),abs_of_nonneg hx,abs_of_nonpos hn]
          ring
        _ = volume (tri a b c ∪ tri a b d) := by rw [tri_union_area a b c d hab hx hn,hTri,hTri]
        _ ≤ _ := measure_mono (union_subset h1 h2)
  · have hn : X≤0 := le_of_not_ge hx
    by_cases hy : 0≤Y
    · calc
        ENNReal.ofReal (|Y-X|/2) = ENNReal.ofReal (|Y|/2)+ENNReal.ofReal (|X|/2) := by
          rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [abs_of_nonneg (sub_nonneg.mpr (hn.trans hy)),abs_of_nonneg hy,abs_of_nonpos hn]
          ring
        _ = volume (tri a b d ∪ tri a b c) := by rw [tri_union_area a b d c hab hy hn,hTri,hTri]
        _ ≤ _ := measure_mono (union_subset h2 h1)
    · have hn' : Y≤0 := le_of_not_ge hy
      by_cases h : X≤Y
      · apply le_trans (ENNReal.ofReal_le_ofReal _) hX
        rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos hn]
        linarith only [hn']
      · apply le_trans (ENNReal.ofReal_le_ofReal _) hY
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),abs_of_nonpos hn']
        linarith only [hn]

#print axioms two_segments_area
#print axioms affineLine_zero
#print axioms tri_sign
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set MeasureTheory
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

def planarIso (h : Module.finrank ℝ F=2) : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((stdOrthonormalBasis ℝ F).reindex (finCongr h)).repr

def planarChart (h : Module.finrank ℝ F=2) : F ≃ᵐ RP :=
  (planarIso h).toMeasurableEquiv.trans <|
     (MeasurableEquiv.toLp 2 _).symm.trans <| MeasurableEquiv.piFinTwo (fun _ : Fin 2=>ℝ)

def planarLinear (h : Module.finrank ℝ F=2) : F ≃ₗ[ℝ] RP :=
  (planarIso h).toLinearEquiv.trans <|
     (WithLp.linearEquiv 2 ℝ _).trans <| LinearEquiv.piFinTwo ℝ (fun _ : Fin 2=>ℝ)

theorem planarChart_meas (h : Module.finrank ℝ F=2) : MeasurePreserving (planarChart h) :=
  (planarIso h).measurePreserving.trans <|
    (PiLp.volume_preserving_ofLp _).trans <| volume_preserving_piFinTwo _

theorem planar_chart_img_volume (h : Module.finrank ℝ F=2) (S : Set F)
    (hSm : MeasurableSet S) : volume (planarChart h '' S)=volume S := by
  let C := planarChart h
  have he : C '' S = C.symm ⁻¹' S := by
    ext z
    change (∃ w∈S,C w=z) ↔ C.symm z∈S
    constructor
    · rintro ⟨w,hw,rfl⟩; simpa using hw
    · intro h; exact ⟨C.symm z,h,C.apply_symm_apply z⟩
  rw [show planarChart h '' S = C '' S from rfl,he]
  exact ((planarChart_meas h).symm).measure_preimage hSm.nullMeasurableSet

def planarCross (h : Module.finrank ℝ F=2) (a b : F) : ℝ :=
  |det2 (planarLinear h a) (planarLinear h b)|

theorem planarCross_smul_right (h : Module.finrank ℝ F=2) (a b : F) (t : ℝ) (ht : 0≤t) :
    planarCross h a (t • b)=t*planarCross h a b := by
  unfold planarCross
  rw [map_smul]
  have he : det2 ((planarLinear h) a) (t • (planarLinear h) b)=t*det2 ((planarLinear h) a) ((planarLinear h) b) := by
    change ((planarLinear h) a).1*(t*((planarLinear h) b).2)-((planarLinear h) a).2*(t*((planarLinear h) b).1)=_
    unfold det2
    ring
  rw [he,abs_mul,abs_of_nonneg ht]

theorem two_segments_area_plane (h : Module.finrank ℝ F=2) (hTri : PlanarTriangleArea)
    (S : Set F) (hS : Convex ℝ S) (hSm : MeasurableSet S)
    (a b c d : F) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) :
    ENNReal.ofReal (planarCross h (b-a) (d-c)/2)≤volume S := by
  let M := planarLinear h
  have hS' : Convex ℝ (M '' S) := hS.linear_image M.toLinearMap
  have h' := two_segments_area hTri (M '' S) hS' (M a) (M b) (M c) (M d)
    ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
  rw [←map_sub,←map_sub] at h'
  change ENNReal.ofReal (planarCross h (b-a) (d-c)/2)≤volume (planarChart h '' S) at h'
  rwa [planar_chart_img_volume h S hSm] at h'

theorem opposite_edge_cap (h : Module.finrank ℝ F=2) (hTri : PlanarTriangleArea)
    (K : Set (F×ℝ)) (hK : Convex ℝ K)
    (a b c d : F) (H Δ : ℝ) (hH : 0<H) (hΔ : 0<Δ)
    (ha : (a,(0:ℝ))∈K) (hb : (b,(0:ℝ))∈K) (hc : (c,-H)∈K) (hd : (d,-H)∈K)
    (hx : ((0:F),Δ)∈K) :
    ENNReal.ofReal (planarCross h (b-a) (d-c)*Δ^2/(6*(H+Δ)))≤
      volume (K∩{z : F×ℝ | 0<z.2}) := by
  let t := Δ/(H+Δ)
  have hD : 0<H+Δ := by positivity
  have ht : 0≤t := div_nonneg hΔ.le hD.le
  have ht' : 0≤1-t := sub_nonneg.mpr ((div_le_iff₀ hD).2 (by linarith))
  have htc : t*(-H)+(1-t)*Δ=0 := by dsimp [t]; field_simp; ring
  have htc' (e : F) (he : (e,-H)∈K) : (t • e,(0:ℝ))∈K := by
    have M := hK he hx ht ht' (by ring : t+(1-t)=1)
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,smul_zero,add_zero,htc] using M
  let P : Set F := convexHull ℝ {a,b,t • c,t • d}
  have hfin : ({a,b,t • c,t • d} : Set F).Finite := by simp
  have hPm : MeasurableSet P := (hfin.isCompact_convexHull (𝕜:=ℝ)).measurableSet
  have hB : ∀ v∈P, (v,(0:ℝ))∈K := by
    have hcv : Convex ℝ ((fun v : F => (v,(0:ℝ))) ⁻¹' K) :=
      hK.linear_preimage (((LinearMap.id : F →ₗ[ℝ] F).prod (0 : F →ₗ[ℝ] ℝ)))
    apply convexHull_min _ hcv
    intro x hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact htc' c hc
    · exact htc' d hd
  have hp1 : a∈P := subset_convexHull ℝ _ (by simp)
  have hp2 : b∈P := subset_convexHull ℝ _ (by simp)
  have hp3 : t • c∈P := subset_convexHull ℝ _ (by simp)
  have hp4 : t • d∈P := subset_convexHull ℝ _ (by simp)
  have hA := two_segments_area_plane h hTri P (convex_convexHull ℝ _) hPm _ _ _ _ hp1 hp2 hp3 hp4
  rw [←smul_sub,planarCross_smul_right h _ _ t ht] at hA
  have hV := horizontal_cone_volume h K hK P hPm Δ hΔ hB hx
  have he : planarCross h (b-a) (d-c)*Δ^2/(6*(H+Δ))=(Δ/3)*(t*planarCross h (b-a) (d-c)/2) := by
    dsimp [t]; field_simp; ring
  rw [he,ENNReal.ofReal_mul (by positivity : (0:ℝ)≤Δ/3)]
  exact (mul_le_mul' le_rfl hA).trans hV

#print axioms opposite_edge_cap
end
end OSP.PalCircumcontact
