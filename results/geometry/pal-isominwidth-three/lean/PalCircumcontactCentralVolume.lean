import PalCircumcontactPhysical
import PalCircumcontactFaceBonus
import PalCircumcontactFacePartition
import PalCircumcontactGeometry

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem physical_face_bonus (K : Set Space) (hK : Convex ℝ K) (hKm : IsCompact K)
    (u : Space) (hu : ‖u‖=1) (q r A P : ℝ) (hq : (9/100:ℝ)<q)
    (hr : 0<r) (hr' : r≤37/125) (hA : 47/100<A) (hP : 0≤P)
    (hPer : 3*Real.sqrt 3*A≤(P/2)^2)
    (D : Set (ℝ ∙ u : Submodule ℝ Space)ᗮ)
    (hSteiner : ParallelAreaLaw D A P)
    (hbase : ∀ v∈D, (v:Space)+q • u∈K)
    (htop : ∀ h>q, Metric.closedBall (0:Space) r ∩ {x : Space | ⟪u,x⟫_ℝ=h} ⊆ K) :
    let H := max 0 (r-q)
    ENNReal.ofReal (A*H/3+19*r/27*H^2) ≤ volume (K ∩ {x : Space | q<⟪u,x⟫_ℝ}) := by
  dsimp
  by_cases H : r≤q
  · simp [max_eq_left (sub_nonpos.mpr H)]
  have hH : 0<r-q := sub_pos.mpr (lt_of_not_ge H)
  have hH' : r-q≤103/500 := by linarith only [hr',hq]
  let e := (19*r/2)*(r-q)^2/(9*A)
  let h := r-e
  obtain ⟨he1,he2,hB⟩ := frustum_face_bonus A P (r-q) r hA hP hH hH' hr hr' hPer
  change 0<r-q-e at he1
  change 0≤e at he2
  have hq' : q<h := by dsimp [h]; linarith only [he1]
  have hh : |h|≤r := by rw [abs_of_pos ((by linarith only [hq]:0<q).trans hq')]; dsimp [h]; linarith only [he2]
  have hp := physical_frustum_volume K hK hKm u hu q h r A P hq' hr.le hh
    (by linarith only [hA]) hP D hSteiner hbase (htop h hq')
  dsimp at hp
  have hb : r^2-h^2=e*(2*r-e) := by dsimp [h]; ring
  rw [hb] at hp
  rw [max_eq_right hH.le]
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) hp
  have hex : h-q=r-q-e := by dsimp [h]; ring
  rw [hex]
  change A*(r-q)/3+19*r/27*(r-q)^2 ≤
    (r-q-e)*(A+P*Real.sqrt (e*(2*r-e))/2+Real.pi*(Real.sqrt (e*(2*r-e)))^2)/3 at hB
  nlinarith only [hB]

theorem central_volume_lower (K T : Set Space) (hKm : IsCompact K) (hTm : MeasurableSet T) (hTK : T⊆K)
    (u : Fin 4→Space) (q A : Fin 4→ℝ) (r : ℝ)
    (hA : ∀ i,0≤A i) (hr : 0≤r)
    (hV : 3*volume3 T=∑ i,A i*q i)
    (hTq : ∀ x∈T, ∀ i, ⟪u i,x⟫_ℝ≤q i)
    (hCaps : ∀ i, let H := max 0 (r-q i)
      ENNReal.ofReal (A i*H/3+19*r/27*H^2)≤volume (openFaceCap K u q i)) :
    r*(∑i,A i)/3+19*r/27*(∑i,(max 0 (r-q i))^2)≤volume3 K := by
  have hsum := faceCaps_add K T hKm.measurableSet hTm hTK u q hTq
  have htop (i) : volume (openFaceCap K u q i)≠⊤ :=
    ne_top_of_le_ne_top hKm.measure_lt_top.ne (measure_mono fun _ h=>h.1.1)
  have htm : volume T≠⊤ := ne_top_of_le_ne_top hKm.measure_lt_top.ne (measure_mono hTK)
  have ht := ENNReal.toReal_mono hKm.measure_lt_top.ne hsum
  rw [ENNReal.toReal_add htm (ENNReal.sum_ne_top.mpr fun i _=>htop i),ENNReal.toReal_sum (fun i _=>htop i)] at ht
  have hcap := Finset.sum_le_sum (s:=univ) (fun i _=>(ENNReal.ofReal_le_iff_le_toReal (htop i)).1 (hCaps i))
  exact (face_central_numeric r (volume3 T) A q hA hV).trans ((add_le_add_right hcap _).trans ht)

#print axioms physical_face_bonus
#print axioms central_volume_lower
end
end OSP.PalCircumcontact
