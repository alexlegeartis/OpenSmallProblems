import PalCircumcontactCentral
import PalCircumcontactStripPair
import PalCircumcontactActualTriple
import PalCircumcontactMerging
import PalCircumcontactEntry

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem strip_chart_exterior (K : Set Space) (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hM : gramSolid p d) (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (i : Fin 3) (y : Fin 3→ℝ) :
    axisPoint p y∈stripExterior K p d hM w i ↔ axisPoint p y∈K ∧ 1 < |y i| := by
  change (axisPoint p y∈K ∧
      (stripEdgeLevel p d hM w i 1 < ⟪stripUnit p d hM i,axisPoint p y⟫_ℝ ∨
        ⟪stripUnit p d hM i,axisPoint p y⟫_ℝ < stripEdgeLevel p d hM w i (-1))) ↔ _
  rw [stripUnit_height p d hd hM w hw hbal, and_congr_right_iff]
  intro hy
  unfold stripEdgeLevel
  have hp : 0<stripWidth p d hM i/2 := by have := strip_width_pos p d hd hM i; positivity
  rw [mul_lt_mul_iff_of_pos_left hp,mul_lt_mul_iff_of_pos_left hp]
  rw [lt_abs]
  constructor
  · rintro (hh|hh)
    · left; linarith only [hh]
    · right; linarith only [hh]
  · rintro (hh|hh)
    · left; linarith only [hh]
    · right; linarith only [hh]

theorem phys_entry_hypotheses {K : Set Space} {p : Fin 4→Space} {w : Fin 4→ℝ} {d R : ℝ}
    (B : EntryData K d R p w) :
    (0<d) ∧ (d≤1183/1000) ∧ (0<1-R) ∧ (1-R≤37/125) ∧ (0≤R) ∧
    (∀ i j, ‖p i-p j‖≤d) ∧ (∀ i,‖p i‖=R) ∧ (∀ i,p i∈K) ∧ (∀ i,0<w i) ∧
    deficitSum p d∈Set.Icc (0:ℝ) (39/100) := by
  have hD : 0<d := by linarith only [B.large_diam]
  have hDmax := D569_bounds.2
  have hR0 : 0≤R := by rw [←(B.contacts 0).2.1]; positivity
  exact ⟨hD,by linarith only [B.small_diam,hDmax],sub_pos.mpr B.radius_lt_one,
    by linarith only [B.small_ball,hDmax],hR0,fun i j=>B.diam _ (B.contacts i).1 _ (B.contacts j).1,
    fun i=>(B.contacts i).2.1,fun i=>(B.contacts i).1,fun i=>(B.contacts i).2.2,⟨B.E_lo,B.E_hi.le⟩⟩

theorem physical_aggregate_from_entry (hs : UnitSimplexVolume3) (hTri : PlanarTriangleArea)
    (hSteiner : SteinerTrianglesInPlane) {K : Set Space} (hK : IsConvexBody3 K) (hW : MinWidthAtLeast K 1)
    {p : Fin 4→Space} {w : Fin 4→ℝ} {d R : ℝ} (B : EntryData K d R p w) (hM : gramSolid p d) :
    let V := volume3 (tetraOf p)
    let q := faceHeight p d hM w
    let h := stripWidth p d hM
    (1-R)*(∑ i,tetraFaceArea p i)/3 +
      19*(1-R)/27*(∑ i,(max 0 (1-R-q i))^2) +
      max ((V*(∑ i,edgeF (h i)))/3)
        (((V*(∑ i,edgeF (h i)))-V*(deficitSum p d)^3/(8*(1-deficitSum p d)^2))/2) ≤ volume3 K := by
  classical
  obtain ⟨hd,hdU,hr,hrU,hR0,hp,hRp,hpK,hwP,hE⟩ := phys_entry_hypotheses B
  let r := 1-R
  let V := volume3 (tetraOf p)
  let E := deficitSum p d
  let q := faceHeight p d hM w
  let h := stripWidth p d hM
  let F := K∩closedStrips p d hM w
  let A := stripExterior K p d hM w 0
  let D := stripExterior K p d hM w 1
  let C := stripExterior K p d hM w 2
  let U := A∪D∪C
  let I := A∩D∩C
  have hE' : E<1 := B.E_hi.trans (by norm_num)
  have hWidths i := strip_width_valid p d R hd B.large_diam hdU hp w B.sum hRp B.balanced hM hE i
  have hSupp i : tetraFaceArea p i*q i=3*V*w i := tetraFace_area_height hs p d hd hp hM hE w i
  have hSupport : 3*V=∑i,tetraFaceArea p i*q i := by
    simp_rw [hSupp,←mul_sum,B.sum,mul_one]
  have hCenter := central_from_contact_geometry hSteiner K hK p d R hd B.large_diam hp hRp hpK w B.sum hwP B.balanced
    B.xi_hi.le hM hE r hr hrU B.centered_ball hSupport
  have hPm i := stripExterior_measurable K hK.1.measurableSet p d hM w i
  have hA : A⊆K := fun _ h=>h.1
  have hD : D⊆K := fun _ h=>h.1
  have hC : C⊆K := fun _ h=>h.1
  have hI : I⊆K := fun _ h=>hA h.1.1
  have hOuter : I⊆Metric.closedBall 0 R := by
    intro x hx
    rw [B.outer_radius]
    obtain ⟨y,hy⟩ := (hK.2.2.mono interior_subset : K.Nonempty)
    rw [Metric.mem_closedBall,dist_comm]
    exact (farthest_le_iff hK.1 ⟨y,hy⟩ (0:Space) (farthest K 0)).1 le_rfl x (hI hx)
  have htY y (hy : axisPoint p y∈I) (i : Fin 3) : 1 < |y i| := by
    have F i := (strip_chart_exterior K p d hd hM w B.sum B.balanced i y).1
    fin_cases i
    · exact (F 0 hy.1.1).2
    · exact (F 1 hy.1.2).2
    · exact (F 2 hy.2).2
  have hJ := physical_triple_volume_bound hs p d R hd hR0 hp hRp w B.sum B.balanced hM hE I hOuter htY
  have ha i := strip_exterior_volume hTri hs K hK.1 hK.2.1 hW p hpK d hd hp hM hE' w B.sum B.balanced i (hWidths i).2.le
  have hTot : V*(∑ i,edgeF (h i))≤volume3 A+volume3 D+volume3 C := by
    rw [Fin.sum_univ_three]
    change V*(edgeF (h 0)+edgeF (h 1)+edgeF (h 2))≤_
    linarith only [ha 0,ha 1,ha 2,show V*(edgeF (h 0)+edgeF (h 1)+edgeF (h 2))=
      V*edgeF (h 0)+V*edgeF (h 1)+V*edgeF (h 2) by ring]
  obtain ⟨hC1,hC2⟩ := three_caps_real hK.1 hA hD hC (hPm 0) (hPm 1) (hPm 2)
  have hU1 := hTot.trans hC1
  have hU2 := hTot.trans hC2
  have hMax : max ((V*(∑ i,edgeF (h i)))/3)
        (((V*(∑ i,edgeF (h i)))-V*E^3/(8*(1-E)^2))/2)≤volume3 U := by
    apply max_le
    · linarith only [hU1]
    · change volume3 I≤V*E^3/(8*(1-E)^2) at hJ
      change V*(∑ i,edgeF (h i))≤2*volume3 U+volume3 I at hU2
      linarith only [hU2,hJ]
  have hFU : Disjoint F U := by
    apply Set.disjoint_left.2
    intro x hx hxu
    obtain ⟨y,rfl⟩ := axisPoint_surjective p d hd hp hE' x
    have hh := (axisPoint_strips p d hd hM w B.sum B.balanced y).1 hx.2
    obtain (h1|h1)|h1 := hxu
    · exact (not_lt_of_ge (hh 0)) ((strip_chart_exterior K p d hd hM w B.sum B.balanced 0 y).1 h1).2
    · exact (not_lt_of_ge (hh 1)) ((strip_chart_exterior K p d hd hM w B.sum B.balanced 1 y).1 h1).2
    · exact (not_lt_of_ge (hh 2)) ((strip_chart_exterior K p d hd hM w B.sum B.balanced 2 y).1 h1).2
  have hU : U⊆K := union_subset (union_subset hA hD) hC
  have hUm : MeasurableSet U := ((hPm 0).union (hPm 1)).union (hPm 2)
  have hKvol := two_disjoint_real_volume hK.1 (show F⊆K from fun _ hz=>hz.1) hU hUm hFU
  exact (add_le_add hCenter hMax).trans hKvol

#print axioms physical_aggregate_from_entry
end
end OSP.PalCircumcontact
