import PalCircumcontactCentralGeometry
import PalCircumcontactCentralVolume
import PalCircumcontactFaceFloor
import PalCircumcontactHeron

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory Submodule
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

def projectedFace (u : Space) (x y z : Space) : Set (ℝ ∙ u : Submodule ℝ Space)ᗮ :=
  convexHull ℝ {((ℝ ∙ u : Submodule ℝ Space)ᗮ.orthogonalProjectionOnto x),
    ((ℝ ∙ u : Submodule ℝ Space)ᗮ.orthogonalProjectionOnto y),
    ((ℝ ∙ u : Submodule ℝ Space)ᗮ.orthogonalProjectionOnto z)}

def SteinerTrianglesInPlane : Prop :=
  ∀ (u x y z : Space), ‖u‖=1 → ⟪u,x⟫_ℝ=⟪u,y⟫_ℝ → ⟪u,x⟫_ℝ=⟪u,z⟫_ℝ →
    ParallelAreaLaw (projectedFace u x y z) (sqrtGramFaceArea x y z) (‖x-y‖+‖x-z‖+‖y-z‖)

theorem lift_projected (u : Space) (hu : ‖u‖=1) (q : ℝ) (x : Space) (h : ⟪u,x⟫_ℝ=q) :
    ((ℝ ∙ u : Submodule ℝ Space)ᗮ.orthogonalProjectionOnto x : Space)+q • u=x := by
  let A : Submodule ℝ Space := ℝ ∙ u
  let v := Aᗮ.orthogonalProjectionOnto x
  have hC := (orthChart u hu).injective
  apply hC
  apply Prod.ext
  · rw [chart_fst,chart_fst,map_add,map_smul,A.orthogonalProjectionOnto_orthogonal_apply_eq_zero (mem_span_singleton_self u)]
    rw [smul_zero, add_zero,Aᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]
  · rw [chart_snd,chart_snd,h,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    have hO : ⟪u,(v:Space)⟫_ℝ=0 := mem_orthogonal_singleton_iff_inner_right.mp v.property
    rw [hO,zero_add]

theorem vertex_face_plane (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hM : gramSolid p d) (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (i j : Fin 4) (hij : i≠j) :
    ⟪faceUnit p d hM i,p j⟫_ℝ=faceHeight p d hM w i := by
  have h := faceUnit_inner_subheight p d hd hM w hw hbal i (refSign j)
  rw [chart_weight_vertex,if_neg hij,axisPoint_vertex,mul_zero,zero_div,sub_eq_zero] at h
  exact h.symm

theorem affine_face_base (u : Space) (hu : ‖u‖=1) (q : ℝ) (x y z : Space)
    (hx : ⟪u,x⟫_ℝ=q) (hy : ⟪u,y⟫_ℝ=q) (hz : ⟪u,z⟫_ℝ=q)
    (K : Set Space) (hK : Convex ℝ K) (h1 : x∈K) (h2 : y∈K) (h3 : z∈K)
    (v : (ℝ ∙ u : Submodule ℝ Space)ᗮ) (hv : v∈projectedFace u x y z) : (v:Space)+q • u∈K := by
  let A := (ℝ ∙ u : Submodule ℝ Space)ᗮ
  apply convexHull_min _ _ hv
  · intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · change ((A.orthogonalProjectionOnto x : A) : Space)+q • u∈K
      rwa [lift_projected u hu q x hx]
    · change ((A.orthogonalProjectionOnto y : A) : Space)+q • u∈K
      rwa [lift_projected u hu q y hy]
    · change ((A.orthogonalProjectionOnto z : A) : Space)+q • u∈K
      rwa [lift_projected u hu q z hz]
  · intro X hX Y hY a b ha hb hab
    change ((a • X+b • Y : A) : Space)+q • u∈K
    have E : ((a • X+b • Y : A) : Space)+q • u = a • ((X:Space)+q • u)+b • ((Y:Space)+q • u) := by
      simp only [Submodule.coe_add,Submodule.coe_smul,smul_add]
      have H : a • (q • u)+b • (q • u)=q • u := by rw [←add_smul,hab,one_smul]
      rw [show a • (X:Space)+a • (q • u)+(b • (Y:Space)+b • (q • u)) =
                  a • (X:Space)+b • (Y:Space)+(a • (q • u)+b • (q • u)) by abel,H]
    rw [E]
    exact hK hX hY ha hb hab

theorem central_from_contact_geometry (hSteiner : SteinerTrianglesInPlane)
    (K : Set Space) (hK : IsConvexBody3 K)
    (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : (23/20:ℝ)<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hRp : ∀ i, ‖p i‖=R) (hP : ∀ i,p i∈K)
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hwP : ∀ i,0<w i) (hbal : (∑i,w i • p i)=0)
    (hξ : xi R d≤3249/20000) (hM : gramSolid p d)
    (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (r : ℝ) (hr : 0<r) (hr' : r≤37/125) (hBall : Metric.closedBall 0 r⊆K)
    (hV : 3*volume3 (tetraOf p)=∑ i,tetraFaceArea p i*faceHeight p d hM w i) :
    r*(∑i,tetraFaceArea p i)/3+19*r/27*(∑i,(max 0 (r-faceHeight p d hM w i))^2)≤
      volume3 (K ∩ closedStrips p d hM w) := by
  let F : Set Space := K ∩ closedStrips p d hM w
  let T := tetraOf p
  let u := faceUnit p d hM
  let q := faceHeight p d hM w
  let A := tetraFaceArea p
  let P := tetraFacePerimeter p
  have hFc : IsCompact F := hK.1.inter_right (strips_closed p d hM w)
  have hFv : Convex ℝ F := hK.2.1.inter (strips_convex p d hM w)
  have hTm : MeasurableSet T := ((finite_range p).isCompact_convexHull (𝕜:=ℝ)).measurableSet
  have hTF : T⊆F := subset_inter (convexHull_min (by rintro _ ⟨j,rfl⟩; exact hP j) hK.2.1)
    (tetra_inside_strips p d hd hM w hw hbal)
  have hr0 : r≤8/25 := hr'.trans (by norm_num)
  have hBallF : Metric.closedBall 0 r⊆F := subset_inter hBall
    (actual_inball_strips p d R hd hD hp w hw hRp hbal hM hE r hr0)
  have hTq (x : Space) (hx : x∈T) (i : Fin 4) : ⟪u i,x⟫_ℝ≤q i :=
    tetra_face_inside p d hd hp hM hE w hw hbal x hx i
  have hMetrics := tetra_face_metrics p d hD hp hE.2
  apply central_volume_lower F T hFc hTm hTF u q A r (fun i => le_of_lt ((by norm_num : (0:ℝ)<47/100).trans (hMetrics.1 i).1))
    hr.le hV hTq
  intro i
  let C := closedFaceCap F u q i
  have hCc : IsCompact C := hFc.inter_right (otherWalls_closed u q i)
  have hCv : Convex ℝ C := hFv.inter (otherWalls_convex u q i)
  have hu : ‖u i‖=1 := faceUnit_norm p d hd hp hM hE i
  have hQ : (9/100:ℝ)<q i := faceHeight_floor p d R hd hD hp hRp w hw (fun j => (hwP j).le) hbal hξ hM hE i
  let x := p (i+1)
  let y := p (i+2)
  let z := p (i+3)
  have hx : ⟪u i,x⟫_ℝ=q i := vertex_face_plane p d hd hM w hw hbal i _ (by fin_cases i <;> decide)
  have hy : ⟪u i,y⟫_ℝ=q i := vertex_face_plane p d hd hM w hw hbal i _ (by fin_cases i <;> decide)
  have hz : ⟪u i,z⟫_ℝ=q i := vertex_face_plane p d hd hM w hw hbal i _ (by fin_cases i <;> decide)
  have hA : (47/100:ℝ)<A i := (hMetrics.1 i).1
  have hP0 : 0≤P i := by dsimp [P,tetraFacePerimeter,trianglePerimeter]; positivity
  have hP1 : 3*Real.sqrt 3*A i≤(P i/2)^2 := by
    have hh := (hMetrics.1 i).2.2
    have hq' := (sq_le_sq₀ (Real.sqrt_nonneg _) hP0).2 hh
    rw [Real.sq_sqrt (by positivity [hA.le])] at hq'
    change 12*Real.sqrt 3*A i≤(P i)^2 at hq'
    nlinarith only [hq']
  have hTC : T⊆C := fun x hx => ⟨hTF hx,fun j _=>hTq x hx j⟩
  have hxC : x∈C := hTC (subset_convexHull ℝ _ ⟨i+1,rfl⟩)
  have hyC : y∈C := hTC (subset_convexHull ℝ _ ⟨i+2,rfl⟩)
  have hzC : z∈C := hTC (subset_convexHull ℝ _ ⟨i+3,rfl⟩)
  have hS := hSteiner (u i) x y z hu (hx.trans hy.symm) (hx.trans hz.symm)
  have hS' : ParallelAreaLaw (projectedFace (u i) x y z) (A i) (P i) := by
    change ParallelAreaLaw (projectedFace (u i) x y z) (sqrtGramFaceArea x y z) (trianglePerimeter x y z)
    unfold trianglePerimeter
    rw [norm_sub_rev y x,norm_sub_rev z x]
    exact hS
  apply physical_face_bonus C hCv hCc (u i) hu (q i) r (A i) (P i) hQ hr hr' hA hP0 hP1
    (projectedFace (u i) x y z) hS' (affine_face_base (u i) hu (q i) x y z hx hy hz C hCv hxC hyC hzC)
  intro h hh a ha
  refine ⟨hBallF ha.1,?_⟩
  intro j hj
  by_contra! hcontra
  have he : ⟪u i,a⟫_ℝ=h := ha.2
  exact circumcontact_inball_cross_one p d R hd hD hp w hw hRp hbal hwP hM hE r hr0 a ha.1 i j hj.symm
      (hh.le.trans_eq he.symm) hcontra.le

#print axioms central_from_contact_geometry
end
end OSP.PalCircumcontact
