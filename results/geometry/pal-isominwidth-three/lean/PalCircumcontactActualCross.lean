import PalCircumcontactPhysicalStrip
import PalCircumcontactFaces
import PalCircumcontactFaceCross

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

theorem axisPoint_surjective (p : Fin 4→Space) (d : ℝ) (hd : 0<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (hE : deficitSum p d<1) : Function.Surjective (axisPoint p) := by
  intro z
  obtain ⟨y,hy⟩ := (axesLinear_bijective p d hd hp hE).2 (z-affineCenter p)
  exact ⟨y,by unfold axisPoint; rw [hy]; abel⟩

theorem facePlane_chart_zero (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hp : ∀ i j,‖p i-p j‖≤d)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (w : Fin 4→ℝ) (hw : (∑ i,w i)=1) (hbal : (∑ i,w i • p i)=0)
    (i : Fin 4) (y : Fin 3→ℝ)
    (hh : ⟪faceUnit p d hM i,axisPoint p y⟫_ℝ=faceHeight p d hM w i) : chartWeight y i=0 := by
  have he := faceUnit_inner_subheight p d hd hM w hw hbal i y
  have hD := faceNormal_norm_pos p d hd hp hM hE i
  rw [hh,sub_self] at he
  have hg : 0<gScale d := by unfold gScale; positivity
  have h' := (div_eq_zero_iff).1 he.symm
  exact ((mul_eq_zero.1 (h'.resolve_right hD.ne')).resolve_left (by positivity : 4*gScale d≠0))

theorem circumcontact_inball_cross_one (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : 23/20<d)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0) (hwP : ∀ i,0<w i)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (r : ℝ) (hr : r≤8/25) (x : Space) (hx : x∈Metric.closedBall 0 r)
    (i j : Fin 4) (hij : i≠j) (hi : faceHeight p d hM w i≤⟪faceUnit p d hM i,x⟫_ℝ)
    (hj : faceHeight p d hM w j≤⟪faceUnit p d hM j,x⟫_ℝ) : False := by
  have hE1 : deficitSum p d<1 := hE.2.trans_lt (by norm_num)
  have hS : 0<gScale d := by unfold gScale; positivity
  have HQ (k : Fin 4) : 0<faceHeight p d hM w k := by
    have hn := faceNormal_norm_pos p d hd hp hM hE k
    have hpw := hwP k
    unfold faceHeight
    positivity
  obtain ⟨z,hzi,hzj,hz⟩ := ball_cross_two_faces (faceUnit p d hM i) (faceUnit p d hM j) x
    (faceUnit_norm p d hd hp hM hE i) (faceUnit_norm p d hd hp hM hE j)
    (faceUnit_negative p d hd hp hM hE i j hij).le
    (faceHeight p d hM w i) (faceHeight p d hM w j) (HQ i) (HQ j) hi hj
  obtain ⟨y,rfl⟩ := axisPoint_surjective p d hd hp hE1 z
  obtain ⟨k,hk⟩ := chart_edge_in_strip y i j hij
    (facePlane_chart_zero p d hd hp hM hE w hw hbal i y hzi)
    (facePlane_chart_zero p d hd hp hM hE w hw hbal j y hzj)
  have hy : axisPoint p y ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    exact hz.trans hx
  have hh := inball_inside_open_strips p d R hd hD hp w hw hR hbal hM hE r hr y hy k
  rw [hk] at hh
  exact lt_irrefl _ hh

#print axioms circumcontact_inball_cross_one
end
end OSP.PalCircumcontact
