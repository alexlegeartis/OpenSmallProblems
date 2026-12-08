import PalCircumcontactPhysicalStrip

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Matrix
noncomputable section

def stripWidth (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 3) : ℝ :=
  2*gScale d/‖dualVector p d hM (axisUnit i)‖

def stripUnit (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (i : Fin 3) : Space :=
  ‖dualVector p d hM (axisUnit i)‖⁻¹ • dualVector p d hM (axisUnit i)

def stripEdgeLevel (p : Fin 4→Space) (d : ℝ) (hM : gramSolid p d) (w : Fin 4→ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  (stripWidth p d hM i/2)*(s-equilibriumCoord w i)

theorem dual_axis_norm_pos (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    0<‖dualVector p d hM (axisUnit i)‖ := by
  have ha := dual_axis_norm p d hd hM i
  have hs : 0<gScale d := by unfold gScale; positivity
  apply lt_of_le_of_ne (norm_nonneg _)
  intro hz
  rw [←hz,zero_pow (by decide)] at ha
  exact (mul_pos hs (reciprocalDual_pos p d hM i)).ne' ha.symm

theorem stripUnit_norm (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    ‖stripUnit p d hM i‖=1 := by
  have ha := dual_axis_norm_pos p d hd hM i
  unfold stripUnit
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne']

theorem stripUnit_height (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d)
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (i : Fin 3) (y : Fin 3→ℝ) :
    ⟪stripUnit p d hM i,axisPoint p y⟫_ℝ=stripEdgeLevel p d hM w i (y i) := by
  unfold stripUnit stripEdgeLevel stripWidth
  rw [real_inner_smul_left,point_inner_dual p d hd hM w hw hbal,inner_axisUnit]
  change ‖dualVector p d hM (axisUnit i)‖⁻¹ * (gScale d*(y i-equilibriumCoord w i))=_
  ring

theorem strip_width_pos (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    0<stripWidth p d hM i := by
  have hs : 0<gScale d := by unfold gScale; positivity
  exact div_pos (by positivity) (dual_axis_norm_pos p d hd hM i)

theorem strip_width_sq (p : Fin 4→Space) (d : ℝ) (hd : 0<d) (hM : gramSolid p d) (i : Fin 3) :
    (stripWidth p d hM i)^2=(d^2/2)*reciprocalDual p d hM i := by
  have h : stripWidth p d hM i=2*((d/Real.sqrt 8)*Real.sqrt (reciprocalDual p d hM i)) := by
    rw [←strip_scale_from_dual p d hd hM]; unfold stripWidth; ring
  rw [h,mul_pow,mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
  have hn : 0≤reciprocalDual p d hM i := by
    unfold reciprocalDual
    exact div_nonneg (by norm_num) (reciprocalDual_pos p d hM i).le
  rw [Real.sq_sqrt hn]
  ring

theorem strip_width_valid (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hD : 23/20<d) (hdU : d≤1183/1000)
    (hp : ∀ i j,‖p i-p j‖≤d) (w : Fin 4→ℝ) (hw : (∑ i,w i)=1)
    (hR : ∀ i,‖p i‖=R) (hbal : (∑ i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100)) (i : Fin 3) :
    stripWidth p d hM i∈Set.Ioo (1/2:ℝ) 1 := by
  let U := 1+deficitSum p d/2
  let x := dualCoord p d hM (axisUnit i) i
  have hu : 0<U := by dsimp [U]; have := hE.1; linarith
  have hx : 0<x := reciprocalDual_pos p d hM i
  have hg : 0<gScale d := by unfold gScale; positivity
  have hpos := dual_axis_norm_pos p d hd hM i
  have hlow := actual_strip_near_distance p d R hd hD hp w hw hR hbal hM hE i
  have hw' : stripWidth p d hM i=2*(gScale d/‖dualVector p d hM (axisUnit i)‖) := by unfold stripWidth; ring
  constructor
  · change (1/2:ℝ)<stripWidth p d hM i
    rw [hw']
    have hN : 0≤gScale d/‖dualVector p d hM (axisUnit i)‖ := by positivity
    have hH := mul_nonneg hN (abs_nonneg (equilibriumCoord w i))
    nlinarith only [hH,hlow]
  · change stripWidth p d hM i<1
    apply (sq_lt_sq₀ (strip_width_pos p d hd hM i).le zero_le_one).1
    rw [strip_width_sq p d hd hM i]
    have hn : normSq3 (axisUnit i)=1 := by rw [←inner3_self,inner_axisUnit]; simp [axisUnit]
    have hv := (actual_dual_norm_bounds p d hd hp hM hE (axisUnit i)).1
    rw [hn,dual_axis_norm p d hd hM i] at hv
    have hx' : 1/U≤x := le_of_mul_le_mul_left hv hg
    have hH : reciprocalDual p d hM i≤U := by
      unfold reciprocalDual
      change 1/x≤U
      apply (div_le_iff₀ hx).2
      have hR := (div_le_iff₀ hu).1 hx'
      simpa [mul_comm] using hR
    have hd2 := (sq_le_sq₀ hd.le (by norm_num : (0:ℝ)≤1183/1000)).2 hdU
    have hUt : U≤239/200 := by dsimp [U]; linarith only [hE.2]
    have h' := mul_le_mul (show d^2/2≤(1183/1000:ℝ)^2/2 by linarith only [hd2]) hUt hu.le (by positivity)
    have h0 := mul_le_mul_of_nonneg_left hH (show 0≤d^2/2 by positivity)
    have hnum : (1183/1000:ℝ)^2/2*(239/200)<1 := by norm_num
    norm_num
    exact (h0.trans h').trans_lt hnum

#print axioms strip_width_valid
end
end OSP.PalCircumcontact
