import PachTrig
import PachFiniteCore
namespace OSP.Pach
noncomputable section
open Real Set

theorem strict_center_angular {a b c : ℝ} (hab : 0<b-a) (hbc : 0<c-b) (hca : 0<a+2*π-c)
    (hab' : b-a<π) (hbc' : c-b<π) (hca' : a+2*π-c<π) :
    StrictPin (0,0) (circlePoint a) (circlePoint b) (circlePoint c) := by
  let x := sin (c-b)
  let y := sin (a+2*π-c)
  let z := sin (b-a)
  have hx : 0<x := sin_pos_of_pos_of_lt_pi hbc hbc'
  have hy : 0<y := sin_pos_of_pos_of_lt_pi hca hca'
  have hz : 0<z := sin_pos_of_pos_of_lt_pi hab hab'
  let d := x+y+z
  have hd : 0<d := by dsimp [d]; positivity
  have he : sin (a-c)=y := by
    dsimp [y]
    rw [show a+2*π-c=(a-c)+2*π by ring,sin_add_two_pi]
  have h₁ := det_cancel a b c 1 0
  have h₂ := det_cancel a b c 0 1
  rw [he] at h₁ h₂
  simp only [rayDot, mul_zero, mul_one, add_zero, zero_add] at h₁ h₂
  refine ⟨x/d,y/d,z/d,div_pos hx hd,div_pos hy hd,div_pos hz hd,?_,?_,?_⟩
  · rw [← add_div,← add_div]
    exact div_self hd.ne'
  · simp only [circlePoint,Prod.fst]
    field_simp [hd.ne']
    linarith
  · simp only [circlePoint,Prod.snd]
    field_simp [hd.ne']
    linarith

theorem alternating_three_arcs_strict :
    ∀ a∈Ioo 0 (π/3), ∀ b∈Ioo (2*π/3) π, ∀ c∈Ioo (4*π/3) (5*π/3),
      StrictPin (0,0) (circlePoint a) (circlePoint b) (circlePoint c) := by
  intro a ha b hb c hc
  exact strict_center_angular (by linarith [ha.2,hb.1,pi_pos])
    (by linarith [hb.2,hc.1,pi_pos]) (by linarith [ha.1,hc.2,pi_pos])
    (by linarith [ha.1,hb.2]) (by linarith [hb.1,hc.2]) (by linarith [ha.2,hc.1])

#print axioms alternating_three_arcs_strict
end
end OSP.Pach
