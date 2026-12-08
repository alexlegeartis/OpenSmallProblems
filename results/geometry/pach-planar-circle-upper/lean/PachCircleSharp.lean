import PachCircleUpper
namespace OSP.Pach
open Real Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
local instance period_pos_sharp : Fact (0<2*π) := ⟨by positivity⟩

def circleMass (S : Set AngCircle) : ℝ := (volume S).toReal/(2*π)

lemma circleMass_threshold (S : Set AngCircle) :
    circleMass S≤1/6 ↔ volume S≤ENNReal.ofReal (π/3) := by
  rw [circleMass, div_le_iff₀ (show 0<2*π by positivity),
    show (1:ℝ)/6*(2*π)=π/3 by ring]
  have hfin : volume S≠⊤ :=
    (measure_mono (subset_univ S)).trans_lt (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_lt_top) |>.ne
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).symm

theorem pach_circle_mass_upper (p : Plane) (A B C : Set AngCircle)
    (h : ∀ a∈A, ∀ b∈B, ∀ c∈C, ClosedPin p (circleSite a) (circleSite b) (circleSite c)) :
    circleMass A≤1/6 ∨ circleMass B≤1/6 ∨ circleMass C≤1/6 := by
  simpa only [circleMass_threshold] using circle_uniform_closed_upper p A B C h

theorem pach_circle_mass_attained :
    ∃ A B C : Set AngCircle, MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
      circleMass A=1/6 ∧ circleMass B=1/6 ∧ circleMass C=1/6 ∧
      ∀ a∈A, ∀ b∈B, ∀ c∈C, StrictPin (0,0) (circleSite a) (circleSite b) (circleSite c) := by
  let a₀ : AngCircle := (π/6 : ℝ)
  let b₀ : AngCircle := (5*π/6 : ℝ)
  let c₀ : AngCircle := (3*π/2 : ℝ)
  have hm (c : AngCircle) : circleMass (ball c (π/6))=1/6 := by
    rw [circleMass,open_ball_measure,ENNReal.toReal_ofReal (by positivity)]
    field_simp [pi_ne_zero] <;> norm_num
  refine ⟨ball a₀ (π/6), ball b₀ (π/6), ball c₀ (π/6), measurableSet_ball,
    measurableSet_ball,measurableSet_ball,hm _,hm _,hm _,?_⟩
  intro a ha b hb c hc
  obtain ⟨x,hx,hxa⟩ := open_ball_repr ha
  obtain ⟨y,hy,hyb⟩ := open_ball_repr hb
  obtain ⟨z,hz,hzc⟩ := open_ball_repr hc
  rw [←hx,←hy,←hz,circleSite_coe,circleSite_coe,circleSite_coe]
  exact alternating_three_arcs_strict x ⟨by linarith [(abs_lt.mp hxa).1],by linarith [(abs_lt.mp hxa).2]⟩
    y ⟨by linarith [(abs_lt.mp hyb).1],by linarith [(abs_lt.mp hyb).2]⟩
    z ⟨by linarith [(abs_lt.mp hzc).1],by linarith [(abs_lt.mp hzc).2]⟩

#print axioms pach_circle_mass_upper
#print axioms pach_circle_mass_attained
end
end OSP.Pach
