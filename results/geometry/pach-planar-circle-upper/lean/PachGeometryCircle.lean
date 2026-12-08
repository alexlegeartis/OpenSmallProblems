import PachCircleSharp
import PachSemantics

namespace OSP.Pach
open Real Set MeasureTheory
noncomputable section
local instance period_pos_geometry : Fact (0<2*π) := ⟨by positivity⟩

theorem pach_circle_convexHull_upper (p : Plane) (A B C : Set AngCircle)
    (h : ∀ a∈A, ∀ b∈B, ∀ c∈C, p∈convexHull ℝ ({circleSite a,circleSite b,circleSite c} : Set Plane)) :
    circleMass A≤1/6 ∨ circleMass B≤1/6 ∨ circleMass C≤1/6 := by
  apply pach_circle_mass_upper
  intro a ha b hb c hc
  exact closedPin_iff_convexHull.mpr (h a ha b hb c hc)

theorem pach_circle_interior_attained :
    ∃ A B C : Set AngCircle, MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
      circleMass A=1/6 ∧ circleMass B=1/6 ∧ circleMass C=1/6 ∧
      ∀ a∈A, ∀ b∈B, ∀ c∈C,
        (0,0)∈interior (convexHull ℝ ({circleSite a,circleSite b,circleSite c} : Set Plane)) := by
  -- Use the exact three open arcs, where strict angular gaps also make their chosen sites distinct.
  let a₀ : AngCircle := (π/6 : ℝ)
  let b₀ : AngCircle := (5*π/6 : ℝ)
  let c₀ : AngCircle := (3*π/2 : ℝ)
  have hm (c : AngCircle) : circleMass (Metric.ball c (π/6))=1/6 := by
    rw [circleMass,open_ball_measure,ENNReal.toReal_ofReal (by positivity)]
    field_simp [pi_ne_zero] <;> norm_num
  refine ⟨Metric.ball a₀ (π/6), Metric.ball b₀ (π/6), Metric.ball c₀ (π/6), measurableSet_ball,
    measurableSet_ball,measurableSet_ball,hm _,hm _,hm _,?_⟩
  intro a ha b hb c hc
  obtain ⟨x,hx,hxa⟩ := open_ball_repr ha
  obtain ⟨y,hy,hyb⟩ := open_ball_repr hb
  obtain ⟨z,hz,hzc⟩ := open_ball_repr hc
  rw [←hx,←hy,←hz,circleSite_coe,circleSite_coe,circleSite_coe]
  have hx' : x∈Ioo 0 (π/3) := ⟨by linarith [(abs_lt.mp hxa).1],by linarith [(abs_lt.mp hxa).2]⟩
  have hy' : y∈Ioo (2*π/3) π := ⟨by linarith [(abs_lt.mp hyb).1],by linarith [(abs_lt.mp hyb).2]⟩
  have hz' : z∈Ioo (4*π/3) (5*π/3) := ⟨by linarith [(abs_lt.mp hzc).1],by linarith [(abs_lt.mp hzc).2]⟩
  have distinct' (u v : ℝ) (h₁ : u<v) (h₂ : v-u<2*π) : circlePoint u≠circlePoint v := by
    intro he
    have hc := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    change cos u=cos v at hc
    change sin u=sin v at hs
    have hcos : cos (v-u)=1 := by rw [cos_sub,hc,hs]; nlinarith [cos_sq_add_sin_sq v]
    have hzero := (cos_eq_one_iff_of_lt_of_lt (x := v-u) (by linarith [pi_pos]) h₂).mp hcos
    linarith
  have hab := distinct' x y (by linarith [hx'.2,hy'.1,pi_pos]) (by linarith [hx'.1,hy'.2,pi_pos])
  have hac := distinct' x z (by linarith [hx'.2,hz'.1,pi_pos]) (by linarith [hx'.1,hz'.2,pi_pos])
  have hbc := distinct' y z (by linarith [hy'.2,hz'.1,pi_pos]) (by linarith [hy'.1,hz'.2,pi_pos])
  apply strictPin_interior
  · exact circle_nondegenerate_det (circlePoint_unit _) (circlePoint_unit _) (circlePoint_unit _) hab hac hbc
  · exact alternating_three_arcs_strict x hx' y hy' z hz'

#print axioms pach_circle_convexHull_upper
#print axioms pach_circle_interior_attained
end
end OSP.Pach
