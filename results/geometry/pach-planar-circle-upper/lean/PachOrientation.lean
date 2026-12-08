import PachLift
import PachCenter
namespace OSP.Pach
open Real Set
noncomputable section

def wedge (o a b : Plane) := (a.1-o.1)*(b.2-o.2)-(a.2-o.2)*(b.1-o.1)

lemma wedge_lift (p : Plane) (hp : p.1^2+p.2^2<1) (a b : ℝ) :
    ∃ q : ℝ, 0<q ∧ wedge p (circlePoint a) (circlePoint b)=
      q*sin (liftRay p b-liftRay p a) := by
  obtain ⟨r,hr,ra₁,ra₂⟩ := liftRay_direction p hp a
  obtain ⟨s,hs,rb₁,rb₂⟩ := liftRay_direction p hp b
  refine ⟨r*s,mul_pos hr hs,?_⟩
  rw [wedge,ra₁,ra₂,rb₁,rb₂]
  simp only [circlePoint,sin_sub]
  ring

lemma wedge_bary (p a b c : Plane) (x y z : ℝ) (h : PinBary p a b c x y z) :
    wedge p a b=z*wedge a b c ∧ wedge p b c=x*wedge a b c ∧ wedge p c a=y*wedge a b c := by
  obtain ⟨hs,h₁,h₂⟩ := h
  simp only [wedge,h₁,h₂]
  constructor
  · linear_combination
      ((a.1*b.2-a.2*b.1)-a.1*(x*a.2+y*b.2+z*c.2)+a.2*(x*a.1+y*b.1+z*c.1))*0 +
      (a.2*b.1-a.1*b.2)*hs
  constructor
  · linear_combination (b.2*c.1-b.1*c.2)*hs
  · linear_combination (c.2*a.1-c.1*a.2)*hs

lemma strict_center_to_pin (p : Plane) (hp : p.1^2+p.2^2<1) (a b c : ℝ)
    (h : StrictPin (0,0) (circlePoint (liftRay p a)) (circlePoint (liftRay p b)) (circlePoint (liftRay p c))) :
    StrictPin p (circlePoint a) (circlePoint b) (circlePoint c) := by
  obtain ⟨x,y,z,hx,hy,hz,_,h₁,h₂⟩ := h
  obtain ⟨r,hr,ra₁,ra₂⟩ := liftRay_direction p hp a
  obtain ⟨s,hs,rb₁,rb₂⟩ := liftRay_direction p hp b
  obtain ⟨t,ht,rc₁,rc₂⟩ := liftRay_direction p hp c
  let x' := x/r
  let y' := y/s
  let z' := z/t
  have hx' : 0<x' := div_pos hx hr
  have hy' : 0<y' := div_pos hy hs
  have hz' : 0<z' := div_pos hz ht
  let d := x'+y'+z'
  have hd : 0<d := by dsimp [d]; positivity
  have sumOne : x'/d+y'/d+z'/d=1 := by rw [←add_div,←add_div]; exact div_self hd.ne'
  have e₁ : x'*((circlePoint a).1-p.1)+y'*((circlePoint b).1-p.1)+z'*((circlePoint c).1-p.1)=0 := by
    rw [ra₁,rb₁,rc₁]
    dsimp [x',y',z']
    field_simp
    linear_combination -h₁
  have e₂ : x'*((circlePoint a).2-p.2)+y'*((circlePoint b).2-p.2)+z'*((circlePoint c).2-p.2)=0 := by
    rw [ra₂,rb₂,rc₂]
    dsimp [x',y',z']
    field_simp
    linear_combination -h₂
  refine ⟨x'/d,y'/d,z'/d,div_pos hx' hd,div_pos hy' hd,div_pos hz' hd,sumOne,?_,?_⟩
  · field_simp [hd.ne']
    dsimp [d]
    linarith only [e₁]
  · field_simp [hd.ne']
    dsimp [d]
    linarith only [e₂]

theorem same_sign_wedges (p a b c : Plane) (h : StrictPin p a b c) (hd : wedge a b c ≠ 0) :
    (0<wedge p a b ∧ 0<wedge p b c ∧ 0<wedge p c a) ∨
    (wedge p a b<0 ∧ wedge p b c<0 ∧ wedge p c a<0) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := wedge_bary _ _ _ _ _ _ _ he
  rw [h₁,h₂,h₃]
  rcases lt_or_gt_of_ne hd with h | h
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hz h,mul_neg_of_pos_of_neg hx h,mul_neg_of_pos_of_neg hy h⟩
  · exact Or.inl ⟨mul_pos hz h,mul_pos hx h,mul_pos hy h⟩

#print axioms same_sign_wedges
end
end OSP.Pach
