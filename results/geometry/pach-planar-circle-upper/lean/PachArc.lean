import PachTrig
import PachFiniteCore
namespace OSP.Pach
noncomputable section
open Real Set

lemma rayDot_circle (u t : ℝ) :
    rayDot u (circlePoint t).1 (circlePoint t).2 = cos (t-u) := by
  rw [cos_sub]
  simp only [rayDot, circlePoint]
  ring

lemma cos_le_chord {d s : ℝ} (hd : 0≤d) (h₁ : d≤s) (h₂ : s≤2*π-d) :
    cos s ≤ cos d := by
  by_cases h : s≤π
  · exact strictAntiOn_cos.antitoneOn ⟨hd,h₁.trans h⟩ ⟨hd.trans h₁,h⟩ h₁
  · have he : cos s = cos (2*π-s) := by
      rw [show 2*π-s = -s+2*π by ring,cos_add_two_pi,cos_neg]
    rw [he]
    exact strictAntiOn_cos.antitoneOn ⟨hd,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)

lemma chord_at_closed_pin (a b t : ℝ) (hab : a≤b) (hat : b≤t) (hta : t≤a+2*π)
    (p : Plane) (hp : ClosedPin p (circlePoint a) (circlePoint b) (circlePoint t)) :
    rayDot ((a+b)/2) p.1 p.2 ≤ cos ((b-a)/2) := by
  have hleft : rayDot ((a+b)/2) (circlePoint a).1 (circlePoint a).2 = cos ((b-a)/2) := by
    rw [rayDot_circle, show a-(a+b)/2 = -((b-a)/2) by ring,cos_neg]
  have hright : rayDot ((a+b)/2) (circlePoint b).1 (circlePoint b).2 = cos ((b-a)/2) := by
    rw [rayDot_circle, show b-(a+b)/2=(b-a)/2 by ring]
  have hthird : rayDot ((a+b)/2) (circlePoint t).1 (circlePoint t).2 ≤ cos ((b-a)/2) := by
    rw [rayDot_circle]
    exact cos_le_chord (by linarith) (by linarith) (by linarith)
  obtain ⟨x,y,z,_,_,hz,hs,hx,hy⟩ := hp
  calc
    rayDot ((a+b)/2) p.1 p.2 =
        x*rayDot ((a+b)/2) (circlePoint a).1 (circlePoint a).2 +
        y*rayDot ((a+b)/2) (circlePoint b).1 (circlePoint b).2 +
        z*rayDot ((a+b)/2) (circlePoint t).1 (circlePoint t).2 := by
      simp only [rayDot, hx, hy]
      ring
    _ ≤ (x+y+z)*cos ((b-a)/2) := by
      rw [hleft, hright, add_mul, add_mul]
      gcongr
    _ = _ := by rw [hs,one_mul]

lemma closedPin_rotate {p a b c : Plane} (h : ClosedPin p a b c) :
    ClosedPin p b c a := by
  obtain ⟨x,y,z,hx,hy,hz,hs,h₁,h₂⟩ := h
  exact ⟨y,z,x,hy,hz,hx,by linarith, by linarith, by linarith⟩

lemma circlePoint_period (a : ℝ) : circlePoint (a+2*π)=circlePoint a := by
  simp [circlePoint,cos_add_two_pi,sin_add_two_pi]

theorem equal_short_arc_gaps (a b c : ℝ) (p : Plane)
    (hab : a+π/3 < b) (hbc : b+π/3 < c) (hca : c+π/3 < a+2*π)
    (hp : ∀ x∈Icc a (a+π/3), ∀ y∈Icc b (b+π/3), ∀ z∈Icc c (c+π/3),
      ClosedPin p (circlePoint x) (circlePoint y) (circlePoint z)) :
    b-a-π/3=c-b-π/3 ∧ c-b-π/3=a+2*π-c-π/3 := by
  have L : 0≤π/3 := by positivity
  have h₁ := chord_at_closed_pin a (b+π/3) c (by linarith) (by linarith) (by linarith)
    p (hp a ⟨le_rfl,by linarith⟩ (b+π/3) ⟨by linarith,le_rfl⟩ c ⟨le_rfl,by linarith⟩)
  have h₂ := chord_at_closed_pin b (c+π/3) (a+2*π) (by linarith) (by linarith) (by linarith)
    p (by
      rw [circlePoint_period]
      exact closedPin_rotate (hp a ⟨le_rfl,by linarith⟩ b ⟨le_rfl,by linarith⟩ (c+π/3) ⟨by linarith,le_rfl⟩))
  have h₃ := chord_at_closed_pin c (a+2*π+π/3) (b+2*π) (by linarith) (by linarith) (by linarith)
    p (by
      rw [show a+2*π+π/3=(a+π/3)+2*π by ring,circlePoint_period,circlePoint_period]
      exact closedPin_rotate (closedPin_rotate (hp (a+π/3) ⟨by linarith,le_rfl⟩
            b ⟨le_rfl,by linarith⟩ c ⟨le_rfl,by linarith⟩)))
  apply chord_three_gaps _ _ _ ((a+(b+π/3))/2) ((b+(c+π/3))/2) ((c+(a+2*π+π/3))/2)
    p.1 p.2 (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring)
  · convert h₁ using 2 <;> ring
  · convert h₂ using 2 <;> ring
  · convert h₃ using 2 <;> ring

theorem cyclic_arc_box_short (a b c x y z : ℝ) (p : Plane)
    (hab : a+x < b) (hbc : b+y < c) (hca : c+z < a+2*π)
    (hp : ∀ i∈Icc a (a+x), ∀ j∈Icc b (b+y), ∀ k∈Icc c (c+z),
      ClosedPin p (circlePoint i) (circlePoint j) (circlePoint k)) :
    x≤π/3 ∨ y≤π/3 ∨ z≤π/3 := by
  by_contra! h
  obtain ⟨hx,hy,hz⟩ := h
  have lower (d : ℝ) (hd : a≤d) (hd' : d+π/3≤a+x) :
      b-d-π/3=c-b-π/3 := by
    exact (equal_short_arc_gaps d b c p (by linarith) (by linarith) (by linarith)
      (by intro i hi j hj k hk; exact hp i ⟨hd.trans hi.1,hi.2.trans hd'⟩
           j ⟨hj.1,by linarith [hj.2]⟩ k ⟨hk.1,by linarith [hk.2]⟩)).1
  have h₁ := lower a le_rfl (by linarith)
  have h₂ := lower (a+x-π/3) (by linarith) (by linarith)
  linarith

#print axioms cyclic_arc_box_short
end
end OSP.Pach
