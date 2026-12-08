import PachLines

open Set
namespace OSP.Pach

def sqDist (a b : Plane) : ℝ := (a.1-b.1)^2+(a.2-b.2)^2

theorem sqDist_nonneg (a b : Plane) : 0≤sqDist a b :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sqDist_pos {a b : Plane} (hne : a≠b) : 0<sqDist a b := by
  by_contra! h
  have h1 : (a.1-b.1)^2=0 := le_antisymm (by unfold sqDist at h; nlinarith [sq_nonneg (a.2-b.2)]) (sq_nonneg _)
  have h2 : (a.2-b.2)^2=0 := le_antisymm (by unfold sqDist at h; nlinarith [sq_nonneg (a.1-b.1)]) (sq_nonneg _)
  exact hne (Prod.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)))

theorem bary_unit_defect {p a b c : Plane} {x y z : ℝ}
    (ha : unitSite a) (hb : unitSite b) (hc : unitSite c)
    (h : PinBary p a b c x y z) :
    1-(p.1^2+p.2^2) = x*y*sqDist a b + x*z*sqDist a c + y*z*sqDist b c := by
  obtain ⟨hs,h1,h2⟩ := h
  unfold sqDist unitSite at *
  rw [h1,h2]
  linear_combination (1+x+y+z)*(-hs) -
    (x+y+z)*(x*ha+y*hb+z*hc)

theorem unit_pin_vertex {p a b c : Plane}
    (ha : unitSite a) (hb : unitSite b) (hc : unitSite c) (hp : unitSite p)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (h : ClosedPin p a b c) :
    p=a ∨ p=b ∨ p=c := by
  obtain ⟨x,y,z,hx,hy,hz,hbary⟩ := h
  have hh := bary_unit_defect ha hb hc hbary
  unfold unitSite at hp
  rw [hp,sub_self] at hh
  have hxy := mul_nonneg (mul_nonneg hx hy) (sqDist_nonneg a b)
  have hxz := mul_nonneg (mul_nonneg hx hz) (sqDist_nonneg a c)
  have hyz := mul_nonneg (mul_nonneg hy hz) (sqDist_nonneg b c)
  have he1 : x*y=0 := by
    refine (mul_eq_zero.mp (show (x*y)*sqDist a b=0 by linarith)).resolve_right (sqDist_pos hab).ne'
  have he2 : x*z=0 := by
    refine (mul_eq_zero.mp (show (x*z)*sqDist a c=0 by linarith)).resolve_right (sqDist_pos hac).ne'
  have he3 : y*z=0 := by
    refine (mul_eq_zero.mp (show (y*z)*sqDist b c=0 by linarith)).resolve_right (sqDist_pos hbc).ne'
  obtain ⟨hs,h1,h2⟩ := hbary
  by_cases hx' : x=0
  · rcases mul_eq_zero.mp he3 with hy'|hz'
    · have hz1 : z=1 := by linarith
      exact Or.inr (Or.inr (Prod.ext (by simp [hx',hy',hz1] at h1; exact h1)
        (by simp [hx',hy',hz1] at h2; exact h2)))
    · have hy1 : y=1 := by linarith
      exact Or.inr (Or.inl (Prod.ext (by simp [hx',hy1,hz'] at h1; exact h1)
        (by simp [hx',hy1,hz'] at h2; exact h2)))
  · have hy' := (mul_eq_zero.mp he1).resolve_left hx'
    have hz' := (mul_eq_zero.mp he2).resolve_left hx'
    have hx1 : x=1 := by linarith
    exact Or.inl (Prod.ext (by simp [hx1,hy',hz'] at h1; exact h1)
      (by simp [hx1,hy',hz'] at h2; exact h2))

theorem closed_nonstrict_chord {p a b c : Plane} (h : ClosedPin p a b c)
    (hn : ¬StrictPin p a b c) :
    chordLine a b p ∨ chordLine a c p ∨ chordLine b c p := by
  obtain ⟨x,y,z,hx,hy,hz,hbary⟩ := h
  have zero : x=0 ∨ y=0 ∨ z=0 := by
    by_contra! he
    exact hn ⟨x,y,z,lt_of_le_of_ne hx he.1.symm,lt_of_le_of_ne hy he.2.1.symm,
      lt_of_le_of_ne hz he.2.2.symm,hbary⟩
  obtain ⟨hs,h1,h2⟩ := hbary
  rcases zero with hx'|hy'|hz'
  · refine Or.inr (Or.inr ⟨z,?_ ,?_⟩)
    · linear_combination h1 + a.1*hx' - b.1*hx' + b.1*hs
    · linear_combination h2 + a.2*hx' - b.2*hx' + b.2*hs
  · refine Or.inr (Or.inl ⟨z,?_ ,?_⟩)
    · linear_combination h1 + b.1*hy' - a.1*hy' + a.1*hs
    · linear_combination h2 + b.2*hy' - a.2*hy' + a.2*hs
  · refine Or.inl ⟨y,?_ ,?_⟩
    · linear_combination h1 + c.1*hz' - a.1*hz' + a.1*hs
    · linear_combination h2 + c.2*hz' - a.2*hz' + a.2*hs

theorem strictPin_unitDisk {p a b c : Plane} (ha : unitSite a) (hb : unitSite b)
    (hc : unitSite c) (hab : a≠b) (h : StrictPin p a b c) : p.1^2+p.2^2<1 := by
  obtain ⟨x,y,z,hx,hy,hz,hbary⟩ := h
  have hh := bary_unit_defect ha hb hc hbary
  have hp := mul_pos (mul_pos hx hy) (sqDist_pos hab)
  have hq := mul_nonneg (mul_nonneg hx.le hz.le) (sqDist_nonneg a c)
  have hr := mul_nonneg (mul_nonneg hy.le hz.le) (sqDist_nonneg b c)
  linarith

theorem det_zero_chord {a b c : Plane} (hab : a≠b)
    (h : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=0) :
    chordLine a b c := by
  by_cases hx : b.1-a.1=0
  · have hy : b.2-a.2≠0 := fun he =>
      hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp he).symm)
    have hz : c.1-a.1=0 := by
      have hp : (b.2-a.2)*(c.1-a.1)=0 := by rw [hx,zero_mul,zero_sub,neg_eq_zero] at h; exact h
      exact (mul_eq_zero.mp hp).resolve_left hy
    exact ⟨(c.2-a.2)/(b.2-a.2),by rw [hx,mul_zero,add_zero]; exact sub_eq_zero.mp hz,
      by rw [div_mul_cancel₀ _ hy]; ring⟩
  · refine ⟨(c.1-a.1)/(b.1-a.1),by rw [div_mul_cancel₀ _ hx]; ring,?_⟩
    have hh : c.2-a.2 = (c.1-a.1)*(b.2-a.2)/(b.1-a.1) := by
      apply (eq_div_iff hx).mpr
      linear_combination h
    rw [div_mul_eq_mul_div]
    linarith

theorem circle_nondegenerate_det {a b c : Plane} (ha : unitSite a) (hb : unitSite b)
    (hc : unitSite c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)≠0 := by
  intro h
  exact (chordLine_unit_eq ha hb hc hab (det_zero_chord hab h)).elim hac.symm hbc.symm

#print axioms unit_pin_vertex
#print axioms closed_nonstrict_chord
end OSP.Pach
