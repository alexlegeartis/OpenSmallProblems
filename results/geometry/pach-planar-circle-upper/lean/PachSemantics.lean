import PachFiniteCore
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Hull

open Set
namespace OSP.Pach
noncomputable section

theorem closedPin_iff_convexHull {p a b c : Plane} :
    ClosedPin p a b c ↔ p ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  let K : Set Plane := {q | ClosedPin q a b c}
  have hK : Convex ℝ K := by
    intro u hu v hv r s hr hs hrs
    obtain ⟨x,y,z,hx,hy,hz,hu',hu1,hu2⟩ := hu
    obtain ⟨x',y',z',hx',hy',hz',hv',hv1,hv2⟩ := hv
    refine ⟨r*x+s*x',r*y+s*y',r*z+s*z',by positivity,by positivity,by positivity,?_⟩
    refine ⟨?_ ,?_ ,?_⟩
    · linear_combination r*hu'+s*hv'+hrs
    · change r*u.1+s*v.1=_
      linear_combination r*hu1+s*hv1
    · change r*u.2+s*v.2=_
      linear_combination r*hu2+s*hv2
  have hsub : ({a,b,c}:Set Plane) ⊆ K := by
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by simp [PinBary]⟩
    · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by simp [PinBary]⟩
    · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by simp [PinBary]⟩
  refine ⟨?_,fun h => show p∈K from (convexHull_min hsub hK) h⟩
  rintro ⟨x,y,z,hx,hy,hz,hs,h1,h2⟩
  let C := convexHull ℝ ({a,b,c}:Set Plane)
  have hCo : Convex ℝ C := convex_convexHull ℝ _
  have ha : a∈C := subset_convexHull ℝ _ (by simp)
  have hb : b∈C := subset_convexHull ℝ _ (by simp)
  have hc : c∈C := subset_convexHull ℝ _ (by simp)
  by_cases h : y+z=0
  · have hy0 : y=0 := by linarith
    have hz0 : z=0 := by linarith
    have hx1 : x=1 := by linarith
    have he : p=a := Prod.ext (by simpa [hx1,hy0,hz0] using h1) (by simpa [hx1,hy0,hz0] using h2)
    rw [he]
    exact ha
  · have hpos : 0<y+z := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have he : y/(y+z)+z/(y+z)=1 := by rw [← add_div,div_self h]
    have hd := hCo hb hc (div_nonneg hy hpos.le) (div_nonneg hz hpos.le) he
    have hFin := hCo ha hd hx hpos.le (by linarith : x+(y+z)=1)
    have hp : p=x • a + (y+z) • ((y/(y+z)) • b + (z/(y+z)) • c) := by
      apply Prod.ext
      · change p.1=x*a.1 + (y+z)*(y/(y+z)*b.1+z/(y+z)*c.1)
        field_simp [h]
        linear_combination h1
      · change p.2=x*a.2 + (y+z)*(y/(y+z)*b.2+z/(y+z)*c.2)
        field_simp [h]
        linear_combination h2
    rw [hp]
    exact hFin

def determinant (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def coeffY (a b c p : Plane) : ℝ :=
  ((p.1-a.1)*(c.2-a.2)-(p.2-a.2)*(c.1-a.1))/determinant a b c

def coeffZ (a b c p : Plane) : ℝ :=
  ((b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1))/determinant a b c

def coeffX (a b c p : Plane) : ℝ := 1-coeffY a b c p-coeffZ a b c p

theorem coeffP (a b c p : Plane) (hd : determinant a b c≠0) :
    PinBary p a b c (coeffX a b c p) (coeffY a b c p) (coeffZ a b c p) := by
  unfold PinBary coeffX coeffY coeffZ
  refine ⟨by ring,?_ ,?_⟩
  all_goals field_simp [hd]; unfold determinant; ring

theorem coeff_unique {p a b c : Plane} {x y z : ℝ}
    (hd : determinant a b c≠0) (h : PinBary p a b c x y z) :
    coeffX a b c p=x ∧ coeffY a b c p=y ∧ coeffZ a b c p=z := by
  obtain ⟨hs,hp,hq⟩ := h
  have hY : coeffY a b c p=y := by
    unfold coeffY
    apply (div_eq_iff hd).mpr
    unfold determinant
    linear_combination (c.2-a.2)*hp - (c.1-a.1)*hq +
      (a.1*(c.2-a.2)-a.2*(c.1-a.1))*hs
  have hZ : coeffZ a b c p=z := by
    unfold coeffZ
    apply (div_eq_iff hd).mpr
    unfold determinant
    linear_combination (b.1-a.1)*hq - (b.2-a.2)*hp +
      ((b.1-a.1)*a.2-(b.2-a.2)*a.1)*hs
  have hX : coeffX a b c p=x := by unfold coeffX; rw [hY,hZ]; linarith
  exact ⟨hX,hY,hZ⟩

theorem strictPin_iff_coeff {p a b c : Plane} (hd : determinant a b c≠0) :
    StrictPin p a b c ↔ 0<coeffX a b c p ∧ 0<coeffY a b c p ∧ 0<coeffZ a b c p := by
  refine ⟨?_,fun ⟨hx,hy,hz⟩ => ⟨_,_,_,hx,hy,hz,coeffP a b c p hd⟩⟩
  rintro ⟨x,y,z,hx,hy,hz,h⟩
  obtain ⟨hX,hY,hZ⟩ := coeff_unique hd h
  rw [hX,hY,hZ]
  exact ⟨hx,hy,hz⟩

theorem closedPin_iff_coeff {p a b c : Plane} (hd : determinant a b c≠0) :
    ClosedPin p a b c ↔ 0≤coeffX a b c p ∧ 0≤coeffY a b c p ∧ 0≤coeffZ a b c p := by
  refine ⟨?_,fun ⟨hx,hy,hz⟩ => ⟨_,_,_,hx,hy,hz,coeffP a b c p hd⟩⟩
  rintro ⟨x,y,z,hx,hy,hz,h⟩
  obtain ⟨hX,hY,hZ⟩ := coeff_unique hd h
  rw [hX,hY,hZ]
  exact ⟨hx,hy,hz⟩

theorem strictPin_interior {p a b c : Plane} (hd : determinant a b c≠0)
    (h : StrictPin p a b c) : p ∈ interior (convexHull ℝ ({a,b,c} : Set Plane)) := by
  let U := {p : Plane | 0<coeffX a b c p ∧ 0<coeffY a b c p ∧ 0<coeffZ a b c p}
  have hCy : Continuous (coeffY a b c) := by unfold coeffY determinant; fun_prop
  have hCz : Continuous (coeffZ a b c) := by unfold coeffZ determinant; fun_prop
  have hCx : Continuous (coeffX a b c) := (continuous_const.sub hCy).sub hCz
  have ho : IsOpen U := (isOpen_lt continuous_const hCx).inter
    ((isOpen_lt continuous_const hCy).inter (isOpen_lt continuous_const hCz))
  have hU : U ⊆ convexHull ℝ ({a,b,c} : Set Plane) := fun p hp =>
    closedPin_iff_convexHull.mp (strictPin_closedPin ((strictPin_iff_coeff hd).mpr hp))
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ((strictPin_iff_coeff hd).mp h)) hU)

private theorem near_direction (p v : Plane) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ ε : ℝ, 0<ε ∧ dist (p + ε • v) p < ρ := by
  let ε := ρ/(1+|v.1|+|v.2|)
  have hden : 0 < 1+|v.1|+|v.2| := by positivity
  have he : 0<ε := div_pos hρ hden
  refine ⟨ε,he,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · change |p.1+ε*v.1-p.1| < ρ
    rw [show p.1+ε*v.1-p.1=ε*v.1 by ring,abs_mul,abs_of_pos he]
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [abs_nonneg v.2])
  · change |p.2+ε*v.2-p.2| < ρ
    rw [show p.2+ε*v.2-p.2=ε*v.2 by ring,abs_mul,abs_of_pos he]
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [abs_nonneg v.1])

theorem interior_strictPin {p a b c : Plane} (hd : determinant a b c≠0)
    (h : p ∈ interior (convexHull ℝ ({a,b,c} : Set Plane))) : StrictPin p a b c := by
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let x := coeffX a b c p
  let y := coeffY a b c p
  let z := coeffZ a b c p
  have hp : PinBary p a b c x y z := coeffP a b c p hd
  obtain ⟨hs,hp1,hp2⟩ := hp
  have hnon (q : Plane) (hq : dist q p < ρ) :
      0≤coeffX a b c q ∧ 0≤coeffY a b c q ∧ 0≤coeffZ a b c q :=
    (closedPin_iff_coeff hd).mp (closedPin_iff_convexHull.mpr (hBall hq))
  refine ⟨x,y,z,?_,?_,?_,⟨hs,hp1,hp2⟩⟩
  · obtain ⟨ε,he,hNear⟩ := near_direction p (b-a) hρ
    let q := p + ε • (b-a)
    have hB : PinBary q a b c (x-ε) (y+ε) z := by
      refine ⟨by linarith,?_ ,?_⟩
      · change p.1+ε*(b.1-a.1)=_
        linear_combination hp1
      · change p.2+ε*(b.2-a.2)=_
        linear_combination hp2
    have H := (hnon q hNear).1
    rw [(coeff_unique hd hB).1] at H
    linarith
  · obtain ⟨ε,he,hNear⟩ := near_direction p (a-b) hρ
    let q := p + ε • (a-b)
    have hB : PinBary q a b c (x+ε) (y-ε) z := by
      refine ⟨by linarith,?_ ,?_⟩
      · change p.1+ε*(a.1-b.1)=_
        linear_combination hp1
      · change p.2+ε*(a.2-b.2)=_
        linear_combination hp2
    have H := (hnon q hNear).2.1
    rw [(coeff_unique hd hB).2.1] at H
    linarith
  · obtain ⟨ε,he,hNear⟩ := near_direction p (a-c) hρ
    let q := p + ε • (a-c)
    have hB : PinBary q a b c (x+ε) y (z-ε) := by
      refine ⟨by linarith,?_ ,?_⟩
      · change p.1+ε*(a.1-c.1)=_
        linear_combination hp1
      · change p.2+ε*(a.2-c.2)=_
        linear_combination hp2
    have H := (hnon q hNear).2.2
    rw [(coeff_unique hd hB).2.2] at H
    linarith

theorem strictPin_iff_interior {p a b c : Plane} (hd : determinant a b c≠0) :
    StrictPin p a b c ↔ p∈interior (convexHull ℝ ({a,b,c}:Set Plane)) :=
  ⟨strictPin_interior hd,interior_strictPin hd⟩

#print axioms strictPin_iff_interior
#print axioms closedPin_iff_convexHull
#print axioms strictPin_interior
end
end OSP.Pach
