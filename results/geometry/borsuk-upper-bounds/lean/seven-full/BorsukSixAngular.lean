import BorsukSixDirections
open scoped BigOperators
namespace OSP.Borsuk

theorem evenFrame_energy {e : EvenWord 5} (x : Fin 5 → ℝ) :
    energy (evenFrame5 e x)=energy x := by
  simp [energy,evenFrame5,signedFrame,mul_pow,wordSign_sq]

theorem evenFrame_dot {e : EvenWord 5} (x y : Fin 5 → ℝ) :
    coordinatesDot (evenFrame5 e x) (evenFrame5 e y)=coordinatesDot x y :=
  signedFrame_dot (fun i => wordSign_sq (e.1 i))

theorem lower_to_even {x y : Fin 5 → ℝ} (hx : LowerHalf (547/500) x)
    (hyn : ∀ k, 0 ≤ y k) (hy : CornerValid y) : 0 ≤ coordinatesDot x y := by
  by_cases h : ∀ k, 0 ≤ x k
  · exact nonnegative_pair h hyn
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact one_negative_pair (lower_half_corner (by norm_num) hx) hy hi hyn

theorem six_lo_angle {l : AcuteLabel 5} {x y : Fin 5 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : sixLo l x) (hy : sixLo l y) :
    -(897/10000:ℝ) ≤ coordinatesDot x y := by
  cases l with
  | inl l =>
    obtain ⟨j,b⟩ := l
    exact (by norm_num : -(897/10000:ℝ) ≤ (1-(547/500)^2)/(1+(547/500)^2)).trans
      (five_normal_axes_inner_bound (by norm_num) (wordSign_sq b) hx hy ex ey)
  | inr e =>
    rw [← evenFrame_dot (e:=e)]
    exact lower_half_analytic_constant hx hy ((evenFrame_energy x).trans ex) ((evenFrame_energy y).trans ey)

theorem six_mid_lo_angle {l : AcuteLabel 5} {x y : Fin 5 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : sixLo l x) (hy : sixMid l y) :
    -(77/1000:ℝ) ≤ coordinatesDot x y := by
  cases l with
  | inl l =>
    obtain ⟨j,b⟩ := l
    exact axis_mid_lower_bound (wordSign_sq b) hx ex ey hy
  | inr e =>
    rw [← evenFrame_dot (e:=e)]
    have hhy : sixMidHalf (evenFrame5 e y) := hy
    rcases hhy with h|⟨j,a,ha,ha',hj,ht⟩
    · have hn := lower_to_even (show LowerHalf (547/500) (evenFrame5 e x) from hx)
          (fun i => (h i).1) (mid_even_corner ((evenFrame_energy y).trans ey) h)
      linarith only [hn]
    · exact directed_half_unit hx ((evenFrame_energy x).trans ex) ((evenFrame_energy y).trans ey)
        ha ha' hj ht

theorem six_up_lo_angle {l : AcuteLabel 5} {x y : Fin 5 → ℝ}
    (hx : sixLo l x) (hy : sixUp l y) : 0 ≤ coordinatesDot x y := by
  cases l with
  | inl l =>
    obtain ⟨j,b⟩ := l
    exact axis_upper_lower_nonneg (wordSign_sq b) hx hy
  | inr e =>
    rw [← evenFrame_dot (e:=e)]
    have hn : (∀ k,0 ≤ evenFrame5 e y k) ∧ CornerValid (evenFrame5 e y) := hy
    exact lower_to_even hx hn.1 hn.2

theorem lower_cap_mid {x : Fin 5 → ℝ} (h : sixMidHalf x) :
    ∃ j : Fin 5, (∀ k, k≠j → 0 ≤ x k) ∧ -(81/250:ℝ) ≤ x j := by
  rcases h with h|⟨j,a,ha,ha',hj,ht⟩
  · exact ⟨0,fun i _ => (h i).1, by linarith only [(h 0).1]⟩
  · exact ⟨j,fun i hi => ha.trans (ht i hi).1,by linarith only [ha',hj]⟩

theorem six_raised_angle {l : AcuteLabel 5} {x y : Fin 5 → ℝ}
    (ex : energy x=1) (ey : energy y=1)
    (hx : sixMid l x ∨ sixUp l x) (hy : sixMid l y ∨ sixUp l y) :
    -(2/3:ℝ) ≤ coordinatesDot x y := by
  cases l with
  | inl l =>
    obtain ⟨j,b⟩ := l
    have hX : 7/10 ≤ wordSign b*x j := hx.elim id (upper_axis_coordinate ex (wordSign_sq b))
    have hY : 7/10 ≤ wordSign b*y j := hy.elim id (upper_axis_coordinate ey (wordSign_sq b))
    exact raised_axis_pair (wordSign_sq b) ex ey hX hY
  | inr e =>
    rw [← evenFrame_dot (e:=e)]
    obtain ⟨j,hX,hXd⟩ : ∃ j : Fin 5, (∀ k, k≠j → 0 ≤ evenFrame5 e x k) ∧
        -(81/250:ℝ) ≤ evenFrame5 e x j := by
      rcases hx with h|h
      · exact lower_cap_mid h
      · have h' : (∀ k, 0 ≤ evenFrame5 e x k) ∧ CornerValid (evenFrame5 e x) := h
        exact ⟨0,fun k _ => h'.1 k,by linarith only [h'.1 0]⟩
    obtain ⟨k,hY,hYd⟩ : ∃ k : Fin 5, (∀ j, j≠k → 0 ≤ evenFrame5 e y j) ∧
        -(81/250:ℝ) ≤ evenFrame5 e y k := by
      rcases hy with h|h
      · exact lower_cap_mid h
      · have h' : (∀ k, 0 ≤ evenFrame5 e y k) ∧ CornerValid (evenFrame5 e y) := h
        exact ⟨0,fun k _ => h'.1 k,by linarith only [h'.1 0]⟩
    exact raised_half_pair ((evenFrame_energy x).trans ex) ((evenFrame_energy y).trans ey) hX hY hXd hYd

theorem six_extra_matching {b : Bool×Bool} {x y : Fin 5 → ℝ} (hx : extraSign b x) (hy : extraSign b y) :
    ∃ e f : Fin 5 → Bool, (∀ i,wordSign (e i)*x i=|x i|) ∧
      (∀ i,wordSign (f i)*y i=|y i|) ∧ 3 ≤ (signMatchFive e f).card := by
  obtain ⟨e,he,h3,h4,hx'⟩ := hx
  obtain ⟨f,hf,h3',h4',hy'⟩ := hy
  exact ⟨e,f,hx',hy',extra_match_five e f he hf (h3.trans h3'.symm) (h4.trans h4'.symm)⟩

#print axioms six_lo_angle
#print axioms six_mid_lo_angle
#print axioms six_up_lo_angle
#print axioms six_raised_angle
end OSP.Borsuk
