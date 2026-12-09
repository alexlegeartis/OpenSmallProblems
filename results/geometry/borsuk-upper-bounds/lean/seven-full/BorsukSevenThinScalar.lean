import BorsukSevenThinCornersSound
namespace OSP.Borsuk.ThinCertificate

noncomputable def form7 (x y z : ℝ) : ℝ :=
  x^2+y^2+4*z^2-(x+y+4*z)^2/7

theorem form7_nonneg (x y z : ℝ) : 0≤form7 x y z := by
  unfold form7
  have hh : 0≤(x-y)^2+x^2+y^2+4*(x-z)^2+4*(y-z)^2+4*z^2 := by positivity
  linarith only [show (x-y)^2+x^2+y^2+4*(x-z)^2+4*(y-z)^2+4*z^2 =
    7*(x^2+y^2+4*z^2-(x+y+4*z)^2/7) by ring,hh]

theorem form7_line_lt {a b c A B C x M T : ℝ}
    (hx : 0≤x) (hxm : x≤M)
    (h0 : form7 A B C<T) (h1 : form7 (a*M+A) (b*M+B) (c*M+C)<T) :
    form7 (a*x+A) (b*x+B) (c*x+C)<T := by
  let d := 2*(a*A+b*B+4*c*C)-2*(a+b+4*c)*(A+B+4*C)/7
  have id (t : ℝ) : form7 (a*t+A) (b*t+B) (c*t+C) =
      form7 a b c*t^2+d*t+form7 A B C := by unfold form7 d; ring
  rw [id] at h1 ⊢
  exact quad_lt_corners (form7_nonneg _ _ _) hx hxm h0 h1

noncomputable def centerR (u s d : ℝ) : ℝ := form7 (s-u) (-u-d) (-u)

theorem centered_rect {u U s d k v D T : ℝ}
    (hu : 0≤u) (huU : u≤U) (hs : 0≤s) (hsM : s≤k*u+v)
    (hd : 0≤d) (hdD : d≤D)
    (H : ∀ U'∈([0,U] : List ℝ), ∀ S'∈([0,k*U'+v] : List ℝ), ∀ D'∈([0,D] : List ℝ),
      centerR U' S' D'<T) :
    centerR u s d<T := by
  have middle (s' : ℝ) (hs' : s'∈([0,k*u+v] : List ℝ))
      (d' : ℝ) (hd' : d'∈([0,D] : List ℝ)) : centerR u s' d'<T := by
    simp at hs'
    rcases hs' with rfl | rfl
    · have h0 := H 0 (by simp) 0 (by simp) d' hd'
      have h1 := H U (by simp) 0 (by simp) d' hd'
      have h' := @form7_line_lt (-1) (-1) (-1) 0 (-d') 0 u U T hu huU
      simpa [centerR,sub_eq_add_neg, add_comm (-d')] using
        h' (by simpa [centerR] using h0) (by simpa [centerR,sub_eq_add_neg, add_comm (-d')] using h1)
    · have h0 := H 0 (by simp) (k*0+v) (by simp) d' hd'
      have h1 := H U (by simp) (k*U+v) (by simp) d' hd'
      have he (t : ℝ) : centerR t (k*t+v) d' =
          form7 ((k-1)*t+v) ((-1)*t+(-d')) ((-1)*t+0) := by
        unfold centerR
        congr 1 <;> ring
      rw [he] at h1 ⊢
      exact form7_line_lt hu huU (by simpa [centerR] using h0) h1
  have hsD (d' : ℝ) (hd' : d'∈([0,D] : List ℝ)) : centerR u s d'<T := by
    have h0 := middle 0 (by simp) d' hd'
    have h1 := middle (k*u+v) (by simp) d' hd'
    have h' := @form7_line_lt 1 0 0 (-u) (-u-d') (-u) s (k*u+v) T hs hsM
    simpa [centerR,sub_eq_add_neg] using
      h' (by simpa [centerR] using h0) (by simpa [centerR,sub_eq_add_neg] using h1)
  have h' := @form7_line_lt 0 (-1) 0 (s-u) (-u) (-u) d D T hd hdD
  simpa [centerR,sub_eq_add_neg,add_comm (-u)] using
    h' (by simpa [centerR] using hsD 0 (by simp))
      (by simpa [centerR,sub_eq_add_neg,add_comm (-u)] using hsD D (by simp))

#print axioms form7_line_lt
#print axioms centered_rect
end OSP.Borsuk.ThinCertificate
