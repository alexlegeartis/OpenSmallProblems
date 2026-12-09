import BorsukSevenThinScalar
namespace OSP.Borsuk.ThinCertificate

noncomputable def rawR (u s d : ℝ) : ℝ := (s-u)^2+(-u-d)^2+4*u^2
noncomputable def secondR (C E a b u s d : ℝ) : ℝ :=
  C*rawR u s d+E*max (s-u) 0*(a*u+b)

theorem second_rect {u U s d k v D T C E a b : ℝ}
    (hu : 0≤u) (huU : u≤U) (hs : 0≤s) (hsM : s≤k*u+v)
    (hd : 0≤d) (hdD : d≤D)
    (hC : 0≤C) (he : 0≤E) (ha : 0≤a) (hb : 0≤b)
    (hk : 1≤k) (hv : 0≤v)
    (H : ∀ U'∈([0,U] : List ℝ), ∀ S'∈([0,k*U'+v] : List ℝ), ∀ D'∈([0,D] : List ℝ),
      secondR C E a b U' S' D'<T) :
    secondR C E a b u s d<T := by
  have h1U (t : ℝ) (ht : 0≤t) (d' : ℝ) :
      secondR C E a b t 0 d'= (6*C)*t^2+(2*C*d')*t+C*d'^2 := by
    unfold secondR rawR
    rw [zero_sub,max_eq_right (neg_nonpos.mpr ht)]
    ring
  have h2U (t : ℝ) (ht : 0≤t) (d' : ℝ) :
      secondR C E a b t (k*t+v) d'=
        (C*((k-1)^2+5)+E*(k-1)*a)*t^2+
        (C*(2*(k-1)*v+2*d')+E*((k-1)*b+v*a))*t+
        (C*(v^2+d'^2)+E*v*b) := by
    unfold secondR rawR
    have h' : 0≤k*t+v-t := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) ht,hv]
    rw [max_eq_left h']
    ring
  have middle (s' : ℝ) (hs' : s'∈([0,k*u+v] : List ℝ))
      (d' : ℝ) (hd' : d'∈([0,D] : List ℝ)) : secondR C E a b u s' d'<T := by
    simp at hs'
    rcases hs' with rfl | rfl
    · have h0 := H 0 (by simp) 0 (by simp) d' hd'
      have h1 := H U (by simp) 0 (by simp) d' hd'
      rw [h1U u hu d']
      exact quad_lt_corners (by positivity : 0≤6*C) hu huU
        (by simpa [h1U] using h0) (by simpa [h1U U (hu.trans huU) d'] using h1)
    · have h0 := H 0 (by simp) (k*0+v) (by simp) d' hd'
      have h1 := H U (by simp) (k*U+v) (by simp) d' hd'
      rw [h2U 0 (by norm_num) d'] at h0
      rw [h2U u hu d']
      exact quad_lt_corners
        (add_nonneg (mul_nonneg hC (by positivity)) (mul_nonneg (mul_nonneg he (sub_nonneg.mpr hk)) ha))
        hu huU (by simpa using h0) (by simpa [h2U U (hu.trans huU) d'] using h1)
  have hsD (d' : ℝ) (hd' : d'∈([0,D] : List ℝ)) : secondR C E a b u s d'<T := by
    let A := C*((-u-d')^2+5*u^2)
    have hsEq (x : ℝ) : secondR C E a b u x d'=
        C*x^2+(-2*C*u)*x+A+(E*(a*u+b))*max (1*x+(-u)) 0 := by
      unfold A secondR rawR
      rw [show 1*x+(-u)=x-u by ring]
      ring
    have h0 := middle 0 (by simp) d' hd'
    have h1 := middle (k*u+v) (by simp) d' hd'
    rw [hsEq s]
    exact max_quad_lt_corners hC (by positivity : 0≤E*(a*u+b)) hs hsM
      (by simpa [hsEq] using h0) (by simpa [hsEq] using h1)
  let B := C*((s-u)^2+5*u^2)+E*max (s-u) 0*(a*u+b)
  have hdEq (x : ℝ) : secondR C E a b u s x=C*x^2+(2*C*u)*x+B := by
    unfold B secondR rawR
    ring
  rw [hdEq]
  exact quad_lt_corners hC hd hdD
    (by simpa [hdEq] using hsD 0 (by simp)) (by simpa [hdEq] using hsD D (by simp))

#print axioms second_rect
end OSP.Borsuk.ThinCertificate
