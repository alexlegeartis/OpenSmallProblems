import BorsukSevenThinLeaf
namespace OSP.Borsuk.ThinCertificate

/-- One-variable quadratic endpoint reduction, including a degenerate interval. -/
theorem quad_lt_corners {a b c x M T : ℝ}
    (ha : 0≤a) (hx : 0≤x) (hxm : x≤M)
    (h0 : c<T) (h1 : a*M^2+b*M+c<T) :
    a*x^2+b*x+c<T := by
  by_cases hM : M≤0
  · have hx0 : x=0 := by linarith
    simpa [hx0] using h0
  have hm : 0<M := lt_of_not_ge hM
  have hax : 0≤a*x*(M-x) := mul_nonneg (mul_nonneg ha hx) (sub_nonneg.mpr hxm)
  have hmix : M*(a*x^2+b*x+c)≤(M-x)*c+x*(a*M^2+b*M+c) := by
    have H := mul_nonneg hm.le hax
    nlinarith only [H]
  have hlt : (M-x)*c+x*(a*M^2+b*M+c)<M*T := by
    by_cases hx0 : x=0
    · subst x
      simpa using mul_lt_mul_of_pos_left h0 hm
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr hxm))
      (mul_lt_mul_of_pos_left h1 (lt_of_le_of_ne hx (Ne.symm hx0)))).trans_eq (by ring)
  exact lt_of_mul_lt_mul_left (hmix.trans_lt hlt) hm.le

/-- Addition of a nonnegative multiple of a positive-part affine
function preserves the endpoint test for a convex quadratic. -/
theorem max_quad_lt_corners {a b c e d f x M T : ℝ}
    (ha : 0≤a) (he : 0≤e) (hx : 0≤x) (hxm : x≤M)
    (h0 : c+e*max f 0<T) (h1 : a*M^2+b*M+c+e*max (d*M+f) 0<T) :
    a*x^2+b*x+c+e*max (d*x+f) 0<T := by
  have h0z : c<T := (le_add_of_nonneg_right (mul_nonneg he (le_max_right _ _))).trans_lt h0
  have h1z : a*M^2+b*M+c<T :=
    (le_add_of_nonneg_right (mul_nonneg he (le_max_right _ _))).trans_lt h1
  have h0a : c+e*f<T :=
    (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left (le_max_left _ _) he)).trans_lt h0
  have h1a : a*M^2+(b+e*d)*M+(c+e*f)<T := by
    have h := (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (le_max_left (d*M+f) 0) he)
      ).trans_lt h1
    linarith only [h]
  have hz := quad_lt_corners ha hx hxm h0z h1z
  have hf := quad_lt_corners ha hx hxm h0a h1a
  by_cases hh : d*x+f≤0
  · rw [max_eq_right hh,mul_zero,add_zero]
    exact hz
  · rw [max_eq_left (le_of_not_ge hh)]
    linarith only [hf]

#print axioms quad_lt_corners
#print axioms max_quad_lt_corners
end OSP.Borsuk.ThinCertificate
