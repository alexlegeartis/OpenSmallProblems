import BorsukSevenThinRectSelect
namespace OSP.Borsuk.ThinCertificate

theorem thin_rect_sign_bounds {eLo e eHi tLo t tHi : ℝ}
    (h0 : 0≤eLo) (he : eLo≤e) (he' : e≤eHi)
    (ht : tLo≤t) (ht' : t≤tHi) :
    eHi*min 0 tLo + eLo*max 0 tLo ≤ e*t ∧
    eLo*min 0 tHi + eHi*max 0 tHi ≥ e*t := by
  have e0 := h0.trans he
  constructor
  · have x := mul_le_mul_of_nonneg_left ht e0
    by_cases hn:tLo≤0
    · rw [min_eq_right hn,max_eq_left hn,mul_zero,add_zero]
      exact (mul_le_mul_of_nonpos_right he' hn).trans x
    · have hp:0≤tLo := (lt_of_not_ge hn).le
      rw [min_eq_left hp,max_eq_right hp,mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_right he hp).trans x
  · have x := mul_le_mul_of_nonneg_left ht' e0
    by_cases hn:tHi≤0
    · rw [min_eq_right hn,max_eq_left hn,mul_zero,add_zero]
      exact x.trans (mul_le_mul_of_nonpos_right he hn)
    · have hp:0≤tHi := (lt_of_not_ge hn).le
      rw [min_eq_left hp,max_eq_right hp,mul_zero,zero_add]
      exact x.trans (mul_le_mul_of_nonneg_right he' hp)

theorem thin_rect_transfer {b : ThinRect}
    {r h t u k e eLo eHi U0 A0 : ℝ}
    (hc : b.covers h t) (he0 : 0≤eLo) (he : eLo≤e) (he' : e≤eHi)
    (hu : u≤U0) (hk : k≤A0)
    (hU0 : 0≤(b.gate.U:ℝ))
    (hU : U0+eLo*min 0 (b.tHi:ℝ)+eHi*max 0 (b.tHi:ℝ)≤(b.gate.U:ℝ))
    (hA : A0-eHi*min 0 (b.tLo:ℝ)-eLo*max 0 (b.tLo:ℝ)≤(b.gate.A:ℝ))
    (hEll : 1-2*r^2+2*(b.hHi:ℝ)^2≤(b.gate.ell:ℝ))
    (hT : (b.gate.target:ℝ)≤1-max ((b.tLo:ℝ)^2) ((b.tHi:ℝ)^2))
    (hh : 0≤h) :
    1-2*r^2+2*h^2≤(b.gate.ell:ℝ) ∧
      max 0 (u+e*t)≤(b.gate.U:ℝ) ∧
      k-e*t≤(b.gate.A:ℝ) ∧ (b.gate.target:ℝ)≤1-t^2 := by
  obtain ⟨_,hh',ht,ht'⟩ := hc
  obtain ⟨hEL,hEH⟩ := thin_rect_sign_bounds he0 he he' ht ht'
  have hs := (sq_le_sq₀ hh (hh.trans hh')).2 hh'
  refine ⟨by linarith only [hEll,hs],max_le hU0 (by linarith only [hu,hEH,hU]),
    by linarith only [hk,hEL,hA],?_⟩
  have hsq : t^2≤max ((b.tLo:ℝ)^2) ((b.tHi:ℝ)^2) := by
    by_cases h0:0≤t
    · exact ((sq_le_sq₀ h0 (h0.trans ht')).2 ht').trans (le_max_right _ _)
    · have ht0:0≤ -t := by linarith
      have hneg : -t≤ -(b.tLo:ℝ) := neg_le_neg ht
      have hh := (sq_le_sq₀ ht0 (ht0.trans hneg)).2 hneg
      rw [neg_sq,neg_sq] at hh
      exact hh.trans (le_max_left _ _)
  linarith only [hT,hsq]

#print axioms thin_rect_transfer
end OSP.Borsuk.ThinCertificate
