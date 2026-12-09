import BorsukSixAxisStart
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def halfNorm (b : ℝ) := Real.sqrt (b^2+4)

theorem halfNorm_pos (b : ℝ) : 0 < halfNorm b :=
  Real.sqrt_pos.2 (by positivity)

theorem halfNorm_sq (b : ℝ) : (halfNorm b)^2=b^2+4 :=
  Real.sq_sqrt (by positivity)

theorem halfNorm_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    halfNorm a ≤ halfNorm b := by
  unfold halfNorm
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (b-a),mul_nonneg ha (sub_nonneg.mpr hab)])

theorem halfRatio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a/halfNorm a ≤ b/halfNorm b := by
  apply (div_le_div_iff₀ (halfNorm_pos _) (halfNorm_pos _)).mpr
  have hp : a^2 ≤ b^2 := by nlinarith only [sq_nonneg (b-a),mul_nonneg ha (sub_nonneg.mpr hab)]
  have hh : (a*halfNorm b)^2 ≤ (b*halfNorm a)^2 := by
    rw [mul_pow,mul_pow,halfNorm_sq,halfNorm_sq]
    nlinarith only [hp]
  nlinarith only [hh,mul_nonneg ha (halfNorm_pos b).le,mul_nonneg (ha.trans hab) (halfNorm_pos a).le]

noncomputable def halfOverlap (a b : ℝ) := (a+b-3)/(halfNorm a*halfNorm b)

theorem halfOverlap_mono_left {a a' b : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : b ≤ 3) :
    halfOverlap a b ≤ halfOverlap a' b := by
  have h : (3-b)/halfNorm a' ≤ (3-b)/halfNorm a := by
    apply (div_le_div_iff₀ (halfNorm_pos _) (halfNorm_pos _)).mpr
    exact mul_le_mul_of_nonneg_left (halfNorm_mono ha haa) (sub_nonneg.mpr hb)
  have h' := halfRatio_mono ha haa
  unfold halfOverlap
  rw [← div_div, ← div_div]
  apply div_le_div_of_nonneg_right _ (halfNorm_pos b).le
  have hL : (a+b-3)/halfNorm a = a/halfNorm a - (3-b)/halfNorm a := by
    simp only [div_eq_mul_inv]; ring
  have hR : (a'+b-3)/halfNorm a' = a'/halfNorm a' - (3-b)/halfNorm a' := by
    simp only [div_eq_mul_inv]; ring
  rw [hL,hR]
  linarith only [h,h']

theorem halfOverlap_le_endpoint {a b ℓ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hal : a ≤ ℓ) (hbl : b ≤ ℓ) (hl : ℓ ≤ 3) :
    halfOverlap a b ≤ (2*ℓ-3)/(ℓ^2+4) := by
  have h₁ := halfOverlap_mono_left ha hal (hbl.trans hl)
  have h₂ := halfOverlap_mono_left hb hbl hl
  have hcomm (x y:ℝ) : halfOverlap x y=halfOverlap y x := by
    unfold halfOverlap
    rw [add_comm x y,mul_comm (halfNorm x) (halfNorm y)]
  calc
    _ ≤ halfOverlap ℓ b := h₁
    _ = halfOverlap b ℓ := hcomm _ _
    _ ≤ halfOverlap ℓ ℓ := h₂
    _ = _ := by unfold halfOverlap; rw [← pow_two,halfNorm_sq]; ring

theorem lower_half_scalar {b c l P Q X Y D : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hl : 3/2 ≤ l) (hl' : l ≤ 3)
    (hP : max 0 (b-l) ≤ P) (hQ : max 0 (c-l) ≤ Q)
    (hX : b^2+4 ≤ X) (hY : c^2+4 ≤ Y)
    (hD : 3-b-c+P+Q ≤ D) :
    -((2*l-3)/(l^2+4))*(Real.sqrt X*Real.sqrt Y) ≤ D := by
  let u := min b l
  let v := min c l
  let C := (2*l-3)/(l^2+4)
  have hln : 0 ≤ l := by linarith only [hl]
  have hu : 0 ≤ u := le_min hb hln
  have hv : 0 ≤ v := le_min hc hln
  have hul : u ≤ l := min_le_right _ _
  have hvl : v ≤ l := min_le_right _ _
  have hub : u ≤ b := min_le_left _ _
  have hvc : v ≤ c := min_le_left _ _
  have h0 : 0 ≤ C := div_nonneg (by linarith only [hl]) (by positivity)
  have h1 : 3-u-v ≤ D := by
    have hPb : b-u ≤ P := by
      rcases le_total b l with ht|ht
      · dsimp [u]; rw [min_eq_left ht,sub_self]
        exact (le_max_left _ _).trans hP
      · dsimp [u]; rw [min_eq_right ht]
        exact (le_max_right _ _).trans hP
    have hQc : c-v ≤ Q := by
      rcases le_total c l with ht|ht
      · dsimp [v]; rw [min_eq_left ht,sub_self]
        exact (le_max_left _ _).trans hQ
      · dsimp [v]; rw [min_eq_right ht]
        exact (le_max_right _ _).trans hQ
    linarith only [hD,hPb,hQc]
  have hr : u+v-3 ≤ C*(halfNorm u*halfNorm v) :=
    (div_le_iff₀ (mul_pos (halfNorm_pos _) (halfNorm_pos _))).mp
      (halfOverlap_le_endpoint hu hv hul hvl hl')
  have hnX : halfNorm u ≤ Real.sqrt X :=
    (halfNorm_mono hu hub).trans (Real.sqrt_le_sqrt hX)
  have hnY : halfNorm v ≤ Real.sqrt Y :=
    (halfNorm_mono hv hvc).trans (Real.sqrt_le_sqrt hY)
  have hprod := mul_le_mul hnX hnY (halfNorm_pos v).le (Real.sqrt_nonneg X)
  have hh := mul_le_mul_of_nonneg_left hprod h0
  change -C*(Real.sqrt X*Real.sqrt Y) ≤ D
  linarith only [h1,hr,hh]

#print axioms lower_half_scalar
#print axioms halfOverlap_le_endpoint
end OSP.Borsuk
