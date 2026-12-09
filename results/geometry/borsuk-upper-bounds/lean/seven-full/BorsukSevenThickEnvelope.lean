import BorsukSevenThickCoverage
namespace OSP.Borsuk.ThickCertificate

theorem box_pole_bound {x : ThickBox} (hx : x∈boxes)
    {p ell H : ℝ} (hP : (x.pLo:ℝ)≤p) (he : ell≤x.ell) (hH : (x.H:ℝ)≤H)
    (h0 : 0≤ell-p) : (ell-p)/H≤((x.ell:ℝ)-x.pLo)*x.y := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,hH₀,_,_,_,_,hp₀,he₀,_,_,_,_,_,_,_,_,_,_,hY,_⟩ := of_decide_eq_true hk
  have hpA : (0:ℝ)<x.H := by exact_mod_cast hH₀
  have hY₀ : (1:ℝ)/x.H≤x.y := by exact_mod_cast hY
  have hHy : (1:ℝ)/H≤x.y := (one_div_le_one_div_of_le hpA hH).trans hY₀
  have hYY : (0:ℝ)≤x.y := (by positivity : (0:ℝ)≤1/x.H).trans hY₀
  rw [div_eq_mul_one_div]
  exact mul_le_mul (by linarith only [hP,he]) hHy (one_div_nonneg.mpr ((hpA.trans_le hH).le)) (by linarith only [hP,he,h0])

theorem box_mass_bound {x : ThickBox} (hx : x∈boxes)
    {p ell r α c b B S : ℝ}
    (hp : (x.pLo:ℝ)≤p) (hp1 : p≤1) (he : ell≤x.ell) (hP : p≤ell)
    (hr : (x.r:ℝ)≤r) (ha : 0≤α) (hA : α≤x.U)
    (hB0 : 0≤B) (hB : B≤x.b) (hS0 : 0≤S) (hS : S≤x.s)
    (hu : c-α*b≤(17/200)*B*S+1/200000) :
    (1-p)*(c-α*b)+α/(2*r)*(ell-p)≤x.delta := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨hr0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq,_,_,_⟩ := of_decide_eq_true hk
  have hr' : (0:ℝ)<x.r := by exact_mod_cast hr0
  have hqr : ((1:ℝ)-x.pLo)*((17/200)*x.b*x.s+1/200000)+x.U/(2*x.r)*(x.ell-x.pLo)≤x.delta := by
    have hh : ((_:Rat):ℝ)≤x.delta := Rat.cast_le.mpr hq
    push_cast at hh
    exact hh
  have hbs : B*S≤(x.b:ℝ)*x.s := mul_le_mul hB hS hS0 (hB0.trans hB)
  have h1 : (1-p)*(c-α*b)≤(1-(x.pLo:ℝ))*((17/200)*x.b*x.s+1/200000) := by
    have hlo : c-α*b≤(17/200)*(x.b:ℝ)*x.s+1/200000 := by linarith only [hbs,hu]
    have hnon : 0≤(17/200)*(x.b:ℝ)*x.s+1/200000 := by
      have := mul_nonneg (hB0.trans hB) (hS0.trans hS)
      linarith only [this]
    exact (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hp1)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) hnon)
  have hAr : α/(2*r)≤(x.U:ℝ)/(2*x.r) := by
    apply (div_le_div_iff₀ (by linarith only [hr',hr]) (by positivity)).2
    exact mul_le_mul hA (by linarith only [hr]) (by positivity) (ha.trans hA)
  have h2 : α/(2*r)*(ell-p)≤(x.U:ℝ)/(2*x.r)*(x.ell-x.pLo) :=
    mul_le_mul hAr (by linarith only [he,hp]) (sub_nonneg.mpr hP) (div_nonneg (ha.trans hA) (by linarith only [hr']))
  linarith only [h1,h2,hqr]

theorem box_dual_extent {x : ThickBox} (hx : x∈boxes)
    {v w a : E7} (hyv : ‖v‖≤x.y) (hyw : ‖w‖≤x.y) (ha : ‖a‖≤x.meanBound)
    (hv : inner ℝ v a=1) (hw : inner ℝ w a=1) :
    ‖v-w‖ ≤ x.diam := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_,_,hyd,hdd,_⟩ := of_decide_eq_true hk
  have hMp : (0:ℝ)<x.meanBound := by exact_mod_cast hm
  have hyD : (x.y:ℝ)≤x.diam := by exact_mod_cast hyd
  have hD : 4*((x.y:ℝ)^2-1/x.meanBound^2)≤x.diam^2 := by exact_mod_cast hdd
  have hh := tied_inner_diameter_squared v w a hMp ((norm_nonneg _).trans hyv) hyv hyw ha hv hw
  have hs : (1/(x.meanBound:ℝ))^2=1/(x.meanBound:ℝ)^2 := by rw [div_pow,one_pow]
  rw [hs] at hh
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hyv.trans hyD))).mp (hh.trans hD)

#print axioms box_final_bound
#print axioms box_pole_bound
#print axioms box_mass_bound
#print axioms box_dual_extent

theorem box_shift_bound {x : ThickBox} (hx : x∈boxes)
    {r a b L W : ℝ}
    (hr0 : 0≤r) (hr : r≤x.R)
    (ha₀ : (x.T:ℝ)≤a) (ha₁ : a≤x.U) (hb₀ : (x.T:ℝ)≤b) (hb₁ : b≤x.U)
    (hL : L≤r^2) (hW : W≤r^2)
    (hF : let R : ℝ := x.R; let U : ℝ := x.U
      let F := 2*R^2+2*U*(1/(2*R)-R)+2*(17/200)*(x.b:ℝ)*x.su
      r^2-L≤F-1+1/100000 ∧ r^2-W≤F-1+1/100000) :
    |((1-r^2-L)/2+a*r)-((1-r^2-W)/2+b*r)|≤(x.ctrl:ℝ) := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_, hq,_,_,_,_⟩ := of_decide_eq_true hk
  let R : ℝ := x.R
  let U : ℝ := x.U
  let T : ℝ := x.T
  let F := 2*R^2+2*U*(1/(2*R)-R)+2*(17/200)*(x.b:ℝ)*x.su
  have hqr : (F-1+1/100000)/2+R*(U-T)≤x.ctrl := by
    have hh : ((_:Rat):ℝ)≤x.ctrl := Rat.cast_le.mpr hq
    push_cast at hh
    exact hh
  obtain ⟨hF₁,hF₂⟩ := hF
  change r^2-L≤F-1+1/100000 at hF₁
  change r^2-W≤F-1+1/100000 at hF₂
  have hv : |a-b|≤U-T := abs_le.mpr ⟨by linarith only [ha₀,hb₁],by linarith only [ha₁,hb₀]⟩
  have hh := mul_le_mul hv hr hr0 ((abs_nonneg _).trans hv)
  have hcd : |(W-L)/2|≤(F-1+1/100000)/2 := abs_le.mpr
    ⟨by linarith only [hL,hF₂],by linarith only [hW,hF₁]⟩
  calc
    _ = |(W-L)/2+(a-b)*r| := by congr 1 <;> ring
    _ ≤ |(W-L)/2|+|(a-b)*r| := abs_add_le _ _
    _ ≤ (F-1+1/100000)/2+R*(U-T) := by
      rw [abs_mul,abs_of_nonneg hr0,mul_comm R]
      exact add_le_add hcd hh
    _ ≤ _ := hqr

theorem box_mean_bound {x : ThickBox} (hx : x∈boxes) {r p : ℝ}
    (hr : 0≤r) (hR : r≤x.R) (hp : 0≤p) (hP : p≤x.pHi) :
    2*r*p/(1-2*p)≤x.meanBound := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,_,_,_,_,_,_,_,hpmax,_,_,_,_,_,_,_,_,hM, _⟩ := of_decide_eq_true hk
  have hp' : (x.pHi:ℝ)<1/2 := by
    have hh : (x.pHi:ℝ)<((1/2:Rat):ℝ) := Rat.cast_lt.mpr hpmax
    norm_num at hh
    exact hh
  have hMean : 2*(x.R:ℝ)*x.pHi/(1-2*x.pHi)≤x.meanBound := by
    have hh : ((_:Rat):ℝ)≤x.meanBound := Rat.cast_le.mpr hM
    push_cast at hh
    exact hh
  apply le_trans _ hMean
  apply (div_le_div_iff₀ (by linarith only [hp',hP]) (by linarith only [hp'])).2
  have h1 : 2*r*p≤2*(x.R:ℝ)*x.pHi :=
    mul_le_mul (by linarith only [hR]) hP hp (by linarith only [hr,hR])
  exact mul_le_mul h1 (by linarith only [hP]) (by linarith only [hp']) (by nlinarith only [mul_nonneg (hr.trans hR) (hp.trans hP)])

#print axioms box_shift_bound
#print axioms box_mean_bound
end OSP.Borsuk.ThickCertificate
