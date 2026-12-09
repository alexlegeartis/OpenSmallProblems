import BorsukSevenLensMixed
namespace OSP.Borsuk

noncomputable def seamR : ℝ := 65128/100000
noncomputable def seamA : ℝ := 41734/100000
noncomputable def seamB0 : ℝ := (1-2*seamR^2)/(2*seamR)
noncomputable def seamB : ℝ := Real.sqrt (seamR^2-seamB0^2)

theorem seamB_sq : seamB^2=seamR^2-seamB0^2 := by
  exact Real.sq_sqrt (by norm_num [seamR,seamB0])

theorem seamB_bounds : 64/100 < seamB ∧ seamB ≤ 64078672/100000000 := by
  have hs := seamB_sq
  have hm : 0≤seamB := Real.sqrt_nonneg _
  constructor
  · apply (sq_lt_sq₀ (by norm_num) hm).mp
    rw [hs]
    norm_num [seamR,seamB0]
  · apply (sq_le_sq₀ hm (by norm_num)).mp
    rw [hs]
    norm_num [seamR,seamB0]

theorem seam_support_horizontal {A S : ℝ} (hA : 0≤A) (hS : 0≤S)
    (hAS : A^2+S^2≤seamR^2) :
    S≤84834667/100000000-(8347/10000)*A := by
  let d : ℝ := 8347/10000
  let C : ℝ := 84834667/100000000
  have hC : seamR^2*(1+d^2)≤C^2 := by norm_num [seamR,d,C]
  have hx := mul_le_mul_of_nonneg_right hAS (by positivity : 0≤1+d^2)
  have hy : (S+d*A)^2≤C^2 := by
    nlinarith only [hx,hC,sq_nonneg (A-d*S)]
  have hz : S+d*A≤C := (sq_le_sq₀ (by dsimp [d]; positivity) (by norm_num [C])).mp hy
  exact le_sub_iff_add_le.mpr hz

theorem seam_opposite {A H S T : ℝ}
    (hA : 0≤A) (hAc : A≤seamA) (hH : 0≤H) (hS : 0≤S) (hT : 0≤T)
    (hAS : A^2+S^2≤seamR^2) (hHT : H^2+T^2≤seamR^2)
    (hL : (seamR+H)^2+T^2≤1) :
    (A+H)^2+S^2+T^2+2*(17/200)*S*T ≤ 99999/100000 := by
  have hr : 0≤seamR := by norm_num [seamR]
  have hAr : A≤seamR := hAc.trans (by norm_num [seamA,seamR])
  have hSr : S≤seamR := (sq_le_sq₀ hS hr).mp (by nlinarith only [hAS,sq_nonneg A])
  have hTr : T≤seamR := (sq_le_sq₀ hT hr).mp (by nlinarith only [hHT,sq_nonneg H])
  have hb : 0≤seamB0 := by norm_num [seamB0,seamR]
  have hbU : seamB0≤11643896/100000000 := by norm_num [seamB0,seamR]
  have hbEq : 2*seamR*seamB0=1-2*seamR^2 := by norm_num [seamB0,seamR]
  have hB := seamB_bounds
  have hBpos : 0<seamB := by linarith only [hB.1]
  have hw2 : H^2+T^2≤1-seamR^2-2*seamR*H := by nlinarith only [hL]
  by_cases hlarge : 1/50≤A
  · have hl : (17/200)*S*seamB0≤(17/200)*seamR*(11643896/100000000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSr (by norm_num)) hbU hb
        (mul_nonneg (by norm_num) hr)
    have hr' : (1/50)*(64/100)≤A*seamB :=
      mul_le_mul hlarge hB.1.le (by norm_num) hA
    have hh : (17/200)*S*seamB0 ≤ A*seamB :=
      hl.trans ((by norm_num [seamR] : (17/200:ℝ)*seamR*(11643896/100000000)≤(1/50)*(64/100)).trans hr')
    have hj := seven_mixed_lens_join (L:=A^2+S^2) hA hAr hH hb hBpos hS hT
      (by norm_num : (0:ℝ)≤17/200) hbEq (by linarith only [seamB_sq]) (add_comm _ _) hHT hw2 hh
    have hAb := mul_le_mul_of_nonneg_left hbU hA
    have hSb := mul_le_mul_of_nonneg_left hB.2 hS
    have hhS := seam_support_horizontal hA hS hAS
    have hSb2 := mul_le_mul_of_nonneg_right hhS (show 0≤(64078672/100000000:ℝ) by norm_num)
    norm_num [seamR,seamA] at hAS hAc hj ⊢
    nlinarith only [hAS,hAc,hj,hAb,hSb,hSb2]
  · have hW : H^2+T^2+2*A*H≤seamR^2+2*A*seamB0 := by
      by_cases hh : H≤seamB0
      · have h := mul_le_mul_of_nonneg_left hh hA
        linarith only [h,hHT]
      · have h := mul_le_mul_of_nonneg_right hAr (sub_nonneg.mpr (le_of_not_ge hh))
        nlinarith only [h,hw2,hbEq]
    have hAb := mul_le_mul (le_of_not_ge hlarge) hbU hb (by norm_num : (0:ℝ)≤1/50)
    have hST := mul_le_mul hSr hTr hT hr
    norm_num [seamR] at hAS hW hST ⊢
    nlinarith only [hAS,hW,hST,hAb]

#print axioms seam_opposite
end OSP.Borsuk
