import BorsukSixLowerHalf
import LensEightScalar
namespace OSP.Borsuk

noncomputable def rad6 : ℝ := Real.sqrt (3/7)
noncomputable def cut6 : ℝ := 10911/100000
noncomputable def baseA6 (b : ℝ) := (663940/1000000:ℝ)-(16903/100000:ℝ)*b

theorem rad6_sq : rad6^2 = (3/7:ℝ) := Real.sq_sqrt (by norm_num)
theorem rad6_lower : 654653/1000000 ≤ rad6 := by
  have hn : 0 ≤ rad6 := Real.sqrt_nonneg _
  nlinarith only [rad6_sq,hn]
theorem cut6_safe : 1 ≤ 2*rad6^2+2*rad6*cut6 := by
  rw [rad6_sq]
  have h := mul_le_mul_of_nonneg_right rad6_lower (by norm_num [cut6] : 0 ≤ 2*cut6)
  norm_num [cut6] at h ⊢
  linarith only [h]

theorem support_six {c d x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hdx : 0 ≤ d*x) (hball : x^2+y^2 ≤ 3/7)
    (hb : (3/7:ℝ)*(1+d^2) ≤ c^2) : y ≤ c-d*x := by
  have h1 := mul_le_mul_of_nonneg_left hball (show 0 ≤ 1+d^2 by positivity)
  have h2 : (y+d*x)^2 ≤ c^2 := by nlinarith only [h1,hb,sq_nonneg (x-d*y)]
  nlinarith only [h2,hc,add_nonneg hy hdx]

theorem low_bline6 {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (h : b^2+v^2 ≤ 3/7) :
    v ≤ baseA6 b := by
  exact support_six (by norm_num) hv (by positivity) h (by norm_num)

noncomputable def sixEnvelope (mu c d a b : ℝ) :=
  (6/7:ℝ)+2*a*b+2*mu*(c-d*a)*baseA6 b

theorem envelope6_rectangle {mu c d V U a b : ℝ}
    (ha : 0 ≤ a) (hV : a ≤ V) (hb : 0 ≤ b) (hB : b ≤ cut6)
    (h00 : sixEnvelope mu c d 0 0 ≤ U) (h10 : sixEnvelope mu c d V 0 ≤ U)
    (h01 : sixEnvelope mu c d 0 cut6 ≤ U) (h11 : sixEnvelope mu c d V cut6 ≤ U) :
    sixEnvelope mu c d a b ≤ U := by
  have haf (z : ℝ) : sixEnvelope mu c d a z ≤ max (sixEnvelope mu c d 0 z) (sixEnvelope mu c d V z) := by
    let u := 2*z-2*mu*d*baseA6 z
    let v := (6/7:ℝ)+2*mu*c*baseA6 z
    have e (t : ℝ) : sixEnvelope mu c d t z = u*t+v := by dsimp [sixEnvelope,u,v]; ring
    rw [e a,e 0,e V]
    exact affine_on_interval ha hV
  have hbf (z : ℝ) : sixEnvelope mu c d z b ≤ max (sixEnvelope mu c d z 0) (sixEnvelope mu c d z cut6) := by
    let u := 2*z-2*mu*(c-d*z)*(16903/100000)
    let v := (6/7:ℝ)+2*mu*(c-d*z)*(663940/1000000)
    have e (t : ℝ) : sixEnvelope mu c d z t = u*t+v := by dsimp [sixEnvelope,u,v,baseA6]; ring
    rw [e b,e 0,e cut6]
    exact affine_on_interval hb hB
  exact (haf b).trans (max_le ((hbf 0).trans (max_le h00 h01)) ((hbf V).trans (max_le h10 h11)))

theorem six_opposite {mu c d V U a b u v ip : ℝ}
    (hmu : 0 ≤ mu) (hc : 0 ≤ c) (hd : 0 ≤ d) (hst : (3/7:ℝ)*(1+d^2) ≤ c^2)
    (hVr : V ≤ rad6) (ha : 0 ≤ a) (hV : a ≤ V) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hB : b^2+v^2 ≤ 3/7) (hBB : (rad6+b)^2+v^2 ≤ 1)
    (hi : -mu ≤ ip)
    (h00 : sixEnvelope mu c d 0 0 ≤ U) (h10 : sixEnvelope mu c d V 0 ≤ U)
    (h01 : sixEnvelope mu c d 0 cut6 ≤ U) (h11 : sixEnvelope mu c d V cut6 ≤ U) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ U := by
  have hx := support_six hc hu (mul_nonneg hd ha) hU hst
  have hxp := hu.trans hx
  have hI := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*v by positivity)
  by_cases hb' : b ≤ cut6
  · have hy := low_bline6 hb hv hB
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hv hxp) (show 0 ≤ 2*mu by positivity)
    have hE := envelope6_rectangle ha hV hb hb' h00 h10 h01 h11
    unfold sixEnvelope at hE
    nlinarith only [hI,hU,hB,hp,hE]
  · have hb' : cut6 ≤ b := le_of_not_ge hb'
    have hR : 0 ≤ rad6 := Real.sqrt_nonneg _
    have hdd := mul_le_mul_of_nonneg_right hb' (show 0 ≤ b+cut6+2*rad6 by
      have hcut : 0 ≤ cut6 := by norm_num [cut6]
      positivity)
    have hvs : cut6^2+v^2 ≤ 3/7 := by
      nlinarith only [hdd,hBB,cut6_safe,rad6_sq]
    have hy := low_bline6 (by norm_num [cut6]) hv hvs
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hv hxp) (show 0 ≤ 2*mu by positivity)
    have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ rad6-a by linarith only [hVr,hV])
    have hE := envelope6_rectangle ha hV (by norm_num [cut6]) le_rfl h00 h10 h01 h11
    unfold sixEnvelope at hE
    nlinarith only [hI,hU,hBB,hp,hE,hh,cut6_safe,rad6_sq]

theorem six_opposite_lower {a b u v ip : ℝ} (ha : 0 ≤ a) (hV : a ≤ 73/200)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hB : b^2+v^2 ≤ 3/7) (hBB : (rad6+b)^2+v^2 ≤ 1)
    (hi : -(897/10000:ℝ) ≤ ip) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ 99975/100000 := by
  apply six_opposite (c:=788603/1000000) (d:=67163/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) rad6_lower) ha hV hb hu hv hU hB hBB hi <;>
    norm_num [sixEnvelope,cut6,baseA6]

theorem six_opposite_middle {a b u v ip : ℝ} (ha : 0 ≤ a) (hV : a ≤ 53/125)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hB : b^2+v^2 ≤ 3/7) (hBB : (rad6+b)^2+v^2 ≤ 1)
    (hi : -(77/1000:ℝ) ≤ ip) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ 9994/10000 := by
  apply six_opposite (c:=859216/1000000) (d:=85005/100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) rad6_lower) ha hV hb hu hv hU hB hBB hi <;>
    norm_num [sixEnvelope,cut6,baseA6]

theorem six_opposite_upper {a b u v ip : ℝ} (ha : 0 ≤ a) (hV : a ≤ 3/5)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 3/7) (hB : b^2+v^2 ≤ 3/7) (hBB : (rad6+b)^2+v^2 ≤ 1)
    (hi : 0 ≤ ip) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ 99/100 := by
  apply six_opposite (mu:=0) (c:=1) (d:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) rad6_lower) ha hV hb hu hv hU hB hBB (by simpa using hi) <;>
    norm_num [sixEnvelope,cut6,baseA6]

#print axioms six_opposite_lower
#print axioms six_opposite_middle
#print axioms six_opposite_upper
end OSP.Borsuk
