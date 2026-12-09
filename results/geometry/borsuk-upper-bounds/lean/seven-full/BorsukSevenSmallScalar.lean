import BorsukSixTheorem
import LensEightScalar
namespace OSP.Borsuk

noncomputable def rad7 : ℝ := 651/1000
noncomputable def cut7 : ℝ := 11705/100000
noncomputable def baseA7 (b : ℝ) := (6617851/10000000:ℝ)-(182779/1000000:ℝ)*b

theorem rad7_sq : rad7^2 = (423801/1000000:ℝ) := by norm_num [rad7]
theorem cut7_safe : 1 ≤ 2*rad7^2+2*rad7*cut7 := by norm_num [rad7,cut7]

theorem support_seven {c d x y : ℝ} (hc : 0 ≤ c) (_hy : 0 ≤ y)
    (_hdx : 0 ≤ d*x) (hball : x^2+y^2 ≤ 423801/1000000)
    (hb : (423801/1000000:ℝ)*(1+d^2) ≤ c^2) : y ≤ c-d*x := by
  have h1 := mul_le_mul_of_nonneg_left hball (show 0 ≤ 1+d^2 by positivity)
  have h2 : (y+d*x)^2 ≤ c^2 := by nlinarith only [h1,hb,sq_nonneg (x-d*y)]
  nlinarith only [h2,hc,add_nonneg _hy _hdx]

theorem low_bline7 {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (h : b^2+v^2 ≤ 423801/1000000) :
    v ≤ baseA7 b := by
  exact support_seven (by norm_num) hv (by positivity) h (by norm_num)

noncomputable def sevenEnvelope (mu c d a b : ℝ) :=
  (847602/1000000:ℝ)+2*a*b+2*mu*(c-d*a)*baseA7 b

theorem envelope7_rectangle {mu c d V U a b : ℝ}
    (ha : 0 ≤ a) (hV : a ≤ V) (hb : 0 ≤ b) (hB : b ≤ cut7)
    (h00 : sevenEnvelope mu c d 0 0 ≤ U) (h10 : sevenEnvelope mu c d V 0 ≤ U)
    (h01 : sevenEnvelope mu c d 0 cut7 ≤ U) (h11 : sevenEnvelope mu c d V cut7 ≤ U) :
    sevenEnvelope mu c d a b ≤ U := by
  have haf (z : ℝ) : sevenEnvelope mu c d a z ≤ max (sevenEnvelope mu c d 0 z) (sevenEnvelope mu c d V z) := by
    let u := 2*z-2*mu*d*baseA7 z
    let v := (847602/1000000:ℝ)+2*mu*c*baseA7 z
    have e (t : ℝ) : sevenEnvelope mu c d t z = u*t+v := by dsimp [sevenEnvelope,u,v]; ring
    rw [e a,e 0,e V]
    exact affine_on_interval ha hV
  have hbf (z : ℝ) : sevenEnvelope mu c d z b ≤ max (sevenEnvelope mu c d z 0) (sevenEnvelope mu c d z cut7) := by
    let u := 2*z-2*mu*(c-d*z)*(182779/1000000)
    let v := (847602/1000000:ℝ)+2*mu*(c-d*z)*(6617851/10000000)
    have e (t : ℝ) : sevenEnvelope mu c d z t = u*t+v := by dsimp [sevenEnvelope,u,v,baseA7]; ring
    rw [e b,e 0,e cut7]
    exact affine_on_interval hb hB
  exact (haf b).trans (max_le ((hbf 0).trans (max_le h00 h01)) ((hbf V).trans (max_le h10 h11)))

theorem seven_opposite {mu c d V U a b u v ip : ℝ}
    (hmu : 0 ≤ mu) (hc : 0 ≤ c) (hd : 0 ≤ d) (hst : (423801/1000000:ℝ)*(1+d^2) ≤ c^2)
    (hVr : V ≤ rad7) (ha : 0 ≤ a) (hV : a ≤ V) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ 423801/1000000) (hB : b^2+v^2 ≤ 423801/1000000) (hBB : (rad7+b)^2+v^2 ≤ 1)
    (hi : -mu ≤ ip)
    (h00 : sevenEnvelope mu c d 0 0 ≤ U) (h10 : sevenEnvelope mu c d V 0 ≤ U)
    (h01 : sevenEnvelope mu c d 0 cut7 ≤ U) (h11 : sevenEnvelope mu c d V cut7 ≤ U) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ U := by
  have hx := support_seven hc hu (mul_nonneg hd ha) hU hst
  have hxp := hu.trans hx
  have hI := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*v by positivity)
  by_cases hb' : b ≤ cut7
  · have hy := low_bline7 hb hv hB
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hv hxp) (show 0 ≤ 2*mu by positivity)
    have hE := envelope7_rectangle ha hV hb hb' h00 h10 h01 h11
    unfold sevenEnvelope at hE
    nlinarith only [hI,hU,hB,hp,hE]
  · have hb' : cut7 ≤ b := le_of_not_ge hb'
    have hR : 0 ≤ rad7 := by norm_num [rad7]
    have hdd := mul_le_mul_of_nonneg_right hb' (show 0 ≤ b+cut7+2*rad7 by
      have hcut : 0 ≤ cut7 := by norm_num [cut7]
      positivity)
    have hvs : cut7^2+v^2 ≤ 423801/1000000 := by
      nlinarith only [hdd,hBB,cut7_safe,rad7_sq]
    have hy := low_bline7 (by norm_num [cut7]) hv hvs
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hv hxp) (show 0 ≤ 2*mu by positivity)
    have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ rad7-a by linarith only [hVr,hV])
    have hE := envelope7_rectangle ha hV (by norm_num [cut7]) le_rfl h00 h10 h01 h11
    unfold sevenEnvelope at hE
    nlinarith only [hI,hU,hBB,hp,hE,hh,cut7_safe,rad7_sq]

theorem seven_opposite_low {a b u v ip : ℝ} (ha : 0 ≤ a) (hV : a ≤ 4169/10000)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ rad7^2) (hB : b^2+v^2 ≤ rad7^2) (hBB : (rad7+b)^2+v^2 ≤ 1)
    (hi : -(17/200:ℝ) ≤ ip) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ 9997/10000 := by
  apply seven_opposite (c:=8476100/10000000) (d:=833808/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [rad7]) ha hV hb hu hv (by simpa only [rad7_sq] using hU)
    (by simpa only [rad7_sq] using hB) hBB hi <;>
    norm_num [sevenEnvelope,cut7,baseA7]

#print axioms seven_opposite_low
end OSP.Borsuk
