import BorsukSevenThickBoxCover
namespace OSP.Borsuk

theorem thin_height_envelope_with_gamma
    {r R A t L S s b B Bmax G : ℝ}
    (hG : 0≤G)
    (hr : 651/1000≤r) (hR : r≤R) (hRmax : R≤6576/10000)
    (hA : 0≤A) (hAt : A≤t) (ht : t≤49/100)
    (hLs : A^2+S^2=L) (hL : L≤r^2) (hS : 0≤S)
    (hb : b=1/(2*r)-r) (hB : B^2=r^2-b^2) (hB0 : 0≤B)
    (hBmax0 : 0≤Bmax) (hBm : R^2-(1/(2*R)-R)^2≤Bmax^2)
    (hs0 : 0<s) (hs : R^2-t^2≤s^2)
    (hslope : G*Bmax*t≤(1/(2*R)-R)*s) :
    L+r^2+2*A*b+2*G*B*S+(r^2-L)≤
       2*R^2+2*t*(1/(2*R)-R)+2*G*Bmax*s := by
  let bR : ℝ := 1/(2*R)-R
  have hr0 : 0<r := by linarith only [hr]
  have hR0 := hr0.trans_le hR
  have hBR0 : 0≤bR := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity : 0<2*R)).2
    have hh := (sq_le_sq₀ hR0.le (by norm_num : (0:ℝ)≤6576/10000)).2 hRmax
    nlinarith only [hh]
  have hbDiff : b-bR=(R-r)*(1+1/(2*r*R)) := by
    rw [hb]
    dsimp [bR]
    field_simp [hr0.ne',hR0.ne']
    <;> ring
  have hbR : bR≤b := by
    rw [←sub_nonneg,hbDiff]
    exact mul_nonneg (sub_nonneg.mpr hR) (by positivity)
  have hr2 := (sq_le_sq₀ hr0.le hR0.le).2 hR
  have hb2 := (sq_le_sq₀ hBR0 (hBR0.trans hbR)).2 hbR
  have hBB : B≤Bmax := (sq_le_sq₀ hB0 hBmax0).mp (by
    change R^2-bR^2≤Bmax^2 at hBm
    linarith only [hBm,hB,hr2,hb2])
  have hBR : (2/3:ℝ)≤2*r*R := by
    have hh := mul_le_mul hr (hr.trans hR) (by norm_num : (0:ℝ)≤651/1000) hr0.le
    linarith only [hh]
  have hM : 1/(2*r*R)≤3/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hBR])
  have hmove : r^2+A*b≤R^2+A*bR := by
    have hAA := mul_le_mul (hAt.trans ht) (show 1+1/(2*r*R)≤5/2 by linarith only [hM])
      (by positivity : 0≤1+1/(2*r*R)) (by norm_num)
    have hh : A*(1+1/(2*r*R))≤r+R := by linarith only [hAA,hr,hr.trans hR]
    have hh₁ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hR)
    have hh₂ := congrArg (fun z=>A*z) hbDiff
    nlinarith only [hh₁,hh₂]
  have h1 : S≤s+(t/s)*(t-A) := by
    have hh := sq_nonneg (S-s)
    have htA := sq_nonneg (A-t)
    apply le_of_mul_le_mul_right _ hs0
    have ht0 : (t/s)*s=t := div_mul_cancel₀ _ hs0.ne'
    calc
      S*s ≤ (S^2+s^2)/2 := by nlinarith only [hh]
      _ ≤ s^2+t*(t-A) := by nlinarith only [hLs,hL,hr2,hs,htA]
      _ = (s+t/s*(t-A))*s := by field_simp [hs0.ne']
  have hg : A*bR+G*B*S≤t*bR+G*Bmax*s := by
    have hh := mul_le_mul_of_nonneg_right hBB (mul_nonneg hG hS)
    have hh₂ := mul_le_mul_of_nonneg_left h1 (show 0≤G*Bmax by positivity)
    have ht : G*Bmax*(t/s)≤bR := by
      change G*Bmax*t≤bR*s at hslope
      exact (by rw [←mul_div_assoc]; exact (div_le_iff₀ hs0).2 hslope)
    have hh₃ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hAt)
    nlinarith only [hh,hh₂,hh₃]
  linarith only [hmove,hg]

#print axioms thin_height_envelope_with_gamma
end OSP.Borsuk
