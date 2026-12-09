import BorsukSevenThinAngleData
import BorsukSevenThinGammaEnvelope

namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowU)

theorem thin_gamma_safe (i : Fin 14) {r A L B S : ℝ}
    (hr : 651/1000 ≤ r) (hR : r ≤ rowRHi i) (hA : 0≤A)
    (hAU : A≤rowU i) (hLs : A^2+S^2=L) (hL : L≤r^2) (hS : 0≤S)
    (hB : B^2=r^2-(1/(2*r)-r)^2) (hB0 : 0≤B) :
    L+r^2+2*A*(1/(2*r)-r)+2*(thinGamma i:ℝ)*B*S ≤ 99999/100000 := by
  have hdata := thin_angle_numeric i
  dsimp only at hdata
  have hrU : (rowRHi i:ℝ) ≤ 6576/10000 := by fin_cases i <;> norm_num [rowRHi,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hU : (rowU i:ℝ) ≤ 49/100 := by fin_cases i <;> norm_num [rowU,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have g₀ : (0:ℚ)≤thinGamma i := by tauto
  have b₀ : (0:ℚ)≤thinRimUpper i := by tauto
  have s₀ : (0:ℚ)<thinSUUpper i := by tauto
  have b₁ : rowRHi i^2-(1/(2*rowRHi i)-rowRHi i)^2≤thinRimUpper i^2 := by tauto
  have s₁ : rowRHi i^2-rowU i^2≤thinSUUpper i^2 := by tauto
  have sl : thinGamma i*thinRimUpper i*rowU i≤(1/(2*rowRHi i)-rowRHi i)*thinSUUpper i := by tauto
  have ub : 2*rowRHi i^2+2*rowU i*(1/(2*rowRHi i)-rowRHi i)+2*thinGamma i*thinRimUpper i*thinSUUpper i≤99999/100000 := by tauto
  have H := thin_height_envelope_with_gamma
    (G:=(thinGamma i:ℝ)) (R:=(rowRHi i:ℝ)) (t:=(rowU i:ℝ))
    (Bmax:=(thinRimUpper i:ℝ)) (s:=(thinSUUpper i:ℝ))
    (by exact_mod_cast g₀) hr hR hrU hA hAU hU hLs hL hS rfl hB hB0
    (by exact_mod_cast b₀) (by exact_mod_cast b₁)
    (by exact_mod_cast s₀) (by exact_mod_cast s₁) (by exact_mod_cast sl)
  have hq : ((2*rowRHi i^2+2*rowU i*(1/(2*rowRHi i)-rowRHi i)+2*thinGamma i*thinRimUpper i*thinSUUpper i:ℚ):ℝ) ≤ ((99999/100000:ℚ):ℝ) := by exact_mod_cast ub
  push_cast at hq
  linarith only [H,hq,hL]

#print axioms thin_gamma_safe
end OSP.Borsuk.ThinCertificate
