import BorsukSevenThinGammaBound
import BorsukSevenMiddlePairSupport
import BorsukSevenThickHeightBridge

namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU box_b_nonneg_le)

theorem thin_negative_new_old_distance (i : Fin 14)
    {x y : Fin 6 → ℝ} {r A H S W B L V : ℝ}
    (hr : 651/1000≤r) (hR : r≤rowRHi i)
    (hA : (rowT i:ℝ)≤A) (hAU : A≤rowU i) (hH : 0≤H)
    (hS : 0≤S) (hW : 0≤W) (ex : energy x=S^2) (ey : energy y=W^2)
    (hL : A^2+S^2=L) (hV : W^2+H^2=V)
    (hball : L≤r^2) (hold : V≤r^2) (hlens : V≤1-r^2-2*r*H)
    (hB : B^2=r^2-(1/(2*r)-r)^2) (hB0 : 0≤B)
    (hDot : -(thinGamma i:ℝ)*S*W≤coordinatesDot x y) :
    sqDistance x y+(A+H)^2≤99999/100000 := by
  have hr0 : 0<r := by linarith only [hr]
  have hR₀ : (rowRHi i:ℝ)≤6576/10000 := by fin_cases i <;> norm_num [rowRHi,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hrU := hR.trans hR₀
  have hT : (1/50:ℝ)≤rowT i := by fin_cases i <;> norm_num [rowT,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hA₀ : 0≤A := by linarith only [hT,hA]
  have hAr : A≤r := (sq_le_sq₀ hA₀ hr0.le).mp (by nlinarith only [hball,hL,sq_nonneg S])
  have hSr : S≤r := (sq_le_sq₀ hS hr0.le).mp (by nlinarith only [hball,hL,sq_nonneg A])
  let b : ℝ := 1/(2*r)-r
  obtain ⟨hb₀,hb₁⟩ := box_b_nonneg_le hr hrU
  have hb : 2*r*b=1-2*r^2 := by dsimp [b]; field_simp [hr0.ne']
  have hBE : B^2+b^2=r^2 := by dsimp [b]; linarith only [hB]
  have hBB : 64/100≤B := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤64/100) hB0).mp
    have hrr := (sq_le_sq₀ (by norm_num : (0:ℝ)≤651/1000) hr0.le).2 hr
    have hb₂ := (sq_le_sq₀ hb₀ (by norm_num : (0:ℝ)≤1171/10000)).2 hb₁
    change b^2 ≤ _ at hb₂
    nlinarith only [hrr,hb₂,hBE]
  have hdata := thin_angle_numeric i
  dsimp only at hdata
  have hGq : (0:ℚ)≤thinGamma i ∧ thinGamma i≤17/200 := by tauto
  have hG₀ : (0:ℝ)≤thinGamma i := by exact_mod_cast hGq.1
  have hG₁ : (thinGamma i:ℝ)≤17/200 := by
    have h : (thinGamma i:ℝ) ≤ ((17/200:ℚ):ℝ) := by exact_mod_cast hGq.2
    push_cast at h
    exact h
  have hslope : (thinGamma i:ℝ)*S*b≤A*B := by
    have h0 := mul_le_mul hG₁ (hSr.trans hrU) hS (by norm_num : (0:ℝ)≤17/200)
    have hnon := mul_nonneg hG₀ hS
    have hh := mul_le_mul h0 hb₁ hb₀ (by positivity : (0:ℝ)≤(17/200)*(6576/10000))
    have ha := mul_le_mul (hT.trans hA) hBB (by norm_num : (0:ℝ)≤64/100) hA₀
    change b≤1171/10000 at hb₁
    exact hh.trans ((by norm_num : (17/200:ℝ)*(6576/10000)*(1171/10000)≤(1/50)*(64/100)).trans ha)
  have hbpos : 0<B := by linarith only [hBB]
  have hF := thin_gamma_safe i hr hR hA₀ hAU hL hball hS hB hB0
  have hj := seven_mixed_lens_join (L:=L) hA₀ hAr hH hb₀ hbpos hS hW hG₀
    hb hBE hV hold hlens hslope
  change L+V+2*A*H+2*(thinGamma i:ℝ)*S*W≤L+r^2+2*A*b+2*(thinGamma i:ℝ)*S*B at hj
  dsimp [b] at hj
  rw [sqDistance_split,ex,ey]
  nlinarith only [hL,hV,hDot,hF,hj]

#print axioms thin_negative_new_old_distance
end OSP.Borsuk.ThinCertificate
