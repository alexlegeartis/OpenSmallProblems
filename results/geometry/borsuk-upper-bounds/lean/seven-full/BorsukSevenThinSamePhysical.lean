import BorsukSevenThinOrientedChart
import BorsukSevenThinSameDistance
import BorsukSevenThinMixedCell

open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT)

theorem thin_same_physical (i : Fin 14) {e f x y : E7} {r : ℝ}
    (he : ‖e‖=1) (hr : 0≤r) (hR : r≤rowRHi i)
    (hx : ‖x‖≤r) (hy : ‖y‖≤r)
    (hA : (rowT i:ℝ)≤⟪e,x⟫) (hH : (rowT i:ℝ)≤⟪e,y⟫)
    (hsx : 0<‖radialHorizontal e x‖) (hsy : 0<‖radialHorizontal e y‖)
    (az : E7 → Fin 6 → ℝ)
    (ha : ∀ z, az z 0=⟪f,z⟫)
    (hE : ∀ z, energy (az z)=‖radialHorizontal e z‖^2)
    (hd : ∀ z w, sqDistance (az z) (az w)+(⟪e,z⟫-⟪e,w⟫)^2=‖z-w‖^2)
    (hs : ((rowC i:ℝ)≤⟪f,x⟫/‖radialHorizontal e x‖ ∧ (rowC i:ℝ)≤⟪f,y⟫/‖radialHorizontal e y‖) ∨
       (⟪f,x⟫/‖radialHorizontal e x‖≤-(rowJ i:ℝ) ∧ ⟪f,y⟫/‖radialHorizontal e y‖≤-(rowJ i:ℝ))) :
    ‖x-y‖^2≤99999/100000 := by
  rw [← hd x y]
  have hR0 := hr.trans hR
  have hxR := (sq_le_sq₀ (norm_nonneg x) hR0).2 (hx.trans hR)
  have hyR := (sq_le_sq₀ (norm_nonneg y) hR0).2 (hy.trans hR)
  rw [← radial_horizontal_norm_sq (x:=x) he] at hxR
  rw [← radial_horizontal_norm_sq (x:=y) he] at hyR
  exact thin_row_same_sign i hA hH hsx hsy (hE x) (hE y) hxR hyR (by simpa only [ha] using hs)

theorem thin_same_height_side {x y : Fin 6 → ℝ} {A H S W r ν : ℝ}
    (hr : 0≤r) (hR : r≤6576/10000)
    (hA : 0≤A) (hH : 0≤H) (hS : 0≤S) (hW : 0≤W)
    (ex : energy x=S^2) (ey : energy y=W^2)
    (hx : S^2+A^2≤r^2) (hy : W^2+H^2≤r^2)
    (hν : ν≤17/200)
    (hd : -(ν*S*W)≤coordinatesDot x y) :
    sqDistance x y+(A-H)^2≤99999/100000 := by
  have hs := (sq_le_sq₀ hS hr).mp (by linarith only [hx,sq_nonneg A])
  have hw := (sq_le_sq₀ hW hr).mp (by linarith only [hy,sq_nonneg H])
  have hsq := (sq_le_sq₀ hr (by norm_num : (0:ℝ)≤6576/10000)).2 hR
  have hsw := mul_le_mul hs hw hW hr
  have ha := mul_nonneg hA hH
  have hhh := mul_le_mul_of_nonneg_right hν (mul_nonneg hS hW)
  have hhh' := mul_le_mul_of_nonneg_left hsw (show (0:ℝ)≤17/200 by norm_num)
  rw [sqDistance_split,ex,ey]
  nlinarith only [hx,hy,hsq,ha,hd,hhh,hhh']

#print axioms thin_same_physical
#print axioms thin_same_height_side
end OSP.Borsuk.ThinCertificate
