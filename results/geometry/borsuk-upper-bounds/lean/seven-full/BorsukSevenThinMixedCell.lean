import BorsukSevenThinMixedDistance
import BorsukSevenMixedClosure

namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU)

theorem thin_negative_mixed_dot (i : Fin 14)
    {x y : Fin 6 → ℝ} {S W : ℝ}
    (hS : 0 < S) (hW : 0 ≤ W) (ex : energy x=S^2) (ey : energy y=W^2)
    (hx : sevenAzNormalize x S 0 ≤ -(rowJ i:ℝ))
    (hy : 0 < W → SevenAxisCell 0 true (sevenAzNormalize y W)) :
    -(thinGamma i:ℝ)*S*W ≤ coordinatesDot x y := by
  have hdot := seven_lift_azimuth_dot (ν := (thinGamma i:ℝ)) hS.le hW ex ey (by
    intro hs hw
    have hdata := thin_angle_numeric i
    dsimp only at hdata
    have hJq : (0:ℚ) ≤ rowJ i := hdata.1.trans hdata.2.1
    have hDq : (0:ℚ) ≤ thinD i := by tauto
    have hJ : (0:ℝ) ≤ rowJ i := by exact_mod_cast hJq
    have hD : (0:ℝ) ≤ thinD i := by exact_mod_cast hDq
    have hdq : (1-rowJ i^2:ℚ) ≤ thinD i^2 := by tauto
    have hgq : ((111804/100000:ℚ)*thinD i-rowJ i) ≤ (3/2)*thinGamma i := by tauto
    have hd' : ((1-rowJ i^2:ℚ):ℝ) ≤ ((thinD i^2:ℚ):ℝ) := by exact_mod_cast hdq
    have hg' : ((((111804/100000:ℚ)*thinD i-rowJ i):ℚ):ℝ) ≤ ((((3/2:ℚ)*thinGamma i):ℚ):ℝ) := by exact_mod_cast hgq
    push_cast at hd' hg'
    exact thin_negative_axis_join (sevenAzNormalize_energy hs ex) (sevenAzNormalize_energy hw ey)
      hJ hx (hy hw) hD hd' hg')
  simpa only [neg_mul] using hdot

theorem thin_negative_mixed_cell (i : Fin 14)
    {x y : Fin 6 → ℝ} {r A H S W B L V : ℝ}
    (hr : 651/1000≤r) (hR : r≤rowRHi i)
    (hA : (rowT i:ℝ)≤A) (hAU : A≤rowU i) (hH : 0≤H)
    (hS : 0<S) (hW : 0≤W) (ex : energy x=S^2) (ey : energy y=W^2)
    (hL : A^2+S^2=L) (hV : W^2+H^2=V)
    (hball : L≤r^2) (hold : V≤r^2) (hlens : V≤1-r^2-2*r*H)
    (hB : B^2=r^2-(1/(2*r)-r)^2) (hB0 : 0≤B)
    (hx : sevenAzNormalize x S 0 ≤ -(rowJ i:ℝ))
    (hy : 0 < W → SevenAxisCell 0 true (sevenAzNormalize y W)) :
    sqDistance x y+(A+H)^2≤99999/100000 :=
  thin_negative_new_old_distance i hr hR hA hAU hH hS.le hW ex ey hL hV
    hball hold hlens hB hB0 (thin_negative_mixed_dot i hS hW ex ey hx hy)

#print axioms thin_negative_mixed_cell
end OSP.Borsuk.ThinCertificate
