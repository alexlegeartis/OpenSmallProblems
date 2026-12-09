import BorsukSevenThinActualPoint
import BorsukSevenThickHeightBridge

open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU real_height_data)

theorem thin_cap_join (i : Fin 14) {e x z : E7} (he : ‖e‖=1) {r : ℝ}
    (hr : 0≤r) (hR : r≤rowRHi i)
    (hx : (rowT i:ℝ)≤⟪e,x⟫) (hz : (rowU i:ℝ)≤⟪e,z⟫)
    (hxn : ‖x‖≤r) (hzn : ‖z‖≤r) : ‖x-z‖^2≤99999/100000 := by
  obtain ⟨box,hbox,_,hboxR,hboxT,hboxU⟩ := thin_row_box i
  rw [←hboxR] at hR
  rw [←hboxT] at hx
  rw [←hboxU] at hz
  obtain ⟨_,_,_,hT,hTU,_,_,hS,hD,hST,hDU,_,_,_,hC⟩ := real_height_data hbox
  exact seven_thick_high_join he hR hr hT.le (hT.le.trans hTU) hx hz hxn hzn
    hS.le hD.le hST hDU hC

theorem thin_cap_join_high_high (i : Fin 14) {e x z : E7} (he : ‖e‖=1) {r : ℝ}
    (hr : 0≤r) (hR : r≤rowRHi i)
    (hx : (rowU i:ℝ)≤⟪e,x⟫) (hz : (rowU i:ℝ)≤⟪e,z⟫)
    (hxn : ‖x‖≤r) (hzn : ‖z‖≤r) : ‖x-z‖^2≤99999/100000 := by
  obtain ⟨box,hbox,_,_,hboxT,hboxU⟩ := thin_row_box i
  have htu := (real_height_data hbox).2.2.2.2.1
  rw [hboxT,hboxU] at htu
  exact thin_cap_join i he hr hR (htu.trans hx) hz hxn hzn

#print axioms thin_cap_join
#print axioms thin_cap_join_high_high
end OSP.Borsuk.ThinCertificate
