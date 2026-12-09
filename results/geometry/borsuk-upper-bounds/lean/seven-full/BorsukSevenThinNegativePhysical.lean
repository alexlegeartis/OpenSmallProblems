import BorsukSevenThinSamePhysical
import BorsukSevenUniformCover

open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU)

theorem thin_negative_old_physical (i : Fin 14) {e f x y : E7} {r B : ℝ}
    (he : ‖e‖=1) (hr : 651/1000≤r) (hR : r≤rowRHi i)
    (hx : ‖x‖≤r) (hy : ‖y‖≤r) (hlens : ‖y‖^2≤1-r^2+2*r*⟪e,y⟫)
    (hA : (rowT i:ℝ)≤⟪e,x⟫) (hAU : ⟪e,x⟫≤rowU i)
    (hsx : 0<‖radialHorizontal e x‖)
    (az : E7 → Fin 6 → ℝ)
    (ha : ∀ z, az z 0=⟪f,z⟫)
    (hE : ∀ z, energy (az z)=‖radialHorizontal e z‖^2)
    (hd : ∀ z w, sqDistance (az z) (az w)+(⟪e,z⟫-⟪e,w⟫)^2=‖z-w‖^2)
    (hB : B^2=r^2-(1/(2*r)-r)^2) (hB0 : 0≤B)
    (hs : ⟪f,x⟫/‖radialHorizontal e x‖≤-(rowJ i:ℝ))
    (ho : 0<‖radialHorizontal e y‖ → sevenLabelCell sevenRetainedTag.1
        (sevenAzNormalize (az y) ‖radialHorizontal e y‖)) :
    ‖x-y‖^2≤99999/100000 := by
  let A := ⟪e,x⟫
  let H := ⟪e,y⟫
  let S := ‖radialHorizontal e x‖
  let W := ‖radialHorizontal e y‖
  have hr0 : 0≤r := by linarith only [hr]
  have hR₀ : (rowRHi i:ℝ)≤6576/10000 := by fin_cases i <;> norm_num [rowRHi,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have ht : (0:ℝ)≤rowT i := by fin_cases i <;> norm_num [rowT,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hAx : 0≤A := ht.trans hA
  have hL : A^2+S^2=‖x‖^2 := by linarith only [radial_horizontal_norm_sq (x:=x) he]
  have hV : W^2+H^2=‖y‖^2 := radial_horizontal_norm_sq he
  have hnormx := (sq_le_sq₀ (norm_nonneg x) hr0).2 hx
  have hnormy := (sq_le_sq₀ (norm_nonneg y) hr0).2 hy
  have hs' : sevenAzNormalize (az x) S 0≤-(rowJ i:ℝ) := by
    simpa only [sevenAzNormalize,ha,div_eq_mul_inv,mul_comm] using hs
  have ho' : 0<W → SevenAxisCell 0 true (sevenAzNormalize (az y) W) := ho
  rw [←hd x y]
  change sqDistance (az x) (az y)+(A-H)^2≤_
  by_cases hH : 0≤H
  · have hg : (thinGamma i:ℝ)≤17/200 := by fin_cases i <;> norm_num [thinGamma,Matrix.cons_val_zero,Matrix.cons_val_succ]
    apply thin_same_height_side hr0 (hR.trans hR₀) hAx hH (norm_nonneg _) (norm_nonneg _) (hE x) (hE y)
      (by linarith only [hL,hnormx]) (hV ▸ hnormy) hg
    simpa only [neg_mul] using thin_negative_mixed_dot i hsx (norm_nonneg _) (hE x) (hE y) hs' ho'
  · have hVn : W^2+(-H)^2=‖y‖^2 := by simpa using hV
    have hln : ‖y‖^2≤1-r^2-2*r*(-H) := by
      change ‖y‖^2≤1-r^2+2*r*H at hlens
      linarith only [hlens]
    have hh := thin_negative_mixed_cell i hr hR hA hAU (neg_nonneg.mpr (le_of_not_ge hH))
      hsx (norm_nonneg _) (hE x) (hE y) hL hVn hnormx hnormy hln hB hB0 hs' ho'
    simpa only [A,sub_eq_add_neg] using hh

#print axioms thin_negative_old_physical
end OSP.Borsuk.ThinCertificate
