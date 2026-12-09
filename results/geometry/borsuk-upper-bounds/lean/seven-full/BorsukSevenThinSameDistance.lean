import BorsukSevenThinAngleData
import BorsukSevenThinSameAngle

namespace OSP.Borsuk.ThinCertificate
open OSP.Borsuk.ThickCertificate (rowRHi rowT)

theorem thin_same_height_distance {x y : Fin 6 → ℝ} {A H S W R T C : ℝ}
    (hT : 0 ≤ T) (hA : T ≤ A) (hH : T ≤ H)
    (ex : energy x = S^2) (ey : energy y = W^2)
    (hx : S^2+A^2 ≤ R^2) (hy : W^2+H^2 ≤ R^2)
    (hC : 2*C^2 ≤ 1) (hd : (2*C^2-1)*S*W ≤ coordinatesDot x y)
    (hc : 4*(R^2-T^2)*(1-C^2) ≤ 99999/100000) :
    sqDistance x y + (A-H)^2 ≤ 99999/100000 := by
  have hA2 := (sq_le_sq₀ hT (hT.trans hA)).2 hA
  have hH2 := (sq_le_sq₀ hT (hT.trans hH)).2 hH
  have hh := mul_le_mul hA hH hT (hT.trans hA)
  have hp : S*W ≤ R^2-T^2 := by nlinarith only [hx,hy,hA2,hH2,sq_nonneg (S-W)]
  have hc0 : 0 ≤ 1-2*C^2 := by linarith only [hC]
  have hdot : -(1-2*C^2)*(R^2-T^2) ≤ coordinatesDot x y := by
    have hb := mul_le_mul_of_nonneg_left hp hc0
    nlinarith only [hd,hb]
  rw [sqDistance_split,ex,ey]
  nlinarith only [hx,hy,hh,hdot,hc]

theorem thin_row_same_sign {x y : Fin 6 → ℝ} {A H S W : ℝ} (i : Fin 14)
    (hA : (rowT i:ℝ) ≤ A) (hH : (rowT i:ℝ) ≤ H)
    (hS : 0 < S) (hW : 0 < W)
    (ex : energy x = S^2) (ey : energy y = W^2)
    (hx : S^2+A^2 ≤ (rowRHi i:ℝ)^2) (hy : W^2+H^2 ≤ (rowRHi i:ℝ)^2)
    (hs : ((rowC i:ℝ) ≤ x 0/S ∧ (rowC i:ℝ) ≤ y 0/W) ∨
       (x 0/S ≤ -(rowJ i:ℝ) ∧ y 0/W ≤ -(rowJ i:ℝ))) :
    sqDistance x y + (A-H)^2 ≤ 99999/100000 := by
  have hT : (0:ℝ) ≤ rowT i := by fin_cases i <;> norm_num [rowT,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hc1 : 2*(rowC i:ℝ)^2 ≤ 1 := by fin_cases i <;> norm_num [rowC,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hdata := thin_angle_numeric i
  dsimp only at hdata
  have hC : (0:ℝ) ≤ rowC i := by exact_mod_cast hdata.1
  have hJ : (rowC i:ℝ) ≤ rowJ i := by exact_mod_cast hdata.2.1
  have hq : (4*(rowRHi i ^ 2 - rowT i ^ 2)*(1-rowC i ^ 2):ℚ) ≤ 99999/100000 := by tauto
  have hex : energy (fun j => x j/S)=1 := by
    unfold energy
    simp only [div_pow]
    rw [← Finset.sum_div]
    change energy x / S^2 = 1
    rw [ex,div_self (pow_ne_zero _ hS.ne')]
  have hey : energy (fun j => y j/W)=1 := by
    unfold energy
    simp only [div_pow]
    rw [← Finset.sum_div]
    change energy y / W^2 = 1
    rw [ey,div_self (pow_ne_zero _ hW.ne')]
  have hb := thin_same_sign_dot hex hey hC (by
    rcases hs with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h.1.trans (neg_le_neg hJ),h.2.trans (neg_le_neg hJ)⟩)
  have hh : coordinatesDot (fun j => x j/S) (fun j => y j/W) = coordinatesDot x y/(S*W) := by
    unfold coordinatesDot
    simp only [div_mul_div_comm]
    rw [← Finset.sum_div]
  rw [hh] at hb
  have hdot := (le_div_iff₀ (mul_pos hS hW)).mp hb
  apply thin_same_height_distance hT hA hH ex ey hx hy hc1
  · simpa only [mul_assoc] using hdot
  · have hcR : ((4*(rowRHi i ^ 2 - rowT i ^ 2)*(1-rowC i ^ 2):ℚ):ℝ) ≤ ((99999/100000:ℚ):ℝ) := by exact_mod_cast hq
    push_cast at hcR
    exact hcR

#print axioms thin_same_height_distance
#print axioms thin_row_same_sign
end OSP.Borsuk.ThinCertificate
