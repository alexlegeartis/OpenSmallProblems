import MarcusBounds

namespace OSP.MarcusTransfer
open OSP.MarcusBoxes
noncomputable section

def upperReal (m i j : ℕ) : ℝ := (upperNum m i j : ℝ) / (upperDen m : ℝ)
def lowerReal (i j : ℕ) : ℝ := (pointNum i j : ℝ) / (pointDen : ℝ)

theorem checkBox_sound (m l i j : ℕ) (h : checkBox m l i j = true) :
    upperReal m i j ≤ (l : ℝ)/100 ∨
    upperReal m i j ≤ ((l : ℝ)/100)*(2*m*lowerReal i j+4/5-m) := by
  simp only [checkBox, Bool.or_eq_true] at h
  have hd : 0 < (upperDen m : ℝ) := by
    unfold upperDen grid
    push_cast
    positivity
  have hp : 0 < (pointDen : ℝ) := by norm_num [pointDen,grid,unit]
  rcases h with hh | hh
  · left
    have H : 100 * upperNum m i j ≤ l * upperDen m := of_decide_eq_true hh
    have H' : (100 : ℝ) * upperNum m i j ≤ l * upperDen m := by exact_mod_cast H
    rw [upperReal, div_le_div_iff₀ hd (by norm_num : (0:ℝ)<100)]
    nlinarith only [H']
  · right
    have H : 500*(upperNum m i j : Int)*pointDen ≤
        (10*m*pointNum i j+(4-(5 : Int)*m)*pointDen)*l*(upperDen m : Int) :=
      of_decide_eq_true hh
    have H' : (500:ℝ)*(upperNum m i j : ℝ)*(pointDen : ℝ) ≤
        (10*m*(pointNum i j : ℝ)+(4-(5:ℝ)*m)*(pointDen : ℝ))*l*(upperDen m : ℝ) := by
      exact_mod_cast H
    rw [upperReal, lowerReal, div_le_iff₀ hd]
    have hp500 : (0:ℝ) ≤ 500*(pointDen : ℝ) := by positivity
    convert (div_le_div_of_nonneg_right H' hp500) using 1 <;> field_simp [hp.ne'] <;> ring

theorem rounded_real (t : Fin 65) :
    Real.sqrt ((t.val : ℝ)/128) ≤ (rt t : ℝ)/10000 := by
  have H := roundedSquareCheck t
  change (t.val : ℕ)*10000^2 ≤ 128*(rt t)^2 at H
  have C : (t.val : ℝ)*10000^2 ≤ 128*(rt t : ℝ)^2 := by exact_mod_cast H
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · rw [div_pow, div_le_div_iff₀ (by norm_num : (0:ℝ)<128) (by norm_num : (0:ℝ)<10000^2)]
    nlinarith only [C]

theorem grid_cover (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) (hxn : x ≤ n) :
    ∃ i : ℕ, i < n ∧ (i : ℝ) ≤ x ∧ x ≤ (i : ℝ)+1 := by
  by_cases hn' : x = (n:ℝ)
  · have hC : ((n-1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n-1+1=n by omega)
    refine ⟨n-1, by omega, ?_, ?_⟩
    · rw [hn']; linarith only [hC]
    · rw [hn']; exact le_of_eq hC.symm
  · have hlt : x < (n:ℝ) := lt_of_le_of_ne hxn hn'
    have hfloor := Nat.floor_le hx
    refine ⟨⌊x⌋₊, ?_, hfloor, (Nat.lt_floor_add_one x).le⟩
    exact_mod_cast hfloor.trans_lt hlt

theorem parameter_box {l b : ℝ} (hl0 : 1/2 ≤ l) (hl1 : l ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2) :
    ∃ i j : ℕ, 64 ≤ i ∧ i < 128 ∧ j < 64 ∧
       (i : ℝ)/128 ≤ l ∧ l ≤ ((i : ℝ)+1)/128 ∧
       (j : ℝ)/128 ≤ b ∧ b ≤ ((j : ℝ)+1)/128 := by
  obtain ⟨k,hk,hk0,hk1⟩ := grid_cover 64 (by decide) (128*l-64) (by linarith) (by norm_num; linarith)
  obtain ⟨j,hj,hj0,hj1⟩ := grid_cover 64 (by decide) (128*b) (by positivity) (by norm_num; linarith)
  refine ⟨64+k,j,by omega,by omega,hj,?_⟩
  push_cast
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem marcus_real_boxes {l b : ℝ} (hl0 : 1/2 ≤ l) (hl1 : l ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2) :
    ∃ i j : ℕ, 64 ≤ i ∧ i < 128 ∧ j < 64 ∧
       (i : ℝ)/128 ≤ l ∧ l ≤ ((i : ℝ)+1)/128 ∧
       (j : ℝ)/128 ≤ b ∧ b ≤ ((j : ℝ)+1)/128 ∧
       (upperReal 5 i j ≤ (47:ℝ)/100 ∨
         upperReal 5 i j ≤ ((47:ℝ)/100)*(2*(5:ℝ)*lowerReal i j+4/5-5)) ∧
       (upperReal 6 i j ≤ (80:ℝ)/100 ∨
         upperReal 6 i j ≤ ((80:ℝ)/100)*(2*(6:ℝ)*lowerReal i j+4/5-6)) := by
  obtain ⟨i,j,hi,hI,hj,h1,h2,h3,h4⟩ := parameter_box hl0 hl1 hb0 hb1
  refine ⟨i,j,hi,hI,hj,h1,h2,h3,h4, ?_, ?_⟩
  · simpa using checkBox_sound 5 47 i j (coverFive i j hi hI hj)
  · simpa using checkBox_sound 6 80 i j (coverSix i j hi hI hj)

#print axioms marcus_real_boxes
#print axioms checkBox_sound
#print axioms rounded_real
#print axioms parameter_box

end
end OSP.MarcusTransfer
