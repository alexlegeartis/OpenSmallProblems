import MarcusTransfer

namespace OSP.MarcusAssembly
open OSP.MarcusBoxes OSP.MarcusBounds OSP.MarcusTransfer
noncomputable section

def xLo (i : ℕ) : ℝ := (i:ℝ)/128
def xHi (i : ℕ) : ℝ := ((i:ℝ)+1)/128
def bLo (j : ℕ) : ℝ := (j:ℝ)/128
def bHi (j : ℕ) : ℝ := ((j:ℝ)+1)/128
def aHi (i : ℕ) : ℝ := (rt (128-i):ℝ)/10000
def cHi (j : ℕ) : ℝ := (rt (j+1):ℝ)/10000

theorem upperFive (i j : ℕ) (hi : i < 128) (hj : j < 64) :
    upperReal 5 i j = (1-bLo j)^5*h5 (xHi i) := by
  have ha : i ≤ 128 := by omega
  have hb : 1 ≤ 128-i := by omega
  have hc : j ≤ 128 := by omega
  norm_num [upperReal, upperNum, upperDen, hNum, h5, grid, bLo, xHi, List.range_succ,
    List.map_append, List.sum_append, Nat.cast_sub, ha, hb, hc]
  ring

theorem upperSix (i j : ℕ) (hi : i < 128) (hj : j < 64) :
    upperReal 6 i j = (1-bLo j)^6*h6 (xHi i) := by
  have ha : i ≤ 128 := by omega
  have hb : 1 ≤ 128-i := by omega
  have hc : j ≤ 128 := by omega
  norm_num [upperReal, upperNum, upperDen, hNum, h6, grid, bLo, xHi, List.range_succ,
    List.map_append, List.sum_append, Nat.cast_sub, ha, hb, hc]
  ring

theorem cast_nat_sub_max (a b : ℕ) : ((a-b : ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))

theorem lower_ident (i j : ℕ) :
    lowerReal i j = xLo i * max 0 (1-(aHi i+cHi j)^2) - bHi j/2 := by
  let r := rt (128-i)
  let t := rt (j+1)
  have he : (max 0 ((10000:ℝ)^2-((r:ℝ)+t)^2))/10000^2
      = max 0 (1-((r:ℝ)/10000+(t:ℝ)/10000)^2) := by
    rw [← max_div_div_right (by positivity : (0:ℝ) ≤ 10000^2), zero_div]
    congr 1
    ring
  unfold lowerReal pointNum pointDen grid unit xLo bHi aHi cHi
  simp only [Int.cast_sub, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  push_cast
  rw [cast_nat_sub_max]
  simp only [Nat.cast_pow, Nat.cast_add]
  norm_num at he ⊢
  change ((2:ℝ)*i*max 0 ((100000000:ℝ)-((r:ℝ)+t)^2)-((j:ℝ)+1)*100000000)/(25600000000:ℝ) =
    (i:ℝ)/128*max 0 (1-((r:ℝ)/10000+(t:ℝ)/10000)^2)-((j:ℝ)+1)/128/2
  rw [← he]
  ring

def realPoint (lam b : ℝ) : ℝ :=
  lam*max 0 (1-(Real.sqrt (1-lam)+Real.sqrt b)^2)-b/2

theorem box_point (i j : ℕ) {lam b : ℝ} (hi : 64 ≤ i) (hI : i < 128) (hj : j < 64)
    (hx : xLo i ≤ lam) (hB : b ≤ bHi j) : lowerReal i j ≤ realPoint lam b := by
  have ha := rounded_real (⟨128-i, by omega⟩ : Fin 65)
  have hc := rounded_real (⟨j+1, by omega⟩ : Fin 65)
  have hs : (↑(128-i : ℕ):ℝ)/128 = 1-xLo i := by
    rw [Nat.cast_sub (by omega : i ≤ 128)]
    unfold xLo
    ring
  dsimp at ha hc
  rw [hs] at ha
  rw [lower_ident]
  exact point_lower (by unfold xLo; positivity) hx hB ha (by simpa [cHi,bHi] using hc)

theorem normalized_five {l b P Q : ℝ}
    (hl0 : 1/2 ≤ l) (hl1 : l ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2)
    (hP : (47:ℝ)/100 ≤ P)
    (hL : (47:ℝ)/100*(10*realPoint l b+4/5-5) ≤ P)
    (hQ : Q ≤ (1-b)^5*h5 l) : Q ≤ P := by
  obtain ⟨i,j,hi,hI,hj,h1,h2,h3,h4,h5box,_⟩ := marcus_real_boxes hl0 hl1 hb0 hb1
  have hnon : 0 ≤ h5 l := by
    unfold h5
    have := sub_nonneg.mpr hl1
    have : 0 ≤ l := by linarith
    positivity
  have hu : Q ≤ upperReal 5 i j := by
    rw [upperFive i j hI hj]
    exact hQ.trans (envelope_upper hnon (h5_monotone hl0 h2) (by linarith) h3)
  have hp := box_point i j hi hI hj h1 h4
  apply compare_local_box (m := 5) hP hu (by norm_num) hp
  · norm_num at hL ⊢
    exact hL
  · norm_num at h5box ⊢
    exact h5box

theorem normalized_six {l b P Q : ℝ}
    (hl0 : 1/2 ≤ l) (hl1 : l ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2)
    (hP : (80:ℝ)/100 ≤ P)
    (hL : (80:ℝ)/100*(12*realPoint l b+4/5-6) ≤ P)
    (hQ : Q ≤ (1-b)^6*h6 l) : Q ≤ P := by
  obtain ⟨i,j,hi,hI,hj,h1,h2,h3,h4,_,h6box⟩ := marcus_real_boxes hl0 hl1 hb0 hb1
  have hnon : 0 ≤ h6 l := by
    unfold h6
    have := sub_nonneg.mpr hl1
    have : 0 ≤ l := by linarith
    positivity
  have hu : Q ≤ upperReal 6 i j := by
    rw [upperSix i j hI hj]
    have hX : xHi i ≤ 1 := by
      unfold xHi
      have hh : (i:ℝ)<128 := by exact_mod_cast hI
      have hh' : i+1 ≤ 128 := by omega
      have : (i:ℝ)+1≤128 := by exact_mod_cast hh'
      linarith
    exact hQ.trans (envelope_upper hnon (h6_monotone hl0 h2 hX) (by linarith) h3)
  have hp := box_point i j hi hI hj h1 h4
  apply compare_local_box (m := 6) hP hu (by norm_num) hp
  · norm_num at hL ⊢
    exact hL
  · norm_num at h6box ⊢
    exact h6box

theorem cutoff_five {b P Q : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hP : (47:ℝ)/100 ≤ P)
    (hQ : Q ≤ (1-b)^5*h5 (1/2)) : Q ≤ P := by
  have hh : (1-b)^5 ≤ (1:ℝ)^5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  norm_num [h5] at hQ hh
  linarith only [hQ, hh, hP]

theorem cutoff_six {b P Q : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hP : (80:ℝ)/100 ≤ P)
    (hQ : Q ≤ (1-b)^6*h6 (1/2)) : Q ≤ P := by
  have hh : (1-b)^6 ≤ (1:ℝ)^6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  norm_num [h6] at hQ hh
  linarith only [hQ, hh, hP]

#print axioms cutoff_five
#print axioms cutoff_six
#print axioms normalized_five
#print axioms normalized_six
#print axioms upperFive
#print axioms upperSix
#print axioms lower_ident

end
end OSP.MarcusAssembly
