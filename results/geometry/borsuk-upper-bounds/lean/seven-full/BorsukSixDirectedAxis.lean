import BorsukSixDirectedHalf
open scoped BigOperators
namespace OSP.Borsuk

theorem unit_coord_bound {m : ℕ} {x : Fin m → ℝ} (hx : energy x=1) (i : Fin m) :
    |x i| ≤ 1 := by
  have hh := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  change (x i)^2 ≤ energy x at hh
  rw [hx,← sq_abs] at hh
  nlinarith only [hh,abs_nonneg (x i)]

theorem axis_mid_lower_bound {j : Fin 5} {s : ℝ} {x y : Fin 5 → ℝ}
    (hs : s^2=1) (hx : AxisFiveNormal (547/500) j s x)
    (ex : energy x=1) (ey : energy y=1) (hy : 7/10 ≤ s*y j) :
    -(77/1000:ℝ) ≤ coordinatesDot x y := by
  let T := (Finset.univ : Finset (Fin 5)).erase j
  let A := s*x j
  let B := s*y j
  have hA : A^2=(x j)^2 := by dsimp [A]; rw [mul_pow,hs,one_mul]
  have hB : B^2=(y j)^2 := by dsimp [B]; rw [mul_pow,hs,one_mul]
  have sX : (∑ k ∈ T,(x k)^2)+A^2=1 := by
    rw [hA]; exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).trans ex
  have sY : (∑ k ∈ T,(y k)^2)+B^2=1 := by
    rw [hB]; exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).trans ey
  have hX := five_axis_tail_norm hx hs
  change (∑ k ∈ T,(x k)^2) ≤ ((547/500:ℝ)*A)^2 at hX
  have hAn : 0 ≤ A := hx.1
  have hBn : (7/10:ℝ) ≤ B := hy
  have hAL : (674/1000:ℝ) ≤ A := by nlinarith only [hX,sX,hAn]
  have hBL : (7/10:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) hBn 2
  have hAL' : (674/1000:ℝ)^2 ≤ A^2 := pow_le_pow_left₀ (by norm_num) hAL 2
  have hxt : (∑ k ∈ T,(x k)^2) ≤ (739/1000:ℝ)^2 := by nlinarith only [hAL',sX]
  have hyt : (∑ k ∈ T,(y k)^2) ≤ (715/1000:ℝ)^2 := by nlinarith only [hBL,sY]
  have hS := Finset.sum_mul_sq_le_sq_mul_sq T x y
  have hP := mul_le_mul hxt hyt (show 0 ≤ ∑ k ∈ T,(y k)^2 by positivity)
    (sq_nonneg (739/1000:ℝ))
  have hTail : -((739/1000:ℝ)*(715/1000)) ≤ ∑ k ∈ T,x k*y k := by nlinarith only [hS,hP]
  have hAB := mul_le_mul hAL hBn (by norm_num : 0 ≤ (7/10:ℝ)) hAn
  have hh := Finset.sum_erase_add Finset.univ (fun k => x k*y k) (Finset.mem_univ j)
  change (∑ k ∈ T,x k*y k)+x j*y j=coordinatesDot x y at hh
  have he : x j*y j=A*B := by dsimp [A,B]; calc
    _ = s^2*(x j*y j) := by rw [hs,one_mul]
    _ = _ := by ring
  rw [he] at hh
  linarith only [hTail,hAB,hh]

theorem axis_upper_lower_nonneg {j : Fin 5} {s : ℝ} {x y : Fin 5 → ℝ}
    (hs : s^2=1) (hx : AxisFiveNormal (547/500) j s x)
    (hy : (∑ i ∈ Finset.univ.erase j,|y i|) ≤ s*y j) : 0 ≤ coordinatesDot x y := by
  let T := (Finset.univ : Finset (Fin 5)).erase j
  let A := s*x j
  let B := s*y j
  have hT : (∑ k ∈ T,-(A* |y k|)) ≤ ∑ k ∈ T,x k*y k := by
    apply Finset.sum_le_sum
    intro k _
    calc
      _ ≤ -(|x k| * |y k|) := neg_le_neg (mul_le_mul_of_nonneg_right (hx.2.1 k) (abs_nonneg _))
      _ ≤ _ := by rw [← abs_mul]; exact neg_abs_le _
  rw [Finset.sum_neg_distrib,← Finset.mul_sum] at hT
  have hh := mul_le_mul_of_nonneg_left hy hx.1
  change A*(∑ k ∈ T,|y k|) ≤ A*B at hh
  have hp := Finset.sum_erase_add Finset.univ (fun k => x k*y k) (Finset.mem_univ j)
  change (∑ k ∈ T,x k*y k)+x j*y j=coordinatesDot x y at hp
  have he : x j*y j=A*B := by dsimp [A,B]; calc
    _ = s^2*(x j*y j) := by rw [hs,one_mul]
    _ = _ := by ring
  rw [he] at hp
  linarith only [hT,hh,hp]

theorem mid_even_corner {y : Fin 5 → ℝ} (ey : energy y=1)
    (h : ∀ i, 0 ≤ y i ∧ y i ≤ 7/10) : CornerValid y := by
  refine ⟨fun i j _ => add_nonneg (h i).1 (h j).1,fun i => ?_⟩
  let T := (Finset.univ : Finset (Fin 5)).erase i
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) y (Finset.mem_univ i)
  have hs' := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) (fun k => (y k)^2) (Finset.mem_univ i)
  change (∑ k ∈ T,(y k)^2)+(y i)^2=energy y at hs'
  rw [ey] at hs'
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s:=T) (fun k _ => (h k).1)
  have hsum : 0 ≤ ∑ k ∈ T,y k := Finset.sum_nonneg (fun j _ => (h j).1)
  have hunit := pow_le_pow_left₀ (h i).1 (h i).2 2
  have hi : y i ≤ ∑ k ∈ T,y k := by
    nlinarith only [hunit,hs',hh,hsum,(h i).1]
  rw [abs_of_nonneg (h i).1]
  change (∑ k ∈ T,y k)+y i = ∑ k,y k at hs
  linarith only [hi,hs]

#print axioms axis_mid_lower_bound
#print axioms axis_upper_lower_nonneg
#print axioms mid_even_corner
end OSP.Borsuk
