import BorsukSevenOldP
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_x_axis_tail_bound {y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ey : energy y=1) (hy : SevenXAxis j b y) :
    (∑ k∈tails j,|y k|) ≤ 3*(wordSign b*y j) := by
  let r := wordSign b*y j
  have hr : (84/125:ℝ) ≤ r := hy.2.2.1
  have hr0 : 0 ≤ r := by linarith only [hr]
  -- The energy is the sum on the whole index set.
  have hE := Finset.sum_erase_add Finset.univ (fun k => (y k)^2) (Finset.mem_univ j)
  change (∑ k∈tails j,(y k)^2)+(y j)^2=energy y at hE
  have hR : (y j)^2=r^2 := by dsimp [r]; rw [mul_pow,wordSign_sq,one_mul]
  rw [hR,ey] at hE
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (tails j) (fun k => |y k|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul,tails_card,Nat.cast_ofNat] at hc
  have hrs := pow_le_pow_left₀ (by norm_num : 0 ≤ (84/125:ℝ)) hr 2
  have hS : (∑ k∈tails j,|y k|)^2 ≤ (3*r)^2 := by nlinarith only [hc,hE,hrs]
  exact (abs_le_of_sq_le_sq' hS (by positivity)).2

theorem seven_old_Q_xaxis_pair {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ey : energy y=1) (hy : SevenXAxis j b y) (hx : SixAxisOriginal j (wordSign b) x) :
    0 ≤ coordinatesDot x y := by
  exact seven_original_Q_axis_pair (wordSign_sq b) hx (by linarith only [hy.2.2.1]) le_rfl
    (fun i _ => hy.2.2.2 i) (seven_x_axis_tail_bound ey hy)

theorem seven_old_Q_moved_first_pair {x y : Fin 6 → ℝ} {A T g : ℝ}
    (hx : SixAxisOriginal (0:Fin 6) (-1) x) (hy0 : y 0= -A)
    (hA : 117/100 ≤ A) (hy : SevenYData A T g (Real.sqrt (energy y)))
    (hymax : ∀ i ∈ tails 0,|y i| ≤ 1)
    (hyw : (∑ i ∈ tails 0,|y i|)=1+T+3*g) : 0 ≤ coordinatesDot x y := by
  exact seven_original_Q_axis_pair (s:=(-1:ℝ)) (M:=1) (by norm_num) hx zero_le_one
    (by rw [hy0,neg_one_mul,neg_neg]; linarith only [hA]) hymax
    (by rw [hyw]; linarith only [(seven_moved_first_quadratic hy hA).2.1])

theorem seven_old_P_xaxis_pair {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool} {a : ℝ}
    (ey : energy y=1) (hy : SevenXAxis j b y)
    (hx : SixShiftAxes j (wordSign b*x j) a x)
    (hxpar : 0<a → (∏ i,coordSign x i) = -1)
    (hypar : (∏ i,coordSign y i) = -1)
    (hymin : ∀ i ∈ tails j,-y 0 ≤ |y i|) :
    -(17/200)*Real.sqrt (energy x) ≤ coordinatesDot x y := by
  let r := wordSign b*y j
  let d := -y 0
  let B := wordSign b*x j
  let P := ∑ i∈tails j,(|x i|-a)
  let D := others (0:Fin 6) j
  have hr : (84/125:ℝ) ≤ r := hy.2.2.1
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hd : (17/200:ℝ) ≤ d := hy.2.1
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hP : 0 ≤ P := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hx.2.1 i hi)
  have hB : 2*a+P ≤ B := hx.2.2
  have hB0 : 0 ≤ B := by linarith only [hx.1,hP,hB]
  have hE := sum_split_pair (fun k => (y k)^2) (Ne.symm hy.1)
  change energy y=(∑ k∈D,(y k)^2)+(y 0)^2+(y j)^2 at hE
  have hR : (y j)^2=r^2 := by dsimp [r]; rw [mul_pow,wordSign_sq,one_mul]
  have hD : (y 0)^2=d^2 := by simp [d]
  rw [ey,hR,hD] at hE
  have hr2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (84/125:ℝ)) hr 2
  have hd2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/200:ℝ)) hd 2
  have hF : (∑ k∈D,(y k)^2) ≤ (736/1000:ℝ)^2 := by nlinarith only [hE,hr2,hd2]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq D (fun k => |y k|) (fun _ => (1:ℝ))
  have hDc : D.card=4 := others_card (Ne.symm hy.1)
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,nsmul_eq_mul,hDc,Nat.cast_ofNat] at hc
  have hS : (∑ k∈D,|y k|)^2 ≤ (1472/1000:ℝ)^2 := by nlinarith only [hc,hF]
  have hS' := (abs_le_of_sq_le_sq' hS (by norm_num)).2
  have hD' : (tails j).erase 0=D := others_symm j 0
  have h0t : (0:Fin 6) ∈ tails j := by simp [tails,Ne.symm hy.1]
  have hL := Finset.sum_erase_add (tails j) (fun k => |y k|) h0t
  rw [hD',abs_of_nonpos (show y 0≤0 by linarith only [hd])] at hL
  have hL' : (∑ k∈tails j,|y k|) ≤ (1472/1000:ℝ)+d := by linarith only [hS',hL]
  have hmain := seven_transfer_match (wordSign_sq b) hx (lt_of_lt_of_le (by norm_num) hr)
    hxpar (fun _ => hypar) hymin hd0
  have hU : (∑ k∈tails j,(|x k|-a)*|y k|) ≤ P*r := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy.2.2.2 i) (sub_nonneg.mpr (hx.2.1 i hi))
  have hsplit := six_dot_split (j:=j) (x:=x) (y:=y) (wordSign_sq b)
  change coordinatesDot x y=B*r+(∑ i∈tails j,x i*y i) at hsplit
  have hBR := mul_le_mul_of_nonneg_right hB hr0
  have hAr := mul_le_mul_of_nonneg_left hr hx.1
  have hAd := mul_le_mul_of_nonneg_left hd hx.1
  have hA := mul_le_mul_of_nonneg_left hL' hx.1
  have hh : -(43/1000)*a ≤ coordinatesDot x y := by nlinarith only [hmain,hU,hsplit,hBR,hAr,hAd,hA]
  have hXj : (x j)^2=B^2 := by dsimp [B]; rw [mul_pow,wordSign_sq,one_mul]
  have hX := Finset.sum_erase_add Finset.univ (fun k => (x k)^2) (Finset.mem_univ j)
  change (∑ k∈tails j,(x k)^2)+(x j)^2=energy x at hX
  rw [hXj] at hX
  have hn : 0 ≤ (∑ k∈tails j,(x k)^2) := by positivity
  have hEx : 0 ≤ energy x := by nlinarith only [hX,hn,sq_nonneg B]
  have hN := Real.sq_sqrt hEx
  have hN0 := Real.sqrt_nonneg (energy x)
  have hN' : B ≤ Real.sqrt (energy x) := by nlinarith only [hN,hX,hn,hN0,hB0]
  nlinarith only [hh,hN',hB,hP,hx.1]

#print axioms seven_old_Q_xaxis_pair
#print axioms seven_old_Q_moved_first_pair
#print axioms seven_old_P_xaxis_pair
end OSP.Borsuk
