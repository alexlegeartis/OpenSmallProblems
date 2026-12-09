import BorsukSixLowCover
open scoped BigOperators
namespace OSP.Borsuk

theorem unit_dot_ge_neg_one {m : ℕ} {x y : Fin m → ℝ}
    (ex : energy x=1) (ey : energy y=1) : -1 ≤ coordinatesDot x y := by
  have hn : 0 ≤ ∑ k,(x k+y k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have he : (∑ k,(x k+y k)^2)=energy x+energy y+2*coordinatesDot x y := by
    calc
      _ = ∑ k,((x k)^2+(y k)^2+2*(x k*y k)) :=
        Finset.sum_congr rfl (fun k _ => by ring)
      _ = _ := by simp [energy,coordinatesDot,Finset.sum_add_distrib,Finset.mul_sum]
  linarith only [hn,he,ex,ey]

theorem raised_axis_pair {x y : Fin 5 → ℝ} {j : Fin 5} {s : ℝ}
    (hs : s^2=1) (ex : energy x=1) (ey : energy y=1)
    (hx : 7/10 ≤ s*x j) (hy : 7/10 ≤ s*y j) : -(2/3:ℝ) ≤ coordinatesDot x y := by
  let T := (Finset.univ : Finset (Fin 5)).erase j
  have hS := Finset.sum_mul_sq_le_sq_mul_sq T x y
  have tx := Finset.sum_erase_add Finset.univ (fun k => (x k)^2) (Finset.mem_univ j)
  have ty := Finset.sum_erase_add Finset.univ (fun k => (y k)^2) (Finset.mem_univ j)
  change (∑ k ∈ T,(x k)^2)+(x j)^2=energy x at tx
  change (∑ k ∈ T,(y k)^2)+(y j)^2=energy y at ty
  rw [ex] at tx
  rw [ey] at ty
  have xx := pow_le_pow_left₀ (by norm_num : 0 ≤ (7/10:ℝ)) hx 2
  have yy := pow_le_pow_left₀ (by norm_num : 0 ≤ (7/10:ℝ)) hy 2
  rw [mul_pow,hs,one_mul] at xx yy
  have ax : (∑ k ∈ T,(x k)^2) ≤ 51/100 := by nlinarith only [xx,tx]
  have ay : (∑ k ∈ T,(y k)^2) ≤ 51/100 := by nlinarith only [yy,ty]
  have hP := mul_le_mul ax ay (show 0 ≤ ∑ k ∈ T,(y k)^2 by positivity) (by norm_num : 0 ≤ (51/100:ℝ))
  have hTail : -(51/100:ℝ) ≤ ∑ k ∈ T,x k*y k := by nlinarith only [hS,hP]
  have hAB := mul_le_mul hx hy (by norm_num : 0 ≤ (7/10:ℝ)) (by linarith only [hx])
  have he : (s*x j)*(s*y j)=x j*y j := by calc
    _ = s^2*(x j*y j) := by ring
    _ = _ := by rw [hs,one_mul]
  rw [he] at hAB
  have hsum := Finset.sum_erase_add Finset.univ (fun k => x k*y k) (Finset.mem_univ j)
  change (∑ k ∈ T,x k*y k)+x j*y j=coordinatesDot x y at hsum
  linarith only [hTail,hAB,hsum]

theorem upper_axis_coordinate {x : Fin 5 → ℝ} {j : Fin 5} {s : ℝ}
    (ex : energy x=1) (hs : s^2=1)
    (hx : (∑ k ∈ Finset.univ.erase j,|x k|) ≤ s*x j) :
    7/10 ≤ s*x j := by
  let T := (Finset.univ : Finset (Fin 5)).erase j
  have hT : 0 ≤ ∑ k ∈ T, |x k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have htx := pow_le_pow_left₀ hT hx 2
  have ht := Finset.sum_sq_le_sq_sum_of_nonneg (s:=T) (fun k _ => abs_nonneg (x k))
  simp only [sq_abs] at ht
  have hh := Finset.sum_erase_add Finset.univ (fun k => (x k)^2) (Finset.mem_univ j)
  change (∑ k ∈ T,(x k)^2)+(x j)^2=energy x at hh
  rw [ex] at hh
  have he : (s*x j)^2=(x j)^2 := by rw [mul_pow,hs,one_mul]
  have hn := hT.trans hx
  nlinarith only [htx,ht,hh,he,hn]

theorem raised_half_pair {x y : Fin 5 → ℝ}
    (ex : energy x=1) (ey : energy y=1)
    {i j : Fin 5}
    (hx : ∀ k, k ≠ i → 0 ≤ x k) (hy : ∀ k, k ≠ j → 0 ≤ y k)
    (hx' : -(81/250:ℝ) ≤ x i) (hy' : -(81/250:ℝ) ≤ y j) :
    -(2/3:ℝ) ≤ coordinatesDot x y := by
  have hb {a b : ℝ} (haa : -(81/250:ℝ) ≤ a) (ha : |a| ≤ 1)
      (hbb : -(81/250:ℝ) ≤ b) (hb : |b| ≤ 1) : -(81/250:ℝ) ≤ a*b := by
    by_cases hna : 0 ≤ a
    · by_cases hnb : 0 ≤ b
      · have h := mul_nonneg hna hnb
        linarith only [h]
      · have h1 := mul_le_mul_of_nonneg_left hbb hna
        have h2 := mul_le_mul_of_nonpos_right ((le_abs_self a).trans ha)
          (by norm_num : -(81/250:ℝ) ≤ 0)
        linarith only [h1,h2]
    · by_cases hnb : 0 ≤ b
      · have h1 := mul_le_mul_of_nonneg_right haa hnb
        have h2 := mul_le_mul_of_nonpos_left ((le_abs_self b).trans hb)
          (by norm_num : -(81/250:ℝ) ≤ 0)
        linarith only [h1,h2]
      · have h := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hna) (le_of_not_ge hnb)
        linarith only [h]
  have hAl (k : Fin 5) : -(81/250:ℝ) ≤ x k := by
    by_cases hk:k=i
    · simpa [hk] using hx'
    · linarith only [hx k hk]
  have hBl (k : Fin 5) : -(81/250:ℝ) ≤ y k := by
    by_cases hk:k=j
    · simpa [hk] using hy'
    · linarith only [hy k hk]
  by_cases hij : i=j
  · subst j
    have hs := Finset.sum_erase_add Finset.univ (fun k => x k*y k) (Finset.mem_univ i)
    change _ = coordinatesDot x y at hs
    have hN : 0 ≤ ∑ k ∈ Finset.univ.erase i,x k*y k :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (hx k (Finset.mem_erase.mp hk).1) (hy k (Finset.mem_erase.mp hk).1))
    linarith only [hs,hN,hb hx' (unit_coord_bound ex i) hy' (unit_coord_bound ey i)]
  · have hs := sum_split_pair (fun k => x k*y k) hij
    change coordinatesDot x y = _ at hs
    have hN : 0 ≤ ∑ k ∈ others i j,x k*y k := Finset.sum_nonneg
      (fun k hk => mul_nonneg (hx k (mem_others.mp hk).2) (hy k (mem_others.mp hk).1))
    linarith only [hs,hN,hb hx' (unit_coord_bound ex i) (hBl i) (unit_coord_bound ey i),
      hb (hAl j) (unit_coord_bound ex j) hy' (unit_coord_bound ey j)]

#print axioms raised_half_pair
#print axioms upper_axis_coordinate
#print axioms raised_axis_pair
end OSP.Borsuk
