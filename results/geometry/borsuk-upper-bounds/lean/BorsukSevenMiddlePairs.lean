import BorsukSevenFgamma
import BorsukSevenRetainedAxis
open scoped BigOperators
namespace OSP.Borsuk

private def sevenAzTail (x : Fin 6 → ℝ) (i : Fin 5) : ℝ := x i.succ

private theorem seven_az_energy (x : Fin 6 → ℝ) :
    energy (sevenAzTail x)+(x 0)^2=energy x := by
  unfold energy sevenAzTail
  rw [add_comm]
  exact (Fin.sum_univ_succ (fun i : Fin 6 => (x i)^2)).symm

private theorem seven_az_dot (x y : Fin 6 → ℝ) :
    coordinatesDot x y=x 0*y 0+coordinatesDot (sevenAzTail x) (sevenAzTail y) := by
  unfold coordinatesDot sevenAzTail
  rw [Fin.sum_univ_succ]

private theorem seven_az_tail_sq (x : Fin 6 → ℝ) :
    energy (sevenAzTail x) = ∑ k ∈ tails 0, (x k)^2 := by
  have h := Finset.sum_erase_add Finset.univ (fun k : Fin 6 => (x k)^2) (Finset.mem_univ 0)
  change (∑ k ∈ tails 0, (x k)^2)+(x 0)^2=energy x at h
  linarith only [h,seven_az_energy x]

theorem seven_middle_vs_retained_dot {x y : Fin 6 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : x 0≤0)
    (hn : (∑ k ∈ tails 0,(x k)^2)≤(715/1000)^2) (hy : SevenAxisCell 0 true y) :
    -(68/1000) ≤ coordinatesDot x y := by
  obtain ⟨hy0,hyq⟩ := seven_retained_minus_axis_sq hy
  have hh := seven_unsafe_retained_axis_dot
    (x:=sevenAzTail x) (y:=sevenAzTail y) (A:= -x 0) (B:= -y 0)
    (neg_nonneg.mpr hx) hy0 (by rw [neg_sq,seven_az_energy,ex])
    (by rw [neg_sq,seven_az_energy,ey])
    (by rw [seven_az_tail_sq]; exact hn)
    (by rw [seven_az_tail_sq,neg_sq]; exact hyq)
  rw [seven_az_dot]
  simpa only [neg_mul_neg] using hh

theorem seven_same_sign_middle_dot {x y : Fin 6 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hs : 0≤x 0*y 0)
    (hn : (∑ k ∈ tails 0,(x k)^2)≤(715/1000)^2)
    (hm : (∑ k ∈ tails 0,(y k)^2)≤(715/1000)^2) :
    -(23/1000) ≤ coordinatesDot x y := by
  have hh := seven_unsafe_same_axis_dot
    (x:=sevenAzTail x) (y:=sevenAzTail y) (A:= |x 0|) (B:= |y 0|)
    (abs_nonneg _) (abs_nonneg _) (by rw [sq_abs,seven_az_energy,ex])
    (by rw [sq_abs,seven_az_energy,ey])
    (by rw [seven_az_tail_sq]; exact hn)
    (by rw [seven_az_tail_sq]; exact hm)
  rw [← abs_mul,abs_of_nonneg hs] at hh
  rwa [seven_az_dot]

theorem seven_pair_from_two_heights {x y : Fin 6 → ℝ} {A H S T ν L W : ℝ}
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hW : T^2+H^2=W)
    (hd : -(ν*S*T)≤coordinatesDot x y)
    (h : L+W-2*A*H+2*ν*S*T < 1) :
    sqDistance x y+(A-H)^2 < 1 := by
  rw [sqDistance_split,ex,ey]
  nlinarith only [hL,hW,hd,h]

theorem seven_two_unsafe_distance {x y : Fin 6 → ℝ} {A H S T : ℝ}
    (hA : 390/1000≤A) (hH : 390/1000≤H)
    (hS : 0≤S) (hT : 0≤T) (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2≤3/7) (hW : T^2+H^2≤3/7)
    (hd : -((23/1000)*S*T)≤coordinatesDot x y) :
    sqDistance x y+(A-H)^2 < 1 := by
  have hA2 := pow_le_pow_left₀ (by norm_num : 0≤(390/1000:ℝ)) hA 2
  have hH2 := pow_le_pow_left₀ (by norm_num : 0≤(390/1000:ℝ)) hH 2
  have hS' : S ≤ 526/1000 := by nlinarith only [hL,hA2,hS]
  have hT' : T ≤ 526/1000 := by nlinarith only [hW,hH2,hT]
  have hst := mul_le_mul hS' hT' hT (by norm_num : 0≤(526/1000:ℝ))
  have hah := mul_le_mul hA hH (by norm_num : 0≤(390/1000:ℝ)) (by linarith only [hA])
  apply seven_pair_from_two_heights ex ey rfl rfl hd
  nlinarith only [hL,hW,hst,hah]

#print axioms seven_two_unsafe_distance
#print axioms seven_middle_vs_retained_dot
#print axioms seven_same_sign_middle_dot
#print axioms seven_pair_from_two_heights
end OSP.Borsuk
