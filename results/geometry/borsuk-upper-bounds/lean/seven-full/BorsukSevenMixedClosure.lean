import BorsukSevenMiddlePairs
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def sevenAzNormalize (x : Fin 6 → ℝ) (S : ℝ) : Fin 6 → ℝ := fun i => S⁻¹*x i

theorem sevenAzNormalize_energy {x : Fin 6 → ℝ} {S : ℝ}
    (hS : 0<S) (ex : energy x=S^2) : energy (sevenAzNormalize x S)=1 := by
  change energy (fun i => S⁻¹*x i)=1
  rw [energy_scaling_six,ex]
  field_simp [hS.ne']

private theorem energy_zero_six {x : Fin 6 → ℝ} (h : energy x=0) : x=0 := by
  funext i
  have h' : x i^2 ≤ energy x := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) => sq_nonneg (x j)) (Finset.mem_univ i)
  change x i=0
  nlinarith only [h,h']

theorem seven_lift_azimuth_dot {x y : Fin 6 → ℝ} {S T ν : ℝ}
    (hS : 0≤S) (hT : 0≤T) (ex : energy x=S^2) (ey : energy y=T^2)
    (h : 0<S → 0<T → -ν≤coordinatesDot (sevenAzNormalize x S) (sevenAzNormalize y T)) :
    -(ν*S*T)≤coordinatesDot x y := by
  rcases hS.eq_or_lt with hs|hs
  · have hx := energy_zero_six (by simpa [← hs] using ex)
    subst x
    simp [← hs,coordinatesDot]
  rcases hT.eq_or_lt with ht|ht
  · have hy := energy_zero_six (by simpa [← ht] using ey)
    subst y
    simp [← ht,coordinatesDot]
  have h' := mul_le_mul_of_nonneg_left (h hs ht) (mul_nonneg hs.le ht.le)
  have hx : (fun i => S*sevenAzNormalize x S i)=x := by
    funext i; simp [sevenAzNormalize,hs.ne']
  have hy : (fun i => T*sevenAzNormalize y T i)=y := by
    funext i; simp [sevenAzNormalize,ht.ne']
  rw [← dot_scaling_six, hx, hy] at h'
  nlinarith only [h']

theorem seven_mixed_below_pole_distance {x y : Fin 6 → ℝ} {r A H L W S T ν b B : ℝ}
    (hr : 651/1000≤r) (hr2 : r^2≤3/7)
    (hA : 0≤A) (hAr : A≤r) (hH : 0≤H) (hb : 0≤b) (hb1 : b≤1171/10000)
    (hB : 0<B) (hS : 0≤S) (hS1 : S≤655/1000) (hT : 0≤T)
    (hT1 : T≤655/1000) (hH1 : H≤655/1000)
    (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hbEq : 2*r*b=1-2*r^2) (hBEq : B^2+b^2=r^2)
    (ex : energy x=S^2) (ey : energy y=T^2) (hL : S^2+A^2=L) (hL1 : L≤r^2)
    (hW : T^2+H^2=W) (hW1 : W≤r^2) (hW2 : W≤1-r^2-2*r*H)
    (hd : -(ν*S*T)≤coordinatesDot x y)
    (hF : 1/50≤A → L+r^2+2*A*b+2*ν*S*B<1) :
    sqDistance x y+(A-(-H))^2 < 1 := by
  have hW' : T^2+(-H)^2=W := by rwa [neg_sq]
  apply seven_pair_from_two_heights ex ey hL hW' hd
  by_cases ha : 1/50≤A
  · have sl := seven_Fmu_join_slope hr hb hb1 hB.le hBEq ha hS hS1 hν hν1
    have h := seven_mixed_lens_join (L:=L) hA hAr hH hb hB hS hT hν hbEq hBEq hW hW1 hW2 sl
    linarith only [h,hF ha]
  · have h := seven_mixed_lens_small_height hA (le_of_not_ge ha) hH hH1 hr2 hL1 hW1
      hS hS1 hT hT1 hν hν1
    linarith only [h]

#print axioms sevenAzNormalize_energy
#print axioms seven_lift_azimuth_dot
#print axioms seven_mixed_below_pole_distance
end OSP.Borsuk
