import AcuteCorner
import Mathlib.Analysis.Real.Sqrt
open scoped BigOperators
namespace OSP.Borsuk

def CircularAxis {m : ℕ} (j : Fin m) (x : Fin m → ℝ) : Prop :=
  0 ≤ x j ∧ (∑ k ∈ Finset.univ.erase j, (x k)^2) ≤ (x j)^2

theorem circular_axis_acute {m : ℕ} {j : Fin m} {x y : Fin m → ℝ}
    (hx : CircularAxis j x) (hy : CircularAxis j y) :
    0 ≤ coordinatesDot x y := by
  let T := (Finset.univ:Finset (Fin m)).erase j
  have h₁ := Finset.sum_mul_sq_le_sq_mul_sq T x y
  have hx' : (∑ k ∈ T,(x k)^2) ≤ (x j)^2 := hx.2
  have hy' : (∑ k ∈ T,(y k)^2) ≤ (y j)^2 := hy.2
  have hS := mul_le_mul hx' hy' (Finset.sum_nonneg (fun i _ => sq_nonneg (y i))) (sq_nonneg (x j))
  have hV : (∑ k ∈ T, x k*y k)^2 ≤ (x j*y j)^2 := by nlinarith only [h₁,hS]
  have hN := mul_nonneg hx.1 hy.1
  have hh : -(x j*y j) ≤ ∑ k ∈ T, x k*y k := by nlinarith
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => x j*y j)
    (Finset.mem_univ j)
  unfold coordinatesDot
  change (∑ k ∈ T, x k*y k) + x j*y j = ∑ k, x k*y k at hsum
  linarith only [hh,hsum]

theorem blockHalf_large {m : ℕ} (hm : 7 ≤ m) :
    1 ≤ blockHalf m ∧ ((m-1:ℕ):ℝ) ≤ (blockHalf m)^2 := by
  have h5 : (5:ℝ) ≤ ((m-2:ℕ):ℝ) := by exact_mod_cast (show 5 ≤ m-2 by omega)
  have he : ((m-1:ℕ):ℝ) = ((m-2:ℕ):ℝ)+1 := by
    exact_mod_cast (show m-1=m-2+1 by omega)
  unfold blockHalf
  rw [he]
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ ((m-2:ℕ):ℝ)+1 by positivity)]

theorem transferred_circular {m : ℕ} (hm : 7 ≤ m) {i j : Fin m} (hij : i ≠ j)
    {x : Fin m → ℝ} (hx : CornerValid x) (hi : x i ≤ 0)
    (htrans : blockHalf m*x i ≤ x j-(∑ k ∈ others i j,x k)) :
    CircularAxis j x := by
  let a := -x i
  let T := others i j
  let e (k : Fin m) := x k-a
  let P := ∑ k ∈ T,e k
  let B := blockHalf m
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have he (k : Fin m) (hk : k ∈ T) : 0 ≤ e k := by
    have hh := hx.1 k i (mem_others.mp hk).2
    dsimp [e,a]
    linarith
  have hp : 0 ≤ P := Finset.sum_nonneg he
  have hb := blockHalf_large hm
  have hbn : 0 ≤ B := by linarith only [hb.1]
  have hdim : (T.card:ℝ) = 2*B := by simp [T,others_card hij,B,blockHalf]; ring
  have hsum : (∑ k ∈ T,x k) = P+2*B*a := by
    have hh : (∑ k ∈ T,x k) = ∑ k ∈ T, (e k+a) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [e]; ring
    simpa [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hdim,P] using hh
  have hj : B*a+P ≤ x j := by
    have hae : x i = -a := by dsimp [a]; ring
    rw [hae] at htrans
    change B*(-a) ≤ x j-(∑ k ∈ T,x k) at htrans
    linarith only [htrans,hsum]
  have hj0 : 0 ≤ x j := by linarith [mul_nonneg hbn ha]
  refine ⟨hj0,?_⟩
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg he
  have hsum2 : (∑ k ∈ T,(x k)^2) =
      (∑ k ∈ T,(e k)^2) + 2*a*P + (T.card:ℝ)*a^2 := by
    calc
      _ = ∑ k ∈ T, ((e k)^2 + (2*a)*e k+a^2) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [e]; ring
      _ = _ := by
        simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,P]
  have hs := Finset.sum_erase_add ((Finset.univ:Finset (Fin m)).erase j)
    (fun k => x k^2) (show i ∈ (Finset.univ:Finset (Fin m)).erase j by simp [hij])
  have hst : ((Finset.univ:Finset (Fin m)).erase j).erase i = T :=
    (others_symm j i)
  rw [hst] at hs
  have hae : (x i)^2=a^2 := by dsimp [a]; ring
  have hed : ((m-1:ℕ):ℝ)=(T.card:ℝ)+1 := by
    rw [show T.card=m-2 from others_card hij]
    exact_mod_cast (show m-1=m-2+1 by omega)
  have hh := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg a)
  rw [hed] at hh
  have hmix := mul_le_mul_of_nonneg_right hb.1 (show 0 ≤ a*P by positivity)
  have hJ := pow_le_pow_left₀ (show 0 ≤ B*a+P by positivity) hj 2
  nlinarith only [hs,hae,hsum2,hsq,hh,hmix,hJ]

#print axioms circular_axis_acute
#print axioms transferred_circular
end OSP.Borsuk

namespace OSP.Borsuk

theorem tail_norm_from_l1_sub_twice {I : Type*} (s : Finset I) {f : I → ℝ} {c A : ℝ}
    (hc : 0 ≤ c) (hm : 4 ≤ s.card) (hF : ∀ i ∈ s, c ≤ f i)
    (hA : (∑ i ∈ s, f i)-2*c ≤ A) :
    (∑ i ∈ s, (f i)^2) ≤ A^2 := by
  let e (i : I) := f i-c
  let B := ∑ i ∈ s,e i
  let d := (s.card:ℝ)
  have he (i : I) (hi : i ∈ s) : 0 ≤ e i := sub_nonneg.mpr (hF i hi)
  have hB : 0 ≤ B := Finset.sum_nonneg he
  have hd : (4:ℝ) ≤ d := by dsimp [d]; exact_mod_cast hm
  have hd' : 0 ≤ d-2 := by linarith
  have hsum : (∑ i ∈ s, f i)=B+d*c := by
    calc
      _ = ∑ i ∈ s, (e i+c) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [e]; ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,B,d]
  have hsz : (d-2)*c+B ≤ A := by linarith only [hA,hsum]
  have hpoly : d ≤ (d-2)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ d-4 by linarith) (show 0 ≤ d-1 by linarith)]
  have hp := mul_le_mul_of_nonneg_right hpoly (sq_nonneg c)
  have hq := mul_le_mul_of_nonneg_right (show 1 ≤ d-2 by linarith) (show 0 ≤ c*B by positivity)
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg he
  change (∑ i ∈ s,(e i)^2) ≤ B^2 at hsq
  have hQ := pow_le_pow_left₀ (show 0 ≤ (d-2)*c+B by positivity) hsz 2
  calc
    _ = (∑ i ∈ s,(e i)^2)+2*c*B+d*c^2 := by
      calc
        _ = ∑ i ∈ s, ((e i)^2+(2*c)*e i+c^2) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [e]; ring
        _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,B,d]
    _ ≤ _ := by nlinarith only [hp,hq,hsq,hQ]

#print axioms tail_norm_from_l1_sub_twice
end OSP.Borsuk
