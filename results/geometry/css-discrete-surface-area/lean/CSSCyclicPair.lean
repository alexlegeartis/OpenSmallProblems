import CSSCyclic
namespace OSP.CSS
open scoped BigOperators
open Finset

theorem sum_jump (a : ℝ) (A : ℕ) (hA : 0<A) :
    (∑ k∈range A, jump a A k)=((A:ℝ)+1)/2-a := by
  have ha : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
  have H := Finset.sum_range_id_mul_two A
  have H' : (∑ i∈range A,(i:ℝ))*2=(A:ℝ)*((A:ℝ)-1) := by
    have E : (↑(∑ i∈range A,i):ℝ)*2=(A:ℝ)*(↑(A-1):ℝ) := by exact_mod_cast H
    push_cast [show 1≤A by omega] at E
    simpa [Nat.cast_sub (by omega : 1≤A)] using E
  unfold jump
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply (div_eq_iff ha).mpr
  nlinarith

theorem cross_affine (a b : ℝ) (A B : ℕ) (hA : 0<A) (hB : 0<B) :
    (∑ k∈range A, (b+(B:ℝ)*jump a A k)) +
      (∑ l∈range B, (a+(A:ℝ)*jump b B l)) =
      (A:ℝ)*B + ((A:ℝ)+B)/2 := by
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    sum_jump a A hA, sum_jump b B hB]
  ring

theorem cross_fract_sum_normalized (a b : ℝ) (A B : ℕ) (ha : 0≤a) (ha' : a<1)
    (hb : 0≤b) (hb' : b<1) (hA : 0<A) (hB : 0<B) :
    (∑ k∈range A, Int.fract (b+(B:ℝ)*jump a A k)) +
      (∑ l∈range B, Int.fract (a+(A:ℝ)*jump b B l)) ≤ ((A:ℝ)+B)/2 := by
  have h := cross_floor_sum a b A B ha ha' hb hb' hA hB
  have h' : (A:ℝ)*B ≤
      (∑ k∈range A, (⌊b+(B:ℝ)*jump a A k⌋:ℝ)) +
      (∑ l∈range B, (⌊a+(A:ℝ)*jump b B l⌋:ℝ)) := by exact_mod_cast h
  have H := cross_affine a b A B hA hB
  simp only [Int.fract,Finset.sum_sub_distrib]
  linarith

#print axioms cross_fract_sum_normalized
end OSP.CSS
