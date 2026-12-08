import EMCGap
import EMCBinomial

open Finset
namespace OSP.EMC

private lemma choose_two_z (n : ℕ) (h : 1≤n) :
    2*(n.choose 2 : ℤ)=(n:ℤ)*((n:ℤ)-1) := by
  have d := Nat.choose_succ_right_eq n 1
  simp only [one_add_one_eq_two,Nat.choose_one_right] at d
  zify [h] at d
  linarith

lemma positive_gap_small {r s n : ℕ} (hr : 2≤r) (hr' : r≤3) (hs : 2≤s)
    (hn : s+1≤n) (hu : n≤r*s+s-1) :
    penalty r n s < ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) := by
  apply lt_of_le_of_lt (penalty_mono hr hn hu)
  rcases (show r=2 ∨ r=3 from by omega) with rfl|rfl
  · norm_num [penalty,sum_range_succ,Nat.choose_one_right]
    have e1 : 2*s+s-1-1=2*s+s-2 := by omega
    have e2 : 2*s+s-1-2=2*s+s-3 := by omega
    have e3 : 2*s+s-1-s-1=2*s-2 := by omega
    rw [e1,e2,e3]
    zify [show 2≤2*s+s by omega,show 3≤2*s+s by omega,show 2≤2*s by omega,show 1≤2*s by omega]
    omega
  · norm_num [penalty,sum_range_succ]
    have e1 : 3*s+s-1-1=4*s-2 := by omega
    have e2 : 3*s+s-1-2=4*s-3 := by omega
    have e3 : 3*s+s-1-s-1=3*s-2 := by omega
    rw [e1,e2,e3]
    have h1 := choose_two_z (4*s-2) (by omega)
    have h2 := choose_two_z (4*s-3) (by omega)
    have h3 := choose_two_z (3*s-2) (by omega)
    have h4 := choose_two_z (3*s-1) (by omega)
    have h5 := choose_two_z (3*s-1+1) (by omega)
    have h6 := choose_two_z (3*s-1+2) (by omega)
    push_cast [Nat.cast_sub (show 2≤4*s by omega),Nat.cast_sub (show 3≤4*s by omega),
      Nat.cast_sub (show 2≤3*s by omega),Nat.cast_sub (show 1≤3*s by omega)] at h1 h2 h3 h4 h5 h6
    have hS : (2:ℤ) ≤ s := by exact_mod_cast hs
    nlinarith [sq_nonneg (s:ℤ)]

lemma positive_gap_big {r s n : ℕ} (hr : 4≤r) (hs : 2≤s)
    (hu : n≤r*s+s-1) :
    penalty r n s < ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) := by
  have h1 := Nat.choose_le_choose (r-1) (show n-1≤r*s+s-2 by omega)
  have h2 := Nat.choose_le_choose (r-1) (show n-2≤r*s+s-2 by omega)
  have h3 := twice_neighbor_choose hr hs
  have h4 : (r:ℤ)*((r*s-1).choose (r-1):ℤ) ≤
      ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) := by
    have hx : (∑ _i ∈ range r, ((r*s-1).choose (r-1):ℤ)) ≤
        ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.choose_le_choose (r-1) (Nat.le_add_right _ i)
    simpa [sum_const,nsmul_eq_mul] using hx
  unfold penalty
  zify at h1 h2 h3
  omega

theorem matching_gap {r s : ℕ} (hr : 2≤r) (hs : 2≤s) :
    threshold r (s-1)+2 ≤ threshold r s := by
  let n := threshold r (s-1)+1
  have hprev := threshold_spec (r:=r) (s:=s-1) (by omega : 0<r) (by omega : 1≤s-1)
  have hu' := threshold_upper (r:=r) (s:=s-1) (by omega : 0<r) (by omega : 1≤s-1)
  rw [show s-1+1=s by omega] at hprev hu'
  have hu : n≤r*s+s-1 := by dsimp [n]; omega
  have hlow : r*(s+1)≤threshold r s := (threshold_spec (by omega) (by omega)).1
  by_cases hadm : n<r*(s+1)
  · dsimp [n] at hadm
    omega
  have hn : s+1≤n := by nlinarith
  have hprevNeg : advantage r (n-2) (s-1)<0 := by
    by_cases hh : r*s≤n-2
    · have h := cover_below (r:=r) (s:=s-1) (n:=n-2) (by omega) (by omega)
        (by simpa [show s-1+1=s by omega] using hh) (by dsimp [n]; omega)
      unfold advantage
      omega
    · have he : n-2=r*s-1 := by dsimp [n] at *; omega
      unfold advantage clique
      rw [cast_cover,he,show s-1+1=s by omega,
        show r*s-1-(s-1) = r*s-s by omega]
      have hrx : r≤r*s-s := by
        have hm : 2*s≤r*s := Nat.mul_le_mul_right s hr
        have hm' : 2*r≤r*s := by simpa [mul_comm 2 r] using Nat.mul_le_mul_left r hs
        omega
      have hh := Nat.choose_pos hrx
      omega
  have hD := adjacent_diff (r:=r) (n:=n) (s:=s) (by omega) hs hn
  have hP : penalty r n s < ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) := by
    by_cases h : 4≤r
    · exact positive_gap_big h hs hu
    · exact positive_gap_small hr (by omega) hs hn hu
  unfold penalty at hP
  have hnegative : advantage r n s < 0 := by linarith
  by_contra! hh
  have hcov := cover_above (r:=r) (s:=s) (n:=n) (by omega) (by omega) (by dsimp [n]; omega)
  unfold advantage at hnegative
  omega

theorem cover_prev_matching {r n s : ℕ} (hr : 0<r) (hs : 1≤s) (hn : s<n) :
    cover r n s = cover r (n-1) (s-1) + (n-1).choose (r-1) := by
  have h := choose_at_succ hr (n-1)
  rw [show n-1+1=n by omega] at h
  have hh := Nat.choose_le_choose r (show n-1-(s-1)≤n-1 by omega)
  unfold cover
  rw [show n-1-(s-1)=n-s by omega] at *
  omega

theorem threshold_one {r : ℕ} (hr : 0<r) : threshold r 1 = 2*r := by
  have h1 := (threshold_spec (r:=r) hr (by omega : 1≤1)).1
  have h2 := threshold_upper (r:=r) hr (by omega : 1≤1)
  norm_num at h1 h2
  omega

#print axioms matching_gap
end OSP.EMC
