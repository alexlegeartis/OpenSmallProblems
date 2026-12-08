import EMCThreshold

open Finset

namespace OSP.EMC

def advantage (r n s : ℕ) : ℤ := cover r n s - (clique r s : ℤ)

lemma cast_cover (r n s : ℕ) :
    (cover r n s : ℤ) = (n.choose r : ℤ) - ((n-s).choose r : ℤ) := by
  simp only [cover]
  exact Int.ofNat_sub (Nat.choose_le_choose r (by omega))

lemma choose_at_succ {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (n+1).choose r = n.choose (r-1) + n.choose r := by
  simpa only [show r-1+1=r by omega] using Nat.choose_succ_succ' n (r-1)

lemma choose_telescope {r : ℕ} (hr : 0 < r) (a l : ℕ) :
    ((a+l).choose r : ℤ) =
      (a.choose r : ℤ) + ∑ i ∈ range l, ((a+i).choose (r-1) : ℤ) := by
  induction l with
  | zero => simp
  | succ l hi =>
    rw [sum_range_succ, show a+l.succ=(a+l)+1 by omega, choose_at_succ hr]
    push_cast
    linarith

lemma adjacent_diff {r n s : ℕ} (hr : 0 < r) (hs : 2 ≤ s) (hn : s+1 ≤ n) :
    advantage r (n-2) (s-1) - advantage r n s =
    (∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ)) -
      ((n-1).choose (r-1) : ℤ) - ((n-2).choose (r-1) : ℤ) +
      ((n-s-1).choose (r-1) : ℤ) := by
  have hd : r*s-1+r=r*(s+1)-1 := by
    have := Nat.mul_pos hr (by omega : 0<s)
    rw [Nat.mul_add,mul_one]
    omega
  have hcl : (clique r s : ℤ) - clique r (s-1) =
      ∑ i ∈ range r, ((r*s-1+i).choose (r-1) : ℤ) := by
    unfold clique
    rw [show s-1+1=s by omega]
    have h := choose_telescope hr (r*s-1) r
    rw [hd] at h
    linarith
  unfold advantage
  rw [cast_cover,cast_cover,show n-2-(s-1)=n-s-1 by omega]
  have h1 := choose_at_succ hr (n-1)
  have h2 := choose_at_succ hr (n-2)
  have h3 := choose_at_succ hr (n-s-1)
  rw [show n-1+1=n by omega] at h1
  rw [show n-2+1=n-1 by omega] at h2
  rw [show n-s-1+1=n-s by omega] at h3
  zify at h1 h2 h3
  linarith

def penalty (r n s : ℕ) : ℤ :=
  ((n-1).choose (r-1) : ℤ) + ((n-2).choose (r-1) : ℤ) -
    ((n-s-1).choose (r-1) : ℤ)

lemma penalty_mono {r n m s : ℕ} (hr : 2 ≤ r) (hs : s+1 ≤ n) (hnm : n ≤ m) :
    penalty r n s ≤ penalty r m s := by
  have h (x : ℕ) (hx : s+1≤x) :
      penalty r x s = ((x-2).choose (r-1) : ℤ) + (cover (r-1) (x-1) s : ℤ) := by
    unfold penalty
    rw [cast_cover,show x-1-s=x-s-1 by omega]
    ring
  rw [h n hs,h m (hs.trans hnm)]
  have h1 := Nat.choose_le_choose (r-1) (show n-2 ≤ m-2 by omega)
  have h2 := cover_mono (r:=r-1) (s:=s) (n:=n-1) (m:=m-1) (by omega) (by omega) (by omega)
  omega

#print axioms adjacent_diff
end OSP.EMC
