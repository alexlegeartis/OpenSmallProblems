import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open Finset
namespace OSP.EMC

def clique (r s : ℕ) : ℕ := (r*(s+1)-1).choose r
def cover (r n s : ℕ) : ℕ := n.choose r - (n-s).choose r

theorem choose_central_step {r : ℕ} (hr : 0 < r) :
    (2*r).choose r = 2 * (2*r-1).choose r := by
  have hp := Nat.choose_succ_succ (2*r-1) (r-1)
  rw [show (2*r-1).succ=2*r by omega,show (r-1).succ=r by omega] at hp
  have hs := Nat.choose_symm (n:=2*r-1) (k:=r) (by omega)
  rw [show 2*r-1-r=r-1 by omega] at hs
  rw [hp, hs]
  omega

theorem twice_choose_bound {r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) :
    2 * (r*(s+1)-1).choose r ≤ (r*(s+1)+s-1).choose r := by
  let a := r*(s+1)-1
  let b := r*(s+1)+s-1
  have hm : 0 < r*s := Nat.mul_pos hr (by omega)
  have hfa : r ≤ a := by dsimp [a]; rw [Nat.mul_add,mul_one]; omega
  have hfb : r ≤ b := by dsimp [b]; rw [Nat.mul_add,mul_one]; omega
  have ha : a+1=r*(s+1) := by dsimp [a]; omega
  have hb : b=a+s := by dsimp [b,a]; omega
  have hfactor (i : ℕ) (hi : i ∈ range r) : (a-i)*(2*r-i) ≤ (b-i)*(2*r-1-i) := by
    have h : i < r := mem_range.mp hi
    have hi1 : i ≤ a := by omega
    have hi2 : i ≤ b := by omega
    have hi3 : i ≤ 2*r := by omega
    have hi4 : i ≤ 2*r-1 := by omega
    have hzero : 1 ≤ 2*r := by omega
    zify [hi1,hi2,hi3,hi4,hzero] at ⊢
    have hR : (1:ℤ) ≤ s := by exact_mod_cast hs
    have hInd : (0:ℤ) ≤ (r:ℤ)-1-i := by omega
    have eA : (a:ℤ)+1=(r:ℤ)*(s+1) := by exact_mod_cast ha
    have eB : (b:ℤ)=(a:ℤ)+s := by exact_mod_cast hb
    nlinarith [mul_nonneg (show 0 ≤ (s:ℤ)-1 by linarith) hInd]
  have hh := Finset.prod_le_prod' (s:=range r) (fun i hi => hfactor i hi)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,choose_central_step hr] at hh
  have hp : 0 < r.factorial * r.factorial * (2*r-1).choose r := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.choose_pos (by omega))
  change 2 * a.choose r ≤ b.choose r
  by_contra! hbad
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hbad hp))
  convert hh using 1 <;> ring

theorem upper_has_crossed {r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) :
    clique r s ≤ cover r (r*(s+1)+s-1) s := by
  unfold clique cover
  have h : r*(s+1)+s-1-s=r*(s+1)-1 := by omega
  rw [h]
  have hb := twice_choose_bound hr hs
  omega

theorem cover_succ {r s n : ℕ} (hr : 0 < r) (hs : s ≤ n) :
    cover r (n+1) s = cover r n s + cover (r-1) n s := by
  have hpas (m : ℕ) : (m+1).choose r = m.choose (r-1) + m.choose r := by
    have h := Nat.choose_succ_succ' m (r-1)
    rwa [show r-1+1=r by omega] at h
  have hn : n+1-s=(n-s)+1 := by omega
  simp only [cover,hn,hpas]
  have h₁ := Nat.choose_le_choose r (show n-s≤n by omega)
  have h₂ := Nat.choose_le_choose (r-1) (show n-s≤n by omega)
  omega

theorem cover_mono {r s n m : ℕ} (hr : 0 < r) (hs : s ≤ n) (hnm : n ≤ m) :
    cover r n s ≤ cover r m s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [cover_succ hr (hs.trans hm)]
    omega

theorem cross_nonempty {r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) :
    ∃ n, r*(s+1) ≤ n ∧ clique r s ≤ cover r n s :=
  ⟨r*(s+1)+s-1,by omega,upper_has_crossed hr hs⟩

noncomputable def threshold (r s : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, r*(s+1) ≤ n ∧ clique r s ≤ cover r n s then Nat.find h else r*(s+1)

theorem threshold_min {r s n : ℕ} (hr : 0 < r) (hs : 1 ≤ s)
    (hn : r*(s+1) ≤ n) (h : clique r s ≤ cover r n s) : threshold r s ≤ n := by
  unfold threshold
  rw [dif_pos (cross_nonempty hr hs)]
  exact Nat.find_min' _ ⟨hn,h⟩

theorem threshold_spec {r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) :
    r*(s+1) ≤ threshold r s ∧ clique r s ≤ cover r (threshold r s) s := by
  classical
  unfold threshold
  rw [dif_pos (cross_nonempty hr hs)]
  exact Nat.find_spec (cross_nonempty hr hs)

theorem threshold_upper {r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) :
    threshold r s ≤ r*(s+1)+s-1 :=
  threshold_min hr hs (by omega) (upper_has_crossed hr hs)

theorem rank_gap {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    threshold (r-1) s + 2 ≤ threshold r s := by
  have h₁ := threshold_upper (r:=r-1) (by omega) hs
  have h₂ := (threshold_spec (r:=r) (by omega) hs).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  simp only [Nat.succ_sub_one,Nat.succ_mul] at h₁ h₂ ⊢
  omega

theorem cover_above {r s n : ℕ} (hr : 0 < r) (hs : 1 ≤ s)
    (hn : threshold r s ≤ n) : clique r s ≤ cover r n s := by
  have h := threshold_spec hr hs
  exact h.2.trans (cover_mono hr (by nlinarith [h.1]) hn)

theorem cover_below {r s n : ℕ} (hr : 0 < r) (hs : 1 ≤ s)
    (hn₁ : r*(s+1) ≤ n) (hn₂ : n < threshold r s) : cover r n s < clique r s := by
  by_contra! h
  exact (not_le_of_gt hn₂) (threshold_min hr hs hn₁ h)

#print axioms rank_gap
end OSP.EMC
