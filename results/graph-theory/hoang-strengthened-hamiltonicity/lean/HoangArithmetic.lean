import Mathlib.Tactic
namespace OSP.Hoang

def middle (n : ℕ) := (n-1)/2

/-- Hoàng–Shan–Tanyel present-day strengthened degree condition on sorted one-based degrees. -/
def Failure (n t : ℕ) (d : ℕ → ℕ) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ middle n ∧ d i ≤ i ∧ d (n-i+t) < n-i

def Strong (n t : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i, Failure n t d i  →  ∀ j, i < j  →  j ≤ middle n  →  n ≤ d j+d (n-j+t)

def Sorted (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i  →  i ≤ j  →  j ≤ n  →  d i ≤ d j

def Barrier (n q α : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j  →  j ≤ n  →  α ≤ d j+q ∨ j+1 ≤ d j+q

def Prefix (q α : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j  →  j < α  →  j+1 ≤ d j+q

theorem middle_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ middle n ∧ 2*middle n < n ∧ n ≤ 2*middle n+2 ∧ middle n < n-1 := by
  unfold middle
  omega

theorem strong_mono {n t : ℕ} {d e : ℕ → ℕ}
    (h : Strong n t d) (hm : ∀ i, 1 ≤ i  →  i ≤ n  →  d i ≤ e i)
    (hmin : ∀ i, 1 ≤ i  →  i ≤ middle n  →  e i ≤ i  →  t ≤ i) (hn : 3 ≤ n) :
    Strong n t e := by
  have p := middle_bounds hn
  intro i hi j hij hj
  have ht := hmin i hi.1 hi.2.1 hi.2.2.1
  have hj' : 1 ≤ j := by omega
  have hpI : 1 ≤ n-i+t ∧ n-i+t ≤ n := by omega
  have hpJ : 1 ≤ n-j+t ∧ n-j+t ≤ n := by omega
  have hfi : Failure n t d i :=
    ⟨hi.1,hi.2.1,(hm i hi.1 (by omega)).trans hi.2.2.1,
      (hm _ hpI.1 hpI.2).trans_lt hi.2.2.2⟩
  exact (h i hfi j hij hj).trans (Nat.add_le_add (hm j hj' (by omega)) (hm _ hpJ.1 hpJ.2))

theorem unique_failure {n t : ℕ} {d : ℕ → ℕ} (h : Strong n t d)
    {i j : ℕ} (hi : Failure n t d i) (hj : Failure n t d j) : i=j := by
  rcases lt_trichotomy i j with H|H|H
  · have ha := h i hi j H hj.2.1
    rcases hj with ⟨_,_,_,_⟩
    omega
  · exact H
  · have ha := h j hj i H hi.2.1
    rcases hi with ⟨_,_,_,_⟩
    omega

theorem prefix_barrier {n q α : ℕ} {d : ℕ → ℕ} (hd : Sorted n d)
    (hα : 1 ≤ α) (ha : α ≤ d α+q) (hp : Prefix q α d) : Barrier n q α d := by
  intro j hj hj'
  by_cases h : j < α
  · exact Or.inr (hp j hj h)
  · exact Or.inl (ha.trans (by have := hd α j hα (by omega) hj'; omega))

theorem late_sum {n t : ℕ} {d : ℕ → ℕ} (h : Strong n t d) (i j : ℕ)
    (hi : Failure n t d i) (hij : i < j) (hj : j ≤ middle n) : n ≤ d j+d (n-j+t) :=
  h i hi j hij hj

end OSP.Hoang
