import EMCParameter
import EMCInitial
import EMCMaximal
import EMCOne

open Finset
namespace OSP.EMC

def edgeBound (r n s : ℕ) := max (clique r s) (cover r n s)

/-- The full Erdős matching bound in its usual admissible range. -/
def FullEMC : Prop :=
  ∀ r s n, 1≤r → 1≤s → r*(s+1)≤n → ∀ F : Family,
    UniformOn n r F → Capped s F → F.card≤edgeBound r n s

/-- Only the two orders straddling the first crossover, and only the
    shifted maximal families admitting an s-matching that avoids vertex 0. -/
def CriticalEMC : Prop :=
  ∀ r s n, 2≤r → 2≤s → r*(s+1)≤n →
    (n=threshold r s-1 ∨ n=threshold r s) → ∀ F : Family,
    UniformOn n r F → Capped s F → Shifted F → Maximal n r s F →
    ONE s F → F.card≤edgeBound r n s

theorem bound_eq_cover {r s n : ℕ} (hr : 0<r) (hs : 1≤s)
    (hn : threshold r s≤n) : edgeBound r n s=cover r n s :=
  max_eq_right (cover_above hr hs hn)

theorem bound_eq_clique {r s n : ℕ} (hr : 0<r) (hs : 1≤s)
    (hn : r*(s+1)≤n) (ht : n<threshold r s) : edgeBound r n s=clique r s :=
  max_eq_left (cover_below hr hs hn ht).le

theorem pair_step (restricted : CriticalEMC) {r s : ℕ} (hr : 1≤r) (hs : 1≤s)
    (ih : ∀ r' s', r'+s'<r+s → 1≤r' → 1≤s' → ∀ n, r'*(s'+1)≤n →
      ∀ F : Family, UniformOn n r' F → Capped s' F → F.card≤edgeBound r' n s') :
    ∀ n, r*(s+1)≤n → ∀ F : Family, UniformOn n r F →
      Capped s F → F.card≤edgeBound r n s := by
  by_cases hR : r=1
  · subst r
    intro n hn F hF hC
    apply (rank_one_bound hF hC).trans
    apply le_max_of_le_right
    simp only [cover,Nat.choose_one_right]
    omega
  have hR2 : 2≤r := by omega
  have hT := threshold_spec (r:=r) (s:=s) (by omega) hs
  have hslo : s ≤ r*(s+1) := by nlinarith
  let T := threshold r s
  have atCritical (n : ℕ) (hn : r*(s+1)≤n) (hboard : n=T-1 ∨ n=T)
      (F : Family) (hF : UniformOn n r F) (hC : Capped s F) :
      F.card≤edgeBound r n s := by
    by_cases hS : s=1
    · subst s
      have hT' : T=2*r := threshold_one (by omega)
      have hn' : n=2*r := by omega
      subst n
      exact (initial_s_one (by omega) hF hC).trans (le_max_of_le_left (by simp [clique,mul_comm 2 r]))
    have hS2 : 2≤s := by omega
    obtain ⟨G,hG,hGc,hGsh,hCard⟩ := shifted_same_card hF hC
    obtain ⟨H,hsub,hH,hHc,hHsh,hHmax⟩ := shifted_maximal_extension hG hGc hGsh
    rw [← hCard]
    apply (card_le_card hsub).trans
    by_cases hOne : ONE s H
    · exact restricted r s n hR2 hS2 hn hboard H hH hHc hHsh hHmax hOne
    · have hgap := matching_gap hR2 hS2
      have hnT : threshold r (s-1) ≤ n-1 := by dsimp [T] at hboard; omega
      have hnmin : r*((s-1)+1)≤n-1 :=
        ((threshold_spec (by omega : 0<r) (by omega : 1≤s-1)).1).trans hnT
      have hN : n-1+1=n := by
        have hm : 0 < r*(s+1) := by positivity
        omega
      have hUn : UniformOn ((n-1)+1) r H := by simpa only [hN] using hH
      obtain ⟨D,hD,hDc,hDcard⟩ := nonONE_card_split (n:=n-1) (r:=r) (s:=s)
        (by omega) hUn hOne
      have hDb := ih r (s-1) (by omega) hr (by omega) (n-1) hnmin D hD hDc
      rw [bound_eq_cover (by omega) (by omega) hnT] at hDb
      apply le_max_of_le_right
      rw [cover_prev_matching (by omega) hs (by
        have hlt : s<r*(s+1) := by nlinarith
        omega)]
      omega
  have beyond (n : ℕ) (ht : T≤n) (F : Family) (hF : UniformOn n r F)
      (hC : Capped s F) : F.card≤cover r n s := by
    revert F
    induction n,ht using Nat.le_induction with
    | base =>
      intro F hF hC
      have h := atCritical T hT.1 (Or.inr rfl) F hF hC
      rwa [bound_eq_cover (by omega) hs le_rfl] at h
    | succ n hn step =>
      intro F hF hC
      obtain ⟨G,hG,hGc,hGs,hEq⟩ := shifted_same_card hF hC
      obtain ⟨D,L,hD,hDc,hL,hLc,hCard⟩ := top_card_split (hT.1.trans hn) hG hGs hGc
      have hDb := step D hD hDc
      have hngap : threshold (r-1) s ≤ n := by
        have := rank_gap hR2 hs
        dsimp [T] at hn
        omega
      have hnl : (r-1)*(s+1)≤n :=
        ((threshold_spec (by omega : 0<r-1) hs).1).trans hngap
      have hLb := ih (r-1) s (by omega) (by omega) hs n hnl L hL hLc
      rw [bound_eq_cover (by omega) hs hngap] at hLb
      rw [← hEq,hCard,cover_succ (by omega) (hslo.trans (hT.1.trans hn))]
      omega
  intro n hn F hF hC
  by_cases htop : T≤n
  · exact (beyond n htop F hF hC).trans (le_max_right _ _)
  · have hP : n≤T-1 := by omega
    have h := atCritical (T-1) (hn.trans hP) (Or.inl rfl) F (uniform_pad hP hF) hC
    have hlt : T-1 < threshold r s := by
      dsimp [T] at *
      omega
    rw [bound_eq_clique (by omega) hs (hn.trans hP) hlt] at h
    exact h.trans (le_max_left _ _)

theorem emc_two_order_reduction : FullEMC ↔ CriticalEMC := by
  constructor
  · intro h r s n hr hs hn _ F hU hC _ _ _
    exact h r s n (by omega) (by omega) hn F hU hC
  · intro h r s
    suffices H : ∀ m r s, r+s=m → 1≤r → 1≤s → ∀ n, r*(s+1)≤n →
        ∀ F : Family, UniformOn n r F → Capped s F → F.card≤edgeBound r n s by
      intro n hr hs
      exact H (r+s) r s rfl hr hs n
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro r s hms hr hs
      apply pair_step h hr hs
      intro r' s' hm
      exact ih (r'+s') (by omega) r' s' rfl

#print axioms emc_two_order_reduction
end OSP.EMC
