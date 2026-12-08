import HoangArithmetic
namespace OSP.Hoang

/-- Sequence argument. Auxiliary cardinal bounds are derived from the finite graph
in separate modules, before this lemma is used. -/
theorem sequence_contradiction {n q : ℕ} {d high : ℕ → ℕ} {U : ℕ}
    (hn : 3 ≤ n) (hq : q=1 ∨ q=2) (hpar : q=2 ∨ Odd n)
    (hs : Sorted n d) (hstrong : Strong n (q+1) d)
    (hfailure : ∃ h, Failure n (q+1) d h)
    (hmin : 2*(q+1) ≤ d 1)
    (hcap : ∀ k, 1 ≤ k  →  k ≤ middle n  →  d k=k  →  U+2 ≤ k)
    (huniv : ∀ α ≤ middle n, Barrier n q α d  →  high α ≤ U)
    (hhigh : Monotone high)
    (hprotect : ∀ i h, Failure n (q+1) d h  →  1 ≤ i  →  i < h  →  d i ≤ i  →  i ≤ high i+q)
    (hlate : ∀ i h, Failure n (q+1) d h  →  h < i  →  i ≤ middle n  → 
      i ≤ d i+q ∧ i ≤ high i+q)
    (hspecial : ∀ h, Failure n (q+1) d h  →  h < middle n  →  h ≤ d (h-1)  →  h+1 ≤ high h+q)
    (hmid : Prefix q (middle n) d  →  d (middle n)=middle n  →  n ≤ 2*middle n+q  →  False)
    (hUmin : U ≤ d 1)
    (hBauer : q=2  →  4*(d 1+1) ≤ n) : False := by
  let p := middle n
  obtain ⟨hp0,hpn,hpn',hpN⟩ := middle_bounds hn
  have hpnq : n ≤ 2*p+q := by
    rcases hpar with H|⟨k,H⟩
    · omega
    · unfold p middle
      omega
  obtain ⟨h,hh⟩ := hfailure
  have hhFull := hh
  obtain ⟨hh1,hhp,hhlo,hpart⟩ := hh
  have hex : ∃ k, 1 ≤ k ∧ k ≤ p ∧ d k ≤ k := ⟨h,hh1,hhp,hhlo⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk.1
  have hkp : k ≤ p := hk.2.1
  have hkl : d k ≤ k := hk.2.2
  have hkh : k ≤ h := Nat.find_min' hex ⟨hh1,hhp,hhlo⟩
  have hkmin : 2*(q+1) ≤ k := hmin.trans ((hs 1 k (by decide) hk1 (by omega)).trans hkl)
  have before (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) : j < d j := by
    by_contra! H
    exact (not_le_of_gt hjk) (Nat.find_min' hex ⟨hj,by omega,H⟩)
  have hdk : d k=k := by
    have H := before (k-1) (by omega) (by omega)
    have H₂ := hs (k-1) k (by omega) (by omega) (by omega)
    omega
  have hUb : U+2 ≤ k := hcap k hk1 hkp hdk
  have start (j : ℕ) (hj : 1 ≤ j) (hjk : j < k+q) : j+1 ≤ d j+q := by
    by_cases H : j < k
    · have := before j hj H; omega
    · have := hs k j hk1 (by omega) (by omega)
      omega
  have noLow : ∀ j, k+q ≤ j  →  j < h  →  j < d j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hstart hjh
      by_contra! hlow
      have hpref : Prefix q j d := by
        intro i hi hij
        by_cases H : i < k+q
        · exact start i hi H
        · have H₂ := ih i hij (by omega) (by omega); omega
      have hb : j ≤ d j+q := by
        by_cases H : j=k+q
        · have := hs k j hk1 (by omega) (by omega); omega
        · have hprev := ih (j-1) (by omega) (by omega) (by omega)
          have := hs (j-1) j (by omega) (by omega) (by omega)
          omega
      have hu := huniv j (by omega) (prefix_barrier hs (by omega) hb hpref)
      have hv := hprotect j h hhFull (by omega) hjh hlow
      omega
  have hprefixH : Prefix q h d := by
    intro j hj hjh
    by_cases H : j < k+q
    · exact start j hj H
    · have := noLow j (by omega) hjh; omega
  have hEq : h=p := by
    by_contra! hnot
    have hlt : h < p := by omega
    have hsmall : h < k+q := by
      by_contra! hbig
      have hb : h ≤ d h+q := by
        by_cases H : h=k+q
        · have := hs k h hk1 (by omega) (by omega); omega
        · have H₂ := noLow (h-1) (by omega) (by omega)
          have := hs (h-1) h (by omega) (by omega) (by omega)
          omega
      have hu := huniv h hhp (prefix_barrier hs hh1 hb hprefixH)
      by_cases H : d (h-1) ≤ h-1
      · have hp' := hprotect (h-1) h hhFull (by omega) (by omega) H
        have hh' := hhigh (show h-1 ≤ h by omega)
        omega
      · have hs' := hspecial h hhFull hlt (by omega)
        omega
    have highAll : ∀ j, 1 ≤ j  →  j ≤ p  →  j+1 ≤ d j+q := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj hjp
        by_cases H : j ≤ h
        · exact start j hj (by omega)
        · obtain ⟨hle,hUp⟩ := hlate j h hhFull (by omega) hjp
          by_contra! hbad
          have hpref : Prefix q j d := fun i hi hij => ih i hij hi (by omega)
          have hu := huniv j hjp (prefix_barrier hs hj hle hpref)
          omega
    have hpVal := highAll p hp0 le_rfl
    have hu := huniv p le_rfl (prefix_barrier hs hp0 (by omega)
      (fun j hj hjp => highAll j hj hjp.le))
    have hv := (hlate p h hhFull hlt le_rfl).2
    omega
  have hprefix : Prefix q p d := hEq ▸ hprefixH
  have hlowp : d p ≤ p := hEq ▸ hhlo
  have hklt : k < p := by
    by_contra! hnot
    have hkEq : k=p := by omega
    have hD : d p=p := by rw [← hkEq,hdk]
    exact hmid hprefix hD hpnq
  have hpk : p ≤ k+q := by
    by_contra! ht
    have H := noLow (p-1) (by omega) (by omega)
    have H₂ := hs (p-1) p (by omega) (by omega) (by omega)
    have hD : d p=p := by omega
    exact hmid hprefix hD hpnq
  have hbarK : Barrier n q k d := prefix_barrier hs hk1 (by omega) (fun j hj hjk => by
    have := before j hj hjk; omega)
  have hu := huniv k hkp hbarK
  have H := hprotect k h hhFull hk1 (by omega) hkl
  rcases hq with hq|hq
  · omega
  · have hb := hBauer hq
    omega

#print axioms sequence_contradiction
end OSP.Hoang
