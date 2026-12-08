import GreenLevels
namespace OSP.Green69
open Finset
open scoped BigOperators

noncomputable def blockedPairs (V : Finset ℕ) (blocked : ℕ → ℕ → Prop) : Finset (ℕ×ℕ) := by
  classical
  exact (V ×ˢ V).filter fun p => p.1<p.2 ∧ blocked p.1 p.2

@[simp] theorem mem_blockedPairs (V : Finset ℕ) (blocked : ℕ → ℕ → Prop) (p : ℕ×ℕ) :
    p ∈ blockedPairs V blocked ↔ p.1∈V ∧ p.2∈V ∧ p.1<p.2 ∧ blocked p.1 p.2 := by
  classical
  simp [blockedPairs,and_assoc]

def NoVisibleClique (V : Finset ℕ) (blocked : ℕ → ℕ → Prop) (q : ℕ) : Prop :=
  ∀ C : Finset ℕ, C⊆V → C.card=q+1 → ∃ p∈blockedPairs C blocked, True

/-- Turán's edge bound, in the unordered non-edge count form. -/
def TuranNonedges : Prop :=
  ∀ V blocked q, 0<q → NoVisibleClique V blocked q →
    (V.card : ℝ)^2/(2*(q:ℝ))-(V.card:ℝ)/2 ≤ ((blockedPairs V blocked).card:ℝ)

theorem power_level_charge (hT : TuranNonedges) (h a q : ℕ) (hq : 0<q)
    (ha : 2*q≤2^a) (B : ℝ) (blocked : ℕ → ℕ → Prop)
    (hNo : NoVisibleClique (range (2^h)) blocked q)
    (hB : (∑ p ∈ blockedPairs (range (2^h)) blocked, (1:ℝ)/(p.2-p.1:ℕ)) ≤ B) :
    ((h+1-a : ℕ):ℝ)*2^h/(8*(q:ℝ)) ≤ B := by
  classical
  let V := range (2^h)
  let s := blockedPairs V blocked
  let qualify (j : ℕ) (p : ℕ×ℕ) : Prop := p.1/(2^j)=p.2/(2^j)
  have hl (j : ℕ) (hj : j∈Icc a h) :
      (2:ℝ)^h/(4*(q:ℝ)) ≤
        ∑ p ∈ s, if qualify j p then (1/2:ℝ)^j else 0 := by
    have hjs := mem_Icc.mp hj
    let L : ℕ := 2^j
    let k : ℕ := 2^(h-j)
    have hL : 0<L := by dsimp [L]; positivity
    have hk : k*L=2^h := by
      dsimp [k,L]
      rw [← pow_add,Nat.sub_add_cancel hjs.2]
    have hkr : (k:ℝ)*(2:ℝ)^j=(2:ℝ)^h := by exact_mod_cast hk
    rw [← hkr]
    apply dyadic_level_lower s j k q hq
    · intro p hp
      have hh := (mem_blockedPairs _ _ _).mp hp
      rw [hk]
      exact ⟨mem_range.mp hh.1,mem_range.mp hh.2.1⟩
    · intro r hr
      let U := Ico (r*L) ((r+1)*L)
      have hU : U⊆V := by
        intro x hx
        have hxl := (mem_Ico.mp hx).2
        have hrl : (r+1)*L ≤ k*L := Nat.mul_le_mul_right _ (by omega)
        exact mem_range.mpr (hk ▸ hxl.trans_le hrl)
      have hcard : U.card=L := by
        simp [U,Nat.card_Ico,Nat.succ_mul]
      have hno : NoVisibleClique U blocked q :=
        fun C hc hcc => hNo C (hc.trans hU) hcc
      have ht := hT U blocked q hq hno
      rw [hcard] at ht
      have hquarter := turan_quarter hq (ha.trans (Nat.pow_le_pow_right (by decide) hjs.1)) ht
      have he : blockedPairs U blocked =
          s.filter (fun p => p.1/(2^j)=r ∧ p.2/(2^j)=r) := by
        ext p
        rw [mem_blockedPairs,mem_filter,mem_blockedPairs]
        have lift {x : ℕ} (H : x/L=r) : x∈U := by
          have HH := (Nat.div_eq_iff hL).mp H
          exact mem_Ico.mpr ⟨HH.1,by simpa [Nat.succ_mul] using (show x<r*L+L by omega)⟩
        constructor
        · rintro ⟨hp,hq',hr',hbl⟩
          refine ⟨⟨hU hp,hU hq',hr',hbl⟩,?_⟩
          exact ⟨Nat.div_eq_of_lt_le (mem_Ico.mp hp).1 (mem_Ico.mp hp).2,
            Nat.div_eq_of_lt_le (mem_Ico.mp hq').1 (mem_Ico.mp hq').2⟩
        · rintro ⟨⟨_,_,hi,hb⟩,hp,hq'⟩
          exact ⟨lift hp,lift hq',hi,hb⟩
      rw [← he]
      simpa only [L,Nat.cast_pow,Nat.cast_ofNat] using hquarter
  have H := dyadic_double_count s (Icc a h) qualify
    (fun p hp => ((mem_blockedPairs _ _ _).1 hp).2.2.1)
    (fun j _ p _ hp => same_block_gap (L:=2^j) (by positivity) hp)
    B ((2:ℝ)^h/(4*(q:ℝ))) hB hl
  rw [Nat.card_Icc] at H
  have he : ((h+1-a : ℕ):ℝ)*2^h/(8*(q:ℝ)) =
    (((h+1-a : ℕ):ℝ)*(2^h/(4*(q:ℝ))))/2 := by ring
  rw [he]
  linarith

/-- The finite dyadic visible-clique obstruction on a strictly convex arc,
with visibility tested against the original ambient set of blockers. -/
theorem convex_arc_obstruction (hT : TuranNonedges) (h a q : ℕ) (hq : 0<q)
    (ha : 2*q≤2^a)
    (f : ℝ → ℝ) (I : Set ℝ)
    (hinterval : ∀ x ∈ I, ∀ z ∈ I, ∀ u, x<u → u<z → u∈I)
    (hconv : ChordConvex f I)
    (hstrict : ∀ x ∈ I, ∀ z ∈ I, ∀ u ∈ I, x<u → u<z →
      (z-x)*f u < (z-u)*f x+(u-x)*f z)
    (x : ℕ → ℝ) (hx : StrictMono x) (hxi : ∀ i<2^h, x i∈I)
    (B : Finset (ℝ × ℝ))
    (hNo : NoVisibleClique (range (2^h))
      (fun i j => ∃ b∈B, OnOpenChord f b.1 b.2 (x i) (x j)) q) :
    ((h+1-a : ℕ):ℝ)*2^h/(8*(q:ℝ)) ≤ (B.card:ℝ) := by
  let blocked (i j : ℕ) : Prop := ∃ b∈B, OnOpenChord f b.1 b.2 (x i) (x j)
  let pairs := blockedPairs (range (2^h)) blocked
  apply power_level_charge hT h a q hq ha _ blocked hNo
  change (∑ p ∈ pairs, (1:ℝ)/(p.2-p.1:ℕ)) ≤ _
  exact ambient_blocker_harmonic_bound f I hinterval hconv hstrict x hx pairs
    (fun p hp => let H := (mem_blockedPairs _ _ _).mp hp
                 ⟨hxi p.1 (mem_range.mp H.1),hxi p.2 (mem_range.mp H.2.1)⟩) B
    (fun p hp => ((mem_blockedPairs _ _ _).mp hp).2.2.2)

theorem visible_clique_if_few_blockers (hT : TuranNonedges) (h a q : ℕ)
    (hq : 0<q) (ha : 2*q≤2^a)
    (f : ℝ → ℝ) (I : Set ℝ)
    (hinterval : ∀ x ∈ I, ∀ z ∈ I, ∀ u, x<u → u<z → u∈I)
    (hconv : ChordConvex f I)
    (hstrict : ∀ x ∈ I, ∀ z ∈ I, ∀ u ∈ I, x<u → u<z →
      (z-x)*f u < (z-u)*f x+(u-x)*f z)
    (x : ℕ → ℝ) (hx : StrictMono x) (hxi : ∀ i<2^h, x i∈I)
    (B : Finset (ℝ × ℝ)) (C : ℝ)
    (hmass : (B.card:ℝ) ≤ C*2^h)
    (hh : 8*(q:ℝ)*C < ((h+1-a : ℕ):ℝ)) :
    ∃ T : Finset ℕ, T⊆range (2^h) ∧ T.card=q+1 ∧
      ∀ i∈T, ∀ j∈T, i<j → ¬ ∃ b∈B, OnOpenChord f b.1 b.2 (x i) (x j) := by
  classical
  by_contra hn
  let blocked (i j : ℕ) : Prop := ∃ b∈B, OnOpenChord f b.1 b.2 (x i) (x j)
  have hNo : NoVisibleClique (range (2^h)) blocked q := by
    intro T hSub hC
    by_contra! hAbsent
    apply hn
    refine ⟨T,hSub,hC,fun i hi j hj hij hb => ?_⟩
    exact hAbsent (i,j) ((mem_blockedPairs _ _ _).mpr ⟨hi,hj,hij,hb⟩)
  have hBound := convex_arc_obstruction hT h a q hq ha f I hinterval hconv hstrict x hx hxi B hNo
  have hp : (0:ℝ)<(2:ℝ)^h := by positivity
  have hqR : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq
  have hratio : C < ((h+1-a : ℕ):ℝ)/(8*(q:ℝ)) := by
    apply (lt_div_iff₀ (by positivity)).2
    simpa [mul_comm] using hh
  have hContr := mul_lt_mul_of_pos_right hratio hp
  rw [div_mul_eq_mul_div] at hContr
  exact (not_lt_of_ge (hBound.trans hmass)) hContr

#print axioms visible_clique_if_few_blockers
#print axioms convex_arc_obstruction
#print axioms power_level_charge
end OSP.Green69
