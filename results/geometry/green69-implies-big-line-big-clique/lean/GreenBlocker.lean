import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace OSP.Green69
open Finset
open scoped BigOperators

/-- A graph satisfying the chord inequality, with no regularity needed here. -/
def ChordConvex (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z →
    (z-x)*f y ≤ (z-y)*f x+(y-x)*f z

noncomputable def slope (f : ℝ → ℝ) (u v x : ℝ) : ℝ := (f x-v)/(x-u)

theorem slope_left {f : ℝ → ℝ} {I : Set ℝ} (hf : ChordConvex f I) {u v x y : ℝ}
    (hIx : x∈I) (hIy : y∈I) (hIu : u∈I) (hu : f u < v) (hx : x < y) (hy : y < u) :
    slope f u v x < slope f u v y := by
  have H := hf x hIx y hIy u hIu hx hy
  have Hp : 0 < (y-x)*(v-f u) := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hu)
  have hpx : 0 < (u-x) := sub_pos.mpr (hx.trans hy)
  have hpy : 0 < (u-y) := sub_pos.mpr hy
  unfold slope
  rw [show (f x-v)/(x-u)=(v-f x)/(u-x) by
        rw [show f x-v=-(v-f x) by ring, show x-u=-(u-x) by ring, neg_div_neg_eq],
      show (f y-v)/(y-u)=(v-f y)/(u-y) by
        rw [show f y-v=-(v-f y) by ring, show y-u=-(u-y) by ring, neg_div_neg_eq]]
  apply (div_lt_div_iff₀ hpx hpy).2
  nlinarith only [H,Hp]

theorem slope_right {f : ℝ → ℝ} {I : Set ℝ} (hf : ChordConvex f I) {u v x y : ℝ}
    (hIx : x∈I) (hIy : y∈I) (hIu : u∈I) (hu : f u < v) (hx : u < x) (hy : x < y) :
    slope f u v x < slope f u v y := by
  have H := hf u hIu x hIx y hIy hx hy
  have Hp : 0 < (y-x)*(v-f u) := mul_pos (sub_pos.mpr hy) (sub_pos.mpr hu)
  unfold slope
  apply (div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hy))).2
  nlinarith only [H,Hp]

theorem harmonic_matching_bound (s : Finset (ℕ × ℕ)) (a : ℕ)
    (hcut : ∀ p ∈ s, p.1 ≤ a ∧ a < p.2)
    (hleft : Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)))
    (hright : Set.InjOn Prod.snd (↑s : Set (ℕ × ℕ)))
    (horder : ∀ p ∈ s, ∀ q ∈ s, p.1 ≤ q.1 → p.2 ≤ q.2) :
    ∑ p ∈ s, (1 : ℝ)/(p.2-p.1 : ℕ) ≤ 1 := by
  classical
  by_cases hs : s.Nonempty
  · have hsize (p : ℕ × ℕ) (hp : p∈s) : s.card ≤ p.2-p.1 := by
      let l := s.filter (fun q => q.1 ≤ p.1)
      let r := s.filter (fun q => ¬q.1 ≤ p.1)
      have hl : l.card ≤ p.2-a := by
        have hsub : l.image Prod.snd ⊆ Ioc a p.2 := by
          intro j hj
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
          have hq' := mem_filter.mp hq
          exact mem_Ioc.mpr ⟨(hcut q hq'.1).2,horder q hq'.1 p hp hq'.2⟩
        have hc := card_le_card hsub
        rw [Nat.card_Ioc,card_image_of_injOn] at hc
        · exact hc
        · exact fun _ hx _ hy he => hright (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
      have hr : r.card ≤ a-p.1 := by
        have hsub : r.image Prod.fst ⊆ Ioc p.1 a := by
          intro j hj
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
          have hq' := mem_filter.mp hq
          exact mem_Ioc.mpr ⟨lt_of_not_ge hq'.2,(hcut q hq'.1).1⟩
        have hc := card_le_card hsub
        rw [Nat.card_Ioc,card_image_of_injOn] at hc
        · exact hc
        · exact fun _ hx _ hy he => hleft (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
      have he : l.card + r.card = s.card := card_filter_add_card_filter_not _
      have hca := hcut p hp
      omega
    have hc : (0 : ℝ)<s.card := by exact_mod_cast card_pos.mpr hs
    calc
      _ ≤ ∑ _p ∈ s, (1 : ℝ)/s.card := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le hc (by exact_mod_cast hsize p hp)
      _ = 1 := by simp [nsmul_eq_mul,hc.ne']
  · have h0 := not_nonempty_iff_eq_empty.mp hs
    simp [h0]

/-- Height on the open chord through the abscissae x and y. -/
def OnOpenChord (f : ℝ → ℝ) (u v x y : ℝ) : Prop :=
  x < u ∧ u < y ∧ (y-x)*v = (y-u)*f x+(u-x)*f y

theorem equal_slopes_of_chord {f : ℝ → ℝ} {u v x y : ℝ}
    (h : OnOpenChord f u v x y) : slope f u v x = slope f u v y := by
  unfold slope
  apply (div_eq_div_iff (sub_ne_zero.mpr h.1.ne) (sub_ne_zero.mpr h.2.1.ne')).2
  nlinarith only [h.2.2]

theorem blocker_harmonic_charge (f : ℝ → ℝ) (I : Set ℝ) (u v : ℝ)
    (hu : u∈I) (hconv : ChordConvex f I)
    (hstrict : ∀ x ∈ I, ∀ z ∈ I, x<u → u<z →
      (z-x)*f u < (z-u)*f x+(u-x)*f z)
    (x : ℕ → ℝ) (hx : StrictMono x)
    (s : Finset (ℕ × ℕ)) (hxi : ∀ p ∈ s, x p.1∈I ∧ x p.2∈I)
    (hblock : ∀ p ∈ s, OnOpenChord f u v (x p.1) (x p.2)) :
    ∑ p ∈ s, (1 : ℝ)/(p.2-p.1 : ℕ) ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨p,hp⟩ := hs
  have H := hblock p hp
  have hAbove : f u < v := by
    have H0 := hstrict (x p.1) (hxi p hp).1 (x p.2) (hxi p hp).2 H.1 H.2.1
    rw [← H.2.2] at H0
    exact lt_of_mul_lt_mul_left H0 (sub_nonneg.mpr (H.1.trans H.2.1).le)
  let a := (s.image Prod.fst).max' ((show s.Nonempty from ⟨p,hp⟩).image _)
  have hcut (q : ℕ × ℕ) (hq : q∈s) : q.1≤a ∧ a<q.2 := by
    constructor
    · exact le_max' _ _ (mem_image_of_mem _ hq)
    · have hM : a∈s.image Prod.fst := max'_mem _ _
      obtain ⟨e,he,heq⟩ := mem_image.mp hM
      have hh := (hblock e he).1.trans (hblock q hq).2.1
      exact heq ▸ hx.lt_iff_lt.mp hh
  have lmono (i j : ℕ) (hiI : x i∈I) (hjI : x j∈I) (hij : i<j) (hj : x j<u) :
      slope f u v (x i)<slope f u v (x j) :=
    slope_left hconv hiI hjI hu hAbove (hx hij) hj
  have rmono (i j : ℕ) (hiI : x i∈I) (hjI : x j∈I) (hij : i<j) (hi : u<x i) :
      slope f u v (x i)<slope f u v (x j) :=
    slope_right hconv hiI hjI hu hAbove hi (hx hij)
  apply harmonic_matching_bound s a hcut
  · intro j hj k hk heq
    have hJ := hblock j hj
    have hK := hblock k hk
    have hS : slope f u v (x j.2) = slope f u v (x k.2) := by
      rw [← equal_slopes_of_chord hJ, ← equal_slopes_of_chord hK, heq]
    apply Prod.ext heq
    rcases lt_trichotomy j.2 k.2 with hl|he|hg
    · exact False.elim ((ne_of_lt (rmono _ _ (hxi j hj).2 (hxi k hk).2 hl hJ.2.1)) hS)
    · exact he
    · exact False.elim ((ne_of_lt (rmono _ _ (hxi k hk).2 (hxi j hj).2 hg hK.2.1)) hS.symm)
  · intro j hj k hk heq
    have hJ := hblock j hj
    have hK := hblock k hk
    have hS : slope f u v (x j.1) = slope f u v (x k.1) := by
      rw [equal_slopes_of_chord hJ, equal_slopes_of_chord hK, heq]
    apply Prod.ext _ heq
    rcases lt_trichotomy j.1 k.1 with hl|he|hg
    · exact False.elim ((ne_of_lt (lmono _ _ (hxi j hj).1 (hxi k hk).1 hl hK.1)) hS)
    · exact he
    · exact False.elim ((ne_of_lt (lmono _ _ (hxi k hk).1 (hxi j hj).1 hg hJ.1)) hS.symm)
  · intro j hj k hk hle
    by_contra! hgt
    have hJ := hblock j hj
    have hK := hblock k hk
    have hX : slope f u v (x j.1) ≤ slope f u v (x k.1) := by
      rcases lt_or_eq_of_le hle with hl|he
      · exact (lmono _ _ (hxi j hj).1 (hxi k hk).1 hl hK.1).le
      · rw [he]
    rw [equal_slopes_of_chord hJ,equal_slopes_of_chord hK] at hX
    exact (not_le_of_gt (rmono _ _ (hxi k hk).2 (hxi j hj).2 hgt hK.2.1)) hX

/-- A chosen set of non-visible chords, each assigned an actual ambient blocker. -/
theorem ambient_blocker_harmonic_bound
    (f : ℝ → ℝ) (I : Set ℝ)
    (hinterval : ∀ x ∈ I, ∀ z ∈ I, ∀ u, x<u → u<z → u∈I)
    (hconv : ChordConvex f I)
    (hstrict : ∀ x ∈ I, ∀ z ∈ I, ∀ u ∈ I, x<u → u<z →
      (z-x)*f u < (z-u)*f x+(u-x)*f z)
    (x : ℕ → ℝ) (hx : StrictMono x)
    (s : Finset (ℕ × ℕ)) (hxi : ∀ p ∈ s, x p.1∈I ∧ x p.2∈I) (B : Finset (ℝ × ℝ))
    (hblock : ∀ p ∈ s, ∃ b ∈ B, OnOpenChord f b.1 b.2 (x p.1) (x p.2)) :
    ∑ p ∈ s, (1 : ℝ)/(p.2-p.1 : ℕ) ≤ (B.card : ℝ) := by
  classical
  have hn : ∀ p : (↑s : Type), ∃ b ∈ B, OnOpenChord f b.1 b.2 (x p.1.1) (x p.1.2) :=
    fun p => hblock p.1 p.2
  choose owner hm hch using hn
  let chosen (p : ℕ × ℕ) := if hp : p∈s then owner ⟨p,hp⟩ else (0,0)
  let fiber (b : ℝ × ℝ) := s.filter (fun p => chosen p = b)
  have he : B.biUnion fiber=s := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,h⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp h).1
    · intro hp
      exact mem_biUnion.mpr ⟨owner ⟨p,hp⟩,hm _,mem_filter.mpr ⟨hp,by simp [chosen,hp]⟩⟩
  have hd : (↑B : Set (ℝ × ℝ)).PairwiseDisjoint fiber := by
    intro b _ c _ hne
    apply disjoint_left.2
    intro p hb hc
    exact hne ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  have hcharge (b : ℝ × ℝ) : ∑ p ∈ fiber b, (1 : ℝ)/(p.2-p.1 : ℕ) ≤ 1 := by
    rcases (fiber b).eq_empty_or_nonempty with h|hh
    · simp [h]
    have H (p : ℕ×ℕ) (hp : p∈fiber b) : OnOpenChord f b.1 b.2 (x p.1) (x p.2) := by
      have h := mem_filter.mp hp
      have hEq : owner ⟨p,h.1⟩=b := by simpa [chosen,h.1] using h.2
      simpa only [hEq] using hch ⟨p,h.1⟩
    obtain ⟨p,hp⟩ := hh
    have hh := H p hp
    have hpi := hxi p (mem_filter.mp hp).1
    have hbi := hinterval (x p.1) hpi.1 (x p.2) hpi.2 b.1 hh.1 hh.2.1
    exact blocker_harmonic_charge f I b.1 b.2 hbi hconv
      (fun a ha c hc hab hbc => hstrict a ha c hc b.1 hbi hab hbc) x hx _ (fun j hj => hxi j (mem_filter.mp hj).1) H
  rw [← he, sum_biUnion hd]
  exact (sum_le_sum (fun b _ => hcharge b)).trans (by simp)

theorem on_open_chord_above_graph (f : ℝ → ℝ) {u v x y : ℝ}
    (h : OnOpenChord f u v x y)
    (hs : x<u → u<y → (y-x)*f u < (y-u)*f x+(u-x)*f y) :
    f u<v := by
  have H := hs h.1 h.2.1
  rw [← h.2.2] at H
  exact lt_of_mul_lt_mul_left H (sub_nonneg.mpr (h.1.trans h.2.1).le)

#print axioms ambient_blocker_harmonic_bound
#print axioms blocker_harmonic_charge
#print axioms slope_left
#print axioms slope_right
#print axioms harmonic_matching_bound
end OSP.Green69
