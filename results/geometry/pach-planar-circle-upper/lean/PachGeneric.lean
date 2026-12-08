import PachLines
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Pi.Bounds

open Set Finset Function
namespace OSP.Pach
noncomputable section

def Passing (S : Finset Plane) (p : Plane) : Finset (Finset Plane) := by
  classical
  exact (S.powersetCard 2).filter (fun E => ∃ a b : Plane,
    a≠b ∧ E={a,b} ∧ chordLine a b p)

theorem passing_iff {S : Finset Plane} {p : Plane} {E : Finset Plane} :
    E ∈ Passing S p ↔ ∃ a b : Plane, a∈S ∧ b∈S ∧ a≠b ∧ E={a,b} ∧ chordLine a b p := by
  classical
  unfold Passing
  constructor
  · intro h
    obtain ⟨hE,a,b,hn,rfl,hl⟩ := Finset.mem_filter.mp h
    have hS := (mem_powersetCard.mp hE).1
    exact ⟨a,b,hS (by simp),hS (by simp),hn,rfl,hl⟩
  · rintro ⟨a,b,ha,hb,hn,rfl,hl⟩
    exact Finset.mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩,
      by rw [card_insert_of_notMem (by simpa using hn)]; simp⟩,a,b,hn,rfl,hl⟩

def Generic (S : Finset Plane) : Prop := ∀ p, ¬unitSite p → (Passing S p).card≤2

def oldDouble (S : Finset Plane) : Set Plane :=
  {p | ¬unitSite p ∧ ∃ E ∈ Passing S p, ∃ F ∈ Passing S p, E≠F}

theorem oldDouble_finite (S : Finset Plane) (hS : ∀ z∈S, unitSite z) :
    (oldDouble S).Finite := by
  classical
  let D : Set (Plane×Plane×Plane×Plane) :=
    (S : Set Plane) ×ˢ (S : Set Plane) ×ˢ (S : Set Plane) ×ˢ (S : Set Plane)
  let T (q : Plane×Plane×Plane×Plane) : Set Plane :=
    {p | ({q.1,q.2.1} : Finset Plane) ≠ {q.2.2.1,q.2.2.2} ∧ q.1≠q.2.1 ∧
      chordLine q.1 q.2.1 p ∧ chordLine q.2.2.1 q.2.2.2 p}
  have hD : D.Finite := S.finite_toSet.prod (S.finite_toSet.prod (S.finite_toSet.prod S.finite_toSet))
  have hEach (q : Plane×Plane×Plane×Plane) (hq : q∈D) : (T q).Finite := by
    have hu : ∀ u ∈ T q, ∀ v ∈ T q, u=v := by
      intro u hu v hv
      refine distinct_chords_meet_unique (hS _ hq.1) (hS _ hq.2.1) (hS _ hq.2.2.1)
        (hS _ hq.2.2.2) hu.2.1 ?_ hu.2.2.1 hu.2.2.2 hv.2.2.1 hv.2.2.2
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact hu.1 (by rw [h1,h2])
      · exact hu.1 (by rw [h1,h2]; exact Finset.pair_comm _ _)
    by_cases ht : (T q).Nonempty
    · obtain ⟨u,hu'⟩ := ht
      exact (Set.finite_singleton u).subset (fun v hv => Set.mem_singleton_iff.mpr (hu v hv u hu'))
    · rw [Set.not_nonempty_iff_eq_empty.mp ht]
      exact Set.finite_empty
  apply (hD.biUnion hEach).subset
  rintro p ⟨_,E,hE,F,hF,hne⟩
  obtain ⟨a,b,ha,hb,hab,rfl,hpa⟩ := passing_iff.mp hE
  obtain ⟨c,d,hc,hd,hcd,rfl,hpc⟩ := passing_iff.mp hF
  exact Set.mem_iUnion₂.mpr ⟨(a,b,c,d),⟨ha,hb,hc,hd⟩,hne,hab,hpa,hpc⟩

def Forbidden (S : Finset Plane) : Set Plane :=
  (S : Set Plane) ∪ ⋃ a ∈ (S : Set Plane), ⋃ p ∈ oldDouble S,
    {x | unitSite x ∧ chordLine a p x}

theorem forbidden_finite (S : Finset Plane) (hS : ∀ z∈S, unitSite z) :
    (Forbidden S).Finite :=
  S.finite_toSet.union (S.finite_toSet.biUnion (fun a ha =>
    (oldDouble_finite S hS).biUnion (fun p hp =>
      chordLine_unit_finite a p (fun he => hp.1 (he ▸ hS a ha)))))

private theorem new_pair_view {S : Finset Plane} {x p : Plane} {E : Finset Plane}
    (h : E∈Passing (insert x S) p) (hnew : x∈E) (hx : x∉S) :
    ∃ a∈S, x≠a ∧ E={x,a} ∧ chordLine x a p := by
  obtain ⟨a,b,ha,hb,hn,rfl,hp⟩ := passing_iff.mp h
  rcases (show x=a ∨ x=b from by simpa using hnew) with h|h
  · subst a
    exact ⟨b,(mem_insert.mp hb).resolve_left hn.symm,hn,rfl,hp⟩
  · subst b
    exact ⟨a,(mem_insert.mp ha).resolve_left hn,hn.symm,pair_comm _ _,chordLine_symm hp⟩

theorem generic_insert {S : Finset Plane} (hS : ∀ z∈S, unitSite z) (hG : Generic S)
    {x : Plane} (hx : unitSite x) (hfree : x∉Forbidden S) : Generic (insert x S) := by
  classical
  intro p hp
  have hxs : x∉S := fun he => hfree (Or.inl he)
  let old := (Passing (insert x S) p).filter (fun E => x∉E)
  let new := (Passing (insert x S) p).filter (fun E => x∈E)
  have splitCard : old.card+new.card=(Passing (insert x S) p).card := by
    simpa [old,new,add_comm] using card_filter_add_card_filter_not
      (s:=Passing (insert x S) p) (fun E => x∈E)
  have ho : old ⊆ Passing S p := by
    intro E hE
    obtain ⟨a,b,ha,hb,hn,rfl,hl⟩ := passing_iff.mp (mem_filter.mp hE).1
    have hh := (mem_filter.mp hE).2
    exact passing_iff.mpr ⟨a,b,(mem_insert.mp ha).resolve_left
      (fun he => hh (by simp [he])),(mem_insert.mp hb).resolve_left (fun he => hh (by simp [he])),hn,rfl,hl⟩
  have hn1 : new.card≤1 := by
    apply card_le_one.mpr
    intro E he F hf
    by_contra hne
    obtain ⟨a,ha,hxa,rfl,hea⟩ := new_pair_view (mem_filter.mp he).1 (mem_filter.mp he).2 hxs
    obtain ⟨b,hb,hxb,rfl,heb⟩ := new_pair_view (mem_filter.mp hf).1 (mem_filter.mp hf).2 hxs
    have hpair : ¬ ((x=x ∧ a=b) ∨ (x=b ∧ a=x)) := by
      rintro (⟨_,rfl⟩|⟨h,_⟩)
      · exact hne rfl
      · exact hxb h
    have heq := distinct_chords_meet_unique hx (hS a ha) hx (hS b hb)
      hxa hpair hea heb (chordLine_left x a) (chordLine_left x b)
    exact hp (heq ▸ hx)
  by_cases hn : new.Nonempty
  · have ho1 : old.card≤1 := by
      apply card_le_one.mpr
      intro E he F hf
      by_contra hne
      have hd : p∈oldDouble S := ⟨hp,E,ho he,F,ho hf,hne⟩
      obtain ⟨G,hG⟩ := hn
      obtain ⟨a,ha,hxa,rfl,hp⟩ := new_pair_view (mem_filter.mp hG).1 (mem_filter.mp hG).2 hxs
      have hax : chordLine a x p := chordLine_symm hp
      have hne' : a≠p := fun he => hd.1 (he ▸ hS a ha)
      have hxp : chordLine a p x := chordLine_change
        (chordLine_left a x) hax hne' (chordLine_right a x)
      exact hfree (Or.inr (Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨p,hd,hx,hxp⟩⟩))
    omega
  · have hz : new.card=0 := card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hOld := (Finset.card_le_card ho).trans (hG p hp)
    omega

theorem circlePoint_eq_mod {x y : ℝ} (h : circlePoint x=circlePoint y) :
    ∃ k : ℤ, x=y+k*(2*Real.pi) := by
  have hc : Real.cos x=Real.cos y := congrArg Prod.fst h
  have hs : Real.sin x=Real.sin y := congrArg Prod.snd h
  have hh : Real.cos (x-y)=1 := by rw [Real.cos_sub,hc,hs]; simpa [pow_two] using Real.cos_sq_add_sin_sq y
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff (x-y)).mp hh
  exact ⟨k,by linarith⟩

theorem exists_near_outside {A : Set Plane} (hA : A.Finite) (a δ : ℝ) (hd : 0<δ)
    (hsmall : δ≤1) : ∃ x, |x-a|<δ ∧ circlePoint x∉A := by
  classical
  have hInj : Set.InjOn circlePoint (Ioo (a-δ) (a+δ)) := by
    intro x hx y hy h
    apply sub_eq_zero.mp
    apply (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hx.1,hy.2,Real.pi_gt_three])
      (by linarith [hx.2,hy.1,Real.pi_gt_three])).mp
    have hc : Real.cos x=Real.cos y := congrArg Prod.fst h
    have hs : Real.sin x=Real.sin y := congrArg Prod.snd h
    rw [Real.cos_sub,hc,hs]
    simpa [pow_two] using Real.cos_sq_add_sin_sq y
  by_contra! hn
  have hsub : circlePoint '' Ioo (a-δ) (a+δ) ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact hn x (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  exact ((Set.Ioo_infinite (by linarith : a-δ < a+δ)).image hInj) (hA.subset hsub)

theorem controlled_generic_points {J : Type} [Fintype J] [DecidableEq J]
    (target : J→ℝ) (δ : ℝ) (hd : 0<δ) (hsmall : δ≤1) :
    ∃ angles : J→ℝ, (∀ i, |angles i-target i|<δ) ∧
      Injective (fun i => circlePoint (angles i)) ∧
      Generic (univ.image (fun i => circlePoint (angles i))) := by
  classical
  have h (U : Finset J) : ∃ angles : J→ℝ, (∀ i∈U, |angles i-target i|<δ) ∧
      Set.InjOn (fun i => circlePoint (angles i)) (U : Set J) ∧
      Generic (U.image (fun i => circlePoint (angles i))) := by
    induction U using Finset.induction_on with
    | empty =>
      exact ⟨target,by simp,by simp [Set.InjOn],by
        intro p hp; have hE : Passing ∅ p=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun E he => by obtain ⟨a,b,ha,_⟩ := passing_iff.mp he; exact notMem_empty a ha); simp [hE]⟩
    | @insert i U hi ih =>
      obtain ⟨angles,hδ,hInj,hGen⟩ := ih
      let S := U.image (fun i => circlePoint (angles i))
      have hS (z : Plane) (hz : z∈S) : unitSite z := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact circlePoint_unit _
      obtain ⟨x,hx,hfree⟩ := exists_near_outside (forbidden_finite S hS) (target i) δ hd hsmall
      let f : J→ℝ := Function.update angles i x
      have same (j : J) (hj : j∈U) : f j=angles j :=
        update_of_ne (fun he : j=i => hi (he ▸ hj)) ..
      have hxs : circlePoint x∉S := fun hs => hfree (Or.inl hs)
      refine ⟨f,?_ ,?_ ,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa [f] using hx
        · rw [same j hj]
          exact hδ j hj
      · intro j hj k hk he
        change j∈insert i U at hj
        change k∈insert i U at hk
        change circlePoint (f j)=circlePoint (f k) at he
        rcases mem_insert.mp hj with hji|hj <;> rcases mem_insert.mp hk with hki|hk
        · exact hji.trans hki.symm
        · rw [hji,show f i=x by simp [f],same k hk] at he
          exact (hxs (he.symm ▸ mem_image_of_mem _ hk)).elim
        · rw [hki,show f i=x by simp [f],same j hj] at he
          exact (hxs (he ▸ mem_image_of_mem _ hj)).elim
        · rw [same j hj,same k hk] at he
          exact hInj hj hk he
      · rw [image_insert,show f i=x by simp [f]]
        have hIm : U.image (fun i => circlePoint (f i)) = S :=
          image_congr (fun j hj => congrArg circlePoint (same j hj))
        rw [hIm]
        exact generic_insert hS hGen (circlePoint_unit x) hfree
  obtain ⟨angles,ha,hi,hg⟩ := h univ
  exact ⟨angles,fun i => ha i (mem_univ i),fun _ _ he => hi (by simp) (by simp) he,hg⟩

#print axioms controlled_generic_points
end
end OSP.Pach
