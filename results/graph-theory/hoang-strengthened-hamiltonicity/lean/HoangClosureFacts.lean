import HoangRank
import HoangTough
namespace OSP.Hoang
open Finset
open scoped Classical
noncomputable section
variable {n q : ℕ} {A : Fin n → Fin n → Prop} [DecidableRel A]

def DegreeClosed (q : ℕ) (A : Fin n→Fin n→Prop) [DecidableRel A] : Prop :=
  ∀ u v, u≠v → n ≤ degree A u+degree A v+q → A u v

def highSet (A : Fin n→Fin n→Prop) [DecidableRel A] (i : ℕ) : Finset (Fin n) :=
  univ.filter (fun x=>n ≤ degree A x+i)

@[simp] theorem mem_high {i : ℕ} {u : Fin n} : u∈highSet A i ↔ n ≤ degree A u+i := by
  simp [highSet]

theorem high_mono : Monotone (fun i => (highSet A i).card) := by
  intro i j hij
  apply card_le_card
  intro v hv
  simp only [mem_high] at *
  omega

theorem universal_degree (hi : Irreflexive A) {v : Fin n} (hv : v∈universals A) :
    degree A v=n-1 := by
  have he : neighbors A v = univ.erase v := by
    ext w
    simp only [mem_neighbors,mem_erase,mem_univ,and_true]
    constructor
    · intro h hEq; exact hi v (hEq ▸ h)
    · intro h
      exact mem_universals.mp hv w h.symm
  rw [degree,he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem degree_tail (e : Fin n≃Fin n) (u : Fin n) (i : ℕ) (hi : 1 ≤ i)
    (ha : ∀ v∈tail e i, v≠u → A u v) : n ≤ degree A u+i := by
  by_cases hin : i ≤ n
  · have hsub : (tail e i).erase u ⊆ neighbors A u := by
      intro v hv
      exact mem_neighbors.mpr (ha v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
    have hc := card_le_card hsub
    have ht := card_tail e i ⟨hi,hin⟩
    have hErase : (tail e i).card ≤ ((tail e i).erase u).card+1 := by
      by_cases H : u∈tail e i
      · rw [card_erase_of_mem H]; omega
      · rw [erase_eq_of_notMem H]; omega
    unfold degree
    omega
  · omega

theorem last_nonadj (e : Fin n≃Fin n) (u : Fin n) (hu : u∉universals A) :
    ∃ v : Fin n, v≠u ∧ ¬A u v ∧ (∀ w, w≠u → ¬A u w → pos e w ≤ pos e v) ∧
      n ≤ degree A u+pos e v+1 := by
  let B := univ.filter (fun v : Fin n => v≠u ∧ ¬A u v)
  have hl : B.Nonempty := by
    rw [mem_universals] at hu
    push_neg at hu
    obtain ⟨v,hv,hno⟩ := hu
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv.symm,hno⟩⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image B (pos e) hl
  have hv' := (mem_filter.mp hv).2
  have hM : ∀ w, w≠u → ¬A u w → pos e w ≤ pos e v :=
    fun w hne hno => hmax w (mem_filter.mpr ⟨mem_univ _,hne,hno⟩)
  refine ⟨v,hv'.1,hv'.2,hM,?_⟩
  have H := degree_tail e u (pos e v+1) (by omega) (by
    intro w hw hne
    by_contra! hno
    have h₁ := hM w hne hno
    have h₂ := (mem_tail _ _ _).mp hw
    omega)
  omega

theorem high_universal (hc : DegreeClosed q A) (e : Fin n≃Fin n) {α : ℕ}
    (hbar : Barrier n q α (ranked (degree A) e)) :
    highSet A α ⊆ universals A := by
  intro u hu
  by_contra! hnot
  obtain ⟨v,hne,hno,hM,hTail⟩ := last_nonadj e u hnot
  have hj := pos_range e v
  have hdu := (mem_high.mp hu)
  have hb := hbar (pos e v) hj.1 hj.2
  simp only [ranked_pos] at hb
  rcases hb with hb|hb
  · exact hno (hc u v hne.symm (by omega))
  · exact hno (hc u v hne.symm (by omega))

theorem late_high (hc : DegreeClosed q A) (hsym : Symmetric A) (e : Fin n≃Fin n)
    (hn : 3 ≤ n) (hs : Sorted n (ranked (degree A) e)) {i : ℕ}
    (hi : q+1 ≤ i) (hip : i ≤ middle n)
    (hSum : n ≤ ranked (degree A) e i + ranked (degree A) e (n-i+(q+1))) :
    i ≤ ranked (degree A) e i+q ∧ (tail e (n-i+q+1)) ⊆ highSet A i := by
  let j := n-i+q+1
  have hm := middle_bounds hn
  have hip' : 1 ≤ i ∧ i ≤ n := by omega
  have hj : 1 ≤ j ∧ j ≤ n := by dsimp [j]; omega
  have hij : i < j := by dsimp [j]; omega
  let a := e (ix i hip')
  have hv : ranked (degree A) e i=degree A a := ranked_eq _ _ _ hip'
  have hsum : n ≤ degree A a+ranked (degree A) e j := by
    unfold j; rw [← hv, show n-i+q+1=n-i+(q+1) by omega]; exact hSum
  have common (v : Fin n) (hv' : v∈tail e j) :
      ranked (degree A) e j ≤ degree A v := by
    have H := hs j (pos e v) hj.1 ((mem_tail _ _ _).mp hv') (pos_range e v).2
    simpa using H
  constructor
  · have hSub : tail e j ⊆ neighbors A a := by
      intro v hv'
      have hvn : a≠v := by
        intro H
        have H₁ := (mem_tail _ _ _).mp hv'
        rw [← H,pos_vertex] at H₁
        omega
      exact mem_neighbors.mpr (hc _ _ hvn (by have := common v hv'; omega))
    have hC := card_le_card hSub
    have ht := card_tail e j hj
    rw [hv]
    unfold degree at *
    dsimp [j] at *
    omega
  · intro v hv'
    apply mem_high.mpr
    apply degree_tail e v i hip'.1
    intro w hw hnwv
    have H := hs i (pos e w) hip'.1 ((mem_tail _ _ _).mp hw) (pos_range e w).2
    simp only [ranked_pos,hv] at H
    have HH := common v hv'
    exact hc v w hnwv.symm (by omega)

theorem top_contradiction (hc : DegreeClosed q A) (hi : Irreflexive A) (e : Fin n≃Fin n)
    (hn : 3 ≤ n) (hs : Sorted n (ranked (degree A) e))
    (hpref : Prefix q (middle n) (ranked (degree A) e))
    (hd : ranked (degree A) e (middle n)=middle n) (hpar : n ≤ 2*middle n+q) : False := by
  let p := middle n
  have hp := middle_bounds hn
  have hp' : 1 ≤ p ∧ p ≤ n := by omega
  let u := e (ix p hp')
  have hu : degree A u=p := (ranked_eq _ _ _ hp').symm.trans hd
  have hnu : u∉universals A := by
    intro H
    have HH := universal_degree hi H
    omega
  obtain ⟨v,hne,hno,hM,hTail⟩ := last_nonadj e u hnu
  have hj := pos_range e v
  have hjl : pos e v < p := by
    by_contra! H
    have HH := hs p (pos e v) hp'.1 H hj.2
    rw [ranked_pos] at HH
    change ranked (degree A) e (middle n) ≤ degree A v at HH
    rw [hd] at HH
    exact hno (hc u v hne.symm (by omega))
  have HH := hpref (pos e v) hj.1 hjl
  rw [ranked_pos] at HH
  exact hno (hc u v hne.symm (by omega))

#print axioms high_universal
#print axioms late_high
#print axioms top_contradiction
end
end OSP.Hoang
