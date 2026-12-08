import HoangCore
import HoangInputs
namespace OSP.Hoang
open Finset
open scoped Classical
noncomputable section
variable {n q : ℕ} {A : Fin n→Fin n→Prop} [DecidableRel A]

theorem closed_contradiction (hD : HoangDegreeInput) (hB : BauerDegreeInput)
    (hn : 3  ≤  n) (hq : q=1 ∨ q=2) (hpar : q=2 ∨ Odd n)
    (hsym : Symmetric A) (hirr : Irreflexive A) (ht : Tough (q+1) A)
    (hc : DegreeClosed q A) (hNo : ¬Hamiltonian A) (e : Fin n≃Fin n)
    (hs : Sorted n (ranked (degree A) e)) (hstrong : Strong n (q+1) (ranked (degree A) e)) :
    False := by
  let d := ranked (degree A) e
  have hp := middle_bounds hn
  have ht2 : 2  ≤  q+1 := by rcases hq with H|H <;> omega
  have hq1 : 1  ≤  q := by omega
  have hf : ∃ h, Failure n (q+1) d h := by
    by_contra! h
    apply hNo
    apply hD n q A e hn hq hsym hirr ht hs
    intro i ht_i hip hlo
    by_contra! bad
    exact h i ⟨by omega,hip,hlo,bad⟩
  have hnc := noncomplete_of_nonham hn hNo
  have hMd := min_degree hsym hirr ht hnc
  have hi1 : 1  ≤  1 ∧ 1  ≤  n := by omega
  let u := e (ix 1 hi1)
  have hu : d 1 = degree A u := ranked_eq _ _ _ hi1
  have hMu : 2*(q+1)  ≤  d 1 := hu.symm ▸ hMd u
  have lowMin (i : ℕ) (hi : 1  ≤  i) (hip : i  ≤  middle n) (hlo : d i  ≤  i) : 2*(q+1)  ≤  i :=
    hMu.trans ((hs 1 i (by decide) hi (by omega)).trans hlo)
  have tailAdmissible (i : ℕ) (hqi : q+1  ≤  i) (hip : i  ≤  middle n) :
      1  ≤  n-i+q+1 ∧ n-i+q+1  ≤  n := by omega
  have tailCard (i : ℕ) (hqi : q+1  ≤  i) (hip : i  ≤  middle n) :
      i  ≤  (tail e (n-i+q+1)).card+q := by
    rw [card_tail _ _ (tailAdmissible i hqi hip)]
    omega
  apply sequence_contradiction hn hq hpar hs hstrong hf hMu
    (high := fun i => (highSet A i).card) (U := (universals A).card)
  · intro k hk hkp hdk
    have hk' : 1  ≤  k ∧ k  ≤  n := by omega
    refine omega_bound hsym hirr ht2 ht (initial e k) (card_initial e k hk') ?_ ?_ ?_
    · have H := lowMin k hk hkp hdk.le
      omega
    · omega
    · intro v hv
      have H := hs (pos e v) k (pos_range e v).1 ((mem_initial _ _ _).mp hv) hk'.2
      simp only [ranked_pos] at H
      exact H.trans_eq hdk
  · intro α hα hb
    exact card_le_card (high_universal hc e hb)
  · exact high_mono
  · intro i h hh hi hih hd
    have hip : i ≤ middle n := le_trans hih.le hh.2.1
    have hq' := lowMin i hi hip hd
    let j := n-i+q+1
    have hj := tailAdmissible i (by omega) hip
    have htop : n  ≤  d j+i := by
      by_contra! H
      have HF : Failure n (q+1) d i := ⟨hi,hip,hd,by
        change d (n-i+(q+1))  <  n-i
        rw [show n-i+(q+1)=j by unfold j; omega]
        omega⟩
      exact (ne_of_lt hih) (unique_failure hstrong HF hh)
    have hSub : tail e j ⊆ highSet A i := by
      intro v hv
      have H := hs j (pos e v) hj.1 ((mem_tail _ _ _).mp hv) (pos_range e v).2
      rw [ranked_pos] at H
      change d j ≤ degree A v at H
      exact mem_high.mpr (by omega)
    have hCard := card_le_card hSub
    have hT := tailCard i (by omega) hip
    change i  ≤  (tail e j).card+q at hT
    omega
  · intro i h hh hhi hpi
    have hq' := lowMin h hh.1 hh.2.1 hh.2.2.1
    obtain ⟨hdi,hSub⟩ := late_high hc hsym e hn hs (show q+1 ≤ i by omega) hpi
      (hstrong h hh i hhi hpi)
    have hCard := card_le_card hSub
    have hT := tailCard i (by omega) hpi
    exact ⟨hdi,by omega⟩
  · intro h hh hlt hprev
    have hq' := lowMin h hh.1 hh.2.1 hh.2.2.1
    have hi : h+1  ≤  middle n := by omega
    let i := h+1
    let j := n-i+q+1
    obtain ⟨_,hSub⟩ := late_high hc hsym e hn hs (show q+1 ≤ i by omega) hi
      (hstrong h hh i (by omega) hi)
    have Hs : tail e j ⊆ highSet A h := by
      intro v hv
      apply mem_high.mpr
      have hv' : n ≤ degree A v+i := mem_high.mp (hSub hv)
      have H := degree_tail e v (h-1) (by omega) (by
        intro w hw hwne
        have hr := hs (h-1) (pos e w) (by omega) ((mem_tail _ _ _).mp hw) (pos_range e w).2
        rw [ranked_pos] at hr
        exact hc v w hwne.symm (by omega))
      omega
    have HH := card_le_card Hs
    have HT := tailCard i (by omega) hi
    change i ≤ (tail e j).card+q at HT
    omega
  · exact top_contradiction hc hirr e hn hs
  · have hnu : u∉universals A := by
      intro h
      have hd := universal_degree hirr h
      obtain ⟨i,hi⟩ := hf
      have hN := hs 1 i (by decide) hi.1 (by have := hi.2.1; omega)
      have hD' := hi.2.2.1
      have hI := hi.2.1
      change d 1 ≤ d i at hN
      change d i ≤ i at hD'
      omega
    have hSub : universals A ⊆ neighbors A u := by
      intro v hv
      have hne : v≠u := fun H => hnu (H ▸ hv)
      exact mem_neighbors.mpr (hsym (mem_universals.mp hv u hne))
    exact (card_le_card hSub).trans_eq hu.symm
  · intro hq2
    by_contra! hN
    apply hNo
    apply hB n A (d 1) hn hsym hirr (by rwa [hq2] at ht) _ hN
    intro v
    have hi := pos_range e v
    simpa using hs 1 (pos e v) (by decide) hi.1 hi.2

theorem hoang_strengthened_hamiltonicity (hHR : HoangRobinInput) (hD : HoangDegreeInput)
    (hB : BauerDegreeInput) (n t : ℕ) (A : Fin n→Fin n→Prop)
    (hn : 3  ≤  n) (hts : t=2 ∨ t=3) (hpar : t=3 ∨ Odd n)
    (hsym : Symmetric A) (hirr : Irreflexive A) (ht : Tough t A)
    (e : Fin n≃Fin n) (hs : Sorted n (ranked (degree A) e))
    (hstrong : Strong n t (ranked (degree A) e)) : Hamiltonian A := by
  let q := t-1
  have hqt : q+1=t := by dsimp [q]; omega
  have hq : q=1 ∨ q=2 := by dsimp [q]; omega
  have hp : q=2 ∨ Odd n := by
    rcases hpar with h|h
    · exact Or.inl (by dsimp [q]; omega)
    · exact Or.inr h
  by_contra! hNo
  obtain ⟨B,hBs,hBi,hBt,he,hBn,hBc⟩ := maximal_closed hHR hn hq A hsym hirr (hqt.symm ▸ ht) hNo
  obtain ⟨f,hf⟩ := sorted_exists (degree B)
  have hmin := min_degree hBs hBi hBt (noncomplete_of_nonham hn hBn)
  have hStrongB : Strong n (q+1) (ranked (degree B) f) := by
    apply strong_mono (hqt.symm ▸ hstrong) (fun i hi hin => ranked_mono hs hf (degree_extends he) hi hin) _ hn
    intro i hi hip hd
    have H := hmin (f (ix i ⟨hi,by have := middle_bounds hn; omega⟩))
    rw [ranked_eq _ _ _ ⟨hi,by have := middle_bounds hn; omega⟩] at hd
    omega
  exact closed_contradiction hD hB hn hq hp hBs hBi hBt hBc hBn f hf hStrongB

#print axioms hoang_strengthened_hamiltonicity
end
end OSP.Hoang
