import SeymourNormalBase

namespace OSP.Seymour
open Finset

def allOneWeight {E : Type} : E → ℕ := fun _ => 1

def PerfectMatching {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (M : Finset E) : Prop := ∀ v, DegreeAt G M v=1

noncomputable def shoreSize {V : Type} [Fintype V] (S : Shore V) : ℕ :=
  ((univ : Finset V).filter (fun v => S v=true)).card

def RGraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (r : ℕ) : Prop :=
  0<r ∧ LooplessActive G allOneWeight ∧ (∀ v, halfDegree G allOneWeight v=r) ∧
  ∀ S : Shore V, (shoreSize S)%2=1 → r≤cut G allOneWeight S

def matchingWeight {E : Type} [DecidableEq E] (r : ℕ) (M : Finset E) : E → ℕ :=
  fun e => if e∈M then r-1 else 1

lemma regular_cut_parity {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (r : ℕ) (h : ∀ v, halfDegree G w v=r)
    (S : Shore V) :
    cut G w S % 2 = (shoreSize S*r)%2 := by
  rw [shore_deg_parity,show (∑ v : V, if S v then halfDegree G w v else 0) = shoreSize S*r by
    simp_rw [h]
    unfold shoreSize
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl]

lemma matching_cut_formula {V E : Type} [Fintype E] [DecidableEq E]
    (G : Multi V E) (r : ℕ) (M : Finset E) (hr : 2≤r) (S : Shore V) :
    cut G (matchingWeight r M) S =
      cut G allOneWeight S + (r-2)*cut G (fun e => if e∈M then 1 else 0) S := by
  unfold cut
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e∈M <;> cases hh : crossing G S e <;> simp [matchingWeight,allOneWeight,h,hh] <;> omega

lemma unit_cut_not_one {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Multi V E) (r : ℕ) (hr : 2≤r) (hR : RGraph G r) (S : Shore V) :
    cut G allOneWeight S ≠ 1 := by
  intro he
  have h := regular_cut_parity G _ r hR.2.2.1 S
  rw [he,Nat.mul_mod] at h
  have hb : shoreSize S%2=1 := by
    by_contra! hn
    have hz : shoreSize S%2=0 := by omega
    simp [hz] at h
  have hK := hR.2.2.2 S hb
  omega

theorem parity_matching_weight_balanced {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (r : ℕ) (hr : 2≤r) (hR : RGraph G r)
    (M : Finset E) (hM : PerfectMatching G M) :
    CutBalanced G (matchingWeight r M) := by
  intro S e he
  let k := cut G allOneWeight S
  let m := cut G (fun e => if e∈M then 1 else 0) S
  have hm : m≤k := by
    unfold m k cut
    apply sum_le_sum
    intro f _
    by_cases hm : f∈M <;> cases hh : crossing G S f <;> simp [allOneWeight,hm,hh]
  have hk : 1≤k := old_crossing_bound G allOneWeight he
  have hk₂ : 2≤k := by have hh := unit_cut_not_one G r hr hR S; change k≠1 at hh; omega
  rw [matching_cut_formula G r M hr S]
  change 2*matchingWeight r M e≤k+(r-2)*m
  by_cases hmem : e∈M
  · rw [matchingWeight,if_pos hmem]
    have hmp : 1≤m := by
      have hh := old_crossing_bound G (fun e => if e∈M then 1 else 0) he
      simpa only [if_pos hmem] using hh
    by_cases hM1 : m=1
    · have hp := regular_cut_parity G (fun e => if e∈M then 1 else 0) 1 hM S
      change m%2 = (shoreSize S*1)%2 at hp
      rw [hM1,mul_one] at hp
      have hk' := hR.2.2.2 S hp.symm
      change r≤k at hk'
      rw [hM1,mul_one]
      omega
    · have hmm : 2≤m := by omega
      have hh := Nat.mul_le_mul_left (r-2) hmm
      rw [mul_comm (r-2) 2] at hh
      omega
  · rw [matchingWeight,if_neg hmem]
    omega

#print axioms parity_matching_weight_balanced

lemma matching_degree_formula {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Multi V E) (r : ℕ) (M : Finset E) (hr : 2≤r) (v : V) :
    halfDegree G (matchingWeight r M) v =
      halfDegree G allOneWeight v + (r-2)*DegreeAt G M v := by
  simp only [halfDegree,DegreeAt]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  have h (f : E → V) :
    (∑ e : E, if f e=v then matchingWeight r M e else 0) =
    (∑ e : E, if f e=v then allOneWeight e else 0) +
      ∑ e : E, (r-2)*(if f e=v then (if e∈M then 1 else 0) else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e∈M <;> by_cases hh : f e=v <;> simp [matchingWeight,allOneWeight,h,hh] <;> omega
  rw [h G.left, h G.right]
  ac_rfl

theorem matching_weight_even {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (r : ℕ) (hr : 2≤r) (hR : RGraph G r)
    (M : Finset E) (hM : PerfectMatching G M) :
    ParityWeighted G (matchingWeight r M) := by
  intro v
  rw [matching_degree_formula G r M hr v,hR.2.2.1 v,hM v,mul_one]
  omega

lemma degreeAt_incident_card {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (hL : LooplessActive G allOneWeight) (A : Finset E) (v : V) :
    DegreeAt G A v = (A.filter (fun e => G.left e=v ∨ G.right e=v)).card := by
  classical
  let w := fun e => if e∈A then (1:ℕ) else 0
  have hww : (fun e => if 0<w e then (1:ℕ) else 0)=w := by
    funext e
    by_cases h : e∈A <;> simp [w,h]
  have h := activeDegree_card G w (fun e _ => hL e Nat.zero_lt_one) v
  unfold activeDegree at h
  rw [hww] at h
  change DegreeAt G A v = _ at h
  rw [h]
  congr 1
  ext e
  simp [w,incidentActive]
  by_cases hi : e∈A <;> simp [hi]

theorem unique_matched_port {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (hL : LooplessActive G allOneWeight) (M : Finset E)
    (hM : PerfectMatching G M) (v : V) :
    ∃ e, e∈M ∧ (G.left e=v ∨ G.right e=v) ∧
      ∀ f, f∈M → (G.left f=v ∨ G.right f=v) → f=e := by
  have hh := (degreeAt_incident_card G hL M v).symm.trans (hM v)
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hh
  have he' : e∈M ∧ (G.left e=v ∨ G.right e=v) := mem_filter.mp (he.symm ▸ mem_singleton_self e)
  refine ⟨e,he'.1,he'.2,?_⟩
  intro f hf hfv
  rw [← mem_singleton,←he]
  exact mem_filter.mpr ⟨hf,hfv⟩

lemma cover_degree_sum {V E I : Type} [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (L : I → Finset E) (w : E → ℕ)
    (hc : ∀ e, (∑ i : I, if e∈L i then 1 else 0) = 2*w e) (v : V) :
    (∑ i : I, DegreeAt G (L i) v) = 2*halfDegree G w v := by
  unfold DegreeAt halfDegree
  rw [sum_add_distrib,mul_add,Finset.mul_sum,Finset.mul_sum]
  have h (f : E → V) : (∑ i : I, ∑ e : E, if f e=v then (if e∈L i then 1 else 0) else 0) =
      ∑ e : E, 2*(if f e=v then w e else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases he : f e=v <;> simp [he,hc]
  rw [h G.left,h G.right]

#print axioms cover_degree_sum

abbrev EdgeCopies {E : Type} (k : E → ℕ) := Σ e : E, Fin (k e)

def copyGraph {V E : Type} (G : Multi V E) (k : E → ℕ) : Multi V (EdgeCopies k) :=
  ⟨G.left ∘ Sigma.fst,G.right ∘ Sigma.fst⟩

/-- Splits the 2*k incidences of each original label into two for each
distinct parallel copy, while preserving every matching as a matching. -/
theorem assign_matching_copies {V E I : Type} [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E] [DecidableEq I]
    (G : Multi V E) (k : E → ℕ) (hL : LooplessActive G allOneWeight)
    (N : I → Finset E) (hN : ∀ i, PerfectMatching G (N i))
    (hc : ∀ e, (∑ i : I, if e∈N i then 1 else 0) = 2*k e) :
    ∃ L : I → Finset (EdgeCopies k), (∀ i, PerfectMatching (copyGraph G k) (L i)) ∧
      ∀ e : EdgeCopies k, ∑ i : I, (if e∈L i then 1 else 0)=2 := by
  classical
  let occ (e : E) := (univ : Finset I).filter (fun i => e∈N i)
  have hOcc (e : E) : (occ e).card=2*k e := by
    unfold occ
    rw [card_filter,hc]
  let φ (e : E) : ↥(occ e) ≃ Fin (k e) × Fin 2 :=
    Fintype.equivOfCardEq (by simp [hOcc,mul_comm])
  let M (i : I) := (univ : Finset (EdgeCopies k)).filter
    (fun j => ∃ hi : j.1∈N i, (φ j.1 ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).1=j.2)
  have hmem (i : I) (j : EdgeCopies k) :
      j∈M i ↔ ∃ hi : j.1∈N i, (φ j.1 ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).1=j.2 := by
    simp [M]
  refine ⟨M,?_,?_⟩
  · intro i v
    have hCopied : LooplessActive (copyGraph G k) allOneWeight := fun j _ => hL j.1 Nat.zero_lt_one
    rw [degreeAt_incident_card _ hCopied]
    rw [Finset.card_eq_one]
    obtain ⟨e,he,hv,hu⟩ := unique_matched_port G hL (N i) (hN i) v
    let j : EdgeCopies k := ⟨e,(φ e ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩).1⟩
    have hj : j∈((M i).filter (fun j => (copyGraph G k).left j=v ∨ (copyGraph G k).right j=v)) :=
      mem_filter.mpr ⟨(hmem i j).mpr ⟨he,rfl⟩,hv⟩
    refine ⟨j,?_⟩
    ext f
    constructor
    · intro hf
      have hf' := mem_filter.mp hf
      obtain ⟨he',hf''⟩ := (hmem i f).mp hf'.1
      rcases f with ⟨e',l⟩
      have heeq : e'=e := hu e' he' hf'.2
      subst e'
      apply mem_singleton.mpr
      change (⟨e,l⟩ : EdgeCopies k) = j
      change (φ e ⟨i,mem_filter.mpr ⟨mem_univ _,he'⟩⟩).1=l at hf''
      exact Sigma.ext rfl (heq_of_eq hf''.symm)
    · intro hf
      exact mem_singleton.mp hf ▸ hj
  · rintro ⟨e,j⟩
    let S := (univ : Finset I).filter (fun i => (⟨e,j⟩ : EdgeCopies k)∈M i)
    have hSc : S.card=2 := by
      have hs (i : ↥S) : i.val∈occ e := by
        have hh := (hmem i.val ⟨e,j⟩).mp (mem_filter.mp i.property).2
        exact mem_filter.mpr ⟨mem_univ _,hh.1⟩
      let f : ↥S → Fin 2 := fun i => (φ e ⟨i.val,hs i⟩).2
      have hf (i : ↥S) : (φ e ⟨i.val,hs i⟩).1=j :=
        ((hmem i.val ⟨e,j⟩).mp (mem_filter.mp i.property).2).2
      have hfi : Function.Injective f := by
        intro i i' h
        apply Subtype.ext
        have he := (φ e).injective (Prod.ext ((hf i).trans (hf i').symm) h)
        exact congrArg (fun x : ↥(occ e) => x.val) he
      have hfs : Function.Surjective f := by
        intro t
        let x := (φ e).symm (j,t)
        have hxp := (mem_filter.mp x.property).2
        have hh : (φ e x).1=j := congrArg Prod.fst ((φ e).apply_symm_apply (j,t))
        have hx : x.val∈S :=
          mem_filter.mpr ⟨mem_univ _,(hmem x.val ⟨e,j⟩).mpr ⟨hxp,hh⟩⟩
        exact ⟨⟨x.val,hx⟩,congrArg Prod.snd ((φ e).apply_symm_apply (j,t))⟩
      have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
      simpa using hh
    rw [← hSc]
    exact (card_filter _ _).symm

#print axioms assign_matching_copies

def symmEdges {E : Type} [DecidableEq E] (M C : Finset E) : Finset E := (M\C) ∪ (C\M)

lemma symmEdges_degree {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (M C : Finset E) (v : V) :
    DegreeAt G (symmEdges M C) v + 2*DegreeAt G (M∩C) v =
      DegreeAt G M v+DegreeAt G C v := by
  let f := fun (A : Finset E) (e : E) => if e∈A then (1:ℕ) else 0
  have addD (a b : E → ℕ) :
    halfDegree G (fun e => a e+b e) v = halfDegree G a v+halfDegree G b v := by
    unfold halfDegree
    simp only [ite_add_zero,sum_add_distrib]
    ac_rfl
  have twoD (a : E → ℕ) :
    halfDegree G (fun e => 2*a e) v = 2*halfDegree G a v := by
    unfold halfDegree
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro e _ <;> split <;> simp_all
  have eq : (fun e => f (symmEdges M C) e+2*f (M∩C) e) =
      (fun e => f M e+f C e) := by
    funext e
    by_cases hM : e∈M <;> by_cases hC : e∈C <;> simp [f,symmEdges,hM,hC]
  change halfDegree G (f (symmEdges M C)) v+2*halfDegree G (f (M∩C)) v =
         halfDegree G (f M) v+halfDegree G (f C) v
  rw [← twoD,← addD,← addD,eq]

lemma match_intersection_degree {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (hL : LooplessActive G allOneWeight) (M C : Finset E) (v : V)
    (e : E) (he : e∈M) (hv : G.left e=v ∨ G.right e=v)
    (hu : ∀ f, f∈M → (G.left f=v ∨ G.right f=v) → f=e) :
    DegreeAt G (M∩C) v = if e∈C then 1 else 0 := by
  classical
  rw [degreeAt_incident_card G hL]
  have h : (M∩C).filter (fun f => G.left f=v ∨ G.right f=v) =
      if e∈C then {e} else ∅ := by
    ext f
    by_cases hC : e∈C
    · simp only [if_pos hC,mem_filter,mem_inter,mem_singleton]
      constructor
      · exact fun h => hu f h.1.1 h.2
      · rintro rfl
        exact ⟨⟨he,hC⟩,hv⟩
    · simp only [if_neg hC,mem_filter,mem_inter,notMem_empty,iff_false]
      exact fun h => hC (hu f h.1.1 h.2 ▸ h.1.2)
  rw [h]
  split <;> simp

theorem faithful_rows_yield_matchings {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (r : ℕ) (hr : 2≤r) (hR : RGraph G r)
    (M : Finset E) (hM : PerfectMatching G M) (L : I → Finset E)
    (hL : ∀ i, Circuit G (L i))
    (hcover : ∀ e, (∑ i : I, if e∈L i then 1 else 0) = 2*matchingWeight r M e) :
    ∀ i, PerfectMatching G (symmEdges M (L i)) := by
  classical
  intro i v
  have hLoop := hR.2.1
  obtain ⟨e,he,hv,hu⟩ := unique_matched_port G hLoop M hM v
  let z : I → ℕ := fun i => if e∈L i then 1 else 0
  have hdeg (i : I) : 2*z i ≤ DegreeAt G (L i) v := by
    by_cases hx : e∈L i
    · have hd : 0<DegreeAt G (L i) v := by
        rw [degreeAt_incident_card G hLoop]
        exact card_pos.mpr ⟨e,mem_filter.mpr ⟨hx,hv⟩⟩
      rcases (hL i).2.1 v with h|h <;> simp [z,hx,h] at hd ⊢
    · simp [z,hx]
  have hZd : ∑ i : I, 2*z i = 4*(r-1) := by
    rw [← Finset.mul_sum]
    change 2*(∑ i : I, if e∈L i then 1 else 0)=_
    rw [hcover,matchingWeight,if_pos he]
    ring
  have hD : ∑ i : I, DegreeAt G (L i) v = 4*(r-1) := by
    rw [cover_degree_sum G L _ hcover,matching_degree_formula G r M hr v,hR.2.2.1 v,hM v,mul_one]
    omega
  have hS : ∑ i : I, (DegreeAt G (L i) v-2*z i) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hdeg i),hZd,hD,Nat.sub_self]
  have h0 : DegreeAt G (L i) v-2*z i = 0 := by
    have h := Finset.single_le_sum (f:=fun i => DegreeAt G (L i) v-2*z i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hP := symmEdges_degree G M (L i) v
  have hi := match_intersection_degree G hLoop M (L i) v e he hv hu
  change DegreeAt G (M∩L i) v=z i at hi
  rw [hi,hM v] at hP
  have hx := hdeg i
  omega

#print axioms faithful_rows_yield_matchings

def doubleCoverMatchings {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (q : ℕ) : Prop :=
  ∃ L : Fin (2*q) → Finset E, (∀ i, PerfectMatching G (L i)) ∧
    ∀ e : E, (∑ i : Fin (2*q), if e∈L i then 1 else 0)=2

def padMultiplicity {E : Type} [DecidableEq E] (M : Finset E) (t : ℕ) (e : E) : ℕ :=
  if e∈M then t+1 else 1

def EventualMatchingPadding : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (r : ℕ) (M : Finset E), RGraph G r → PerfectMatching G M →
    ∃ T : ℕ, ∀ t≥T, doubleCoverMatchings (copyGraph G (padMultiplicity M t)) (r+t)

theorem faithful_implies_eventual_padding : EvenHalfStatement → EventualMatchingPadding := by
  classical
  intro h V E _ _ _ _ G r M hR hM
  have hLoop := hR.2.1
  have hc :
      ∃ n : ℕ, ∃ N : Fin n → Finset E, (∀ i, PerfectMatching G (N i)) ∧
        (M.Nonempty → 2*(r-1)≤n) ∧ ∀ e, (∑ i : Fin n, if e∈N i then 1 else 0) =
          if e∈M then n-2*(r-1) else 2 := by
    by_cases h₁ : r=1
    · have hu : PerfectMatching G (univ : Finset E) := by
        intro v
        simpa [DegreeAt,allOneWeight,h₁] using (show halfDegree G (fun _ : E => 1) v=r from hR.2.2.1 v)
      have hA (e : E) : e∈M := by
        obtain ⟨f,hf,hfv,hfu⟩ := unique_matched_port G hLoop M hM (G.left e)
        obtain ⟨a,ha,hav,hau⟩ := unique_matched_port G hLoop univ hu (G.left e)
        have he : e=a := hau e (mem_univ _) (Or.inl rfl)
        have hf' : f=a := hau f (mem_univ _) hfv
        rw [he,←hf']
        exact hf
      refine ⟨0,fun _ => M,fun _ => hM,(fun _ => by simp [h₁]),?_⟩
      intro e
      simp [hA e]
    · have hr : 2≤r := by have := hR.1; omega
      obtain ⟨n,L,hL,hcount⟩ := h V E G (matchingWeight r M)
        (parity_matching_weight_balanced G r hr hR M hM) (matching_weight_even G r hr hR M hM)
      refine ⟨n,fun i => symmEdges M (L i),faithful_rows_yield_matchings G r hr hR M hM L hL hcount,?_,?_⟩
      · rintro ⟨e,he⟩
        have hh : (∑ i : Fin n, if e∈L i then (1:ℕ) else 0) ≤ ∑ _i : Fin n, (1:ℕ) :=
          sum_le_sum (fun i _ => by split <;> simp)
        simpa [hcount,matchingWeight,he] using hh
      · intro e
        by_cases he : e∈M
        · simp only [if_pos he]
          have hh (i : Fin n) :
              (if e∈symmEdges M (L i) then 1 else 0) +
                (if e∈L i then 1 else 0) = 1 := by
            by_cases hi : e∈L i <;> simp [symmEdges,he,hi]
          have hS := Finset.sum_congr (rfl : (univ : Finset (Fin n))=univ) (fun i _ => hh i)
          rw [sum_add_distrib,hcount,matchingWeight,if_pos he] at hS
          have hN : (∑ i : Fin n, (1:ℕ))=n := by simp
          rw [hN] at hS
          omega
        · have hh (i : Fin n) : (if e∈symmEdges M (L i) then 1 else 0) =
                (if e∈L i then 1 else 0 : ℕ) := by
            by_cases hi : e∈L i <;> simp [symmEdges,he,hi]
          rw [if_neg he]
          simp_rw [hh]
          rw [hcount,matchingWeight,if_neg he,mul_one]
  obtain ⟨n,N,hN,hLow,hc⟩ := hc
  use n
  intro t ht
  let l := 2*(r+t)-n
  have hnl : n+l=2*(r+t) := by dsimp [l]; omega
  let I := Fin n ⊕ Fin l
  let P : I → Finset E := Sum.elim N (fun _ => M)
  have hP (i : I) : PerfectMatching G (P i) := by
    cases i with
    | inl i => exact hN i
    | inr _ => exact hM
  let k := padMultiplicity M t
  have hPcount (e : E) : (∑ i : I, if e∈P i then 1 else 0) = 2*k e := by
    rw [Fintype.sum_sum_type]
    change (∑ i : Fin n, if e∈N i then 1 else 0)+(∑ _i : Fin l, if e∈M then 1 else 0)=_
    rw [hc]
    by_cases he : e∈M
    · have hs : 2*(r-1)≤n := hLow ⟨e,he⟩
      rw [if_pos he]
      have hcnt : (∑ _i : Fin l, (if e∈M then 1 else 0 : ℕ))=l := by simp [he]
      rw [hcnt]
      have hk : k e = t+1 := by simp [k,padMultiplicity,he]
      rw [hk]
      have hp := hR.1
      omega
    · simp [he,k,padMultiplicity]
  obtain ⟨Rows,hRows,hC⟩ := assign_matching_copies G k hLoop P hP hPcount
  let j : I ≃ Fin (2*(r+t)) := finSumFinEquiv.trans (finCongr hnl)
  refine ⟨Rows ∘ j.symm,fun i => hRows (j.symm i),?_⟩
  intro e
  exact (j.symm.sum_comp (fun i : I => if e ∈ Rows i then (1:ℕ) else 0)).trans (hC e)

#print axioms faithful_implies_eventual_padding

abbrev PositiveLabel {E : Type} (w : E → ℕ) := {e : E // 0<w e}

def positiveGraph {V E : Type} (G : Multi V E) (w : E → ℕ) : Multi V (PositiveLabel w) :=
  ⟨G.left ∘ Subtype.val,G.right ∘ Subtype.val⟩

lemma sum_positive_labels {E : Type} [Fintype E] (w g : E → ℕ)
    (h : ∀ e, w e=0 → g e=0) :
    (∑ e : PositiveLabel w, g e.val) = ∑ e : E, g e := by
  classical
  let S := (univ : Finset E).filter (fun e => 0<w e)
  have hh : ∀ e : E, e∈S ↔ 0<w e := by simp [S]
  rw [← Finset.sum_subtype S hh]
  exact sum_subset (subset_univ _) (fun e _ he => h e (by have hn : ¬0<w e := mt (hh e).mpr he; omega))

lemma cut_positive_labels {V E : Type} [Fintype E] (G : Multi V E) (w : E → ℕ) (S : Shore V) :
    cut (positiveGraph G w) (fun e => w e.val) S = cut G w S := by
  unfold cut
  change (∑ e : PositiveLabel w, (if crossing G S e.val then w e.val else 0)) = _
  exact sum_positive_labels w (fun e => if crossing G S e then w e else 0) (fun e he => by simp [he])

lemma degree_positive_labels {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) :
    halfDegree (positiveGraph G w) (fun e => w e.val) v = halfDegree G w v := by
  unfold halfDegree
  change ((∑ e : PositiveLabel w, if G.left e.val=v then w e.val else 0) +
    (∑ e : PositiveLabel w, if G.right e.val=v then w e.val else 0)) = _
  rw [sum_positive_labels w (fun e => if G.left e=v then w e else 0) (fun e he => by simp [he]),
    sum_positive_labels w (fun e => if G.right e=v then w e else 0) (fun e he => by simp [he])]

lemma active_degree_positive_labels {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) :
    activeDegree (positiveGraph G w) (fun e => w e.val) v = activeDegree G w v := by
  unfold activeDegree halfDegree
  change ((∑ e : PositiveLabel w, if G.left e.val=v then (if 0<w e.val then 1 else 0) else 0) +
    (∑ e : PositiveLabel w, if G.right e.val=v then (if 0<w e.val then 1 else 0) else 0)) = _
  rw [sum_positive_labels w (fun e => if G.left e=v then (if 0<w e then 1 else 0) else 0) (fun e he => by simp [he]),
    sum_positive_labels w (fun e => if G.right e=v then (if 0<w e then 1 else 0) else 0) (fun e he => by simp [he])]

lemma tight_positive_labels {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) :
    TightAt (positiveGraph G w) (fun e => w e.val) v ↔ TightAt G w v := by
  constructor
  · rintro ⟨e,hp,hi,he⟩
    exact ⟨e.val,hp,hi,he.trans (degree_positive_labels G w v)⟩
  · rintro ⟨e,hp,hi,he⟩
    exact ⟨⟨e,hp⟩,hp,hi,he.trans (degree_positive_labels G w v).symm⟩

lemma unit_positive_labels {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) :
    UnitAt (positiveGraph G w) (fun e => w e.val) v ↔ UnitAt G w v := by
  constructor
  · intro h e he hi
    exact h ⟨e,he⟩ he hi
  · intro h e he hi
    exact h e.val he hi

lemma good_positive_labels {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (w : E → ℕ) (v : V) :
    GoodAt (positiveGraph G w) (fun e => w e.val) v ↔ GoodAt G w v := by
  unfold GoodAt
  rw [active_degree_positive_labels,tight_positive_labels,unit_positive_labels]

lemma positive_lift_cover (d : CircuitDecompositionInput)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ)
    (h : FaithfulCover (positiveGraph G w) (fun e => w e.val)) :
    FaithfulCover G w := by
  classical
  obtain ⟨n,L,hL,hcount⟩ := h
  let f : PositiveLabel w → Option E := fun e => some e.val
  have hm : GraphMorphism (positiveGraph G w) G id f := by
    constructor
    · intro e he; simp [f] at he
    · intro e x h
      have hh : e.val=x := Option.some.inj h
      subst x
      exact ⟨rfl,rfl⟩
  have hi {e e' : PositiveLabel w} {a : E} (he : f e=some a) (he' : f e'=some a) : e=e' :=
    Subtype.ext (Option.some.inj (he.trans he'.symm))
  have hp (i : Fin n) : Eulerian G (projectedEdges f (L i)) :=
    eulerian_project hm hi (circuit_eulerian (positiveGraph G w) (hL i))
  have hex (i : Fin n) := d V E G (projectedEdges f (L i)) (hp i)
  choose m J hJ heJ using hex
  let I := Σ i : Fin n, Fin (m i)
  let j : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I,(fun i => J (j.symm i).1 (j.symm i).2),
    (fun i => hJ (j.symm i).1 (j.symm i).2),?_⟩
  intro e
  calc
    _ = ∑ ij : I, (if e ∈ J ij.1 ij.2 then 1 else 0) := j.symm.sum_comp _
    _ = ∑ i : Fin n, ∑ a : Fin (m i), (if e∈J i a then 1 else 0) := Fintype.sum_sigma _
    _ = ∑ i : Fin n, (if e∈projectedEdges f (L i) then 1 else 0) := by
      exact sum_congr rfl (fun i _ => heJ i e)
    _ = 2*w e := by
      by_cases he : 0<w e
      · have hmem (i : Fin n) : e∈projectedEdges f (L i) ↔ (⟨e,he⟩ : PositiveLabel w)∈L i := by
          rw [mem_projectedEdges]
          constructor
          · rintro ⟨x,hx,hx'⟩
            exact (Subtype.ext (Option.some.inj hx') : x=⟨e,he⟩) ▸ hx
          · intro hx; exact ⟨_,hx,rfl⟩
        simp_rw [hmem]
        exact hcount ⟨e,he⟩
      · have hn (i : Fin n) : e∉projectedEdges f (L i) := by
          rw [mem_projectedEdges]
          rintro ⟨x,_,hx⟩
          exact he (Option.some.inj hx ▸ x.property)
        have hz : w e=0 := by omega
        simp [hn,hz]

#print axioms positive_lift_cover

def RestrictedFaithfulPositive : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), (∀ e, 0<w e) → CutBalanced G w → LooplessActive G w →
    SubcubicActive G w → (∀ v : V, GoodAt G w v) → FaithfulCover G w

def RestrictedEvenHalfPositive : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ), (∀ e, 0<w e) → CutBalanced G w → LooplessActive G w →
    SubcubicActive G w → ParityWeighted G w →
    (∀ v, activeDegree G w v=3 → TightAt G w v) → FaithfulCover G w

theorem seymour_cubic_normal_form (d : CircuitDecompositionInput) (c : CircuitConeInput) :
    (FaithfulStatement ↔ RestrictedFaithfulPositive) ∧
    (EvenHalfStatement ↔ RestrictedEvenHalfPositive) := by
  have normal := seymour_cubic_normal_form_active d c
  constructor
  · constructor
    · intro h V E _ _ _ _ G w _ hB _ _ _
      exact h V E G w hB
    · intro h
      apply normal.1.mpr
      intro V E _ _ _ _ G w hC hL hS hG
      apply positive_lift_cover d G w
      apply h V (PositiveLabel w) (positiveGraph G w) (fun e => w e.val)
      · exact fun e => e.property
      · intro x e he
        rw [cut_positive_labels]
        exact hC x e.val he
      · intro e he; exact hL e.val he
      · intro v; rw [active_degree_positive_labels]; exact hS v
      · intro v; exact (good_positive_labels G w v).mpr (hG v)
  · constructor
    · intro h V E _ _ _ _ G w _ hB _ _ hE _
      exact h V E G w hB hE
    · intro h
      apply normal.2.mpr
      intro V E _ _ _ _ G w hC hL hS hE hT
      apply positive_lift_cover d G w
      apply h V (PositiveLabel w) (positiveGraph G w) (fun e => w e.val)
      · exact fun e => e.property
      · intro x e he
        rw [cut_positive_labels]
        exact hC x e.val he
      · intro e he; exact hL e.val he
      · intro v; rw [active_degree_positive_labels]; exact hS v
      · intro v; rw [degree_positive_labels]; exact hE v
      · intro v hv
        exact (tight_positive_labels G w v).mpr (hT v ((active_degree_positive_labels G w v).symm.trans hv))

#print axioms seymour_cubic_normal_form

end OSP.Seymour
