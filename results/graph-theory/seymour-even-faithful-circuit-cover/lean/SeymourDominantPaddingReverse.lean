import SeymourPaddingForward
namespace OSP.Seymour
open Finset
variable {V E F I : Type} [Fintype V] [Fintype E] [Fintype F] [Fintype I]
 [DecidableEq V] [DecidableEq E] [DecidableEq F]

lemma matching_map_inj (G : Multi V E) (H : Multi V F) (p : F → E)
 (hl : ∀ f, H.left f = G.left (p f)) (hH : LooplessActive H allOneWeight)
 (A : Finset F) (hA : PerfectMatching H A) : Set.InjOn p ↑A := by
 intro f hf g hg hfg
 obtain ⟨k,hk,hkv,hu⟩ := unique_matched_port H hH A hA (H.left f)
 have h1 := hu f hf (Or.inl rfl)
 have h2 := hu g hg (Or.inl (by rw [hl,hl,hfg]))
 exact h1.trans h2.symm

lemma matching_map (G : Multi V E) (H : Multi V F) (p : F → E)
 (hl : ∀ f, H.left f = G.left (p f)) (hr : ∀ f, H.right f = G.right (p f))
 (hG : LooplessActive G allOneWeight) (hH : LooplessActive H allOneWeight)
 (A : Finset F) (hA : PerfectMatching H A) : PerfectMatching G (A.image p) := by
 classical
 intro v
 rw [degreeAt_incident_card _ hG,←hA v,degreeAt_incident_card _ hH]
 have hh : (A.image p).filter (fun e => G.left e=v ∨ G.right e=v) =
     (A.filter (fun f => H.left f=v ∨ H.right f=v)).image p := by
   ext e
   simp only [mem_filter,mem_image]
   constructor
   · rintro ⟨⟨f,hf,rfl⟩,hh⟩
     exact ⟨f,⟨hf,by simpa only [hl,hr] using hh⟩,rfl⟩
   · rintro ⟨f,⟨hf,hv⟩,rfl⟩
     exact ⟨⟨f,hf,rfl⟩,by simpa only [hl,hr] using hv⟩
 rw [hh,card_image_of_injOn]
 intro f hf g hg hh
 exact matching_map_inj G H p hl hH A hA (mem_filter.mp hf).1 (mem_filter.mp hg).1 hh

lemma matching_map_count (G : Multi V E) (H : Multi V F) (p : F → E)
 (hl : ∀ f, H.left f = G.left (p f)) (hH : LooplessActive H allOneWeight)
 (A : I → Finset F) (hA : ∀ i, PerfectMatching H (A i))
 (hcount : ∀ f, (∑ i : I, if f∈A i then (1:ℕ) else 0)=2) (e : E) :
 (∑ i : I, if e∈(A i).image p then (1:ℕ) else 0) = 2*((univ : Finset F).filter (fun f => p f=e)).card := by
 classical
 have hrow (i : I) : (if e∈(A i).image p then (1:ℕ) else 0) =
     ∑ f : F, if p f=e then (if f∈A i then 1 else 0) else 0 := by
   by_cases h : e∈(A i).image p
   · obtain ⟨f,hf,hfe⟩ := mem_image.mp h
     rw [if_pos h,Finset.sum_eq_single f]
     · simp [hf,hfe]
     · intro g hg hgf
       by_cases hge : p g=e
       · have hng : g∉A i := fun hgi => hgf (matching_map_inj G H p hl hH (A i) (hA i) hgi hf (hge.trans hfe.symm))
         simp [hng]
       · simp [hge]
     · simp
   · rw [if_neg h]
     symm
     apply sum_eq_zero
     intro f _
     by_cases hf : p f=e
     · have hh : f∉A i := fun hm => h (mem_image.mpr ⟨f,hm,hf⟩)
       simp [hh]
     · simp [hf]
 simp_rw [hrow]
 rw [sum_comm]
 calc
   _ = ∑ f : F, if p f=e then (2:ℕ) else 0 := by
     apply sum_congr rfl
     intro f _
     by_cases hf : p f=e <;> simp [hf,hcount]
   _ = _ := by rw [←sum_filter,sum_const]; simp [nsmul_eq_mul, mul_comm]


def DominantMatching {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) : Prop :=
  PerfectMatching G M ∧ ∀ e∈M, ∀ v, (G.left e=v ∨ G.right e=v) → halfDegree G w v=2*w e

def regularizingCopies {E : Type} [DecidableEq E] (w : E → ℕ) (M : Finset E) (R : ℕ) :
    E → ℕ := fun e => if e∈M then R-w e else w e

lemma cut_all_copies {V E : Type} [Fintype E]
    (G : Multi V E) (k : E → ℕ) (S : Shore V) :
    cut (copyGraph G k) allOneWeight S = cut G k S := by
  unfold cut
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  change (∑ j : Fin (k e), if crossing G S e then allOneWeight (⟨e,j⟩ : EdgeCopies k) else 0) = _
  cases h : crossing G S e <;> simp [h,allOneWeight]

lemma degree_all_copies {V E : Type} [Fintype E] [DecidableEq V]
    (G : Multi V E) (k : E → ℕ) (v : V) :
    halfDegree (copyGraph G k) allOneWeight v = halfDegree G k v := by
  unfold halfDegree
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  congr 1
  · apply sum_congr rfl
    intro e _
    change (∑ j : Fin (k e), if G.left e=v then allOneWeight (⟨e,j⟩ : EdgeCopies k) else 0) = _
    by_cases h : G.left e=v <;> simp [h,allOneWeight]
  · apply sum_congr rfl
    intro e _
    change (∑ j : Fin (k e), if G.right e=v then allOneWeight (⟨e,j⟩ : EdgeCopies k) else 0) = _
    by_cases h : G.right e=v <;> simp [h,allOneWeight]

lemma regularizing_degree {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) (R : ℕ)
    (hL : LooplessActive G allOneWeight) (hM : DominantMatching G w M)
    (hmax : ∀ e, w e≤R) :
    ∀ v, halfDegree G (regularizingCopies w M R) v=R := by
  intro v
  obtain ⟨e,he,hv,hu⟩ := unique_matched_port G hL M hM.1 v
  let k := regularizingCopies w M R
  let f := fun z => if z=e then 1 else 0
  have hcount : halfDegree G f v=1 := by
    have hF : f=(fun g => if g∈({e}:Finset E) then 1 else 0) := by funext g; simp [f]
    rw [hF]
    change DegreeAt G {e} v=1
    rw [degreeAt_incident_card G hL,Finset.filter_singleton,if_pos hv,Finset.card_singleton]
  have hwNew : halfDegree G k v + (2*w e)*halfDegree G f v =
      halfDegree G w v + R*halfDegree G f v := by
    have aux (a : E → V) (ha : ∀ g, a g=v → G.left g=v ∨ G.right g=v) :
        (∑ g : E, if a g=v then k g else 0) +
          (2*w e)*(∑ g : E, if a g=v then f g else 0) =
        (∑ g : E, if a g=v then w g else 0) +
          R*(∑ g : E, if a g=v then f g else 0) := by
      rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro g _
      by_cases hv' : a g=v
      · by_cases hm' : g∈M
        · have h := hu g hm' (ha g hv')
          subst g
          simp [hv',f,k,regularizingCopies,he]
          have h := hmax e
          omega
        · have hh : g≠e := fun h => hm' (h.symm ▸ he)
          simp [hv',f,k,regularizingCopies,hm',hh]
      · simp [hv']
    unfold halfDegree
    rw [mul_add,mul_add]
    have h₁ := aux G.left (fun _ h => Or.inl h)
    have h₂ := aux G.right (fun _ h => Or.inr h)
    omega
  have hdeg := hM.2 e he v hv
  rw [hcount] at hwNew
  change halfDegree G k v=R
  omega

#print axioms regularizing_degree

def matchingPart {E : Type} [DecidableEq E] (w : E → ℕ) (M : Finset E) : E → ℕ :=
  fun e => if e∈M then w e else 0

def followerPart {E : Type} [DecidableEq E] (w : E → ℕ) (M : Finset E) : E → ℕ :=
  fun e => if e∈M then 0 else w e

lemma cut_part_formula {V E : Type} [Fintype E] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) (S : Shore V) :
    cut G w S = cut G (matchingPart w M) S + cut G (followerPart w M) S := by
  unfold cut
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hm : e∈M <;> cases crossing G S e <;> simp [matchingPart,followerPart,hm]

lemma regularizing_cut_formula {V E : Type} [Fintype E] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) (R : ℕ) (S : Shore V)
    (hc : ∀ e, w e≤R) :
    cut G (regularizingCopies w M R) S + cut G (matchingPart w M) S =
      R*cut G (matchingPart allOneWeight M) S+cut G (followerPart w M) S := by
  unfold cut
  rw [Finset.mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h := hc e
  by_cases hm : e∈M <;> cases crossing G S e <;>
    simp [regularizingCopies,matchingPart,followerPart,allOneWeight,hm] <;> omega

lemma single_matching_cross {V E : Type} [Fintype E] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) (S : Shore V)
    (hc : cut G (matchingPart allOneWeight M) S=1) :
    ∃ e∈M, crossing G S e=true ∧ cut G (matchingPart w M) S=w e := by
  classical
  change cut G (fun e => if e∈M then 1 else 0) S=1 at hc
  rw [cut_indicator_eq_card] at hc
  obtain ⟨e,he⟩ := card_eq_one.mp hc
  have hp : e∈M.filter (fun e => crossing G S e=true) := he.symm ▸ mem_singleton_self e
  refine ⟨e,(mem_filter.mp hp).1,(mem_filter.mp hp).2,?_⟩
  have hf : cut G (matchingPart w M) S = ∑ x ∈ M.filter (fun e => crossing G S e=true), w x := by
    unfold cut
    rw [sum_filter]
    have hs := sum_filter (s:=(univ : Finset E)) (p:=fun e => e∈M)
      (f:=fun e => if crossing G S e then w e else 0)
    have hE : (univ : Finset E).filter (fun e => e∈M)=M := by ext; simp
    rw [hE] at hs
    rw [hs]
    apply sum_congr rfl
    intro g _
    by_cases hm : g∈M <;> cases crossing G S g <;> simp [matchingPart,hm]
  rw [hf,he,sum_singleton]

theorem regularized_rgraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (w : E → ℕ) (M : Finset E) (B : ℕ) (hB : 0<B)
    (hL : LooplessActive G allOneWeight) (hM : DominantMatching G w M)
    (hC : CutBalanced G w) (hmax : ∀ e, w e ≤ B) :
    RGraph (copyGraph G (regularizingCopies w M (2*B))) (2*B) := by
  let R := 2*B
  let k := regularizingCopies w M R
  have hR : 0<R := by dsimp [R]; omega
  have hM' (e : E) : w e≤R := by have := hmax e; dsimp [R]; omega
  refine ⟨hR,(fun e _ => hL e.1 Nat.zero_lt_one),?_,?_⟩
  · intro v
    rw [degree_all_copies]
    exact regularizing_degree G w M R hL hM hM' v
  · intro S hS
    rw [cut_all_copies]
    change R≤cut G k S
    let m := cut G (matchingPart allOneWeight M) S
    have hm : m%2=1 := by
      have h := regular_cut_parity G (matchingPart allOneWeight M) 1 hM.1 S
      rw [mul_one,hS] at h
      exact h
    by_cases h₁ : m=1
    · obtain ⟨e,he,heS,hcut⟩ := single_matching_cross G w M S h₁
      have hcross := hC S e heS
      rw [cut_part_formula G w M S,hcut] at hcross
      have hf := regularizing_cut_formula G w M R S hM'
      change cut G k S+_ = R*m+_ at hf
      rw [hcut,h₁,mul_one] at hf
      omega
    · have hp : 2≤m := by omega
      have hq : B*m ≤ cut G k S := by
        unfold m cut
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro e _
        by_cases he : e∈M
        · have h := hmax e
          cases crossing G S e <;> simp [k,regularizingCopies,matchingPart,allOneWeight,he,R] <;> omega
        · simp [matchingPart,he]
      have hh := Nat.mul_le_mul_left B hp
      change 2*B≤cut G k S
      omega

#print axioms regularized_rgraph


noncomputable def mainCopies {E : Type} [Fintype E] [DecidableEq E]
    (k : E → ℕ) (M : Finset E) : Finset (EdgeCopies k) :=
  univ.filter fun f => f.1∈M ∧ f.2.val=0

lemma main_copy_select_sum (E : Type) [Fintype E] [DecidableEq E] (k : E → ℕ)
    (M : Finset E) (hk : ∀ e∈M, 0<k e) (e : E) :
    (∑ j : Fin (k e), if (⟨e,j⟩ : EdgeCopies k)∈mainCopies k M then (1:ℕ) else 0) =
      if e∈M then 1 else 0 := by
  classical
  by_cases he : e∈M
  · let z : Fin (k e) := ⟨0,hk e he⟩
    rw [if_pos he,Finset.sum_eq_single z]
    · simp [mainCopies,he,z]
    · intro j _ h
      have hj : j.val≠0 := fun hf => h (Fin.ext hf)
      simp [mainCopies,he,hj]
    · simp
  · simp [mainCopies,he]

lemma main_copy_matching (G : Multi V E) (M : Finset E) (k : E → ℕ)
    (hk : ∀ e∈M, 0<k e) (hM : PerfectMatching G M) :
    PerfectMatching (copyGraph G k) (mainCopies k M) := by
  classical
  intro v
  rw [←hM v]
  unfold DegreeAt halfDegree
  have h (p : E→V) :
      (∑ f : EdgeCopies k, if p f.1=v then (if f∈mainCopies k M then 1 else 0) else 0) =
      ∑ e : E, if p e=v then (if e∈M then 1 else 0) else 0 := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro e _
    by_cases hh : p e=v
    · simp only [hh,if_true]
      exact main_copy_select_sum E k M hk e
    · simp [hh]
  exact congrArg₂ Nat.add (h G.left) (h G.right)

lemma main_copy_padded_count (E : Type) [Fintype E] [DecidableEq E]
    (M : Finset E) (k : E → ℕ) (hk : ∀ e∈M, 0<k e) (t : ℕ) (e : E) :
    ((univ : Finset (EdgeCopies (padMultiplicity (mainCopies k M) t))).filter
      (fun f => f.1.1=e)).card = k e + (if e∈M then t else 0) := by
  classical
  have hz : ((univ : Finset (EdgeCopies (padMultiplicity (mainCopies k M) t))).filter
      (fun f => f.1.1=e)).card =
      ∑ f : EdgeCopies (padMultiplicity (mainCopies k M) t), if f.1.1=e then (1:ℕ) else 0 := by
    rw [←Finset.sum_filter,Finset.card_eq_sum_ones]
  rw [hz,Fintype.sum_sigma,Fintype.sum_sigma]
  rw [Finset.sum_eq_single e]
  · have hk1 (j : Fin (k e)) :
        padMultiplicity (mainCopies k M) t ⟨e,j⟩ =
          1+t*(if (⟨e,j⟩ : EdgeCopies k)∈mainCopies k M then 1 else 0) := by
      unfold padMultiplicity
      split <;> simp [Nat.add_comm]
    simp only [if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp only [nsmul_eq_mul,mul_one,Nat.cast_id]
    simp_rw [hk1]
    rw [sum_add_distrib,←Finset.mul_sum,main_copy_select_sum E k M hk e]
    by_cases he : e∈M <;> simp [he]
  · intro f _ hf
    simp [hf]
  · simp


lemma eulerian_rows_to_cover (dec : CircuitDecompositionInput) (G : Multi V E)
    (w : E→ℕ) (A : I→Finset E) (hA : ∀ i, Eulerian G (A i))
    (hc : ∀ e, (∑ i : I, if e∈A i then (1:ℕ) else 0)=2*w e) :
    FaithfulCover G w := by
  classical
  choose m J hJ heJ using (fun i : I => dec V E G (A i) (hA i))
  let ι := Σ i : I, Fin (m i)
  let b : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι,(fun j => J (b.symm j).1 (b.symm j).2),
    (fun j => hJ (b.symm j).1 (b.symm j).2),?_⟩
  intro e
  calc
    _ = ∑ ij : ι, (if e∈J ij.1 ij.2 then 1 else 0) := b.symm.sum_comp _
    _ = ∑ i : I, ∑ j : Fin (m i), (if e∈J i j then 1 else 0) := Fintype.sum_sigma _
    _ = ∑ i : I, (if e∈A i then 1 else 0) := sum_congr rfl (fun i _ => heJ i e)
    _ = _ := hc e

theorem dominant_from_eventual_padding (dec : CircuitDecompositionInput)
    (hpad : EventualMatchingPadding) (G : Multi V E)
    (w : E→ℕ) (M : Finset E) (hG : LooplessActive G allOneWeight)
    (hM : DominantMatching G w M) (hc : CutBalanced G w) : FaithfulCover G w := by
  classical
  let B : ℕ := 1+∑ e : E, w e
  have hB : 0<B := by dsimp [B]; omega
  have hw (e : E) : w e≤B := by
    have hh := Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ e)
    dsimp [B]
    omega
  let R := 2*B
  let k := regularizingCopies w M R
  let K := copyGraph G k
  have hk (e : E) (he : e∈M) : 0<k e := by
    have hh := hw e
    simp only [k,regularizingCopies,if_pos he,R]
    omega
  let Q := mainCopies k M
  have hK : RGraph K R := regularized_rgraph G w M B hB hG hM hc hw
  have hQ : PerfectMatching K Q := main_copy_matching G M k hk hM.1
  obtain ⟨t,ht⟩ := hpad V (EdgeCopies k) K R Q hK hQ
  obtain ⟨L,hL,hcov⟩ := ht t le_rfl
  let H := copyGraph K (padMultiplicity Q t)
  let p : EdgeCopies (padMultiplicity Q t) → E := fun f => f.1.1
  have hl (f : EdgeCopies (padMultiplicity Q t)) : H.left f=G.left (p f) := rfl
  have hr (f : EdgeCopies (padMultiplicity Q t)) : H.right f=G.right (p f) := rfl
  have hH : LooplessActive H allOneWeight := by
    intro f _
    rw [hl,hr]
    exact hG (p f) Nat.zero_lt_one
  let N := fun i => (L i).image p
  have hN (i) : PerfectMatching G (N i) := matching_map G H p hl hr hG hH (L i) (hL i)
  have hNc (e : E) :
      (∑ i : Fin (2*(R+t)), if e∈N i then (1:ℕ) else 0) = 2*(k e+if e∈M then t else 0) := by
    have h := matching_map_count G H p hl hH L hL hcov e
    rw [main_copy_padded_count E M k hk t e] at h
    exact h
  apply eulerian_rows_to_cover dec G w (fun i => symmEdges M (N i))
  · intro i v
    have h := symmEdges_degree G M (N i) v
    rw [hM.1 v,hN i v] at h
    omega
  · intro e
    by_cases he : e∈M
    · have hh (i : Fin (2*(R+t))) :
          (if e∈symmEdges M (N i) then (1:ℕ) else 0)+(if e∈N i then 1 else 0)=1 := by
        by_cases hi : e∈N i <;> simp [symmEdges,he,hi]
      have h := sum_congr (rfl : (univ : Finset (Fin (2*(R+t))))=univ) (fun i _ => hh i)
      rw [sum_add_distrib,hNc,if_pos he] at h
      have hcard : (∑ _ : Fin (2*(R+t)), (1:ℕ))=2*(R+t) := by simp
      rw [hcard] at h
      have he' : k e=R-w e := by simp [k,regularizingCopies,he]
      rw [he'] at h
      have hsmall := hw e
      have hsmallR : w e≤R := by dsimp [R]; omega
      omega
    · have hh (i : Fin (2*(R+t))) :
          (if e∈symmEdges M (N i) then (1:ℕ) else 0)=(if e∈N i then 1 else 0) := by
        by_cases hi : e∈N i <;> simp [symmEdges,he,hi]
      simp_rw [hh]
      rw [hNc]
      simp [he,k,regularizingCopies]
#print axioms dominant_from_eventual_padding
end OSP.Seymour
