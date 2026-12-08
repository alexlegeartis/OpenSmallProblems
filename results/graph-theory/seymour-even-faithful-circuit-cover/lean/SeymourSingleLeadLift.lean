import SeymourDominantPaddingReverse

namespace OSP.Seymour
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def zeroAt (w : E → ℕ) (a : E) : E → ℕ := fun e => if e=a then 0 else w e

lemma collapse_delete_balanced (G : Multi V E) (w : E → ℕ) (u v : V) (a : E)
    (ha : (G.left a=u ∧ G.right a=v) ∨ (G.left a=v ∧ G.right a=u))
    (h : CutBalanced G w) : CutBalanced (collapse G v u) (zeroAt w a) := by
  classical
  intro S e he
  let T := S ∘ merge v u
  have hcross (x : E) : crossing (collapse G v u) S x=crossing G T x := rfl
  have hzero : crossing G T a=false := by
    rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [T,crossing,hl,hr,merge]
  have hf : e ≠ a := by
    rintro rfl
    rw [hcross,hzero] at he
    contradiction
  have hcut : cut (collapse G v u) (zeroAt w a) S = cut G w T := by
    unfold cut
    apply sum_congr rfl
    intro x _
    rw [hcross]
    by_cases hx : x=a
    · subst x
      simp [hzero]
    · simp [zeroAt,hx]
  rw [hcut,zeroAt,if_neg hf]
  exact h T e ((hcross e).symm ▸ he)

lemma collapse_weight_degree (G : Multi V E) (w : E → ℕ) {u v x : V} (huv : u≠v) :
    halfDegree (collapse G v u) w x =
      if x=u then 0 else if x=v then halfDegree G w v+halfDegree G w u else halfDegree G w x := by
  classical
  have h (p : E→V) : (∑ e : E, if merge v u (p e)=x then w e else 0) =
      if x=u then 0 else if x=v then
        (∑ e : E, if p e=v then w e else 0)+(∑ e : E, if p e=u then w e else 0)
      else ∑ e : E, if p e=x then w e else 0 := by
    by_cases hxu : x=u
    · subst x
      rw [if_pos rfl]
      apply sum_eq_zero
      intro e _
      by_cases hm : p e=u <;> simp [merge,hm,Ne.symm huv]
    · rw [if_neg hxu]
      by_cases hxv : x=v
      · subst x
        rw [if_pos rfl,←sum_add_distrib]
        apply sum_congr rfl
        intro e _
        by_cases hm : p e=u <;> simp [merge,hm,huv]
      · rw [if_neg hxv]
        apply sum_congr rfl
        intro e _
        by_cases hm : p e=u
        · simp [merge,hm,Ne.symm hxv,Ne.symm hxu]
        · simp [merge,hm]
  unfold halfDegree
  change ((∑ e : E, if merge v u (G.left e)=x then w e else 0)+
    (∑ e : E, if merge v u (G.right e)=x then w e else 0))=_
  rw [h G.left,h G.right]
  split <;> simp_all
  split <;> omega

lemma halfDegree_insert_weight (G : Multi V E) (w : E→ℕ) (a : E) (x : V) :
    halfDegree G w x = halfDegree G (zeroAt w a) x +
      (if G.left a=x then w a else 0) + (if G.right a=x then w a else 0) := by
  classical
  have h (p : E→V) :
      (∑ e : E, if p e=x then w e else 0) =
        (∑ e : E, if p e=x then zeroAt w a e else 0)+(if p a=x then w a else 0) := by
    have hh : (∑ e : E, if e=a then (if p e=x then w e else 0) else 0) =
        (if p a=x then w a else 0) := by simp
    rw [←hh,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e=a <;> simp [zeroAt,h]
  unfold halfDegree
  rw [h G.left,h G.right]
  omega

lemma collapse_circuit_parity_lift (G : Multi V E) {u v : V} (huv : u≠v) (a : E)
    (ha : (G.left a=u ∧ G.right a=v) ∨ (G.left a=v ∧ G.right a=u))
    (A : Finset E) (haA : a∉A) (h : Eulerian (collapse G v u) A) :
    Eulerian G (if DegreeAt G A u % 2 = 1 then insert a A else A) := by
  classical
  let w (e : E) : ℕ := if e∈A then 1 else 0
  have hpar : (DegreeAt G A v + DegreeAt G A u)%2=0 := by
    have ht := h v
    change (halfDegree (collapse G v u) w v)%2=0 at ht
    rw [collapse_weight_degree G w huv,if_neg huv.symm,if_pos rfl] at ht
    exact ht
  have haway (x : V) (hxu : x≠u) (hxv : x≠v) : DegreeAt G A x % 2 = 0 := by
    have ht := h x
    change (halfDegree (collapse G v u) w x)%2=0 at ht
    rwa [collapse_weight_degree G w huv,if_neg hxu,if_neg hxv] at ht
  have hnew (x : V) : DegreeAt G (insert a A) x = DegreeAt G A x +
        (if G.left a=x then 1 else 0) + (if G.right a=x then 1 else 0) := by
    let w' (e : E) : ℕ := if e∈insert a A then 1 else 0
    have hz : zeroAt w' a = w := by
      funext e
      by_cases hh : e=a <;> simp [zeroAt,w,w',hh,haA]
    change halfDegree G w' x=_
    rw [halfDegree_insert_weight G w' a x,hz]
    have hone : w' a=1 := by simp [w']
    rw [hone]
    rfl
  intro x
  by_cases hp : DegreeAt G A u % 2=1
  · rw [if_pos hp,hnew]
    by_cases hxu : x=u
    · subst x
      rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,huv,huv.symm] <;> omega
    · by_cases hxv : x=v
      · subst x
        rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,huv,huv.symm] <;> omega
      · rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,Ne.symm hxu,Ne.symm hxv,haway x hxu hxv]
  · rw [if_neg hp]
    by_cases hxu : x=u
    · subst x
      omega
    · by_cases hxv : x=v
      · subst x
        omega
      · exact haway x hxu hxv

#print axioms collapse_delete_balanced
#print axioms collapse_circuit_parity_lift


lemma zero_weight_not_used (G : Multi V E) (w : E→ℕ) {n : ℕ}
    (L : Fin n → Finset E) (hc : ∀ e, (∑ i, if e∈L i then (1:ℕ) else 0)=2*w e)
    (e : E) (he : w e=0) (i : Fin n) : e∉L i := by
  intro hi
  have hj := Finset.single_le_sum (f:=fun j : Fin n => if e∈L j then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [if_pos hi,hc,he] at hj
  omega

lemma collapse_lift_cover (dec : CircuitDecompositionInput) (G : Multi V E) (w : E→ℕ)
    {u v : V} (huv : u≠v) (a : E)
    (ha : (G.left a=u ∧ G.right a=v) ∨ (G.left a=v ∧ G.right a=u))
    (htu : halfDegree G w u=2*w a)
    (hbound : ∀ (n : ℕ) (L : Fin n → Finset E),
        (∀ i, Circuit (collapse G v u) (L i)) →
        (∀ e, (∑ i, if e∈L i then (1:ℕ) else 0)=2*zeroAt w a e) →
        ∀ i, DegreeAt G (L i) u≤1)
    (hc : FaithfulCover (collapse G v u) (zeroAt w a)) : FaithfulCover G w := by
  classical
  obtain ⟨n,L,hL,hC⟩ := hc
  let J (i : Fin n) := if DegreeAt G (L i) u %2=1 then insert a (L i) else L i
  have hact (i : Fin n) (e : E) (he : e∈L i) : 0<zeroAt w a e := by
    by_contra! hh
    have hz : zeroAt w a e=0 := by omega
    exact zero_weight_not_used (collapse G v u) (zeroAt w a) L hC e hz i he
  have hna (i : Fin n) : a∉L i := by
    apply zero_weight_not_used (collapse G v u) _ L hC
    simp [zeroAt]
  apply eulerian_rows_to_cover dec G w J
  · intro i
    exact collapse_circuit_parity_lift G huv a ha (L i) (hna i)
      (circuit_eulerian _ (hL i))
  · intro e
    by_cases hea : e=a
    · subst e
      have hbit (i : Fin n) : (if a∈J i then (1:ℕ) else 0)=DegreeAt G (L i) u := by
        have hab := hbound n L hL hC i
        by_cases hh : DegreeAt G (L i) u % 2=1
        · simp [J,hh]
          omega
        · simp [J,hh,hna i]
          omega
      simp_rw [hbit]
      rw [cover_degree_sum G L (zeroAt w a) hC u]
      have hh := halfDegree_insert_weight G w a u
      rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,huv.symm] at hh <;> omega
    · have hbit (i : Fin n) :
          (if e∈J i then (1:ℕ) else 0)=(if e∈L i then 1 else 0) := by
        by_cases hh : DegreeAt G (L i) u %2=1 <;> simp [J,hh,hea]
      simp_rw [hbit]
      rw [hC]
      simp [zeroAt,hea]

#print axioms collapse_lift_cover

lemma degree_edge_le (G : Multi V E) (A : Finset E) (b : E) (v : V)
    (hb : G.left b=v ∨ G.right b=v) (hA : b∈A) : 1≤DegreeAt G A v := by
  classical
  unfold DegreeAt halfDegree
  dsimp only
  rcases hb with hb|hb
  · have hh := Finset.single_le_sum (f:=fun e : E => if G.left e=v then (if e∈A then (1:ℕ) else 0) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ b)
    simp only [hb,hA,if_true] at hh
    omega
  · have hh := Finset.single_le_sum (f:=fun e : E => if G.right e=v then (if e∈A then (1:ℕ) else 0) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ b)
    simp only [hb,hA,if_true] at hh
    omega

lemma all_visits_use_tight_lead (G : Multi V E) (w : E→ℕ) (v : V) (b : E)
    (hb : G.left b=v ∨ G.right b=v) (ht : halfDegree G w v=2*w b)
    {n : ℕ} (A : Fin n → Finset E) (hA : ∀ i, Circuit G (A i))
    (hc : ∀ e, (∑ i, if e∈A i then (1:ℕ) else 0)=2*w e) :
    ∀ i, DegreeAt G (A i) v = if b∈A i then 2 else 0 := by
  classical
  let d (i : Fin n) : ℕ := if b∈A i then 2 else 0
  have hle (i : Fin n) : d i ≤ DegreeAt G (A i) v := by
    by_cases hm : b∈A i
    · have h := degree_edge_le G (A i) b v hb hm
      have hd := (hA i).2.1 v
      simp [d,hm]
      omega
    · simp [d,hm]
  have hsum : (∑ i, DegreeAt G (A i) v) = ∑ i, d i := by
    rw [cover_degree_sum G A w hc v,ht,show (∑ i, d i)=2*(∑ i, if b∈A i then (1:ℕ) else 0) by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hh : b∈A i <;> simp [d,hh],hc b]
  intro i
  change DegreeAt G (A i) v=d i
  have hz : (∑ j, (DegreeAt G (A j) v-d j))=0 := by
    rw [Finset.sum_tsub_distrib _ (fun j _ => hle j),hsum,Nat.sub_self]
  have hh := Finset.single_le_sum (f:=fun j : Fin n => DegreeAt G (A j) v-d j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [hz] at hh
  have h := hle i
  omega

lemma collapse_cover_from_follower
    (dec : CircuitDecompositionInput) (G : Multi V E) (w : E→ℕ)
    {u v : V} (huv : u≠v) (a b : E)
    (ha : (G.left a=u ∧ G.right a=v) ∨ (G.left a=v ∧ G.right a=u))
    (htu : halfDegree G w u=2*w a)
    (hbv : G.left b=v ∨ G.right b=v)
    (htv : halfDegree (collapse G v u) (zeroAt w a) v=2*zeroAt w a b)
    (hc : FaithfulCover (collapse G v u) (zeroAt w a)) : FaithfulCover G w := by
  classical
  apply collapse_lift_cover dec G w huv a ha htu _ hc
  intro n L hL hC i
  have hsum : DegreeAt (collapse G v u) (L i) v=DegreeAt G (L i) v+DegreeAt G (L i) u := by
    change halfDegree (collapse G v u) (fun e => if e∈L i then 1 else 0) v=_
    rw [collapse_weight_degree _ _ huv,if_neg huv.symm,if_pos rfl]
    rfl
  have hb : (collapse G v u).left b=v ∨ (collapse G v u).right b=v := by
    rcases hbv with hh|hh
    · left
      change merge v u (G.left b)=v
      simp [hh,merge,huv.symm]
    · right
      change merge v u (G.right b)=v
      simp [hh,merge,huv.symm]
  have ht := all_visits_use_tight_lead (collapse G v u) (zeroAt w a) v b hb htv L hL hC i
  rw [hsum] at ht
  by_cases hh : b∈L i
  · have h := degree_edge_le G (L i) b v hbv hh
    rw [if_pos hh] at ht
    omega
  · rw [if_neg hh] at ht
    omega

#print axioms collapse_cover_from_follower
end OSP.Seymour
