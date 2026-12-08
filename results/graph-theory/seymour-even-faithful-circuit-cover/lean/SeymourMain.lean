import SeymourSingleLeadLift
namespace OSP.Seymour
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def TightLead (G : Multi V E) (w : E→ℕ) (v : V) (a : E) : Prop :=
  0<w a ∧ (G.left a=v ∨ G.right a=v) ∧ halfDegree G w v=2*w a

def LocallyTight (G : Multi V E) (w : E→ℕ) : Prop :=
  ∀ v, 0<halfDegree G w v → ∃ a, TightLead G w v a

def ParallelAt (G : Multi V E) (u v : V) (a : E) : Prop :=
  (G.left a=u ∧ G.right a=v) ∨ (G.left a=v ∧ G.right a=u)

lemma weight_incident_le_degree (G : Multi V E) (w : E→ℕ) (v : V) (a : E)
    (ha : G.left a=v ∨ G.right a=v) : w a≤halfDegree G w v := by
  classical
  unfold halfDegree
  rcases ha with h|h
  · have hh := Finset.single_le_sum (f:=fun e : E => if G.left e=v then w e else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [if_pos h] at hh
    omega
  · have hh := Finset.single_le_sum (f:=fun e : E => if G.right e=v then w e else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [if_pos h] at hh
    omega

lemma tight_weight_dominates (G : Multi V E) (w : E→ℕ) (u v : V) (huv : u≠v)
    (a : E) (ha : ParallelAt G u v a) (hta : TightLead G w u a)
    (b : E) (hba : b≠a) (hb : G.left b=u ∨ G.right b=u) : w b≤w a := by
  have hs := weight_incident_le_degree G (zeroAt w a) u b hb
  rw [zeroAt,if_neg hba] at hs
  have hh := halfDegree_insert_weight G w a u
  have ht := hta.2.2
  rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,huv.symm] at hh <;> omega

lemma parallel_tight_tie (G : Multi V E) (w : E→ℕ) (u v : V) (huv : u≠v)
    (a b : E) (ha : ParallelAt G u v a) (hb : ParallelAt G u v b)
    (hab : a≠b) (hta : TightLead G w u a) (htb : TightLead G w v b) :
    TightLead G w u b ∧ TightLead G w v a := by
  have hbu : G.left b=u ∨ G.right b=u := by rcases hb with h|h; exact Or.inl h.1; exact Or.inr h.2
  have hav : G.left a=v ∨ G.right a=v := by rcases ha with h|h; exact Or.inr h.2; exact Or.inl h.1
  have hb' : ParallelAt G v u b := hb.elim Or.inr Or.inl
  have hw1 := tight_weight_dominates G w u v huv a ha hta b hab.symm hbu
  have hw2 := tight_weight_dominates G w v u huv.symm b hb' htb a hab hav
  have heq : w a=w b := le_antisymm hw2 hw1
  have hd1 := hta.2.2
  have hd2 := htb.2.2
  constructor
  · exact ⟨htb.1,hbu,by omega⟩
  · exact ⟨hta.1,hav,by omega⟩

lemma pair_shore_degrees (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (S : Shore V) (hS : ∀ x, S x=decide (x=u ∨ x=v)) :
    ShoreHalfDegree G w S=halfDegree G w u+halfDegree G w v := by
  classical
  rw [shore_as_degree_sum]
  have hf (x : V) : (if S x then halfDegree G w x else 0) =
      (if x=u then halfDegree G w u else 0)+(if x=v then halfDegree G w v else 0) := by
    rw [hS]
    by_cases hxu : x=u
    · subst x
      simp [huv]
    · by_cases hxv : x=v
      · subst x
        simp [huv.symm]
      · simp [hxu,hxv]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp

lemma no_extra_parallel_of_crossing_lead (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (a b : E) (ha : ParallelAt G u v a) (hta : TightLead G w u a) (htb : TightLead G w v b)
    (hn : ¬ ParallelAt G u v b) (hL : LooplessActive G w) (hC : CutBalanced G w) :
    ∀ e, ParallelAt G u v e → 0<w e → e=a := by
  classical
  let S : Shore V := fun x => decide (x=u ∨ x=v)
  have hbc : crossing G S b=true := by
    rcases htb.2.1 with hl|hr
    · have hru : G.right b≠u := fun hh => hn (Or.inr ⟨hl,hh⟩)
      have hrv : G.right b≠v := fun hh => hL b htb.1 (hl.trans hh.symm)
      simp [crossing,S,hl,hru,hrv]
    · have hlu : G.left b≠u := fun hh => hn (Or.inl ⟨hh,hr⟩)
      have hlv : G.left b≠v := fun hh => hL b htb.1 (hh.trans hr.symm)
      simp [crossing,S,hr,hlu,hlv]
  have hc := hC S b hbc
  have hd := cut_parity_identity G w S
  rw [pair_shore_degrees G w huv S (fun _ => rfl),hta.2.2,htb.2.2] at hd
  have hcap : innerMass G w S≤w a := by omega
  intro e he hwe
  by_contra! hne
  have hinside (f : E) (hf : ParallelAt G u v f) :
      (if S (G.left f) && S (G.right f) then w f else 0)=w f := by
    rcases hf with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [S,hl,hr]
  have hsum : w a+w e≤innerMass G w S := by
    unfold innerMass
    let f := fun j : E => if S (G.left j) && S (G.right j) then w j else 0
    have hss : ({a,e} : Finset E)⊆univ := subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hss (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hne.symm),Finset.sum_singleton] at hh
    dsimp [f] at hh
    rwa [hinside a ha,hinside e he] at hh
  omega

#print axioms parallel_tight_tie
#print axioms no_extra_parallel_of_crossing_lead

lemma collapse_delete_loopless (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (a : E) (hG : LooplessActive G w)
    (hp : ∀ e, ParallelAt G u v e → 0<w e → e=a) :
    LooplessActive (collapse G v u) (zeroAt w a) := by
  intro e he
  have hne : e≠a := by
    intro h
    simp [zeroAt,h] at he
  rw [zeroAt,if_neg hne] at he
  change merge v u (G.left e) ≠ merge v u (G.right e)
  unfold merge
  by_cases hl : G.left e=u <;> by_cases hr : G.right e=u <;> simp [hl,hr]
  · exact (hG e he) (hl.trans hr.symm) |>.elim
  · intro hv
    exact hne (hp e (Or.inl ⟨hl,hv.symm⟩) he)
  · intro hv
    exact hne (hp e (Or.inr ⟨hv,hr⟩) he)
  · exact hG e he

lemma collapse_delete_degree (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (a : E) (ha : ParallelAt G u v a) (hta : TightLead G w u a) (x : V) :
    halfDegree (collapse G v u) (zeroAt w a) x =
      if x=u then 0 else halfDegree G w x := by
  rw [collapse_weight_degree G _ huv]
  by_cases hxu : x=u
  · simp [hxu]
  · simp only [if_neg hxu]
    have hu := halfDegree_insert_weight G w a u
    have ht := hta.2.2
    by_cases hxv : x=v
    · subst x
      rw [if_pos rfl]
      have hv := halfDegree_insert_weight G w a v
      rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,huv,huv.symm] at hu hv <;> omega
    · rw [if_neg hxv]
      have hx := halfDegree_insert_weight G w a x
      rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [hl,hr,Ne.symm hxu,Ne.symm hxv] at hx <;> omega

lemma collapse_other_lead (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (a : E) (ha : ParallelAt G u v a) (hta : TightLead G w u a) {x : V} (hxu : x≠u)
    (b : E) (hba : b≠a) (h : TightLead G w x b) :
    TightLead (collapse G v u) (zeroAt w a) x b := by
  unfold TightLead
  rw [collapse_delete_degree G w huv a ha hta x,if_neg hxu,zeroAt,if_neg hba]
  refine ⟨h.1,?_,h.2.2⟩
  rcases h.2.1 with hl|hr
  · left
    change merge v u (G.left b)=x
    simp [hl,merge,hxu]
  · right
    change merge v u (G.right b)=x
    simp [hr,merge,hxu]

lemma collapse_locally_tight (G : Multi V E) (w : E→ℕ) {u v : V} (huv : u≠v)
    (a b : E) (ha : ParallelAt G u v a) (hta : TightLead G w u a) (htb : TightLead G w v b)
    (hba : b≠a) (hT : LocallyTight G w) : LocallyTight (collapse G v u) (zeroAt w a) := by
  intro x hx
  rw [collapse_delete_degree G w huv a ha hta x] at hx
  by_cases hxu : x=u
  · simp [hxu] at hx
  rw [if_neg hxu] at hx
  by_cases hxv : x=v
  · subst x
    exact ⟨b,collapse_other_lead G w huv a ha hta huv.symm b hba htb⟩
  obtain ⟨c,hc⟩ := hT x hx
  have hca : c≠a := by
    rintro rfl
    rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simpa [hl,hr,Ne.symm hxu,Ne.symm hxv] using hc.2.1
  exact ⟨c,collapse_other_lead G w huv a ha hta hxu c hca hc⟩

#print axioms collapse_locally_tight
end OSP.Seymour
namespace OSP.Seymour
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev ActiveVertex (G : Multi V E) (w : E→ℕ) := {v : V // 0<halfDegree G w v}

def supportGraph (G : Multi V E) (w : E→ℕ) : Multi (ActiveVertex G w) (PositiveLabel w) :=
  ⟨fun e => ⟨G.left e.val,lt_of_lt_of_le e.property
      (weight_incident_le_degree G w _ _ (Or.inl rfl))⟩,
   fun e => ⟨G.right e.val,lt_of_lt_of_le e.property
      (weight_incident_le_degree G w _ _ (Or.inr rfl))⟩⟩

lemma support_degree (G : Multi V E) (w : E→ℕ) (v : ActiveVertex G w) :
    halfDegree (supportGraph G w) (fun e => w e.val) v = halfDegree G w v.val := by
  classical
  rw [←degree_positive_labels G w v.val]
  unfold halfDegree
  apply congrArg₂ Nat.add <;> apply sum_congr rfl <;> intro e _ <;>
    simp [supportGraph,positiveGraph,Subtype.ext_iff] <;> split <;> simp_all

lemma support_crossing (G : Multi V E) (w : E→ℕ) (S : Shore (ActiveVertex G w))
    (f : PositiveLabel w) :
    crossing (supportGraph G w) S f =
    crossing G (fun v => if h : 0<halfDegree G w v then S ⟨v,h⟩ else false) f.val := by
  have hl : 0<halfDegree G w (G.left f.val) :=
    lt_of_lt_of_le f.property (weight_incident_le_degree G w _ _ (Or.inl rfl))
  have hr : 0<halfDegree G w (G.right f.val) :=
    lt_of_lt_of_le f.property (weight_incident_le_degree G w _ _ (Or.inr rfl))
  simp [crossing,supportGraph,hl,hr]

lemma support_balanced (G : Multi V E) (w : E→ℕ) (h : CutBalanced G w) :
    CutBalanced (supportGraph G w) (fun e => w e.val) := by
  classical
  intro S f hf
  let T : Shore V := fun v => if h : 0<halfDegree G w v then S ⟨v,h⟩ else false
  have hcross (f : PositiveLabel w) : crossing (supportGraph G w) S f = crossing G T f.val :=
    support_crossing G w S f
  have he := h T f.val ((hcross f).symm ▸ hf)
  have hc : cut (supportGraph G w) (fun e => w e.val) S = cut G w T := by
    unfold cut
    simp_rw [hcross]
    exact sum_positive_labels w (fun e => if crossing G T e then w e else 0)
      (fun e he => by simp [he])
  rwa [hc]

lemma support_cover_to_orig (dec : CircuitDecompositionInput) (G : Multi V E) (w : E→ℕ)
    (h : FaithfulCover (supportGraph G w) (fun e => w e.val)) :
    FaithfulCover G w := by
  apply positive_lift_cover dec G w
  let j : PositiveLabel w → Option (PositiveLabel w) := some
  have hp : GraphMorphism (supportGraph G w) (positiveGraph G w) Subtype.val j := by
    constructor
    · intro f hf
      simp [j] at hf
    · intro f e hf
      have he : f=e := Option.some.inj hf
      subst e
      exact ⟨rfl,rfl⟩
  apply project_faithful_cover dec hp (fun hf hg => Option.some.inj (hf.trans hg.symm))
    (fun e => ⟨e,rfl,rfl⟩) h

theorem mutually_chosen_cover (dec : CircuitDecompositionInput) (hpad : EventualMatchingPadding)
    (G : Multi V E) (w : E→ℕ) (hL : LooplessActive G w) (hC : CutBalanced G w)
    (lead : ActiveVertex G w→ E)
    (hlt : ∀ v, TightLead G w v.val (lead v))
    (hm : ∀ e : PositiveLabel w, lead ((supportGraph G w).left e)=e.val ↔
      lead ((supportGraph G w).right e)=e.val) : FaithfulCover G w := by
  classical
  let H := supportGraph G w
  let M : Finset (PositiveLabel w) := univ.filter (fun e => lead (H.left e)=e.val)
  have hLoop : LooplessActive H allOneWeight := by
    intro e _
    exact fun he => hL e.val e.property (congrArg Subtype.val he)
  have hunique (v : ActiveVertex G w) (e : PositiveLabel w) (he : e∈M)
      (hv : H.left e=v ∨ H.right e=v) : e.val=lead v := by
    have hme := (mem_filter.mp he).2
    rcases hv with hh|hh
    · rw [←hh]
      exact hme.symm
    · rw [←hh]
      exact ((hm e).mp hme).symm
  have hM : PerfectMatching H M := by
    intro v
    rw [degreeAt_incident_card H hLoop]
    let e : PositiveLabel w := ⟨lead v,(hlt v).1⟩
    have hI : H.left e=v ∨ H.right e=v := by
      rcases (hlt v).2.1 with hl|hr
      · exact Or.inl (Subtype.ext hl)
      · exact Or.inr (Subtype.ext hr)
    have hme : e∈M := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change lead (H.left e)=e.val
      rcases hI with hl|hr
      · rw [hl]
      · apply (hm e).mpr
        change lead (H.right e)=e.val
        rw [hr]
    apply Finset.card_eq_one.mpr
    use e
    ext f
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hf,hv⟩
      exact Subtype.ext (hunique v f hf hv)
    · rintro rfl
      exact ⟨hme,hI⟩
  have hDom : DominantMatching H (fun e => w e.val) M := by
    refine ⟨hM,?_⟩
    intro e he v hv
    change halfDegree (supportGraph G w) (fun e => w e.val) v = 2*w e.val
    rw [support_degree G w v,hunique v e he hv]
    exact (hlt v).2.2
  exact support_cover_to_orig dec G w
    (dominant_from_eventual_padding dec hpad H _ M hLoop hDom (support_balanced G w hC))

#print axioms mutually_chosen_cover

noncomputable def supportSize (w : E→ℕ) : ℕ := (univ.filter fun e : E => 0<w e).card

lemma zeroAt_decreases_support (w : E→ℕ) (a : E) (ha : 0<w a) :
    supportSize (zeroAt w a)<supportSize w := by
  classical
  let S : Finset E := univ.filter fun e => 0<w e
  have hs : (univ.filter fun e : E => 0<zeroAt w a e)=S.erase a := by
    apply Finset.ext
    intro e
    rw [mem_filter,mem_erase]
    have hS : e∈S ↔ 0<w e := by simp [S]
    rw [hS]
    simp only [mem_univ,true_and]
    by_cases he : e=a
    · rw [zeroAt,if_pos he]; simp [he]
    · rw [zeroAt,if_neg he]; simp [he]
  change (univ.filter _).card<S.card
  rw [hs]
  exact card_erase_lt_of_mem (by simp [S,ha])

theorem locally_tight_cover (dec : CircuitDecompositionInput) (hpad : EventualMatchingPadding)
    (G : Multi V E) (w : E→ℕ) (hL : LooplessActive G w) (hC : CutBalanced G w)
    (hT : LocallyTight G w) : FaithfulCover G w := by
  classical
  let ρ := Fintype.equivFin E
  have h (n : ℕ) : ∀ (G : Multi V E) (w : E→ℕ), supportSize w=n →
      LooplessActive G w → CutBalanced G w → LocallyTight G w → FaithfulCover G w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G w hn hL hC hT
      have hmax (v : ActiveVertex G w) :
          ∃ b, TightLead G w v.val b ∧ ∀ a, TightLead G w v.val a → ρ a≤ρ b := by
        let S : Finset (Fin (Fintype.card E)) :=
          univ.filter fun j => TightLead G w v.val (ρ.symm j)
        obtain ⟨a,ha⟩ := hT v.val v.property
        have hSn : S.Nonempty := ⟨ρ a,by simp [S,ha]⟩
        let j := S.max' hSn
        have hj : j∈S := max'_mem _ _
        refine ⟨ρ.symm j,(mem_filter.mp hj).2,?_⟩
        intro a ha
        have hh : ρ a∈S := by simp [S,ha]
        simpa only [Equiv.apply_symm_apply] using (le_max' S (ρ a) hh)
      choose lead hlt hbest using hmax
      by_cases hm : ∀ e : PositiveLabel w, lead ((supportGraph G w).left e)=e.val ↔
          lead ((supportGraph G w).right e)=e.val
      · exact mutually_chosen_cover dec hpad G w hL hC lead hlt hm
      · push_neg at hm
        obtain ⟨e,he⟩ := hm
        let x := (supportGraph G w).left e
        let y := (supportGraph G w).right e
        have hxy : x.val≠y.val := hL e.val e.property
        have ha (u v : ActiveVertex G w) (huv : u.val≠v.val)
            (hp : ParallelAt G u.val v.val e.val) (hu : lead u=e.val) (hv : lead v≠e.val) :
            FaithfulCover G w := by
          let a := e.val
          let b := lead v
          have htu : TightLead G w u.val a := by simpa only [a,←hu] using hlt u
          have htv : TightLead G w v.val b := hlt v
          have hb : ¬ParallelAt G u.val v.val b := by
            intro hb
            obtain ⟨hbu,hav⟩ := parallel_tight_tie G w u.val v.val huv a b hp hb (Ne.symm hv) htu htv
            have hu' := hbest u b hbu
            rw [hu] at hu'
            exact hv (ρ.injective (le_antisymm hu' (hbest v a hav)))
          let z := zeroAt w a
          let H := collapse G v.val u.val
          have hD : supportSize z<n := (zeroAt_decreases_support w a htu.1).trans_eq hn
          have hH : LooplessActive H z :=
            collapse_delete_loopless G w huv a hL
              (no_extra_parallel_of_crossing_lead G w huv a b hp htu htv hb hL hC)
          have hB : CutBalanced H z := collapse_delete_balanced G w u.val v.val a hp hC
          have hT' : LocallyTight H z := collapse_locally_tight G w huv a b hp htu htv hv hT
          have hZ := ih (supportSize z) hD H z rfl hH hB hT'
          exact collapse_cover_from_follower dec G w huv a b hp htu.2.2 htv.2.1
            (collapse_other_lead G w huv a hp htu huv.symm b hv htv).2.2 hZ
        rcases he with ⟨hl,hr⟩|⟨hl,hr⟩
        · exact ha x y hxy (Or.inl ⟨rfl,rfl⟩) hl hr
        · exact ha y x hxy.symm (Or.inr ⟨rfl,rfl⟩) hr hl
  exact h (supportSize w) G w rfl hL hC hT

#print axioms locally_tight_cover

lemma singleton_cut_weight_sum (G : Multi V E) (w : E→ℕ) (hL : LooplessActive G w) (v : V) :
    cut G w (fun y => decide (y=v)) = ∑ e∈incidentActive G w v, w e := by
  classical
  unfold cut incidentActive
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hp : 0<w e
  · have hh := hL e hp
    by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
      simp [crossing,hl,hr,hp] at *
  · have hz : w e=0 := by omega
    simp [hz]

lemma singleton_weight_degree (G : Multi V E) (w : E→ℕ) (hL : LooplessActive G w) (v : V) :
    halfDegree G w v = cut G w (fun y => decide (y=v)) := by
  classical
  let S : Shore V := fun y => decide (y=v)
  have h0 : innerMass G w S=0 := by
    unfold innerMass
    apply sum_eq_zero
    intro e _
    by_cases hp : 0<w e
    · have hh := hL e hp
      by_cases hl : G.left e=v <;> by_cases hr : G.right e=v <;>
        simp [S,hl,hr] at *
    · have hz : w e=0 := by omega
      simp [hz]
  have h := cut_parity_identity G w S
  rw [h0] at h
  change halfDegree G w v=_
  simpa [halfDegree,ShoreHalfDegree,S] using h

lemma normalized_locally_tight (G : Multi V E) (w : E→ℕ)
    (hL : LooplessActive G w) (hC : CutBalanced G w) (hS : SubcubicActive G w)
    (hT : ∀ v, activeDegree G w v=3 → TightAt G w v) : LocallyTight G w := by
  classical
  intro v hv
  let A := incidentActive G w v
  let S : Shore V := fun y => decide (y=v)
  have hd : halfDegree G w v=cut G w S := singleton_weight_degree G w hL v
  have hs : cut G w S = ∑ e∈A,w e := singleton_cut_weight_sum G w hL v
  have hd3 := hS v
  rw [activeDegree_card G w hL] at hd3
  change A.card≤3 at hd3
  have hbp (e : E) (he : e∈A) : 2*w e≤cut G w S := by
    have hp : 0<w e ∧ (G.left e=v ∨ G.right e=v) := by
      simpa [A,incidentActive] using he
    apply hC S e
    have hh := hL e hp.1
    rcases hp.2 with hl|hr
    · have h0 : G.right e≠v := fun h => hh (hl.trans h.symm)
      simp [crossing,S,hl,h0]
    · have h0 : G.left e≠v := fun h => hh (h.trans hr.symm)
      simp [crossing,S,hr,h0]
  have hor : A.card=0 ∨ A.card=1 ∨ A.card=2 ∨ A.card=3 := by omega
  rcases hor with hh|hh|hh|hh
  · have h0 : A=∅ := card_eq_zero.mp hh
    simp [h0] at hs
    omega
  · obtain ⟨e,he⟩ := card_eq_one.mp hh
    have hp := hbp e (by simp [he])
    simp [he] at hs
    omega
  · obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hh
    have hma : a∈A := by simp [he]
    have hmb : b∈A := by simp [he]
    have h1 := hbp a hma
    have h2 := hbp b hmb
    have ha : 0<w a ∧ (G.left a=v ∨ G.right a=v) := by simpa [A,incidentActive] using hma
    rw [he,sum_insert (by simpa using hab),sum_singleton] at hs
    exact ⟨a,ha.1,ha.2,by omega⟩
  · have ht : activeDegree G w v=3 := (activeDegree_card G w hL v).trans hh
    obtain ⟨a,ha,hi,he⟩ := hT v ht
    exact ⟨a,ha,hi,he.symm⟩

theorem eventual_padding_implies_even_half
    (dec : CircuitDecompositionInput) (cone : CircuitConeInput) :
    EventualMatchingPadding → EvenHalfStatement := by
  intro h
  apply (seymour_cubic_normal_form_active dec cone).2.mpr
  intro V E _ _ _ _ G w hC hL hS _ hT
  exact locally_tight_cover dec h G w hL hC (normalized_locally_tight G w hL hC hS hT)

theorem seymour_eventual_matching_padding
    (dec : CircuitDecompositionInput) (cone : CircuitConeInput) :
    EvenHalfStatement ↔ EventualMatchingPadding :=
  ⟨faithful_implies_eventual_padding,eventual_padding_implies_even_half dec cone⟩

theorem seymour_even_faithful_circuit_cover
    (dec : CircuitDecompositionInput) (cone : CircuitConeInput) :
    (FaithfulStatement ↔ RestrictedFaithfulPositive) ∧
    (EvenHalfStatement ↔ RestrictedEvenHalfPositive) ∧
    (EvenHalfStatement ↔ EventualMatchingPadding) :=
  ⟨(seymour_cubic_normal_form dec cone).1,(seymour_cubic_normal_form dec cone).2,
   seymour_eventual_matching_padding dec cone⟩

#print axioms seymour_eventual_matching_padding
#print axioms seymour_even_faithful_circuit_cover

def GeneralizedBergeFulkerson : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Multi V E) (r : ℕ), RGraph G r → doubleCoverMatchings G r

lemma padded_graph_regular (G : Multi V E) (r : ℕ) (M : Finset E) (t : ℕ)
    (hr : RGraph G r) (hm : PerfectMatching G M) :
    RGraph (copyGraph G (padMultiplicity M t)) (r+t) := by
  classical
  let u : E→ℕ := fun e => if e∈M then 1 else 0
  have hd (v : V) : halfDegree G u v=1 := hm v
  have hk (e : E) : padMultiplicity M t e=allOneWeight e+t*u e := by
    by_cases he : e∈M <;> simp [padMultiplicity,allOneWeight,u,he,Nat.add_comm]
  refine ⟨by have := hr.1; omega,?_,?_,?_⟩
  · intro e _
    exact hr.2.1 e.fst Nat.zero_lt_one
  · intro v
    rw [degree_all_copies]
    have h : halfDegree G (padMultiplicity M t) v =
        halfDegree G allOneWeight v+t*halfDegree G u v := by
      unfold halfDegree
      simp_rw [hk,mul_add,Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases hl : G.left e=v <;> by_cases hh : G.right e=v <;> simp [hl,hh] <;> omega
    rw [h,hr.2.2.1 v,hd v,mul_one]
  · intro S hS
    have hpar := regular_cut_parity G u 1 hd S
    rw [mul_one,hS] at hpar
    have hpos : 1≤cut G u S := by omega
    have hr0 := hr.2.2.2 S hS
    rw [cut_all_copies]
    have h : cut G (padMultiplicity M t) S=cut G allOneWeight S+t*cut G u S := by
      unfold cut
      rw [Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [hk]
      cases crossing G S e <;> simp
    rw [h]
    have h1 := Nat.mul_le_mul_left t hpos
    rw [mul_one] at h1
    omega

theorem seymour_even_half_of_generalized_berge_fulkerson
    (dec : CircuitDecompositionInput) (cone : CircuitConeInput) :
    GeneralizedBergeFulkerson → EvenHalfStatement := by
  intro hBF
  apply eventual_padding_implies_even_half dec cone
  intro V E _ _ _ _ G r M hr hm
  refine ⟨0,?_⟩
  intro t _
  exact hBF V _ _ (r+t) (padded_graph_regular G r M t hr hm)

#print axioms seymour_even_half_of_generalized_berge_fulkerson
end OSP.Seymour
