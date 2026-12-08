import WeightedSidonRealLower
open Finset BigOperators
namespace OSP.WeightedSidon

structure RecordScheme (n : ℕ) where
  records : Finset ℕ
  removed : ↥records → Finset ℕ
  parts : ↥records → Finset (Finset ℕ)
  locate : ↥(sidonFamily n) → ↥records
  removed_sub : ∀ A, removed (locate A) ⊆ A.val
  keep_sub : ∀ A, A.val \ removed (locate A) ⊆ (parts (locate A)).biUnion id
  capacity : ∀ A, ∀ P ∈ parts (locate A), ((A.val \ removed (locate A)) ∩ P).card≤1
  parts_disjoint : ∀ r, ((parts r : Set (Finset ℕ))).PairwiseDisjoint id
  parts_inside : ∀ r, ∀ P∈parts r, P⊆carrier n
  parts_nonempty : ∀ r, ∀ P∈parts r, P.Nonempty

noncomputable def chosenSites {P : Finset (Finset ℕ)} (f : (p : P)→Option ↥p.val) : Finset ℕ := by
  classical
  exact (univ : Finset P).biUnion fun p => (f p).elim ∅ fun x => {x.val}

lemma chosenSites_mem {P : Finset (Finset ℕ)} (f : (p : P)→Option ↥p.val) (x : ℕ) :
    x∈chosenSites f ↔ ∃ p : P, ∃ y : ↥p.val, f p=some y ∧ x=y.val := by
  classical
  simp only [chosenSites,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨p,hp⟩
    cases h : f p with
    | none => simp [h] at hp
    | some y => exact ⟨p,y,h,by simpa [h] using hp⟩
  · rintro ⟨p,y,h,rfl⟩
    exact ⟨p,by simp [h]⟩

lemma chosenSites_exist (P : Finset (Finset ℕ)) (A : Finset ℕ)
    (hA : A⊆P.biUnion id) (hcap : ∀ p∈P,(A∩p).card≤1) :
    ∃ f : (p : P)→Option ↥p.val, chosenSites f=A := by
  classical
  have hchoose (p : P) : ∃ o : Option ↥p.val,
      ∀ x : ℕ, x∈A∩p.val ↔ ∃ y : ↥p.val, o=some y ∧ x=y.val := by
    by_cases he : (A∩p.val).Nonempty
    · have hc := hcap p.val p.property
      have he' := card_pos.mpr he
      obtain ⟨z,hz⟩ := card_eq_one.mp (show (A∩p.val).card=1 by omega)
      have hz' : z∈A∩p.val := by simp [hz]
      let a : ↥p.val := ⟨z,(mem_inter.mp hz').2⟩
      refine ⟨some a,?_⟩
      intro x
      rw [hz,mem_singleton]
      constructor
      · intro hx
        exact ⟨a,rfl,hx⟩
      · rintro ⟨y,hy,hx⟩
        have hya := Option.some.inj hy
        exact hx.trans (congrArg Subtype.val hya).symm
    · refine ⟨none,?_⟩
      have hz : A∩p.val=∅ := not_nonempty_iff_eq_empty.mp he
      simp [hz]
  choose o ho using hchoose
  refine ⟨o,?_⟩
  ext x
  rw [chosenSites_mem]
  constructor
  · rintro ⟨p,y,hy,hxy⟩
    exact (mem_inter.mp ((ho p x).mpr ⟨y,hy,hxy⟩)).1
  · intro hx
    obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp (hA hx)
    obtain ⟨y,hy,hxy⟩ := (ho ⟨p,hp⟩ x).mp (mem_inter.mpr ⟨hx,hxp⟩)
    exact ⟨⟨p,hp⟩,y,hy,hxy⟩

lemma chosenSites_weight (P : Finset (Finset ℕ)) (f : (p : P)→Option ↥p.val)
    (hd : (P : Set (Finset ℕ)).PairwiseDisjoint id) (w : ℕ→ℝ) :
    (∏ x∈chosenSites f,w x) = ∏ p : P, (f p).elim 1 (fun y => w y.val) := by
  classical
  unfold chosenSites
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro p _
    cases h : f p <;> simp [h]
  · intro p _ q _ hpq
    simp only [Function.onFun,Finset.disjoint_left]
    intro x hxp hxq
    have ha (r : P) (h : x∈(f r).elim (∅ : Finset ℕ) (fun y => {y.val})) : x∈r.val := by
      cases hr : f r with
      | none => simp [hr] at h
      | some a =>
        have hx : x=a.val := by simpa [hr] using h
        exact hx.symm ▸ a.property
    have hh := hd p.property q.property (fun h => hpq (Subtype.ext h))
    exact Finset.disjoint_left.mp hh (ha p hxp) (ha q hxq)

lemma sum_chosenSites_weight (P : Finset (Finset ℕ))
    (hd : (P : Set (Finset ℕ)).PairwiseDisjoint id) (w : ℕ→ℝ) :
    (∑ f : (p : P)→Option ↥p.val, ∏ x∈chosenSites f,w x) =
      ∏ p∈P, (1+∑ x∈p,w x) := by
  classical
  simp_rw [chosenSites_weight P _ hd]
  have hs : (univ : Finset ((p : P)→Option ↥p.val)) =
      Fintype.piFinset (fun p : P => (univ : Finset (Option ↥p.val))) := by
    ext f
    simp
  rw [hs]
  let g (p : P) (o : Option ↥p.val) := o.elim (1:ℝ) (fun r => w r.val)
  rw [←Finset.prod_univ_sum (fun p : P => (univ : Finset (Option ↥p.val))) g]
  change (∏ p : P, ∑ o : Option ↥p.val, o.elim 1 (fun r => w r.val))=_
  have h (p : P) : (∑ o : Option ↥p.val, o.elim 1 (fun r => w r.val)) =
      1+∑ x∈p.val,w x := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    congr 1
    exact (Finset.sum_attach p.val w)
  simp_rw [h]
  exact Finset.prod_attach P (fun p : Finset ℕ => (1:ℝ)+∑ x∈p,w x)

lemma partition_of_real_record_scheme {n : ℕ} (S : RecordScheme n) (w : ℕ→ℝ)
    (hw : ∀ x, 0≤w x) :
    partition n w ≤ ∑ r : S.records,
      (∏ x∈S.removed r,w x)*(∏ P∈S.parts r, (1+∑ x∈P,w x)) := by
  classical
  let K (A : sidonFamily n) := A.val \ S.removed (S.locate A)
  have hex (A : sidonFamily n) : ∃ f : (p : S.parts (S.locate A))→Option ↥p.val,
      chosenSites f=K A :=
    chosenSites_exist _ _ (S.keep_sub A) (S.capacity A)
  choose f hf using hex
  let I := Σ r : S.records, (p : S.parts r)→Option ↥p.val
  let encode (A : sidonFamily n) : I := ⟨S.locate A,f A⟩
  let recover (i : I) : Finset ℕ := S.removed i.1 ∪ chosenSites i.2
  have hrec (A : sidonFamily n) : recover (encode A)=A.val := by
    change S.removed (S.locate A) ∪ chosenSites (f A)=A.val
    rw [hf A]
    unfold K
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · exact S.removed_sub A h
      · exact (mem_sdiff.mp h).1
    · intro hx
      by_cases h : x∈S.removed (S.locate A)
      · exact mem_union.mpr (Or.inl h)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx,h⟩))
  have hi : Function.Injective encode := by
    intro A B h
    exact Subtype.ext ((hrec A).symm.trans ((congrArg recover h).trans (hrec B)))
  let mass (i : I) := (∏ x∈S.removed i.1,w x)*(∏ x∈chosenSites i.2,w x)
  have hmass (A : sidonFamily n) : mass (encode A)=∏ x∈A.val,w x := by
    change (∏ x∈S.removed (S.locate A),w x)*(∏ x∈chosenSites (f A),w x)=_
    have hd : Disjoint (S.removed (S.locate A)) (chosenSites (f A)) := by
      rw [hf A]
      unfold K
      exact Finset.disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
    rw [←prod_union hd]
    exact congrArg (fun Z : Finset ℕ => ∏ x∈Z,w x) (hrec A)
  have hnonneg (i : I) : 0≤mass i :=
    mul_nonneg (prod_nonneg (fun x _ => hw x)) (prod_nonneg (fun x _ => hw x))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=mass)
    (subset_univ ((univ : Finset (sidonFamily n)).image encode)) (fun i _ _ => hnonneg i)
  rw [sum_image (fun _ _ _ _ h => hi h)] at hh
  simp_rw [hmass] at hh
  change (∑ A : sidonFamily n, ∏ x∈A.val,w x) ≤ ∑ i : I, mass i at hh
  have hv : (univ : Finset (sidonFamily n))=(sidonFamily n).attach := by ext A; simp
  rw [hv,Finset.sum_attach (sidonFamily n) (fun A : Finset ℕ => ∏ x∈A,w x)] at hh
  change partition n w ≤ _ at hh
  apply hh.trans_eq
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  dsimp only [mass]
  rw [←Finset.mul_sum,sum_chosenSites_weight (S.parts r) (S.parts_disjoint r) w]

#print axioms partition_of_real_record_scheme
end OSP.WeightedSidon
