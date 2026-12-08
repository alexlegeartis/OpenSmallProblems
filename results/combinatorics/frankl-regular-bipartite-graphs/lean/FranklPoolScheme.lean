import FranklReadout
import FranklCalibrate
import Mathlib.Data.Fintype.Option

open Finset
namespace OSP.Frankl

section
variable {I : Type*} [Fintype I] [DecidableEq I]

def poolCount (L : I→ℕ) : ℕ := (∑ i,L i)+3

abbrev Pool (L : I→ℕ) := Option I × Fin (poolCount L)

def maskDemand (L : I→ℕ) (p : Pool L) (i : I) (r : Option I) : ℕ :=
  (if r=p.1 then 0 else 1) + (if r=none then L i else 0) +
  (if r=some i then 1 else 0)

def available (L : I→ℕ) (p : Pool L) (r : Option I) : Finset (Pool L) :=
  (univ.image (fun j : Fin (poolCount L) => (r,j))).erase p

theorem mem_available {L : I→ℕ} {p q : Pool L} {r : Option I} :
    q∈available L p r ↔ q≠p ∧ q.1=r := by
  unfold available
  rw [mem_erase]
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact ⟨h,rfl⟩
  · rintro ⟨h,hh⟩
    exact ⟨h, mem_image.mpr ⟨q.2,mem_univ _,Prod.ext hh.symm rfl⟩⟩

theorem demand_available (L : I→ℕ) (p : Pool L) (i : I) (r : Option I) :
    maskDemand L p i r ≤ (available L p r).card := by
  have hL : L i ≤ ∑ j,L j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hd : maskDemand L p i r ≤ L i+2 := by
    unfold maskDemand
    split <;> split <;> split <;> omega
  let A : Finset (Pool L) := univ.image (fun j : Fin (poolCount L) => (r,j))
  have hCard : A.card=poolCount L := by
    have hI : Function.Injective (fun j : Fin (poolCount L) => (r,j)) :=
      fun _ _ h => congrArg (fun z : Pool L => z.2) h
    simp only [A,card_image_of_injective _ hI,card_univ,Fintype.card_fin]
  have ha : A.card≤(A.erase p).card+1 :=
    (card_le_card (show A ⊆ insert p (A.erase p) from fun a ha => by
      by_cases h : a=p
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨h,ha⟩)))).trans (card_insert_le _ _)
  rw [hCard] at ha
  have hb : L i+3≤poolCount L := Nat.add_le_add_right hL 3
  have hc : (L i+2)+1≤(A.erase p).card+1 := by
    simpa only [Nat.add_assoc] using hb.trans ha
  exact hd.trans (Nat.le_of_add_le_add_right hc)

noncomputable def selected (L : I→ℕ) (p : Pool L) (i : I) (r : Option I) :
    Finset (Pool L) :=
  Classical.choose (exists_subset_card_eq (demand_available L p i r))

theorem selected_subset (L : I→ℕ) (p : Pool L) (i : I) (r : Option I) :
    selected L p i r ⊆ available L p r :=
  (Classical.choose_spec (exists_subset_card_eq (demand_available L p i r))).1

theorem selected_card (L : I→ℕ) (p : Pool L) (i : I) (r : Option I) :
    (selected L p i r).card=maskDemand L p i r :=
  (Classical.choose_spec (exists_subset_card_eq (demand_available L p i r))).2

noncomputable def makeScheme (L : I→ℕ) : ReadScheme (Pool L) I where
  mask p i := univ.biUnion (selected L p i)
  main_not_mask p i := by
    intro h
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
    exact (mem_available.mp (selected_subset L p i r hr)).1 rfl

theorem scheme_common_count (L : I→ℕ) (p : Pool L) (i : I) :
    L i ≤ (((makeScheme L).mask p i).filter fun r => r.1=none).card := by
  have hs : selected L p i none ⊆ ((makeScheme L).mask p i).filter (fun r => r.1=none) := by
    intro r hr
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨none,mem_univ _,hr⟩,
      (mem_available.mp (selected_subset L p i none hr)).2⟩
  refine (show L i ≤ (selected L p i none).card from ?_).trans (card_le_card hs)
  rw [selected_card]
  simp [maskDemand]

def maskValue (c : ℚ) (d : I→ℚ) : Option I→ℚ
  | none => c
  | some i => d i

theorem mask_product (L : I→ℕ) (p : Pool L) (i : I) (c : ℚ) (d : I→ℚ) :
    maskValue c d p.1 * (∏ q ∈ (makeScheme L).mask p i, maskValue c d q.1) =
      (c*∏ j,d j) * (c^(L i)*d i) := by
  classical
  let v := maskValue c d
  have hDis : (↑(univ : Finset (Option I)) : Set (Option I)).PairwiseDisjoint (selected L p i) := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro q hqa hqb
    exact hab ((mem_available.mp (selected_subset L p i a hqa)).2.symm.trans
         (mem_available.mp (selected_subset L p i b hqb)).2)
  have hEach (r : Option I) :
      (∏ q∈selected L p i r, v q.1) = v r^(maskDemand L p i r) := by
    rw [← selected_card L p i r, ← prod_const]
    exact prod_congr rfl (fun q hq => congrArg v (mem_available.mp (selected_subset L p i r hq)).2)
  change v p.1 * (∏ q∈univ.biUnion (selected L p i), v q.1) = _
  rw [prod_biUnion hDis]
  simp only [hEach,maskDemand,pow_add,prod_mul_distrib]
  have hBase :
      v p.1 * (∏ r, v r^(if r=p.1 then 0 else 1)) = ∏ r, v r := by
    have hfun (r : Option I) : v r^(if r=p.1 then 0 else 1) = if r=p.1 then 1 else v r := by
      split <;> simp_all
    simp only [hfun]
    let g := fun r => if r=p.1 then 1 else v r
    have hE := mul_prod_erase (s:=(univ : Finset (Option I))) g (mem_univ p.1)
    have ha : g p.1=1 := by simp [g]
    rw [ha,one_mul] at hE
    change v p.1*(∏ r,g r)=_
    rw [← hE]
    have hg : (∏ r∈univ.erase p.1,g r) = ∏ r∈univ.erase p.1,v r :=
      prod_congr rfl (fun r hr => by simp [g,(mem_erase.mp hr).1])
    rw [hg]
    exact mul_prod_erase (univ : Finset (Option I)) v (mem_univ p.1)
  have hc : (∏ r : Option I, v r^(if r=none then L i else 0)) = c^(L i) := by
    rw [prod_eq_single none]
    · simp [v,maskValue]
    · intro b _ hb
      simp [hb]
    · simp
  have hd : (∏ r : Option I, v r^(if r=some i then 1 else 0)) = d i := by
    rw [prod_eq_single (some i)]
    · simp [v,maskValue]
    · intro b _ hb
      simp [hb]
    · simp
  rw [hc,hd]
  rw [← mul_assoc, ← mul_assoc, hBase]
  simp only [Fintype.prod_option,v,maskValue]
  ring

end
#print axioms mask_product
end OSP.Frankl
