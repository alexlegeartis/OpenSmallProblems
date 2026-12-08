import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset BigOperators
namespace OSP.WeightedSidon

def Sidon (A : Finset ℕ) : Prop :=
  ∀ x∈A, ∀ y∈A, ∀ z∈A, ∀ t∈A, x+y=z+t →
    (x=z ∧ y=t) ∨ (x=t ∧ y=z)

def ModularSidon (M : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x∈A, ∀ y∈A, ∀ z∈A, ∀ t∈A, x+y ≡ z+t [MOD M] →
    (x=z ∧ y=t) ∨ (x=t ∧ y=z)

def carrier (n : ℕ) : Finset ℕ := (range n).image Nat.succ

noncomputable def sidonFamily (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (carrier n).powerset.filter Sidon

noncomputable def partition (n : ℕ) (weight : ℕ→ℝ) : ℝ :=
  ∑ A ∈ sidonFamily n, ∏ x ∈ A, weight x

def modRepresentative (M r j : ℕ) : ℕ := r+j*M+1

lemma modRepresentative_congr (M r j : ℕ) :
    modRepresentative M r j ≡ r+1 [MOD M] := by
  unfold modRepresentative
  exact (show r+j*M ≡ r [MOD M] by simp [Nat.ModEq]).add_right 1

lemma modRepresentative_injective (M : ℕ) (hM : 0<M) {r s j k : ℕ}
    (hr : r<M) (hs : s<M) (h : modRepresentative M r j=modRepresentative M s k) :
    r=s ∧ j=k := by
  have hh : modRepresentative M r j ≡ modRepresentative M s k [MOD M] := by rw [h]
  have hcon := (modRepresentative_congr M r j).symm.trans (hh.trans (modRepresentative_congr M s k))
  have hrest : r % M=s % M := by
    exact Nat.ModEq.add_right_cancel' 1 hcon
  rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at hrest
  subst s
  refine ⟨rfl,?_⟩
  unfold modRepresentative at h
  apply Nat.eq_of_mul_eq_mul_right hM
  omega

noncomputable def selected {M a : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a)) : Finset ℕ := by
  classical
  exact (univ : Finset B).biUnion fun r =>
    (f r).elim ∅ (fun j => {modRepresentative M r.val j.val})

lemma mem_selected {M a : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a)) (x : ℕ) :
    x∈selected (M:=M) B f ↔ ∃ r : B, ∃ j : Fin a, f r=some j ∧ x=modRepresentative M r.val j.val := by
  classical
  simp only [selected,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨r,hr⟩
    cases h : f r with
    | none => simp [h] at hr
    | some j => exact ⟨r,j,h,by simpa [h] using hr⟩
  · rintro ⟨r,j,hj,rfl⟩
    exact ⟨r,by simp [hj]⟩

lemma selected_sidon {M a : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a))
    (hB : ModularSidon M B) : Sidon (selected (M:=M) B f) := by
  intro x hx y hy z hz t ht hs
  obtain ⟨rx,jx,hx',rfl⟩ := (mem_selected B f x).mp hx
  obtain ⟨ry,jy,hy',rfl⟩ := (mem_selected B f y).mp hy
  obtain ⟨rz,jz,hz',rfl⟩ := (mem_selected B f z).mp hz
  obtain ⟨rt,jt,ht',rfl⟩ := (mem_selected B f t).mp ht
  have hcon := ((modRepresentative_congr M rx.val jx.val).add
      (modRepresentative_congr M ry.val jy.val)).symm.trans
    ((Nat.ModEq.refl _).trans (show modRepresentative M rx.val jx.val + modRepresentative M ry.val jy.val ≡
       (rz.val+1)+(rt.val+1) [MOD M] by rw [hs]; exact
       (modRepresentative_congr M rz.val jz.val).add (modRepresentative_congr M rt.val jt.val)))
  have hbase : rx.val+ry.val ≡ rz.val+rt.val [MOD M] := by
    apply Nat.ModEq.add_right_cancel' 2
    convert hcon using 1 <;> omega
  have hh (r s : B) (i j : Fin a) (hi : f r=some i) (hj : f s=some j)
      (hr : r.val=s.val) : modRepresentative M r.val i.val=modRepresentative M s.val j.val := by
    have he : r=s := Subtype.ext hr
    subst s
    rw [hi] at hj
    exact congrArg (fun k : Fin a => modRepresentative M r.val k.val) (Option.some.inj hj)
  rcases hB rx.val rx.property ry.val ry.property rz.val rz.property rt.val rt.property hbase with h|h
  · exact Or.inl ⟨hh rx rz jx jz hx' hz' h.1,hh ry rt jy jt hy' ht' h.2⟩
  · exact Or.inr ⟨hh rx rt jx jt hx' ht' h.1,hh ry rz jy jz hy' hz' h.2⟩

lemma selected_injective {M a : ℕ} (B : Finset ℕ) (hM : 0<M) (hB : ∀ r∈B,r<M) :
    Function.Injective (selected (M:=M) (a:=a) B) := by
  intro f g hfg
  funext r
  have hOpt (f g : (r : B) → Option (Fin a))
      (hfg : selected (M:=M) B f = selected (M:=M) B g) (j : Fin a) (h : f r=some j) :
      g r=some j := by
    have hx : modRepresentative M r.val j.val∈selected (M:=M) B f :=
      (mem_selected B f _).mpr ⟨r,j,h,rfl⟩
    rw [hfg] at hx
    obtain ⟨s,k,hk,hs⟩ := (mem_selected B g _).mp hx
    obtain ⟨hrs,hjk⟩ := modRepresentative_injective M hM (hB r.val r.property)
      (hB s.val s.property) hs
    have h1 : r=s := Subtype.ext hrs
    have h2 : j=k := Fin.ext hjk
    simpa only [←h1,←h2] using hk
  cases hf : f r with
  | some j => exact (hOpt f g hfg j hf).symm
  | none =>
      cases hg : g r with
      | none => rfl
      | some j =>
        have hh := hOpt g f hfg.symm j hg
        rw [hf] at hh
        contradiction


lemma mod_family_pairwise {M a : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a))
    (hM : 0<M) (hB : ∀ r∈B,r<M) :
    ((univ : Finset B) : Set B).PairwiseDisjoint
      (fun r => (f r).elim (∅ : Finset ℕ) (fun j => {modRepresentative M r.val j.val})) := by
  classical
  intro r _ s _ hrs
  simp only [Function.onFun,Finset.disjoint_left]
  intro x hx hy
  cases h1 : f r with
  | none => simp [h1] at hx
  | some j =>
    cases h2 : f s with
    | none => simp [h2] at hy
    | some k =>
      have hxx : x=modRepresentative M r.val j.val := by simpa [h1] using hx
      have hyy : x=modRepresentative M s.val k.val := by simpa [h2] using hy
      exact hrs (Subtype.ext (modRepresentative_injective M hM (hB _ r.property)
        (hB _ s.property) (hxx.symm.trans hyy)).1)

lemma selected_family_contains {M a n : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a))
    (hB : ∀ r∈B,r<M) (hS : ModularSidon M B) (han : a*M≤n) :
    selected (M:=M) B f ∈ sidonFamily n := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ?_,selected_sidon B f hS⟩
  intro x hx
  obtain ⟨r,j,_,rfl⟩ := (mem_selected B f x).mp hx
  apply mem_image.mpr
  refine ⟨r.val+j.val*M,mem_range.mpr ?_,rfl⟩
  have h1 := Nat.mul_le_mul_right M (show j.val+1≤a from j.isLt)
  have h2 := hB _ r.property
  rw [Nat.add_mul] at h1
  omega

lemma partition_width_lower {M a n : ℕ} (B : Finset ℕ) (hM : 0<M)
    (hB : ∀ r∈B,r<M) (hS : ModularSidon M B) (han : a*M≤n)
    (c : ℝ) (hc : 0≤c) :
    (1+(a:ℝ)*c)^B.card ≤ partition n (fun _ => c) := by
  classical
  let T : Finset (B → Option (Fin a)) := univ
  let H := selected (M:=M) (a:=a) B
  have hSub : T.image H ⊆ sidonFamily n := by
    rintro x hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact selected_family_contains B f hB hS han
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun X : Finset ℕ => ∏ _x∈X,c)
    hSub (fun X _ _ => prod_nonneg (fun x _ => hc))
  rw [sum_image (fun f _ g _ hfg => selected_injective B hM hB hfg)] at hs
  change _ ≤ partition n _ at hs
  apply le_trans (b:=∑ f∈T, ∏ _x∈H f, c) _ hs
  let b : Option (Fin a)→ℝ := fun o => o.elim 1 (fun _ => c)
  have hProd (f : B→Option (Fin a)) :
      (∏ _x∈H f, c) = ∏ r : B, b (f r) := by
    unfold H selected
    rw [prod_biUnion (mod_family_pairwise B f hM hB)]
    apply prod_congr rfl
    intro r _
    cases h : f r <;> simp [b,h]
  simp_rw [hProd]
  have ht : T = Fintype.piFinset (fun _ : B => (univ : Finset (Option (Fin a)))) := by
    ext f
    simp [T]
  rw [ht,sum_prod_piFinset]
  have hb : ∑ o : Option (Fin a), b o=1+(a:ℝ)*c := by
    rw [Fintype.sum_option]
    simp [b,nsmul_eq_mul]
  simp_rw [hb,prod_const,card_univ,Fintype.card_coe]
  exact le_rfl

#print axioms selected_sidon
#print axioms partition_width_lower

noncomputable def sidonOfSize (n k : ℕ) : Finset (Finset ℕ) :=
  (sidonFamily n).filter fun A => A.card=k

lemma selected_card {M a : ℕ} (B : Finset ℕ) (f : (r : B) → Option (Fin a))
    (hM : 0<M) (hB : ∀ r∈B,r<M) :
    (selected (M:=M) B f).card = ((univ : Finset B).filter fun r => (f r).isSome).card := by
  classical
  unfold selected
  rw [card_biUnion (mod_family_pairwise B f hM hB),Finset.card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro r _
  cases h : f r <;> simp [h]

lemma sidon_fixed_size_lower {M a n k : ℕ} (B : Finset ℕ) (hM : 0<M)
    (hB : ∀ r∈B,r<M) (hS : ModularSidon M B) (han : a*M≤n) :
    B.card.choose k * a^k ≤ (sidonOfSize n k).card := by
  classical
  let S := (univ : Finset B).powersetCard k
  let I := Σ K : S, (↥K.val → Fin a)
  let opt (i : I) (r : B) : Option (Fin a) :=
    if h : r∈i.1.val then some (i.2 ⟨r,h⟩) else none
  have hOpt (i : I) (r : B) : (opt i r).isSome=true ↔ r∈i.1.val := by
    by_cases h : r∈i.1.val <;> simp [opt,h]
  have hCard (i : I) : i.1.val.card=k := (mem_powersetCard.mp i.1.property).2
  let H : I → Finset ℕ := fun i => selected (M:=M) B (opt i)
  have hHi : Function.Injective H := by
    intro i j hij
    have hh : opt i=opt j := selected_injective B hM hB hij
    have hK : i.1=j.1 := by
      apply Subtype.ext
      ext r
      rw [← hOpt i r,←hOpt j r,hh]
    rcases i with ⟨K,f⟩
    rcases j with ⟨L,g⟩
    change K=L at hK
    subst L
    congr
    funext r
    have hz := congrFun hh r.val
    simpa [opt,r.property] using hz
  have hSub : (univ.image H) ⊆ sidonOfSize n k := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    apply mem_filter.mpr
    refine ⟨selected_family_contains B (opt i) hB hS han,?_⟩
    change (selected (M:=M) B (opt i)).card=k
    rw [selected_card B (opt i) hM hB]
    have hset : (univ.filter fun r : B => (opt i r).isSome)=i.1.val := by
      ext r
      simp [hOpt]
    rw [hset,hCard]
  have hh := card_le_card hSub
  rw [card_image_of_injective _ hHi,card_univ] at hh
  have hc : Fintype.card I=B.card.choose k*a^k := by
    rw [Fintype.card_sigma]
    have h1 (K : S) : Fintype.card (↥K.val → Fin a)=a^k := by
      have hK := (mem_powersetCard.mp K.property).2
      simp [Fintype.card_fun,hK]
    simp_rw [h1,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    simp [S,card_powersetCard]
  rwa [hc] at hh

#print axioms sidon_fixed_size_lower
end OSP.WeightedSidon
