import StarBESLocal
namespace OSP.StarBES
noncomputable section
open Finset
open scoped Classical

def BESFree {V : Type} (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, e.card=3) ∧ ∀ B ⊆ H, B.card=5 → 8 < (B.biUnion id).card

def tripleSet {X Y Z : Type} (p : Trip X Y Z) : Finset (X ⊕ (Y ⊕ Z)) :=
  {Sum.inl p.1,Sum.inr (Sum.inl p.2.1),Sum.inr (Sum.inr p.2.2)}

theorem tripleSet_card {X Y Z : Type} (p : Trip X Y Z) : (tripleSet p).card=3 := by
  simp [tripleSet]

theorem tripleSet_inj {X Y Z : Type} : Function.Injective (@tripleSet X Y Z) := by
  intro v w h
  have hx : Sum.inl v.1 ∈ tripleSet w := h ▸ (by simp [tripleSet])
  have hy : Sum.inr (Sum.inl v.2.1) ∈ tripleSet w := h ▸ (by simp [tripleSet])
  have hz : Sum.inr (Sum.inr v.2.2) ∈ tripleSet w := h ▸ (by simp [tripleSet])
  exact Prod.ext (by simpa [tripleSet] using hx) (Prod.ext (by simpa [tripleSet] using hy)
    (by simpa [tripleSet] using hz))

def encode {X Y Z : Type} (A : Finset (Trip X Y Z)) : Finset (Finset (X ⊕ (Y ⊕ Z))) :=
  A.map ⟨tripleSet,tripleSet_inj⟩

theorem encode_card {X Y Z : Type} (A : Finset (Trip X Y Z)) : (encode A).card=A.card := by simp [encode]

theorem encoded_union_card {X Y Z : Type} [DecidableEq (X ⊕ (Y ⊕ Z))] (A : Finset (Trip X Y Z)) :
    ((encode A).biUnion id).card =
      (A.image Prod.fst).card+(A.image (fun p => p.2.1)).card+(A.image (fun p => p.2.2)).card := by
  let F := (A.image Prod.fst).map (Function.Embedding.inl (β:=Y ⊕ Z))
  let G := (A.image (fun p => p.2.1)).map
    ((Function.Embedding.inl (β:=Z)).trans (Function.Embedding.inr (α:=X)))
  let H := (A.image (fun p => p.2.2)).map
    ((Function.Embedding.inr (α:=Y)).trans (Function.Embedding.inr (α:=X)))
  have he : (encode A).biUnion id = F∪G∪H := by
    ext v
    rcases v with x|⟨y|z⟩ <;>
      simp [F,G,H,encode,mem_biUnion,mem_map,tripleSet,Finset.mem_image,Function.Embedding.trans]
  have hFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro v hv h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
    simpa [G] using h
  have hFGH : Disjoint (F∪G) H := by
    rw [Finset.disjoint_left]
    intro v hv h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    simpa [F,G] using hv
  rw [he,card_union_of_disjoint hFGH,card_union_of_disjoint hFG]
  simp [F,G,H]

theorem linear_mono {X Y Z : Type} {A B : Finset (Trip X Y Z)} (h : A⊆B) (hB : LinearIn B.toList) :
    LinearIn A.toList := fun a ha b hb => hB a (mem_toList.mpr (h (mem_toList.mp ha))) b (mem_toList.mpr (h (mem_toList.mp hb)))

theorem star_mono {X Y Z : Type} {A B : Finset (Trip X Y Z)} (h : A⊆B) (hB : StarOn B.toList) :
    StarOn A.toList := fun a ha b hb c hc d hd =>
      hB a (mem_toList.mpr (h (mem_toList.mp ha))) b (mem_toList.mpr (h (mem_toList.mp hb)))
        c (mem_toList.mpr (h (mem_toList.mp hc))) d (mem_toList.mpr (h (mem_toList.mp hd)))

theorem encode_free {X Y Z : Type} (A : Finset (Trip X Y Z))
    (hL : LinearIn A.toList) (hS : StarOn A.toList) : BESFree (encode A) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨t,_,rfl⟩ := mem_map.mp he
    exact tripleSet_card _
  · intro B hB h5
    let C := A.filter (fun t => tripleSet t ∈ B)
    have hC : C⊆A := filter_subset _ _
    have hCB : encode C = B := by
      ext e
      constructor
      · intro he
        obtain ⟨t,ht,rfl⟩ := mem_map.mp he
        exact (mem_filter.mp ht).2
      · intro he
        obtain ⟨t,ht,rfl⟩ := mem_map.mp (hB he)
        exact mem_map.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩,rfl⟩
    have hc : C.card=5 := by rw [← encode_card C,hCB,h5]
    by_contra! hsmall
    rw [← hCB] at hsmall
    have hs := (@encoded_union_card X Y Z (fun a b => Classical.propDecidable (a=b)) C).symm.le.trans hsmall
    exact local_contradiction C hc hs (linear_mono hC hL) (star_mono hC hS)

#print axioms encode_free
end
end OSP.StarBES
