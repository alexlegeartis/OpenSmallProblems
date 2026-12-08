import HoangArithmetic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
namespace OSP.Hoang
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def ix (i : ℕ) (h : 1 ≤ i ∧ i ≤ n) : Fin n := ⟨i-1,by omega⟩

def ranked (f : Fin n→ℕ) (e : Fin n ≃ Fin n) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then f (e (ix i h)) else 0

def pos (e : Fin n ≃ Fin n) (v : Fin n) : ℕ := (e.symm v).val+1

theorem pos_range (e : Fin n ≃ Fin n) (v : Fin n) : 1 ≤ pos e v ∧ pos e v ≤ n := by
  unfold pos
  have h := (e.symm v).isLt
  omega

theorem ranked_eq (f : Fin n→ℕ) (e : Fin n ≃ Fin n) (i : ℕ) (h : 1 ≤ i ∧ i ≤ n) :
    ranked f e i = f (e (ix i h)) := dif_pos h

@[simp] theorem pos_vertex (e : Fin n ≃ Fin n) (i : ℕ) (h : 1 ≤ i ∧ i ≤ n) :
    pos e (e (ix i h)) = i := by
  simp [pos,ix]
  omega

@[simp] theorem vertex_pos (e : Fin n ≃ Fin n) (v : Fin n) :
    e (ix (pos e v) (pos_range e v)) = v := by
  simp [ix,pos]

@[simp] theorem ranked_pos (f : Fin n→ℕ) (e : Fin n ≃ Fin n) (v : Fin n) :
    ranked f e (pos e v) = f v := by
  rw [ranked_eq f e _ (pos_range e v),vertex_pos]

theorem pos_inj (e : Fin n ≃ Fin n) : Function.Injective (pos e) := by
  intro a b h
  exact e.symm.injective (Fin.ext (by unfold pos at h; omega))

def tail (e : Fin n ≃ Fin n) (i : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => i ≤ pos e v)

def initial (e : Fin n ≃ Fin n) (i : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => pos e v ≤ i)

@[simp] theorem mem_tail (e : Fin n ≃ Fin n) (i : ℕ) (v : Fin n) :
    v∈tail e i ↔ i ≤ pos e v := by simp [tail]

@[simp] theorem mem_initial (e : Fin n ≃ Fin n) (i : ℕ) (v : Fin n) :
    v∈initial e i ↔ pos e v ≤ i := by simp [initial]

theorem card_tail (e : Fin n ≃ Fin n) (i : ℕ) (h : 1 ≤ i ∧ i ≤ n) :
    (tail e i).card=n+1-i := by
  have he : tail e i = (Ici (ix i h)).map e.toEmbedding := by
    ext v
    rw [mem_tail,mem_map]
    constructor
    · intro hp
      exact ⟨e.symm v,mem_Ici.mpr (by simp [ix,Fin.le_iff_val_le_val]; unfold pos at hp; omega), e.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      have H := mem_Ici.mp hx
      change i-1 ≤ x.val at H
      simpa [pos] using (show i ≤ x.val+1 by omega)
  rw [he,card_map,Fin.card_Ici]
  simp [ix]; omega

theorem card_initial (e : Fin n ≃ Fin n) (i : ℕ) (h : 1 ≤ i ∧ i ≤ n) :
    (initial e i).card=i := by
  have he : initial e i = (Iic (ix i h)).map e.toEmbedding := by
    ext v
    rw [mem_initial,mem_map]
    constructor
    · intro hp
      exact ⟨e.symm v,mem_Iic.mpr (by simp [ix,Fin.le_iff_val_le_val]; unfold pos at hp; omega), e.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      have H := mem_Iic.mp hx
      change x.val ≤ i-1 at H
      simpa [pos] using (show x.val+1 ≤ i by omega)
  rw [he,card_map,Fin.card_Iic]
  simp [ix]; omega

theorem sorted_exists (f : Fin n→ℕ) : ∃ e : Fin n ≃ Fin n, Sorted n (ranked f e) := by
  let key : Fin n ↪ Lex (ℕ×Fin n) := ⟨fun v=>toLex (f v,v),fun v w eq =>
    congrArg (fun x : Lex (ℕ×Fin n) => (ofLex x).2) eq⟩
  let S := (univ : Finset (Fin n)).map key
  have hS : S.card=n := by simp [S]
  let o := S.orderIsoOfFin hS
  let invKey : (↑S : Type) ≃ Fin n := Equiv.ofBijective
    (fun p => (ofLex p.val).2) (by
      constructor
      · intro a b H
        obtain ⟨x,hx,hx'⟩ := mem_map.mp a.property
        obtain ⟨y,hy,hy'⟩ := mem_map.mp b.property
        apply Subtype.ext
        change (ofLex a.val).2 = (ofLex b.val).2 at H
        rw [← hx',← hy'] at H
        have he : x=y := H
        simp [← hx',← hy',he]
      · intro v
        exact ⟨⟨key v,mem_map_of_mem key (mem_univ v)⟩,rfl⟩)
  let e := o.toEquiv.trans invKey
  refine ⟨e,?_⟩
  intro i j hi hij hj
  rw [ranked_eq f e _ ⟨hi,hij.trans hj⟩,ranked_eq f e _ ⟨hi.trans hij,hj⟩]
  have hk (v : ↑S) : f (invKey v) = (ofLex v.val).1 := by
    obtain ⟨w,hw,he⟩ := (show ∃ w∈(univ : Finset (Fin n)),key w=v.val from mem_map.mp v.property)
    change f (ofLex v.val).2 = (ofLex v.val).1
    rw [← he]
    rfl
  change f (invKey (o (ix i _))) ≤ f (invKey (o (ix j _)))
  rw [hk,hk]
  have H := o.monotone (show ix i ⟨hi,hij.trans hj⟩ ≤ ix j ⟨hi.trans hij,hj⟩ by
    simp only [ix,Fin.le_iff_val_le_val]
    omega)
  exact (Prod.Lex.le_iff'.mp (show (o (ix i _)).val≤(o (ix j _)).val from H)).1

theorem ranked_mono {f g : Fin n→ℕ} {a b : Fin n ≃ Fin n}
    (ha : Sorted n (ranked f a)) (hb : Sorted n (ranked g b)) (hfg : ∀ v, f v≤g v)
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : ranked f a i ≤ ranked g b i := by
  by_contra! hh
  have hdis : Disjoint (tail a i) (initial b i) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have hpa := pos_range a v
    have hpb := pos_range b v
    have h1 := ha i (pos a v) hi ((mem_tail _ _ _).mp hv) hpa.2
    have h2 := hb (pos b v) i hpb.1 ((mem_initial _ _ _).mp hw) hin
    rw [ranked_pos] at h1 h2
    have hv' := hfg v
    omega
  have HC := card_le_univ (tail a i∪initial b i)
  rw [card_union_of_disjoint hdis,card_tail _ _ ⟨hi,hin⟩,card_initial _ _ ⟨hi,hin⟩,Fintype.card_fin] at HC
  omega

#print axioms sorted_exists
#print axioms ranked_mono
end
end OSP.Hoang
