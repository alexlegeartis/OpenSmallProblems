import FranklTwins

open Finset
namespace OSP.Frankl
namespace Bipartite
variable {ι α : Type*}

/-- Witnessed graph walk in the literal symmetric incidence relation. -/
inductive WalkN (R : ι → α → Prop) : (ι⊕α) → (ι⊕α) → ℕ → Prop
  | nil (u) : WalkN R u u 0
  | cons {u v w k} : adj R u v → WalkN R v w k → WalkN R u w (k+1)

theorem WalkN.append {R : ι → α → Prop} {u v w : ι⊕α} {k l : ℕ}
    (h : WalkN R u v k) (h' : WalkN R v w l) : WalkN R u w (k+l) := by
  induction h with
  | nil u => simpa using h'
  | cons ha hw ih =>
    rw [Nat.add_right_comm]
    exact .cons ha (ih h')

theorem WalkN.reverse {R : ι → α → Prop} {u v : ι⊕α} {k : ℕ}
    (h : WalkN R u v k) : WalkN R v u k := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    exact ih.append (.cons (adj_symm R ha) (.nil _))

section Finite
variable [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

theorem diameter_three {R : ι → α → Prop} {t : ℕ} (ht : 2≤t) (h : Common t R)
    (u v : ι⊕α) : ∃ k≤3, WalkN R u v k := by
  have leftPair (e f : ι) : WalkN R (.inl e) (.inl f) 2 := by
    obtain ⟨x,hx⟩ := h.1 {e,f} (by simp) ((card_insert_le _ _).trans (by simpa using ht))
    exact .cons (v:=Sum.inr x) (show R e x from hx e (by simp))
      (.cons (v:=Sum.inl f) (show R f x from hx f (by simp)) (.nil _))
  have rightPair (x y : α) : WalkN R (.inr x) (.inr y) 2 := by
    obtain ⟨e,he⟩ := h.2 {x,y} (by simp) ((card_insert_le _ _).trans (by simpa using ht))
    exact .cons (v:=Sum.inl e) (show R e x from he x (by simp))
      (.cons (v:=Sum.inr y) (show R e y from he y (by simp)) (.nil _))
  have cross (e : ι) (x : α) : WalkN R (.inl e) (.inr x) 3 := by
    obtain ⟨f,hf⟩ := h.2 {x} (by simp) (by simp; omega)
    exact (leftPair e f).append (.cons (v := Sum.inr x) (show R f x from hf x (by simp)) (.nil _))
  rcases u with e | x <;> rcases v with f | y
  · exact ⟨2,by decide,leftPair e f⟩
  · exact ⟨3,by decide,cross e y⟩
  · exact ⟨3,by decide,(cross f x).reverse⟩
  · exact ⟨2,by decide,rightPair x y⟩

end Finite

#print axioms diameter_three
end Bipartite
end OSP.Frankl
