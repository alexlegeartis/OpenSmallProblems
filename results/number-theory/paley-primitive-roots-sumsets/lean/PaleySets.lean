import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open scoped Pointwise
namespace OSP.Paley

section FiniteAdd
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def shiftAll (S A : Finset G) : Finset G :=
  Finset.univ.filter (fun x => ∀ a ∈ A, x+a ∈ S)

theorem mem_shiftAll {S A : Finset G} {x : G} :
    x ∈ shiftAll S A ↔ ∀ a ∈ A, x+a ∈ S := by
  simp [shiftAll]

theorem admissible_iff {S A B : Finset G} :
    A+B ⊆ S ↔ B ⊆ shiftAll S A := by
  constructor
  · intro h b hb
    apply mem_shiftAll.mpr
    intro a ha
    rw [add_comm]
    exact h (Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩)
  · intro h x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    rw [add_comm]
    exact mem_shiftAll.mp (h hb) a ha

theorem two_max_mem {S : Finset G} {d x : G} :
    x ∈ ({0,d} : Finset G) + shiftAll S {0,d} ↔
      (x ∈ S ∧ x+d ∈ S) ∨ (x ∈ S ∧ x-d ∈ S) := by
  simp only [Finset.mem_add, mem_shiftAll, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    have h0 := hb 0 (Or.inl rfl)
    have hd := hb d (Or.inr rfl)
    rcases ha with rfl | rfl
    · left; simpa using And.intro h0 hd
    · right
      simpa [add_comm] using And.intro hd h0
  · rintro (⟨hx,hd⟩ | ⟨hx,hd⟩)
    · refine ⟨0,Or.inl rfl,x,?_,zero_add _⟩
      rintro a (rfl | rfl)
      · simpa using hx
      · exact hd
    · refine ⟨d,Or.inr rfl,x-d,?_,by abel⟩
      rintro a (rfl | rfl)
      · simpa using hd
      · simpa using hx

theorem two_max_set (S : Finset G) (d : G) :
    ({0,d} : Finset G) + shiftAll S {0,d} =
      shiftAll S {0,d} ∪ shiftAll S {0,-d} := by
  ext x
  rw [two_max_mem, Finset.mem_union]
  simp [mem_shiftAll, or_imp, forall_and, sub_eq_add_neg]

theorem two_max_card (S : Finset G) (d : G) :
    (({0,d} : Finset G) + shiftAll S {0,d}).card + (shiftAll S {0,d,-d}).card =
      (shiftAll S {0,d}).card + (shiftAll S {0,-d}).card := by
  rw [two_max_set]
  have hI : shiftAll S {0,d} ∩ shiftAll S {0,-d} = shiftAll S {0,d,-d} := by
    ext x
    simp only [Finset.mem_inter, mem_shiftAll, Finset.mem_insert, Finset.mem_singleton,
      or_imp, forall_and, forall_eq, add_zero]
    tauto
  rw [← hI]
  exact Finset.card_union_add_card_inter _ _

end FiniteAdd
#print axioms OSP.Paley.two_max_card
end OSP.Paley
namespace OSP.Paley
open scoped Pointwise
open scoped Pointwise
section FiniteAdd
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translate (a : G) (B : Finset G) : Finset G :=
  B.image (a+·)

theorem translate_mem {a x : G} {B : Finset G} :
    x ∈ translate a B ↔ x-a ∈ B := by
  simp only [translate, Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    convert hb using 1 <;> abel
  · intro h; exact ⟨x-a,h,by abel⟩

theorem card_translate {a : G} {B : Finset G} : (translate a B).card = B.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

def shiftPair (A : Finset G) (a b : G) : Finset G :=
  A.image (·-a) ∪ A.image (·-b)

theorem translate_inter (S A : Finset G) (a b : G) :
    translate a (shiftAll S A) ∩ translate b (shiftAll S A) = shiftAll S (shiftPair A a b) := by
  ext x
  rw [Finset.mem_inter, translate_mem, translate_mem, mem_shiftAll, mem_shiftAll, mem_shiftAll]
  constructor
  · rintro ⟨ha,hb⟩ v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      convert ha i hi using 1 <;> abel
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      convert hb i hi using 1 <;> abel
  · intro h
    constructor <;> intro i hi
    · convert h (i-a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) using 1 <;> abel
    · convert h (i-b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)) using 1 <;> abel

theorem card_shiftPair {A : Finset G} {a b : G} (ha : a ∈ A) (hb : b ∈ A) :
    (shiftPair A a b).card + 1 ≤ 2*A.card := by
  unfold shiftPair
  have z : (0:G) ∈ A.image (·-a) ∩ A.image (·-b) := by
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,sub_self a⟩,
      Finset.mem_image.mpr ⟨b,hb,sub_self b⟩⟩
  have hz := Finset.card_pos.mpr ⟨0,z⟩
  have h := Finset.card_union_add_card_inter (A.image (·-a)) (A.image (·-b))
  have hx (w:G) : (A.image (·-w)).card = A.card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  rw [hx a,hx b] at h
  omega

theorem add_three_bound (S : Finset G) {a b c : G} :
    (let A : Finset G := {a,b,c}
     (A+shiftAll S A).card + (shiftAll S (shiftPair A a b)).card ≤ 3*(shiftAll S A).card) := by
  let A : Finset G := {a,b,c}
  let B := shiftAll S A
  let U := translate a B
  let V := translate b B
  let W := translate c B
  have hEq : A+B = (U ∪ V) ∪ W := by
    ext x
    simp only [Finset.mem_add, Finset.mem_union, A, U,V,W,translate,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨d,(rfl | rfl | rfl),e,he,rfl⟩
      · exact Or.inl (Or.inl ⟨e,he,rfl⟩)
      · exact Or.inl (Or.inr ⟨e,he,rfl⟩)
      · exact Or.inr ⟨e,he,rfl⟩
    · rintro ((⟨e,he,rfl⟩ | ⟨e,he,rfl⟩) | ⟨e,he,rfl⟩)
      · exact ⟨a,Or.inl rfl,e,he,rfl⟩
      · exact ⟨b,Or.inr (Or.inl rfl),e,he,rfl⟩
      · exact ⟨c,Or.inr (Or.inr rfl),e,he,rfl⟩
  change (A+B).card + (shiftAll S (shiftPair A a b)).card ≤ 3*B.card
  rw [hEq, ← translate_inter]
  change (U ∪ V ∪ W).card + (U ∩ V).card ≤ 3*B.card
  have h₁ := Finset.card_union_add_card_inter U V
  have h₂ := Finset.card_union_le (U ∪ V) W
  have hu : U.card = B.card := card_translate
  have hv : V.card = B.card := card_translate
  have hw : W.card = B.card := card_translate
  omega

#print axioms two_max_card
#print axioms add_three_bound
end FiniteAdd
end OSP.Paley
