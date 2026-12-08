import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace OSP.Thomasse

def order (r : ℕ) := 3*r+2
instance (r : ℕ) : NeZero (order r) := ⟨by unfold order; omega⟩
abbrev Vertex (r : ℕ) := ZMod (order r)
def step (r s : ℕ) : Prop := (1≤s ∧ s<r) ∨ s=r+1
def arc (r : ℕ) (a b : Vertex r) : Prop := step r (b-a).val
instance (r : ℕ) : DecidableRel (arc r) := fun a b => by
  unfold arc step
  infer_instance

lemma arc_translate (r : ℕ) (p a b : Vertex r) :
    arc r (a+p) (b+p) ↔ arc r a b := by
  unfold arc
  rw [add_sub_add_right_eq_sub]

lemma step_small {r s : ℕ} (h : step r s) : 0<s ∧ s≤r+1 := by
  unfold step at h
  omega

lemma arc_add_nat (r : ℕ) (a : Vertex r) {s : ℕ} (hs : step r s) :
    arc r a (a+(s:Vertex r)) := by
  have hbound : s<order r := by have := (step_small hs).2; unfold order; omega
  unfold arc
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hbound]
  exact hs

lemma unit_arc (r : ℕ) (hr : 3≤r) (a : Vertex r) : arc r a (a+1) := by
  exact arc_add_nat r a (s:=1) (Or.inl ⟨by norm_num,by omega⟩)

lemma no_loop (r : ℕ) (a : Vertex r) : ¬arc r a a := by
  unfold arc step
  simp

lemma diff_back (r : ℕ) {a b : Vertex r} (hne : a≠b) :
    (a-b).val=order r-(b-a).val := by
  haveI : NeZero (b-a) := ⟨sub_ne_zero.mpr hne.symm⟩
  rw [show a-b= -(b-a) by abel,ZMod.val_neg_of_ne_zero]

lemma no_digon (r : ℕ) (hr : 3≤r) (a b : Vertex r) :
    ¬(arc r a b ∧ arc r b a) := by
  rintro ⟨hab,hba⟩
  have hne : a≠b := by intro h; subst b; exact no_loop r a hab
  have hh := diff_back r hne
  have H1 := step_small hab
  have H2 := step_small hba
  have hLt : (b-a).val<order r := ZMod.val_lt _
  have ho : order r=3*r+2 := rfl
  omega

lemma no_triangle (r : ℕ) (hr : 3≤r) (a b c : Vertex r) :
    ¬(arc r a b ∧ arc r b c ∧ arc r c a) := by
  rintro ⟨hab,hbc,hca⟩
  let A := (b-a).val
  let B := (c-b).val
  let C := (a-c).val
  have ha : step r A := hab
  have hb : step r B := hbc
  have hc : step r C := hca
  have hh : ((A+B+C:ℕ):Vertex r)=0 := by
    push_cast
    dsimp [A,B,C]
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    abel
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hh
  obtain ⟨k,hk⟩ := hdiv
  have hsA := step_small ha
  have hsB := step_small hb
  have hsC := step_small hc
  have hk1 : k=1 := by
    by_contra h
    have hpos : 0<k := by
      by_contra! H
      have H' : k=0 := by omega
      simp [H'] at hk
      omega
    have hK : 2≤k := by omega
    have hP := Nat.mul_le_mul_left (order r) hK
    unfold order at hk hP
    omega
  rw [hk1,mul_one] at hk
  unfold order at hk
  unfold step at ha hb hc
  omega

lemma missed_has_two_steps (r s : ℕ) (hr : 3≤r) (hpos : 0<s) (hs : s<order r)
    (hA : ¬step r s) (hB : ¬step r (order r-s)) :
    ∃ u v : ℕ, step r u ∧ step r v ∧ u+v=s := by
  have hRange : s=r ∨ (r+2≤s ∧ s≤2*r) ∨ s=2*r+2 := by
    unfold order step at *
    omega
  by_cases h : s≤2*r-2
  · let u := max 1 (s-(r-1))
    let v := s-u
    have h2 : 2≤s := by omega
    have hU : 1≤u ∧ u<r := by dsimp [u]; omega
    have hV : 1≤v ∧ v<r := by dsimp [v,u]; omega
    exact ⟨u,v,Or.inl hU,Or.inl hV,by dsimp [v,u]; omega⟩
  · rcases hRange with hs|⟨hl,hu⟩|hs
    · omega
    · exact ⟨r+1,s-(r+1),Or.inr rfl,Or.inl ⟨by omega,by omega⟩,by omega⟩
    · exact ⟨r+1,r+1,Or.inr rfl,Or.inr rfl,by omega⟩

theorem two_step_missing (r : ℕ) (hr : 3≤r) (a b : Vertex r)
    (hne : a≠b) (hab : ¬arc r a b) (hba : ¬arc r b a) :
    ∃ w, arc r a w ∧ arc r w b := by
  let d := (b-a).val
  have hp : 0<d := by
    by_contra! H
    have H₀ : (b-a).val=0 := Nat.eq_zero_of_le_zero H
    have h0 : b-a=0 := by rw [←ZMod.natCast_zmod_val (b-a),H₀,Nat.cast_zero]
    exact hne ((sub_eq_zero.mp h0).symm)
  have hB : ¬step r (order r-d) := by
    rw [show order r-d=(a-b).val from (diff_back r hne).symm]
    exact hba
  obtain ⟨u,v,hu,hv,h⟩ := missed_has_two_steps r d hr hp (ZMod.val_lt _) hab hB
  let w := a+(u:Vertex r)
  have hc : w+(v:Vertex r)=b := by
    dsimp [w]
    rw [add_assoc,←Nat.cast_add,h]
    dsimp [d]
    rw [ZMod.natCast_zmod_val]
    abel
  exact ⟨w,arc_add_nat r a hu,by rw [←hc]; exact arc_add_nat r w hv⟩

#print axioms no_triangle
#print axioms two_step_missing
end OSP.Thomasse
