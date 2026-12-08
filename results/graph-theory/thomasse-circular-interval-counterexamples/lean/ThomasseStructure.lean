import ThomasseBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace OSP.Thomasse
open Finset

def ShortFree {V : Type*} (E : V→V→Prop) : Prop :=
  (∀ a, ¬E a a) ∧ (∀ a b, ¬(E a b ∧ E b a)) ∧
    ∀ a b c, ¬(E a b ∧ E b c ∧ E c a)

def MaximalShortFree {V : Type*} (E : V→V→Prop) : Prop :=
  ShortFree E ∧ ∀ F : V→V→Prop, (∀ a b, E a b → F a b) → ShortFree F →
    ∀ a b, F a b → E a b

theorem maximal (r : ℕ) (hr : 3≤r) : MaximalShortFree (arc r) := by
  refine ⟨⟨no_loop r,no_digon r hr,no_triangle r hr⟩,?_⟩
  intro F hF hf a b hab
  by_contra H
  have hne : a≠b := by intro h; subst b; exact hf.1 _ hab
  have hba : ¬arc r b a := fun hh=>hf.2.1 a b ⟨hab,hF _ _ hh⟩
  obtain ⟨w,hw,hw'⟩ := two_step_missing r hr b a hne.symm hba H
  exact hf.2.2 a b w ⟨hab,hF _ _ hw,hF _ _ hw'⟩

def stepFinset (r : ℕ) : Finset ℕ := insert (r+1) (Finset.Icc 1 (r-1))

lemma mem_stepFinset (r s : ℕ) : s∈stepFinset r ↔ step r s := by
  unfold stepFinset step
  simp only [Finset.mem_insert,Finset.mem_Icc]
  omega

lemma card_stepFinset (r : ℕ) (hr : 3≤r) : (stepFinset r).card=r := by
  unfold stepFinset
  rw [Finset.card_insert_of_notMem (by simp),Nat.card_Icc]
  omega

lemma short_cast_injective (r : ℕ) : Set.InjOn (fun s : ℕ=>(s:Vertex r)) (stepFinset r : Set ℕ) := by
  intro a ha b hb he
  have A : a<order r := by
    have := (step_small ((mem_stepFinset r a).1 ha)).2
    unfold order; omega
  have B : b<order r := by
    have := (step_small ((mem_stepFinset r b).1 hb)).2
    unfold order; omega
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt A,ZMod.val_natCast_of_lt B] at hh

theorem directed_regular (r : ℕ) (hr : 3≤r) (a : Vertex r) :
    ((univ : Finset (Vertex r)).filter (arc r a)).card=r ∧
    ((univ : Finset (Vertex r)).filter (fun b=>arc r b a)).card=r := by
  have hout : ((univ : Finset (Vertex r)).filter (arc r a)) =
      (stepFinset r).image (fun s : ℕ => a+(s:Vertex r)) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      exact ⟨(b-a).val,(mem_stepFinset _ _).2 h,by rw [ZMod.natCast_zmod_val]; abel⟩
    · rintro ⟨s,hs,rfl⟩
      exact arc_add_nat r a ((mem_stepFinset _ _).1 hs)
  have hin : ((univ : Finset (Vertex r)).filter (fun b => arc r b a)) =
      (stepFinset r).image (fun s : ℕ => a-(s:Vertex r)) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      exact ⟨(a-b).val,(mem_stepFinset _ _).2 h,by rw [ZMod.natCast_zmod_val]; abel⟩
    · rintro ⟨s,hs,rfl⟩
      have he : a=a-(s:Vertex r)+(s:Vertex r) := by abel
      conv_rhs => rw [he]
      exact arc_add_nat r _ ((mem_stepFinset _ _).1 hs)
  constructor
  · rw [hout,Finset.card_image_of_injOn,card_stepFinset r hr]
    intro x hx y hy h
    exact short_cast_injective r hx hy (add_left_cancel h)
  · rw [hin,Finset.card_image_of_injOn,card_stepFinset r hr]
    intro x hx y hy h
    exact short_cast_injective r hx hy (sub_right_injective h)

/-- Clockwise order starting at the first vertex, using representatives modulo n. -/
def Clockwise {V : Type*} {n : ℕ} (f : V≃ZMod n) (u v w : V) : Prop :=
  u≠v ∧ u≠w ∧ v≠w ∧ (f v-f u).val < (f w-f u).val

/-- Chudnovsky–Seymour–Sullivan (2008), §5. -/
def CircularInterval {V : Type*} (n : ℕ) (E : V→V→Prop) : Prop :=
  ∃ f : V≃ZMod n, ∀ u v w, Clockwise f u v w → E u w → E u v ∧ E v w

theorem circular_out_clique {V : Type*} {n : ℕ} [NeZero n] (E : V→V→Prop)
    (h : CircularInterval n E) (u v w : V)
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (h1 : E u v) (h2 : E u w) :
    E v w ∨ E w v := by
  obtain ⟨f,hf⟩ := h
  have hd : (f v-f u).val≠(f w-f u).val := by
    intro h
    have he := congrArg (fun x : ℕ => (x:ZMod n)) h
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he
    exact hvw (f.injective (sub_left_injective he))
  rcases lt_or_gt_of_ne hd with H|H
  · exact Or.inl (hf u v w ⟨huv,huw,hvw,H⟩ h2).2
  · exact Or.inr (hf u w v ⟨huw,huv,hvw.symm,H⟩ h1).2

theorem not_circular (r : ℕ) (hr : 3≤r) : ¬CircularInterval (order r) (arc r) := by
  intro h
  let a : Vertex r := 1
  let b : Vertex r := (r+1:ℕ)
  have h1 : arc r 0 a := by simpa [a] using unit_arc r hr (0:Vertex r)
  have h2 : arc r 0 b := by simpa [b] using arc_add_nat r 0 (s:=r+1) (Or.inr rfl)
  have ha : (0:Vertex r)≠a := by intro h; rw [←h] at h1; exact no_loop r 0 h1
  have hb : (0:Vertex r)≠b := by intro h; rw [←h] at h2; exact no_loop r 0 h2
  have hD : (b-a).val=r := by
    have he : b-a=(r:Vertex r) := by dsimp [a,b]; push_cast; abel
    rw [he,ZMod.val_natCast_of_lt (by unfold order; omega)]
  have hab : a≠b := by intro he; rw [he,sub_self,ZMod.val_zero] at hD; omega
  have hD' := diff_back r hab
  rw [hD] at hD'
  have hna : ¬arc r a b := by unfold arc; rw [hD]; simp [step]
  have hnb : ¬arc r b a := by
    unfold arc
    rw [hD']
    unfold step order
    omega
  exact (circular_out_clique _ h 0 a b ha hb hab h1 h2).elim hna hnb

theorem densities_approach (c : ℝ) (hc : c < (1:ℝ)/3) :
    ∃ r : ℕ, 3≤r ∧ c<(r:ℝ)/(order r:ℝ) := by
  have hpos : 0<1-3*c := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (max 3 (2*c/(1-3*c)))
  have hr₃ : 3≤r := by
    have hh := (le_max_left (3:ℝ) (2*c/(1-3*c))).trans hr.le
    exact_mod_cast hh
  refine ⟨r,hr₃,?_⟩
  apply (lt_div_iff₀ (show 0<(order r:ℝ) by unfold order; positivity)).2
  have h := (div_lt_iff₀ hpos).1 ((le_max_right (3:ℝ) (2*c/(1-3*c))).trans_lt hr)
  unfold order
  push_cast
  nlinarith only [h]

#print axioms maximal
#print axioms directed_regular
#print axioms not_circular
end OSP.Thomasse
