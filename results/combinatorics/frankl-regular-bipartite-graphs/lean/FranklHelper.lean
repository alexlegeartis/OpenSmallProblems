import FranklTypeMode
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Lemmas

open Finset Function
open scoped BigOperators
namespace OSP.Frankl
namespace Helper

variable {α : Type*} [DecidableEq α]

def Closed (F : Finset (Finset α)) : Prop :=
  ∀ A∈F, ∀ B∈F, A∪B∈F

abbrev Alphabet (F : Finset (Finset α)) (j : ℕ) :=
  Option (Fin j → ↥F)

abbrev Bit (α : Type*) (j : ℕ) := Option (Fin j × α)

def mark {F : Finset (Finset α)} {j : ℕ} (w : Alphabet F j) : Prop := w=none

def data {F : Finset (Finset α)} {j : ℕ} (w : Alphabet F j) (i : Bit α j) : Prop :=
  match w,i with
  | none,_ => True
  | some _,none => False
  | some u,some (k,x) => x∈(u k).val

instance markDecidable {F : Finset (Finset α)} {j : ℕ} (w : Alphabet F j) :
    Decidable (mark w) := inferInstanceAs (Decidable (w=none))

instance dataDecidable {F : Finset (Finset α)} {j : ℕ} (w : Alphabet F j) (i : Bit α j) :
    Decidable (data w i) := by
  cases w <;> cases i <;> unfold data <;> infer_instance

def join {F : Finset (Finset α)} {j : ℕ} (hF : Closed F) :
    Alphabet F j → Alphabet F j → Alphabet F j
  | some u,some v => some (fun i =>
    ⟨(u i).val ∪ (v i).val,hF (u i) (u i).property (v i) (v i).property⟩)
  | _,_ => none

@[simp] theorem join_mark {F : Finset (Finset α)} {j : ℕ} (hF : Closed F)
    (u v : Alphabet F j) : mark (join hF u v) ↔ mark u ∨ mark v := by
  cases u <;> cases v <;> simp [join,mark]

@[simp] theorem join_data {F : Finset (Finset α)} {j : ℕ} (hF : Closed F)
    (u v : Alphabet F j) (i : Bit α j) :
    data (join hF u v) i ↔ data u i ∨ data v i := by
  cases u <;> cases v <;> cases i <;> simp [join,data]

theorem data_injective {F : Finset (Finset α)} {j : ℕ} {u v : Alphabet F j}
    (h : ∀ i, data u i ↔ data v i) : u=v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => exact ((h none).mp trivial).elim
  | some u =>
    cases v with
    | none => exact ((h none).mpr trivial).elim
    | some v =>
      congr 1
      funext i
      apply Subtype.ext
      ext x
      exact h (some (i,x))

/-- The helper join is a literal semilattice: order is the inclusion of the
underlying bit sets. -/
@[instance_reducible] def semilattice {F : Finset (Finset α)} {j : ℕ} (hF : Closed F) :
    SemilatticeSup (Alphabet F j) where
  le u v := ∀ i, data u i → data v i
  lt u v := (∀ i, data u i → data v i) ∧ ¬ (∀ i, data v i → data u i)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ _ h := h
  le_trans _ _ _ h h' i hi := h' i (h i hi)
  le_antisymm _ _ h h' := data_injective (fun i => ⟨h i,h' i⟩)
  sup := join hF
  le_sup_left _ _ _ h := (join_data ..).mpr (Or.inl h)
  le_sup_right _ _ _ h := (join_data ..).mpr (Or.inr h)
  sup_le _ _ _ h h' i hi := ((join_data ..).mp hi).elim (h i) (h' i)

theorem marked_top {F : Finset (Finset α)} {j : ℕ} (i : Bit α j) :
    data (none : Alphabet F j) i := trivial

theorem marker_is_data {F : Finset (Finset α)} {j : ℕ} (w : Alphabet F j) :
    data w none ↔ mark w := by
  cases w <;> simp [data,mark]

def N (F : Finset (Finset α)) (j : ℕ) : ℕ := F.card^j

theorem card_unmarked {F : Finset (Finset α)} {j : ℕ} :
    Fintype.card (Fin j→ ↥F) = N F j := by
  classical
  simp [N]

def law {F : Finset (Finset α)} {j : ℕ} (v : ℚ) : Alphabet F j → ℚ
  | none => 1-v
  | some _ => v/N F j

theorem law_pos {F : Finset (Finset α)} {j : ℕ} (hF : F.Nonempty) {v : ℚ}
    (hv : 0<v) (hv' : v<1) (w : Alphabet F j) : 0<law v w := by
  have hn : 0<(N F j : ℚ) := by
    exact_mod_cast pow_pos (card_pos.mpr hF) j
  cases w with
  | none => exact sub_pos.mpr hv'
  | some u => exact div_pos hv hn

theorem law_left_monotone {F : Finset (Finset α)} {j : ℕ} (hF : Closed F)
    {v : ℚ} (h : v/N F j ≤ 1-v) (u w : Alphabet F j) :
    law v u ≤ law v (join hF u w) := by
  cases u <;> cases w <;> simp [join,law,h]

theorem law_right_monotone {F : Finset (Finset α)} {j : ℕ} (hF : Closed F)
    {v : ℚ} (h : v/N F j ≤ 1-v) (u w : Alphabet F j) :
    law v w ≤ law v (join hF u w) := by
  cases u <;> cases w <;> simp [join,law,h]

theorem law_sum {F : Finset (Finset α)} {j : ℕ} (hF : F.Nonempty) (v : ℚ) :
    (∑ w : Alphabet F j, law v w)=1 := by
  classical
  rw [Fintype.sum_option]
  have hn : (N F j : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos (card_pos.mpr hF) j).ne'
  simp only [law,sum_const,card_univ,card_unmarked,nsmul_eq_mul]
  field_simp
  ring

theorem law_marker_absent {F : Finset (Finset α)} {j : ℕ} (hF : F.Nonempty) (v : ℚ) :
    (∑ w : Alphabet F j, if ¬mark w then law v w else 0) = v := by
  classical
  rw [Fintype.sum_option]
  have hn : (N F j : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos (card_pos.mpr hF) j).ne'
  simp only [mark,not_true_eq_false,if_false,Option.some_ne_none,not_false_eq_true,if_true,law,zero_add,
    sum_const,card_univ,card_unmarked,nsmul_eq_mul]
  field_simp

theorem law_inherited_absent {F : Finset (Finset α)} {j : ℕ} (hF : F.Nonempty) (v : ℚ)
    (p : Fin j) (x : α) :
    (∑ w : Alphabet F j, if ¬data w (.some (p,x)) then law v w else 0) =
      v * ((F.filter (fun A => x∉A)).card : ℚ) / F.card := by
  classical
  rw [Fintype.sum_option]
  have hz : (if ¬data (none : Alphabet F j) (.some (p,x)) then law v (none : Alphabet F j) else 0) = 0 := by
    simp [data]
  rw [hz,zero_add]
  have hh : (∑ w : Fin j→ ↥F, if ¬data (.some w) (.some (p,x)) then law v (some w) else 0) =
      (∑ w : Fin j→ ↥F, if x∉(w p).val then v/N F j else 0) := by
    apply sum_congr rfl
    intro w _
    by_cases h : x∈(w p).val <;> simp [data,law,h]
  rw [hh]
  let β := ↥F
  let W := univ.filter (fun w : Fin j→β => x∉(w p).val)
  let Q := univ.filter (fun a : β => x∉a.val)
  have hW : W = Fintype.piFinset (fun i : Fin j => if i=p then Q else univ) := by
    ext w
    simp only [W,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i=p
      · subst i; simp [Q,h]
      · simp [hi]
    · intro h
      simpa [Q] using h p
  have hQ : Q.card = (F.filter (fun A => x∉A)).card := by
    symm
    apply card_bij (fun A h => (⟨A,(mem_filter.mp h).1⟩ : β))
    · intro A h
      simp [Q,(mem_filter.mp h).2]
    · intro A _ B _ h
      exact congrArg Subtype.val h
    · intro a ha
      exact ⟨a.val,mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩,Subtype.ext rfl⟩
  have hj : 0<j := Nat.zero_lt_of_lt p.isLt
  have hcnt : W.card = Q.card * F.card^(j-1) := by
    rw [hW,Fintype.card_piFinset]
    rw [← prod_erase_mul _ _ (mem_univ p)]
    simp only [if_true]
    rw [prod_congr rfl (g:=fun _=> F.card) (fun i hi => by
      rw [if_neg (mem_erase.mp hi).1,card_univ,Fintype.card_coe]),prod_const,
      card_erase_of_mem (mem_univ p),card_univ,Fintype.card_fin,mul_comm]
  have hf : (F.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  have he : (∑ w : Fin j→β, if x∉(w p).val then v/N F j else 0) =
      ∑ _w ∈ W, v/N F j := (Finset.sum_filter (s := (univ:Finset (Fin j→β))) _ _).symm
  rw [he,sum_const,nsmul_eq_mul,hcnt,hQ,Nat.cast_mul,Nat.cast_pow,N]
  have hj' : ((F.card:ℚ)^j) = (F.card:ℚ)^(j-1)*F.card := by
    rw [← pow_succ,show j-1+1=j by omega]
  rw [Nat.cast_pow,hj']
  field_simp

theorem law_data_absent {F : Finset (Finset α)} {j : ℕ} (hF : F.Nonempty) (v : ℚ)
    (i : Bit α j) :
    (∑ w : Alphabet F j, if ¬data w i then law v w else 0) =
      v * (match i with
        | none => 1
        | some (_,x) => ((F.filter (fun A => x∉A)).card : ℚ) / F.card) := by
  cases i with
  | none =>
    simp only [mul_one]
    simpa only [marker_is_data] using law_marker_absent (j:=j) hF v
  | some z =>
    obtain ⟨p,x⟩ := z
    change _ = v * (((F.filter (fun A => x∉A)).card : ℚ) / F.card)
    rw [← mul_div_assoc]
    exact law_inherited_absent hF v p x

theorem common_helper_size {H : Type*} [Fintype H] {F : Finset (Finset α)}
    (hF : 1<F.card) (v : H→ℚ) (hv : ∀ h, v h<1) :
    ∃ j : ℕ, 0<j ∧ ∀ h, v h / N F j ≤ 1-v h := by
  classical
  have hz : (1:ℚ)<F.card := by exact_mod_cast hF
  have e (h : H) : ∃ m : ℕ, v h/(1-v h) < (m:ℚ) := exists_nat_gt _
  choose m hm using e
  let j := (univ : Finset H).sup m+1
  refine ⟨j,by dsimp [j]; omega,?_⟩
  intro h
  have hmj : m h≤j := (Finset.le_sup (mem_univ h)).trans (Nat.le_succ _)
  have hpowNat (k : ℕ) : k+1≤F.card^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hh := Nat.mul_le_mul ih (show 2≤F.card by omega)
      omega
  have had : (m h:ℚ) ≤ (F.card:ℚ)^j := by
    exact_mod_cast hmj.trans (Nat.le_of_succ_le (hpowNat j))
  have hpow := (hm h).le.trans had
  have hD : (0:ℚ)<(F.card:ℚ)^j := pow_pos (by linarith) _
  simp only [N,Nat.cast_pow]
  apply (div_le_iff₀ hD).mpr
  simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr (hv h))).mp hpow

#print axioms semilattice
#print axioms law_sum
#print axioms law_inherited_absent
end Helper
end OSP.Frankl
