import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic

namespace OSP.StarBES

abbrev Trip (X Y Z : Type*) := X × Y × Z

def LinearIn {X Y Z : Type*} (L : List (Trip X Y Z)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a≠b →
    ¬(a.1=b.1 ∧ a.2.1=b.2.1) ∧
    ¬(a.1=b.1 ∧ a.2.2=b.2.2) ∧ ¬(a.2.1=b.2.1 ∧ a.2.2=b.2.2)

def Alternating {X Y Z : Type*} (a b c d : Trip X Y Z) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  a.2.2=c.2.2 ∧ b.2.2=d.2.2 ∧ a.2.2≠b.2.2 ∧
  ((a.1=b.1 ∧ b.2.1=c.2.1 ∧ c.1=d.1) ∨ (a.2.1=b.2.1 ∧ b.1=c.1 ∧ c.2.1=d.2.1))

def StarOn {X Y Z : Type*} (L : List (Trip X Y Z)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, ¬ Alternating a b c d

abbrev T := Trip (Fin 3) (Fin 3) (Fin 3)

instance (a b c d : T) : Decidable (Alternating a b c d) := by unfold Alternating; infer_instance

def witness (L : List T) : Bool :=
  L.any (fun a => L.any (fun b => L.any (fun c => L.any (fun d => decide (Alternating a b c d)))))

def linearCheck (L : List T) : Bool :=
  L.all (fun a => L.all (fun b => decide (a=b ∨
    (¬(a.1=b.1 ∧ a.2.1=b.2.1) ∧ ¬(a.1=b.1 ∧ a.2.2=b.2.2) ∧ ¬(a.2.1=b.2.1 ∧ a.2.2=b.2.2)))))

theorem acceptable_false {L : List T} (hL : LinearIn L) (hS : StarOn L) :
    (!linearCheck L || witness L) = false := by
  have hlin : linearCheck L = true := by
    unfold linearCheck
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro a ha b hb
    by_cases h : a=b
    · exact Or.inl h
    · exact Or.inr (hL a ha b hb h)
  have hwi : witness L = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    unfold witness at hh
    simp only [List.any_eq_true,decide_eq_true_eq] at hh
    obtain ⟨a,ha,b,hb,c,hc,d,hd,h⟩ := hh
    exact hS a ha b hb c hc d hd h
  simp [hlin,hwi]

def encUniverse (dim : Fin 3) : List T :=
  ((List.finRange 3).flatMap (fun i => (List.finRange 3).flatMap (fun j =>
    (List.finRange 3).map (fun k => (i,j,k))))).filter
      (fun x => decide ((if dim=0 then x.1 else if dim=1 then x.2.1 else x.2.2) ≠ 2))

def compatible (a b : T) : Bool := decide (a=b ∨
    (¬(a.1=b.1 ∧ a.2.1=b.2.1) ∧ ¬(a.1=b.1 ∧ a.2.2=b.2.2) ∧ ¬(a.2.1=b.2.1 ∧ a.2.2=b.2.2)))

def scan : List T → ℕ → List T → Bool
  | _, 0, chosen => witness chosen
  | [], _+1, _ => true
  | a::rest, k+1, chosen =>
      scan rest (k+1) chosen && (if chosen.all (compatible a) then scan rest k (a::chosen) else true)

theorem search_sound (M L chosen : List T) (k : ℕ) (hsub : L.Sublist M) (hlen : L.length=k)
    (hL : LinearIn (L++chosen)) (hS : StarOn (L++chosen)) (hscan : scan M k chosen=true) : False := by
  induction hsub generalizing k chosen with
  | slnil =>
    have hk : k=0 := hlen.symm
    subst k
    simp only [List.nil_append] at hL hS
    have hh := acceptable_false hL hS
    change witness chosen = true at hscan; rw [hscan] at hh; simp at hh
  | cons a hsub ih =>
    cases k with
    | zero =>
      have hnil : _ = [] := List.length_eq_zero_iff.mp hlen
      subst_vars
      simp only [List.nil_append] at hL hS
      have hh := acceptable_false hL hS
      change witness chosen = true at hscan; rw [hscan] at hh; simp at hh
    | succ k =>
      simp only [scan,Bool.and_eq_true] at hscan
      exact ih chosen (k+1) hlen hL hS hscan.1
  | @cons_cons u v a hsub ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      simp only [scan,Bool.and_eq_true] at hscan
      have hc : chosen.all (compatible a) = true := by
        apply List.all_eq_true.mpr
        intro b hb
        unfold compatible
        rw [decide_eq_true_eq]
        by_cases he : a=b
        · exact Or.inl he
        · exact Or.inr (hL a (by simp) b (by simp [hb]) he)
      simp only [hc, if_pos rfl] at hscan
      have equiv z : z ∈ u ++ a::chosen ↔ z∈ (a::u)++chosen := by
        simp only [List.mem_append,List.mem_cons]
        tauto
      exact ih (a::chosen) k (by simpa using hlen)
        (fun x hx y hy => hL x ((equiv x).mp hx) y ((equiv y).mp hy))
        (fun w hw x hx y hy z hz => hS w ((equiv w).mp hw) x ((equiv x).mp hx) y ((equiv y).mp hy) z ((equiv z).mp hz))
        hscan.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem tested (i : Fin 3) : scan (encUniverse i) 5 [] = true := by
  fin_cases i <;> decide

#print axioms search_sound
#print axioms tested
end OSP.StarBES
