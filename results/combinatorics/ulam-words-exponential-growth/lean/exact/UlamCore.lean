import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Count
import Lean.Elab.Tactic.Omega
/- OSP binary Ulam words, Section 4. The finite safe-state checker and its
connection to the recursively defined Ulam predicate are external inputs. -/
namespace OSP.UlamPathGrowth

/-- Branches cost one or three four-bit units. -/
def cost : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 3 else 1) + cost bs

def paths : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | 2 => [[false,false]]
  | t+3 => (paths (t+2)).map (List.cons false) ++ (paths t).map (List.cons true)

private theorem path_cost (t : Nat) (p : List Bool) (hm : p ∈ paths t) : cost p = t := by
  induction t using Nat.strongRecOn generalizing p with
  | ind t ih =>
    match t with
    | 0 => simp [paths] at hm; subst p; rfl
    | 1 => simp [paths] at hm; subst p; rfl
    | 2 => simp [paths] at hm; subst p; rfl
    | t+3 =>
      rw [paths, List.mem_append] at hm
      rcases hm with h | h
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        have hh := ih (t+2) (by omega) q hq
        simp [cost,hh]; omega
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        have hh := ih t (by omega) q hq
        simp [cost,hh]; omega

def count (t : Nat) : Nat := (paths t).length

private theorem count_step (t : Nat) : count (t+3) = count (t+2) + count t := by
  simp [count,paths]

private def lower (t : Nat) : Prop := 11^(4*t) ≤ count t * 10^(4*t+8)

/-- Exact recurrence lower bound using the rational base 11/10. This is
strictly weaker than the paper's exact real root, but still exponential. -/
theorem scaled_count (t : Nat) : 11^(4*t) ≤ count t * 10^(4*t+8) := by
  have hh : ∀ t, lower t ∧ lower (t+1) ∧ lower (t+2) := by
    intro t
    induction t with
    | zero => exact ⟨by unfold lower; decide, by unfold lower; decide, by unfold lower; decide⟩
    | succ t ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      change lower (t+3)
      unfold lower
      have h0 := Nat.mul_le_mul_right (10^12) ih.1
      have h2 := Nat.mul_le_mul_right (10^4) ih.2.2
      have hA : 4*t+8+12 = 4*(t+3)+8 := by omega
      have hB : 4*(t+2)+8+4 = 4*(t+3)+8 := by omega
      have hC : 4*(t+2) = 4*t+8 := by omega
      have hD : 4*(t+3) = 4*t+12 := by omega
      rw [Nat.mul_assoc, ← Nat.pow_add, hA] at h0
      rw [Nat.mul_assoc, ← Nat.pow_add, hB, hC, Nat.pow_add 11 (4*t) 8] at h2
      calc
        11^(4*(t+3)) = 11^(4*t)*11^12 := by rw [hD,Nat.pow_add]
        _ ≤ 11^(4*t)*(11^8*10^4+10^12) := Nat.mul_le_mul_left _ (by decide)
        _ = (11^(4*t)*11^8)*10^4 + 11^(4*t)*10^12 := by rw [Nat.mul_add,Nat.mul_assoc]
        _ ≤ count (t+2)*10^(4*(t+3)+8) + count t*10^(4*(t+3)+8) := Nat.add_le_add h2 h0
        _ = count (t+3)*10^(4*(t+3)+8) := by rw [count_step,Nat.add_mul]
  exact (hh t).1

/-- Prefix-discriminating branch output. The terminal suffix may depend on the
last state (as for the equal-length returns followed by a fixed ending). -/
structure Encoder (S : Type) where
  head : S → Bool → Bool
  tail : S → Bool → List Bool
  step : S → Bool → S
  last : S → List Bool
  separated : ∀ s, head s false ≠ head s true

def spell {S : Type} (E : Encoder S) (s : S) : List Bool → List Bool
  | [] => E.last s
  | b::bs => E.head s b :: (E.tail s b ++ spell E (E.step s b) bs)

private theorem append_cancel {V : Type} (xs ys zs : List V) (h : xs++ys=xs++zs) : ys=zs := by
  induction xs with
  | nil => exact h
  | cons a ts ih => exact ih (List.cons.inj h).2

/-- Equality of costs eliminates proper-prefix collisions, and different
first branch labels force different emitted words, even with terminal suffixes. -/
theorem spell_injective_on_cost {S : Type} (E : Encoder S) (s : S) (p q : List Bool)
    (hc : cost p = cost q) (he : spell E s p = spell E s q) : p = q := by
  induction p generalizing q s with
  | nil =>
    cases q with
    | nil => rfl
    | cons b bs => cases b <;> simp [cost] at hc <;> omega
  | cons b bs ih =>
    cases q with
    | nil => cases b <;> simp [cost] at hc <;> omega
    | cons a as =>
      have hs := List.cons.inj he
      have hab : b = a := by
        cases b <;> cases a
        · rfl
        · exact False.elim (E.separated s hs.1)
        · exact False.elim (E.separated s hs.1.symm)
        · rfl
      subst a
      congr 1
      apply ih (E.step s b) as
      · simp only [cost] at hc; omega
      · exact append_cancel _ _ _ hs.2

theorem spell_injective_on_paths {S : Type} (E : Encoder S) (s : S) {t : Nat}
    {p q : List Bool} (hp : p ∈ paths t) (hq : q ∈ paths t)
    (he : spell E s p = spell E s q) : p = q :=
  spell_injective_on_cost E s p q ((path_cost t p hp).trans (path_cost t q hq).symm) he

/-- The exact 53-bit-return / residue-ending arithmetic. -/
theorem length_schedule (n : Nat) (hn : 95 ≤ n) :
    ∃ t k : Nat, (k=0 ∨ k=1 ∨ k=14 ∨ k=11) ∧ n = 81+4*t+k := by
  let d := (n-81)%4
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  let k := if d=0 then 0 else if d=1 then 1 else if d=2 then 14 else 11
  refine ⟨(n-81-k)/4,k,?_,?_⟩
  · rcases hd with a | a | a | a <;> simp [k,a]
  · rcases hd with a | a | a | a <;> simp [k,a] <;> omega

end OSP.UlamPathGrowth
#print axioms OSP.UlamPathGrowth.scaled_count
#print axioms OSP.UlamPathGrowth.spell_injective_on_paths
#print axioms OSP.UlamPathGrowth.length_schedule

namespace OSP.UlamPathGrowth

private theorem nodup_map_of_local_injective {V W : Type} (f : V → W) (xs : List V)
    (hn : xs.Nodup) (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hn).2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have hh := hi y (by simp [hy]) x (by simp) he
    exact (List.nodup_cons.mp hn).1 (hh ▸ hy)

private theorem nodup_disjoint_append {V : Type} (xs ys : List V) (h₁ : xs.Nodup)
    (h₂ : ys.Nodup) (hd : ∀ a ∈ xs, a ∉ ys) : (xs++ys).Nodup := by
  induction xs with
  | nil => exact h₂
  | cons a as ih =>
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp h₁).2 (fun b hb => hd b (by simp [hb]))⟩
    intro hm
    exact (List.mem_append.mp hm).elim (List.nodup_cons.mp h₁).1 (hd a (by simp))

theorem paths_nodup (t : Nat) : (paths t).Nodup := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => simp [paths]
    | 1 => simp [paths]
    | 2 => simp [paths]
    | t+3 =>
      rw [paths]
      apply nodup_disjoint_append
      · exact nodup_map_of_local_injective _ _ (ih (t+2) (by omega))
          (fun _ _ _ _ h => (List.cons.inj h).2)
      · exact nodup_map_of_local_injective _ _ (ih t (by omega))
          (fun _ _ _ _ h => (List.cons.inj h).2)
      · intro a ha hb
        obtain ⟨c,_,hc⟩ := List.mem_map.mp ha
        obtain ⟨d,_,hd⟩ := List.mem_map.mp hb
        have h := (List.cons.inj (hc.trans hd.symm)).1
        cases h

private theorem spell_length {S : Type} (E : Encoder S) (k : Nat)
    (hl : ∀ s, (E.last s).length = 53+k)
    (hb : ∀ s b, (E.tail s b).length + 1 = 4*(if b then 3 else 1))
    (s : S) (p : List Bool) : (spell E s p).length = 53+k+4*cost p := by
  induction p generalizing s with
  | nil => simpa [spell,cost] using hl s
  | cons b ps ih =>
    simp only [spell,cost,List.length_cons,List.length_append,ih]
    have h := hb s b
    omega

/-- Conditional on the finite automaton's validity/acceptance input, construct
an actual duplicate-free list of accepted length-n words with exponential size.
U should be instantiated with the predicate of recursively defined Ulam words. -/
theorem eventual_distinct_words {S : Type} (U : List Bool → Prop)
    (seed : List Bool) (hs : seed.length = 28) (s : S) (E : Nat → Encoder S)
    (last_length : ∀ k st, ((E k).last st).length = 53+k)
    (branch_length : ∀ k st b, ((E k).tail st b).length + 1 = 4*(if b then 3 else 1))
    (accepted : ∀ k, (k=0 ∨ k=1 ∨ k=14 ∨ k=11) →
      ∀ t p, p ∈ paths t → U (seed ++ spell (E k) s p))
    (n : Nat) (hn : 95 ≤ n) :
    ∃ words : List (List Bool), words.Nodup ∧
      (∀ w ∈ words, U w ∧ w.length=n) ∧ 11^(n-103) ≤ words.length*10^n := by
  obtain ⟨t,k,hk,hnt⟩ := length_schedule n hn
  let f := fun p => seed ++ spell (E k) s p
  refine ⟨(paths t).map f, ?_, ?_, ?_⟩
  · exact nodup_map_of_local_injective f _ (paths_nodup t) (fun p hp q hq h =>
      spell_injective_on_paths (E k) s hp hq (append_cancel _ _ _ h))
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    refine ⟨accepted k hk t p hp, ?_⟩
    simp only [f,List.length_append,hs,spell_length (E k) k (last_length k) (branch_length k),path_cost t p hp]
    omega
  · rw [List.length_map]
    have hle : n-103 ≤ 4*t := by rcases hk with a | a | a | a <;> omega
    have hge : 4*t+8 ≤ n := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hle)
      (Nat.le_trans (scaled_count t) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hge)))

end OSP.UlamPathGrowth
#print axioms OSP.UlamPathGrowth.paths_nodup
#print axioms OSP.UlamPathGrowth.eventual_distinct_words

namespace OSP.UlamPathGrowth

/-- Upgrade from the local validity certificate: a seed state, one transition
rule valid on each state class, and an accepting return plus ending. -/
theorem eventual_words_of_local_certificate {S : Type} (U : List Bool → Prop)
    (InState : S → List Bool → Prop)
    (seed : List Bool) (hs : seed.length = 28) (s : S) (seedState : InState s seed)
    (E : Nat → Encoder S)
    (last_length : ∀ k st, ((E k).last st).length = 53+k)
    (branch_length : ∀ k st b, ((E k).tail st b).length + 1 = 4*(if b then 3 else 1))
    (stepState : ∀ k st b w, InState st w → InState ((E k).step st b)
      (w ++ (E k).head st b :: (E k).tail st b))
    (finishState : ∀ k, (k=0 ∨ k=1 ∨ k=14 ∨ k=11) →
      ∀ st w, InState st w → U (w ++ (E k).last st))
    (n : Nat) (hn : 95 ≤ n) :
    ∃ words : List (List Bool), words.Nodup ∧
      (∀ w ∈ words, U w ∧ w.length=n) ∧ 11^(n-103) ≤ words.length*10^n := by
  apply eventual_distinct_words U seed hs s E last_length branch_length _ n hn
  intro k hk _ p _
  have hh : ∀ (q : List Bool) st w, InState st w → U (w ++ spell (E k) st q) := by
    intro q
    induction q with
    | nil => intro st w hw; exact finishState k hk st w hw
    | cons b bs ih =>
      intro st w hw
      have hh := ih _ _ (stepState k st b w hw)
      simpa only [spell, List.append_assoc, List.cons_append] using hh
  exact hh p s seed seedState

end OSP.UlamPathGrowth
#print axioms OSP.UlamPathGrowth.eventual_words_of_local_certificate
namespace OSP.UlamExact
abbrev Word := List Bool

def cut (w : Word) (j : ℕ) : Word × Word :=
  (w.take (w.length-j), w.drop (w.length-j))

def atCut (u : Word → Bool) (w : Word) (j : ℕ) : Bool :=
  let p := cut w j
  decide (p.1 ≠ p.2) && u p.1 && u p.2

def countCuts (u : Word → Bool) (w : Word) : ℕ :=
  (List.range (w.length-1)).countP (fun j => atCut u w (j+1))

def fuel : ℕ → Word → Bool
  | 0, _ => false
  | n+1,w => if w.length=1 then true else decide (countCuts (fuel n) w = 1)

def ulam (w : Word) : Bool := fuel w.length w

theorem countCuts_congr (w : Word) (u v : Word → Bool)
    (h : ∀ a : Word, a.length < w.length → u a = v a) :
    countCuts u w = countCuts v w := by
  unfold countCuts
  apply List.countP_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  unfold atCut cut
  have ha : (w.take (w.length-(j+1))).length < w.length := by
    rw [List.length_take]; omega
  have hb : (w.drop (w.length-(j+1))).length < w.length := by
    rw [List.length_drop]; omega
  simp only [h _ ha, h _ hb]

theorem fuel_stable (w : Word) (m n : ℕ) (hm : w.length ≤ m) (hn : w.length ≤ n) :
    fuel m w = fuel n w := by
  induction hk : w.length using Nat.strongRecOn generalizing w m n with
  | ind k ih =>
    by_cases h0 : w = []
    · subst w
      cases m <;> cases n <;> simp [fuel,countCuts]
    · have hl : 0 < w.length := List.length_pos_iff.mpr h0
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [fuel,fuel]
      congr 2
      apply congrArg (· = 1)
      apply countCuts_congr
      intro a ha
      exact ih a.length (by omega) a m n (by omega) (by omega) rfl

theorem ulam_rule (w : Word) :
    ulam w = if w.length=1 then true else decide (countCuts ulam w = 1) := by
  by_cases h0 : w = []
  · subst w; simp [ulam,fuel,countCuts]
  · have hl : 0 < w.length := List.length_pos_iff.mpr h0
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
    unfold ulam
    rw [hn,fuel]
    congr 2
    apply congrArg (· = 1)
    apply countCuts_congr
    intro a ha
    exact fuel_stable a n a.length (by omega) (by omega)

#print axioms ulam_rule

def slice (w : Word) (i k : ℕ) : Word := (w.drop i).take k

def Safe (w : Word) : Prop :=
  ∀ i k : ℕ, 0 < i → 11 ≤ k → k ≤ 20 → i+k ≤ w.length → ulam (slice w i k) = false

theorem full_slice_length (w : Word) {i k : ℕ} (h : i+k ≤ w.length) :
    (slice w i k).length = k := by
  simp only [slice, List.length_take, List.length_drop]
  omega
theorem take_slice (w : Word) (i k j : ℕ) (hj : j ≤ k) :
    (slice w i k).take j = slice w i j := by
  rw [slice,slice,List.take_take,Nat.min_eq_left hj]
theorem drop_slice (w : Word) (i k j : ℕ) :
    (slice w i k).drop j = slice w (i+j) (k-j) := by
  rw [slice,slice,List.drop_take,List.drop_drop]

theorem safe_no_long (w : Word) (hs : Safe w) (i k : ℕ)
    (hi : 0 < i) (hk : 11 ≤ k) (hw : i+k ≤ w.length) :
    ulam (slice w i k) = false := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases hsmall : k ≤ 20
    · exact hs i k hi hk hsmall hw
    · rw [ulam_rule, full_slice_length w hw, if_neg (by omega : k ≠ 1)]
      have hcount : countCuts ulam (slice w i k) = 0 := by
        unfold countCuts
        apply List.countP_eq_zero.mpr
        intro j hj
        rw [full_slice_length w hw] at hj
        have hj' := List.mem_range.mp hj
        unfold atCut cut
        rw [full_slice_length w hw]
        simp only [Bool.not_eq_true]
        change (decide ((slice w i k).take (k-(j+1)) ≠ (slice w i k).drop (k-(j+1))) &&
          ulam ((slice w i k).take (k-(j+1))) && ulam ((slice w i k).drop (k-(j+1)))) = false
        rw [take_slice w i k _ (by omega), drop_slice]
        by_cases h1 : 11 ≤ k-(j+1)
        · rw [ih _ (by omega) i hi h1 (by omega)]
          simp
        · have h2 : 11 ≤ k-(k-(j+1)) := by omega
          rw [ih _ (by omega) _ (by omega) h2 (by omega)]
          simp
      rw [hcount]
      decide
#print axioms safe_no_long


def ending (w : Word) (k : ℕ) : Word := w.drop (w.length-k)
def prefDrop (w : Word) (k : ℕ) : Word := w.take (w.length-k)

theorem ending_ending (w : Word) {i k : ℕ} (h : i ≤ k) :
    ending (ending w k) i = ending w i := by
  simp only [ending, List.length_drop, List.drop_drop]
  congr 1
  omega
theorem ending_snoc (w : Word) (x : Bool) {k : ℕ} (h : 0 < k) :
    ending (w++[x]) k = ending w (k-1) ++ [x] := by
  simp only [ending, List.length_append, List.length_singleton]
  rw [show w.length+1-k = w.length-(k-1) by omega, List.drop_append]
  have hz : w.length - (k-1) - w.length = 0 := by omega
  rw [hz,List.drop_zero]
theorem slice_snoc_old (w : Word) (x : Bool) {i k : ℕ} (h : i+k ≤ w.length) :
    slice (w++[x]) i k = slice w i k := by
  unfold slice
  rw [List.drop_append,List.take_append_of_le_length]
  rw [List.length_drop]
  omega
theorem slice_end (w : Word) {i k : ℕ} (h : i+k = w.length) :
    slice w i k = ending w k := by
  unfold slice ending
  rw [show w.length-k = i by omega]
  apply List.take_of_length_le
  rw [List.length_drop]
  omega
theorem safe_snoc (w : Word) (x : Bool) (hs : Safe w) (hw : 20 ≤ w.length) :
    Safe (w++[x]) ↔ ∀ k : ℕ, 11 ≤ k → k ≤ 20 → ulam (ending (w++[x]) k) = false := by
  constructor
  · intro ha k hk hk'
    let i := (w++[x]).length-k
    have hlen : (w++[x]).length = w.length+1 := by simp
    have hi : 0 < i := by unfold i; omega
    have hik : i+k = (w++[x]).length := by unfold i; omega
    rw [← slice_end _ hik]
    exact ha i k hi hk hk' (by omega)
  · intro ha i k hi hk hk' hlen
    by_cases h : i+k ≤ w.length
    · rw [slice_snoc_old _ _ h]
      exact hs i k hi hk hk' h
    · have hh : i+k = (w++[x]).length := by simp at hlen ⊢; omega
      rw [slice_end _ hh]
      exact ha k hk hk'

structure SameState (w v : Word) : Prop where
  lenW : 20 ≤ w.length
  lenV : 20 ≤ v.length
  safeW : Safe w
  safeV : Safe v
  last19 : ending w 19 = ending v 19
  prefixes : ∀ k : ℕ, k < 10 → ulam (prefDrop w k) = ulam (prefDrop v k)

theorem SameState.end_eq {w v} (h : SameState w v) {k : ℕ} (hk : k ≤ 19) :
    ending w k = ending v k := by
  rw [← ending_ending w hk, ← ending_ending v hk, h.last19]
theorem SameState.end_eq_snoc {w v} (h : SameState w v) (x : Bool)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 20) :
    ending (w++[x]) k = ending (v++[x]) k := by
  rw [ending_snoc _ _ hk, ending_snoc _ _ hk, h.end_eq (by omega : k-1 ≤ 19)]
theorem SameState.safe_snoc_iff {w v} (h : SameState w v) (x : Bool) :
    Safe (w++[x]) ↔ Safe (v++[x]) := by
  rw [safe_snoc _ _ h.safeW h.lenW, safe_snoc _ _ h.safeV h.lenV]
  constructor <;> intro hh k h1 h2
  · rw [← h.end_eq_snoc x (by omega) h2]; exact hh k h1 h2
  · rw [h.end_eq_snoc x (by omega) h2]; exact hh k h1 h2

theorem prefix_snoc (w : Word) (x : Bool) {k : ℕ} (hk : 0 < k) :
    prefDrop (w++[x]) k = prefDrop w (k-1) := by
  simp only [prefDrop,List.length_append,List.length_singleton]
  rw [show w.length+1-k = w.length-(k-1) by omega, List.take_append_of_le_length]
  omega
#print axioms SameState.safe_snoc_iff


theorem count_short (w : Word) (h : 21 ≤ w.length) (hs : Safe w) :
    countCuts ulam w = (List.range 10).countP (fun j => atCut ulam w (j+1)) := by
  unfold countCuts
  rw [show w.length-1 = 10+(w.length-11) by omega, List.range_add, List.countP_append]
  have hz : ((List.range (w.length-11)).map (10+·)).countP
      (fun j => atCut ulam w (j+1)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have ha' := List.mem_range.mp ha
    have hcut : w.length-(10+a+1)+(10+a+1)=w.length := by omega
    have hlong := safe_no_long w hs (w.length-(10+a+1)) (10+a+1) (by omega) (by omega) (by omega)
    rw [slice_end w hcut] at hlong
    have hh : atCut ulam w (10+a+1) = false := by
      have hh : ulam (w.drop (w.length-(10+a+1))) = false := hlong
      simp [atCut,cut,hh]
    simp [hh]
  rw [hz,Nat.add_zero]

theorem shortCut (w : Word) {j : ℕ} (hw : 21 ≤ w.length) (hj : j ≤ 10) :
    atCut ulam w j = (ulam (prefDrop w j) && ulam (ending w j)) := by
  have hneq : w.take (w.length-j) ≠ w.drop (w.length-j) := by
    intro he
    have hl := congrArg List.length he
    rw [List.length_take,List.length_drop] at hl
    omega
  simp [atCut,cut,prefDrop,ending,hneq]

theorem SameState.ulam_snoc {w v : Word} (h : SameState w v) (x : Bool)
    (hw : Safe (w++[x])) (hv : Safe (v++[x])) :
    ulam (w++[x]) = ulam (v++[x]) := by
  have hw1 : 21 ≤ (w++[x]).length := by simp; have := h.lenW; omega
  have hv1 : 21 ≤ (v++[x]).length := by simp; have := h.lenV; omega
  rw [ulam_rule (w++[x]), ulam_rule (v++[x]), if_neg (by omega), if_neg (by omega),
    count_short _ hw1 hw, count_short _ hv1 hv]
  apply congrArg (fun n : ℕ => decide (n=1))
  apply List.countP_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [shortCut _ hw1 (by omega), shortCut _ hv1 (by omega),
    prefix_snoc _ _ (by omega), prefix_snoc _ _ (by omega),
    h.prefixes _ (by omega), h.end_eq_snoc _ (by omega) (by omega)]

theorem SameState.snoc {w v : Word} (h : SameState w v) (x : Bool)
    (hv : Safe (v++[x])) : SameState (w++[x]) (v++[x]) := by
  have hw := (h.safe_snoc_iff x).mpr hv
  refine ⟨by simp; have := h.lenW; omega, by simp; have := h.lenV; omega,
    hw,hv,h.end_eq_snoc x (by decide) (by decide),?_⟩
  intro k hk
  by_cases hz : k=0
  · subst k
    have hz (a : Word) : prefDrop a 0 = a := by unfold prefDrop; simp
    rw [hz,hz]
    exact h.ulam_snoc x hw hv
  · rw [prefix_snoc _ _ (by omega),prefix_snoc _ _ (by omega)]
    exact h.prefixes _ (by omega)
#print axioms SameState.snoc


theorem slice_append_old (w v : Word) {i k : ℕ} (h : i+k ≤ w.length) :
    slice (w++v) i k = slice w i k := by
  unfold slice
  rw [List.drop_append,List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem safe_of_append (w v : Word) (h : Safe (w++v)) : Safe w := by
  intro i k hi hk hk' hlen
  rw [← slice_append_old w v hlen]
  exact h i k hi hk hk' (by simp; omega)

theorem SameState.append {w v : Word} (h : SameState w v) (t : Word) (hv : Safe (v++t)) :
    SameState (w++t) (v++t) := by
  induction t generalizing w v with
  | nil => simpa using h
  | cons b bs ih =>
    have hv' : Safe ((v++[b])++bs) := by simpa [List.append_assoc] using hv
    have hm := h.snoc b (safe_of_append _ _ hv')
    simpa [List.append_assoc] using ih hm hv'

theorem SameState.trans {w v z : Word} (h : SameState w v) (hh : SameState v z) :
    SameState w z :=
  ⟨h.lenW,hh.lenV,h.safeW,hh.safeV,h.last19.trans hh.last19,
    fun k hk => (h.prefixes k hk).trans (hh.prefixes k hk)⟩

theorem SameState.ulam_eq {w v : Word} (h : SameState w v) : ulam w = ulam v := by
  have hz (a : Word) : prefDrop a 0 = a := by unfold prefDrop; simp
  have hh := h.prefixes 0 (by decide)
  simpa only [hz] using hh
#print axioms SameState.append

end OSP.UlamExact
namespace OSP.UlamExact
def bits (s : String) : Word := s.toList.map (· == '1')
def S : Word := bits "110110010110100110010"
def A : Word := bits "110100110010"
def B : Word := bits "11010010110100110010110100110010"
def repSuffix : Fin 6 → Word := ![
  bits "1101001",bits "110100101101001",bits "110100101100110100101101001",
  bits "11010010110",bits "1101001011010010110",bits "11010010110011010010110"]
def rep (i : Fin 6) : Word := S ++ repSuffix i
def branch (i : Fin 6) (b : Bool) : Word :=
  if i.val < 3 then (if b then bits "100101101001" else bits "0110")
  else (if b then bits "011010010110" else bits "1001")
def next (i : Fin 6) (b : Bool) : Fin 6 :=
  if b then (if i.val < 3 then 0 else 5) else ![3,4,4,1,1,2] i
def ret : Fin 6 → Word := ![
  bits "10010" ++ A ++ A ++ A ++ A,
  bits "10010110100110010" ++ A ++ A ++ A,
  bits "10010110100110010" ++ A ++ A ++ A,
  bits "100110010110100110010" ++ B,
  bits "100110010110100110010" ++ B,
  bits "100110010110100110010" ++ B]
def term (k : ℕ) : Word :=
  if k=1 then bits "1" else if k=14 then bits "11010011000101" else
    if k=11 then bits "11010011000" else []

def qshort : Fin 6 → Word := ![
  bits "10010", bits "10010110100110010", bits "10010110100110010",
  bits "100110010110100110010", bits "100110010110100110010",
  bits "100110010110100110010"]
def aCopies : ℕ → Word
  | 0 => []
  | n+1 => aCopies n ++ A
def pad (i : Fin 6) : Word :=
  if i.val=0 then aCopies 4 else if i.val < 3 then aCopies 3 else B
theorem ret_split (i : Fin 6) : ret i = qshort i ++ pad i := by
  fin_cases i <;> decide
theorem seed_loops_apply {w : Word} (h : SameState w S)
    (hA : SameState (S++A) S) (hB : SameState (S++B) S) (i : Fin 6) :
    SameState (w++pad i) S := by
  have ha (n : ℕ) : SameState (w++aCopies n) S := by
    induction n with
    | zero => simpa [aCopies] using h
    | succ n ih =>
      simpa only [aCopies,List.append_assoc] using
        ((ih.append A hA.safeW).trans hA)
  unfold pad
  split_ifs <;> first | exact ha _ | exact (h.append B hB.safeW).trans hB

def slots (k : ℕ) : Prop := k=0 ∨ k=1 ∨ k=14 ∨ k=11
theorem term_length (k : ℕ) (hk : slots k) : (term k).length=k := by
  rcases hk with hk|hk|hk|hk <;> subst k <;> decide
theorem ret_length (i : Fin 6) : (ret i).length=53 := by fin_cases i <;> decide
theorem branch_length (i : Fin 6) (b : Bool) :
    (branch i b).length=4*(if b then 3 else 1) := by fin_cases i <;> cases b <;> decide
theorem branch_cons (i : Fin 6) (b : Bool) :
    (branch i b).headD false :: (branch i b).drop 1 = branch i b := by
  fin_cases i <;> cases b <;> decide
theorem branch_separate (i : Fin 6) : (branch i false).headD false ≠ (branch i true).headD false := by
  fin_cases i <;> decide
def encoder (k : ℕ) : OSP.UlamPathGrowth.Encoder (Fin 6) where
  head i b := (branch i b).headD false
  tail i b := (branch i b).drop 1
  step := next
  last i := ret i ++ term k
  separated := branch_separate
end OSP.UlamExact

namespace OSP.UlamExact

def allWords : ℕ → List Word
  | 0 => [[]]
  | n+1 => (allWords n).map (false::·) ++ (allWords n).map (true::·)

theorem mem_allWords (w : Word) (n : ℕ) : w ∈ allWords n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b bs => cases b <;> simp [allWords,ih]

def u (n : ℕ) : ℕ :=
  ((allWords n).toFinset.filter (fun w => ulam w = true)).card

theorem count_le_u (words : List Word) (hn : words.Nodup)
    (n : ℕ) (hw : ∀ w ∈ words, ulam w = true ∧ w.length=n) :
    words.length ≤ u n := by
  have hs : words.toFinset ⊆ (allWords n).toFinset.filter (fun w => ulam w = true) := by
    intro w hm
    obtain ⟨hu,hl⟩ := hw w (List.mem_toFinset.mp hm)
    simp [hu,mem_allWords,hl]
  unfold u
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card hs

theorem exact_path_bound {ρ : ℝ} (hρ : 1 < ρ) (hroot : (ρ⁻¹)^4 + (ρ⁻¹)^12 = 1) (t : ℕ) :
    ρ^(4*t) ≤ (OSP.UlamPathGrowth.count t : ℝ) * ρ^8 := by
  have hz : ρ ≠ 0 := by linarith
  have hpos : 0 < ρ := by linarith
  have heq : ρ^12 = ρ^8 + 1 := by
    rw [inv_pow, inv_pow] at hroot
    field_simp [hz] at hroot
    linear_combination -hroot
  let lb (t : ℕ) : Prop := ρ^(4*t) ≤ (OSP.UlamPathGrowth.count t : ℝ) * ρ^8
  have hb (a : ℕ) (ha : a ≤ 8) : ρ^a ≤ ρ^8 :=
    pow_le_pow_right₀ (by linarith) ha
  have hh : ∀ t, lb t ∧ lb (t+1) ∧ lb (t+2) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_,?_,?_⟩ <;> unfold lb OSP.UlamPathGrowth.count OSP.UlamPathGrowth.paths
      · norm_num
        exact hb 0 (by decide)
      · norm_num
        exact hb 4 (by decide)
      · norm_num
    | succ t ih =>
      refine ⟨ih.2.1,ih.2.2,?_⟩
      change lb (t+3)
      unfold lb
      have h0 : ρ^(4*t) ≤ (OSP.UlamPathGrowth.count t : ℝ)*ρ^8 := ih.1
      have ht : ρ^(4*(t+2)) ≤ (OSP.UlamPathGrowth.count (t+2) : ℝ)*ρ^8 := ih.2.2
      calc
        ρ^(4*(t+3)) = ρ^(4*(t+2)) + ρ^(4*t) := by
          rw [show 4*(t+3)=4*t+12 by omega,show 4*(t+2)=4*t+8 by omega,pow_add,pow_add,heq]
          ring
        _ ≤ _ := add_le_add ht h0
        _ = _ := by rw [OSP.UlamPathGrowth.count_step,Nat.cast_add,add_mul]
  exact (hh t).1
#print axioms exact_path_bound

variable
  (return_certificate : ∀ i : Fin 6, SameState (rep i ++ ret i) S)
  (branch_certificate : ∀ (i : Fin 6) (b : Bool), SameState (rep i ++ branch i b) (rep (next i b)))
  (terminal_certificate : ∀ k : ℕ, slots k → Safe (S ++ term k) ∧ ulam (S ++ term k) = true)
  (rep0_same : SameState (rep 0) (rep 0))

include return_certificate branch_certificate terminal_certificate

theorem encoded_accepted (k : ℕ) (hk : slots k) (p : List Bool) (st : Fin 6) (w : Word)
    (hw : SameState w (rep st)) :
    ulam (w ++ OSP.UlamPathGrowth.spell (encoder k) st p) = true := by
  induction p generalizing st w with
  | nil =>
    change ulam (w++(ret st++term k)) = true
    have ha := hw.append (ret st) (return_certificate st).safeW
    have hb := ha.trans (return_certificate st)
    have hc := hb.append (term k) (terminal_certificate k hk).1
    rw [← List.append_assoc, hc.ulam_eq]
    exact (terminal_certificate k hk).2
  | cons b p ih =>
    have hstep := (hw.append (branch st b) (branch_certificate st b).safeW).trans
      (branch_certificate st b)
    have ha := ih (next st b) (w++branch st b) hstep
    change ulam (w ++ ((branch st b).headD false ::
      ((branch st b).drop 1 ++ OSP.UlamPathGrowth.spell
        (encoder k) (next st b) p))) = true
    rw [← List.cons_append, branch_cons, ← List.append_assoc]
    exact ha

include rep0_same

theorem exact_family (n : ℕ) (hn : 95 ≤ n) :
    ∃ t k : ℕ, slots k ∧ n=81+4*t+k ∧
      OSP.UlamPathGrowth.count t ≤ u n := by
  obtain ⟨t,k,hk,hnt⟩ := OSP.UlamPathGrowth.length_schedule n hn
  let W : List Bool → Word := fun p => rep 0 ++ OSP.UlamPathGrowth.spell (encoder k) 0 p
  let ws := (OSP.UlamPathGrowth.paths t).map W
  have hNo : ws.Nodup := by
    apply OSP.UlamPathGrowth.nodup_map_of_local_injective _ _ (OSP.UlamPathGrowth.paths_nodup t)
    intro p hp q hq he
    exact OSP.UlamPathGrowth.spell_injective_on_paths _ _ hp hq
      (OSP.UlamPathGrowth.append_cancel _ _ _ he)
  have hll : ∀ s, ((encoder k).last s).length=53+k := by
    intro s
    change (ret s++term k).length=53+k
    rw [List.length_append, ret_length,term_length k hk]
  have hbb : ∀ (s : Fin 6) (b : Bool), ((encoder k).tail s b).length+1=4*(if b then 3 else 1) := by
    intro s b
    change ((branch s b).drop 1).length+1=_
    rw [List.length_drop,branch_length]
    cases b <;> decide
  have hAcc : ∀ w ∈ ws, ulam w = true ∧ w.length=n := by
    intro w hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    refine ⟨encoded_accepted return_certificate branch_certificate terminal_certificate k hk p 0 (rep 0) rep0_same,?_⟩
    have hl : (rep (0 : Fin 6)).length=28 := by decide
    simp only [W,List.length_append,hl,OSP.UlamPathGrowth.spell_length (encoder k) k hll hbb,
      OSP.UlamPathGrowth.path_cost t p hp]
    omega
  exact ⟨t,k,hk,hnt,by simpa [ws,OSP.UlamPathGrowth.count] using count_le_u ws hNo n hAcc⟩

theorem binary_ulam_growth (n : ℕ) (hn : 95 ≤ n) {ρ : ℝ} (hρ : 1 < ρ)
    (hroot : (ρ⁻¹)^4 + (ρ⁻¹)^12 = 1) :
    ρ^((n:ℤ)-103) ≤ (u n : ℝ) := by
  obtain ⟨t,k,hk,hnt,hcount⟩ := exact_family return_certificate branch_certificate terminal_certificate rep0_same n hn
  have hpow := exact_path_bound hρ hroot t
  have hpos : 0 < ρ := by linarith
  have hk' : k ≤ 14 := by rcases hk with h|h|h|h <;> omega
  have hcast : (OSP.UlamPathGrowth.count t : ℝ) ≤ u n := by exact_mod_cast hcount
  calc
    ρ^((n:ℤ)-103) ≤ ρ^(((4*t : ℕ):ℤ)-8) := by
      apply zpow_le_zpow_right₀ (by linarith)
      omega
    _ = ρ^(4*t) / ρ^8 := by
      rw [zpow_sub₀ (by positivity : ρ ≠ 0), zpow_natCast]
      norm_num
    _ ≤ (OSP.UlamPathGrowth.count t : ℝ) := (div_le_iff₀ (by positivity)).mpr hpow
    _ ≤ _ := hcast
#print axioms binary_ulam_growth

omit return_certificate branch_certificate terminal_certificate rep0_same in

theorem definingRoot_exists : ∃ ρ : ℝ, 1 < ρ ∧ (ρ⁻¹)^4 + (ρ⁻¹)^12 = 1 := by
  let f : ℝ → ℝ := fun r => r^12-r^8-1
  have hcont : Continuous f := by
    exact ((continuous_id.pow 12).sub (continuous_id.pow 8)).sub continuous_const
  have hmem : (0:ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨r,hr,hf⟩ := (intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    hcont.continuousOn) hmem
  have hpos : 1 < r := by
    apply lt_of_le_of_ne hr.1
    intro hh
    rw [← hh] at hf
    norm_num [f] at hf
  refine ⟨r,hpos,?_⟩
  have hz : r ≠ 0 := by linarith
  rw [inv_pow,inv_pow]
  field_simp [hz]
  change r^12-r^8-1=0 at hf
  linear_combination -hf
#print axioms definingRoot_exists
end OSP.UlamExact
