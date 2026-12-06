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
