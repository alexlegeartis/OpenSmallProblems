set_option autoImplicit false
universe u
namespace OSP.HajebiCore

abbrev Hyperarc (V : Type u) (r : Nat) := Fin r → V
abbrev Hyperdigraph (V : Type u) (r : Nat) := Hyperarc V r → Prop
abbrev Digraph (V : Type u) := V → V → Prop

def cyclicNext {r : Nat} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def projection {V : Type u} {r : Nat} (A : Hyperdigraph V r) : Digraph V :=
  fun x y => ∃ a : Hyperarc V r, A a ∧
    ∃ i : Fin r, x = a i ∧ y = a (cyclicNext i)

/-- Finite words may be padded by zero; injectivity away from the listed
arcs is not needed. Repeated arcs can be deduplicated in the source hypothesis. -/
def LocalLex {V : Type u} {r : Nat} (A : Hyperdigraph V r) : Prop :=
  ∀ (n : Nat), n < r → ∀ t : Fin n → Hyperarc V r, (∀ i, A (t i)) →
    ∃ lab : V → Nat → Fin r, ∀ i : Fin n, ∃ c : Nat,
      (∀ j, j < c → ∀ u v : Fin r, lab (t i u) j = lab (t i v) j) ∧
      (∀ u : Fin r, lab (t i u) c = u)

def ClosedWalk {V : Type u} (D : Digraph V) (n : Nat) : Prop :=
  ∃ x : Nat → V, x n = x 0 ∧ ∀ i : Fin n, D (x i.val) (x (i.val + 1))

def CycleIn {V : Type u} (D : Digraph V) (S : V → Prop) (n : Nat) : Prop :=
  ∃ x : Nat → V, x n = x 0 ∧ (∀ i : Fin n, D (x i.val) (x (i.val + 1))) ∧
    Function.Injective (fun i : Fin n => x i.val) ∧ ∀ i : Fin n, S (x i.val)

def Oriented {V : Type u} (D : Digraph V) : Prop :=
  (∀ x, ¬ D x x) ∧ (∀ x y, D x y → ¬ D y x)

private def count (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count a n + (if a n then 1 else 0)
private theorem count_le (a : Nat → Bool) (n : Nat) : count a n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    cases h : a n <;> simp [count, h] <;> omega
private theorem count_positive (a : Nat → Bool) (n : Nat) {j : Nat}
    (hj : j < n) (ha : a j = true) : 0 < count a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      simp [count, ha]
    · have hp := ih (by omega)
      cases h' : a n <;> simp [count, h'] <;> omega
private theorem mod_step (x y r : Nat) :
    (x % r + y) % r = (x + y) % r := Nat.mod_add_mod x r y
/-- A positive number of advancing steps fewer than r cannot return to
its initial digit. -/
theorem no_short_cyclic_walk {r n : Nat} (hn : n < r) (f : Nat → Nat) (a : Nat → Bool)
    (hf₀ : f 0 < r) (hclose : f n = f 0)
    (hstep : ∀ i, i < n → f (i+1) = (f i + (if a i then 1 else 0)) % r)
    (hadvance : ∃ j, j < n ∧ a j = true) : False := by
  have hp (k : Nat) (hk : k ≤ n) : f k = (f 0 + count a k) % r := by
    induction k with
    | zero => simp [count, Nat.mod_eq_of_lt hf₀]
    | succ k ih =>
      have hkn : k < n := by omega
      have hh := hstep k hkn
      have hi := ih (by omega)
      calc
        f (k+1) = (f k + (if a k then 1 else 0)) % r := hh
        _ = ((f 0 + count a k) % r + (if a k then 1 else 0)) % r := by rw [hi]
        _ = (f 0 + count a (k+1)) % r := by rw [mod_step, count, Nat.add_assoc]
  obtain ⟨j,hj,haj⟩ := hadvance
  have hc : 0 < count a n := count_positive a n hj haj
  have hcn : count a n ≤ n := count_le a n
  have hh : f 0 = (f 0 + count a n) % r := hclose.symm.trans (hp n (Nat.le_refl n))
  by_cases hlt : f 0 + count a n < r
  · rw [Nat.mod_eq_of_lt hlt] at hh
    omega
  · have hge : r ≤ f 0 + count a n := by omega
    have hsmall : f 0 + count a n - r < r := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsmall] at hh
    omega

private theorem prefix_min (f : Nat → Nat) (n : Nat) (hn : 0 < n) :
    ∃ j, j < n ∧ ∀ i, i < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨0, by omega, ?_⟩
      intro i hi
      have hh : i = 0 := by omega
      simp [hh]
    · obtain ⟨j, hj, hjmin⟩ := ih (by omega)
      by_cases h : f n ≤ f j
      · refine ⟨n, by omega, ?_⟩
        intro i hi
        by_cases he : i = n
        · simp [he]
        · exact Nat.le_trans h (hjmin i (by omega))
      · refine ⟨j, by omega, ?_⟩
        intro i hi
        by_cases he : i = n
        · subst i
          omega
        · exact hjmin i (by omega)

/-- At the least splitting coordinate of all witnessing hyperarcs, its own
edges advance and all others stay put. This needs no edge-disjointness. -/
theorem no_short_closed_walk {V : Type u} {r n : Nat} {A : Hyperdigraph V r}
    (hlex : LocalLex A) (hn₀ : 0 < n) (hn : n < r) :
    ¬ ClosedWalk (projection A) n := by
  classical
  intro walk
  obtain ⟨x, hclose, hedge⟩ := walk
  let t (i : Fin n) : Hyperarc V r := Classical.choose (hedge i)
  have ht (i : Fin n) : A (t i) ∧ ∃ j : Fin r,
      x i.val = t i j ∧ x (i.val + 1) = t i (cyclicNext j) :=
    Classical.choose_spec (hedge i)
  let j (i : Fin n) : Fin r := Classical.choose (ht i).2
  have hj (i : Fin n) : x i.val = t i (j i) ∧
      x (i.val + 1) = t i (cyclicNext (j i)) :=
    Classical.choose_spec (ht i).2
  obtain ⟨lab, hsplit⟩ := hlex n hn t (fun i => (ht i).1)
  let c (i : Fin n) : Nat := Classical.choose (hsplit i)
  have hc (i : Fin n) :
      (∀ j, j < c i → ∀ u v : Fin r, lab (t i u) j = lab (t i v) j) ∧
      (∀ u : Fin r, lab (t i u) (c i) = u) := Classical.choose_spec (hsplit i)
  let g := fun i : Nat => if hi : i < n then c ⟨i,hi⟩ else 0
  obtain ⟨i₀, hi₀, hmin⟩ := prefix_min g n hn₀
  let k := g i₀
  let f := fun i : Nat => (lab (x i) k).val
  let a := fun i : Nat => if hi : i < n then decide (c ⟨i,hi⟩ = k) else false
  have hk (i : Fin n) : k ≤ c i := by
    simpa [g, k, i.isLt] using hmin i.val i.isLt
  have fbound (i : Nat) : f i < r := (lab (x i) k).isLt
  apply no_short_cyclic_walk hn f a (fbound 0) (congrArg (fun v => (lab v k).val) hclose)
  · intro i hi
    let u : Fin n := ⟨i, hi⟩
    change (lab (x (i+1)) k).val =
        ((lab (x i) k).val + (if a i then 1 else 0)) % r
    rw [show x (i+1) = t u (cyclicNext (j u)) from (hj u).2,
        show x i = t u (j u) from (hj u).1]
    by_cases he : c u = k
    · have hp (v : Fin r) : lab (t u v) k = v := by
        simpa only [he] using (hc u).2 v
      rw [hp, hp]
      simp [a, u, hi, he, cyclicNext]
    · have hh : k < c u := by have h' := hk u; omega
      rw [(hc u).1 k hh (cyclicNext (j u)) (j u)]
      simp [a, u, hi, he, Nat.mod_eq_of_lt (lab (t u (j u)) k).isLt]
  · refine ⟨i₀,hi₀,?_⟩
    simp [a, k, g, hi₀]

theorem projection_oriented {V : Type u} {r : Nat} {A : Hyperdigraph V r}
    (hr : 3 ≤ r) (hlex : LocalLex A) : Oriented (projection A) := by
  constructor
  · intro v hv
    apply (no_short_closed_walk (n := 1) hlex (by omega) (by omega))
    exact ⟨fun _ => v, rfl, fun _ => hv⟩
  · intro v w hvw hwv
    apply (no_short_closed_walk (n := 2) hlex (by omega) (by omega))
    let x := fun i : Nat => if i = 1 then w else v
    refine ⟨x, ?_, ?_⟩
    · simp [x]
    · intro i
      have hf := i.isLt
      have hh : i.val = 0 ∨ i.val = 1 := by omega
      cases hh with
      | inl h => simpa [x, h] using hvw
      | inr h => simpa [x, h] using hwv

/-- A genuine ordered hyperarc gives a simple r-cycle on its own support. -/
theorem cycle_of_arc {V : Type u} {r : Nat} {A : Hyperdigraph V r}
    (hr : 0 < r) (S : V → Prop) (a : Hyperarc V r)
    (ha : A a) (hinj : Function.Injective a) (hs : ∀ i, S (a i)) :
    CycleIn (projection A) S r := by
  let u := fun i : Nat => (⟨i % r, Nat.mod_lt _ hr⟩ : Fin r)
  refine ⟨fun i => a (u i), ?_, ?_, ?_, ?_⟩
  · apply congrArg a
    apply Fin.ext
    simp [u]
  · intro i
    refine ⟨a, ha, u i.val, rfl, ?_⟩
    apply congrArg a
    apply Fin.ext
    simp [u, cyclicNext, Nat.mod_eq_of_lt i.isLt]
  · intro i j hh
    have hh' := congrArg Fin.val (hinj hh)
    apply Fin.ext
    simpa [u, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh'
  · intro i
    exact hs (u i.val)

/-- Richness on m-element sets written as an injective enumeration. -/
def Rich {V : Type u} {r : Nat} (A : Hyperdigraph V r) (m : Nat) : Prop :=
  ∀ s : Fin m → V, Function.Injective s →
    ∃ a : Hyperarc V r, A a ∧ ∀ i, ∃ j, a i = s j

/-- The finite existence input extracted from Hajebi is an argument, not an axiom. -/
theorem finite_projection {r n m : Nat} (hr : 3 ≤ r) (hm : m ≤ n)
    (amplification : ∃ A : Hyperdigraph (Fin n) r,
      LocalLex A ∧ (∀ a, A a → Function.Injective a) ∧ Rich A m) :
    ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ k, 0 < k → k < r → ¬ ClosedWalk D k) ∧
      CycleIn D (fun _ => True) r ∧
      ∀ s : Fin m → Fin n, Function.Injective s →
        CycleIn D (fun v => ∃ j, v = s j) r := by
  obtain ⟨A,hlex,hsimple,hrich⟩ := amplification
  let s : Fin m → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  have hs : Function.Injective s := by
    intro i j h
    apply Fin.ext
    change (s i).val = (s j).val
    exact congrArg (fun v : Fin n => v.val) h
  obtain ⟨a, ha, _⟩ := hrich s hs
  have hpos : 0 < r := by omega
  refine ⟨projection A, projection_oriented hr hlex, ?_, ?_, ?_⟩
  · intro k hk hkr
    exact no_short_closed_walk hlex hk hkr
  · exact cycle_of_arc hpos _ a ha (hsimple a ha) (fun _ => trivial)
  · intro t hti
    obtain ⟨b,hb,hmem⟩ := hrich t hti
    exact cycle_of_arc hpos _ b hb (hsimple b hb) hmem

/-- Ordinary induced acyclicity, stated without a graph-library dependency. -/
def AcyclicOn {V : Type u} (D : Digraph V) (S : V → Prop) : Prop :=
  ∀ k, 0 < k → ¬ CycleIn D S k

/-- The order of any finite induced acyclic set must be less than m. -/
theorem acyclic_size_lt {V : Type u} {r m k : Nat} {D : Digraph V}
    (hr : 0 < r)
    (everyM : ∀ t : Fin m → V, Function.Injective t →
        CycleIn D (fun v => ∃ j, v = t j) r)
    (s : Fin k → V) (hs : Function.Injective s)
    (hacyc : AcyclicOn D (fun v => ∃ j, v = s j)) : k < m := by
  by_cases h : k < m
  · exact h
  · have hmk : m ≤ k := by omega
    let e : Fin m → Fin k := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩
    have he : Function.Injective e := by
      intro i j hh
      apply Fin.ext
      change (e i).val = (e j).val
      exact congrArg (fun v : Fin k => v.val) hh
    obtain ⟨x, hclose, hedges, hinj, hmem⟩ := everyM (fun j => s (e j)) (fun _ _ h' => he (hs h'))
    refine False.elim (hacyc r hr ⟨x,hclose,hedges,hinj,?_⟩)
    intro i
    obtain ⟨j,hj⟩ := hmem i
    exact ⟨e j, hj⟩

/-- The precise finite form used by Proposition 2: n = m^c, directed girth r,
and acyclic size < m. The theorem of Hajebi supplies the argument amplification. -/
theorem prescribed_girth_and_small_acyclic {r c m : Nat}
    (hr : 3 ≤ r) (hc : 0 < c) (hm : 0 < m)
    (amplification : ∃ A : Hyperdigraph (Fin (m^c)) r,
      LocalLex A ∧ (∀ a, A a → Function.Injective a) ∧ Rich A m) :
    ∃ D : Digraph (Fin (m^c)), Oriented D ∧
      (∀ k, 0 < k → k < r → ¬ ClosedWalk D k) ∧
      CycleIn D (fun _ => True) r ∧
      ∀ (k : Nat) (s : Fin k → Fin (m^c)), Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k < m := by
  have hPower (j : Nat) : 0 < m^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih hm
  have hn : m ≤ m^c := by
    cases c with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ]
      have hp := hPower j
      have hh : 1 ≤ m^j := by omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m hh
  obtain ⟨D, hor, hshort, hcycle, hrich⟩ := finite_projection hr hn amplification
  have hpos : 0 < r := by omega
  exact ⟨D, hor, hshort, hcycle, fun _ s hs ha => acyclic_size_lt hpos hrich s hs ha⟩

private def exampleArc : Hyperdigraph (Fin 4) 4 := fun a => a = id

private theorem exampleArc_lex : LocalLex exampleArc := by
  intro n hn t ht
  refine ⟨fun v _ => v, ?_⟩
  intro i
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    omega
  · intro u
    change t i u = u
    have h : t i = id := ht i
    rw [h]
    rfl

/-- Small actual test: the projection of one ordered 4-arc is oriented,
contains a genuine 4-cycle, and has no shorter positive closed walk. -/
theorem example_cyclic_four :
    Oriented (projection exampleArc) ∧
    CycleIn (projection exampleArc) (fun _ => True) 4 ∧
    ∀ k, 0 < k → k < 4 → ¬ ClosedWalk (projection exampleArc) k := by
  refine ⟨projection_oriented (by decide) exampleArc_lex, ?_, ?_⟩
  · exact cycle_of_arc (by decide) _ id rfl (fun _ _ h => h) (fun _ => trivial)
  · intro k hk hk4
    exact no_short_closed_walk exampleArc_lex hk hk4

end OSP.HajebiCore
#print axioms OSP.HajebiCore.no_short_cyclic_walk
#print axioms OSP.HajebiCore.no_short_closed_walk
#print axioms OSP.HajebiCore.finite_projection
#print axioms OSP.HajebiCore.prescribed_girth_and_small_acyclic
#print axioms OSP.HajebiCore.example_cyclic_four

namespace OSP.HajebiCore

def AcyclicColoring {V : Type u} (D : Digraph V) {q : Nat} (col : V → Fin q) : Prop :=
  ∀ t : Fin q, AcyclicOn D (fun v => col v = t)

private def bill {V T : Type u} [DecidableEq T] (f : V → T)
    (verts : List V) (labels : List T) : Nat :=
  match labels with
  | [] => 0
  | t :: ts => (verts.filter fun v => decide (f v = t)).length + bill f verts ts

private theorem bill_cons {V T : Type u} [DecidableEq T] (f : V → T)
    (v : V) (vs : List V) (ts : List T) (hts : ts.Nodup) :
    bill f (v :: vs) ts = bill f vs ts + (if f v ∈ ts then 1 else 0) := by
  induction ts with
  | nil => simp [bill]
  | cons t ts ih =>
    have hb := List.nodup_cons.mp hts
    have hs := ih hb.2
    by_cases h : f v = t
    · subst t
      simp [bill, hb.1, hs] <;> omega
    · simp [bill, h, hs, Nat.add_assoc]

private theorem bill_length {V T : Type u} [DecidableEq T] (f : V → T)
    (vs : List V) (ts : List T) (hts : ts.Nodup) (hall : ∀ t : T, t ∈ ts) :
    bill f vs ts = vs.length := by
  induction vs with
  | nil =>
    clear hall hts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp [bill, ih]
  | cons v vs ih =>
    rw [bill_cons f v vs ts hts, if_pos (hall (f v)), ih]
    rfl

private theorem bill_le {V T : Type u} [DecidableEq T] (f : V → T)
    (vs : List V) (ts : List T) (b : Nat)
    (h : ∀ t : T, (vs.filter fun v => decide (f v = t)).length ≤ b) :
    bill f vs ts ≤ ts.length * b := by
  induction ts with
  | nil => simp [bill]
  | cons t ts ih =>
    simp only [bill, List.length_cons, Nat.succ_mul]
    have hh := h t
    omega

private theorem list_index_injective {V : Type u} {vs : List V} (h : vs.Nodup) :
    Function.Injective (fun i : Fin vs.length => vs[i.val]) := by
  intro i j he
  have hh := List.pairwise_iff_getElem.mp h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact False.elim (hh i.val j.val i.isLt j.isLt hlt he)
  · exact heq
  · exact False.elim (hh j.val i.val j.isLt i.isLt hgt he.symm)

/-- Pigeonhole bound on any acyclic coloring; no Mathlib or extra axioms. -/
theorem color_capacity {n m q : Nat} {D : Digraph (Fin n)}
    (small : ∀ (k : Nat) (s : Fin k → Fin n), Function.Injective s →
      AcyclicOn D (fun v => ∃ j, v = s j) → k < m)
    (col : Fin n → Fin q) (hcol : AcyclicColoring D col) :
    n ≤ q * (m - 1) := by
  let vs := List.finRange n
  let ts := List.finRange q
  have hcounts (t : Fin q) : (vs.filter fun v => decide (col v = t)).length ≤ m-1 := by
    let fiber := vs.filter fun v => decide (col v = t)
    have hnd : fiber.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
    let s (i : Fin fiber.length) : Fin n := fiber[i.val]
    have hs : Function.Injective s := list_index_injective hnd
    have ha : AcyclicOn D (fun v => ∃ j, v = s j) := by
      intro k hk hcycle
      obtain ⟨x, hx, hedges, hi, hmem⟩ := hcycle
      apply hcol t k hk
      refine ⟨x, hx, hedges, hi, ?_⟩
      intro j
      obtain ⟨b, hb⟩ := hmem j
      rw [hb]
      have ht : s b ∈ fiber := List.getElem_mem b.isLt
      exact of_decide_eq_true (List.mem_filter.mp ht).2
    have hh := small _ s hs ha
    exact Nat.le_pred_of_lt hh
  have hnd : ts.Nodup := List.nodup_finRange q
  have hmem : ∀ t : Fin q, t ∈ ts := fun t => List.mem_finRange t
  have hsum := bill_le col vs ts (m-1) hcounts
  rw [bill_length col vs ts hnd hmem] at hsum
  simpa [vs, ts] using hsum

end OSP.HajebiCore
#print axioms OSP.HajebiCore.color_capacity

namespace OSP.HajebiCore

/-- The external Hajebi input is supplied as a proof term, not as an axiom. -/
def AmplificationInput : Prop :=
  ∀ r c : Nat, 3 ≤ r → 0 < c → ∃ M : Nat, ∀ m : Nat, M ≤ m → 0 < m →
    ∃ A : Hyperdigraph (Fin (m^c)) r,
      LocalLex A ∧ (∀ a, A a → Function.Injective a) ∧ Rich A m

def SubdigraphCopy {V W : Type u} (H : Digraph V) (D : Digraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ x y, H x y → D (f x) (f y)

theorem no_copy_of_short_walk {V W : Type u} {H : Digraph V} {D : Digraph W}
    {r l : Nat} (hl : 0 < l) (hlr : l < r) (walk : ClosedWalk H l)
    (short : ∀ k, 0 < k → k < r → ¬ ClosedWalk D k) :
    ¬ SubdigraphCopy H D := by
  intro hcopy
  obtain ⟨f, _, hf⟩ := hcopy
  obtain ⟨x, hclose, hedges⟩ := walk
  exact short l hl hlr ⟨fun i => f (x i), congrArg f hclose, fun i => hf _ _ (hedges i)⟩

/-- Integer-power counterexamples: the acyclic-size exponent is below 1/c,
while the acyclic-coloring exponent is above 1-1/c, at arbitrarily large orders. -/
theorem cyclic_counterexamples {V : Type} (H : Digraph V) {l : Nat}
    (hl : 2 ≤ l) (cycle : ClosedWalk H l) (amplify : AmplificationInput)
    (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      ¬ SubdigraphCopy H D ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  let r := l + 1
  have hr : 3 ≤ r := by omega
  obtain ⟨M, hM⟩ := amplify r c hr hc
  let m := M + N + 2
  have hm : 0 < m := by omega
  have hMm : M ≤ m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm (hM m hMm hm)
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_copy_of_short_walk (by omega) (by omega) cycle hshort, ?_, ?_⟩
  · intro k s hs ha
    exact Nat.pow_lt_pow_left (hsmall k s hs ha) (by omega)
  · intro q col hcol
    have hcap := color_capacity hsmall col hcol
    have hcadd : (c - 1) + 1 = c := by omega
    have hprod : m^(c-1) * m = m^c := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, hcadd]
    have hq : m^(c-1) < q := by
      apply Nat.lt_of_not_ge
      intro hle
      have hmul := Nat.mul_le_mul_right (m-1) hle
      have hpos : 0 < m^(c-1) := Nat.pow_pos hm
      have hlt : m^(c-1) * (m-1) < m^(c-1) * m :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      rw [hprod] at hlt
      exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
    have h := Nat.pow_lt_pow_left hq (show c ≠ 0 by omega)
    rw [← Nat.pow_mul, Nat.mul_comm (c-1) c, Nat.pow_mul] at h
    exact h

end OSP.HajebiCore
#print axioms OSP.HajebiCore.no_copy_of_short_walk
#print axioms OSP.HajebiCore.cyclic_counterexamples

namespace OSP.HajebiCore

def IndependentOn {V : Type u} (D : Digraph V) (S : V → Prop) : Prop :=
  ∀ x y, S x → S y → ¬ D x y

theorem independent_is_acyclic {V : Type u} {D : Digraph V} {S : V → Prop}
    (h : IndependentOn D S) : AcyclicOn D S := by
  intro k hk hcycle
  obtain ⟨x, hclose, hedges, _, hmem⟩ := hcycle
  have h0 := hmem ⟨0, hk⟩
  have h1 : S (x 1) := by
    by_cases hlt : 1 < k
    · exact hmem ⟨1, hlt⟩
    · have heq : k = 1 := by omega
      rw [← heq, hclose]
      exact h0
  exact h (x 0) (x 1) h0 h1 (hedges ⟨0, hk⟩)

/-- Stronger than failure of any fixed polynomial bound: an arbitrary natural
coefficient and degree bound fails even on arbitrarily large orders. -/
theorem cyclic_no_polynomial {V : Type} (H : Digraph V) {l : Nat}
    (hl : 2 ≤ l) (cycle : ClosedWalk H l) (amplify : AmplificationInput)
    (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      ¬ SubdigraphCopy H D ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  let r := l + 1
  let c := d + 2
  have hr : 3 ≤ r := by omega
  have hc : 0 < c := by omega
  obtain ⟨M, hM⟩ := amplify r c hr hc
  let m := M + N + B + 2
  have hm : 0 < m := by omega
  have hMm : M ≤ m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm (hM m hMm hm)
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_copy_of_short_walk (by omega) (by omega) cycle hshort, ?_⟩
  intro a q s hs hi col hcol
  have ha := hsmall a s hs (independent_is_acyclic hi)
  have hcap := color_capacity hsmall col hcol
  have hq : m^(d+1) < q := by
    apply Nat.lt_of_not_ge
    intro hle
    have hmul := Nat.mul_le_mul_right (m-1) hle
    have hpos : 0 < m^(d+1) := Nat.pow_pos hm
    have hlt : m^(d+1) * (m-1) < m^(d+1) * m :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    have hp : m^(d+1) * m = m^c := (Nat.pow_succ m (d+1)).symm
    rw [hp] at hlt
    exact Nat.not_lt_of_ge hcap (Nat.lt_of_le_of_lt hmul hlt)
  have ham : max 1 a ≤ m := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpow := Nat.pow_le_pow_left ham d
  have hBm : B < m := by omega
  have hdpos : 0 < m^d := Nat.pow_pos hm
  calc
    B * (max 1 a)^d ≤ B * m^d := Nat.mul_le_mul_left B hpow
    _ < m * m^d := Nat.mul_lt_mul_of_pos_right hBm hdpos
    _ = m^(d+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < q := hq

end OSP.HajebiCore
#print axioms OSP.HajebiCore.independent_is_acyclic
#print axioms OSP.HajebiCore.cyclic_no_polynomial

namespace OSP.HajebiCore

def Forward (k : Nat) : Digraph (Fin k) := fun i j => i.val < j.val

def Adjacent {V : Type u} (D : Digraph V) : Digraph V := fun x y => D x y ∨ D y x

def CliqueOfSize {V : Type u} (E : Digraph V) (k : Nat) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧ ∀ i j, i ≠ j → E (f i) (f j)

def IndependentOfSize {V : Type u} (E : Digraph V) (k : Nat) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧ IndependentOn E (fun v => ∃ j, v = f j)

def Tournament {V : Type u} (D : Digraph V) : Prop :=
  Oriented D ∧ ∀ x y, x ≠ y → Adjacent D x y

/-- Weak integer form of the standard off-diagonal Ramsey bound. -/
def OffDiagonalRamseyInput (K : Nat) : Prop :=
  ∀ n t : Nat, 0 < K → 0 < t → (K+t)^K < n → ∀ E : Digraph (Fin n),
    (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) →
    CliqueOfSize E K ∨ IndependentOfSize E t

/-- The classical tournament threshold, a finite theorem argument. -/
def TournamentInput (k : Nat) : Prop :=
  ∀ T : Digraph (Fin (2^(k-1))), Tournament T → SubdigraphCopy (Forward k) T

theorem subdigraph_copy_trans {V W X : Type u} {H : Digraph V} {D : Digraph W} {E : Digraph X}
    (hHD : SubdigraphCopy H D) (hDE : SubdigraphCopy D E) : SubdigraphCopy H E := by
  obtain ⟨f, hf, hfm⟩ := hHD
  obtain ⟨g, hg, hgm⟩ := hDE
  exact ⟨fun x => g (f x), fun _ _ he => hf (hg he), fun x y he => hgm _ _ (hfm x y he)⟩

/-- Pull a tournament back along an underlying clique, then lift its transitive subtournament. -/
theorem no_large_underlying_clique {n k : Nat} {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (topological : SubdigraphCopy H (Forward k)) (tourn : TournamentInput k)
    (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ¬ CliqueOfSize (Adjacent D) (2^(k-1)) := by
  intro hclique
  obtain ⟨f, hf, hall⟩ := hclique
  let T (i j : Fin (2^(k-1))) : Prop := D (f i) (f j)
  have hT : Tournament T := ⟨⟨fun i => hor.1 (f i), fun i j => hor.2 (f i) (f j)⟩, hall⟩
  have hTD : SubdigraphCopy T D := ⟨f, hf, fun _ _ he => he⟩
  exact free (subdigraph_copy_trans topological (subdigraph_copy_trans (tourn T hT) hTD))

theorem singleton_coloring {n : Nat} {D : Digraph (Fin n)} (hor : Oriented D) :
    AcyclicColoring D id := by
  intro t
  apply independent_is_acyclic
  intro x y hx hy
  change x = t at hx
  change y = t at hy
  subst x
  subst y
  exact hor.1 t

/-- The positive monomial envelope in Theorem 1 for a supplied topological ordering.
The ordinary Ramsey and tournament ingredients are explicit, not trusted axioms. -/
theorem acyclic_forbidden_polynomial_of_finite_inputs {n k a : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (topological : SubdigraphCopy H (Forward k)) (tourn : TournamentInput k)
    (ramsey : OffDiagonalRamseyInput (2^(k-1)))
    (hor : Oriented D) (free : ¬ SubdigraphCopy H D)
    (amax : ∀ t, IndependentOfSize D t → t ≤ a) :
    ∃ q : Nat, q ≤ (2^(k-1) + 2)^(2^(k-1)) * (max 1 a)^(2^(k-1)) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col := by
  let K := 2^(k-1)
  have hK : 0 < K := Nat.pow_pos (by decide)
  have hn : n ≤ (K + (a+1))^K := by
    apply Nat.le_of_not_gt
    intro hlarge
    cases ramsey n (a+1) hK (Nat.succ_pos a) hlarge (Adjacent D)
        (fun _ _ h => h.symm) (fun x h => h.elim (hor.1 x) (hor.1 x)) with
    | inl h => exact (no_large_underlying_clique topological tourn hor free) h
    | inr h =>
      obtain ⟨f, hf, hind⟩ := h
      have hd : IndependentOn D (fun v => ∃ j, v = f j) := by
        intro x y hx hy hxy
        exact hind x y hx hy (Or.inl hxy)
      have hbad := amax (a+1) ⟨f, hf, hd⟩
      omega
  have h1 : 1 ≤ max 1 a := Nat.le_max_left _ _
  have ha : a ≤ max 1 a := Nat.le_max_right _ _
  have hbase : K + (a+1) ≤ (K+2) * max 1 a := by
    have hmul := Nat.mul_le_mul_left (K+1) h1
    rw [Nat.mul_one] at hmul
    change K + (a + 1) ≤ ((K+1)+1) * max 1 a
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hp := Nat.pow_le_pow_left hbase K
  rw [Nat.mul_pow] at hp
  exact ⟨n, Nat.le_trans hn hp, id, singleton_coloring hor⟩

end OSP.HajebiCore
#print axioms OSP.HajebiCore.no_large_underlying_clique
#print axioms OSP.HajebiCore.acyclic_forbidden_polynomial_of_finite_inputs

namespace OSP.HajebiCore

private theorem split_length {V : Type u} (p : V → Bool) (xs : List V) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem tournament_list {V : Type u} {D : Digraph V} (t : Tournament D)
    (m : Nat) (xs : List V) (nd : xs.Nodup) (hs : 2^m ≤ xs.length) :
    ∃ ys : List V, ys.length = m+1 ∧ ys.Pairwise D ∧ ∀ y, y ∈ ys → y ∈ xs := by
  classical
  induction m generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hs
    | cons x xs => exact ⟨[x], rfl, by simp, by simp⟩
  | succ m ih =>
    cases xs with
    | nil => simp at hs
    | cons x xs =>
      have hn := List.nodup_cons.mp nd
      let p (z : V) : Bool := decide (D x z)
      let out := xs.filter p
      let inn := xs.filter (fun z => !(p z))
      have hsum : out.length + inn.length = xs.length := split_length p xs
      have hb : 2^m ≤ out.length ∨ 2^m ≤ inn.length := by
        rw [Nat.pow_succ, Nat.mul_two, List.length_cons] at hs
        omega
      cases hb with
      | inl h =>
        obtain ⟨ys, hy, hpair, hmem⟩ := ih out (List.Pairwise.filter _ hn.2) h
        refine ⟨x :: ys, by simp [hy], List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
        · intro y hym
          exact of_decide_eq_true (List.mem_filter.mp (hmem y hym)).2
        · intro y hym
          rcases List.mem_cons.mp hym with he | hh
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mp (hmem y hh)).1)
      | inr h =>
        obtain ⟨ys, hy, hpair, hmem⟩ := ih inn (List.Pairwise.filter _ hn.2) h
        refine ⟨ys ++ [x], by simp [hy], ?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hpair, by simp, ?_⟩
          intro y hym z hzm
          have he : z = x := List.mem_singleton.mp hzm
          subst z
          have hh := List.mem_filter.mp (hmem y hym)
          have hnx : x ≠ y := fun he => hn.1 (he.symm ▸ hh.1)
          have hnot : ¬ D x y := by simpa [p] using hh.2
          exact (t.2 x y hnx).resolve_left hnot
        · intro y hym
          rcases List.mem_append.mp hym with hh | he
          · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mp (hmem y hh)).1)
          · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp he))

/-- The classical tournament threshold, proved here by exact list partition. -/
theorem tournament_input_proved (k : Nat) : TournamentInput k := by
  intro T ht
  cases k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k =>
    let xs := List.finRange (2^k)
    have hx : 2^k ≤ xs.length := by simp [xs]
    obtain ⟨ys, hy, hp, _⟩ := tournament_list ht k xs (List.nodup_finRange _) hx
    let f (i : Fin (k+1)) : Fin (2^k) := ys[i.val]'(by simpa only [hy] using i.isLt)
    have hmap (i j : Fin (k+1)) (h : i.val < j.val) : T (f i) (f j) :=
      (List.pairwise_iff_getElem.mp hp) i.val j.val (by simpa only [hy] using i.isLt) (by simpa only [hy] using j.isLt) h
    have hinj : Function.Injective f := by
      intro i j he
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (ht.1.1 _ (he ▸ hmap i j h))
      · exact h
      · exact False.elim (ht.1.1 _ (he ▸ hmap j i h))
    exact ⟨f, hinj, hmap⟩

/-- The positive polynomial bound, now with no tournament assumption. -/
theorem acyclic_forbidden_polynomial_of_topological_ramsey {n k a : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (topological : SubdigraphCopy H (Forward k))
    (ramsey : OffDiagonalRamseyInput (2^(k-1)))
    (hor : Oriented D) (free : ¬ SubdigraphCopy H D)
    (amax : ∀ t, IndependentOfSize D t → t ≤ a) :
    ∃ q : Nat, q ≤ (2^(k-1) + 2)^(2^(k-1)) * (max 1 a)^(2^(k-1)) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col :=
  acyclic_forbidden_polynomial_of_finite_inputs topological (tournament_input_proved k)
    ramsey hor free amax

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_polynomial_of_topological_ramsey
#print axioms OSP.HajebiCore.tournament_input_proved

namespace OSP.HajebiCore

/-- Pascal bound for clique size a+1 or independent size b+1. -/
def pascalRamsey : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => pascalRamsey a (b+1) + pascalRamsey (a+1) b

private theorem pascal_positive (a b : Nat) : 0 < pascalRamsey a b := by
  induction a generalizing b with
  | zero => simp [pascalRamsey]
  | succ a ia =>
    induction b with
    | zero => simp [pascalRamsey]
    | succ b ib =>
      have h := ia (b+1)
      simp only [pascalRamsey]
      omega

private def MonoIn {V : Type u} (E : Digraph V) (k : Nat) (xs : List V) : Prop :=
  ∃ ys : List V, ys.length = k ∧ ys.Nodup ∧ ys.Pairwise E ∧ ∀ y, y ∈ ys → y ∈ xs

private theorem mono_single {V : Type u} (E : Digraph V) {xs : List V} (h : 0 < xs.length) :
    MonoIn E 1 xs := by
  cases xs with
  | nil => simp at h
  | cons x xs => exact ⟨[x], rfl, by simp, by simp, by simp⟩

private theorem mono_lift {V : Type u} {E : Digraph V} {k : Nat} {xs : List V} {p : V → Bool}
    (h : MonoIn E k (xs.filter p)) (x : V) : MonoIn E k (x::xs) := by
  obtain ⟨ys, hy, hn, hp, hm⟩ := h
  exact ⟨ys, hy, hn, hp, fun y h => List.mem_cons.mpr (Or.inr (List.mem_filter.mp (hm y h)).1)⟩

private theorem mono_prepend {V : Type u} {E : Digraph V} {k : Nat} {xs : List V} {p : V → Bool}
    (h : MonoIn E k (xs.filter p)) (x : V) (hx : x ∉ xs) (hp : ∀ y, p y = true → E x y) :
    MonoIn E (k+1) (x::xs) := by
  obtain ⟨ys, hy, hn, hpair, hm⟩ := h
  refine ⟨x::ys, by simp [hy], List.nodup_cons.mpr ⟨?_,hn⟩,
    List.pairwise_cons.mpr ⟨?_,hpair⟩, ?_⟩
  · intro hm'
    exact hx (List.mem_filter.mp (hm x hm')).1
  · intro y hmem
    exact hp y (List.mem_filter.mp (hm y hmem)).2
  · intro y hym
    rcases List.mem_cons.mp hym with he | hh
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mp (hm y hh)).1)

private theorem ramsey_lists {V : Type u} (E : Digraph V) (a b : Nat)
    (xs : List V) (nd : xs.Nodup) (hs : pascalRamsey a b ≤ xs.length) :
    MonoIn E (a+1) xs ∨ MonoIn (fun x y => ¬ E x y) (b+1) xs := by
  classical
  induction a generalizing b xs with
  | zero => exact Or.inl (mono_single E (by simp only [pascalRamsey] at hs; omega))
  | succ a ia =>
    induction b generalizing xs with
    | zero => exact Or.inr (mono_single _ (by simp only [pascalRamsey] at hs; omega))
    | succ b ib =>
      cases xs with
      | nil => have hp := pascal_positive (a+1) (b+1); simp at hs; omega
      | cons x xs =>
        have hn := List.nodup_cons.mp nd
        let p (z : V) : Bool := decide (E x z)
        let adj := xs.filter p
        let non := xs.filter (fun z => !p z)
        have hsum : adj.length + non.length = xs.length := split_length p xs
        have hb : pascalRamsey a (b+1) ≤ adj.length ∨ pascalRamsey (a+1) b ≤ non.length := by
          simp only [pascalRamsey, List.length_cons] at hs
          omega
        cases hb with
        | inl h =>
          cases ia (b+1) adj (List.Pairwise.filter _ hn.2) h with
          | inl h' => exact Or.inl (mono_prepend h' x hn.1 (fun _ hz => of_decide_eq_true hz))
          | inr h' => exact Or.inr (mono_lift h' x)
        | inr h =>
          cases ib non (List.Pairwise.filter _ hn.2) h with
          | inl h' => exact Or.inl (mono_lift h' x)
          | inr h' => exact Or.inr (mono_prepend h' x hn.1 (fun _ hz => by simpa [p] using hz))

private theorem pascal_polynomial (a b : Nat) : pascalRamsey a b ≤ (a+b+1)^a := by
  induction a generalizing b with
  | zero => simp [pascalRamsey]
  | succ a ia =>
    induction b with
    | zero => have hp : 0 < (a+1+0+1)^(a+1) := Nat.pow_pos (by omega); simp only [pascalRamsey]; omega
    | succ b ib =>
      let s := a+b+2
      have ha : pascalRamsey a (b+1) ≤ s^a := ia (b+1)
      have hb : pascalRamsey (a+1) b ≤ s^(a+1) := by simpa only [s, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ib
      have hsum : pascalRamsey (a+1) (b+1) ≤ s^a + s^(a+1) := by
        simpa only [pascalRamsey] using Nat.add_le_add ha hb
      have he : s^a + s^(a+1) = s^a * (s+1) := by
        calc
          s^a + s^(a+1) = s^a * 1 + s^a * s := by rw [Nat.mul_one, Nat.pow_succ]
          _ = s^a * (s+1) := by rw [← Nat.mul_add, Nat.add_comm 1 s]
      have hmo := Nat.mul_le_mul_right (s+1) (Nat.pow_le_pow_left (show s ≤ s+1 by omega) a)
      rw [← Nat.pow_succ] at hmo
      rw [he] at hsum
      have hbase : s+1 = (a+1)+(b+1)+1 := by omega
      calc
        pascalRamsey (a+1) (b+1) ≤ (s+1)^(a+1) := Nat.le_trans hsum hmo
        _ = ((a+1)+(b+1)+1)^(a+1) := by rw [hbase]

private theorem mono_indices {V : Type u} {E : Digraph V} {k : Nat} {xs : List V}
    (h : MonoIn E k xs) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i j, i.val < j.val → E (f i) (f j) := by
  obtain ⟨ys, hy, hn, hp,_⟩ := h
  let idx (i : Fin k) : Fin ys.length := ⟨i.val, by simpa only [hy] using i.isLt⟩
  let f (i : Fin k) : V := ys[(idx i).val]
  have he : Function.Injective idx := by intro i j hh; exact Fin.ext (congrArg (fun v : Fin ys.length => v.val) hh)
  exact ⟨f, fun i j heq => he (list_index_injective hn heq), fun i j hl =>
    (List.pairwise_iff_getElem.mp hp) i.val j.val (idx i).isLt (idx j).isLt hl⟩

/-- The off-diagonal Ramsey alternative, discharged internally in core Lean. -/
theorem ramsey_input_proved (K : Nat) : OffDiagonalRamseyInput K := by
  intro n t hK ht hnt E symm irr
  let a := K-1
  let b := t-1
  have ha : a+1 = K := by omega
  have hb : b+1 = t := by omega
  let xs := List.finRange n
  have hbase : a+b+1 ≤ K+t := by omega
  have hexp : a ≤ K := by omega
  have hpos : 0 < K+t := by omega
  have hpas : pascalRamsey a b ≤ xs.length := by
    have h1 := pascal_polynomial a b
    have h2 := Nat.pow_le_pow_left hbase a
    have h3 := Nat.pow_le_pow_right hpos hexp
    have h4 : (K+t)^K ≤ xs.length := by simpa [xs] using Nat.le_of_lt hnt
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
  cases ramsey_lists E a b xs (List.nodup_finRange _) hpas with
  | inl h =>
    rw [ha] at h
    obtain ⟨f,hf,hm⟩ := mono_indices h
    refine Or.inl ⟨f,hf,?_⟩
    intro i j hne
    rcases Nat.lt_trichotomy i.val j.val with hl | he | hr
    · exact hm i j hl
    · exact False.elim (hne (Fin.ext he))
    · exact symm _ _ (hm j i hr)
  | inr h =>
    rw [hb] at h
    obtain ⟨f,hf,hm⟩ := mono_indices h
    refine Or.inr ⟨f,hf,?_⟩
    intro x y hx hy hed
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    subst x
    subst y
    rcases Nat.lt_trichotomy i.val j.val with hl | he | hr
    · exact hm i j hl hed
    · have h := Fin.ext he
      subst j
      exact irr _ hed
    · exact hm j i hr (symm _ _ hed)

/-- The positive polynomial bound from a topological ordering alone. -/
theorem acyclic_forbidden_polynomial_of_topological {n k a : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (topological : SubdigraphCopy H (Forward k))
    (hor : Oriented D) (free : ¬ SubdigraphCopy H D)
    (amax : ∀ t, IndependentOfSize D t → t ≤ a) :
    ∃ q : Nat, q ≤ (2^(k-1) + 2)^(2^(k-1)) * (max 1 a)^(2^(k-1)) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col :=
  acyclic_forbidden_polynomial_of_topological_ramsey topological
    (ramsey_input_proved _) hor free amax

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_polynomial_of_topological
#print axioms OSP.HajebiCore.ramsey_input_proved

namespace OSP.HajebiCore

private theorem length_le_of_nodup_covered {V : Type u} [BEq V] [LawfulBEq V]
    (xs ys : List V) (nd : xs.Nodup) (cover : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    have hx : x ∈ ys := cover x (by simp)
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    have hcov (y : V) (hy : y ∈ xs) : y ∈ ys.erase x :=
      (List.mem_erase_of_ne (fun he : y = x => hnd.1 (he ▸ hy))).mpr (cover y (by simp [hy]))
    have hh := ih (ys.erase x) hnd.2 hcov
    rw [List.length_erase_of_mem hx] at hh
    simp only [List.length_cons]
    omega

private theorem repeat_in_finite_list {V : Type u} (xs : List V) (f : Nat → V)
    (hm : ∀ i, f i ∈ xs) : ∃ i j : Nat, i < j ∧ f i = f j := by
  classical
  apply Classical.byContradiction
  intro no
  have hne (i j : Nat) (hij : i < j) : f i ≠ f j := fun he => no ⟨i,j,hij,he⟩
  let ys := List.ofFn (fun i : Fin (xs.length+1) => f i.val)
  have hlen : ys.length = xs.length+1 := by simp [ys]
  have hnd : ys.Nodup := by
    change List.Pairwise (fun a b => a ≠ b) ys
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hget (j : Nat) (hj : j < ys.length) : ys[j] = f j := List.getElem_ofFn hj
    rw [hget i hi, hget j hj]
    exact hne i j hij
  have cov (x : V) (h : x ∈ ys) : x ∈ xs := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    rw [← hi]
    exact hm i.val
  have h := length_le_of_nodup_covered ys xs hnd cov
  omega

private theorem simple_cycle_from_repeat {V : Type u} {D : Digraph V} {S : V → Prop}
    (f : Nat → V) (edge : ∀ i, D (f i) (f (i+1))) (mem : ∀ i, S (f i))
    (d st : Nat) (hd : 0 < d) (hc : f (st+d) = f st) :
    ∃ k : Nat, 0 < k ∧ CycleIn D S k := by
  induction d using Nat.strongRecOn generalizing st with
  | ind d ih =>
    by_cases h : Function.Injective (fun i : Fin d => f (st+i.val))
    · exact ⟨d,hd,fun i => f (st+i), by simpa using hc,
        fun i => by simpa [Nat.add_assoc] using edge (st+i.val), h, fun i => mem (st+i.val)⟩
    · have hrep : ∃ i j : Fin d, f (st+i.val) = f (st+j.val) ∧ i ≠ j := by
        apply Classical.byContradiction
        intro hn
        apply h
        intro i j he
        apply Classical.byContradiction
        intro hne
        exact hn ⟨i,j,he,hne⟩
      obtain ⟨i,j,he,hne⟩ := hrep
      have recur (i j : Fin d) (hlt : i.val < j.val) (eq : f (st+i.val) = f (st+j.val)) :
          ∃ k : Nat, 0 < k ∧ CycleIn D S k := by
        have hj := j.isLt
        have hx : st+i.val+(j.val-i.val) = st+j.val := by omega
        exact ih (j.val-i.val) (by omega) (st+i.val) (by omega) (by rw [hx]; exact eq.symm)
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact recur i j hlt he
      · exact False.elim (hne (Fin.ext heq))
      · exact recur j i hgt he.symm

/-- A nonempty finite induced acyclic digraph contains a sink. -/
theorem finite_acyclic_sink {V : Type u} {D : Digraph V} (xs : List V)
    (hne : ∃ x, x ∈ xs) (ha : AcyclicOn D (fun v => v ∈ xs)) :
    ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → ¬ D x y := by
  classical
  apply Classical.byContradiction
  intro no
  have step (x : {v : V // v ∈ xs}) : ∃ y : {v : V // v ∈ xs}, D x.val y.val := by
    apply Classical.byContradiction
    intro hn
    apply no
    refine ⟨x.val,x.property,?_⟩
    intro y hy he
    exact hn ⟨⟨y,hy⟩,he⟩
  obtain ⟨x,hx⟩ := hne
  let next (x : {v : V // v ∈ xs}) := Classical.choose (step x)
  let seq : Nat → {v : V // v ∈ xs} := Nat.rec ⟨x,hx⟩ (fun _ z => next z)
  let f (i : Nat) := (seq i).val
  have edges (i : Nat) : D (f i) (f (i+1)) := Classical.choose_spec (step (seq i))
  have hm (i : Nat) : f i ∈ xs := (seq i).property
  obtain ⟨i,j,hij,he⟩ := repeat_in_finite_list xs f hm
  have hsum : i+(j-i) = j := by omega
  obtain ⟨k,hk,hcycle⟩ := simple_cycle_from_repeat f edges hm (j-i) i (by omega) (by rw [hsum]; exact he.symm)
  exact ha k hk hcycle

private theorem rank_acyclic_list {V : Type u} {D : Digraph V}
    (xs : List V) (nd : xs.Nodup) (ha : AcyclicOn D (fun v => v ∈ xs)) :
    ∃ r : V → Nat, (∀ x, x ∈ xs → r x < xs.length) ∧
      (∀ x y, x ∈ xs → y ∈ xs → r x = r y → x = y) ∧
      (∀ x y, x ∈ xs → y ∈ xs → D x y → r x < r y) := by
  classical
  generalize he : xs.length = m
  induction m using Nat.strongRecOn generalizing xs with
  | ind m ih =>
    cases xs with
    | nil => exact ⟨fun _ => 0, fun _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
    | cons z zs =>
      let xs := z::zs
      obtain ⟨s,hs,hsink⟩ := finite_acyclic_sink xs ⟨z,by simp [xs]⟩ ha
      let rem := xs.erase s
      have hm : rem.length = m-1 := (List.length_erase_of_mem hs).trans (congrArg (fun t : Nat => t-1) he)
      have hpos : 0 < m := by rw [← he]; exact List.length_pos_of_mem hs
      have from_rem (x : V) (hx : x ∈ rem) : x ∈ xs := (List.Nodup.mem_erase_iff nd |>.mp hx).2
      have to_rem (x : V) (hx : x ∈ xs) (hne : x ≠ s) : x ∈ rem := (List.Nodup.mem_erase_iff nd).mpr ⟨hne,hx⟩
      have har : AcyclicOn D (fun v => v ∈ rem) := by
        intro k hk cyc
        obtain ⟨f,hclose,hedge,hinj,hmem⟩ := cyc
        exact ha k hk ⟨f,hclose,hedge,hinj,fun i => from_rem _ (hmem i)⟩
      obtain ⟨r, hr, hinj, hedges⟩ := ih rem.length (by omega) rem (List.Nodup.erase s nd) har rfl
      let f (x : V) := if x = s then m-1 else r x
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h : x = s
        · simpa only [f,if_pos h,he] using (show m-1 < m by omega)
        · have hh := hr x (to_rem x hx h)
          simpa only [f,if_neg h,he,hm] using (show r x < m by omega)
      · intro x y hx hy heq
        by_cases hsx : x = s <;> by_cases hsy : y = s
        · exact hsx.trans hsy.symm
        · have hh := hr y (to_rem y hy hsy)
          simp only [f,if_pos hsx,if_neg hsy] at heq
          omega
        · have hh := hr x (to_rem x hx hsx)
          simp only [f,if_neg hsx,if_pos hsy] at heq
          omega
        · exact hinj _ _ (to_rem x hx hsx) (to_rem y hy hsy) (by simpa only [f,if_neg hsx,if_neg hsy] using heq)
      · intro x y hx hy hed
        by_cases hsx : x = s
        · subst x
          exact False.elim (hsink y hy hed)
        · by_cases hsy : y = s
          · have hh := hr x (to_rem x hx hsx)
            simpa only [f,if_neg hsx,if_pos hsy,hm] using hh
          · simpa only [f,if_neg hsx,if_neg hsy] using hedges x y (to_rem x hx hsx) (to_rem y hy hsy) hed

/-- Every acyclic finite digraph admits an injective topological numbering. -/
theorem topological_of_acyclic {k : Nat} {H : Digraph (Fin k)}
    (ha : AcyclicOn H (fun _ => True)) : SubdigraphCopy H (Forward k) := by
  let xs := List.finRange k
  have ha' : AcyclicOn H (fun v => v ∈ xs) := by
    intro j hj cyc
    obtain ⟨f,hclose,hedge,hinj,_⟩ := cyc
    exact ha j hj ⟨f,hclose,hedge,hinj,fun _ => trivial⟩
  obtain ⟨r,hr,hinj,hedges⟩ := rank_acyclic_list xs (List.nodup_finRange k) ha'
  have hm (x : Fin k) : x ∈ xs := List.mem_finRange x
  let f (x : Fin k) : Fin k := ⟨r x, by simpa [xs] using hr x (hm x)⟩
  exact ⟨f, fun x y h => hinj x y (hm x) (hm y) (congrArg (fun v : Fin k => v.val) h),
    fun x y => hedges x y (hm x) (hm y)⟩

/-- The positive polynomial bound with no external theorem arguments. -/
theorem acyclic_forbidden_polynomial {n k a : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True))
    (hor : Oriented D) (free : ¬ SubdigraphCopy H D)
    (amax : ∀ t, IndependentOfSize D t → t ≤ a) :
    ∃ q : Nat, q ≤ (2^(k-1) + 2)^(2^(k-1)) * (max 1 a)^(2^(k-1)) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col :=
  acyclic_forbidden_polynomial_of_topological (topological_of_acyclic ha) hor free amax

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_polynomial
#print axioms OSP.HajebiCore.topological_of_acyclic
#print axioms OSP.HajebiCore.finite_acyclic_sink

namespace OSP.HajebiCore

def AcyclicSetOfSize {V : Type u} (D : Digraph V) (a : Nat) : Prop :=
  ∃ f : Fin a → V, Function.Injective f ∧ AcyclicOn D (fun v => ∃ j, v = f j)

private theorem fin_inj_le {a b : Nat} (f : Fin a → Fin b) (hi : Function.Injective f) : a ≤ b := by
  let xs := List.ofFn f
  let ys := List.finRange b
  have nd : xs.Nodup := by
    change List.Pairwise (fun i j => i ≠ j) xs
    apply List.pairwise_iff_getElem.mpr
    intro i j hix hjx hij he
    have hget (j : Nat) (hj : j < xs.length) : xs[j] = f ⟨j, by simpa [xs] using hj⟩ := List.getElem_ofFn hj
    rw [hget i hix, hget j hjx] at he
    have hh := congrArg (fun z : Fin a => z.val) (hi he)
    exact Nat.ne_of_lt hij hh
  have cov (x : Fin b) (_ : x ∈ xs) : x ∈ ys := List.mem_finRange x
  have h := length_le_of_nodup_covered xs ys nd cov
  simpa [xs,ys] using h

private theorem pair_acyclic {n : Nat} {D : Digraph (Fin n)} (hor : Oriented D) (hn : 2 ≤ n) :
    AcyclicSetOfSize D 2 := by
  let f (i : Fin 2) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  refine ⟨f, fun i j h => Fin.ext (congrArg (fun z : Fin n => z.val) h), ?_⟩
  intro k hk cyc
  obtain ⟨x,hclose,hedge,hinj,hmem⟩ := cyc
  let g (i : Fin k) : Fin 2 := ⟨(x i.val).val, by
    obtain ⟨j,hj⟩ := hmem i
    rw [hj]
    exact j.isLt⟩
  have gi : Function.Injective g := fun i j h => hinj (Fin.ext (congrArg (fun z : Fin 2 => z.val) h))
  have hk2 := fin_inj_le g gi
  have hc : k = 1 ∨ k = 2 := by omega
  cases hc with
  | inl he =>
    subst k
    have h : D (x 0) (x 1) := hedge ⟨0, by decide⟩
    rw [hclose] at h
    exact hor.1 _ h
  | inr he =>
    subst k
    have h01 : D (x 0) (x 1) := hedge ⟨0, by decide⟩
    have h12 : D (x 1) (x 2) := hedge ⟨1, by decide⟩
    rw [hclose] at h12
    exact hor.2 _ _ h01 h12

private theorem finite_max (P : Nat → Prop) (n : Nat) (h0 : P 0) :
    ∃ a : Nat, a ≤ n ∧ P a ∧ ∀ t, t ≤ n → P t → t ≤ a := by
  classical
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,h0,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,fun _ ht _ => ht⟩
    · obtain ⟨a,ha,haP,hmax⟩ := ih
      refine ⟨a,by omega,haP,?_⟩
      intro t ht hP
      have hne : t ≠ n+1 := fun he => h (he ▸ hP)
      exact hmax t (by omega) hP

private theorem two_pow_ge_add_one (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_two]; omega

/-- The positive acyclic-set exponent in exact integer form. -/
theorem acyclic_forbidden_large_set {n k : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ∃ a : Nat, AcyclicSetOfSize D a ∧ n ≤ a^(2^(k-1)*(2^(k-1)+2)) := by
  let K := 2^(k-1)
  have hK : 0 < K := Nat.pow_pos (by decide)
  by_cases hn : 2 ≤ n
  · have hzero : AcyclicSetOfSize D 0 := by
      refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
      intro j hj cyc
      obtain ⟨_,_,_,_,hmem⟩ := cyc
      obtain ⟨i,_⟩ := hmem ⟨0,hj⟩
      exact Fin.elim0 i
    obtain ⟨a,_,hA,hmax⟩ := finite_max (AcyclicSetOfSize D) n hzero
    have ha2 := hmax 2 hn (pair_acyclic hor hn)
    have htop := topological_of_acyclic ha
    have hn' : n ≤ (K+(a+1))^K := by
      apply Nat.le_of_not_gt
      intro hlarge
      rcases ramsey_input_proved K n (a+1) hK (Nat.succ_pos a) hlarge (Adjacent D)
        (fun _ _ h => h.symm) (fun x h => h.elim (hor.1 x) (hor.1 x)) with h | h
      · exact no_large_underlying_clique htop (tournament_input_proved k) hor free h
      · obtain ⟨f,hf,hi⟩ := h
        have hI : IndependentOn D (fun v => ∃ j, v = f j) := by
          intro x y hx hy he
          exact hi x y hx hy (Or.inl he)
        have hbad := hmax _ (fin_inj_le f hf) ⟨f,hf,independent_is_acyclic hI⟩
        omega
    have hB : K+2 ≤ a^(K+1) := Nat.le_trans (two_pow_ge_add_one (K+1)) (Nat.pow_le_pow_left ha2 _)
    have hbase : K+(a+1) ≤ a^(K+2) := by
      have hm := Nat.mul_le_mul_right a hB
      have hpow : a^(K+1)*a = a^(K+2) := (Nat.pow_succ a (K+1)).symm
      rw [hpow] at hm
      have h1 : K+1 ≤ (K+1)*a := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (K+1) (show 1 ≤ a by omega)
      have h2 : (K+2)*a = (K+1)*a+a := by
        change ((K+1)+1)*a = _
        rw [Nat.add_mul,Nat.one_mul]
      rw [h2] at hm
      omega
    refine ⟨a,hA,Nat.le_trans hn' ?_⟩
    apply Nat.le_trans (Nat.pow_le_pow_left hbase K)
    rw [← Nat.pow_mul, Nat.mul_comm (K+2) K]
    exact Nat.le_refl _
  · have hs : n ≤ 1 := by omega
    refine ⟨n,⟨id,fun _ _ h => h,independent_is_acyclic ?_⟩,?_⟩
    · intro x y _ _
      have he : x = y := by
        apply Fin.ext
        have h₁ := x.isLt
        have h₂ := y.isLt
        omega
      subst y
      exact hor.1 x
    · by_cases hz : n = 0
      · rw [hz]; exact Nat.zero_le _
      have hp : 0 < K*(K+2) := Nat.mul_pos hK (by omega)
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (n := n) (show 0 < n by omega) (show 1 ≤ K*(K+2) by omega))

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_large_set

namespace OSP.HajebiCore

private theorem acyclic_mono {V : Type u} {D : Digraph V} {S T : V → Prop}
    (h : AcyclicOn D T) (sub : ∀ x, S x → T x) : AcyclicOn D S := by
  intro k hk cyc
  obtain ⟨f,hclose,hedge,hinj,hm⟩ := cyc
  exact h k hk ⟨f,hclose,hedge,hinj,fun i => sub _ (hm i)⟩

private theorem acyclic_image {V W : Type u} (D : Digraph W) (f : V → W) (S : V → Prop)
    (h : AcyclicOn (fun a b => D (f a) (f b)) S) :
    AcyclicOn D (fun y => ∃ a, S a ∧ y = f a) := by
  classical
  intro k hk cyc
  obtain ⟨x,hclose,hedge,hinj,hm⟩ := cyc
  let repr (i : Fin k) := Classical.choose (hm i)
  have hrepr (i : Fin k) : S (repr i) ∧ x i.val = f (repr i) := Classical.choose_spec (hm i)
  let g (j : Nat) := repr ⟨j%k,Nat.mod_lt _ hk⟩
  have lift (i : Nat) (hi : i < k) : f (g i) = x i := by
    change f (repr ⟨i%k,_⟩) = _
    rw [show (⟨i%k,Nat.mod_lt _ hk⟩ : Fin k) = ⟨i,hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
    exact (hrepr ⟨i,hi⟩).2.symm
  have hgc : g k = g 0 := by simp [g]
  have cover (i : Nat) (hi : i ≤ k) : f (g i) = x i := by
    by_cases hlt : i < k
    · exact lift i hlt
    · have he : i=k := by omega
      subst i
      rw [hgc,hclose]
      exact lift 0 hk
  refine h k hk ⟨g,hgc,?_,?_,?_⟩
  · intro i
    change D (f (g i.val)) (f (g (i.val+1)))
    rw [lift _ i.isLt, cover _ (by have hi := i.isLt; omega)]
    exact hedge i
  · intro i j he
    apply hinj
    change x i.val = x j.val
    change g i.val = g j.val at he
    rw [← lift _ i.isLt,← lift _ j.isLt, he]
  · intro i
    exact (hrepr ⟨i.val%k,Nat.mod_lt _ hk⟩).1

private def exponentFor (k : Nat) : Nat := 2^(k-1)*(2^(k-1)+2)

private theorem hereditary_chunk {V : Type} {k : Nat} {H : Digraph (Fin k)} {D : Digraph V}
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D)
    (t : Nat) (xs : List V) (nd : xs.Nodup) (hs : t^(exponentFor k) ≤ xs.length) :
    ∃ ys : List V, ys.length = t ∧ ys.Nodup ∧ (∀ y, y ∈ ys → y ∈ xs) ∧ AcyclicOn D (fun y => y ∈ ys) := by
  let f (i : Fin xs.length) := xs[i.val]
  let E (i j : Fin xs.length) := D (f i) (f j)
  have hi : Function.Injective f := list_index_injective nd
  have he : Oriented E := ⟨fun i => hor.1 _,fun i j => hor.2 (f i) (f j)⟩
  have hf : ¬ SubdigraphCopy H E := fun h => free (subdigraph_copy_trans h ⟨f,hi,fun _ _ h' => h'⟩)
  obtain ⟨a,⟨z,hz,hac⟩,hpow⟩ := acyclic_forbidden_large_set ha he hf
  have hpos : exponentFor k ≠ 0 := by
    have hp : (0 : Nat) < 2^(k-1) := Nat.pow_pos (by decide)
    exact Nat.ne_of_gt (Nat.mul_pos hp (by omega))
  have ht : t ≤ a := by
    apply Nat.le_of_not_gt
    intro hlt
    exact Nat.not_lt_of_ge (Nat.le_trans hs hpow) (Nat.pow_lt_pow_left hlt hpos)
  let e (i : Fin t) : Fin a := ⟨i.val,Nat.lt_of_lt_of_le i.isLt ht⟩
  let g (i : Fin t) := f (z (e i))
  let ys := List.ofFn g
  have hnd : ys.Nodup := by
    change List.Pairwise (fun i j => i ≠ j) ys
    apply List.pairwise_iff_getElem.mpr
    intro i j hix hjx hij heq
    have hget (j : Nat) (hj : j < ys.length) : ys[j] = g ⟨j, by simpa [ys] using hj⟩ := List.getElem_ofFn hj
    rw [hget i hix,hget j hjx] at heq
    have hij' := congrArg (fun u : Fin a => u.val) (hz (hi heq))
    exact Nat.ne_of_lt hij hij'
  refine ⟨ys, by simp [ys], hnd, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hy
    rw [← hi]
    exact List.getElem_mem (z (e i)).isLt
  · apply acyclic_mono (acyclic_image D f (fun w => ∃ j, w = z j) hac)
    intro y hy
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hy
    exact ⟨z (e i), ⟨e i,rfl⟩, hi.symm⟩

private def RankedColoring {V : Type u} (D : Digraph V) (xs : List V) (q : Nat) (f : V → Nat) : Prop :=
  (∀ x, x ∈ xs → f x < q) ∧ ∀ j, AcyclicOn D (fun x => x ∈ xs ∧ f x = j)

private theorem greedy_lists {V : Type u} {D : Digraph V} (hor : Oriented D)
    (t T : Nat) (ht : 0 < t)
    (find : ∀ xs : List V, xs.Nodup → T ≤ xs.length →
      ∃ ys : List V, ys.length = t ∧ ys.Nodup ∧ (∀ y, y ∈ ys → y ∈ xs) ∧ AcyclicOn D (fun y => y ∈ ys))
    (xs : List V) (nd : xs.Nodup) :
    ∃ q : Nat, q*t ≤ xs.length+T*t ∧ ∃ f : V → Nat, RankedColoring D xs q f := by
  classical
  generalize leq : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases hT : T ≤ n
    · obtain ⟨ys,hy,hynd,hsub,hay⟩ := find xs nd (by rw [leq]; exact hT)
      let p (x : V) : Bool := decide (x ∈ ys)
      let part := xs.filter p
      let rem := xs.filter (fun x => !p x)
      have hndp : part.Nodup := List.Pairwise.filter _ nd
      have hnd : rem.Nodup := List.Pairwise.filter _ nd
      have one (x : V) : x ∈ part ↔ x ∈ ys := by
        constructor
        · intro h
          exact of_decide_eq_true (List.mem_filter.mp h).2
        · intro h
          exact List.mem_filter.mpr ⟨hsub x h, decide_eq_true h⟩
      have hnpart : part.length = t := by
        have hl := length_le_of_nodup_covered part ys hndp (fun x h => (one x).mp h)
        have hr := length_le_of_nodup_covered ys part hynd (fun x h => (one x).mpr h)
        omega
      have hsum : t+rem.length = n := by
        have hh : part.length+rem.length = xs.length := split_length p xs
        omega
      obtain ⟨q,hq,f,hf,hcols⟩ := ih rem.length (by omega) rem hnd rfl
      let g (x : V) := if x ∈ ys then q else f x
      have isrem (x : V) (hx : x ∈ xs) (hy : x ∉ ys) : x ∈ rem := by
        apply List.mem_filter.mpr
        exact ⟨hx,by simp [p,hy]⟩
      refine ⟨q+1, ?_, g, ?_, ?_⟩
      · rw [Nat.add_mul,Nat.one_mul]
        omega
      · intro x hx
        by_cases h : x ∈ ys
        · simp [g,h]
        · have hh := hf x (isrem x hx h)
          simpa only [g,if_neg h] using Nat.lt_trans hh (Nat.lt_succ_self q)
      · intro j
        by_cases h : j=q
        · apply acyclic_mono hay
          intro x hx
          by_cases hy : x ∈ ys
          · exact hy
          · have hh := hf x (isrem x hx.1 hy)
            have hz : f x = q := by simpa only [g,if_neg hy,h] using hx.2
            omega
        · apply acyclic_mono (hcols j)
          intro x hx
          have hy : x ∉ ys := by
            intro hy
            have he : q=j := by simpa only [g,if_pos hy] using hx.2
            exact h he.symm
          exact ⟨isrem x hx.1 hy,by simpa only [g,if_neg hy] using hx.2⟩
    · refine ⟨n,?_,fun x => xs.idxOf x,?_,?_⟩
      · have hh := Nat.mul_le_mul_right t (show n ≤ T by omega)
        omega
      · intro x hx
        rw [← leq]
        exact List.idxOf_lt_length_iff.mpr hx
      · intro j
        apply independent_is_acyclic
        intro x y hx hy hed
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx.1)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy.1)
        have he : xs.idxOf x = xs.idxOf y := hx.2.trans hy.2.symm
        have eq : x = y := by rw [← h1,← h2]; congr
        subst y
        exact hor.1 x hed

/-- Exact threshold-greedy coloring with no external theorem arguments. -/
theorem acyclic_forbidden_greedy {n k t : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)} (ht : 0 < t)
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ∃ q : Nat, q*t ≤ n + t^(2^(k-1)*(2^(k-1)+2))*t ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col := by
  let xs := List.finRange n
  obtain ⟨q,hq,f,hf,hc⟩ := greedy_lists hor t (t^(exponentFor k)) ht
    (hereditary_chunk ha hor free t) xs (List.nodup_finRange n)
  let col (x : Fin n) : Fin q := ⟨f x,hf x (List.mem_finRange x)⟩
  refine ⟨q,by simpa [xs,exponentFor] using hq,col,?_⟩
  intro j
  apply acyclic_mono (hc j.val)
  intro x hx
  exact ⟨List.mem_finRange x,congrArg (fun i : Fin q => i.val) hx⟩

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_greedy

namespace OSP.HajebiCore

private theorem natural_power_bracket {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    ∃ t : Nat, 0 < t ∧ t^m ≤ n ∧ n < (t+1)^m := by
  obtain ⟨t, htn, hlo, hmax⟩ := finite_max (fun t => t^m ≤ n) n
    (by rw [Nat.zero_pow_of_pos m hm]; exact Nat.zero_le _)
  have htpos : 0 < t := by
    have hl := hmax 1 hn (by simp; omega)
    omega
  refine ⟨t,htpos,hlo,?_⟩
  apply Nat.lt_of_not_ge
  intro hhi
  have htpos' : 0 < t+1 := Nat.succ_pos t
  have hmono : t+1 ≤ (t+1)^m := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right htpos' (show 1 ≤ m by omega)
  have hh := hmax (t+1) (Nat.le_trans hmono hhi) hhi
  omega

private theorem sublinear_arithmetic {n q t e : Nat} (hn : 0 < n) (ht : 0 < t)
    (hlo : t^(e+1) ≤ n) (hhi : n < (t+1)^(e+1)) (hbudget : q*t ≤ n + t^e*t) :
    q^(e+1) ≤ 4^(e+1) * n^e := by
  let m := e+1
  have htop : n ≤ (2*t)^m := Nat.le_trans (Nat.le_of_lt hhi)
    (Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) m)
  have hp : t^e*t = t^(e+1) := (Nat.pow_succ t e).symm
  have hb : q*t ≤ 2*n := by rw [hp] at hbudget; omega
  have hb4 : (q*t)*2 ≤ 4*n := by
    have h := Nat.mul_le_mul_right 2 hb
    omega
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    q^m*n ≤ q^m*(2*t)^m := Nat.mul_le_mul_left _ htop
    _ = ((q*t)*2)^m := by rw [← Nat.mul_pow, Nat.mul_comm 2 t, ← Nat.mul_assoc]
    _ ≤ (4*n)^m := Nat.pow_le_pow_left hb4 m
    _ = (4^m*n^e)*n := by
      rw [Nat.mul_pow, Nat.mul_assoc]
      rfl

/-- Uniform sublinear dichromatic bound in integer powers, with constant 4
outside the root and no external theorem arguments. -/
theorem acyclic_forbidden_sublinear_coloring {n k : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ∃ q : Nat, q^(exponentFor k+1) ≤ 4^(exponentFor k+1)*n^(exponentFor k) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col := by
  by_cases hn : n=0
  · subst n
    refine ⟨0, ?_, id, singleton_coloring hor⟩
    rw [Nat.zero_pow_of_pos (exponentFor k+1) (Nat.succ_pos _)]
    exact Nat.zero_le _
  · have hn' : 0 < n := by omega
    obtain ⟨t,ht,hlo,hhi⟩ := natural_power_bracket hn' (Nat.succ_pos (exponentFor k))
    obtain ⟨q,hq,col,hcol⟩ := acyclic_forbidden_greedy ht ha hor free
    exact ⟨q, sublinear_arithmetic hn' ht hlo hhi hq, col, hcol⟩

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_sublinear_coloring

namespace OSP.HajebiCore

private theorem pair_index_coloring {n : Nat} {D : Digraph (Fin n)} (hor : Oriented D) :
    ∃ col : Fin n → Fin ((n+1)/2), AcyclicColoring D col := by
  let col (x : Fin n) : Fin ((n+1)/2) := ⟨x.val/2, by have h := x.isLt; omega⟩
  refine ⟨col,?_⟩
  intro j k hk hc
  obtain ⟨x,hclose,hedge,hinj,hm⟩ := hc
  let g (i : Fin k) : Fin 2 := ⟨(x i.val).val % 2, Nat.mod_lt _ (by decide)⟩
  have gi : Function.Injective g := by
    intro a b he
    apply hinj
    change x a.val = x b.val
    apply Fin.ext
    have hrem : (x a.val).val % 2 = (x b.val).val % 2 := congrArg (fun z : Fin 2 => z.val) he
    have ha : (x a.val).val/2 = j.val := congrArg (fun z : Fin ((n+1)/2) => z.val) (hm a)
    have hb : (x b.val).val/2 = j.val := congrArg (fun z : Fin ((n+1)/2) => z.val) (hm b)
    omega
  have hk2 := fin_inj_le g gi
  have hc : k = 1 ∨ k = 2 := by omega
  rcases hc with he | he <;> subst k
  · have h : D (x 0) (x 1) := hedge ⟨0, by decide⟩
    rw [hclose] at h
    exact hor.1 _ h
  · have h01 : D (x 0) (x 1) := hedge ⟨0, by decide⟩
    have h12 : D (x 1) (x 2) := hedge ⟨1, by decide⟩
    rw [hclose] at h12
    exact hor.2 _ _ h01 h12

private theorem drop_constant_large {m n q : Nat} (hm : 0 < m) (hn : 0 < n)
    (hbig : 4^(2*m) ≤ n) (hq : q^m ≤ 4^m*n^(m-1)) :
    q^(8*m) ≤ n^(8*m-1) := by
  have h7 : 4^(m*8) ≤ n^7 := by
    have h4 := Nat.pow_le_pow_left hbig 4
    rw [← Nat.pow_mul, show (2*m)*4 = m*8 by omega] at h4
    exact Nat.le_trans h4 (Nat.pow_le_pow_right hn (by decide : 4 ≤ 7))
  have he := Nat.pow_le_pow_left hq 8
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at he
  calc
    q^(8*m) = q^(m*8) := by rw [Nat.mul_comm 8 m]
    _ ≤ 4^(m*8)*n^((m-1)*8) := he
    _ ≤ n^7*n^((m-1)*8) := Nat.mul_le_mul_right _ h7
    _ = n^(8*m-1) := by rw [← Nat.pow_add]; congr 1; omega

private theorem drop_constant_small {m n : Nat} (hm : 0 < m) (hn : 2 ≤ n)
    (hsmall : n < 4^(2*m)) : ((n+1)/2)^(8*m) ≤ n^(8*m-1) := by
  let p := 8*m
  let q := (n+1)/2
  have ht : 3*q ≤ 2*n := by omega
  have hc : n*2^p ≤ 3^p := by
    have h16 : n ≤ 16^m := by
      have he : 4^(2*m) = 16^m := by rw [Nat.pow_mul]
      rw [he] at hsmall
      omega
    calc
      n*2^p ≤ 16^m*2^p := Nat.mul_le_mul_right _ h16
      _ = (16*(2^8))^m := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (3^8)^m := Nat.pow_le_pow_left (by decide : 16*2^8 ≤ 3^8) m
      _ = 3^p := (Nat.pow_mul 3 8 m).symm
  apply Nat.le_of_mul_le_mul_right (c := n) _ (by omega)
  have he : n^(p-1)*n = n^p := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one]
    congr 1
    have h : 0 < p := by omega
    omega
  rw [he]
  apply Nat.le_of_mul_le_mul_right (c := 2^p) _ (Nat.pow_pos (by decide))
  calc
    (q^p*n)*2^p = q^p*(n*2^p) := Nat.mul_assoc _ _ _
    _ ≤ q^p*3^p := Nat.mul_le_mul_left _ hc
    _ = (3*q)^p := by rw [← Nat.mul_pow, Nat.mul_comm q 3]
    _ ≤ (2*n)^p := Nat.pow_le_pow_left ht p
    _ = n^p*2^p := by rw [Nat.mul_pow, Nat.mul_comm]

/-- The uniform unit-constant power bound: exact integer form of
q ≤ n^(1−1/p), with p determined by the order of the forbidden DAG. -/
theorem acyclic_forbidden_coloring_unit_power {n k : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ∃ q : Nat, q^(8*(exponentFor k+1)) ≤ n^(8*(exponentFor k+1)-1) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col := by
  let m := exponentFor k+1
  have hm : 0 < m := Nat.succ_pos _
  by_cases hn : 2 ≤ n
  · by_cases hbig : 4^(2*m) ≤ n
    · obtain ⟨q,hq,col,hcol⟩ := acyclic_forbidden_sublinear_coloring ha hor free
      have he : m-1 = exponentFor k := by simp [m]
      exact ⟨q,drop_constant_large (m := m) hm (by omega) hbig (by rw [he]; exact hq),col,hcol⟩
    · obtain ⟨col,hcol⟩ := pair_index_coloring hor
      exact ⟨(n+1)/2,drop_constant_small (m := m) hm hn (Nat.lt_of_not_ge hbig),col,hcol⟩
  · refine ⟨n,?_,id,singleton_coloring hor⟩
    have hs : n=0 ∨ n=1 := by omega
    rcases hs with he | he <;> subst n
    · rw [Nat.zero_pow_of_pos (8*m) (by omega)]
      exact Nat.zero_le _
    · simp

/-- Both unit-constant bounds of the positive direction, with one common exponent. -/
theorem acyclic_forbidden_common_unit_power {n k : Nat}
    {H : Digraph (Fin k)} {D : Digraph (Fin n)}
    (ha : AcyclicOn H (fun _ => True)) (hor : Oriented D) (free : ¬ SubdigraphCopy H D) :
    ∃ a q : Nat, AcyclicSetOfSize D a ∧
      n ≤ a^(8*(exponentFor k+1)) ∧ q^(8*(exponentFor k+1)) ≤ n^(8*(exponentFor k+1)-1) ∧
      ∃ col : Fin n → Fin q, AcyclicColoring D col := by
  obtain ⟨a,hs,hpow⟩ := acyclic_forbidden_large_set ha hor free
  obtain ⟨q,hq,col,hcol⟩ := acyclic_forbidden_coloring_unit_power ha hor free
  refine ⟨a,q,hs,?_,hq,col,hcol⟩
  change n ≤ a^(exponentFor k) at hpow
  by_cases hn : n=0
  · omega
  · have he : 0 < exponentFor k := by
      have hp : (0 : Nat) < 2^(k-1) := Nat.pow_pos (by decide)
      exact Nat.mul_pos hp (by omega)
    have hap : 0 < a := by
      by_cases haz : a=0
      · rw [haz,Nat.zero_pow_of_pos _ he] at hpow
        omega
      · omega
    exact Nat.le_trans hpow (Nat.pow_le_pow_right hap (by omega))

end OSP.HajebiCore
#print axioms OSP.HajebiCore.acyclic_forbidden_common_unit_power
#print axioms OSP.HajebiCore.acyclic_forbidden_coloring_unit_power
