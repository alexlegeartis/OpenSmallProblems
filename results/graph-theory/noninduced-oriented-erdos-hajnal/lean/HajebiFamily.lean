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

private theorem uniform_nat_bound (k : Nat) (len : Fin k → Nat) :
    ∃ r : Nat, 3 ≤ r ∧ ∀ i, len i < r := by
  induction k with
  | zero => exact ⟨3, Nat.le_refl _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r, hr, hsmall⟩ := ih (fun i => len i.castSucc)
    refine ⟨r + len (Fin.last k) + 1, by omega, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · omega
    · intro j
      have ht := hsmall j
      omega

private theorem no_family_copy {k n r : Nat} {V : Fin k → Type}
    {H : (i : Fin k) → Digraph (V i)} (len : Fin k → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (hbound : ∀ i, len i < r) {D : Digraph (Fin n)}
    (hshort : ∀ j, 0 < j → j < r → ¬ ClosedWalk D j) :
    ∀ i, ¬ SubdigraphCopy (H i) D := by
  intro i
  have h := hl i
  exact no_copy_of_short_walk (by omega) (hbound i) (cycle i) hshort

theorem cyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : AmplificationInput)
    (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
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
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_, ?_⟩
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

theorem cyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : AmplificationInput)
    (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  let c := d + 2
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
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_⟩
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
#print axioms OSP.HajebiCore.cyclic_family_counterexamples
#print axioms OSP.HajebiCore.cyclic_family_no_polynomial

namespace OSP.HajebiCore

/-- An oriented graph which is not acyclic has a closed walk of length at least three. -/
theorem closed_walk_of_not_acyclic {V : Type u} {H : Digraph V}
    (hor : Oriented H) (hcyc : ¬ AcyclicOn H (fun _ => True)) :
    ∃ l : Nat, 3 ≤ l ∧ ClosedWalk H l := by
  have hw : ∃ l : Nat, 0 < l ∧ CycleIn H (fun _ => True) l := by
    apply Classical.byContradiction
    intro h
    apply hcyc
    intro l hl cyc
    exact h ⟨l, hl, cyc⟩
  obtain ⟨l, hl, x, hx, harc, _, _⟩ := hw
  refine ⟨l, ?_, x, hx, harc⟩
  apply Nat.le_of_not_gt
  intro hlt
  have h0 := harc ⟨0, hl⟩
  change H (x 0) (x 1) at h0
  by_cases h1 : l = 1
  · rw [h1] at hx
    rw [hx] at h0
    exact hor.1 _ h0
  · have h2 : l = 2 := by omega
    have hback := harc ⟨1, by omega⟩
    change H (x 1) (x 2) at hback
    rw [h2] at hx
    rw [hx] at hback
    exact hor.2 _ _ h0 hback

/-- The negative direction for a finite family stated directly with the negation
of the same acyclicity predicate used in the positive direction. -/
theorem nonacyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : AmplificationInput) (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cyclic_family_counterexamples H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify c N hc

/-- The corresponding statement for every polynomial upper envelope. -/
theorem nonacyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : AmplificationInput) (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cyclic_family_no_polynomial H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify B d N

end OSP.HajebiCore
#print axioms OSP.HajebiCore.closed_walk_of_not_acyclic
#print axioms OSP.HajebiCore.nonacyclic_family_counterexamples
#print axioms OSP.HajebiCore.nonacyclic_family_no_polynomial

namespace OSP.HajebiCore

/-- Only cofinally many orders are needed, separately for each pair of parameters. -/
def CofinalAmplificationInput : Prop :=
  ∀ r c : Nat, 3 ≤ r → 0 < c → ∀ M : Nat,
    ∃ m : Nat, M < m ∧ ∃ A : Hyperdigraph (Fin (m^c)) r,
      LocalLex A ∧ (∀ a, A a → Function.Injective a) ∧ Rich A m

theorem eventual_to_cofinal (h : AmplificationInput) : CofinalAmplificationInput := by
  intro r c hr hc N
  obtain ⟨M, hM⟩ := h r c hr hc
  exact ⟨M + N + 1, by omega, hM _ (by omega) (by omega)⟩

theorem cofinal_cyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : CofinalAmplificationInput)
    (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  obtain ⟨m, hmBig, hA⟩ := amplify r c hr hc (N + 1)
  have hm : 0 < m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm hA
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_, ?_⟩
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

theorem cofinal_cyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (len : Fin p → Nat)
    (hl : ∀ i, 2 ≤ len i) (cycle : ∀ i, ClosedWalk (H i) (len i))
    (amplify : CofinalAmplificationInput)
    (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  obtain ⟨r, hr, hbound⟩ := uniform_nat_bound p len
  let c := d + 2
  have hc : 0 < c := by omega
  obtain ⟨m, hmBig, hA⟩ := amplify r c hr hc (N + B + 1)
  have hm : 0 < m := by omega
  obtain ⟨D, hor, hshort, _, hsmall⟩ :=
    prescribed_girth_and_small_acyclic hr hc hm hA
  have hn : m ≤ m^c := by
    have h := Nat.pow_le_pow_right hm (show 1 ≤ c by omega)
    simpa only [Nat.pow_one] using h
  have hNn : N < m^c := Nat.lt_of_lt_of_le (by omega) hn
  refine ⟨m^c, hNn, D, hor, no_family_copy len hl cycle hbound hshort, ?_⟩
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


theorem cofinal_nonacyclic_family_counterexamples {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : CofinalAmplificationInput) (c N : Nat) (hc : 0 < c) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      (∀ k : Nat, ∀ s : Fin k → Fin n, Function.Injective s →
        AcyclicOn D (fun v => ∃ j, v = s j) → k^c < n) ∧
      (∀ q : Nat, ∀ col : Fin n → Fin q, AcyclicColoring D col → n^(c-1) < q^c) := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cofinal_cyclic_family_counterexamples H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify c N hc

/-- The corresponding statement for every polynomial upper envelope. -/
theorem cofinal_nonacyclic_family_no_polynomial {p : Nat} {V : Fin p → Type}
    (H : (i : Fin p) → Digraph (V i)) (hor : ∀ i, Oriented (H i))
    (hcyc : ∀ i, ¬ AcyclicOn (H i) (fun _ => True))
    (amplify : CofinalAmplificationInput) (B d N : Nat) :
    ∃ n : Nat, N < n ∧ ∃ D : Digraph (Fin n), Oriented D ∧
      (∀ i, ¬ SubdigraphCopy (H i) D) ∧
      ∀ a q : Nat, ∀ s : Fin a → Fin n, Function.Injective s →
        IndependentOn D (fun v => ∃ j, v = s j) →
        ∀ col : Fin n → Fin q, AcyclicColoring D col → B * (max 1 a)^d < q := by
  have hw := fun i => closed_walk_of_not_acyclic (hor i) (hcyc i)
  exact cofinal_cyclic_family_no_polynomial H
    (fun i => Classical.choose (hw i))
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (Classical.choose_spec (hw i)).1)
    (fun i => (Classical.choose_spec (hw i)).2) amplify B d N


end OSP.HajebiCore
#print axioms OSP.HajebiCore.eventual_to_cofinal
#print axioms OSP.HajebiCore.cofinal_nonacyclic_family_counterexamples
#print axioms OSP.HajebiCore.cofinal_nonacyclic_family_no_polynomial
