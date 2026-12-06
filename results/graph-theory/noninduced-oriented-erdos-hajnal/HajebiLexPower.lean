
namespace OSP.HajebiPower

universe u

def Hyperarc (V : Type u) (r : Nat) := (Fin r → V) → Prop

/-- An injective finite-coordinate labeling realizing at most h chosen arcs.
Nonarcs need not be preserved. Lists allow repeated selected arcs. -/
def LocalEmbedding {V : Type u} {r : Nat} (h : Nat) (A : Hyperarc V r) : Prop :=
  ∀ L : List (Fin r → V), L.length ≤ h → (∀ a ∈ L, A a) →
  ∃ p : Nat, ∃ f : V → Nat → Fin r,
    (∀ x y, x ≠ y → ∃ j, j < p ∧ f x j ≠ f y j) ∧
    ∀ a ∈ L, ∃ j, j < p ∧ (∀ l, l < j → ∀ i k, f (a i) l = f (a k) l) ∧
      ∀ i, f (a i) j = i

/-- First-coordinate product: cross arcs use A; within a fiber use B. -/
def lexProduct {V W : Type u} {r : Nat} (A : Hyperarc V r) (B : Hyperarc W r) :
    Hyperarc (V × W) r := fun a =>
  A (fun i => (a i).1) ∨
    ((∀ i k, (a i).1 = (a k).1) ∧ B (fun i => (a i).2))

/-- Concatenating two labelings proves lexicographic closure; cf. Hajebi Lemma 3.5. -/
theorem localEmbedding_product {V W : Type u} {h r : Nat} {A : Hyperarc V r}
    {B : Hyperarc W r} (ha : LocalEmbedding h A) (hb : LocalEmbedding h B) :
    LocalEmbedding h (lexProduct A B) := by
  classical
  intro L hL hadm
  let lf : (Fin r → V × W) → (Fin r → V) := fun a i => (a i).1
  let rf : (Fin r → V × W) → (Fin r → W) := fun a i => (a i).2
  let la := L.filter (fun a => decide (A (lf a)))
  let lb := L.filter (fun a => decide (B (rf a)))
  have hal : (la.map lf).length ≤ h := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ L) hL
  have hbl : (lb.map rf).length ≤ h := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ L) hL
  obtain ⟨p, f, hf, hfa⟩ := ha (la.map lf) hal (by
    intro a hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  obtain ⟨q, g, hg, hgb⟩ := hb (lb.map rf) hbl (by
    intro a hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  let F : V × W → Nat → Fin r :=
    fun x j => if j < p then f x.1 j else g x.2 (j - p)
  refine ⟨p + q, F, ?_, ?_⟩
  · intro x y hxy
    by_cases h : x.1 = y.1
    · have h' : x.2 ≠ y.2 := fun hh => hxy (Prod.ext h hh)
      obtain ⟨j, hj, hj'⟩ := hg _ _ h'
      refine ⟨p + j, by omega, ?_⟩
      simpa [F, show ¬ p + j < p by omega] using hj'
    · obtain ⟨j, hj, hj'⟩ := hf _ _ h
      exact ⟨j, by omega, by simpa [F, hj] using hj'⟩
  · intro a hmem
    rcases hadm a hmem with hac | ⟨hconst, hbc⟩
    · have hm : lf a ∈ la.map lf :=
        List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hmem, decide_eq_true hac⟩, rfl⟩
      obtain ⟨j, hj, hbefore, hat⟩ := hfa _ hm
      refine ⟨j, by omega, ?_, ?_⟩
      · intro l hl i k
        simpa [F, lf, show l < p by omega] using hbefore l hl i k
      · intro i
        simpa [F, lf, hj] using hat i
    · have hm : rf a ∈ lb.map rf :=
        List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hmem, decide_eq_true hbc⟩, rfl⟩
      obtain ⟨j, hj, hbefore, hat⟩ := hgb _ hm
      refine ⟨p + j, by omega, ?_, ?_⟩
      · intro l hl i k
        by_cases hlp : l < p
        · simp [F, hlp, hconst i k]
        · simpa [F, rf, hlp] using hbefore (l - p) (by omega) i k
      · intro i
        simpa [F, rf, show ¬ p + j < p by omega] using hat i

def Power (V : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => V × Power V n

def lexPower {V : Type u} {r : Nat} (A : Hyperarc V r) :
    (n : Nat) → Hyperarc (Power V n) r
  | 0 => fun _ => False
  | n + 1 => lexProduct A (lexPower A n)

theorem localEmbedding_lexPower {V : Type u} {h r : Nat} (hr : 0 < r)
    {A : Hyperarc V r} (ha : LocalEmbedding h A) (n : Nat) :
    LocalEmbedding h (lexPower A n) := by
  induction n with
  | zero =>
    intro L _ hL
    refine ⟨0, fun _ _ => ⟨0, hr⟩, ?_, ?_⟩
    · intro x y h
      change PUnit at x y
      exact False.elim (h (Subsingleton.elim x y))
    · intro a hm
      exact False.elim (hL a hm)
  | succ n ih => exact localEmbedding_product ha ih

end OSP.HajebiPower

#print axioms OSP.HajebiPower.localEmbedding_product
#print axioms OSP.HajebiPower.localEmbedding_lexPower

namespace OSP.HajebiPower

/-- The selected support consists exactly of vertices used by at least one selected arc. -/
def Used {V : Type u} {r : Nat} (L : List (Fin r → V)) (x : V) : Prop :=
  ∃ a ∈ L, ∃ i, a i = x

/-- The source paper only needs a labeling on the finite subdigraph's vertices.
For finite vertex types it suffices to label just the used vertices: append an
injective separating tail to the other vertices without changing a selected arc. -/
theorem localEmbedding_fin_of_used {v h r : Nat} (hr : 2 ≤ r) {A : Hyperarc (Fin v) r}
    (H : ∀ L : List (Fin r → Fin v), L.length ≤ h → (∀ a ∈ L, A a) →
      ∃ p : Nat, ∃ f : Fin v → Nat → Fin r,
        (∀ x y, Used L x → Used L y → x ≠ y → ∃ j, j < p ∧ f x j ≠ f y j) ∧
        ∀ a ∈ L, ∃ j, j < p ∧ (∀ l, l < j → ∀ i k, f (a i) l = f (a k) l) ∧
          ∀ i, f (a i) j = i) : LocalEmbedding h A := by
  classical
  intro L hl ha
  obtain ⟨p, f, hsep, hgood⟩ := H L hl ha
  let zero : Fin r := ⟨0, by omega⟩
  let one : Fin r := ⟨1, by omega⟩
  have h01 : zero ≠ one := by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
  let F : Fin v → Nat → Fin r := fun x j =>
    if j < p then f x j else if Used L x then zero else if j - p = x.val then one else zero
  refine ⟨p + v, F, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : Used L x
    · by_cases hy : Used L y
      · obtain ⟨j, hj, hj'⟩ := hsep x y hx hy hxy
        exact ⟨j, by omega, by simpa [F, hj] using hj'⟩
      · refine ⟨p + y.val, by have := y.isLt; omega, ?_⟩
        simpa [F, hx, hy, show ¬ p + y.val < p by omega] using h01
    · have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      refine ⟨p + x.val, by have := x.isLt; omega, ?_⟩
      by_cases hy : Used L y
      · simpa [F, hx, hy, show ¬ p + x.val < p by omega] using Ne.symm h01
      · simpa [F, hx, hy, hval, show ¬ p + x.val < p by omega] using Ne.symm h01
  · intro a hm
    obtain ⟨j, hj, hp, hat⟩ := hgood a hm
    refine ⟨j, by omega, ?_, ?_⟩
    · intro l hl i k
      simpa [F, show l < p by omega] using hp l hl i k
    · intro i
      simpa [F, hj] using hat i

end OSP.HajebiPower

#print axioms OSP.HajebiPower.localEmbedding_fin_of_used
