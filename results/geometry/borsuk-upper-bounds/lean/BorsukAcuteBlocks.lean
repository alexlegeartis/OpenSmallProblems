import Init

namespace OSP.BorsukAcuteBlocks

/-- Acute horizontal block label count. -/
def labels (m : Nat) : Nat := if m = 1 then 2 else 2*m + 2^(m-1)

structure Geometry (Acute Bound : Nat → Nat → Prop) : Prop where
  empty : Acute 0 1
  ray : Acute 1 2
  block : ∀ m, 6 ≤ m → Acute m (labels m)
  orthogonalProduct : ∀ d e a b, Acute d a → Acute e b → Acute (d+e) (a*b)
  -- Tolmachev, Proposition 3.3: horizontal product labels plus one upper cap.
  lens : ∀ d k, Acute d k → Bound (d+1) (k+1)

def assembled : List Nat → Nat
  | [] => 1
  | m::ms => labels m * assembled ms

theorem product_bound {Acute Bound : Nat → Nat → Prop} (g : Geometry Acute Bound)
    (dims : List Nat) (allowed : ∀ m ∈ dims, m=1 ∨ 6≤m) :
    Acute dims.sum (assembled dims) := by
  induction dims with
  | nil => exact g.empty
  | cons m ms ih =>
    have ht := ih (fun j hj => allowed j (by simp [hj]))
    have hm : Acute m (labels m) := by
      rcases allowed m (by simp) with he | h
      · subst m; exact g.ray
      · exact g.block m h
    simpa [assembled, List.sum_cons] using g.orthogonalProduct _ _ _ _ hm ht

def tableBlocks : List (List Nat) :=
  [[7],[8],[9],[10],[11],[6,6],[6,7],[7,7],[7,8],[8,8],[8,9],[9,9],[9,10]]

theorem literal_rows : tableBlocks.map (fun ds => (ds.sum+1, assembled ds+1)) =
    [(8,79),(9,145),(10,275),(11,533),(12,1047),(13,1937),(14,3433),
     (15,6085),(16,11233),(17,20737),(18,39457),(19,75077),(20,145769)] := by decide

theorem all_rows {Acute Bound : Nat → Nat → Prop} (g : Geometry Acute Bound) :
    ∀ row ∈ ([(8,79),(9,145),(10,275),(11,533),(12,1047),(13,1937),(14,3433),
     (15,6085),(16,11233),(17,20737),(18,39457),(19,75077),(20,145769)] : List (Nat×Nat)),
      Bound row.1 row.2 := by
  intro row hr
  rw [←literal_rows] at hr
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hr
  have hall : ∀ d ∈ ds, d=1 ∨ 6 ≤ d := by
    simp [tableBlocks] at hds
    rcases hds with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst ds <;> simp
  exact g.lens _ _ (product_bound g ds hall)

/-- The three factor types in the bound compared in Theorem 4. -/
def oldDims : List Nat → Prop := fun ds => ∀ d ∈ ds, d=1 ∨ d=7 ∨ d=8

def oldWeight (d : Nat) : Nat := if d=7 then 88 else if d=8 then 156 else 2

def oldProduct : List Nat → Nat
  | [] => 1
  | m::ms => oldWeight m * oldProduct ms

theorem old_product_positive (ds : List Nat) : 0 < oldProduct ds := by
  induction ds with
  | nil => decide
  | cons m ms ih =>
    apply Nat.mul_pos _ ih
    unfold oldWeight
    by_cases h : m=7
    · simp [h]
    · by_cases h2 : m=8 <;> simp [h,h2]

theorem product_comparison (ds : List Nat) (ha : oldDims ds) :
    assembled ds ≤ oldProduct ds ∧
      ((7 ∈ ds ∨ 8 ∈ ds) → assembled ds < oldProduct ds) := by
  induction ds with
  | nil => simp [assembled, oldProduct]
  | cons m ms ih =>
    have htail := ih (fun j hj => ha j (by simp [hj]))
    have hm := ha m (by simp)
    have hcompare : labels m ≤ oldWeight m := by
      rcases hm with rfl|rfl|rfl <;> decide
    constructor
    · exact Nat.mul_le_mul hcompare htail.1
    · intro hhit
      simp only [assembled,oldProduct]
      by_cases h : m=1
      · subst m
        have ht : 7 ∈ ms ∨ 8 ∈ ms := by simpa using hhit
        exact Nat.mul_lt_mul_of_pos_left (htail.2 ht) (by decide)
      · have hs : labels m < oldWeight m := by
          rcases hm with hm|rfl|rfl
          · exact False.elim (h hm)
          · decide
          · decide
        calc
          labels m * assembled ms ≤ labels m * oldProduct ms := Nat.mul_le_mul_left _ htail.1
          _ < oldWeight m * oldProduct ms := Nat.mul_lt_mul_of_pos_right hs (old_product_positive ms)

theorem all_ones (ds : List Nat) (h : ∀ d ∈ ds, d=1) :
    ds.sum=ds.length ∧ oldProduct ds=2^ds.length := by
  induction ds with
  | nil => decide
  | cons m ms ih =>
    have hm := h m (by simp)
    subst m
    have ht := ih (fun j hj => h j (by simp [hj]))
    constructor
    · simp [ht.1, Nat.add_comm]
    · simp [oldProduct, oldWeight, ht.2, Nat.pow_succ, Nat.mul_comm]

theorem replicate_ones (n : Nat) :
    (List.replicate n 1).sum=n ∧ assembled (List.replicate n 1)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · simp [List.replicate_succ, ih.1, Nat.add_comm]
    · simp [List.replicate_succ, assembled, labels, ih.2, Nat.pow_succ, Nat.mul_comm]

/-- A strict improvement over every old factorization in the same dimension.
No attainment or solver assumption is needed for the old optimum. -/
theorem strict_against_every_factorization (ds : List Nat) (ha : oldDims ds)
    (hsize : 7 ≤ ds.sum) :
    ∃ es : List Nat, (∀ m ∈ es, m=1 ∨ 6≤m) ∧ es.sum=ds.sum ∧
      assembled es < oldProduct ds := by
  by_cases hhit : 7 ∈ ds ∨ 8 ∈ ds
  · refine ⟨ds,?_,rfl,(product_comparison ds ha).2 hhit⟩
    intro m hm
    rcases ha m hm with rfl|rfl|rfl <;> decide
  · have hall : ∀ m ∈ ds, m=1 := by
      intro m hm
      rcases ha m hm with e|rfl|rfl
      · exact e
      · exact False.elim (hhit (Or.inl hm))
      · exact False.elim (hhit (Or.inr hm))
    let k := ds.sum-7
    have hd : 7+k=ds.sum := by dsimp [k]; omega
    let es := 7 :: List.replicate k 1
    have hr := replicate_ones k
    refine ⟨es,?_,?_,?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact Or.inr (by decide)
      · exact Or.inl ((List.eq_of_mem_replicate hm))
    · change 7 + (List.replicate k 1).sum = ds.sum
      omega
    · have ho := all_ones ds hall
      change 78 * assembled (List.replicate k 1) < oldProduct ds
      rw [hr.2, ho.2, ←ho.1, ←hd, Nat.pow_add]
      apply Nat.mul_lt_mul_of_pos_right (by decide : 78 < 2^7)
      exact Nat.pow_pos (by decide)

theorem strict_lens_bound {Acute Bound : Nat → Nat → Prop} (g : Geometry Acute Bound)
    (ds : List Nat) (ha : oldDims ds) (hsize : 7 ≤ ds.sum) :
    ∃ k, k < oldProduct ds+1 ∧ Bound (ds.sum+1) k := by
  obtain ⟨es,he,hs,hk⟩ := strict_against_every_factorization ds ha hsize
  refine ⟨assembled es+1,by omega,?_⟩
  rw [←hs]
  exact g.lens _ _ (product_bound g es he)

#print axioms OSP.BorsukAcuteBlocks.all_rows
#print axioms OSP.BorsukAcuteBlocks.strict_against_every_factorization
#print axioms OSP.BorsukAcuteBlocks.strict_lens_bound

end OSP.BorsukAcuteBlocks
