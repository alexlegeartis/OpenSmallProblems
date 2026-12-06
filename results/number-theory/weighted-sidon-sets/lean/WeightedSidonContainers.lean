/- OpenSmallProblems weighted-sidon-sets, Section 1, finite precursor to (1).
   Yang (2026), arXiv:2611.39808v1, Section 4, supplies the encoding; the
   formalization below checks the weighted counting after that input. -/
namespace OSP.WeightedSidon

universe u v

def total {V : Type u} (w : V → Nat) : List V → Nat
  | [] => 0
  | a :: as => w a + total w as

private theorem total_append {V : Type u} (w : V → Nat) (xs ys : List V) :
    total w (xs ++ ys) = total w xs + total w ys := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => simp only [List.cons_append, total, ih]; omega

private theorem total_map {V : Type u} {W : Type v} (w : W → Nat) (f : V → W) (xs : List V) :
    total w (xs.map f) = total (fun a => w (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, total, ih]

private theorem total_scale {V : Type u} (w : V → Nat) (c : Nat) (xs : List V) :
    total (fun a => c * w a) xs = c * total w xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => simp only [total, ih, Nat.mul_add]

private theorem total_bind {V : Type u} {W : Type v} (w : W → Nat) (f : V → List W) (xs : List V) :
    total w (xs.flatMap f) = total (fun a => total w (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, total_append, total, ih]

private theorem total_sublist {V : Type u} (w : V → Nat) {xs ys : List V}
    (h : xs.Sublist ys) : total w xs ≤ total w ys := by
  induction h with
  | slnil => simp [total]
  | cons _ _ ih => simp only [total]; omega
  | cons_cons _ _ ih => simp only [total]; omega

private theorem total_bound {V : Type u} (xs : List V) (w : V → Nat) (B : Nat)
    (h : ∀ x ∈ xs, w x ≤ B) : total w xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih (fun y hy => h y (by simp [hy]))
    simp only [total,List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every profile picks either none or one site in each labelled part. -/
def profiles {V : Type u} : List (List V) → List (List (Option V))
  | [] => [[]]
  | P :: Ps => (none :: P.map some).flatMap (fun a => (profiles Ps).map (List.cons a))

def siteOrEmpty {V : Type u} (w : V → Nat) (b : Nat) : Option V → Nat
  | none => b
  | some x => w x

def profileMass {V : Type u} (w : V → Nat) (b : Nat) : List (Option V) → Nat
  | [] => 1
  | a :: as => siteOrEmpty w b a * profileMass w b as

def productBound {V : Type u} (w : V → Nat) (b : Nat) : List (List V) → Nat
  | [] => 1
  | P :: Ps => (b + total w P) * productBound w b Ps

/-- Dropping feasibility and summing unrestricted choices gives the product.
Empty sites weigh b (=1 for integral activities; a common denominator can
instead be folded into b for an exact scaled expression). -/
theorem unrestricted_profile_mass {V : Type u} (w : V → Nat) (b : Nat) (parts : List (List V)) :
    total (profileMass w b) (profiles parts) = productBound w b parts := by
  induction parts with
  | nil => simp [profiles, total, profileMass, productBound]
  | cons P Ps ih =>
    rw [profiles, productBound, total_bind]
    have h (a : Option V) : total (profileMass w b) ((profiles Ps).map (List.cons a)) =
        siteOrEmpty w b a * productBound w b Ps := by
      rw [total_map]
      change total (fun as => siteOrEmpty w b a * profileMass w b as) (profiles Ps) = _
      rw [total_scale, ih]
    simp only [h, Nat.mul_comm _ (productBound w b Ps)]
    rw [total_scale, total, total_map]
    change productBound w b Ps * (b + total w P) = _
    rfl

/-- A tagged family: one container and deletion record, with an admissible
sublist of its profiles, after choosing any enumeration of the code image
compatible with the unrestricted profile enumeration. -/
structure Record (V : Type u) where
  parts : List (List V)
  retained : List (List (Option V))
  respects : retained.Sublist (profiles parts)
  removed : List V

def codeMass {V : Type u} (w : V → Nat) (b : Nat) (C : Record V) : Nat :=
  ((C.removed.map w).prod) * total (profileMass w b) C.retained

private theorem removed_cost {V : Type u} (w : V → Nat) (W : Nat) (xs : List V)
    (h : ∀ x ∈ xs, w x ≤ W) : (xs.map w).prod ≤ W^xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm (W^as.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Finite two-level container bound before logarithms. Each actual object is
encoded with its weight in one used tagged slot; the external container result
supplies that encoding, the budget on records, and the deletion/part bounds.
The formula does not require independent choices in the constrained objects. -/
theorem weighted_container_bound {V : Type u} (w : V → Nat) (b W K M : Nat)
    (family : List (Record V)) (hw : 1 ≤ W)
    (hrem : ∀ C ∈ family, C.removed.length ≤ K ∧ ∀ x ∈ C.removed, w x ≤ W)
    (hprod : ∀ C ∈ family, productBound w b C.parts ≤ M) :
    total (codeMass w b) family ≤ family.length * (W^K*M) := by
  apply total_bound
  intro C hC
  have h1 := removed_cost w W C.removed (hrem C hC).2
  have h2 := Nat.pow_le_pow_right (show 0 < W by omega) (hrem C hC).1
  have h3 := total_sublist (profileMass w b) C.respects
  rw [unrestricted_profile_mass] at h3
  exact Nat.mul_le_mul (Nat.le_trans h1 h2) (Nat.le_trans h3 (hprod C hC))

end OSP.WeightedSidon
#print axioms OSP.WeightedSidon.unrestricted_profile_mass
#print axioms OSP.WeightedSidon.weighted_container_bound

namespace OSP.WeightedSidon

private theorem total_perm {V : Type u} (w : V → Nat) {xs ys : List V}
    (h : xs.Perm ys) : total w xs = total w ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A weighted slot records the factor of the deletion separately from the
retained profile. The tags are persistent even if two masses coincide. -/
def slotMass {V : Type u} (w : V → Nat) (b : Nat) (tag : List V × List (Option V)) : Nat :=
  (tag.1.map w).prod * profileMass w b tag.2

def slots {V : Type u} (family : List (Record V)) : List (List V × List (Option V)) :=
  family.flatMap (fun C => C.retained.map (fun a => (C.removed,a)))

private theorem slot_total {V : Type u} (w : V → Nat) (b : Nat) (family : List (Record V)) :
    total (slotMass w b) (slots family) = total (codeMass w b) family := by
  rw [slots,total_bind]
  induction family with
  | nil => rfl
  | cons C Cs ih =>
    simp only [total, ih]
    rw [total_map]
    exact congrArg (fun k => k + total (codeMass w b) Cs)
      (total_scale (profileMass w b) ((C.removed.map w).prod) C.retained)

/-- Equation (1)'s counting step with the weight-preserving encoding as an
explicit input, for integer site weights. The lists on the two sides of perm
are matched with multiplicity: one source object per admitted tagged slot.
This is not an assumption of equal container and source masses, nor does it
assert that choosing independently in all parts gives valid Sidon sets. -/
theorem weighted_mass_of_encoding {V : Type u} (w : V → Nat) (W K M : Nat)
    (sets : List (List V)) (family : List (Record V)) (hw : 1 ≤ W)
    (hrem : ∀ C ∈ family, C.removed.length ≤ K ∧ ∀ x ∈ C.removed, w x ≤ W)
    (hprod : ∀ C ∈ family, productBound w 1 C.parts ≤ M)
    (perm : (sets.map (fun A => (A.map w).prod)).Perm ((slots family).map (slotMass w 1))) :
    total (fun A => (A.map w).prod) sets ≤ family.length*(W^K*M) := by
  have h := total_perm (fun (n : Nat) => n) perm
  rw [total_map,total_map,slot_total] at h
  rw [h]
  exact weighted_container_bound w 1 W K M family hw hrem hprod

end OSP.WeightedSidon
#print axioms OSP.WeightedSidon.weighted_mass_of_encoding

namespace OSP.WeightedSidon

private theorem mem_split {T : Type v} {a : T} {ys : List T} (h : a ∈ ys) :
    ∃ l r, ys = l ++ a :: r := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨[],ys,rfl⟩
    · obtain ⟨l,r,he⟩ := ih htail
      exact ⟨y::l,r,congrArg (List.cons y) he⟩

private theorem weighted_injection {S : Type u} {T : Type v} (f : S → T)
    (ws : S → Nat) (wt : T → Nat) (xs : List S) (ys : List T)
    (hn : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (hmem : ∀ x ∈ xs, f x ∈ ys) (hwt : ∀ x ∈ xs, ws x ≤ wt (f x)) :
    total ws xs ≤ total wt ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨left,right,he⟩ := mem_split (hmem x (by simp))
    have hnew : ∀ a ∈ xs, f a ∈ left ++ right := by
      intro a ha
      have ht := hmem a (by simp [ha])
      rw [he] at ht
      rcases List.mem_append.mp ht with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · rcases List.mem_cons.mp h with h | h
        · have hax := hinj a (by simp [ha]) x (by simp) h
          exact False.elim ((List.nodup_cons.mp hn).1 (hax ▸ ha))
        · exact List.mem_append.mpr (Or.inr h)
    have htail := ih (left ++ right) (List.nodup_cons.mp hn).2
      (fun a ha b hb eq => hinj a (by simp [ha]) b (by simp [hb]) eq)
      hnew (fun a ha => hwt a (by simp [ha]))
    have hx := hwt x (by simp)
    rw [he,total,total_append,total] 
    rw [total_append] at htail
    omega

/-- The version used for an actual injective container/deletion encoding.
Each distinct source set occupies a distinct admissible slot and does not gain
weight under decoding. Unused slots can remain in the lists of records. -/
theorem weighted_mass_of_injective_encoding {V : Type u} (w : V → Nat) (W K M : Nat)
    (sets : List (List V)) (family : List (Record V)) (hw : 1 ≤ W)
    (hrem : ∀ C ∈ family, C.removed.length ≤ K ∧ ∀ x ∈ C.removed, w x ≤ W)
    (hprod : ∀ C ∈ family, productBound w 1 C.parts ≤ M)
    (encode : List V → List V × List (Option V)) (hn : sets.Nodup)
    (hinj : ∀ x ∈ sets, ∀ y ∈ sets, encode x = encode y → x = y)
    (hmem : ∀ x ∈ sets, encode x ∈ slots family)
    (hweight : ∀ x ∈ sets, (x.map w).prod ≤ slotMass w 1 (encode x)) :
    total (fun A => (A.map w).prod) sets ≤ family.length*(W^K*M) := by
  have hh := weighted_injection encode _ (slotMass w 1) sets (slots family) hn hinj hmem hweight
  rw [slot_total] at hh
  exact Nat.le_trans hh (weighted_container_bound w 1 W K M family hw hrem hprod)

end OSP.WeightedSidon
#print axioms OSP.WeightedSidon.weighted_mass_of_injective_encoding
