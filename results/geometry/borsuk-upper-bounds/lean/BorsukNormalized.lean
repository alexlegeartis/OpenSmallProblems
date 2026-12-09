import LensTransfer
open scoped BigOperators
namespace OSP.Borsuk

def Normalized {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, sqDistance x y ≤ 1

def BorsukUpper (n k : ℕ) : Prop :=
  ∀ A : Set (Fin n → ℝ), Normalized A →
    StrictCover (fun x y : A => sqDistance x.1 y.1) k

noncomputable def jungRadius (m : ℕ) : ℝ := Real.sqrt (((m:ℝ)+1)/(2*((m:ℝ)+2)))

/-- The Jung–Lassak placement into two intersecting balls, preserving squared distances. -/
def LassakInput : Prop :=
  ∀ m (A : Set (Fin (m+1) → ℝ)), Normalized A →
    ∃ f : A → {x : (Fin m → ℝ) × ℝ // InLens (jungRadius m) x},
      ∀ x y : A, sqDistance x.1 y.1 = lensDist (f x).1 (f y).1

theorem closed_acute_borsuk (H : LassakInput) {m k : ℕ}
    (h : ClosedAcute m k) : BorsukUpper (m+1) (k+1) := by
  intro A ha
  obtain ⟨f,hf⟩ := H m A ha
  let R := jungRadius m
  have hR : 0 < R := by unfold R jungRadius; positivity
  have hR' : 2*R^2 < 1 := by
    unfold R jungRadius
    rw [Real.sq_sqrt (by positivity)]
    have hp : 0 < 2*((m:ℝ)+2) := by positivity
    simpa [mul_div_assoc] using (div_lt_one hp).mpr (by linarith : (2:ℝ)*(m+1) < 2*(m+2))
  obtain ⟨j,hj,tag,q,hq,hmain⟩ := lens_cover (R:=R) hR hR' h
  refine ⟨j,hj,tag ∘ f,q,hq,?_⟩
  intro x y he
  exact (hf x y).trans_le (hmain (f x) (f y) he)

def angularLabels (m : ℕ) : ℕ := if m=1 then 2 else 2*m+2^(m-1)

theorem block_allowed {m : ℕ} (h : m=1 ∨ 7≤m) : ClosedAcute m (angularLabels m) := by
  rcases h with rfl|h
  · simpa [angularLabels] using closed_acute_ray
  · simpa [angularLabels,show m≠1 by omega] using block_ge_seven h

def productLabels (dims : List ℕ) : ℕ := (dims.map angularLabels).prod

theorem acute_product_list (ds : List ℕ) (h : ∀ m ∈ ds, m=1 ∨ 7≤m) :
    ClosedAcute ds.sum (productLabels ds) := by
  induction ds with
  | nil => exact closed_acute_zero
  | cons a ds ih =>
    have h₁ := block_allowed (h a (by simp))
    have h₂ := ih (fun m hm => h m (by simp [hm]))
    exact closed_acute_product h₁ h₂

theorem borsuk_product_list (H : LassakInput) (ds : List ℕ)
    (h : ∀ m ∈ ds, m=1 ∨ 7≤m) : BorsukUpper (ds.sum+1) (productLabels ds+1) :=
  closed_acute_borsuk H (acute_product_list ds h)

def verifiedRows : List (ℕ×ℕ) :=
  [(8,79),(9,145),(10,275),(11,533),(12,1047),
   (15,6085),(16,11233),(17,20737),(18,39457),(19,75077),(20,145769)]

theorem borsuk_rows_ge_seven (H : LassakInput) :
    ∀ row ∈ verifiedRows, BorsukUpper row.1 row.2 := by
  intro row hr
  simp [verifiedRows] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact borsuk_product_list H [7] (by simp)
  · exact borsuk_product_list H [8] (by simp)
  · exact borsuk_product_list H [9] (by simp)
  · exact borsuk_product_list H [10] (by simp)
  · exact borsuk_product_list H [11] (by simp)
  · exact borsuk_product_list H [7,7] (by simp)
  · exact borsuk_product_list H [7,8] (by simp)
  · exact borsuk_product_list H [8,8] (by simp)
  · exact borsuk_product_list H [8,9] (by simp)
  · exact borsuk_product_list H [9,9] (by simp)
  · exact borsuk_product_list H [9,10] (by simp)

#print axioms borsuk_rows_ge_seven
end OSP.Borsuk
