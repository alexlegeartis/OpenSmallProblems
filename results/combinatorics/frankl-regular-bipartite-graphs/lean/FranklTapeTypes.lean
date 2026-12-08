import FranklTypeMode

open Finset Function
open scoped BigOperators
namespace OSP.Frankl
noncomputable section

variable {P β : Type*} [Fintype P] [Fintype β] [DecidableEq P] [DecidableEq β]
variable {k : ℕ}

def tapeTypes (m : P→β→ℕ) : Finset (P → Fin k → β) :=
  Fintype.piFinset (fun p => typeWords (m p))

@[simp] theorem mem_tapeTypes (m : P→β→ℕ) (w : P→Fin k→β) :
    w ∈ tapeTypes m ↔ ∀ p, ExactType (m p) (w p) := by
  simp [tapeTypes,Fintype.mem_piFinset]

def tapeWeight (q : P→β→ℚ) (w : P→Fin k→β) : ℚ :=
  ∏ p, wordWeight (q p) (w p)

theorem tapeTypes_mass_product (q : P→β→ℚ) (m : P→β→ℕ) :
    (∑ w ∈ tapeTypes (k:=k) m, tapeWeight q w) =
      ∏ p, typeWeight (I:=Fin k) (q p) (m p) := by
  simpa only [tapeTypes,tapeWeight,typeWeight] using
    (Finset.prod_univ_sum (fun p => typeWords (I:=Fin k) (m p))
      (fun p w => wordWeight (q p) w)).symm

theorem tapeTypes_mass_bound (q : P→β→ℚ) (m : P→β→ℕ) (hk : 0<k)
    (hq : ∀ p, ∑ b,q p b=1) (hm : ∀ p, ∑ b,m p b=k)
    (hμ : ∀ p b, (m p b : ℚ)=k*q p b) :
    1 ≤ ((k:ℚ)+1)^(Fintype.card β * Fintype.card P) *
      (∑ w ∈ tapeTypes (k:=k) m, tapeWeight q w) := by
  have hPow : (∏ _ : P, ((k:ℚ)+1)^Fintype.card β) =
      ((k:ℚ)+1)^(Fintype.card β * Fintype.card P) := by simp [pow_mul]
  rw [tapeTypes_mass_product,← hPow,← prod_mul_distrib]
  conv_lhs => rw [← Finset.prod_const_one (s := (univ : Finset P))]
  apply Finset.prod_le_prod (fun _ _ => zero_le_one)
  intro p hp
  simpa only [Fintype.card_fin] using mean_type_inverse_polynomial (I:=Fin k) (q p)
    (by simpa only [Fintype.card_fin] using hk) (hq p)
    (by simpa only [Fintype.card_fin] using hm p)
    (by simpa only [Fintype.card_fin] using hμ p)

theorem tapeTypes_const_weight (q : P→β→ℚ) (m : P→β→ℕ) {w : P→Fin k→β}
    (hw : w ∈ tapeTypes m) : tapeWeight q w = ∏ p, ∏ b, q p b ^ m p b := by
  exact prod_congr rfl (fun p _ => wordWeight_of_exact ((mem_tapeTypes m w).mp hw p))

theorem tapeTypes_nonempty (m : P→β→ℕ) (h : ∀ p, ∑ b,m p b=k) :
    (tapeTypes (k:=k) m).Nonempty := by
  have hv (p : P) : ∃ w : Fin k → β, ExactType (m p) w :=
    exactType_nonempty _ (by simpa only [Fintype.card_fin] using h p)
  choose w hw using hv
  exact ⟨w,(mem_tapeTypes m w).mpr hw⟩

theorem tapeTypes_pin (m : P→β→ℕ) (h : ∀ p, ∑ b,m p b=k) (top : β)
    (S : P → Finset (Fin k)) (hS : ∀ p, (S p).card ≤ m p top) :
    ∃ w ∈ tapeTypes (k:=k) m, ∀ p i, i∈S p → w p i=top := by
  have hv (p : P) : ∃ w : Fin k → β, ExactType (m p) w ∧ ∀ i∈S p, w i=top :=
    exactType_pin (by simpa only [Fintype.card_fin] using h p) top (S p) (hS p)
  choose w hw hp using hv
  exact ⟨w,(mem_tapeTypes m w).mpr hw,hp⟩

theorem tapeTypes_permutable {m : P→β→ℕ} {u v : P→Fin k→β}
    (hu : u∈tapeTypes m) (hv : v∈tapeTypes m) :
    ∃ σ : P→Equiv.Perm (Fin k), ∀ p i, v p (σ p i)=u p i := by
  have h (p : P) := perm_of_same_type ((mem_tapeTypes m u).mp hu p) ((mem_tapeTypes m v).mp hv p)
  choose σ hσ using h
  exact ⟨σ,hσ⟩

#print axioms tapeTypes_mass_bound
#print axioms tapeTypes_pin
end
end OSP.Frankl
