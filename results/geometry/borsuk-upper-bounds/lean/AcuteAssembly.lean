import AcuteCover
open scoped BigOperators
namespace OSP.Borsuk

def ClosedAcute (m k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ cells : Fin j → Set (Fin m → ℝ),
    (∀ i, IsClosed (cells i)) ∧ (∀ x, ∃ i, x ∈ cells i) ∧
    ∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, 0 ≤ coordinatesDot x y

theorem closed_acute_from_labels {ι : Type*} [Fintype ι] {m k : ℕ}
    (hcard : Fintype.card ι ≤ k) (cells : ι → Set (Fin m → ℝ))
    (hc : ∀ i, IsClosed (cells i)) (hcover : ∀ x, ∃ i, x ∈ cells i)
    (hpair : ∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, 0 ≤ coordinatesDot x y) :
    ClosedAcute m k := by
  classical
  let q := Fintype.equivFin ι
  refine ⟨Fintype.card ι,hcard,fun i => cells (q.symm i),fun i => hc _,?_,fun i => hpair _⟩
  intro x
  obtain ⟨i,hi⟩ := hcover x
  exact ⟨q i, by simpa using hi⟩

theorem block_ge_seven {m : ℕ} (hm : 7 ≤ m) : ClosedAcute m (2*m+2^(m-1)) :=
  closed_acute_from_labels (acute_label_card_bound m (by omega)) acuteLabelSet acute_label_closed
    (acute_cover_ge_seven hm) (fun l _ hx _ hy => acute_label_acute l hx hy)

theorem closed_acute_product {d e a b : ℕ} (hA : ClosedAcute d a) (hB : ClosedAcute e b) :
    ClosedAcute (d+e) (a*b) := by
  obtain ⟨j,hj,A,hAc,hAp,hApair⟩ := hA
  obtain ⟨k,hk,B,hBc,hBp,hBpair⟩ := hB
  let f (x : Fin (d+e) → ℝ) (i : Fin d) := x (Fin.castAdd e i)
  let g (x : Fin (d+e) → ℝ) (i : Fin e) := x (Fin.natAdd d i)
  let C (i : Fin j × Fin k) := (f ⁻¹' A i.1) ∩ (g ⁻¹' B i.2)
  refine closed_acute_from_labels (ι := Fin j × Fin k) (by simpa using Nat.mul_le_mul hj hk)
    C ?_ ?_ ?_
  · intro i
    exact ((hAc i.1).preimage (continuous_pi (fun j => continuous_apply _))).inter
      ((hBc i.2).preimage (continuous_pi (fun j => continuous_apply _)))
  · intro x
    obtain ⟨i,hi⟩ := hAp (f x)
    obtain ⟨r,hr⟩ := hBp (g x)
    exact ⟨(i,r),hi,hr⟩
  · intro i x hx y hy
    have hx₁ : f x ∈ A i.1 := hx.1
    have hx₂ : g x ∈ B i.2 := hx.2
    have hy₁ : f y ∈ A i.1 := hy.1
    have hy₂ : g y ∈ B i.2 := hy.2
    have h₁ := hApair i.1 _ hx₁ _ hy₁
    have h₂ := hBpair i.2 _ hx₂ _ hy₂
    unfold coordinatesDot at *
    rw [Fin.sum_univ_add]
    exact add_nonneg h₁ h₂

theorem closed_acute_zero : ClosedAcute 0 1 := by
  refine ⟨1,le_rfl,fun _ => Set.univ,fun _ => isClosed_univ,fun x => ⟨0,Set.mem_univ x⟩,?_⟩
  intro i x hx y hy
  simp [coordinatesDot]

theorem closed_acute_ray : ClosedAcute 1 2 := by
  let cells (q : Bool) : Set (Fin 1 → ℝ) := if q then {x | 0 ≤ x 0} else {x | x 0 ≤ 0}
  refine closed_acute_from_labels (ι:=Bool) (by decide) cells ?_ ?_ ?_
  · intro j
    cases j
    · exact isClosed_le (continuous_apply _) continuous_const
    · exact isClosed_le continuous_const (continuous_apply _)
  · intro x
    by_cases hx : 0 ≤ x 0
    · exact ⟨true,hx⟩
    · exact ⟨false, by exact le_of_lt (lt_of_not_ge hx)⟩
  · intro i x hx y hy
    rw [coordinatesDot,Fin.sum_univ_one]
    cases i
    · exact mul_nonneg_of_nonpos_of_nonpos hx hy
    · exact mul_nonneg hx hy

#print axioms block_ge_seven
#print axioms closed_acute_product
#print axioms closed_acute_ray
end OSP.Borsuk
