import HoangMain
namespace OSP.Hoang
open scoped Classical
noncomputable section

/-- Literal older partner n-j+1 in the upper degree sum. -/
def StrongOlder (n t : ℕ) (d : ℕ→ℕ) : Prop :=
  ∀ i, Failure n t d i → ∀ j, i  <  j → j  ≤  middle n → n  ≤  d j+d (n-j+1)

theorem hoang_older_hamiltonicity (hHR : HoangRobinInput) (hD : HoangDegreeInput)
    (hB : BauerDegreeInput) (n t : ℕ) (A : Fin n→Fin n→Prop)
    (hn : 3  ≤  n) (hts : t=2 ∨ t=3) (hpar : t=3 ∨ Odd n)
    (hsym : Symmetric A) (hirr : Irreflexive A) (ht : Tough t A)
    (e : Fin n≃Fin n) (hs : Sorted n (ranked (degree A) e))
    (hstrong : StrongOlder n t (ranked (degree A) e)) : Hamiltonian A := by
  by_contra! hNo
  have hM := min_degree hsym hirr ht (noncomplete_of_nonham hn hNo)
  apply hNo
  apply hoang_strengthened_hamiltonicity hHR hD hB n t A hn hts hpar hsym hirr ht e hs
  intro i hi j hij hj
  have hp := middle_bounds hn
  have H := hi.2.2.1
  have h₁ := hi.1
  have h₂ := hi.2.1
  rw [ranked_eq _ _ _ ⟨h₁,by omega⟩] at H
  have hl := hM (e (ix i ⟨h₁,by omega⟩))
  have hu := hs (n-j+1) (n-j+t) (by omega) (by omega) (by omega)
  exact (hstrong i hi j hij hj).trans (Nat.add_le_add_left hu _)

#print axioms hoang_older_hamiltonicity
end
end OSP.Hoang
