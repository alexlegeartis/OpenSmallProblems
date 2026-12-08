import GreenAlgebraCover
namespace OSP.Green69
noncomputable section
open MvPolynomial Finset

theorem degree_one_affine_locus : LinearAffineLocus := by
  classical
  intro F hdeg
  let e (i : Fin 2) : (Fin 2 →₀ ℕ) := Finsupp.single i 1
  let a := F.coeff (e 0)
  let b := F.coeff (e 1)
  let c := F.coeff 0
  have he0 : e 0≠0 := by
    intro h
    have H := congrArg (fun s : Fin 2→₀ℕ => s 0) h
    simp [e] at H
  have he1 : e 1≠0 := by
    intro h
    have H := congrArg (fun s : Fin 2→₀ℕ => s 1) h
    simp [e] at H
  have he01 : e 0≠e 1 := by
    intro h
    have H := congrArg (fun s : Fin 2→₀ℕ => s 0) h
    simp [e, Finsupp.single_apply] at H
  have hz (s : Fin 2→₀ℕ) (h0 : s≠0) (h1 : s≠e 0) (h2 : s≠e 1) :
      F.coeff s=0 := by
    by_contra! h
    have hs : s∈F.support := mem_support_iff.mpr h
    have H := le_totalDegree hs
    rw [hdeg, Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at H
    rcases (show (s 0=0 ∧ s 1=0) ∨ (s 0=1∧s 1=0) ∨ (s 0=0∧s 1=1) by omega)
      with hZ|hS|hS
    · apply h0
      ext i
      fin_cases i
      · exact hZ.1
      · exact hZ.2
    · apply h1
      ext i
      fin_cases i
      · simpa [e] using hS.1
      · simpa [e,Finsupp.single_apply] using hS.2
    · apply h2
      ext i
      fin_cases i
      · simpa [e,Finsupp.single_apply] using hS.1
      · simpa [e] using hS.2
  have he : ∀ i : Fin 2, Finsupp.single i (1:ℕ)=e i := fun _ => rfl
  have hrep : F = C c + C a * X 0 + C b * X 1 := by
    ext s
    by_cases h0 : s=0
    · subst s
      simp [coeff_add,coeff_C,coeff_C_mul,coeff_X,he,he0,he1,c]
    by_cases h1 : s=e 0
    · subst s
      simp [coeff_add,coeff_C,coeff_C_mul,coeff_X,he,he0.symm,he01.symm,a]
    by_cases h2 : s=e 1
    · subst s
      simp [coeff_add,coeff_C,coeff_C_mul,coeff_X,he,he1.symm,he01,b]
    simp [coeff_add,coeff_C,coeff_C_mul,coeff_X,he,Ne.symm h0,Ne.symm h1,Ne.symm h2,hz s h0 h1 h2]
  refine ⟨a,b,-c,?_,?_⟩
  · by_contra! H
    have he : F=C c := by simpa [H.1,H.2] using hrep
    have h := congrArg MvPolynomial.totalDegree he
    rw [hdeg,totalDegree_C] at h
    omega
  · intro p hp
    unfold onCubic at hp
    rw [hrep] at hp
    simp [show (1:Fin 2)≠0 by decide] at hp
    linarith

theorem green69_to_bigline_verified (hT : TuranNonedges)
    (h2 : IrreducibleGraphArcs 2) (h3 : IrreducibleGraphArcs 3) (h69 : Green69) :
    BigLineBigClique := green69_to_bigline hT degree_one_affine_locus h2 h3 h69

#print axioms degree_one_affine_locus
#print axioms green69_to_bigline_verified
end
end OSP.Green69
