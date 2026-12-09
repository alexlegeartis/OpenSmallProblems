import BorsukSevenThinLift
import BorsukSevenWidthSimplex
open scoped BigOperators
namespace OSP.Borsuk

theorem energy_strict_mix {I : Type*} [Fintype I] [Nonempty I] {m : ℕ}
    (lambda : I → ℝ) (x : I → Fin m → ℝ) {T : ℝ}
    (hpos : ∀ i,0≤lambda i) (hW : ∑ i,lambda i=1) (hT : ∀ i,energy (x i)<T) :
    energy (fun k=>∑ i,lambda i*x i k)<T := by
  classical
  have hv : ∑ i,lambda i*energy (x i)<∑ i,lambda i*T := by
    obtain ⟨i,hi⟩ : ∃ i,0<lambda i := by
      by_contra! h
      have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ)=>h i)
      linarith only [hz,hW]
    exact Finset.sum_lt_sum
      (fun j _=>mul_le_mul_of_nonneg_left (hT j).le (hpos j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hT i) hi⟩
  rw [←Finset.sum_mul,hW,one_mul] at hv
  apply lt_of_le_of_lt _ hv
  unfold energy
  rw [show (∑ i,lambda i*(∑ k,(x i k)^2))=∑ k,∑ i,lambda i*(x i k)^2 by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]]
  exact Finset.sum_le_sum fun k _=>BorsukSevenWidthSimplex.square_jensen lambda (fun i=>x i k) hpos hW

/-- A profile which is a convex combination of certified profiles is
certified as well. The actual contact vectors, not an abstract inequality
on independent slacks, supply the norm in this argument. -/
theorem contact_convex_certificate {I : Type*} [Fintype I] [Nonempty I] {n m : ℕ}
    (p : Fin n → Fin m → ℝ) (lambda : I → ℝ) (x : I → Fin m → ℝ) (b : I → Fin n → ℝ)
    {y : Fin m → ℝ} {c : Fin n → ℝ} {T : ℝ}
    (hb : ∀ i,x i=fun k=>∑ j,b i j*p j k) (hc : y=fun k=>∑ j,c j*p j k)
    (hlambda : ∀ i,0≤lambda i) (hW : ∑ i,lambda i=1)
    (hd : ∀ j, coordinatesDot y (p j)=∑ i,lambda i*coordinatesDot (x i) (p j))
    (hT : ∀ i,energy (x i)<T) :
    energy y<T := by
  let z : Fin m → ℝ := fun k=>∑ i,lambda i*x i k
  let a : Fin n → ℝ := fun j=>∑ i,lambda i*b i j
  have hz : z=fun k=>∑ j,a j*p j k := by
    funext k
    simp only [a,z,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>by
      rw [hb]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _=>by ring
  have hzDot (j : Fin n) : coordinatesDot z (p j)=∑ i,lambda i*coordinatesDot (x i) (p j) := by
    simp only [z,coordinatesDot,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun k _=>by ring
  have he : y=z := contact_dot_unique p hc hz (fun j=>(hd j).trans (hzDot j).symm)
  rw [he]
  exact energy_strict_mix lambda x hlambda hW hT

#print axioms energy_strict_mix
#print axioms contact_convex_certificate
end OSP.Borsuk
