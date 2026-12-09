import BorsukSevenContactGram
open scoped BigOperators
namespace OSP.Borsuk
theorem euclidean_contact_jung {n m : ℕ} {r : ℝ} {p : Fin m → Fin n → ℝ} {w : Fin m → ℝ}
    (hw : ∀ i,0≤w i) (hW : (∑ i,w i)=1) (hcent : ∀ k,(∑ i,w i*p i k)=0)
    (hpos : ∀ i, energy (p i)=r^2) (hD : ∀ i j,sqDistance (p i) (p j) ≤ 1) :
    2*r^2 ≤ 1-(∑ i,(w i)^2) := by
  have hdot (i : Fin m) : (∑ j,w j*coordinatesDot (p i) (p j))=0 := by
    unfold coordinatesDot
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hd (k : Fin n) : (∑ j,w j*(p i k*p j k))=0 := by
      calc
        _ = ∑ j,p i k*(w j*p j k) := Finset.sum_congr rfl fun _ _=>by ring
        _ = _ := by rw [← Finset.mul_sum,hcent,mul_zero]
    simp only [hd,Finset.sum_const_zero]
  have hsum (i : Fin m) : (∑ j,w j*sqDistance (p i) (p j))=2*r^2 := by
    simp only [sqDistance_split,hpos,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← mul_assoc,← Finset.sum_mul,hdot,hW,one_mul]
    have hG : (∑ x, w x * 2 * coordinatesDot (p i) (p x)) = 2*(∑ x,w x*coordinatesDot (p i) (p x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hG,hdot i]
    ring
  have hup (i : Fin m) : (∑ j,w j*sqDistance (p i) (p j))≤1-w i := by
    have hh : (∑ j∈Finset.univ.erase i,w j*sqDistance (p i) (p j))≤∑ j∈Finset.univ.erase i,w j := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hD i j) (hw j)
    have hS := Finset.sum_erase_add Finset.univ (fun j=>w j*sqDistance (p i) (p j)) (Finset.mem_univ i)
    have hS' := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    have hself : sqDistance (p i) (p i)=0 := by simp [sqDistance]
    rw [hself,mul_zero,add_zero] at hS
    linarith only [hh,hS,hS',hW]
  have hmain := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ =>
    mul_le_mul_of_nonneg_left (hup i) (hw i))
  simp only [hsum,mul_sub,mul_one,← pow_two,Finset.sum_sub_distrib,← Finset.sum_mul,hW,one_mul] at hmain
  exact hmain

#print axioms euclidean_contact_jung
end OSP.Borsuk
