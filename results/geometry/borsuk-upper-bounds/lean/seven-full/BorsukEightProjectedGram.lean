import BorsukEightGramNorm
open scoped BigOperators
namespace OSP.Borsuk
theorem general_gram_dot_combination {n m : ℕ} {p : Fin n → Fin m → ℝ} {a : Fin n → ℝ} {z : Fin m → ℝ} :
    coordinatesDot z (fun k=>∑ i,a i*p i k)=∑ i,a i*coordinatesDot z (p i) := by
  unfold coordinatesDot
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem general_gram_coercive {n m : ℕ} {r U : ℝ} {D : Fin n → Fin n → ℝ} {p : Fin n → Fin m → ℝ} {a : Fin n → ℝ}
    (hD : ∀ j k,0≤D j k) (hsym : ∀ j k,D j k=D k j)
    (hg : ∀ i j, 2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hDq : |∑ i,∑ j,D i j*(a i*a j)|≤U*energy a) (hzero : ∑ i,a i=0) :
    (1-U)*energy a≤2*energy (fun k=>∑ i,a i*p i k) := by
  classical
  let z : Fin m → ℝ := fun k=>∑ i,a i*p i k
  have hE : 2*energy z=∑ i,∑ j,(a i*a j)*(2*coordinatesDot (p i) (p j)) := by
    have hEz : energy z=coordinatesDot z z := by simp [energy,coordinatesDot,pow_two]
    rw [hEz]
    rw [show coordinatesDot z z = ∑ i,a i*coordinatesDot z (p i) from general_gram_dot_combination]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hZ : coordinatesDot z (p i)=∑ j,a j*coordinatesDot (p i) (p j) := by
      rw [show coordinatesDot z (p i)=coordinatesDot (p i) z by simp only [coordinatesDot,mul_comm]]
      exact general_gram_dot_combination
    rw [hZ,← mul_assoc,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hS : ∑ i,∑ j,(a i*a j)*(2*r^2-1)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show (∑ j,a i*a j*(2*r^2-1))=(a i*(2*r^2-1))*(∑ j,a j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _=>by ring]
    rw [hzero,mul_zero]
  have hI : ∑ i,∑ j,(a i*a j)*(if i=j then 1 else 0)=energy a := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hF : 2*energy z=energy a+(∑ j,∑ k,D j k*(a j*a k)) := by
    simp_rw [hg,mul_add,Finset.sum_add_distrib] at hE
    rw [hS,hI,zero_add] at hE
    have hh : (∑ i,∑ j,(a i*a j)*D i j)=∑ i,∑ j,D i j*(a i*a j) := by simp only [mul_comm]
    rwa [hh] at hE
  exact (show (1-U)*energy a≤2*energy z by linarith only [hF,(neg_le_of_abs_le hDq)])

theorem general_gram_projected_width {n m : ℕ} {r U : ℝ} {D : Fin n → Fin n → ℝ} {p : Fin n → Fin m → ℝ}
    {a : Fin n → ℝ} (hD : ∀ j k,0≤D j k) (hsym : ∀ j k,D j k=D k j)
    (hg : ∀ i j, 2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hDq : |∑ i,∑ j,D i j*(a i*a j)|≤U*energy a) (hzero : ∑ i,a i=0) (hU : U<1) (bbar : ℝ) :
    let z : Fin m → ℝ := fun k=>∑ i,a i*p i k
    let b : Fin n → ℝ := fun i=>coordinatesDot z (p i)
    (1-U)*energy z ≤ 2*energy (fun i=>b i-bbar) := by
  intro z b
  have ha : (1-U)*energy a≤2*energy z := general_gram_coercive hD hsym hg hDq hzero
  have hEz : energy z=coordinatesDot z z := by simp [energy,coordinatesDot,pow_two]
  have hD' : energy z=(∑ i,a i*b i) := hEz.trans general_gram_dot_combination
  have hp : energy z=(∑ i,a i*(b i-bbar)) := by
    rw [hD']
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hzero,zero_mul,sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i=>b i-bbar)
  change (∑ i,a i*(b i-bbar))^2≤energy a*energy (fun i=>b i-bbar) at hcs
  rw [← hp] at hcs
  have hb : 0≤energy (fun i=>b i-bbar) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0≤energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzz : energy z=0
  · rw [hzz,mul_zero]; linarith only [hb]
  · have hn : 0<energy z := lt_of_le_of_ne hz (Ne.symm hzz)
    have hc := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hU.le)
    have hh := mul_le_mul_of_nonneg_right ha hb
    have hm : (((1-U)*energy z)*energy z)≤ (2*energy (fun i=>b i-bbar))*energy z := by
      calc
        _ = (1-U)*(energy z)^2 := by ring
        _ ≤ (1-U)*(energy a*energy (fun i=>b i-bbar)) := hc
        _ = ((1-U)*energy a)*energy (fun i=>b i-bbar) := by ring
        _ ≤ (2*energy z)*energy (fun i=>b i-bbar) := hh
        _ = _ := by ring
    exact le_of_mul_le_mul_right hm hn


#print axioms general_gram_projected_width

theorem projected_width_two_rows {n m : ℕ} {r U : ℝ} {D : Fin n → Fin n → ℝ}
    {p : Fin n → Fin m → ℝ} {a w ratios : Fin n → ℝ}
    (hw : ∀ i, 0<w i) (hD : ∀ i j,0≤D i j) (hsym : ∀ i j,D i j=D j i)
    (hdiag : ∀ i,D i i=0) (hU0 : 0≤U) (hU1 : U<1)
    (hrat : ∀ i,0≤ratios i) (hrow : ∀ i,∑ j,D i j*w j=ratios i*w i)
    (hprod : ∀ i j,i≠j → ratios i*ratios j≤U)
    (hg : ∀ i j,2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hz : ∑ i,a i=0) (bbar : ℝ) :
    let z : Fin m → ℝ := fun k => ∑ i,a i*p i k
    (1-Real.sqrt U)*energy z≤2*energy (fun i => coordinatesDot z (p i)-bbar) := by
  have hcoeff : Real.sqrt U<1 := by
    have hh : (Real.sqrt U)^2=U := Real.sq_sqrt hU0
    by_contra! hc
    nlinarith only [hh,hU1,mul_nonneg (sub_nonneg.mpr hc) (show 0≤Real.sqrt U+1 by positivity)]
  have hq := squared_weighted_gram_abs (x:=a) hw hD hsym hdiag hU0 hrat hrow hprod
  exact general_gram_projected_width hD hsym hg hq hz hcoeff bbar

#print axioms projected_width_two_rows
end OSP.Borsuk
