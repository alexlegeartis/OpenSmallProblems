import CSSCyclicPair
namespace OSP.CSS
open scoped BigOperators
open Finset

noncomputable def weightedFract {ι : Type*} [Fintype ι] (A : ι→ℕ) (a c : ι→ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Int.fract (a j+(A j:ℝ)*t)

theorem weighted_cyclic_bound_normalized {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι→ℕ) (a c : ι→ℝ) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i)
    (ha : ∀ i,0≤a i) (ha' : ∀ i,a i<1) :
    ∃ t : ℝ, weightedFract A a c t ≤
      ((∑ i,c i) - (∑ i,(A i:ℝ)*c i^2)/(∑ i,(A i:ℝ)*c i))/2 := by
  classical
  let X (i j : ι) := ∑ k∈range (A i), Int.fract (a j+(A j:ℝ)*jump (a i) (A i) k)
  let D := ∑ i,(A i:ℝ)*c i
  let C := ∑ i,c i
  let E := ∑ i,(A i:ℝ)*c i^2
  let P := ∑ i,∑ j,c i*c j*X i j
  have hD : 0<D := Finset.sum_pos (fun i _=>mul_pos (by exact_mod_cast hA i) (hc i)) univ_nonempty
  have rex (i j : ι) : X i j+X j i≤((A i:ℝ)+A j)/2-(if i=j then (A i:ℝ) else 0) := by
    by_cases h : i=j
    · subst j
      simp [X,fract_at_own_jump _ (hA i)]
    · simpa [X,h] using cross_fract_sum_normalized (a i) (a j) (A i) (A j)
        (ha i) (ha' i) (ha j) (ha' j) (hA i) (hA j)
  have nt : (∑ i,∑ j,c i*c j*X j i)=P := by
    rw [Finset.sum_comm]
    unfold P
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (c j) (c i)]
  have zdiag (i : ι) :
      (∑ j,c i*c j*(if i=j then (A i:ℝ) else 0))=(A i:ℝ)*c i^2 := by
    by_cases h : i∈(univ:Finset ι)
    · calc
        _ = ∑ j,if j=i then (A i:ℝ)*c i^2 else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases H:j=i
          · subst j; simp; ring
          · simp [H,Ne.symm H]
        _ = _ := by simp
    · exact False.elim (h (mem_univ _))
  have Pbound : 2*P≤D*C-E := by
    have R := Finset.sum_le_sum (s:=univ) fun i _ =>
      Finset.sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (rex i j) (mul_nonneg (hc i).le (hc j).le)
    have L : (∑ i,∑ j,c i*c j*(X i j+X j i))=2*P := by
      simp only [mul_add,Finset.sum_add_distrib,nt]
      change P+P=2*P
      ring
    have H (i : ι) :
        (∑ j,c i*c j*(((A i:ℝ)+A j)/2-(if i=j then (A i:ℝ) else 0))) =
          ((A i:ℝ)*c i*C+c i*D)/2-(A i:ℝ)*c i^2 := by
      simp only [mul_sub,Finset.sum_sub_distrib,zdiag]
      congr 1
      simp_rw [show ∀ j,c i*c j*(((A i:ℝ)+A j)/2) =
        (((A i:ℝ)*c i)*c j+c i*((A j:ℝ)*c j))/2 from fun j=>by ring]
      rw [← Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    have H' :
        (∑ i,(((A i:ℝ)*c i*C+c i*D)/2-(A i:ℝ)*c i^2))=D*C-E := by
      rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
      change (D*C+C*D)/2-E=D*C-E
      ring
    simpa only [L,H,H'] using R
  have Pexp : P=∑ i,∑ k∈range (A i),c i*weightedFract A a c (jump (a i) (A i) k) := by
    unfold P weightedFract X
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let m := (C-E/D)/2
  by_contra! H
  have hex : ∃ i : ι, i∈(univ:Finset ι) :=
    ⟨Classical.choice inferInstance,mem_univ _⟩
  have strict (i : ι) :
      (∑ k∈range (A i),c i*m) <
        ∑ k∈range (A i),c i*weightedFract A a c (jump (a i) (A i) k) := by
    apply sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (hA i)⟩
    intro k _
    exact mul_lt_mul_of_pos_left (H _) (hc i)
  have Hm : D*m<P := by
    rw [Pexp]
    have B := sum_lt_sum_of_nonempty univ_nonempty (fun i (_ : i∈(univ:Finset ι))=>strict i)
    simp only [sum_const,card_range,nsmul_eq_mul] at B
    simpa [D,Finset.sum_mul,mul_assoc] using B
  have HE : 2*(D*m)=D*C-E := by
    dsimp [m]
    field_simp
  linarith

theorem weighted_cyclic_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι→ℕ) (a c : ι→ℝ) (hA : ∀ i,0<A i) (hc : ∀ i,0<c i) :
    ∃ t : ℝ, weightedFract A a c t ≤
      ((∑ i,c i) - (∑ i,(A i:ℝ)*c i^2)/(∑ i,(A i:ℝ)*c i))/2 := by
  obtain ⟨t,ht⟩ := weighted_cyclic_bound_normalized A (Int.fract ∘ a) c hA hc
    (fun i=>Int.fract_nonneg (a i)) (fun i=>Int.fract_lt_one (a i))
  refine ⟨t,?_⟩
  have F (x y : ℝ) : Int.fract (Int.fract x+y)=Int.fract (x+y) := by
    have E : Int.fract x+y=(x+y)+((-⌊x⌋:ℤ):ℝ) := by unfold Int.fract; push_cast; ring
    rw [E,Int.fract_add_intCast]
  simpa only [weightedFract,Function.comp_apply,F] using ht

#print axioms weighted_cyclic_bound
end OSP.CSS
