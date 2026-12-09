import BorsukGramContactSecond
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

/-- Every weighted-zero dot profile is realized in the centered contact span.
Invertibility of I+D follows from the already checked norm contraction. -/
theorem gram_contact_lift {n m : ℕ} {r τ : ℝ} {D : Fin n → Fin n → ℝ}
    (p : Fin n → Fin m → ℝ) (w b : Fin n → ℝ)
    (hw : ∀ i,∑ j,D i j*w j=1-2*r^2-w i)
    (hsym : ∀ i j,D i j=D j i)
    (hD : ∀ x,‖contactLinear D x‖≤τ*‖x‖) (hτ : τ<1) (hl : 0<1-2*r^2)
    (hg : ∀ i j,2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hb : ∑ i,w i*b i=0) :
    ∃ a : Fin n → ℝ, (∑ i,a i)=0 ∧
       ∀ i,coordinatesDot (fun k => ∑ j,a j*p j k) (p i)=b i := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let F : E →ₗ[ℝ] E := LinearMap.id+contactLinear D
  have hinj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change x+contactLinear D x=0 at hx
    have hxd : contactLinear D x = -x := eq_neg_of_add_eq_zero_right hx
    have ht := hD x
    rw [hxd,norm_neg] at ht
    apply norm_eq_zero.mp
    by_contra hz
    have hp : 0<‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hz)
    have hc := mul_lt_mul_of_pos_right hτ hp
    linarith only [ht,hc]
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hinj (WithLp.toLp 2 (fun i=>2*b i))
  let a : Fin n → ℝ := x.ofLp
  have hsys (i : Fin n) : a i+(∑ j,D i j*a j)=2*b i := by
    have h := congrArg (fun y : E => y.ofLp i) hx
    change a i+(contactLinear D x).ofLp i=2*b i at h
    rw [contactLinear_apply] at h
    exact h
  have ha : ∑ i,a i=0 := by
    have hsum : ∑ i,w i*(a i+∑ j,D i j*a j)=0 := by
      simp_rw [hsys]
      have eq : (∑ i,w i*(2*b i))=2*(∑ i,w i*b i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _=>by ring
      rw [eq,hb,mul_zero]
    have hswap : (∑ i,w i*(∑ j,D i j*a j))=∑ j,a j*(∑ i,D j i*w i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun i _=>by rw [hsym i j]; ring
    simp only [mul_add,Finset.sum_add_distrib] at hsum
    rw [hswap] at hsum
    simp_rw [hw] at hsum
    have hfact : (∑ i,w i*a i)+(∑ i,a i*(1-2*r^2-w i)) =
        (1-2*r^2)*(∑ i,a i) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    rw [hfact] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hl.ne'
  refine ⟨a,ha,?_⟩
  intro i
  have hs : 2*coordinatesDot (fun k=>∑ j,a j*p j k) (p i)=
      ∑ j,a j*(2*coordinatesDot (p j) (p i)) := by
    rw [show coordinatesDot (fun k=>∑ j,a j*p j k) (p i)=
      coordinatesDot (p i) (fun k=>∑ j,a j*p j k) by simp only [coordinatesDot,mul_comm],
      general_gram_dot_combination,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by
      rw [show coordinatesDot (p i) (p j)=coordinatesDot (p j) (p i) by simp only [coordinatesDot,mul_comm]]
      ring
  have hsum : ∑ j,a j*(if j=i then (1:ℝ) else 0)=a i := by simp
  have hh : ∑ j,a j*D j i=∑ j,D i j*a j :=
    Finset.sum_congr rfl fun j _=>by rw [hsym j i,mul_comm]
  simp_rw [hg,mul_add,Finset.sum_add_distrib] at hs
  rw [←Finset.sum_mul,ha,zero_mul,hsum,zero_add,hh,hsys] at hs
  linarith only [hs]

#print axioms gram_contact_lift
end OSP.Borsuk

open scoped BigOperators
namespace OSP.Borsuk

theorem contact_dot_unique {n m : ℕ} (p : Fin n → Fin m → ℝ)
    {x y : Fin m → ℝ} {a b : Fin n → ℝ}
    (hx : x=fun k=>∑ i,a i*p i k) (hy : y=fun k=>∑ i,b i*p i k)
    (hd : ∀ i,coordinatesDot x (p i)=coordinatesDot y (p i)) : x=y := by
  have hz : (fun k=>x k-y k) = fun k=>∑ i,(a i-b i)*p i k := by
    funext k
    rw [hx,hy]
    simp only [sub_mul,Finset.sum_sub_distrib]
  have hzDot (i : Fin n) : coordinatesDot (fun k=>x k-y k) (p i)=0 := by
    simpa only [coordinatesDot,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr (hd i)
  have hzDot' (i : Fin n) : coordinatesDot (p i) (fun k=>x k-y k)=0 := by
    rw [show coordinatesDot (p i) (fun k=>x k-y k)=coordinatesDot (fun k=>x k-y k) (p i)
      by simp only [coordinatesDot,mul_comm]]
    exact hzDot i
  have hE : (∑ k,(x k-y k)^2)=0 := by
    change energy (fun k=>x k-y k)=0
    rw [show energy (fun k=>x k-y k)=coordinatesDot (fun k=>x k-y k) (fun k=>x k-y k)
      by simp only [energy,coordinatesDot,pow_two]]
    conv_lhs => rhs; rw [hz]
    rw [general_gram_dot_combination]
    simp only [hzDot,hzDot',mul_zero,Finset.sum_const_zero]
  funext k
  have hk := Finset.single_le_sum (f:=fun i=>(x i-y i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ k)
  rw [hE] at hk
  nlinarith only [hk,sq_nonneg (x k-y k)]

#print axioms contact_dot_unique
end OSP.Borsuk
