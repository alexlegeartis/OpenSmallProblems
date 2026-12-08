import CSSCounterSplit
namespace OSP.CSS
open scoped BigOperators
open Finset

lemma ai_coeff_unique {ι : Type*} [Fintype ι] (p : ι→E12) (hp : AffineIndependent ℝ p)
    (a b : ι→ℝ) (hs : (∑ i,a i)=(∑ i,b i))
    (h : (∑ i,a i • p i)=(∑ i,b i • p i)) : a=b := by
  let v (i : ι) := a i-b i
  have S : (∑ i,v i)=0 := by simp [v,Finset.sum_sub_distrib,hs]
  have Z : (∑ i,v i • p i)=0 := by simp [v,sub_smul,Finset.sum_sub_distrib,h]
  have H := (affineIndependent_iff_of_fintype ℝ p).mp hp v S
  rw [Finset.weightedVSub_eq_linear_combination _ S] at H
  funext i
  exact sub_eq_zero.mp (H Z i)

lemma ai_vertices_extreme {ι : Type*} [Fintype ι] (p : ι→E12) (hp : AffineIndependent ℝ p)
    (i : ι) : p i∈(convexHull ℝ (Set.range p)).extremePoints ℝ := by
  classical
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ (Set.mem_range_self i),?_⟩
  intro x hx y hy h
  obtain ⟨a,b,ha,hb,hab,hv⟩ := h
  obtain ⟨u,hu,us,uv⟩ := convexHull_range_coeffs p x hx
  obtain ⟨w,hw,ws,wv⟩ := convexHull_range_coeffs p y hy
  let s (j : ι) := a*u j+b*w j
  let e (j : ι) : ℝ := if j=i then 1 else 0
  have es : (∑ j,e j)=1 := by simp [e]
  have ev : (∑ j,e j • p j)=p i := by simp [e,ite_smul]
  have S : (∑ j,s j)=1 := by
    simp only [s,Finset.sum_add_distrib,←Finset.mul_sum,us,ws,mul_one,hab]
  have E : (∑ j,s j • p j)=p i := by
    simp only [s,add_smul,←smul_smul,Finset.sum_add_distrib,←Finset.smul_sum,uv,wv,hv]
  have eq : s=e := ai_coeff_unique p hp s e (S.trans es.symm) (E.trans ev.symm)
  have hu0 (j : ι) (hj : j≠i) : u j=0 := by
    have H := congrFun eq j
    simp only [s,e,if_neg hj] at H
    have T : 0≤b*w j := mul_nonneg hb.le (hw j)
    have U : 0≤a*u j := mul_nonneg ha.le (hu j)
    have Z : a*u j=0 := by linarith
    exact (mul_eq_zero.mp Z).resolve_left ha.ne'
  have hi : u i=1 := by
    have U : (∑ j,u j)=u i := sum_eq_single i (fun j _ h=>hu0 j h) (by simp)
    linarith
  have ue : u=e := by
    funext j
    by_cases h:j=i
    · subst j; simp [e,hi]
    · simp [e,h,hu0 j h]
  rw [ue,ev] at uv
  exact uv.symm

noncomputable def baryCenter {ι : Type*} [Fintype ι] (p : ι→E12) : E12 :=
  ∑ i, (1/(Fintype.card ι:ℝ)) • p i

lemma baryCenter_has_open_witness {ι : Type*} [Fintype ι] [Nontrivial ι]
    (p : ι→E12) (hp : AffineIndependent ℝ p) :
      ∃ x∈convexHull ℝ (Set.range p), ∃ y∈convexHull ℝ (Set.range p),
        x≠baryCenter p ∧ baryCenter p∈openSegment ℝ x y := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let a : ℝ := 1/(Fintype.card ι:ℝ)
  have hc : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha : 0<a := div_pos zero_lt_one hc
  let d (k : ι) : ℝ := (if k=i then a/2 else 0)-(if k=j then a/2 else 0)
  let u (k : ι) : ℝ := a+d k
  let v (k : ι) : ℝ := a-d k
  let X := ∑ k,u k • p k
  let Y := ∑ k,v k • p k
  have D : (∑ k,d k)=0 := by simp [d,Finset.sum_sub_distrib]
  have C : (∑ _ : ι,a)=1 := by
    simp only [Finset.sum_const,card_univ,nsmul_eq_mul]
    exact mul_one_div_cancel hc.ne'
  have U : (∑ k,u k)=1 := by simp [u,Finset.sum_add_distrib,C,D]
  have V : (∑ k,v k)=1 := by simp [v,Finset.sum_sub_distrib,C,D]
  have up (k : ι) : 0≤u k := by
    unfold u d
    split_ifs <;> linarith
  have vp (k : ι) : 0≤v k := by
    unfold v d
    split_ifs <;> linarith
  have nec : X≠baryCenter p := by
    intro he
    have F := ai_coeff_unique p hp u (fun _=>a) (U.trans C.symm) he
    have H := congrFun F i
    simp [u,d,hij] at H
    linarith
  refine ⟨X,mem_convexHull_of_exists_fintype u p up U Set.mem_range_self rfl,
    Y,mem_convexHull_of_exists_fintype v p vp V Set.mem_range_self rfl,nec,?_⟩
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  unfold X Y baryCenter
  rw [Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul,smul_smul,←add_smul]
  congr 1
  unfold u v
  change (1:ℝ)/2*(a+d k)+1/2*(a-d k)=a
  ring

lemma baryCenter_witness {ι : Type*} [Fintype ι] [Nontrivial ι]
    (p : ι→E12) (hp : AffineIndependent ℝ p) (h : baryCenter p∈ecsLattice) :
    hasLatticeNonvertexWitness (convexHull ℝ (Set.range p)) := by
  obtain ⟨x,hx,y,hy,hne,hs⟩ := baryCenter_has_open_witness p hp
  exact ⟨_,h,x,hx,y,hy,hne,hs⟩

#print axioms baryCenter_witness
end OSP.CSS
