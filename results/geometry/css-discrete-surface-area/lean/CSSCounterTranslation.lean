import CSSCounterRefute
namespace OSP.CSS
open scoped BigOperators Pointwise
open Finset

lemma add_baryCenter {ι : Type*} [Fintype ι] [Nonempty ι] (t : E12) (p : ι→E12) :
    baryCenter (fun i=>t+p i) = t+baryCenter p := by
  have h : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [baryCenter,smul_add,Finset.sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul]
  ext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,Pi.natCast_apply]
  have H : (Fintype.card ι:ℝ)*(1/(Fintype.card ι:ℝ)*t j)=t j := by field_simp
  rw [H]

theorem StdAffineBuilt.translate {S : Set E12} (h : StdAffineBuilt S) (z : E12) (hz : z∈ecsLattice) :
    StdAffineBuilt (z+ᵥ S) := by
  induction h with
  | leaf n hn p hp hc =>
    have H : Set.range (fun i=>z+p i)=z+ᵥ Set.range p := by
      ext u
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p i,Set.mem_range_self i,rfl⟩
      · rintro ⟨v,⟨i,rfl⟩,rfl⟩
        exact Set.mem_range_self i
    rw [←convexHull_vadd,←H]
    apply StdAffineBuilt.leaf n hn
    · exact (affineIndependent_vadd ℝ).mpr hp
    · rw [add_baryCenter]
      exact ecsLattice.add_mem hz hc
  | join Q R U V t hd hQ hR bQ bR hq hr =>
    have H : z+ᵥ (Q∪R)=(z+ᵥ Q)∪(z+ᵥ R) := by
      change (fun v:E12=>z+v) '' (Q∪R) = _
      rw [Set.image_union]
      rfl
    rw [←convexHull_vadd,H]
    apply StdAffineBuilt.join _ _ U V (z+t) hd _ _ hq hr
    · rintro _ ⟨x,hx,rfl⟩
      change z+x-(z+t)∈U
      convert hQ x hx using 1 <;> abel
    · rintro _ ⟨x,hx,rfl⟩
      change z+x-(z+t)∈V
      convert hR x hx using 1 <;> abel

theorem standard_terminal_placement_built (n : ℕ) (hn : 0<n) (e : Fin n→E12) (t : E12)
    (ht : t∈ecsLattice) (he : LinearIndependent ℝ e) :
    StdAffineBuilt (convexHull ℝ (Set.range (Fin.cons (t-∑ j,e j) (fun j=>t+e j)))) := by
  let p : Fin (n+1)→E12 := Fin.cons (t-∑ j,e j) (fun j=>t+e j)
  have F (w : Fin (n+1)→ℝ) : (∑ i,w i • p i) =
      (∑ i,w i) • t + ∑ j,(w j.succ-w 0) • e j := by
    rw [Fin.sum_univ_succ w]
    rw [Fin.sum_univ_succ (fun i=>w i • p i)]
    simp only [p,Fin.cons_zero,Fin.cons_succ,smul_sub,smul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,sub_smul,←Finset.sum_smul,Finset.smul_sum]
    rw [add_smul]
    abel
  apply StdAffineBuilt.leaf n hn p
  · apply (affineIndependent_iff_of_fintype ℝ p).mpr
    intro w hs hz
    rw [Finset.weightedVSub_eq_linear_combination _ hs,F,hs,zero_smul,zero_add] at hz
    have E : ∀ j : Fin n,w j.succ-w 0=0 :=
      Fintype.linearIndependent_iff.mp he _ hz
    have EF : ∀ i,w i=w 0 := Fin.cases rfl (fun j=>sub_eq_zero.mp (E j))
    simp_rw [EF,Finset.sum_const,card_univ,nsmul_eq_mul] at hs
    have hN : (Fintype.card (Fin (n+1)):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have z0 : w 0=0 := (mul_eq_zero.mp hs).resolve_left hN
    exact fun i=>(EF i).trans z0
  · have C : (Fintype.card (Fin (n+1)):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    unfold baryCenter
    rw [F]
    simp only [sub_self,zero_smul,sum_const_zero,add_zero,Finset.sum_const,card_univ,nsmul_eq_mul]
    rw [mul_one_div_cancel C,one_smul]
    exact ht

theorem ecs_equality_counterexample :
    radius ecsSimplex ecsLattice=6 ∧ ¬StdAffineBuilt ecsSimplex :=
  ⟨ecs_radius_eq_six,ecs_not_stdAffineBuilt⟩
#print axioms StdAffineBuilt.translate
#print axioms standard_terminal_placement_built
#print axioms ecs_equality_counterexample
end OSP.CSS
