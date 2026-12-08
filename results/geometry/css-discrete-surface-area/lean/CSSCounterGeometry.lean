import CSSCounterFract
namespace OSP.CSS
open scoped BigOperators
open Finset

def ecsP (i : Fin 13) : Fin 12→ℝ :=
  Fin.cases (fun j=>-(ecsA j.succ:ℝ)) (fun k j=>if k=j then 1 else 0) i

def ecsZCast : (Fin 12→ℤ) →+ (Fin 12→ℝ) where
  toFun z := fun i=>z i
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def ecsLattice : AddSubgroup (Fin 12→ℝ) := ecsZCast.range

def ecsSimplex : Set (Fin 12→ℝ) := convexHull ℝ (Set.range ecsP)

noncomputable def ecsShift (i : Fin 13) : ℝ := -(ecsR i:ℝ)/(ecsM i:ℝ)
noncomputable def ecsPoint : Fin 12→ℝ := ∑ i,ecsShift i • ecsP i

theorem ecs_combination_apply (w : Fin 13→ℝ) (j : Fin 12) :
    (∑ i,w i • ecsP i) j=w j.succ-w 0*(ecsA j.succ:ℝ) := by
  rw [Fin.sum_univ_succ]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,ecsP]
  simp [mul_ite,Finset.sum_ite_eq',sub_eq_add_neg]
  <;> ring

lemma convexHull_range_coeffs {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (p : ι→E) (y : E) (hy : y∈convexHull ℝ (Set.range p)) :
    ∃ w : ι→ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ ∑ i,w i • p i=y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s,w,hw,hw1,ey⟩ := hy
  refine ⟨(s:Set ι).indicator w,fun i=>Set.indicator_nonneg (fun _ hi=>hw _ hi) i,?_,?_⟩
  · simpa [Finset.sum_indicator_subset _ s.subset_univ] using hw1
  · rw [Finset.affineCombination_eq_linear_combination s p w hw1] at ey
    have E : (∑ i,(s:Set ι).indicator w i • p i)=∑ i,(s:Set ι).indicator (fun j=>w j • p j) i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:i∈s <;> simp [hi]
    rw [E,Finset.sum_indicator_subset _ s.subset_univ]
    exact ey

theorem ecs_point_needs_six (scl : ℝ) (hscl : 0≤scl) (z : Fin 12→ℝ) (hz : z∈ecsLattice)
    (y : Fin 12→ℝ) (hy : y∈ecsSimplex) (h : ecsPoint=z+scl • y) : 6≤scl := by
  obtain ⟨n,hn⟩ := hz
  obtain ⟨w,hw,hws,hwv⟩ := convexHull_range_coeffs ecsP y hy
  let g (i : Fin 13) := scl*w i
  have hgs : (∑ i,g i)=scl := by unfold g; rw [←Finset.mul_sum,hws,mul_one]
  have hg (i : Fin 13) : 0≤g i := mul_nonneg hscl (hw i)
  have hgy : (∑ i,g i • ecsP i)=scl • y := by
    unfold g
    simp only [←smul_smul,←Finset.smul_sum,hwv]
  let t := g 0-ecsShift 0
  let N : Fin 13→ℤ := Fin.cons 0 n
  have he (i : Fin 13) : g i=ecsShift i-(N i:ℝ)+(ecsA i:ℝ)*t := by
    refine Fin.cases ?_ (fun j=>?_) i
    · have hi : ecsA 0 = 1 := by decide
      simp [t,N,hi]
    · have H := congrFun h j
      change (∑ i,ecsShift i • ecsP i) j = z j+(scl • y) j at H
      rw [←hgy,ecs_combination_apply,ecs_combination_apply,←hn] at H
      change ecsShift j.succ-ecsShift 0*(ecsA j.succ:ℝ) =
        (n j:ℝ)+(g j.succ-g 0*(ecsA j.succ:ℝ)) at H
      change g j.succ=ecsShift j.succ-(n j:ℝ)+(ecsA j.succ:ℝ)*(g 0-ecsShift 0)
      linarith
  have hf (i : Fin 13) : Int.fract (ecsShift i+(ecsA i:ℝ)*t)≤g i := by
    have H : ecsShift i+(ecsA i:ℝ)*t=g i+(N i:ℝ) := by linarith [he i]
    rw [H,Int.fract_add_intCast]
    have H' : 0≤⌊g i⌋ := Int.floor_nonneg.mpr (hg i)
    unfold Int.fract
    have hfloor : (0:ℝ)≤(⌊g i⌋:ℤ) := by exact_mod_cast H'
    linarith
  have W := Finset.sum_le_sum (s:=univ) (fun i _=>hf i)
  rw [hgs] at W
  unfold ecsShift at W
  rw [ecs_exact_fract] at W
  linarith [Int.fract_nonneg (30*t)]

theorem ecs_covers_at_six (x : Fin 12→ℝ) :
    ∃ z∈ecsLattice, ∃ y∈ecsSimplex, x=z+(6:ℝ) • y := by
  let one : Fin 13→ℝ := fun _=>1
  have hp (i : Fin 13) : ecsP i∈ecsLattice := by
    refine Fin.cases ?_ (fun j=>?_) i
    · refine ⟨fun j=>-(ecsA j.succ:ℤ),?_⟩
      ext j
      simp [ecsZCast,ecsP]
    · refine ⟨fun k=>if j=k then 1 else 0,?_⟩
      ext k
      by_cases h:j=k <;> simp [ecsZCast,ecsP,h]
  have hspan : Submodule.span ℝ (Set.range ecsP)=⊤ := by
    apply top_unique
    intro v _
    apply (Submodule.mem_span_range_iff_exists_fun (R:=ℝ) (v:=ecsP)).mpr
    refine ⟨Fin.cons 0 v,?_⟩
    ext j
    rw [ecs_combination_apply]
    simp
  have hrel : ∑ i,(ecsA i:ℝ) • ecsP i=0 := by
    ext j
    rw [ecs_combination_apply]
    simp [ecsA]
  have D : (∑ i,ecsA i)=30 := by decide +kernel
  have dr : (∑ i,(ecsA i:ℝ))=30 := by exact_mod_cast D
  have hscale : radiusScale ecsA one = 6 := by
    unfold radiusScale one
    simp [dr]
    norm_num
  obtain ⟨z,hz,y,hy,hxy⟩ := covers_from_positive_relation ecsLattice ecsP ecsA one
    hp ecsA_pos (fun _=>zero_lt_one) hspan hrel x
  rw [hscale] at hxy
  refine ⟨z,hz,y,?_,hxy⟩
  simpa [one,ecsSimplex] using hy

theorem ecs_radius_ge_six : 6≤radius ecsSimplex ecsLattice := by
  unfold radius
  apply le_csInf
  · exact ⟨(6:ℝ), by norm_num, ecs_covers_at_six⟩
  · intro s h
    obtain ⟨z,hz,y,hy,E⟩ := h.2 ecsPoint
    exact ecs_point_needs_six s h.1 z hz y hy E

theorem ecs_radius_eq_six : radius ecsSimplex ecsLattice=6 := by
  apply le_antisymm _ ecs_radius_ge_six
  unfold radius
  exact csInf_le ⟨0,fun t ht=>ht.1⟩ ⟨by norm_num, ecs_covers_at_six⟩

#print axioms ecs_point_needs_six
#print axioms ecs_radius_eq_six
end OSP.CSS
