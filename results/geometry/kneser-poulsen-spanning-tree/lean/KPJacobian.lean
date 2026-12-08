import KPPhysical
import Mathlib.Analysis.InnerProductSpace.GramMatrix
open scoped BigOperators MeasureTheory
open MeasureTheory
namespace OSP.KPWitness
noncomputable section

abbrev Slice := (Fin 5 → ℝ) × ℝ
abbrev IWall := Fin 5 ⊕ Unit
def eWall : IWall → Slice
 | Sum.inl i => (Pi.single i 1,0)
 | Sum.inr _ => (0,1)
def fullChart (b : Bool) (t : ℝ) (w : Slice) : E7 :=
 atHeight (chartE b t w.1) w.2

theorem fullChart_aff (b : Bool) (t a c : ℝ) (x y : Slice)
    (ht : 0<t) (ht' : t<1) (ha : a+c=1) :
    fullChart b t (a • x + c • y) = a • fullChart b t x + c • fullChart b t y := by
  unfold fullChart
  have e₁ : (a • x + c • y).1 = a • x.1 + c • y.1 := rfl
  have e₂ : (a • x + c • y).2 = a*x.2+c*y.2 := rfl
  rw [e₁,e₂,chartE_aff b t a c _ _ ht ht' ha]
  ext i
  cases i <;> rfl

theorem fullChart_injective (b : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    Function.Injective (fullChart b t) := by
  intro x y h
  apply Prod.ext
  · apply chartE_injective b t ht ht'
    exact congrArg hor h
  · exact congrArg vert h

def linChart (b : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1) : Slice →ₗ[ℝ] E7 where
  toFun x := fullChart b t x - fullChart b t 0
  map_add' x y := by
    have h₀ := fullChart_aff b t (1/2) (1/2) (x+y) 0 ht ht' (by norm_num)
    have h₁ := fullChart_aff b t (1/2) (1/2) x y ht ht' (by norm_num)
    simp only [smul_zero,add_zero,smul_add] at h₀
    rw [h₀] at h₁
    have h := congrArg (fun z : E7 => (2:ℝ) • z) h₁
    simp only [smul_add,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at h
    rw [eq_sub_of_add_eq h]
    abel
  map_smul' a x := by
    have h := fullChart_aff b t a (1-a) x 0 ht ht' (by ring)
    simp only [smul_zero,add_zero] at h
    rw [h]
    simp only [RingHom.id_apply,smul_sub,sub_smul,one_smul]
    abel

theorem linChart_injective (b : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    Function.Injective (linChart b t ht ht') := by
  intro x y h
  apply fullChart_injective b t ht ht'
  exact sub_left_inj.mp h

theorem eWall_independent : LinearIndependent ℝ eWall := by
  classical
  apply Fintype.linearIndependent_iff.2
  intro f hf i
  cases i with
  | inl j =>
    have h := congrArg (fun x : Slice => x.1 j) hf
    simp only [Fintype.sum_sum_type,Prod.fst_add,Prod.fst_sum,Pi.add_apply,
      Finset.sum_apply,Fintype.sum_unique,Prod.fst_zero,Pi.zero_apply,eWall] at h
    change (∑ c : Fin 5, f (Sum.inl c) * (Pi.single c (1:ℝ) : Fin 5 → ℝ) j) +
      f (Sum.inr ()) * 0 = 0 at h
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq'] at h
    exact h
  | inr j =>
    cases j
    have h := congrArg Prod.snd hf
    simp only [Fintype.sum_sum_type, Prod.snd_add, Prod.snd_sum, Fintype.sum_unique,
      eWall,Prod.snd_zero] at h
    change (∑ c : Fin 5, f (Sum.inl c) * 0) + f (Sum.inr ()) * 1 = 0 at h
    simpa using h

def column (b : Bool) (t : ℝ) (j : IWall) : E7 :=
 fullChart b t (eWall j) - fullChart b t 0
def jac (b : Bool) (t : ℝ) :=
  Real.sqrt ((Matrix.gram ℝ (column b t)).det)

theorem jac_pos (b : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1) : 0 < jac b t := by
  apply Real.sqrt_pos.2
  have hi : LinearIndependent ℝ (column b t) :=
    eWall_independent.map' (linChart b t ht ht') (LinearMap.ker_eq_bot.mpr (linChart_injective b t ht ht'))
  exact (Matrix.posDef_gram_of_linearIndependent hi).det_pos

theorem atHeight_cont (v : ℝ) : Continuous (fun x : E6 => atHeight x v) := by
  change Continuous ((WithLp.toLp 2) ∘ fun x : E6 => Sum.elim x (fun _ : Unit => v))
  refine (PiLp.continuous_toLp 2 (fun _ : I6 ⊕ Unit => ℝ)).comp (continuous_pi ?_)
  intro i
  cases i with
  | inl j => exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
  | inr j => exact continuous_const

theorem fullChart_at_const_cont (b : Bool) (u : Slice) :
    ContinuousOn (fun t => fullChart b t u) Times := by
  have hc : Continuous (fun t : ℝ => (t,u.1)) := continuous_id.prodMk continuous_const
  have hm : Set.MapsTo (fun t : ℝ => (t,u.1)) Times TimeStrip := fun _ ht => ht
  have hbase := (continuousOn_chartE b).comp hc.continuousOn hm
  exact (atHeight_cont u.2).comp_continuousOn hbase

theorem jac_cont (b : Bool) : ContinuousOn (jac b) Times := by
  unfold jac
  apply Real.continuous_sqrt.comp_continuousOn
  simp only [Matrix.det_apply']
  refine continuousOn_finsetSum _ fun σ _ =>
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
  have co (k : IWall) : ContinuousOn (fun t => column b t k) Times :=
    (fullChart_at_const_cont b _).sub (fullChart_at_const_cont b _)
  exact (co (σ i)).inner (co i)

#print axioms jac_pos
#print axioms jac_cont
end
end OSP.KPWitness
