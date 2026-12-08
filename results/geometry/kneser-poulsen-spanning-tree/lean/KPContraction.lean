import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace OSP.KP
open Set
noncomputable section
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def contraction (P Q : ι → E) : Prop := ∀ i j, ‖Q i-Q j‖ ≤ ‖P i-P j‖

def anchored (o : ι) (P : ι → E) : Set (ι → E) :=
  {Q | Q o=0 ∧ contraction P Q}

def tight (P Q : ι → E) (i j : ι) : Prop := ‖Q i-Q j‖ = ‖P i-P j‖

def tightConnected (P Q : ι → E) (o : ι) : Prop :=
  ∀ j, Relation.ReflTransGen (tight P Q) o j

def midpointExtreme (C : Set (ι → E)) (Q : ι → E) : Prop :=
  Q ∈ C ∧ ∀ U∈C, ∀ V∈C, (1/2:ℝ) • (U+V)=Q → U=V

lemma tight_symm (P Q : ι → E) {i j : ι} (h : tight P Q i j) : tight P Q j i := by
  unfold tight at *
  rw [norm_sub_rev (Q j),norm_sub_rev (P j)]
  exact h

lemma midpoint_norm_eq {a b : E} {R : ℝ} (ha : ‖a‖≤R) (hb : ‖b‖≤R)
    (h : ‖(1/2:ℝ) • (a+b)‖=R) : a=b := by
  have hR := (norm_nonneg a).trans ha
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  have hs : ‖a+b‖=2*R := by linarith
  have he := parallelogram_law_with_norm_mul ℝ a b
  rw [hs] at he
  have h₁ : ‖a‖^2≤R^2 := by gcongr
  have h₂ : ‖b‖^2≤R^2 := by gcongr
  have hab : ‖a-b‖=0 := by
    have hn := norm_nonneg (a-b)
    nlinarith [sq_nonneg ‖a-b‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hab)

theorem tightConnected_extreme (o : ι) (P Q : ι → E) (hq : Q∈anchored o P)
    (hc : tightConnected P Q o) : midpointExtreme (anchored o P) Q := by
  refine ⟨hq,?_⟩
  intro U hU V hV h
  have hpair (i j : ι) (ht : tight P Q i j) : U i-U j=V i-V j := by
    have hpt (k : ι) : (1/2:ℝ) • (U k+V k)=Q k := congrFun h k
    apply midpoint_norm_eq (hU.2 i j) (hV.2 i j)
    rw [←ht, ←hpt i, ←hpt j]
    congr 1
    rw [←smul_sub]
    abel
  funext j
  induction hc j with
  | refl => exact hU.1.trans hV.1.symm
  | tail hpath hedge ih =>
    have hh := hpair _ _ hedge
    rw [ih] at hh
    exact sub_right_inj.mp hh

lemma anchored_convex (o : ι) (P : ι → E) : Convex ℝ (anchored o P) := by
  intro U hU V hV a b ha hb hab
  refine ⟨?_,?_⟩
  · change a • U o + b • V o=0
    rw [hU.1,hV.1,smul_zero,smul_zero,zero_add]
  · intro i j
    change ‖(a • U i + b • V i)-(a • U j+b • V j)‖≤_
    have he : (a • U i + b • V i)-(a • U j+b • V j)=
        a • (U i-U j)+b • (V i-V j) := by rw [smul_sub,smul_sub]; abel
    rw [he]
    calc
      _ ≤ ‖a • (U i-U j)‖+‖b • (V i-V j)‖ := norm_add_le _ _
      _ ≤ a*‖P i-P j‖+b*‖P i-P j‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hU.2 i j) ha)
          (mul_le_mul_of_nonneg_left (hV.2 i j) hb)
      _ = _ := by rw [←add_mul,hab,one_mul]

#print axioms tightConnected_extreme
end
end OSP.KP
