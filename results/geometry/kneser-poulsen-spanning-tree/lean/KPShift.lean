import KPContraction
import Mathlib.Topology.MetricSpace.ProperSpace.Real
namespace OSP.KP
open Set Filter Metric
open scoped Topology
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def reach (P Q : ι → E) (o j : ι) := Relation.ReflTransGen (tight P Q) o j

open Classical in
def shift (o : ι) (P Q : ι → E) (v : E) (t : ℝ) (i : ι) :=
  Q i + if reach P Q o i then 0 else t • v

lemma reach_iff_of_tight (P Q : ι → E) (o i j : ι) (ht : tight P Q i j) :
    reach P Q o i ↔ reach P Q o j :=
  ⟨fun h => h.tail ht,fun h => h.tail (tight_symm P Q ht)⟩

lemma shift_tight (o : ι) (P Q : ι → E) (v : E) (t : ℝ) (i j : ι)
    (ht : tight P Q i j) : tight P (shift o P Q v t) i j := by
  classical
  have h := reach_iff_of_tight P Q o i j ht
  unfold tight at *
  by_cases hr : reach P Q o i
  · simp [shift,hr,h.mp hr,ht]
  · have hj : ¬reach P Q o j := fun h' => hr (h.mpr h')
    simp only [shift,if_neg hr,if_neg hj]
    convert ht using 2 <;> abel

lemma shift_zero (o : ι) (P Q : ι → E) (v : E) : shift o P Q v 0 = Q := by
  classical
  funext i; by_cases h : reach P Q o i <;> simp [shift,h]

lemma shift_anchor (o : ι) (P Q : ι → E) (v : E) (t : ℝ) :
    shift o P Q v t o = Q o := by
  classical
  simp [shift,show reach P Q o o from .refl]

lemma shift_continuous (o : ι) (P Q : ι → E) (v : E) (i : ι) :
    Continuous (fun t => shift o P Q v t i) := by
  classical
  by_cases h : reach P Q o i
  · simpa [shift,h] using (continuous_const : Continuous (fun _ : ℝ => Q i))
  · exact (continuous_const : Continuous (fun _ : ℝ => Q i)).add (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => v))) |>.congr (fun t => by simp [shift,h])

lemma shift_mid (o : ι) (P Q : ι → E) (v : E) (a b x y : ℝ) (h : a+b=1) :
    a • shift o P Q v x + b • shift o P Q v y = shift o P Q v (a*x+b*y) := by
  classical
  funext i
  have hh : a • Q i+b • Q i=Q i := by rw [←add_smul,h,one_smul]
  by_cases hi : reach P Q o i
  · simpa [shift,hi] using hh
  · simp only [shift,hi,if_false,Pi.add_apply,Pi.smul_apply,smul_add,smul_smul,add_smul]
    calc
      _ = (a • Q i+b • Q i) + ((a*x) • v+(b*y) • v) := by abel
      _ = _ := by rw [hh]

def shiftFeasible (o : ι) (P Q : ι → E) (v : E) : Set ℝ :=
  {t | contraction P (shift o P Q v t)}

lemma shiftFeasible_closed (o : ι) (P Q : ι → E) (v : E) :
    IsClosed (shiftFeasible o P Q v) := by
  have he : shiftFeasible o P Q v =
      ⋂ i, ⋂ j, {t | ‖shift o P Q v t i-shift o P Q v t j‖≤‖P i-P j‖} := by
    ext t; simp [shiftFeasible,contraction]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_le
    (((shift_continuous o P Q v i).sub (shift_continuous o P Q v j)).norm) continuous_const))

lemma shiftFeasible_compact (o j : ι) (P Q : ι → E) (v : E) (hv : v≠0)
    (hj : ¬reach P Q o j) :
    IsCompact (shiftFeasible o P Q v) := by
  classical
  let R := (‖P j-P o‖+‖Q j-Q o‖)/‖v‖
  have hR : 0<‖v‖ := norm_pos_iff.mpr hv
  apply isCompact_Icc.of_isClosed_subset (shiftFeasible_closed o P Q v)
  intro t ht
  have hb := (ht : contraction P (shift o P Q v t)) j o
  rw [shift_anchor,shift,if_neg hj] at hb
  have he : t • v = (Q j+t • v-Q o)+(Q o-Q j) := by abel
  have hn := norm_add_le (Q j+t • v-Q o) (Q o-Q j)
  rw [←he,norm_sub_rev (Q o),norm_smul,Real.norm_eq_abs] at hn
  have ht' : |t|≤R := (le_div_iff₀ hR).mpr (by linarith)
  exact abs_le.mp ht'

lemma shiftFeasible_nhds (o : ι) (P Q : ι → E) (v : E) (t : ℝ)
    (ht : t∈shiftFeasible o P Q v)
    (hstrict : ∀ i j, (reach P Q o i ↔ reach P Q o j) ∨
      ‖shift o P Q v t i-shift o P Q v t j‖<‖P i-P j‖) :
    shiftFeasible o P Q v ∈ 𝓝 t := by
  classical
  have hE (i j : ι) : ∀ᶠ s in 𝓝 t, ‖shift o P Q v s i-shift o P Q v s j‖≤‖P i-P j‖ := by
    rcases hstrict i j with hs | hs
    · apply Eventually.of_forall
      intro s
      have hh := (ht : contraction P (shift o P Q v t)) i j
      have he (x : ℝ) : shift o P Q v x i-shift o P Q v x j = Q i-Q j := by
        by_cases hi : reach P Q o i
        · simp [shift,hi,hs.mp hi]
        · have hj : ¬reach P Q o j := fun h => hi (hs.mpr h)
          simp only [shift,hi,hj,if_false]
          abel
      simpa only [he] using hh
    · exact ((((shift_continuous o P Q v i).sub (shift_continuous o P Q v j)).norm).continuousAt.eventually
        (Iio_mem_nhds hs)).mono (fun _ h => le_of_lt h)
  exact eventually_all.mpr (fun i => eventually_all.mpr (hE i))

lemma zero_shiftFeasible_nhds (o : ι) (P Q : ι → E) (v : E) (hq : contraction P Q) :
    shiftFeasible o P Q v ∈ 𝓝 0 := by
  classical
  apply shiftFeasible_nhds o P Q v 0 (by simpa [shiftFeasible,shift_zero] using hq)
  intro i j
  by_cases h : tight P Q i j
  · exact Or.inl (reach_iff_of_tight P Q o i j h)
  · exact Or.inr (by rw [shift_zero]; exact lt_of_le_of_ne (hq i j) h)

#print axioms zero_shiftFeasible_nhds
end
end OSP.KP
