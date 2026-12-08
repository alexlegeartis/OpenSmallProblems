import KPEndpoints
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
namespace OSP.KP
open Set Metric MeasureTheory
open scoped Pointwise
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {ι : Type*} [Fintype ι] {d : ℕ}

def commonBalls (P : ι → Space d) (r : ι→ℝ) : Set (Space d) :=
  ⋂ i, closedBall (P i) (r i)

def intersectionVolume (P : ι→Space d) (r : ι→ℝ) := volume (commonBalls P r)

def volumeRoot (d : ℕ) (S : Set (Space d)) :=
  (volume S).toReal ^ ((1:ℝ)/d)

def mixSet (a b : ℝ) (A B : Set (Space d)) : Set (Space d) :=
  {z | ∃ x∈A, ∃ y∈B, a • x+b • y=z}

-- The finite one-point form of the Euclidean Kirszbraun extension theorem.
def OnePointKirszbraun (ι : Type*) (d : ℕ) : Prop :=
  ∀ P Q : ι→Space d, contraction P Q → ∀ x : Space d,
    ∃ y : Space d, ∀ i, ‖y-Q i‖≤‖x-P i‖

-- The usual Brunn--Minkowski theorem for nonempty compact sets in Euclidean space.
def EuclideanBrunnMinkowski (d : ℕ) : Prop :=
  ∀ A B : Set (Space d), IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
    ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
      a*volumeRoot d A+b*volumeRoot d B ≤ volumeRoot d (mixSet a b A B)

lemma commonBalls_compact (o : ι) (P : ι→Space d) (r : ι→ℝ) :
    IsCompact (commonBalls P r) := by
  apply (isCompact_closedBall (P o) (r o)).of_isClosed_subset
  · exact isClosed_iInter (fun _ => isClosed_closedBall)
  · intro x hx; exact mem_iInter.mp hx o

lemma commonBalls_finiteMeasure (o : ι) (P : ι→Space d) (r : ι→ℝ) :
    intersectionVolume P r≠⊤ := (commonBalls_compact o P r).measure_lt_top (μ:=volume) |>.ne

lemma positive_common_has_strict (P : ι→Space d) (r : ι→ℝ) (hr : ∀ i, 0<r i)
    (hp : 0 < intersectionVolume P r) : ∃ x, ∀ i, ‖x-P i‖<r i := by
  classical
  by_contra! h
  let S : Set (Space d) := ⋃ i, sphere (P i) (r i)
  have hS : volume S=0 := measure_iUnion_null (fun i => Measure.addHaar_sphere_of_ne_zero volume _ (hr i).ne')
  have hsub : commonBalls P r⊆S := by
    intro x hx
    obtain ⟨i,hi⟩ := h x
    have hx' := mem_iInter.mp hx i
    rw [mem_closedBall,dist_eq_norm] at hx'
    exact mem_iUnion.mpr ⟨i,by rw [mem_sphere,dist_eq_norm]; exact le_antisymm hx' hi⟩
  exact (not_lt_of_ge (by simpa [intersectionVolume,hS] using measure_mono (μ:=volume) hsub)) hp

lemma every_contraction_common_nonempty {P Q : ι→Space d} (r : ι→ℝ)
    (hc : contraction P Q) (hK : OnePointKirszbraun ι d) (hp : ∃ x, ∀ i, ‖x-P i‖<r i) :
    (commonBalls Q r).Nonempty := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hK P Q hc x
  exact ⟨y,mem_iInter.mpr (fun i => by rw [mem_closedBall,dist_eq_norm]; exact (hy i).trans (hx i).le)⟩

lemma mix_commonBalls_subset (U V : ι→Space d) (r : ι→ℝ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) : mixSet a b (commonBalls U r) (commonBalls V r)⊆commonBalls (a • U+b • V) r := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply mem_iInter.mpr
  intro i
  have hxi := mem_iInter.mp hx i
  have hyi := mem_iInter.mp hy i
  rw [mem_closedBall,dist_eq_norm] at hxi hyi ⊢
  change ‖a • x+b • y-(a • U i+b • V i)‖ ≤ _
  rw [show a • x+b • y-(a • U i+b • V i)=a • (x-U i)+b • (y-V i) by
    rw [smul_sub,smul_sub]; abel]
  calc
    _ ≤ ‖a • (x-U i)‖+‖b • (y-V i)‖ := norm_add_le _ _
    _ ≤ a*r i+b*r i := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]; gcongr
    _ = _ := by rw [←add_mul,hab,one_mul]

lemma root_mono {A B : Set (Space d)} (hf : volume B≠⊤) (h : A⊆B) :
    volumeRoot d A≤volumeRoot d B := by
  unfold volumeRoot
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hf (measure_mono h)) (by positivity)

lemma volume_root_concave (o : ι) (P : ι→Space d) (r : ι→ℝ)
    (hK : OnePointKirszbraun ι d) (hBM : EuclideanBrunnMinkowski d)
    (hp : ∃ x, ∀ i, ‖x-P i‖<r i) :
    ConcaveOn ℝ (anchored o P) (fun Q=>volumeRoot d (commonBalls Q r)) := by
  refine ⟨anchored_convex o P,?_⟩
  intro U hU V hV a b ha hb hab
  have hb₁ := hBM (commonBalls U r) (commonBalls V r) (commonBalls_compact o U r) (commonBalls_compact o V r)
    (every_contraction_common_nonempty r hU.2 hK hp) (every_contraction_common_nonempty r hV.2 hK hp)
    a b ha hb hab
  exact hb₁.trans (root_mono (commonBalls_finiteMeasure o (a • U+b • V) r)
    (mix_commonBalls_subset U V r a b ha hb hab))

lemma volumeRoot_inf (dpos : 0<d) (o : ι) (U V : ι→Space d) (r : ι→ℝ)
    (h : volumeRoot d (commonBalls U r)≤volumeRoot d (commonBalls V r)) :
    intersectionVolume U r ≤ intersectionVolume V r := by
  have hp : 0<(1:ℝ)/d := by positivity
  have h₀ := (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp).mp h
  exact (ENNReal.toReal_le_toReal (commonBalls_finiteMeasure o U r)
    (commonBalls_finiteMeasure o V r)).mp h₀

def normalize (o : ι) (Q : ι→Space d) : ι→Space d := fun j=>Q j-Q o

lemma normalize_contraction (o : ι) (P Q : ι→Space d) (h : contraction P Q) :
    normalize o Q∈anchored o P := by
  refine ⟨sub_self _,?_⟩
  intro i j
  have he : normalize o Q i - normalize o Q j=Q i-Q j := by dsimp [normalize]; abel
  rw [he]; exact h i j

lemma normalize_volume (o : ι) (Q : ι→Space d) (r : ι→ℝ) :
    intersectionVolume (normalize o Q) r = intersectionVolume Q r := by
  have h : commonBalls (normalize o Q) r = (fun x=>x+Q o)⁻¹' commonBalls Q r := by
    ext z
    simp only [commonBalls,mem_iInter,mem_preimage,mem_closedBall,dist_eq_norm,normalize]
    apply forall_congr'
    intro i
    rw [show z-(Q i-Q o) = z+Q o-Q i by abel]
  unfold intersectionVolume
  rw [h,measure_preimage_add_right]

theorem kp_spanning_tree_connected {d : ℕ} (hd : 0<d) (o : ι) (P Q : ι→Space d) (r : ι→ℝ)
    (hr : ∀ i,0<r i) (hP : 0 < intersectionVolume P r) (hQ : contraction P Q)
    (hK : OnePointKirszbraun ι d) (hBM : EuclideanBrunnMinkowski d) :
    ∃ T∈anchored o P, tightConnected P T o ∧ intersectionVolume T r ≤ intersectionVolume Q r := by
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨T,hT,hc,hv⟩ := connected_min_for_concave o P (normalize o Q) (normalize_contraction o P Q hQ)
    (fun U=>volumeRoot d (commonBalls U r)) (volume_root_concave o P r hK hBM (positive_common_has_strict P r hr hP))
  exact ⟨T,hT,hc,(volumeRoot_inf hd o T (normalize o Q) r hv).trans_eq (normalize_volume o Q r)⟩

#print axioms kp_spanning_tree_connected
end
end OSP.KP
