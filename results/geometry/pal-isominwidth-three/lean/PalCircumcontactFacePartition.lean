import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace OSP.PalCircumcontact
open Set Finset MeasureTheory
open scoped InnerProductSpace BigOperators Function
noncomputable section
local notation "R3" => EuclideanSpace ℝ (Fin 3)

def faceOtherWalls (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) : Set R3 :=
  {x | ∀ j : Fin 4, j≠i → ⟪u j,x⟫_ℝ≤q j}

def faceExterior (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) : Set R3 :=
  {x | q i<⟪u i,x⟫_ℝ}

def closedFaceCap (K : Set R3) (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) : Set R3 :=
  K∩faceOtherWalls u q i

def openFaceCap (K : Set R3) (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) : Set R3 :=
  closedFaceCap K u q i∩faceExterior u q i

theorem otherWalls_closed (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) :
    IsClosed (faceOtherWalls u q i) := by
  have H : faceOtherWalls u q i=(⋂ j : Fin 4, ⋂ (_ : j≠i), {x : R3 | ⟪u j,x⟫_ℝ≤q j}) := by ext; simp [faceOtherWalls]
  rw [H]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem otherWalls_convex (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) :
    Convex ℝ (faceOtherWalls u q i) := by
  intro x hx y hy a b ha hb hab
  intro j hj
  change ⟪u j,a • x+b • y⟫_ℝ≤q j
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx j hj) ha
  have h2 := mul_le_mul_of_nonneg_left (hy j hj) hb
  have h3 := congrArg (fun z=>z*q j) hab
  nlinarith only [h1,h2,h3]

theorem openFaceCap_measurable (K : Set R3) (hK : MeasurableSet K)
    (u : Fin 4→R3) (q : Fin 4→ℝ) (i : Fin 4) : MeasurableSet (openFaceCap K u q i) :=
  (hK.inter (otherWalls_closed u q i).measurableSet).inter
    ((by fun_prop : Continuous (fun x : R3 => ⟪u i,x⟫_ℝ)).measurable measurableSet_Ioi)

theorem faceCaps_add (K T : Set R3) (hK : MeasurableSet K) (hT : MeasurableSet T)
    (hTK : T⊆K) (u : Fin 4→R3) (q : Fin 4→ℝ)
    (hTq : ∀ x∈T, ∀ i, ⟪u i,x⟫_ℝ≤q i) :
    volume T+(∑ i,volume (openFaceCap K u q i))≤volume K := by
  let X := openFaceCap K u q
  have hXm i : MeasurableSet (X i) := openFaceCap_measurable K hK u q i
  have hpair : Pairwise (Disjoint on X) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro x hx hy
    exact (not_lt_of_ge (hx.1.2 j hij.symm)) hy.2
  let U := ⋃ i,X i
  have hUvol : volume U=∑ i,volume (X i) := by
    rw [show U=⋃i,X i from rfl,measure_iUnion hpair hXm,tsum_fintype]
  have hd : Disjoint T U := by
    apply Set.disjoint_left.2
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact (not_lt_of_ge (hTq x hx i)) hi.2
  have hs : T∪U⊆K := by
    intro x hx
    rcases hx with hx|hx
    · exact hTK hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1.1
  rw [←hUvol,←measure_union hd (MeasurableSet.iUnion hXm)]
  exact measure_mono hs

theorem face_central_numeric (r V : ℝ) (A q : Fin 4→ℝ)
    (hA : ∀ i, 0≤A i) (hV : 3*V=∑ i,A i*q i) :
    r*(∑i,A i)/3+19*r/27*(∑i,(max 0 (r-q i))^2) ≤
      V+(∑i,(A i*max 0 (r-q i)/3+19*r/27*(max 0 (r-q i))^2)) := by
  simp only [sum_add_distrib,←mul_sum,←sum_div]
  have hh : (∑i,A i*(r-q i))≤∑i,A i*max 0 (r-q i) :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le_max_right 0 _) (hA i))
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at hh
  nlinarith only [hV,hh]

#print axioms faceCaps_add
#print axioms face_central_numeric
end
end OSP.PalCircumcontact
