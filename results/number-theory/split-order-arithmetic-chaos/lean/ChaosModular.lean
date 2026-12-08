import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
namespace OSP.Chaos
open Set Matrix Real
noncomputable section

abbrev SLZ := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev SLR := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev IntMat := Matrix (Fin 2) (Fin 2) ℤ
instance : TopologicalSpace SLR := TopologicalSpace.induced (fun A : SLR => (A : Matrix (Fin 2) (Fin 2) ℝ)) inferInstance

def castSL : SLZ →* SLR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

def modularSetoid : Setoid SLR where
  r A B := ∃ G : SLZ, castSL G * A=B
  iseqv := ⟨fun A => ⟨1,by simp⟩,
    fun ⟨G,hG⟩ => ⟨G⁻¹,by rw [←hG,map_inv,inv_mul_cancel_left]⟩,
    fun ⟨G,hG⟩ ⟨H,hH⟩ => ⟨H*G,by rw [map_mul,mul_assoc,hG,hH]⟩⟩

/-- The unit tangent bundle of the modular surface in its homogeneous model.
The central signs are already identified by the integral left action. -/
abbrev ModularTangent := Quotient modularSetoid
def modPoint (A : SLR) : ModularTangent := Quotient.mk _ A

def timeDiag (t : ℝ) : SLR :=
  ⟨!![exp (t/2),0; 0,exp (-t/2)], by
    rw [Matrix.det_fin_two]
    norm_num
    rw [←exp_add,show t/2+-t/2=0 by ring,exp_zero]⟩

def turnAround : SLR := ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩

def axisFrame (x y : ℝ) (h : y<x) : SLR :=
  ⟨(√(x-y))⁻¹ • (!![x,y;1,1] : Matrix (Fin 2) (Fin 2) ℝ),by
    have hpos : 0<x-y := sub_pos.mpr h
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr hpos]
    rw [Real.sq_sqrt hpos.le]⟩

def orientedOrbit (A : SLR) : Set ModularTangent := range (fun t : ℝ => modPoint (A*timeDiag t))

def unorientedOrbit (A : SLR) : Set ModularTangent :=
  orientedOrbit A ∪ orientedOrbit (A*turnAround)

def hasLeastPeriod (A : SLR) (L : ℝ) : Prop :=
   0<L ∧ modPoint (A*timeDiag L)=modPoint A ∧
      ∀ t : ℝ, 0<t → modPoint (A*timeDiag t)=modPoint A → L≤t

def cfStep (d : ℕ) : IntMat := !![d,1;1,0]
def cfWord (w : List ℕ) : IntMat := (w.map cfStep).prod

def positiveDigits (M : ℕ) (w : List ℕ) : Prop :=
  w≠[] ∧ ∀ a∈w, 0<a ∧ a≤M

def finiteDigits (M c a : ℕ) : Prop :=
  ∃ w : List ℕ, positiveDigits M w ∧ cfWord w 1 0*(c:ℤ)=cfWord w 0 0*(a:ℤ)

def cfFixed (w : List ℕ) (z : ℝ) : Prop :=
  (cfWord w 1 0:ℝ)*z^2+(cfWord w 1 1-cfWord w 0 0:ℤ)*z-(cfWord w 0 1:ℝ)=0

def periodicPair (M : ℕ) (w : List ℕ) (x y : ℝ) : Prop :=
  positiveDigits M w ∧ 1<x ∧ -1<y ∧ y<0 ∧ cfFixed w x ∧ cfFixed w y

def qRoot (D : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℚ, b≠0 ∧ x=(a:ℝ)+(b:ℝ)*√(D:ℝ)

def DefinedOver (D : ℕ) (L : ℝ) (g : Set ModularTangent) : Prop :=
  ∃ x y : ℝ, ∃ h : y<x, qRoot D x ∧ qRoot D y ∧
    g=unorientedOrbit (axisFrame x y h) ∧ hasLeastPeriod (axisFrame x y h) L

def PrimitiveMatrix (V : IntMat) : Prop :=
  ∀ W : IntMat, W.det=1 → ∀ k : ℕ, 2≤k → W^k ≠ V ∧ W^k ≠ -V

def NumericEigen (A : IntMat) (x z : ℝ) : Prop :=
  Matrix.mulVec (A.map (Int.castRingHom ℝ)) ![x,1] = z • (![x,1] : Fin 2→ℝ)

/-- Standard stabilizer/closed-geodesic dictionary, in the actual homogeneous model. -/
def PrimitiveAxisDictionary : Prop :=
  ∀ (A : IntMat) (x y lam : ℝ) (h : y<x), A.det=1 → PrimitiveMatrix A → 1<lam →
    NumericEigen A x lam → NumericEigen A y lam⁻¹ →
      hasLeastPeriod (axisFrame x y h) (2*log lam)

/-- Series compactness for bounded two-sided continued-fraction coding. -/
def SeriesCompactCoding : Prop :=
  ∀ M : ℕ, ∃ Y : Set ModularTangent, IsCompact Y ∧
    ∀ (w : List ℕ) (x y : ℝ) (h : y<x), periodicPair M w x y →
      unorientedOrbit (axisFrame x y h) ⊆ Y

/-- Serret's cyclic rotation theorem, allowing the two orientations. -/
def SerretOrbitRepresentatives : Prop :=
  ∀ (M : ℕ) (w : List ℕ) (x y : ℝ) (h : y<x), periodicPair M w x y →
    ∃ S : Finset ℝ, S.card≤2*w.length ∧
      ∀ x' y' : ℝ, ∀ h' : y'<x', 1<x' → -1<y' → y'<0 →
        unorientedOrbit (axisFrame x' y' h')=unorientedOrbit (axisFrame x y h) → x'∈S

def compactPellMultiplicity (η : ℝ) (D c b : ℕ) (U : ℝ) (Y : Set ModularTangent) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ S : Finset (Set ModularTangent),
      (∀ g∈S, g⊆Y ∧ DefinedOver D (4*(n:ℝ)*log U) g) ∧
      exp ((1/4-η)*(4*(n:ℝ)*log U))≤S.card

end
end OSP.Chaos
