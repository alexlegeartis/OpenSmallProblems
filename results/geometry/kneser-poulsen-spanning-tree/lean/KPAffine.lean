import KPMetric
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

def withWeights {α : Type*} (a b : ℝ) (x y : α → ℝ) : α → ℝ := fun i => a*x i+b*y i
def pairWeights (a b : ℝ) (x y : W6 × W6) : W6 × W6 :=
  (withWeights a b x.1 y.1, withWeights a b x.2 y.2)

theorem bits_aff (a b : ℝ) (x y : Fin 5 → ℝ) :
    opaqueBits (withWeights a b x y) = withWeights a b (opaqueBits x) (opaqueBits y) := by
  funext i
  fin_cases i <;> first | rfl | change (0:ℝ)=a*0+b*0; ring

theorem fill_aff (b : Bool) (t a c : ℝ) (x y : Fin 5 → ℝ) (ha : a+c=1) :
    fill b t (withWeights a c x y) = withWeights a c (fill b t x) (fill b t y) := by
  have hh (k : Fin 2) :
      sumG (opaqueBits (withWeights a c x y)) k =
          a*sumG (opaqueBits x) k+c*sumG (opaqueBits y) k := by
    rw [bits_aff]
    exact sumG_lin a c _ _ k
  funext i
  change fill b t (withWeights a c x y) i = a * fill b t x i + c * fill b t y i
  simp only [fill]
  rw [hh 0,hh 1,bits_aff]
  unfold withWeights
  split_ifs <;> first
    | linear_combination (coneRhs b t 0 + coneRhs b t 1)*(-ha)
    | linear_combination (coneRhs b t 0)*(-ha)
    | linear_combination (coneRhs b t 1)*(-ha)
    | ring

theorem ev_aff (a b : ℝ) (u v : Fin 7 → ℝ) (i : Fin 9) :
    ev (withWeights a b u v) i = a * ev u i + b * ev v i := by
  unfold ev withWeights
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diffs_aff (b : Bool) (t a c : ℝ) (x y : W6 × W6) (ha : a+c=1) :
    diffs b t (pairWeights a c x y) =
      withWeights a c (diffs b t x) (diffs b t y) := by
  have hcoef : coeff t 0 (pairWeights a c x y).1 (pairWeights a c x y).2 =
      withWeights a c (coeff t 0 x.1 x.2) (coeff t 0 y.1 y.2) := by
    funext j
    fin_cases j <;> dsimp [coeff,pairWeights,withWeights] <;> ring
  funext i
  unfold diffs withWeights score
  rw [hcoef, ev_aff, ev_aff]
  linear_combination (offset b t 1 - offset b t i)*ha

theorem chart_aff (b : Bool) (t a c : ℝ) (x y : Fin 5 → ℝ)
    (ht : 0<t) (ht' : t<1) (ha : a+c=1) :
    chart b t (withWeights a c x y) = pairWeights a c (chart b t x) (chart b t y) := by
  apply diffs_injective b t ht ht'
  rw [diffs_aff b t a c _ _ ha, chart_diffs b t _ ht ht',
    chart_diffs b t x ht ht',chart_diffs b t y ht ht',fill_aff b t a c x y ha]
  funext i
  simp only [withWeights]
  ring

def chartE (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) : E6 := fromPair (chart b t u)

theorem chartE_injective (b : Bool) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    Function.Injective (chartE b t) := fun _ _ h =>
  chart_injective b t ht ht' (by simpa [chartE,to_from] using congrArg toPair h)

theorem chartE_aff (b : Bool) (t a c : ℝ) (x y : Fin 5 → ℝ)
    (ht : 0<t) (ht' : t<1) (ha : a+c=1) :
    chartE b t (a • x + c • y) = a • chartE b t x + c • chartE b t y := by
  have hxy : a • x + c • y = withWeights a c x y := rfl
  rw [hxy]
  unfold chartE
  rw [chart_aff b t a c x y ht ht' ha]
  ext i
  cases i <;> rfl

#print axioms chartE_aff
end
end OSP.KPWitness
