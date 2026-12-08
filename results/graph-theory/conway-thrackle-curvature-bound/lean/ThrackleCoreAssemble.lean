import ThrackleFaceCost
import ThrackleOuter

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
  {G : PlaneGraph V E} (R : Ribbon G F)

noncomputable def actualFaceSlack (f : F) : ℚ := faceSlack (R.faceU f) (R.faceA f) (R.faceQ f)
noncomputable def actualVertexSlack [Fintype R.LongFace] (v : V) : ℚ :=
  vertexSlack G.degree R.longCornerTable v

theorem close_actual_open_cost [Fintype R.LongFace] (k : ℚ)
    (hs : R.HasAdmissibleLengths) (hn : R.ShortFaceNeighbors)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hpay : ∀ v, G.degree v = 2 → 0 < R.longCount v)
    (heuler : (Fintype.card V : ℚ) - Fintype.card E + Fintype.card F = k)
    (hcost : (∑ g : R.LongFace, R.faceU g.val) ≤
      6*((∑ g : R.LongFace, R.actualFaceSlack g.val) + ∑ v, R.actualVertexSlack v)) :
    206*(Fintype.card E : ℚ) + 265*k ≤ 256*(Fintype.card V : ℚ) := by
  refine close_from_corner_data G.degree R.longCornerTable (fun g => R.faceU g.val)
    _ _ _ hmin ?_ ?_ heuler (R.sum_long_faceU hs hn) ?_
  · intro v hv
    rw [← R.longCount_eq_longCorners]
    exact hpay v hv
  · exact_mod_cast G.degree_sum
  · simp only [actualFaceSlack,actualVertexSlack,R.faceQ_eq_table,R.faceA_eq_table] at hcost
    exact hcost

#print axioms OSP.Thrackle.Ribbon.close_actual_open_cost
end Ribbon
end OSP.Thrackle
