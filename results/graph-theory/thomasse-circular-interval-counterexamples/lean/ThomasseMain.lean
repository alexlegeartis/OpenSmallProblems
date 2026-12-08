import ThomassePrimeSmall
import ThomasseStructure
namespace OSP.Thomasse
open Finset

structure Counterexample (r : ℕ) : Prop where
  order_exact : Fintype.card (Vertex r)=3*r+2
  outdegree : ∀ a : Vertex r, ((univ : Finset (Vertex r)).filter (arc r a)).card=r
  indegree : ∀ a : Vertex r, ((univ : Finset (Vertex r)).filter (fun b=>arc r b a)).card=r
  maximal : MaximalShortFree (arc r)
  prime : ∀ M : Finset (Vertex r), Homogeneous r M → 1<M.card → M=univ
  noncircular : ¬ CircularInterval (order r) (arc r)
  dense : 4*(order r)<15*r
  not_original_order : ∀ k : ℕ, order r ≠ 3*k+1

theorem thomasse_counterexample (r : ℕ) (hr : 3≤r) : Counterexample r := by
  refine ⟨by change Fintype.card (ZMod (order r))=order r; exact ZMod.card _,fun a=>(directed_regular r hr a).1,
    fun a=>(directed_regular r hr a).2,maximal r hr,prime r hr,not_circular r hr,?_,?_⟩
  · unfold order; omega
  · intro k
    unfold order
    omega

theorem thomasse_no_threshold_below_one_third (c : ℝ) (hc : c<(1:ℝ)/3) :
    ∃ r : ℕ, Counterexample r ∧ c<(r:ℝ)/(order r:ℝ) ∧ (r:ℝ)/(order r:ℝ)<1/3 := by
  obtain ⟨r,hr,hd⟩ := densities_approach c hc
  refine ⟨r,thomasse_counterexample r hr,hd,?_⟩
  have hn : 0<(order r:ℝ) := by unfold order; positivity
  exact (div_lt_div_iff₀ hn (by norm_num)).2 (by unfold order; push_cast; linarith)

#print axioms thomasse_counterexample
#print axioms thomasse_no_threshold_below_one_third
end OSP.Thomasse
