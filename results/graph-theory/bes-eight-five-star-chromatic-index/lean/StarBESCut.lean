import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin
namespace OSP.StarBES
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
def cut (E : Finset (V × V)) (f : V → Bool) : Finset (V × V) :=
  E.filter fun uv => f uv.1 ≠ f uv.2

def flipAt (u : V) : (V → Bool) ≃ (V → Bool) where
  toFun f x := if x=u then !f x else f x
  invFun f x := if x=u then !f x else f x
  left_inv f := by funext x; by_cases h : x=u <;> simp [h]
  right_inv f := by funext x; by_cases h : x=u <;> simp [h]

theorem cut_average_edge {u v : V} (hne : u≠v) :
    2 * (∑ f : V → Bool, if f u ≠ f v then (1:ℕ) else 0) = Fintype.card (V → Bool) := by
  let I (f : V → Bool) : ℕ := if f u ≠ f v then 1 else 0
  change 2 * (∑ f, I f) = _
  have hs : (∑ f, I (flipAt u f)) = ∑ f, I f := Equiv.sum_comp (flipAt u) I
  rw [two_mul]
  nth_rewrite 1 [← hs]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : V → Bool, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro f _
      unfold I flipAt
      simp only [Equiv.coe_fn_mk, if_neg hne.symm]
      cases f u <;> cases f v <;> decide
    _ = _ := by simp

theorem exists_large_cut (E : Finset (V × V))
    (hloop : ∀ uv ∈ E, uv.1 ≠ uv.2) :
    ∃ f : V → Bool, E.card ≤ 2*(cut E f).card := by
  classical
  have hav : (∑ f : V → Bool, 2 * (cut E f).card) =
      Fintype.card (V → Bool) * E.card := by
    have hc (f : V→Bool) : (cut E f).card = ∑ uv ∈ E, if f uv.1 ≠ f uv.2 then 1 else 0 := by
      exact (Finset.sum_boole (fun uv : V × V => f uv.1 ≠ f uv.2) E).symm
    simp_rw [hc,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ E, Fintype.card (V → Bool) := by
        apply Finset.sum_congr rfl
        intro uv huv
        rw [← Finset.mul_sum, cut_average_edge (hloop uv huv)]
      _ = _ := by simp [Nat.mul_comm]
  by_contra! h
  have hh : (∑ f : V → Bool, 2 * (cut E f).card) <
      ∑ _ : V → Bool, E.card :=
    Finset.sum_lt_sum_of_nonempty (by exact ⟨fun _ => false, mem_univ _⟩) (fun f _ => h f)
  rw [hav] at hh
  simp at hh


def completeEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun uv => uv.1 < uv.2

private theorem product_halves (n : ℕ) : (n/2)*(n-n/2) = n*n/4 := by
  let k := n/2
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have hn : n=2*k := by dsimp [k]; omega
    have hr : n*n=4*(k*k) := by rw [hn]; ring
    have hs : n-k=k := by omega
    change k*(n-k)=n*n/4
    rw [hr,hs]
    omega
  · have hn : n=2*k+1 := by dsimp [k]; omega
    have hr : n*n=4*(k*(k+1))+1 := by rw [hn]; ring
    have hs : n-k=k+1 := by omega
    change k*(n-k)=n*n/4
    rw [hr,hs]
    omega

theorem balanced_complete_cut (n : ℕ) : ∃ f : Fin n → Bool,
    (cut (completeEdges n) f).card = n*n/4 := by
  by_cases hn : n=0
  · subst n
    exact ⟨fun _ => false, by simp [cut]⟩
  let k : Fin n := ⟨n/2, by omega⟩
  let f : Fin n → Bool := fun i => decide (i < k)
  refine ⟨f,?_⟩
  have he : cut (completeEdges n) f = (Finset.Iio k).product (Finset.Ici k) := by
    ext uv
    rcases uv with ⟨u,v⟩
    simp only [cut,completeEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hu : u < k <;> by_cases hv : v < k <;> simp [f,hu,hv] <;> omega
  rw [he]
  change ((Finset.Iio k) ×ˢ (Finset.Ici k)).card = _
  rw [Finset.card_product,Fin.card_Iio,Fin.card_Ici]
  exact product_halves n

#print axioms exists_large_cut
#print axioms balanced_complete_cut
end
end OSP.StarBES
