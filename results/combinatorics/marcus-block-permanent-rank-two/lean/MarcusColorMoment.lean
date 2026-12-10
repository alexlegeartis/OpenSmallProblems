import MarcusMoments
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace OSP.MarcusColorMoment
noncomputable section

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def Part (s : α → κ) (j : κ) := {i : α // s i = j}

instance (s : α → κ) (j : κ) : Fintype (Part s j) :=
  inferInstanceAs (Fintype {i : α // s i = j})

def Fiber (s t : α → κ) := {e : Equiv.Perm α // ∀ i, t (e i) = s i}
instance (s t : α → κ) : Fintype (Fiber s t) := by
  classical
  unfold Fiber
  infer_instance

def join (s t : α → κ) (p : ∀ j, Part s j ≃ Part t j) : Equiv.Perm α :=
  (Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaFiberEquiv t))

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
theorem join_apply (s t : α → κ) (p : ∀ j, Part s j ≃ Part t j) (i : α) :
    join s t p i = (p (s i) ⟨i,rfl⟩).val := rfl

def split (s t : α → κ) (e : Fiber s t) (j : κ) : Part s j ≃ Part t j :=
  e.1.subtypeEquiv (fun i => by
    change s i = j ↔ t (e.1 i) = j
    rw [e.2 i])

def fiberEquiv (s t : α → κ) : Fiber s t ≃ (∀ j, Part s j ≃ Part t j) where
  toFun := split s t
  invFun p := ⟨join s t p, fun i => by
    rw [join_apply]
    exact (p (s i) ⟨i,rfl⟩).2⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rw [join_apply]
    rfl
  right_inv p := by
    funext j
    ext i
    apply Subtype.ext
    change join s t p i.val = (p j i).val
    rcases i with ⟨i,hi⟩
    change s i = j at hi
    subst j
    exact join_apply s t p i

def profile (s : α → κ) (j : κ) : ℕ := Fintype.card (Part s j)
def weight (s : α → κ) : ℕ := ∏ j, (profile s j).factorial

theorem fiber_card (s t : α → κ) :
    Fintype.card (Fiber s t) = if profile s = profile t then weight s else 0 := by
  classical
  split_ifs with h
  · rw [Fintype.card_congr (fiberEquiv s t),Fintype.card_pi,weight]
    apply Finset.prod_congr rfl
    intro j hj
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h j))
  · have : IsEmpty (Fiber s t) := ⟨fun e => h (funext fun j => Fintype.card_congr (split s t e j))⟩
    exact Fintype.card_eq_zero

variable {R : Type*} [CommSemiring R]

def term (a : α → κ → R) (s : α → κ) : R := ∏ i, a i (s i)

theorem color_perm_expansion (a b : α → κ → R) :
    (∑ e : Equiv.Perm α, ∏ i, ∑ j : κ, a i j * b (e i) j) =
      ∑ s : α → κ, ∑ t : α → κ,
        (if profile s = profile t then weight s else 0) • (term a s * term b t) := by
  classical
  calc
    _ = ∑ e : Equiv.Perm α, ∑ s : α → κ, term a s * term b (s ∘ e.symm) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [term,Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv e _ _ (by intro i; simp)
    _ = ∑ s : α → κ, ∑ e : Equiv.Perm α, term a s * term b (s ∘ e.symm) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_fiberwise Finset.univ (fun e : Equiv.Perm α => s ∘ e.symm)
        (fun e => term a s * term b (s ∘ e.symm))]
      apply Finset.sum_congr rfl
      intro t ht
      calc
        _ = ∑ _ ∈ (Finset.univ : Finset (Equiv.Perm α)).filter (fun e => s ∘ e.symm=t),
          term a s * term b t := by
            apply Finset.sum_congr rfl
            intro e he
            rw [(Finset.mem_filter.mp he).2]
        _ = _ := by
          rw [Finset.sum_const]
          congr 1
          let E : ((Finset.univ : Finset (Equiv.Perm α)).filter (fun e => s ∘ e.symm=t)) ≃ Fiber s t :=
            Equiv.subtypeEquivRight fun e => by
              simp only [Finset.mem_filter,Finset.mem_univ,true_and]
              constructor
              · intro H i
                rw [← H]
                simp
              · intro H
                funext i
                simpa using (H (e.symm i)).symm
          rw [← Fintype.card_coe,Fintype.card_congr E,fiber_card]

#print axioms color_perm_expansion
end
end OSP.MarcusColorMoment
