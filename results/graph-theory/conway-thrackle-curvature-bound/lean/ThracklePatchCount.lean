import ThracklePatchEuler
import ThrackleCharges

namespace OSP.Thrackle
open scoped BigOperators

section Patch
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
  [DecidableEq V] [DecidableEq E] [DecidableEq T]

def boundaryEdges (side : T → Fin 3 → E) : Finset E :=
  Finset.univ.filter (fun e => (SideFiber side e).card = 1)

theorem side_count_with_boundary (side : T → Fin 3 → E)
    (hcard : ∀ e, (SideFiber side e).card = 1 ∨ (SideFiber side e).card = 2) :
    2 * Fintype.card E = 3*Fintype.card T + (boundaryEdges side).card := by
  let nd := (boundaryEdges side).card
  have hs : (∑ e : E, (SideFiber side e).card) = 3 * Fintype.card T := by
    have h : (∑ e : E, ∑ a ∈ SideFiber side e, (1 : ℕ)) =
        ∑ a : T × Fin 3, (1 : ℕ) :=
      Finset.sum_fiberwise Finset.univ (fun a : T × Fin 3 => side a.1 a.2) fun _ => 1
    simpa [Fintype.card_prod,mul_comm] using h
  have hsum (e : E) : (SideFiber side e).card + (if e ∈ boundaryEdges side then 1 else 0) = 2 := by
    rcases hcard e with h | h <;> simp [boundaryEdges,h]
  have h := congrArg (fun f : E → ℕ => ∑ e, f e) (funext hsum)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [hs] at h
  have hg : (∑ e : E, if e ∈ boundaryEdges side then 1 else 0) = nd := by
    change (∑ e : E, if e ∈ boundaryEdges side then (1 : ℕ) else 0) = _
    rw [← Finset.sum_filter]
    simp [nd,Finset.filter_mem_eq_inter]
  change 3 * Fintype.card T +
    (∑ e : E, if e ∈ boundaryEdges side then (1 : ℕ) else 0) = Fintype.card E * 2 at h
  rw [hg] at h
  exact (Nat.mul_comm _ _).trans h.symm

theorem faceBoundary_one_is_boundary (side : T → Fin 3 → E)
    (hcard : ∀ e, (SideFiber side e).card = 1 ∨ (SideFiber side e).card = 2) :
    faceBoundary side (fun _ => 1) = fun e => if e ∈ boundaryEdges side then 1 else 0 := by
  ext e
  rw [faceBoundary_asFiber]
  rcases hcard e with h | h <;> simp [boundaryEdges,h] <;> decide

theorem boundary_ge_three (l r : E → V) (side : T → Fin 3 → E) (corner : T → Fin 3 → V)
    (hend : ∀ t k, (l (side t k) = corner t k ∧ r (side t k) = corner t (k+1)) ∨
      (r (side t k) = corner t k ∧ l (side t k) = corner t (k+1)))
    (hcard : ∀ e, (SideFiber side e).card = 1 ∨ (SideFiber side e).card = 2)
    (hnoloop : ∀ e ∈ boundaryEdges side, l e ≠ r e)
    (huniq : ∀ u ∈ boundaryEdges side, ∀ v ∈ boundaryEdges side,
      ({l u,r u} : Finset V) = {l v,r v} → u = v)
    (hne : (boundaryEdges side).Nonempty) :
    3 ≤ (boundaryEdges side).card := by
  have hcyc := boundary_composition_zero l r side corner hend (fun _ => 1)
  rw [faceBoundary_one_is_boundary side hcard] at hcyc
  have hSum : (∑ e ∈ boundaryEdges side, (unit (l e) + unit (r e))) = 0 := by
    have haux (e : E) : ((if e ∈ boundaryEdges side then 1 else 0) : F₂) •
      (unit (l e) + unit (r e)) = if e ∈ boundaryEdges side then unit (l e) + unit (r e) else 0 := by
      split <;> simp
    simp only [edgeBoundary,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,haux] at hcyc
    rw [← Finset.sum_filter] at hcyc
    simpa [Finset.filter_mem_eq_inter] using hcyc
  have hEval (e : E) (he : e ∈ boundaryEdges side) (v : V) :
      (unit (l e) + unit (r e)) v = if v ∈ ({l e,r e} : Finset V) then 1 else 0 := by
    by_cases h1 : v = l e
    · have h2 : v ≠ r e := h1.symm ▸ hnoloop e he
      simp [unit,Pi.single_apply,h1,h2,hnoloop e he]
    · by_cases h2 : v = r e <;> simp [unit,Pi.single_apply,h1,h2,hnoloop e he]
  rcases (show (boundaryEdges side).card = 1 ∨ (boundaryEdges side).card = 2 ∨
      3 ≤ (boundaryEdges side).card by have := Finset.Nonempty.card_pos hne; omega) with h | h | h
  · obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
    have hem : e ∈ boundaryEdges side := by simp [he]
    rw [he,Finset.sum_singleton] at hSum
    have h0 := congrFun hSum (l e)
    rw [hEval e hem] at h0
    simp at h0
  · obtain ⟨e,f,hef,he⟩ := Finset.card_eq_two.mp h
    have hem : e ∈ boundaryEdges side := by simp [he]
    have hfm : f ∈ boundaryEdges side := by simp [he]
    have hxor (v : V) :
      (if v ∈ ({l e,r e} : Finset V) then 1 else 0 : F₂) +
        (if v ∈ ({l f,r f} : Finset V) then 1 else 0 : F₂) = 0 := by
      rw [he,Finset.sum_insert (by simp [hef]),Finset.sum_singleton] at hSum
      have heq := congrFun hSum v
      change (unit (l e)+unit (r e)) v + (unit (l f)+unit (r f)) v = 0 at heq
      rwa [hEval e hem,hEval f hfm] at heq
    have hSets : ({l e,r e} : Finset V) = {l f,r f} := by
      ext v
      have hv := hxor v
      by_cases he' : v ∈ ({l e,r e} : Finset V) <;>
        by_cases hf' : v ∈ ({l f,r f} : Finset V) <;> simp [he',hf'] at *
    exact False.elim (hef (huniq e hem f hfm hSets))
  · exact h

theorem component_patch_count (l r : E → V) (side : T → Fin 3 → E)
    (corner : T → Fin 3 → V)
    (hend : ∀ t k, (l (side t k) = corner t k ∧ r (side t k) = corner t (k+1)) ∨
      (r (side t k) = corner t k ∧ l (side t k) = corner t (k+1)))
    (hcard : ∀ e, (SideFiber side e).card = 1 ∨ (SideFiber side e).card = 2)
    (hnoloop : ∀ e ∈ boundaryEdges side, l e ≠ r e)
    (huniq : ∀ u ∈ boundaryEdges side, ∀ v ∈ boundaryEdges side,
      ({l u,r u} : Finset V) = {l v,r v} → u = v)
    (runSlot : (T × Fin 3) × Fin 2 ↪ V × Fin 8)
    (v₀ : V) (hV : ∀ v, Relation.ReflTransGen (EdgeAdjacent l r) v₀ v)
    (t₀ : T) (e₀ : E) (i₀ : Fin 3) (hb : SideFiber side e₀ = {(t₀,i₀)})
    (hT : ∀ t, Relation.ReflTransGen (DualAdjacent side) t₀ t) :
    Fintype.card T ≤ 3*(boundaryEdges side).card := by
  have hb' : (boundaryEdges side).Nonempty := ⟨e₀,by simp [boundaryEdges,hb]⟩
  have hB := boundary_ge_three l r side corner hend hcard hnoloop huniq hb'
  have hE := patch_euler_of_boundary l r side corner hend v₀ hV t₀ e₀ i₀ hb hT
  have hSide := side_count_with_boundary side hcard
  have hV' := Fintype.card_le_of_injective _ runSlot.injective
  simp only [Fintype.card_prod,Fintype.card_fin] at hV'
  exact patch_triangle_combinatorial (Fintype.card T) (Fintype.card V) (Fintype.card E)
    (boundaryEdges side).card hB (by omega) hSide (by omega)

#print axioms component_patch_count
end Patch
end OSP.Thrackle
