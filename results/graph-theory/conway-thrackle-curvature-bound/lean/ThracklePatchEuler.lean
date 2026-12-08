import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OSP.Thrackle
open scoped BigOperators
abbrev F₂ := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Boundary
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
  [DecidableEq V] [DecidableEq E] [DecidableEq T]

noncomputable def unit (v : V) : V → F₂ := Pi.single v 1

lemma unit_add_self (v : V) : unit v + unit v = 0 := by
  ext w
  by_cases h : w = v <;> simp [unit,Pi.single_apply,h] <;> decide

noncomputable def edgeBoundary (left right : E → V) :
    (E → F₂) →ₗ[F₂] (V → F₂) :=
  ∑ e, (LinearMap.proj e).smulRight (unit (left e) + unit (right e))

noncomputable def faceBoundary (side : T → Fin 3 → E) :
    (T → F₂) →ₗ[F₂] (E → F₂) :=
  ∑ t, (LinearMap.proj t).smulRight (∑ k, unit (side t k))

lemma edgeBoundary_unit (l r : E → V) (e : E) :
    edgeBoundary l r (unit e) = unit (l e) + unit (r e) := by
  simp only [edgeBoundary,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,unit,Pi.single_apply]
  rw [Finset.sum_eq_single e]
  · simp
  · intro x _ h
    simp [h]
  · simp

lemma faceBoundary_apply (side : T → Fin 3 → E) (x : T → F₂) (h : E) :
    faceBoundary side x h = ∑ t, ∑ k, if h = side t k then x t else 0 := by
  simp [faceBoundary,unit,Pi.single_apply,Finset.smul_sum, smul_ite]

theorem boundary_composition_zero
    (l r : E → V) (side : T → Fin 3 → E) (corner : T → Fin 3 → V)
    (hend : ∀ t k, (l (side t k) = corner t k ∧ r (side t k) = corner t (k+1)) ∨
      (r (side t k) = corner t k ∧ l (side t k) = corner t (k+1)))
    (x : T → F₂) :
    edgeBoundary l r (faceBoundary side x) = 0 := by
  simp only [faceBoundary, LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_sum,map_smul,edgeBoundary_unit]
  apply Finset.sum_eq_zero
  intro t _
  have hs (k : Fin 3) : unit (l (side t k)) + unit (r (side t k)) =
      unit (corner t k) + unit (corner t (k+1)) := by
    rcases hend t k with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
    · rw [ha,hb,add_comm]
  simp_rw [hs]
  rw [Fin.sum_univ_three]
  change x t • ((unit (corner t 0) + unit (corner t 1)) +
      (unit (corner t 1) + unit (corner t 2)) +
      (unit (corner t 2) + unit (corner t 0))) = 0
  have he : ((unit (corner t 0) + unit (corner t 1)) +
      (unit (corner t 1) + unit (corner t 2)) +
      (unit (corner t 2) + unit (corner t 0))) =
      (unit (corner t 0) + unit (corner t 0)) +
      (unit (corner t 1) + unit (corner t 1)) +
      (unit (corner t 2) + unit (corner t 2)) := by ac_rfl
  rw [he,unit_add_self,unit_add_self,unit_add_self]
  simp

def EdgeAdjacent (l r : E → V) (x y : V) : Prop :=
  ∃ e, (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

theorem vertex_dimension_lower
    (l r : E → V) (v₀ : V)
    (hconn : ∀ v, Relation.ReflTransGen (EdgeAdjacent l r) v₀ v) :
    Fintype.card V ≤ Module.finrank F₂ (edgeBoundary l r).range + 1 := by
  have hrange : ∀ v, unit v₀ + unit v ∈ (edgeBoundary l r).range := by
    intro v
    induction hconn v with
    | refl =>
      rw [unit_add_self]
      exact Submodule.zero_mem _
    | tail hv step ih =>
      rcases step with ⟨e,ha | ha⟩
      · have hh : unit (l e) + unit (r e) ∈ (edgeBoundary l r).range :=
          ⟨unit e,edgeBoundary_unit l r e⟩
        rw [ha.1,ha.2] at hh
        have h' := Submodule.add_mem _ ih hh
        rw [← add_assoc,add_assoc (unit v₀),unit_add_self,add_zero] at h' 
        exact h'
      · have hh : unit (l e) + unit (r e) ∈ (edgeBoundary l r).range :=
          ⟨unit e,edgeBoundary_unit l r e⟩
        rw [ha.1,ha.2,add_comm] at hh
        have h' := Submodule.add_mem _ ih hh
        rw [← add_assoc,add_assoc (unit v₀),unit_add_self,add_zero] at h' 
        exact h'
  let V' := {v : V // v ≠ v₀}
  let L : (V' → F₂) →ₗ[F₂] (V → F₂) :=
    ∑ v, (LinearMap.proj v).smulRight (unit v₀ + unit v.val)
  have hL (f : V' → F₂) : L f ∈ (edgeBoundary l r).range := by
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hrange v.val)
  let L' : (V' → F₂) →ₗ[F₂] (edgeBoundary l r).range := L.codRestrict _ hL
  have hEval (f : V' → F₂) (v : V') : L f v.val = f v := by
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      Finset.sum_apply,Pi.smul_apply,Pi.add_apply,unit,Pi.single_eq_of_ne v.property,
      zero_add,Pi.single_apply]
    have conv (x : V') : (v.val = x.val) ↔ v = x :=
      ⟨Subtype.ext, congrArg Subtype.val⟩
    simp_rw [conv]
    simp
  have hLinj : Function.Injective L' := by
    intro f g he
    funext i
    exact (hEval f i).symm.trans ((congrArg (fun z => z.val i.val) he).trans (hEval g i))
  have hd := LinearMap.finrank_le_finrank_of_injective hLinj
  rw [Module.finrank_pi,Fintype.card_subtype_compl] at hd
  have hone : Fintype.card {v : V // v = v₀} = 1 := by
    simp [Fintype.card_subtype_eq]
  rw [hone] at hd
  omega

/-- A boundary edge occurs once; internal edges occur once in each of two faces.
    The vertices of the dual graph are triangles. -/
def SideFiber (side : T → Fin 3 → E) (e : E) : Finset (T × Fin 3) :=
  Finset.univ.filter (fun a => side a.1 a.2 = e)

def DualAdjacent (side : T → Fin 3 → E) (t u : T) : Prop :=
  ∃ e i j, t ≠ u ∧ SideFiber side e = {(t,i),(u,j)}

lemma faceBoundary_asFiber (side : T → Fin 3 → E) (x : T → F₂) (e : E) :
    faceBoundary side x e = ∑ a ∈ SideFiber side e, x a.1 := by
  rw [faceBoundary_apply]
  rw [SideFiber,Finset.sum_filter,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by simp [eq_comm]

theorem faceBoundary_injective_of_boundary (side : T → Fin 3 → E) (t₀ : T)
    (e₀ : E) (i₀ : Fin 3) (hb : SideFiber side e₀ = {(t₀,i₀)})
    (hconn : ∀ t, Relation.ReflTransGen (DualAdjacent side) t₀ t) :
    Function.Injective (faceBoundary side) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : faceBoundary side x = 0 := LinearMap.mem_ker.mp hx
  have z (e : E) : (∑ a ∈ SideFiber side e, x a.1) = 0 := by
    rw [← faceBoundary_asFiber,hx']
    rfl
  have hz : ∀ t, x t = 0 := by
    intro t
    induction hconn t with
    | refl => simpa [hb] using z e₀
    | @tail b c _ hstep ih =>
      obtain ⟨e,i,j,hn,he⟩ := hstep
      have he' : (b,i) ∉ ({(c,j)} : Finset (T × Fin 3)) := by
        simp [Prod.ext_iff,hn]
      have hh := z e
      rw [he, Finset.sum_insert he',Finset.sum_singleton,ih,zero_add] at hh
      exact hh
  ext t
  exact hz t

theorem patch_euler_of_boundary (l r : E → V) (side : T → Fin 3 → E)
    (corner : T → Fin 3 → V)
    (hend : ∀ t k, (l (side t k) = corner t k ∧ r (side t k) = corner t (k+1)) ∨
      (r (side t k) = corner t k ∧ l (side t k) = corner t (k+1)))
    (v₀ : V) (hV : ∀ v, Relation.ReflTransGen (EdgeAdjacent l r) v₀ v)
    (t₀ : T) (e₀ : E) (i₀ : Fin 3) (hb : SideFiber side e₀ = {(t₀,i₀)})
    (hT : ∀ t, Relation.ReflTransGen (DualAdjacent side) t₀ t) :
    Fintype.card V + Fintype.card T ≤ Fintype.card E + 1 := by
  have hf := faceBoundary_injective_of_boundary side t₀ e₀ i₀ hb hT
  have hr : (faceBoundary side).range ≤ (edgeBoundary l r).ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (boundary_composition_zero l r side corner hend x)
  have h1 := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hf,Module.finrank_pi] at h1
  have h2 := vertex_dimension_lower l r v₀ hV
  have h3 := LinearMap.finrank_range_add_finrank_ker (K := F₂) (edgeBoundary l r)
  rw [Module.finrank_pi] at h3
  omega

#print axioms patch_euler_of_boundary

end Boundary
end OSP.Thrackle
