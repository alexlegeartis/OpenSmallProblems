import FranklTypes
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

open Finset Function
open scoped BigOperators Nat
namespace OSP.Frankl
noncomputable section

def typeWords {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β] (m : β→ℕ) :
    Finset (I→β) := by classical exact univ.filter (ExactType m)

@[simp] theorem mem_typeWords {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (m : β→ℕ) (w : I→β) : w∈typeWords m ↔ ExactType m w := by
  classical
  simp [typeWords]

private def fiberPermEquiv {I β : Type*} (v w : I→β) :
    {σ : Equiv.Perm I // w ∘ σ = v} ≃ (∀ b : β, {x // v x=b} ≃ {x // w x=b}) where
  toFun σ b :=
    { toFun x := ⟨σ.val x,by
        have he := congrFun σ.property x.val
        exact he.trans x.property⟩
      invFun y := ⟨σ.val.symm y,by
        have he := congrFun σ.property (σ.val.symm y.val)
        change w (σ.val (σ.val.symm y.val)) = _ at he
        rw [σ.val.apply_symm_apply] at he
        exact he.symm.trans y.property⟩
      left_inv x := Subtype.ext (σ.val.symm_apply_apply x.val)
      right_inv y := Subtype.ext (σ.val.apply_symm_apply y.val) }
  invFun E := ⟨Equiv.ofFiberEquiv E,funext (Equiv.ofFiberEquiv_map E)⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv E := by
    funext b
    ext x
    have hp : (⟨v x.val,x.val,rfl⟩ : Σ b, {x // v x=b}) = ⟨b,x⟩ := by
      obtain ⟨y,hy⟩ := x
      cases hy
      rfl
    change ((E (v x.val)) ⟨x.val,rfl⟩).val = (E b x).val
    exact congrArg (fun z : Σ b, {x // v x=b} => (E z.1 z.2).val) hp

theorem exactType_card_mul_factorials {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (m : β→ℕ) (hm : (∑ b, m b)=Fintype.card I) :
    (typeWords (I:=I) m).card * (∏ b, (m b)!) = (Fintype.card I)! := by
  classical
  obtain ⟨w,hw⟩ := exactType_nonempty m hm
  let Φ : Equiv.Perm I → (I→β) := fun σ => w ∘ σ
  let W : Finset (I→β) := typeWords m
  have hto (σ : Equiv.Perm I) (hσ : σ ∈ (univ : Finset (Equiv.Perm I))) : Φ σ∈W :=
    (mem_typeWords m _).mpr (fun b => (histogram_perm w σ b).trans (hw b))
  have hF := card_eq_sum_card_fiberwise (s:=univ) (t:=W) (f:=Φ) hto
  have hsize (v : I→β) (hv : v∈W) :
      (univ.filter fun σ => Φ σ=v).card = ∏ b, (m b)! := by
    have hv' := (mem_typeWords m v).mp hv
    have hB (b : β) : Fintype.card {x // v x=b} = Fintype.card {x // w x=b} := by
      rw [← histogram_eq_fiber,← histogram_eq_fiber,hv' b,hw b]
    let e (b : β) : {x // w x=b} ≃ {x // v x=b} := Fintype.equivOfCardEq (hB b).symm
    have hF (b : β) : Fintype.card ({x // v x=b} ≃ {x // w x=b}) = (m b)! := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl {x // v x=b}) (e b)),Fintype.card_perm,
        ← histogram_eq_fiber,hv' b]
    rw [← Fintype.card_subtype, Fintype.card_congr (fiberPermEquiv v w), Fintype.card_pi]
    exact prod_congr rfl (fun b _ => hF b)
  rw [sum_congr rfl hsize,sum_const,smul_eq_mul,card_univ,Fintype.card_perm] at hF
  exact hF.symm

#print axioms exactType_card_mul_factorials
end
end OSP.Frankl
