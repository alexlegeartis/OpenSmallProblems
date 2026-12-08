import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace OSP.Chaos
open Set Filter Real
open scoped Topology
noncomputable section

lemma logAbsorb (ρ : ℝ) (hρ : 0<ρ) :
    ∀ᶠ c : ℝ in atTop, 0<log c ∧ log c ≤ c^ρ / ρ := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
  exact ⟨log_pos hc,log_le_rpow_div (by linarith) hρ⟩

lemma largeCostsKill (α ε : ℝ) (he : α<ε) (C : ℝ) (hC : 0<C) :
    ∀ᶠ c : ℝ in atTop, C*c^(1-ε)≤c^(1-α)/2 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop (2*C))]
    with c hc h
  have hp : 0<c := by linarith
  have hprod := mul_le_mul_of_nonneg_right h (rpow_nonneg hp.le (1-ε))
  rw [←rpow_add hp,show ε-α+(1-ε)=1-α by ring] at hprod
  linarith

lemma exponential_bound_from_Pell (η C : ℝ) (hη : 0<η) (hη' : η<1/4) (hC : 0<C) :
    ∀ᶠ c : ℝ in atTop, ∀ v : ℝ, 1≤v → v≤2*c →
      exp ((1/4-η)*(4*log v)) ≤ c^(1-η)/(C*log c) := by
  have hp : 0<1-4*η := by linarith
  have hq : 0<η := hη
  have hR : 0<C/η := div_pos hC hη
  have hav : 0 < (2:ℝ)^(1-4*η) := rpow_pos_of_pos (by norm_num) _
  filter_upwards [eventually_gt_atTop (1:ℝ), logAbsorb η hη,
    (tendsto_rpow_atTop (show 0<2*η by positivity)).eventually
      (eventually_ge_atTop ((C/η)*(2:ℝ)^(1-4*η)))]
    with c hc hlog hpow
  intro v hv hvc
  have hc' : 0<c := by linarith
  have hv' : 0<v := by linarith
  have hlog' : 0<C*log c := mul_pos hC hlog.1
  rw [show (1/4-η)*(4*log v)=log v*(1-4*η) by ring,←rpow_def_of_pos hv']
  apply (le_div_iff₀ hlog').2
  calc
    v^(1-4*η)*(C*log c) ≤ (2*c)^(1-4*η)*(C*(c^η/η)) := by
      exact mul_le_mul (rpow_le_rpow hv'.le hvc hp.le)
        (mul_le_mul_of_nonneg_left hlog.2 hC.le) hlog'.le (rpow_nonneg (by positivity) _)
    _ = ((C/η)*(2:ℝ)^(1-4*η))*c^(1-3*η) := by
      rw [mul_rpow (by positivity : (0:ℝ)≤2) hc'.le]
      have he : (1-4*η)+η=1-3*η := by ring
      rw [←he,rpow_add hc']
      ring
    _ ≤ c^(1-η) := by
      have hh := mul_le_mul_of_nonneg_right hpow (rpow_nonneg hc'.le (1-3*η))
      rw [←rpow_add hc',show 2*η+(1-3*η)=1-η by ring] at hh
      exact hh

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma fibers_bound_real (G : Finset α) (f : α→β) (B : ℝ)
    (h : ∀ b∈G.image f, ((G.filter (fun x => f x=b)).card:ℝ)≤B) :
    (G.card:ℝ)≤(G.image f).card*B := by
  have h' : G.card = ∑ b∈G.image f, (G.filter (fun x => f x=b)).card := by
    have hf : (G.filter (fun a => f a ∈ G.image f)) = G := Finset.filter_true_of_mem (fun a ha => Finset.mem_image_of_mem f ha)
    rw [Finset.sum_card_fiberwise_eq_card_filter, hf]
  rw [h']
  push_cast
  simpa using Finset.sum_le_sum h

#print axioms exponential_bound_from_Pell
end
end OSP.Chaos
