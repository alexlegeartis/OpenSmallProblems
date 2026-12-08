import FranklWeights
import Mathlib.Analysis.SpecialFunctions.Exp

open Finset Filter
open scoped Topology
namespace OSP.Frankl

theorem weighted_union_finite {X J : Type*} [Fintype X] [Fintype J]
    (m : X→ℚ) (hm : ∀ x,0≤m x) (E : J→X→Prop) :
    (by classical exact ∑ x∈univ.filter (fun x=>∃ i,E i x),m x) ≤
      ∑ i, (by classical exact ∑ x∈univ.filter (E i),m x) := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i,E i x
  · obtain ⟨j,hj⟩ := h
    rw [if_pos ⟨j,hj⟩]
    exact (show m x = (if E j x then m x else 0) from by simp [hj]).le.trans
      (single_le_sum (f:=fun i=>if E i x then m x else 0) (fun i _ => by split <;> simp [hm]) (mem_univ j))
  · rw [if_neg h]
    exact sum_nonneg (fun j _ => by split <;> simp [hm])

theorem product_error {J : Type*} (s : Finset J) (f g : J→ℝ) {η : ℝ} (hη : 0≤η)
    (hf : ∀ j∈s, f j∈Set.Icc 0 1) (hg : ∀ j∈s,g j∈Set.Icc 0 1)
    (hd : ∀ j∈s,|f j-g j|≤η) :
    |(∏ j∈s,f j)-(∏ j∈s,g j)|≤(s.card:ℝ)*η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha IH =>
    have hfs : ∀ j∈s,f j∈Set.Icc 0 1 := fun j hj=>hf j (mem_insert_of_mem hj)
    have hgs : ∀ j∈s,g j∈Set.Icc 0 1 := fun j hj=>hg j (mem_insert_of_mem hj)
    have he := IH hfs hgs (fun j hj=>hd j (mem_insert_of_mem hj))
    have hfa := hf a (mem_insert_self ..)
    have hda := hd a (mem_insert_self ..)
    have hgp : (∏ j∈s,g j)∈Set.Icc 0 1 :=
      ⟨prod_nonneg (fun j hj=>(hgs j hj).1),prod_le_one (fun j hj=>(hgs j hj).1) (fun j hj=>(hgs j hj).2)⟩
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_succ]
    calc
      _ = |f a*((∏ j∈s,f j)-(∏ j∈s,g j))+(f a-g a)*(∏ j∈s,g j)| := by ring_nf
      _ ≤ |f a| * |(∏ j∈s,f j)-(∏ j∈s,g j)| + |f a-g a| * |(∏ j∈s,g j)| := by
        simpa only [abs_mul] using abs_add_le (f a*((∏ j∈s,f j)-(∏ j∈s,g j))) ((f a-g a)*(∏ j∈s,g j))
      _ ≤ _ := by
        rw [abs_of_nonneg hfa.1,abs_of_nonneg hgp.1]
        have h₁ := mul_le_mul hfa.2 he (abs_nonneg _) zero_le_one
        have h₂ := mul_le_mul hda hgp.2 hgp.1 hη
        linarith

theorem lower_mean_from_exception {X : Type*} (U : Finset X) (hU : U.Nonempty)
    (a : X→ℝ) (h0 : ∀ z∈U,0≤a z) {ρ η : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (hBad : (by classical exact ((U.filter (fun z=>a z<ρ)).card:ℝ))/U.card≤η) :
    ρ-η ≤ (∑ z∈U,a z)/U.card := by
  classical
  let B := U.filter fun z=>a z<ρ
  let G := U.filter fun z=>ρ≤a z
  have hU' : (0:ℝ)<U.card := by exact_mod_cast card_pos.mpr hU
  have hUB : B.card+G.card=U.card := by
    simpa [B,G,not_lt] using card_filter_add_card_filter_not (s:=U) (p:=fun z=>a z<ρ)
  have hUB' : (B.card:ℝ)+(G.card:ℝ)=U.card := by exact_mod_cast hUB
  have hG : (G.card:ℝ)*ρ ≤ ∑ z∈U,a z := by
    calc
      _ = ∑ _z∈G,ρ := by simp [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z∈G,a z := sum_le_sum (fun z hz => (mem_filter.mp hz).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z hz _ => h0 z hz)
  have hB : (B.card:ℝ)≤η*U.card := (div_le_iff₀ hU').mp hBad
  apply (le_div_iff₀ hU').mpr
  nlinarith [mul_nonneg (show (0:ℝ)≤B.card by positivity) (sub_nonneg.mpr hρ1)]

theorem eventually_poly_mul_exp_small (d : ℕ) {a η : ℝ} (ha : 0<a) (hη : 0<η) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C*((k:ℝ)+1)^d*Real.exp (-a*(k:ℝ)) < η := by
  have htop : Tendsto (fun k : ℕ=>a*((k:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp htop
  have hh := tendsto_const_nhds.mul (f:=fun _ : ℕ => (C*Real.exp a)/a^d) h
  simp only [mul_zero] at hh
  have e := hh.eventually (gt_mem_nhds hη)
  filter_upwards [e] with k hk
  have ex : -a*((k:ℝ)+1)= -a*(k:ℝ)-a := by ring
  change C*Real.exp a/a^d*((a*((k:ℝ)+1))^d*Real.exp (- (a*((k:ℝ)+1)))) < η at hk
  rw [mul_pow,show -(a*((k:ℝ)+1))= -a*((k:ℝ)+1) by ring,ex,Real.exp_sub] at hk
  have hd : a^d≠0 := (pow_pos ha _).ne'
  have hh : C*Real.exp a/a^d*(a^d*((k:ℝ)+1)^d*
      (Real.exp (-a*(k:ℝ))/Real.exp a)) = C*((k:ℝ)+1)^d*Real.exp (-a*(k:ℝ)) := by
    field_simp [hd,(Real.exp_pos a).ne']
  rwa [hh] at hk

#print axioms lower_mean_from_exception
#print axioms eventually_poly_mul_exp_small
end OSP.Frankl
