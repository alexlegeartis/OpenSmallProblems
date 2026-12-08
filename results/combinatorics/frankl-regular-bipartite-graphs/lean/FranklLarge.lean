import FranklAverage
import FranklCounts

open Finset Filter
namespace OSP.Frankl

theorem large_exact_types {P I β : Type*} [Fintype P] [Fintype I] [Fintype β]
    (q : P→β→ℚ) (hq : ∀ p b,0<q p b) (hn : ∀ p,∑ b,q p b=1)
    (t : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (k : ℕ) (m : P→β→ℕ), 0<k ∧ (∀ p,∑ b,m p b=k) ∧
      (∀ p b,(m p b:ℚ)=(k:ℚ)*q p b) ∧ (∀ p b,t≤m p b) ∧
      ((2*Fintype.card P*Fintype.card I:ℝ)*
          ((k:ℝ)+1)^(Fintype.card β*Fintype.card P))*Real.exp (-(k:ℝ)*η^2/4) ≤ η := by
  obtain ⟨M,hM,hex⟩ := exact_counts_joint q (fun p b=>(hq p b).le) hn
  have hLarge : ∀ᶠ k : ℕ in atTop, ∀ p b, (t:ℚ)≤(k:ℚ)*q p b := by
    apply eventually_all.2
    intro p
    apply eventually_all.2
    intro b
    have ht : Tendsto (fun k : ℕ=>(q p b)*(k:ℚ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (hq p b)
    filter_upwards [ht.eventually (eventually_ge_atTop (t:ℚ))] with k hk
    simpa [mul_comm] using hk
  have hD := eventually_poly_mul_exp_small
    (Fintype.card β*Fintype.card P) (a:=η^2/4) (by positivity) hη
    (2*Fintype.card P*Fintype.card I:ℝ)
  have hD' : ∀ᶠ k : ℕ in atTop,
      ((2*Fintype.card P*Fintype.card I:ℝ)*
        ((k:ℝ)+1)^(Fintype.card β*Fintype.card P))*Real.exp (-(k:ℝ)*η^2/4) ≤ η := by
    filter_upwards [hD] with k hk
    have he : -(η^2/4)*(k:ℝ)=-(k:ℝ)*η^2/4 := by ring
    exact (he ▸ hk).le
  have hMul : Tendsto (fun n : ℕ=> M*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn'
    exact hn'.trans (by nlinarith)
  obtain ⟨n,hk,hMlarge,hMass⟩ :=
    (hMul.eventually ((eventually_gt_atTop (0:ℕ)).and (hLarge.and hD'))).exists
  obtain ⟨m,hm,hcast⟩ := hex n
  refine ⟨M*n,m,hk,hm,hcast,fun p b=>?_,hMass⟩
  have hh := hMlarge p b
  rw [← hcast] at hh
  exact_mod_cast hh

#print axioms large_exact_types
end OSP.Frankl
