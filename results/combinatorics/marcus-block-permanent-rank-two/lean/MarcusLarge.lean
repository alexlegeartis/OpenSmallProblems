import MarcusJensen
import MarcusBaseline
import Mathlib.Tactic
open scoped BigOperators
open OSP.MarcusBaseline OSP.MarcusJensen

namespace OSP.MarcusLarge
noncomputable section

def per {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℂ) : ℂ :=
  ∑ e : Equiv.Perm α, ∏ i, A i (e i)

theorem per_norm_bound {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ℂ)
    {c : ℝ} (_hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖per A‖ ≤ fac (Fintype.card α) * c^(Fintype.card α) := by
  classical
  unfold per
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ e : Equiv.Perm α, c^(Fintype.card α) := by
      apply Finset.sum_le_sum
      intro e he
      rw [norm_prod]
      conv_rhs => rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => h i (e i))
    _ = _ := by simp [fac,Fintype.card_perm]

def gram {α : Type*} (a b : α → ℂ) (i j : α) : ℂ :=
  a i*(starRingEnd ℂ) (a j)+b i*(starRingEnd ℂ) (b j)

theorem lame (a b c d : ℂ) :
    Complex.normSq (a*(starRingEnd ℂ) c+b*(starRingEnd ℂ) d) +
      Complex.normSq (a*d-b*c) =
    (Complex.normSq a+Complex.normSq b)*(Complex.normSq c+Complex.normSq d) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem gram_norm_le {α : Type*} (a b : α → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) (i j : α) :
    ‖gram a b i j‖ ≤ 1 := by
  have H := lame (a i) (b i) (a j) (b j)
  rw [hu i, hu j, one_mul] at H
  have HH := Complex.normSq_nonneg (a i*b j-b i*a j)
  have K : ‖gram a b i j‖^2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (le_add_of_nonneg_right HH).trans_eq H
  nlinarith [norm_nonneg (gram a b i j)]

def packets {α β : Type*} [Fintype β] [DecidableEq β] (A : α × β → α × β → ℂ) (i j : α) : ℂ :=
  per (fun t u : β => A (i,t) (j,u))

theorem packets_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α × β → α × β → ℂ) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    (per (packets A)).re ≤ fac (Fintype.card α) * (fac (Fintype.card β))^(Fintype.card α) := by
  refine (Complex.re_le_norm _).trans (per_norm_bound _ (fac_pos _).le ?_)
  intro i j
  simpa [packets] using per_norm_bound (fun t u : β => A (i,t) (j,u)) (zero_le_one' ℝ)
    (fun t u => h (i,t) (j,u))

theorem comparison_large {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b : α × β → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hreg : (4 ≤ Fintype.card α ∧ 3 ≤ Fintype.card β) ∨
      (7 ≤ Fintype.card α ∧ Fintype.card β=2)) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re := by
  let m := Fintype.card α
  let k := Fintype.card β
  have H := gram2_jensen_unit a b hu
  rw [Fintype.card_prod] at H
  have hbase : 1 ≤ base m k := by
    rcases hreg with h|h
    · exact base_all_large m k h.1 h.2
    · have h2 : k=2 := h.2
      rw [h2]
      exact base_all_two m h.1
  have D := hbase.trans (baseline_exp m k)
  have hd : 0 < fac m*(fac k)^m*(Real.exp 1)^(m*k) := by
    positivity [fac_pos m,fac_pos k,Real.exp_pos 1]
  have DD := (le_div_iff₀ hd).mp D
  rw [one_mul] at DD
  have C : fac m*(fac k)^m ≤ fac (m*k+1)*Real.exp (-((m*k:ℕ):ℝ)) := by
    have ep : (Real.exp 1)^(m*k) = Real.exp ((m*k:ℕ):ℝ) := by
      rw [← Real.exp_nat_mul]
      simp
    rw [Real.exp_neg, ← ep, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity [Real.exp_pos 1])).2 DD
  exact (packets_bound _ (gram_norm_le a b hu)).trans (C.trans (by simpa [fac, per, gram, m, k] using H))

def scale {α : Type*} (A : α → α → ℂ) (r c : α → ℂ) (i j : α) : ℂ :=
  r i * A i j * c j

theorem per_scale {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℂ) (r c : α → ℂ) :
    per (scale A r c) = (∏ i,r i)*(∏ i,c i)*per A := by
  classical
  unfold per
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [scale, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp e c]
  ring

theorem packets_scale {α β : Type*} [Fintype β] [DecidableEq β]
    (A : α × β → α × β → ℂ) (r c : α × β → ℂ) :
    packets (scale A r c) =
    scale (packets A) (fun i => ∏ t, r (i,t)) (fun j => ∏ u, c (j,u)) := by
  funext i j
  unfold packets
  rw [show (fun t u : β => scale A r c (i,t) (j,u)) =
      scale (fun t u : β => A (i,t) (j,u)) (fun t => r (i,t)) (fun u => c (j,u)) by rfl,
    per_scale]
  unfold scale
  ring

theorem compare_scale {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α × β → α × β → ℂ) (r : α × β → ℝ)
    (h : (per (packets A)).re ≤ (per A).re) :
    (per (packets (scale A (fun x => (r x:ℂ)) (fun x => (r x:ℂ))))).re ≤
    (per (scale A (fun x => (r x:ℂ)) (fun x => (r x:ℂ)))).re := by
  rw [packets_scale, per_scale, per_scale]
  simp only [← Fintype.prod_prod_type' (fun (i : α) (t : β) => (r (i,t):ℂ))]
  simp only [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)

theorem exists_unit_pair (a b : ℂ) :
    ∃ (r : ℝ) (u v : ℂ), Complex.normSq u+Complex.normSq v=1 ∧ a=(r:ℂ)*u ∧ b=(r:ℂ)*v := by
  let s := Complex.normSq a+Complex.normSq b
  have hn : 0 ≤ s := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  by_cases hs : s=0
  · have ha : a=0 := Complex.normSq_eq_zero.mp (by dsimp [s] at hs; linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b])
    have hb : b=0 := Complex.normSq_eq_zero.mp (by dsimp [s] at hs; linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b])
    exact ⟨0,1,0,by simp [ha,hb]⟩
  let r := Real.sqrt s
  have hr : r ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hn (Ne.symm hs))
  refine ⟨r,a/(r:ℂ),b/(r:ℂ),?_,?_,?_⟩
  · rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, ← add_div, ← pow_two]
    change s/(Real.sqrt s)^2=1
    rw [Real.sq_sqrt hn, div_self hs]
  · field_simp [Complex.ofReal_ne_zero.mpr hr]
  · field_simp [Complex.ofReal_ne_zero.mpr hr]

theorem comparison_large_arbitrary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b : α × β → ℂ)
    (hreg : (4 ≤ Fintype.card α ∧ 3 ≤ Fintype.card β) ∨
      (7 ≤ Fintype.card α ∧ Fintype.card β=2)) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re := by
  choose r u v H using (fun i : α × β => exists_unit_pair (a i) (b i))
  have hs : gram a b = scale (gram u v) (fun x => (r x:ℂ)) (fun x => (r x:ℂ)) := by
    funext i j
    rw [gram, scale, gram, (H i).2.1, (H i).2.2, (H j).2.1, (H j).2.2]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [hs]
  exact compare_scale _ _ (comparison_large u v (fun i => (H i).1) hreg)

#print axioms comparison_large_arbitrary
#print axioms compare_scale
#print axioms comparison_large
#print axioms per_norm_bound
end
end OSP.MarcusLarge
