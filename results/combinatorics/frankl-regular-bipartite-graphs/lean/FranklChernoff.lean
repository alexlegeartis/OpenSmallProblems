import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset
namespace OSP.Frankl

lemma exp_small_upper {x : ℝ} (h : |x|≤1) :
    Real.exp x ≤ 1+x+x^2 := by
  have hx := Real.abs_exp_sub_one_sub_id_le h
  have hh := (le_abs_self (Real.exp x - 1 - x)).trans hx
  linarith

lemma centered_mgf {β : Type*} [Fintype β]
    (w f : β → ℝ) (hw : ∀ b, 0≤w b) (hm : ∑ b,w b=1)
    (hf : ∀ b, |f b|≤1) (hcenter : ∑ b,w b*f b=0)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    ∑ b, w b * Real.exp (t*f b) ≤ Real.exp (t^2) := by
  classical
  have hpoint (b : β) : Real.exp (t*f b) ≤ 1+t*f b+t^2 := by
    have hh : |t*f b|≤1 := by
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hf b) ht).trans (by simpa using ht')
    have hs : (t*f b)^2≤t^2 := by
      have hp : |t*f b|^2≤(1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hh _
      rw [sq_abs] at hp
      have hq : |f b|^2≤(1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (hf b) _
      rw [sq_abs] at hq
      nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-(f b)^2 by nlinarith)]
    linarith [exp_small_upper hh]
  calc
    _ ≤ ∑ b,w b*(1+t*f b+t^2) :=
      sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hpoint b) (hw b))
    _ = 1+t^2 := by
      have he (b : β) : w b*(1+t*f b+t^2)=w b+t*(w b*f b)+t^2*w b := by ring
      simp only [he,sum_add_distrib,← mul_sum,hm,hcenter,mul_zero,add_zero,mul_one]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (t^2)

def wordMass {β : Type*} [Fintype β] {k : ℕ} (w : β→ℝ) (x : Fin k→β) :=
  ∏ i,w (x i)

lemma word_mgf {β : Type*} [Fintype β] (k : ℕ) (w f : β→ℝ) (t : ℝ) :
    ∑ x : Fin k→β, wordMass w x * Real.exp (t*∑ i,f (x i)) =
      (∑ b,w b*Real.exp (t*f b))^k := by
  classical
  let g := fun (_ : Fin k) (b : β) => w b*Real.exp (t*f b)
  have he := Fintype.prod_sum g
  simp only [g,prod_const,card_univ,Fintype.card_fin,Finset.prod_mul_distrib] at he
  rw [he]
  apply sum_congr rfl
  intro x _
  simp only [wordMass,mul_sum,Real.exp_sum]

theorem word_upper_tail {β : Type*} [Fintype β] [DecidableEq β]
    (k : ℕ) (w f : β→ℝ) (hw : ∀ b, 0≤w b) (hm : ∑ b,w b=1)
    (hf : ∀ b, |f b|≤1) (hcenter : ∑ b,w b*f b=0)
    {ε : ℝ} (he : 0<ε) (he1 : ε≤1) :
    ∑ x ∈ univ.filter (fun x : Fin k→β => (k:ℝ)*ε≤∑ i,f (x i)), wordMass w x
      ≤ Real.exp (-(k:ℝ)*ε^2/4) := by
  classical
  let t := ε/2
  let B : Finset (Fin k→β) := univ.filter (fun x => (k:ℝ)*ε≤∑ i,f (x i))
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := by dsimp [t]; linarith
  have hM := centered_mgf w f hw hm hf hcenter ht ht1
  have hM0 : 0≤∑ b,w b*Real.exp (t*f b) :=
    sum_nonneg (fun b _ => mul_nonneg (hw b) (Real.exp_pos _).le)
  have hmass (x : Fin k→β) : 0≤wordMass w x := prod_nonneg fun j _ => hw (x j)
  have hbound : (∑ x ∈ B, wordMass w x)*Real.exp (t*((k:ℝ)*ε)) ≤
      Real.exp ((k:ℝ)*t^2) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ x ∈ B, wordMass w x * Real.exp (t*∑ i,f (x i)) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 ht)) (hmass x)
      _ ≤ ∑ x, wordMass w x * Real.exp (t*∑ i,f (x i)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hmass x) (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [word_mgf,Real.exp_nat_mul]
        exact pow_le_pow_left₀ hM0 hM k
  have H : (∑ x ∈ B, wordMass w x) ≤ Real.exp ((k:ℝ)*t^2 - t*((k:ℝ)*ε)) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hbound
  convert H using 2
  dsimp [t]
  ring

#print axioms word_upper_tail
end OSP.Frankl
