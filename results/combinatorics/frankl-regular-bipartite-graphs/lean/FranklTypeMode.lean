import FranklMultinomial
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Function
open scoped BigOperators Nat
namespace OSP.Frankl
noncomputable section

def wordWeight {I β : Type*} [Fintype I] (q : β→ℚ) (w : I→β) : ℚ := ∏ i, q (w i)

def typeWeight {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (q : β→ℚ) (m : β→ℕ) : ℚ := ∑ w ∈ typeWords (I:=I) m, wordWeight q w

theorem wordWeight_of_exact {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    {q : β→ℚ} {w : I→β} {m : β→ℕ} (h : ExactType m w) :
    wordWeight q w = ∏ b, q b ^ m b := by
  unfold wordWeight
  rw [← Finset.prod_fiberwise' univ w q]
  simp only [prod_const]
  change (∏ x, q x ^ histogram w x) = _
  exact prod_congr rfl (fun b _ => congrArg (fun n => q b ^ n) (h b))

theorem typeWeight_formula {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (q : β→ℚ) (m : β→ℕ) (hm : (∑ b,m b)=Fintype.card I) :
    typeWeight (I:=I) q m = ((Fintype.card I)! : ℚ) * ∏ b, q b ^ m b / (m b)! := by
  classical
  have hc := exactType_card_mul_factorials (I:=I) m hm
  have hc' : ((typeWords (I:=I) m).card:ℚ) * (∏ b, ((m b)! : ℚ)) = ((Fintype.card I)! : ℚ) := by
    exact_mod_cast hc
  have hn : (∏ b, ((m b)! : ℚ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro x _
    exact_mod_cast (Nat.factorial_pos (m x)).ne'
  unfold typeWeight
  rw [sum_congr rfl (g:= fun _ => ∏ b, q b ^ m b)
    (fun w hw => wordWeight_of_exact ((mem_typeWords m w).mp hw)),
    sum_const,nsmul_eq_mul,Finset.prod_div_distrib]
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  linear_combination (∏ b, q b ^ m b) * hc'

/-- A Poisson weight at an integer mean is maximized at that mean. -/
theorem factorial_mode (a n : ℕ) :
    (a:ℚ)^n / ((Nat.factorial n):ℚ) ≤ (a:ℚ)^a / ((Nat.factorial a):ℚ) := by
  let f : ℕ → ℚ := fun j => (a:ℚ)^j / ((Nat.factorial j):ℚ)
  have h_nonneg (j : ℕ) : 0≤f j := by dsimp [f]; positivity
  have hstep (j : ℕ) : f (j+1) = f j * ((a:ℚ)/(j+1)) := by
    dsimp [f]
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hz : (0:ℚ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hj : (0:ℚ)<(j:ℚ)+1 := by positivity
    field_simp [hz.ne',hj.ne'] <;> ring
  have hUp (j : ℕ) (h : j+1≤a) : f j≤f (j+1) := by
    rw [hstep]
    calc
      f j = f j * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0<(j:ℚ)+1)).mpr
        (by simpa only [one_mul] using (show (j:ℚ)+1 ≤ a by exact_mod_cast h))) (h_nonneg j)
  have hDown (j : ℕ) (h : a≤j+1) : f (j+1)≤f j := by
    rw [hstep]
    calc
      _ ≤ f j * 1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0<(j:ℚ)+1)).mpr
        (by simpa only [one_mul] using (show (a:ℚ) ≤ j+1 by exact_mod_cast h))) (h_nonneg j)
      _ = _ := mul_one _
  change f n ≤ f a
  by_cases le : n≤a
  · obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le le
    have hu (j : ℕ) (hj : n+j≤a) : f n≤f (n+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        exact (ih (by omega)).trans (hUp (n+j) (by omega))
    simpa only [← he] using hu d (by omega)
  · obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
    have hd (j : ℕ) : f (a+j)≤f a := by
      induction j with
      | zero => simp
      | succ j ih => exact (hDown (a+j) (by omega)).trans ih
    simpa only [← he] using hd d

theorem integer_type_mode {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    {m n : β→ℕ} (hm : (∑ b,m b) = Fintype.card I) (hn : (∑ b,n b) = Fintype.card I) :
    typeWeight (I:=I) (fun b => (m b : ℚ)) n ≤ typeWeight (I:=I) (fun b => (m b : ℚ)) m := by
  rw [typeWeight_formula _ _ hn,typeWeight_formula _ _ hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => factorial_mode (m i) (n i))

theorem typeWeight_congr_scale {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (q : β→ℚ) (c : ℚ) (n : β→ℕ) :
    typeWeight (I:=I) (fun b => c*q b) n = c ^ (Fintype.card I) * typeWeight (I:=I) q n := by
  unfold typeWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  simp only [wordWeight,prod_mul_distrib,prod_const,card_univ]

theorem mean_type_mode {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β]
    (q : β→ℚ) (hk : 0<Fintype.card I) {m n : β→ℕ}
    (hm : (∑ b,m b) = Fintype.card I) (hn : (∑ b,n b) = Fintype.card I)
    (hq : ∀ b, (m b : ℚ) = (Fintype.card I : ℚ)*q b) :
    typeWeight (I:=I) q n ≤ typeWeight (I:=I) q m := by
  have hc := integer_type_mode (I:=I) hm hn
  simp only [hq,typeWeight_congr_scale] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

theorem wordWeight_total {I β : Type*} [Fintype I] [Fintype β] [DecidableEq I]
    (q : β→ℚ) (h : (∑ b,q b)=1) : (∑ w : I→β, wordWeight q w)=1 := by
  classical
  unfold wordWeight
  simpa [h,Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (ι:=I) (univ : Finset β) (fun _ b => q b))

/-- The reciprocal-polynomial exact mean-type mass bound, with no probabilistic input. -/
theorem mean_type_inverse_polynomial {I β : Type*} [Fintype I] [Fintype β] [DecidableEq I] [DecidableEq β]
    (q : β→ℚ) (hk : 0<Fintype.card I) {m : β→ℕ} (hq1 : (∑ b,q b)=1)
    (hm : (∑ b,m b) = Fintype.card I)
    (hq : ∀ b, (m b : ℚ) = (Fintype.card I : ℚ)*q b) :
    (1:ℚ) ≤ ((Fintype.card I : ℚ)+1)^Fintype.card β * typeWeight (I:=I) q m := by
  classical
  let shape : (I→β) → (β→Fin (Fintype.card I+1)) := fun w b =>
    ⟨histogram w b,Nat.lt_succ_of_le (by simpa only [histogram,card_univ] using
      (card_filter_le (univ:Finset I) (fun i => w i=b)))⟩
  have htotal := wordWeight_total (I:=I) q hq1
  conv_lhs => rw [← htotal, ← Finset.sum_fiberwise (f:=fun w => wordWeight q w) univ shape]
  have hEach (c : β → Fin (Fintype.card I+1)) :
      (∑ w ∈ univ with shape w=c, wordWeight q w) ≤ typeWeight (I:=I) q m := by
    by_cases h : (univ.filter (fun w => shape w=c)).Nonempty
    · obtain ⟨w,hw⟩ := h
      let n : β→ℕ := fun b => (c b).val
      have htype : (univ.filter (fun w => shape w=c)) = typeWords (I:=I) n := by
        ext v
        simp only [mem_filter,mem_univ,true_and,mem_typeWords,ExactType]
        constructor
        · intro he b
          exact congrArg (fun s : β→Fin (Fintype.card I+1) => (s b).val) he
        · intro he
          funext b
          exact Fin.ext (he b)
      rw [htype] at hw ⊢
      have hn : (∑ b,n b) = Fintype.card I := by
        have hw' : ∀ b, histogram w b=n b := (mem_typeWords n w).mp hw
        simp_rw [← hw']
        exact histogram_sum w
      exact mean_type_mode q hk hm hn hq
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty]
      have hq0 (b : β) : 0≤q b := by
        have hk' : (0:ℚ)<Fintype.card I := by exact_mod_cast hk
        have hB : (0:ℚ)≤m b := by positivity
        rw [hq b] at hB
        exact nonneg_of_mul_nonneg_right hB hk'
      exact sum_nonneg (fun w _ => Finset.prod_nonneg (fun i _ => hq0 (w i)))
  calc
    _ ≤ ∑ _ : (β→Fin (Fintype.card I+1)), typeWeight (I:=I) q m :=
      Finset.sum_le_sum (fun c _ => hEach c)
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow, Nat.cast_add]

#print axioms mean_type_inverse_polynomial
end
end OSP.Frankl
