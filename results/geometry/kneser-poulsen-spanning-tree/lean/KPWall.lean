import KPGale
import Mathlib.Analysis.Real.Sqrt
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

def W6 := Fin 3 → ℝ
def normP (i : Fin 9) : ℝ := ∑ k : Fin 3, (p i k : ℝ)^2
def normQ (i : Fin 9) : ℝ := ∑ k : Fin 3, (q i k : ℝ)^2
def normZ (t : ℝ) (i : Fin 9) : ℝ := (1-t)*normP i + t*normQ i
def eps (nearest : Bool) : ℝ := if nearest then 1 else -1
def skew (nearest : Bool) (k : Fin 2) : ℝ :=
  if 0 < eps nearest * (V k : ℝ) then 1/4 else 3/4
def M (k : Fin 2) := sumG normP k
def addR (nearest : Bool) (k : Fin 2) := M k + skew nearest k * (V k : ℝ)
def radSq (nearest : Bool) (i : Fin 9) : ℝ :=
  1 + |addR nearest 0| + |addR nearest 1| +
    (if i = 4 then addR nearest 0 else if i = 8 then addR nearest 1 else 0)

theorem radSq_pos (b : Bool) (i : Fin 9) : 0 < radSq b i := by
  have ha := neg_abs_le (addR b 0)
  have hb := neg_abs_le (addR b 1)
  have ha' := abs_nonneg (addR b 0)
  have hb' := abs_nonneg (addR b 1)
  unfold radSq
  split_ifs <;> linarith

theorem sumG_const (c : ℝ) (k : Fin 2) : sumG (fun _ => c) k = 0 := by
  unfold sumG
  rw [← Finset.sum_mul]
  have h := checked_dependency k 0
  have h' : ∑ i : Fin 9, (gale i k : ℝ) * (aff i 0 : ℝ) = 0 := by exact_mod_cast h
  have hh : ∀ i : Fin 9, (aff i 0 : ℝ) = 1 := fun _ => by norm_num [aff]
  simp [hh] at h'
  simp [h']

theorem sumG_lin (a b : ℝ) (f g : Fin 9 → ℝ) (k : Fin 2) :
    sumG (fun i => a*f i+b*g i) k = a*sumG f k+b*sumG g k := by
  simp only [sumG, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Vreal (k : Fin 2) : (V k : ℝ) = sumG normQ k - sumG normP k := by
  unfold V normQ normP sumG
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem sumG_radSq (b : Bool) (k : Fin 2) : sumG (radSq b) k = addR b k := by
  have hc := sumG_const (1+|addR b 0|+|addR b 1|) k
  simp only [radSq, sumG, mul_add, Finset.sum_add_distrib]
  unfold sumG at hc
  simp only [mul_add, Finset.sum_add_distrib] at hc
  rw [hc, zero_add]
  have hsplit (x : Fin 9) :
      (if x=4 then addR b 0 else if x=8 then addR b 1 else 0) =
        (if x=4 then addR b 0 else 0) + (if x=8 then addR b 1 else 0) := by
    by_cases h4 : x=4
    · subst x; simp [show (4:Fin 9) ≠ 8 by decide]
    · simp [h4]
  simp only [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  classical
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h0 : (gale 4 0 : ℝ)=1 := by exact_mod_cast checked_frame.1
  have h1 : (gale 4 1 : ℝ)=0 := by exact_mod_cast checked_frame.2.1
  have h2 : (gale 8 0 : ℝ)=0 := by exact_mod_cast checked_frame.2.2.1
  have h3 : (gale 8 1 : ℝ)=1 := by exact_mod_cast checked_frame.2.2.2
  fin_cases k
  · change (gale 4 0 : ℝ)*_ + (gale 8 0 : ℝ)*_ = _
    simp [h0,h2]
  · change (gale 4 1 : ℝ)*_ + (gale 8 1 : ℝ)*_ = _
    simp [h1,h3]

def offset (b : Bool) (t : ℝ) (i : Fin 9) : ℝ := radSq b i - normZ t i
def coneRhs (b : Bool) (t : ℝ) (k : Fin 2) : ℝ :=
  eps b * ((V k : ℝ) * (t - skew b k))

theorem sumG_offset (b : Bool) (t : ℝ) (k : Fin 2) :
    sumG (offset b t) k = (V k : ℝ) * (skew b k - t) := by
  have he : offset b t = fun i => 1*radSq b i + (-1)*normZ t i := by
    funext i
    unfold offset
    ring
  rw [he, sumG_lin, sumG_radSq]
  have hn : normZ t = fun i => (1-t)*normP i + t*normQ i := rfl
  rw [hn, sumG_lin]
  simp only [addR, M, Vreal]
  ring

def coeff (t c : ℝ) (x y : W6) : Fin 7 → ℝ :=
 ![c, 2*Real.sqrt (1-t)*x 0, 2*Real.sqrt (1-t)*x 1, 2*Real.sqrt (1-t)*x 2,
    2*Real.sqrt t*y 0, 2*Real.sqrt t*y 1, 2*Real.sqrt t*y 2]
def score (b : Bool) (t : ℝ) (loc : W6 × W6) (i : Fin 9) : ℝ :=
  ev (coeff t 0 loc.1 loc.2) i + offset b t i
def diffs (b : Bool) (t : ℝ) (loc : W6 × W6) : Fin 9 → ℝ :=
 fun i => score b t loc i - score b t loc 1
def Wall (b : Bool) (t : ℝ) : Set (W6 × W6) :=
  {loc | diffs b t loc 6 = 0 ∧
    ∀ i : Fin 9, i ≠ 1 → i ≠ 6 → 0 ≤ -eps b * diffs b t loc i}
def Admissible (b : Bool) (t : ℝ) (s : Fin 9 → ℝ) : Prop :=
 s 1 = 0 ∧ s 6 = 0 ∧ (∀ i, 0 ≤ s i) ∧ ∀ k, sumG s k = coneRhs b t k

theorem sumG_diffs (b : Bool) (t : ℝ) (loc : W6 × W6) (k : Fin 2) :
    sumG (diffs b t loc) k = sumG (offset b t) k := by
  have hh : diffs b t loc = fun i =>
      1*(fun j => 1*ev (coeff t 0 loc.1 loc.2) j+1*offset b t j) i +
      (-1)*(fun _ => score b t loc 1) i := by
    funext i
    simp [diffs, score, sub_eq_add_neg]
  rw [hh,sumG_lin,sumG_lin,sumG_mul_ev,sumG_const]
  ring

theorem wall_admissible {b : Bool} {t : ℝ} {loc : W6 × W6} (h : loc ∈ Wall b t) :
    Admissible b t (fun i => -eps b * diffs b t loc i) := by
  change _ ∧ _ at h
  refine ⟨by simp [diffs], by change -eps b * diffs b t loc 6 = 0; rw [h.1,mul_zero], ?_, ?_⟩
  · intro i
    by_cases h1 : i = 1
    · simp [h1,diffs]
    by_cases h6 : i = 6
    · simp [h6,h.1]
    exact h.2 i h1 h6
  · intro k
    have hs := sumG_lin (-eps b) 0 (diffs b t loc) (fun _ => 0) k
    simp only [zero_mul, add_zero] at hs
    rw [hs, sumG_diffs, sumG_offset]
    unfold coneRhs
    ring

def liftLoc (t : ℝ) (u : Fin 7 → ℝ) : W6 × W6 :=
  (fun j => u ⟨j.val+1,by omega⟩ / (2*Real.sqrt (1-t)),
   fun j => u ⟨j.val+4,by omega⟩ / (2*Real.sqrt t))

theorem aff_add_const (u : Fin 7 → ℝ) (i : Fin 9) :
    ev u i = u 0 + ∑ k : Fin 6, (aff i k.succ : ℝ) * u k.succ := by
  rw [ev, Fin.sum_univ_succ]
  norm_num [aff]

theorem reconstruct_diffs_core {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (ht : 0 < t) (ht' : t < 1) (hzero : s 1 = 0)
    (hbalance : ∀ k, sumG s k = coneRhs b t k) :
    let u := recov (fun i => -eps b * s i - offset b t i)
    diffs b t (liftLoc t u) = fun i => -eps b * s i := by
  dsimp
  let y : Fin 9 → ℝ := fun i => -eps b * s i - offset b t i
  change diffs b t (liftLoc t (recov y)) = _
  have heps : eps b ^ 2 = 1 := by cases b <;> norm_num [eps]
  have hsum (k : Fin 2) : sumG y k = 0 := by
    have hy : y = fun i => (-eps b)*s i+(-1)*offset b t i := by
      funext i
      unfold y
      ring
    rw [hy,sumG_lin,hbalance k,sumG_offset]
    unfold coneRhs
    linear_combination ((V k : ℝ)*(skew b k-t))*heps
  obtain ⟨u, hu⟩ := (gale_image y).2 hsum
  have hre : recov y = u := by
    rw [← hu]
    exact funext (recov_eval u)
  rw [hre]
  have hcoef (j : Fin 6) : coeff t 0 (liftLoc t u).1 (liftLoc t u).2 j.succ = u j.succ := by
    have h1 : 2*Real.sqrt (1-t) ≠ 0 := by positivity
    have h2 : 2*Real.sqrt t ≠ 0 := by positivity
    have h1a : Real.sqrt (1-t) ≠ 0 := by positivity
    have h2a : Real.sqrt t ≠ 0 := by positivity
    fin_cases j <;> norm_num [coeff, liftLoc, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      first | change 2*Real.sqrt (1-t)*(_/(2*Real.sqrt (1-t))) = _; field_simp [h1a,h2a] | field_simp [h1a,h2a]
    all_goals rfl
  have hscore (i : Fin 9) : score b t (liftLoc t u) i = -eps b * s i - u 0 := by
    unfold score
    have hh := congrFun hu i
    change _ = -eps b * s i - offset b t i at hh
    rw [aff_add_const] at hh
    rw [aff_add_const]
    simp only [hcoef]
    have hzero : coeff t 0 (liftLoc t u).1 (liftLoc t u).2 0 = 0 := rfl
    rw [hzero]
    linarith
  funext i
  simp [diffs,hscore,hzero]

theorem reconstruct_diffs {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (ht : 0 < t) (ht' : t < 1) (hs : Admissible b t s) :
    let u := recov (fun i => -eps b * s i - offset b t i)
    diffs b t (liftLoc t u) = fun i => -eps b * s i :=
  reconstruct_diffs_core ht ht' hs.1 hs.2.2.2

theorem admissible_wall {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (ht : 0 < t) (ht' : t < 1) (hs : Admissible b t s) :
    liftLoc t (recov (fun i => -eps b * s i - offset b t i)) ∈ Wall b t := by
  have heps : eps b ^ 2 = 1 := by cases b <;> norm_num [eps]
  refine ⟨?_, ?_⟩
  · rw [reconstruct_diffs ht ht' hs]
    change -eps b * s 6 = 0
    rw [hs.2.1, mul_zero]
  · intro i hi hj
    rw [reconstruct_diffs ht ht' hs]
    have he : -eps b * (-eps b * s i) = s i := by
      linear_combination s i * heps
    change 0 ≤ -eps b * (-eps b * s i)
    rw [he]
    exact hs.2.2.1 i

#print axioms admissible_wall
#print axioms wall_admissible
end
end OSP.KPWitness
