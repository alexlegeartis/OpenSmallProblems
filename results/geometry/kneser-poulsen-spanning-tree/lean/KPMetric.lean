import KPDomain
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

abbrev I6 := Fin 3 ⊕ Fin 3
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E6 := EuclideanSpace ℝ I6
abbrev E7 := EuclideanSpace ℝ (I6 ⊕ Unit)
def fromPair (x : W6 × W6) : E6 := WithLp.toLp 2 (Sum.elim x.1 x.2)
def toPair (x : E6) : W6 × W6 := (fun k => x (Sum.inl k), fun k => x (Sum.inr k))
def atHeight (x : E6) (v : ℝ) : E7 := WithLp.toLp 2 (Sum.elim x (fun _ => v))
def src (i : Fin 9) : E3 := WithLp.toLp 2 (fun j => (p i j : ℝ))
def tgt (i : Fin 9) : E3 := WithLp.toLp 2 (fun j => (q i j : ℝ))
def Z (t : ℝ) (i : Fin 9) : E6 :=
  fromPair (fun j => Real.sqrt (1-t) * (p i j : ℝ), fun j => Real.sqrt t * (q i j : ℝ))
def Z7 (t : ℝ) (i : Fin 9) : E7 := atHeight (Z t i) 0

theorem to_from (x : W6 × W6) : toPair (fromPair x) = x := by
  cases x
  rfl

theorem from_to (x : E6) : fromPair (toPair x) = x := by
  ext i
  cases i <;> rfl

theorem norm_src_diff (i j : Fin 9) : ‖src i - src j‖^2 = (sq p i j : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold src sq
  push_cast
  rfl

theorem norm_tgt_diff (i j : Fin 9) : ‖tgt i - tgt j‖^2 = (sq q i j : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold tgt sq
  push_cast
  rfl

theorem metric_contraction (i j : Fin 9) : dist (tgt i) (tgt j) ≤ dist (src i) (src j) := by
  rw [dist_eq_norm,dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_src_diff,norm_tgt_diff]
  exact_mod_cast checked_contraction i j

theorem metric_tight_path (i j : Fin 9) (h : i < j) :
    (dist (tgt i) (tgt j) = dist (src i) (src j) ↔ i.val+1=j.val) := by
  rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_src_diff,norm_tgt_diff]
  exact (Rat.cast_injective.eq_iff).trans (checked_path i j h)

theorem metric_len_pos (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < ‖Z t 6 - Z t 1‖ := by
  have hp : (0:ℝ) < (sq p 1 6 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (checked_noncollision 1 6 (by decide)) (checked_contraction 1 6)
  have hq : (0:ℝ) < (sq q 1 6 : ℝ) := by exact_mod_cast checked_noncollision 1 6 (by decide)
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h : ‖Z t 6 - Z t 1‖^2 =
      (1-t)*(sq p 1 6 : ℝ) + t*(sq q 1 6 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
    have a (i : Fin 3) : ((Z t 6 - Z t 1) (Sum.inl i)) ^ 2 =
        (1-t)*((p 1 i:ℝ)-(p 6 i:ℝ))^2 := by
      change (Real.sqrt (1-t) * (p 6 i:ℝ) - Real.sqrt (1-t) * (p 1 i:ℝ))^2 = _
      rw [← mul_sub,mul_pow,Real.sq_sqrt ht1]
      ring
    have c (i : Fin 3) : ((Z t 6 - Z t 1) (Sum.inr i)) ^ 2 =
        t*((q 1 i:ℝ)-(q 6 i:ℝ))^2 := by
      change (Real.sqrt t * (q 6 i:ℝ) - Real.sqrt t * (q 1 i:ℝ))^2 = _
      rw [← mul_sub,mul_pow,Real.sq_sqrt ht]
      ring
    simp_rw [a,c,← Finset.mul_sum]
    unfold sq
    push_cast
    rfl
  have hh : 0 < ‖Z t 6-Z t 1‖^2 := by
    rw [h]
    by_cases hh : t = 1
    · simp [hh,hq]
    · have : 0 < (1-t)*(sq p 1 6 : ℝ) := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' hh)) hp
      linarith [mul_nonneg ht hq.le]
  by_contra! hn
  have hz : ‖Z t 6 - Z t 1‖ = 0 := le_antisymm hn (norm_nonneg _)
  simp [hz] at hh

theorem normZ_is_euclidean (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (i : Fin 9) :
    ‖Z t i‖^2 = normZ t i := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  unfold normZ normP normQ
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  change (∑ k : Fin 3, (Real.sqrt (1-t)*(p i k:ℝ))^2) +
    (∑ k : Fin 3, (Real.sqrt t*(q i k:ℝ))^2) = _
  simp_rw [mul_pow,Real.sq_sqrt ht1,Real.sq_sqrt ht,← Finset.mul_sum]

theorem atHeight_distance_sq (x y : E6) (a : ℝ) :
    ‖atHeight x a - atHeight y 0‖^2 = ‖x-y‖^2 + a^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  change (∑ k : I6, (x k - y k)^2) + (∑ _ : Unit, (a-0)^2) = _
  simp

theorem score_is_power (b : Bool) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : E6) (i : Fin 9) :
    score b t (toPair x) i = ‖x‖^2 - (‖x-Z t i‖^2 - radSq b i) := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz := normZ_is_euclidean t ht ht' i
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type] at hz
  unfold score offset
  rw [← hz]
  simp only [ev, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change ((aff i 0 : ℝ)*0 + (((p i 0:ℝ)*(2*Real.sqrt (1-t)*x (Sum.inl 0))) + (((p i 1:ℝ)*(2*Real.sqrt (1-t)*x (Sum.inl 1))) + (((p i 2:ℝ)*(2*Real.sqrt (1-t)*x (Sum.inl 2))) + (((q i 0:ℝ)*(2*Real.sqrt t*x (Sum.inr 0))) + (((q i 1:ℝ)*(2*Real.sqrt t*x (Sum.inr 1))) + (((q i 2:ℝ)*(2*Real.sqrt t*x (Sum.inr 2))) + (0)))))))) + (radSq b i - (((Real.sqrt (1-t) * (p i 0:ℝ))^2 + ((Real.sqrt (1-t) * (p i 1:ℝ))^2 + ((Real.sqrt (1-t) * (p i 2:ℝ))^2 + (0)))) + ((Real.sqrt t * (q i 0:ℝ))^2 + ((Real.sqrt t * (q i 1:ℝ))^2 + ((Real.sqrt t * (q i 2:ℝ))^2 + (0)))))) =
    ((x (Sum.inl 0)^2 + (x (Sum.inl 1)^2 + (x (Sum.inl 2)^2 + (0)))) + (x (Sum.inr 0)^2 + (x (Sum.inr 1)^2 + (x (Sum.inr 2)^2 + (0))))) - ((((x (Sum.inl 0)-(Real.sqrt (1-t) * (p i 0:ℝ)))^2 + ((x (Sum.inl 1)-(Real.sqrt (1-t) * (p i 1:ℝ)))^2 + ((x (Sum.inl 2)-(Real.sqrt (1-t) * (p i 2:ℝ)))^2 + (0)))) + ((x (Sum.inr 0)-(Real.sqrt t * (q i 0:ℝ)))^2 + ((x (Sum.inr 1)-(Real.sqrt t * (q i 1:ℝ)))^2 + ((x (Sum.inr 2)-(Real.sqrt t * (q i 2:ℝ)))^2 + (0))))) - radSq b i)
  ring

#print axioms metric_tight_path
#print axioms metric_len_pos
#print axioms score_is_power
end
end OSP.KPWitness
