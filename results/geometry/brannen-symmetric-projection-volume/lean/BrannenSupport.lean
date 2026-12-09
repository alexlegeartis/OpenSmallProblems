import BrannenZonotope
import BrannenFacets

namespace OSP.Brannen

def dotR {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ j,x j * y j

noncomputable def supportSign (t : ℝ) : ℝ := if 0≤t then 1 else -1

lemma abs_supportSign (t : ℝ) : |supportSign t| ≤ 1 := by
  unfold supportSign
  split_ifs <;> norm_num

lemma mul_supportSign (t : ℝ) : t*supportSign t=|t| := by
  unfold supportSign
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_nonpos (le_of_not_ge h)]

theorem diagonal_support_bound {n : ℕ} (u x : Fin n → ℝ)
    (hx : x ∈ diagonalZonotope n) :
    dotR u x ≤ ∑ j, |u j| + |∑ j,u j| := by
  obtain ⟨t,ht,hc⟩ := hx
  have hsum : dotR u x = (∑ j, u j * (x j-t)) + (∑ j,u j)*t := by
    unfold dotR
    simp only [Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hsum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    calc
      u j * (x j-t) ≤ |u j * (x j-t)| := le_abs_self _
      _ = |u j| * |x j-t| := abs_mul _ _
      _ ≤ |u j| := by simpa using mul_le_mul_of_nonneg_left (hc j) (abs_nonneg (u j))
  · calc
      (∑ j,u j)*t ≤ |(∑ j,u j)*t| := le_abs_self _
      _ = |∑ j,u j| * |t| := abs_mul _ _
      _ ≤ |∑ j,u j| := by simpa using mul_le_mul_of_nonneg_left ht (abs_nonneg (∑ j,u j))

theorem diagonal_support_attained {n : ℕ} (u : Fin n → ℝ) :
    ∃ x ∈ diagonalZonotope n, dotR u x = ∑ j, |u j| + |∑ j,u j| := by
  let t := supportSign (∑ j,u j)
  let x : Fin n → ℝ := fun i => supportSign (u i)+t
  refine ⟨x,⟨t,abs_supportSign _,?_⟩,?_⟩
  · intro j
    simpa only [x, add_sub_cancel_right] using abs_supportSign (u j)
  · unfold dotR
    simp only [x,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,mul_supportSign,t]

theorem diagonal_eq_support_halfspaces (n : ℕ) :
    diagonalZonotope (n+1) =
      {x | ∀ u : Fin (n+1) → ℝ, dotR u x ≤ ∑ j, |u j| + |∑ j,u j|} := by
  classical
  ext x
  constructor
  · exact fun h u => diagonal_support_bound u x h
  · intro h
    rw [diagonalZonotope_eq]
    refine ⟨fun i => abs_le.mpr ⟨?_,?_⟩,fun i j => ?_⟩
    · have hx := h (Pi.single i (-1:ℝ))
      simp only [dotR,Pi.single_apply,ite_mul,neg_one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true,apply_ite (fun a : ℝ => |a|),
        abs_zero,abs_neg,abs_one] at hx
      linarith
    · have hx := h (Pi.single i (1:ℝ))
      simp only [dotR,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,apply_ite (fun a : ℝ => |a|),abs_zero,abs_one] at hx
      linarith
    · by_cases he : i=j
      · subst j
        linarith
      · let u : Fin (n+1) → ℝ := Pi.single i 1 + Pi.single j (-1)
        have hu : ∑ k,u k = 0 := by
          simp [u,Pi.add_apply,Finset.sum_add_distrib,Pi.single_apply]
        have hd : dotR u x = x i-x j := by
          simp [dotR,u,Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul,sub_eq_add_neg]
        have hb : ∑ k, |u k| ≤ 2 := by
          calc
            ∑ k, |u k| ≤ ∑ k, (|Pi.single i (1:ℝ) k|+|Pi.single j (-1:ℝ) k|) :=
              Finset.sum_le_sum (fun k _ => abs_add_le _ _)
            _ = 2 := by
              simp only [Finset.sum_add_distrib,Pi.single_apply,
                apply_ite (fun a : ℝ => |a|),abs_zero,abs_neg,abs_one,Finset.sum_ite_eq',
                Finset.mem_univ,if_true]
              norm_num
        have H := h u
        rw [hd,hu,abs_zero,add_zero] at H
        exact H.trans hb

#print axioms diagonal_eq_support_halfspaces
#print axioms diagonal_support_bound
#print axioms diagonal_support_attained
end OSP.Brannen
