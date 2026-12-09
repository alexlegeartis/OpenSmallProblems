import Mathlib.Data.Finset.Card
import Mathlib.Tactic
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def coordinatesDot {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ j, x j*y j

noncomputable def others {m : ℕ} (i j : Fin m) : Finset (Fin m) :=
  (Finset.univ.erase i).erase j

noncomputable def blockHalf (m : ℕ) : ℝ := ((m-2:ℕ):ℝ)/2

def CornerValid {m : ℕ} (x : Fin m → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ x i+x j) ∧ ∀ i, 2*|x i| ≤ ∑ j, x j

def RetainedCorner {m : ℕ} (x : Fin m → ℝ) : Prop :=
  CornerValid x ∧
  ∀ i, x i < 0 → ∀ j, j ≠ i →
      x j-(∑ k ∈ others i j, x k) ≤ blockHalf m*x i

theorem mem_others {m : ℕ} {i j k : Fin m} : k ∈ others i j ↔ k ≠ j ∧ k ≠ i := by
  simp [others]

theorem others_symm {m : ℕ} (i j : Fin m) : others i j = others j i := by
  ext k
  simp [mem_others,and_comm]

theorem others_card {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (others i j).card=m-2 := by
  unfold others
  rw [Finset.card_erase_of_mem (by simp [Ne.symm h]), Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
  omega

theorem sum_split_pair {m : ℕ} (x : Fin m → ℝ) {i j : Fin m} (h : i ≠ j) :
    (∑ k, x k) = (∑ k ∈ others i j, x k)+x i+x j := by
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) x (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add ((Finset.univ:Finset (Fin m)).erase i) x
    (show j ∈ (Finset.univ:Finset (Fin m)).erase i by simp [Ne.symm h])
  unfold others
  linarith only [h₁,h₂]

theorem nonnegative_pair {m : ℕ} {x y : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ coordinatesDot x y := by
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hx j) (hy j))

theorem one_negative_pair {m : ℕ} {x y : Fin m → ℝ} (hx : CornerValid x) (hy : CornerValid y)
    {i : Fin m} (hi : x i < 0) (hyn : ∀ i, 0 ≤ y i) : 0 ≤ coordinatesDot x y := by
  unfold coordinatesDot
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) y (Finset.mem_univ i)
  have hsum' := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => x j*y j) (Finset.mem_univ i)
  have he := hy.2 i
  rw [abs_of_nonneg (hyn i)] at he
  have htail : (∑ j ∈ (Finset.univ:Finset (Fin m)).erase i, (-x i)*y j) ≤
      ∑ j ∈ (Finset.univ:Finset (Fin m)).erase i, x j*y j := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (by linarith [hx.1 j i (Finset.mem_erase.mp hj).1]) (hyn j)
  rw [← Finset.mul_sum] at htail
  have h := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ -x i)
  have h' := congrArg (fun q : ℝ => (-x i)*q) hsum
  linarith only [h,h',hsum',htail]

theorem retained_corner_acute {m : ℕ} {x y : Fin m → ℝ}
    (hx : RetainedCorner x) (hy : RetainedCorner y) : 0 ≤ coordinatesDot x y := by
  classical
  by_cases hxn : ∀ i, 0 ≤ x i
  · by_cases hyn : ∀ i, 0 ≤ y i
    · exact nonnegative_pair hxn hyn
    · push Not at hyn
      obtain ⟨j,hj⟩ := hyn
      simpa only [coordinatesDot,mul_comm] using one_negative_pair hy.1 hx.1 hj hxn
  · push Not at hxn
    obtain ⟨i,hi⟩ := hxn
    by_cases hyn : ∀ j, 0 ≤ y j
    · exact one_negative_pair hx.1 hy.1 hi hyn
    · push Not at hyn
      obtain ⟨j,hj⟩ := hyn
      by_cases he : i=j
      · subst j
        apply Finset.sum_nonneg
        intro k hk
        by_cases hk' : k=i
        · subst k; exact mul_nonneg_of_nonpos_of_nonpos hi.le hj.le
        · exact mul_nonneg (by linarith [hx.1.1 k i hk']) (by linarith [hy.1.1 k i hk'])
      · let D := others i j
        have hcount : D.card=m-2 := others_card he
        have hx' := hx.2 i hi j (Ne.symm he)
        have hy' := hy.2 j hj i he
        rw [others_symm j i] at hy'
        have hX : x j - (∑ k ∈ D, x k) ≤ blockHalf m*x i := hx'
        have hY : y i - (∑ k ∈ D, y k) ≤ blockHalf m*y j := hy'
        have htail :
            ∑ k ∈ D, ((-x i)*y k+(-y j)*x k-x i*y j) ≤
              ∑ k ∈ D, x k*y k := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := mem_others.mp hk
          have hxk := hx.1.1 k i hk'.2
          have hyk := hy.1.1 k j hk'.1
          nlinarith only [mul_nonneg hxk hyk]
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          Finset.sum_const,nsmul_eq_mul,hcount] at htail
        have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ -y j by linarith)
        have h2 := mul_le_mul_of_nonneg_left hY (show 0 ≤ -x i by linarith)
        have heq := sum_split_pair (fun k => x k*y k) he
        unfold coordinatesDot
        change _ = (∑ k ∈ D, x k*y k)+x i*y i+x j*y j at heq
        dsimp [blockHalf] at h1 h2
        nlinarith only [h1,h2,htail,heq]

#print axioms retained_corner_acute
end OSP.Borsuk
