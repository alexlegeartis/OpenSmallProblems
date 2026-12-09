import Mathlib.Tactic

open scoped BigOperators

namespace BorsukSevenWidthSimplex
noncomputable section

def centeredEnergy {J : Type*} [Fintype J] (z : J → ℝ) : ℝ :=
  ∑ j, (z j - (∑ k, z k) / (Fintype.card J : ℝ))^2

lemma square_jensen {I : Type*} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    (∑ i, w i * x i)^2 ≤ ∑ i, w i * (x i)^2 := by
  let a := ∑ i, w i * x i
  have hv : 0 ≤ ∑ i, w i * (x i - a)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hi : (∑ i, w i * (x i - a)^2) = (∑ i, w i * (x i)^2) - a^2 := by
    calc
      _ = ∑ i, (w i * (x i)^2 - (w i * x i) * (2*a) + w i * a^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h]
        change (∑ i, w i * (x i)^2) - a * (2*a) + 1 * a^2 = _
        ring
  rw [hi] at hv
  exact sub_nonneg.mp hv

lemma centeredEnergy_mix {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (z : I → J → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    centeredEnergy (fun j => ∑ i, w i * z i j) ≤ ∑ i, w i * centeredEnergy (z i) := by
  have comm : (∑ j, ∑ i, w i * z i j) = ∑ i, w i * ∑ j, z i j := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hc (j : J) : (∑ i, w i * z i j) -
      (∑ k, ∑ i, w i * z i k) / (Fintype.card J : ℝ) =
      ∑ i, w i * (z i j - (∑ k, z i k) / (Fintype.card J : ℝ)) := by
    rw [comm, Finset.sum_div]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
  unfold centeredEnergy
  simp_rw [hc]
  calc
    _ ≤ ∑ j, ∑ i, w i * (z i j - (∑ k, z i k) / (Fintype.card J : ℝ))^2 :=
      Finset.sum_le_sum fun j _ => square_jensen w _ hw h
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

lemma mixed_le_of_vertices {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (w : I → ℝ) (v : K → ℝ) (z : I → K → J → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ k, 0 ≤ v k) (hw1 : ∑ i, w i = 1) (hv1 : ∑ k, v k = 1)
    (h : ∀ i k, centeredEnergy (z i k) ≤ M) :
    centeredEnergy (fun j => ∑ i, w i * ∑ k, v k * z i k j) ≤ M := by
  have hi (i : I) : centeredEnergy (fun j => ∑ k, v k * z i k j) ≤ M := by
    calc
      _ ≤ ∑ k, v k * centeredEnergy (z i k) := centeredEnergy_mix v (z i) hv hv1
      _ ≤ ∑ k, v k * M := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h i k) (hv k)
      _ = M := by rw [← Finset.sum_mul, hv1, one_mul]
  calc
    _ ≤ ∑ i, w i * centeredEnergy (fun j => ∑ k, v k * z i k j) :=
      centeredEnergy_mix w (fun i j => ∑ k, v k * z i k j) hw hw1
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw i)
    _ = M := by rw [← Finset.sum_mul, hw1, one_mul]

#print axioms mixed_le_of_vertices
end
end BorsukSevenWidthSimplex
