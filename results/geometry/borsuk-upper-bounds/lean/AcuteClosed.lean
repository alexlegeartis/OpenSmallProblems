import AcuteAxis
import Mathlib.Topology.Algebra.Monoid
open scoped BigOperators
namespace OSP.Borsuk

theorem corner_valid_closed (m : ℕ) : IsClosed {x : Fin m → ℝ | CornerValid x} := by
  unfold CornerValid
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    by_cases h : i=j
    · have hh : ¬ i ≠ j := by simp [h]
      simp [hh]
    · simpa [h] using
        (isClosed_le (continuous_const : Continuous (fun _ : Fin m → ℝ => (0:ℝ)))
          ((continuous_apply i).add (continuous_apply j)))
  · simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (continuous_const.mul (continuous_apply i).abs)
      (continuous_finsetSum _ (fun k _ => continuous_apply k))

theorem retained_closed (m : ℕ) :
    IsClosed {x : Fin m → ℝ | RetainedCorner x} := by
  unfold RetainedCorner
  rw [Set.ofPred_and]
  apply (corner_valid_closed m).inter
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have he : {x : Fin m → ℝ | x i < 0 → ∀ j, j ≠ i →
      x j-(∑ k ∈ others i j,x k) ≤ blockHalf m*x i} =
      {x : Fin m → ℝ | 0 ≤ x i} ∪ {x : Fin m → ℝ | ∀ j, j ≠ i →
      x j-(∑ k ∈ others i j,x k) ≤ blockHalf m*x i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rw [← not_lt]
    exact imp_iff_not_or
  rw [he]
  apply (isClosed_le continuous_const (continuous_apply i)).union
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  by_cases h : j=i
  · simp [h]
  · simpa [h] using
      (isClosed_le ((continuous_apply j).sub
      (continuous_finsetSum (others i j) (fun k _ => continuous_apply k)))
      ((continuous_const : Continuous (fun _ : Fin m → ℝ => blockHalf m)).mul (continuous_apply i)))

theorem circular_closed {m : ℕ} (j : Fin m) :
    IsClosed {x : Fin m → ℝ | CircularAxis j x} := by
  unfold CircularAxis
  rw [Set.ofPred_and]
  apply (isClosed_le continuous_const (continuous_apply j)).inter
  exact isClosed_le (continuous_finsetSum _ (fun k _ => (continuous_apply k).pow _))
    ((continuous_apply j).pow _)

def signedFrame {m : ℕ} (ε : Fin m → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j => ε j*x j

theorem signedFrame_continuous {m : ℕ} (ε : Fin m → ℝ) : Continuous (signedFrame ε) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul (continuous_apply i)

theorem signedFrame_dot {m : ℕ} {ε x y : Fin m → ℝ} (h : ∀ i, (ε i)^2=1) :
    coordinatesDot (signedFrame ε x) (signedFrame ε y) = coordinatesDot x y := by
  unfold coordinatesDot
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (ε i)^2 * (x i*y i) := by simp only [signedFrame]; ring
    _ = _ := by rw [h i,one_mul]

def elementaryAxisFrame {m : ℕ} (j : Fin m) (s : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  signedFrame (fun i => if i=j then s else 1) x

theorem circular_frame_change {m : ℕ} {ε x : Fin m → ℝ} {j : Fin m}
    (h : ∀ i, (ε i)^2=1) (ha : CircularAxis j (signedFrame ε x)) :
    CircularAxis j (elementaryAxisFrame j (ε j) x) := by
  unfold CircularAxis at *
  obtain ⟨hn,hs⟩ := ha
  refine ⟨by simpa [signedFrame,elementaryAxisFrame] using hn,?_⟩
  have hs₁ : (∑ k ∈ Finset.univ.erase j, ((signedFrame ε x) k)^2) =
      ∑ k ∈ Finset.univ.erase j, (x k)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [signedFrame,mul_pow,h i]
  rw [hs₁] at hs
  have hs₂ : (∑ k ∈ Finset.univ.erase j, ((elementaryAxisFrame j (ε j) x) k)^2) =
      ∑ k ∈ Finset.univ.erase j, (x k)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [elementaryAxisFrame,signedFrame,(Finset.mem_erase.mp hi).1]
  rw [hs₂]
  simpa [elementaryAxisFrame,signedFrame] using hs

theorem angular_transfer_coverage {m : ℕ} (hm : 7 ≤ m)
    {ε x : Fin m → ℝ} (hε : ∀ i, (ε i)^2=1)
    (hx : CornerValid (signedFrame ε x)) :
    RetainedCorner (signedFrame ε x) ∨
      ∃ j : Fin m, CircularAxis j (elementaryAxisFrame j (ε j) x) := by
  by_cases hR : RetainedCorner (signedFrame ε x)
  · exact Or.inl hR
  · right
    unfold RetainedCorner at hR
    have h := not_and.mp hR hx
    push Not at h
    obtain ⟨i,hi,j,hji,hj⟩ := h
    refine ⟨j,circular_frame_change hε ?_⟩
    exact transferred_circular hm (Ne.symm hji) hx hi.le hj.le

#print axioms retained_closed
#print axioms circular_closed
#print axioms angular_transfer_coverage
end OSP.Borsuk
