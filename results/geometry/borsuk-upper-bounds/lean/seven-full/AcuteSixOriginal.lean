import AcuteSixScores
open scoped BigOperators
namespace OSP.Borsuk

def SixAxisOriginal (j : Fin 6) (s : ℝ) (x : Fin 6 → ℝ) : Prop :=
  0 ≤ s*x j ∧ (∀ i, |x i| ≤ s*x j) ∧
    ∀ e : Fin 6 → ℝ, (∀ i, (e i)^2=1) → (∏ i,e i)=1 →
      (∑ i,e i*x i) ≤ 2*(s*x j)

theorem original_witness {j : Fin 6} {s : ℝ} {x : Fin 6 → ℝ}
    (h : SixAxisOriginal j s x) {t : Fin 6} :
    (∑ i,|x i|) ≤ 2*(s*x j) ∨
      ((∏ i,coordSign x i) = -1 ∧ (∑ i,|x i|)-2*|x t| ≤ 2*(s*x j)) := by
  rcases coordSign_cases x with hp|hn
  · left
    simpa only [coordSign_abs] using h.2.2 (coordSign x) (coordSign_sq x) hp
  · right
    refine ⟨hn,?_⟩
    have he : (∏ i,flipAt (coordSign x) t i)=1 := by rw [prod_flip,hn,neg_neg]
    have he₂ (i : Fin 6) : (flipAt (coordSign x) t i)^2=1 := by
      by_cases hh:i=t <;> simp [flipAt,hh,coordSign_sq]
    rw [← score_flip_min x t]
    exact h.2.2 _ he₂ he

theorem six_original_circular {j : Fin 6} {s : ℝ} {x : Fin 6 → ℝ}
    (h : SixAxisOriginal j s x) (hs : s = 1 ∨ s = -1) :
    CircularAxis j (elementaryAxisFrame j s x) := by
  classical
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 6 => |x i|)
    ⟨0, Finset.mem_univ _⟩
  have haxis : elementaryAxisFrame j s x j = s*x j := by simp [elementaryAxisFrame,signedFrame]
  have htail (k : Fin 6) (hk : k ∈ (Finset.univ:Finset (Fin 6)).erase j) :
      elementaryAxisFrame j s x k = x k := by
    simp [elementaryAxisFrame,signedFrame,(Finset.mem_erase.mp hk).1]
  have habs : |x j| = s*x j := by
    have hn := h.1
    rcases hs with hs|hs
    · rw [hs,one_mul] at hn ⊢
      exact abs_of_nonneg hn
    · rw [hs,neg_one_mul] at hn ⊢
      exact abs_of_nonpos (by linarith)
  unfold CircularAxis
  rw [haxis]
  refine ⟨h.1,?_⟩
  simp only [Finset.sum_congr rfl (fun _ hk => congrArg (· ^ (2:ℕ)) (htail _ hk))]
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun i => |x i|) (Finset.mem_univ j)
  have hcard : 4 ≤ ((Finset.univ:Finset (Fin 6)).erase j).card := by simp [Finset.card_erase_of_mem]
  rcases original_witness h (t:=t) with hw|⟨_,hw⟩
  · have he := tail_norm_from_l1_sub_twice ((Finset.univ:Finset (Fin 6)).erase j)
      (f := fun i => |x i|) (c:=0) (A:=s*x j) (by norm_num) hcard
      (fun i _ => abs_nonneg _) (by linarith only [hsum,hw,habs])
    simpa only [sq_abs] using he
  · have he := tail_norm_from_l1_sub_twice ((Finset.univ:Finset (Fin 6)).erase j)
      (f := fun i => |x i|) (c:=|x t|) (A:=s*x j) (abs_nonneg _) hcard
      (fun i _ => ht i (Finset.mem_univ _)) (by linarith only [hsum,hw,habs])
    simpa only [sq_abs] using he

#print axioms six_original_circular
end OSP.Borsuk
