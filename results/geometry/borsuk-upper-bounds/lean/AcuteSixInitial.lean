import AcuteSixOriginal
open scoped BigOperators
namespace OSP.Borsuk

theorem original_or_corner (x : Fin 6 → ℝ) :
    (∃ j : Fin 6, ∃ s : ℝ, (s=1 ∨ s= -1) ∧ SixAxisOriginal j s x) ∨
      ∃ ε : Fin 6 → ℝ, (∀ i, (ε i)^2=1) ∧ (∏ i, ε i)=1 ∧ CornerValid (signedFrame ε x) := by
  classical
  have hn : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 6 => |x i|) hn
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 6 => |x i|) hn
  let W : ℝ := ∑ k, |x k|
  rcases coordSign_cases x with hpos | hneg
  · by_cases hw : 2*|x j| ≤ W
    · right
      refine ⟨coordSign x,coordSign_sq x,hpos,?_⟩
      have hs (i : Fin 6) : signedFrame (coordSign x) x i = |x i| := coordSign_abs x i
      simp only [CornerValid,hs,abs_abs]
      exact ⟨fun i j _ => add_nonneg (abs_nonneg _) (abs_nonneg _),
        fun i => (mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (by norm_num)).trans hw⟩
    · left
      refine ⟨j,coordSign x j,(by by_cases h:x j<0 <;> simp [coordSign,h]),?_⟩
      unfold SixAxisOriginal
      rw [coordSign_abs]
      exact ⟨abs_nonneg _, (fun i => hj i (Finset.mem_univ _)), fun e he _ =>
        (even_score_le_abs x e he).trans (by dsimp [W] at hw; linarith)⟩
  · let e := flipAt (coordSign x) t
    have he : (∏ i,e i)=1 := by dsimp [e]; rw [prod_flip,hneg,neg_neg]
    have he₂ (i:Fin 6) : (e i)^2=1 := by by_cases h:i=t <;> simp [e,flipAt,h,coordSign_sq]
    have hei (i:Fin 6) : signedFrame e x i = if i=t then -|x i| else |x i| := by
      by_cases h:i=t <;> simp [e,flipAt,h,signedFrame,neg_mul,coordSign_abs]
    by_cases hw : 2*|x j| ≤ W-2*|x t|
    · right
      refine ⟨e,he₂,he,?_⟩
      have hsum : (∑ i,signedFrame e x i) = W-2*|x t| := by
        have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (signedFrame e x) (Finset.mem_univ t)
        have h₂ := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun j => |x j|) (Finset.mem_univ t)
        have hh : (∑ i ∈ Finset.univ.erase t,signedFrame e x i) = ∑ i ∈ Finset.univ.erase t,|x i| := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp [hei,(Finset.mem_erase.mp hi).1]
        rw [hh,hei,if_pos rfl] at h₁
        dsimp [W]
        linarith only [h₁,h₂]
      refine ⟨?_,?_⟩
      · intro i j hij
        by_cases hi : i=t
        · have hj' : j≠t := by intro h; exact hij (hi.trans h.symm)
          simp [hei,hi,hj']
          linarith [ht j (Finset.mem_univ _)]
        · by_cases hj' : j=t
          · simp [hei,hi,hj']
            linarith [ht i (Finset.mem_univ _)]
          · simpa [hei,hi,hj'] using add_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))
      · intro i
        have hi := hj i (Finset.mem_univ _)
        have ha : |signedFrame e x i|=|x i| := by by_cases h:i=t <;> simp [hei,h]
        rw [ha,hsum]
        exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans hw
    · left
      refine ⟨j,coordSign x j,(by by_cases h:x j<0 <;> simp [coordSign,h]),?_⟩
      unfold SixAxisOriginal
      rw [coordSign_abs]
      exact ⟨abs_nonneg _, (fun i => hj i (Finset.mem_univ _)), fun e he hep =>
        (even_score_le_abs_sub_twice x e he hep hneg (fun i => ht i (Finset.mem_univ _))).trans
          (by dsimp [W] at hw; linarith)⟩

#print axioms original_or_corner
end OSP.Borsuk
