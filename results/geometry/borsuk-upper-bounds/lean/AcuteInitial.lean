import AcuteClosed
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def coordSign {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  if x i < 0 then -1 else 1

theorem coordSign_sq {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    (coordSign x i)^2 = 1 := by by_cases h:x i<0 <;> simp [coordSign,h]

theorem coordSign_abs {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    coordSign x i*x i = |x i| := by
  by_cases h:x i<0
  · simp [coordSign,h,abs_of_neg h]
  · simp [coordSign,h,abs_of_nonneg (le_of_not_gt h)]

theorem coordSign_cases {m : ℕ} (x : Fin m → ℝ) :
    (∏ i,coordSign x i) = 1 ∨ (∏ i,coordSign x i) = -1 := by
  apply sq_eq_one_iff.mp
  rw [← Finset.prod_pow]
  simp [coordSign_sq]

noncomputable def flipAt {m : ℕ} (f : Fin m → ℝ) (j i : Fin m) : ℝ :=
  if i=j then -f i else f i

theorem prod_flip {m : ℕ} (f : Fin m → ℝ) (j : Fin m) :
    (∏ i,flipAt f j i) = -(∏ i,f i) := by
  rw [← Finset.prod_erase_mul _ (flipAt f j) (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  have h : (∏ i ∈ Finset.univ.erase j, flipAt f j i) = ∏ i ∈ Finset.univ.erase j,f i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [flipAt,(Finset.mem_erase.mp hi).1]
  rw [h]
  simp [flipAt]

theorem initial_axis_or_corner {m : ℕ} (hm : 5 ≤ m) (x : Fin m → ℝ) :
    (∃ j : Fin m, ∃ s : ℝ, (s=1 ∨ s= -1) ∧ CircularAxis j (elementaryAxisFrame j s x)) ∨
      ∃ ε : Fin m → ℝ, (∀ i, (ε i)^2=1) ∧ (∏ i, ε i)=1 ∧ CornerValid (signedFrame ε x) := by
  classical
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => |x i|) hn
  obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ (fun i : Fin m => |x i|) hn
  let W : ℝ := ∑ k, |x k|
  rcases coordSign_cases x with hpos | hneg
  · by_cases hw : 2*|x j| ≤ W
    · right
      refine ⟨coordSign x,coordSign_sq x,hpos,?_⟩
      have hs (i : Fin m) : signedFrame (coordSign x) x i = |x i| := coordSign_abs x i
      simp only [CornerValid,hs,abs_abs]
      exact ⟨fun i j _ => add_nonneg (abs_nonneg _) (abs_nonneg _),
        fun i => (mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (by norm_num)).trans hw⟩
    · left
      refine ⟨j,coordSign x j,(by by_cases h:x j<0 <;> simp [coordSign,h]),?_⟩
      have haxis : elementaryAxisFrame j (coordSign x j) x j = |x j| := by
        simpa [elementaryAxisFrame,signedFrame] using coordSign_abs x j
      have htail (k : Fin m) (hk : k ∈ (Finset.univ:Finset (Fin m)).erase j) :
          elementaryAxisFrame j (coordSign x j) x k = x k := by
        simp [elementaryAxisFrame,signedFrame,(Finset.mem_erase.mp hk).1]
      unfold CircularAxis
      rw [haxis]
      refine ⟨abs_nonneg _,?_⟩
      simp only [Finset.sum_congr rfl (fun _ hk => congrArg (· ^ (2:ℕ)) (htail _ hk))]
      have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => |x j|) (Finset.mem_univ j)
      have hcard : 4 ≤ ((Finset.univ:Finset (Fin m)).erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp
        omega
      have he := tail_norm_from_l1_sub_twice ((Finset.univ:Finset (Fin m)).erase j)
        (f := fun i => |x i|) (c:=0) (A:=|x j|) (by norm_num) hcard
        (fun i _ => abs_nonneg _) (by dsimp [W] at hw; linarith only [hsum,lt_of_not_ge hw])
      simpa only [sq_abs] using he
  · let e := flipAt (coordSign x) t
    have he : (∏ i,e i)=1 := by dsimp [e]; rw [prod_flip,hneg,neg_neg]
    have he₂ (i:Fin m) : (e i)^2=1 := by by_cases h:i=t <;> simp [e,flipAt,h,coordSign_sq]
    have hei (i:Fin m) : signedFrame e x i = if i=t then -|x i| else |x i| := by
      by_cases h:i=t <;> simp [e,flipAt,h,signedFrame,neg_mul,coordSign_abs]
    by_cases hw : 2*|x j| ≤ W-2*|x t|
    · right
      refine ⟨e,he₂,he,?_⟩
      have hsum : (∑ i,signedFrame e x i) = W-2*|x t| := by
        have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (signedFrame e x) (Finset.mem_univ t)
        have h₂ := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => |x j|) (Finset.mem_univ t)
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
      have haxis : elementaryAxisFrame j (coordSign x j) x j = |x j| := by
        simpa [elementaryAxisFrame,signedFrame] using coordSign_abs x j
      have htail (k : Fin m) (hk : k ∈ (Finset.univ:Finset (Fin m)).erase j) :
          elementaryAxisFrame j (coordSign x j) x k = x k := by
        simp [elementaryAxisFrame,signedFrame,(Finset.mem_erase.mp hk).1]
      unfold CircularAxis
      rw [haxis]
      refine ⟨abs_nonneg _,?_⟩
      simp only [Finset.sum_congr rfl (fun _ hk => congrArg (· ^ (2:ℕ)) (htail _ hk))]
      have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) (fun j => |x j|) (Finset.mem_univ j)
      have hcard : 4 ≤ ((Finset.univ:Finset (Fin m)).erase j).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp
        omega
      have he := tail_norm_from_l1_sub_twice ((Finset.univ:Finset (Fin m)).erase j)
        (f := fun i => |x i|) (c:=|x t|) (A:=|x j|) (abs_nonneg _) hcard
        (fun i _ => ht i (Finset.mem_univ _)) (by dsimp [W] at hw; linarith only [hsum,hw])
      simpa only [sq_abs] using he

#print axioms initial_axis_or_corner
end OSP.Borsuk
