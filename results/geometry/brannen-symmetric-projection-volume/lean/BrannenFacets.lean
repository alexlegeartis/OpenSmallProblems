import BrannenSlice

namespace OSP.Brannen

def coordinateFace {n : ℕ} (i : Fin (n+1)) (s : ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | x ∈ core (n+1) ∧ x i=s}

def sumFace (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ core n ∧ ∑ j, x j=s}

theorem constant_face_chart {n : ℕ} (i : Fin (n+1)) {s : ℝ} (hs : |s|≤1) :
    (fun z : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i s z) ⁻¹' coordinateFace i s =
      cubeSlab n (-1-s) (1-s) := by
  ext z
  change (( (∀ j, |Fin.insertNth (α := fun _ => ℝ) i s z j| ≤ 1) ∧ |∑ j,Fin.insertNth (α := fun _ => ℝ) i s z j| ≤ 1) ∧
      Fin.insertNth (α := fun _ => ℝ) i s z i=s) ↔ _
  rw [Fin.sum_univ_succAbove (Fin.insertNth (α := fun _ => ℝ) i s z) i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,and_true]
  change ((∀ j, |Fin.insertNth (α := fun _ => ℝ) i s z j| ≤ 1) ∧ |s+∑ j,z j|≤1) ↔
    ((∀ j, |z j|≤1) ∧ -1-s≤∑ j,z j ∧ ∑ j,z j≤1-s)
  rw [i.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,hs,true_and,abs_le]
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨h,by linarith,by linarith⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨h,by linarith,by linarith⟩

theorem constant_face_positive_chart {n : ℕ} (i : Fin (n+1)) :
    (fun z : Fin n → ℝ => i.insertNth (1:ℝ) z) ⁻¹' coordinateFace i 1 =
      cubeSlab n (-2) 0 := by
  have h := constant_face_chart i (s:=1) (by norm_num)
  norm_num at h
  exact h

theorem constant_face_negative_chart {n : ℕ} (i : Fin (n+1)) :
    (fun z : Fin n → ℝ => i.insertNth (-1:ℝ) z) ⁻¹' coordinateFace i (-1) =
      cubeSlab n 0 2 := by
  have h := constant_face_chart i (s:=-1) (by norm_num)
  norm_num at h
  exact h

noncomputable def sumFaceMap {n : ℕ} (s : ℝ) (z : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc z (s-∑ j,z j)

lemma sumFaceMap_sum {n : ℕ} (s : ℝ) (z : Fin n → ℝ) :
    ∑ j,sumFaceMap s z j = s := by
  rw [Fin.sum_univ_castSucc]
  simp only [sumFaceMap,Fin.snoc_castSucc,Fin.snoc_last]
  ring

theorem sum_face_chart (n : ℕ) {s : ℝ} (hs : |s|≤1) :
    (@sumFaceMap n s) ⁻¹' sumFace (n+1) s = cubeSlab n (s-1) (s+1) := by
  ext z
  change (((∀ j, |sumFaceMap s z j|≤1) ∧ |∑ j,sumFaceMap s z j|≤1) ∧
    (∑ j,sumFaceMap s z j)=s) ↔ _
  rw [sumFaceMap_sum]
  simp only [hs,true_and,and_true]
  have hp : (∀ j, |sumFaceMap s z j|≤1) ↔
      ((∀ j, |z j|≤1) ∧ |s-∑ j,z j|≤1) := by
    constructor
    · intro h
      exact ⟨fun j => by simpa only [sumFaceMap,Fin.snoc_castSucc] using h j.castSucc,
        by simpa only [sumFaceMap,Fin.snoc_last] using h (Fin.last n)⟩
    · rintro ⟨h,h'⟩ j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [sumFaceMap,Fin.snoc_last] using h'
      · simpa only [sumFaceMap,Fin.snoc_castSucc] using h i
  rw [hp]
  change ((∀ j, |z j|≤1) ∧ |s-∑ j,z j|≤1) ↔
    ((∀ j, |z j|≤1) ∧ s-1≤∑ j,z j ∧ ∑ j,z j≤s+1)
  rw [abs_le]
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨h,by linarith,by linarith⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨h,by linarith,by linarith⟩

theorem sum_face_positive_chart (n : ℕ) :
    (@sumFaceMap n 1) ⁻¹' sumFace (n+1) 1 = cubeSlab n 0 2 := by
  have h := sum_face_chart n (s:=1) (by norm_num)
  norm_num at h
  exact h

lemma core_neg {n : ℕ} (x : Fin n → ℝ) : -x ∈ core n ↔ x ∈ core n := by
  change ((∀ i, |(-x) i|≤1) ∧ |∑ i, (-x) i|≤1) ↔ _
  simp only [Pi.neg_apply,abs_neg,Finset.sum_neg_distrib]
  rfl

theorem coordinate_constraint_strict_witness {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) :
    ∃ x ∈ coordinateFace i 1, (∀ j, j ≠ i → |x j| < 1) ∧ |∑ j,x j| < 1 := by
  let x : Fin (n+1) → ℝ := i.insertNth (1:ℝ) (fun _ : Fin n => -(1/(2*(n:ℝ))))
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hhalf : (1:ℝ)/(2*n) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hxi : x i=1 := Fin.insertNth_apply_same i _ _
  have hrest : ∀ j : Fin n, x (i.succAbove j)= -(1/(2*(n:ℝ))) :=
    fun j => Fin.insertNth_apply_succAbove i _ _ j
  have hs : ∑ j,x j=(1:ℝ)/2 := by
    rw [Fin.sum_univ_succAbove x i,hxi]
    simp only [hrest,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    <;> ring
  have hsmall (j : Fin n) : |x (i.succAbove j)|<1 := by
    rw [hrest,abs_neg,abs_of_nonneg (by positivity)]
    linarith
  refine ⟨x,⟨⟨i.forall_iff_succAbove.mpr ⟨by rw [hxi]; norm_num,fun j => (hsmall j).le⟩,?_⟩,
    hxi⟩,fun j hj => ?_,?_⟩
  · simpa [hs] using (by norm_num : |(1:ℝ)/2|≤1)
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    exact hsmall k
  · simpa [hs] using (by norm_num : |(1:ℝ)/2|<1)

theorem sum_constraint_strict_witness {n : ℕ} (hn : 2≤n) :
    ∃ x ∈ sumFace n 1, ∀ j, |x j| < 1 := by
  let x : Fin n → ℝ := fun _ => 1/(n:ℝ)
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : ∀ j, |x j|<1 := by
    intro j
    dsimp [x]
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hs : ∑ j,x j=1 := by
    simp only [x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  exact ⟨x,⟨⟨fun j => (hx j).le,by rw [hs]; norm_num⟩,hs⟩,hx⟩

#print axioms constant_face_positive_chart
#print axioms sum_face_positive_chart
#print axioms coordinate_constraint_strict_witness
#print axioms sum_constraint_strict_witness
end OSP.Brannen
