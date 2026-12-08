import KPWall
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

theorem rhs_forms (b : Bool) (t : ℝ) :
 (coneRhs b t 0 = (V 0 : ℝ) * (if b then t-1/4 else 3/4-t)) ∧
 (coneRhs b t 1 = -(V 1 : ℝ) * (if b then 3/4-t else t-1/4)) := by
  have ha : 0 < (V 0 : ℝ) := by
    have h : (3744/1000:ℚ) < V 0 := checked_slopes.1
    exact_mod_cast (show (0:ℚ) < V 0 by linarith)
  have hb : (V 1 : ℝ) < 0 := by
    have h : V 1 < (-6139/1000:ℚ) := checked_slopes.2.2.2
    exact_mod_cast (show V 1 < (0:ℚ) by linarith)
  cases b <;> simp [coneRhs,skew,eps,ha,hb,not_lt_of_ge (le_of_lt hb),not_lt_of_ge (le_of_lt ha)]
  all_goals ring

theorem rhs_nonnegative_iff (b : Bool) (t : ℝ) :
    (∀ k, 0 ≤ coneRhs b t k) ↔ t ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have h := rhs_forms b t
  have ha : 0 < (V 0 : ℝ) := by
    have h : (3744/1000:ℚ) < V 0 := checked_slopes.1
    exact_mod_cast (show (0:ℚ) < V 0 by linarith)
  have hb : (V 1 : ℝ) < 0 := by
    have h : V 1 < (-6139/1000:ℚ) := checked_slopes.2.2.2
    exact_mod_cast (show V 1 < (0:ℚ) by linarith)
  have hneg : 0 < -(V 1 : ℝ) := neg_pos.mpr hb
  have hx : (∀ k, 0 ≤ coneRhs b t k) ↔ 0 ≤ coneRhs b t 0 ∧ 0 ≤ coneRhs b t 1 :=
    ⟨fun hz => ⟨hz 0,hz 1⟩, fun hz k => by fin_cases k; exact hz.1; exact hz.2⟩
  rw [hx,h.1,h.2, mul_nonneg_iff_of_pos_left ha,mul_nonneg_iff_of_pos_left hneg]
  cases b <;> simp <;> constructor <;> rintro ⟨a,c⟩ <;> exact ⟨by linarith,by linarith⟩

def opaqueBits (u : Fin 5 → ℝ) : Fin 9 → ℝ :=
  ![u 0,0,u 1,u 2,0,u 3,0,u 4,0]
def freeRead (s : Fin 9 → ℝ) : Fin 5 → ℝ := ![s 0, s 2, s 3, s 5, s 7]
def fill (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) (i : Fin 9) : ℝ :=
 opaqueBits u i +
  (if i=4 then coneRhs b t 0 - sumG (opaqueBits u) 0 else 0) +
  (if i=8 then coneRhs b t 1 - sumG (opaqueBits u) 1 else 0)
def Domain (b : Bool) (t : ℝ) : Set (Fin 5 → ℝ) :=
 {u | (∀ j, 0 ≤ u j) ∧ ∀ k, sumG (opaqueBits u) k ≤ coneRhs b t k}

theorem frame_4 (k : Fin 2) : (gale 4 k : ℝ) = if k=0 then 1 else 0 := by
  fin_cases k
  · change (gale 4 0 : ℝ) = _
    simpa using (show (gale 4 0 : ℝ)=1 by exact_mod_cast checked_frame.1)
  · change (gale 4 1 : ℝ) = _
    simpa using (show (gale 4 1 : ℝ)=0 by exact_mod_cast checked_frame.2.1)

theorem frame_8 (k : Fin 2) : (gale 8 k : ℝ) = if k=1 then 1 else 0 := by
  fin_cases k
  · change (gale 8 0 : ℝ) = _
    simpa using (show (gale 8 0 : ℝ)=0 by exact_mod_cast checked_frame.2.2.1)
  · change (gale 8 1 : ℝ) = _
    simpa using (show (gale 8 1 : ℝ)=1 by exact_mod_cast checked_frame.2.2.2)

theorem sumG_fill (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) (k : Fin 2) :
    sumG (fill b t u) k = coneRhs b t k := by
  classical
  change (∑ i : Fin 9, (gale i k : ℝ) * fill b t u i) = _
  simp only [fill, mul_add, Finset.sum_add_distrib, mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [frame_4,frame_8]
  fin_cases k <;> norm_num <;> unfold sumG <;> ring

theorem fill_admissible {b : Bool} {t : ℝ} {u : Fin 5 → ℝ} (hu : u ∈ Domain b t) :
    Admissible b t (fill b t u) := by
  change (∀ j, 0 ≤ u j) ∧ _ at hu
  refine ⟨by simp [fill,opaqueBits], by simp [fill,opaqueBits], ?_, sumG_fill b t u⟩
  intro i
  have h0 := hu.1 0
  have h1 := hu.1 1
  have h2 := hu.1 2
  have h3 := hu.1 3
  have h4 := hu.1 4
  have ha := hu.2 0
  have hb := hu.2 1
  fin_cases i
  all_goals simp only [fill, Fin.isValue]
  all_goals first
    | change 0 ≤ u 0 + 0 + 0; linarith
    | change 0 ≤ u 1 + 0 + 0; linarith
    | change 0 ≤ u 2 + 0 + 0; linarith
    | change 0 ≤ u 3 + 0 + 0; linarith
    | change 0 ≤ u 4 + 0 + 0; linarith
    | change 0 ≤ 0 + (coneRhs b t 0 - sumG (opaqueBits u) 0) + 0; linarith
    | change 0 ≤ 0 + 0 + (coneRhs b t 1 - sumG (opaqueBits u) 1); linarith
    | change (0:ℝ) ≤ 0+0+0; norm_num

theorem admissible_rhs_nonnegative {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (hs : Admissible b t s) : ∀ k, 0 ≤ coneRhs b t k := by
  intro k
  rw [← hs.2.2.2 k]
  unfold sumG
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : i=1
  · simp [hi,hs.1]
  by_cases hj : i=6
  · simp [hj,hs.2.1]
  have hn : 0 ≤ (gale i k : ℝ) := by
    fin_cases k
    · exact_mod_cast (checked_cone i hi hj).1
    · exact_mod_cast (checked_cone i hi hj).2.1
  exact mul_nonneg hn (hs.2.2.1 i)

theorem wall_nonempty_iff (b : Bool) (t : ℝ) :
    (Wall b t).Nonempty ↔ t ∈ Set.Icc (1/4:ℝ) (3/4) := by
  constructor
  · rintro ⟨w,hw⟩
    exact (rhs_nonnegative_iff b t).mp (admissible_rhs_nonnegative (wall_admissible hw))
  · intro hi
    have hz : (0 : Fin 5 → ℝ) ∈ Domain b t := by
      have hbits : opaqueBits 0 = 0 := by funext i; fin_cases i <;> rfl
      simpa [Domain,hbits,sumG] using (rhs_nonnegative_iff b t).mpr hi
    exact ⟨_, admissible_wall (by have := hi.1; linarith) (by have := hi.2; linarith) (fill_admissible hz)⟩

#print axioms wall_nonempty_iff
end
end OSP.KPWitness
