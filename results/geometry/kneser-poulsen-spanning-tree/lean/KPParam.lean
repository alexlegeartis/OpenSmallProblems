import KPChart
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

def chart (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) : W6 × W6 :=
 liftLoc t (recov (fun i => -eps b * fill b t u i - offset b t i))

theorem fill_free (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) :
    freeRead (fill b t u) = u := by
  funext i
  fin_cases i
  all_goals first
    | change u 0+0+0 = u 0; ring
    | change u 1+0+0 = u 1; ring
    | change u 2+0+0 = u 2; ring
    | change u 3+0+0 = u 3; ring
    | change u 4+0+0 = u 4; ring

theorem chart_diffs (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) (ht : 0 < t) (ht' : t < 1) :
    diffs b t (chart b t u) = fun i => -eps b * fill b t u i :=
  reconstruct_diffs_core ht ht' (by simp [fill,opaqueBits]) (sumG_fill b t u)

theorem chart_injective (b : Bool) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Function.Injective (chart b t) := by
  intro x y h
  have hc : ∀ i, -eps b * fill b t x i = -eps b * fill b t y i := by
    intro i
    have := congrArg (diffs b t) h
    rw [chart_diffs b t x ht ht',chart_diffs b t y ht ht'] at this
    exact congrFun this i
  have hne : -eps b ≠ 0 := by cases b <;> norm_num [eps]
  have hy : fill b t x = fill b t y := funext fun i => mul_left_cancel₀ hne (hc i)
  simpa only [fill_free] using congrArg freeRead hy

theorem chart_mem (b : Bool) (t : ℝ) (u : Fin 5 → ℝ) (ht : 0 < t) (ht' : t < 1)
    (hu : u ∈ Domain b t) : chart b t u ∈ Wall b t :=
  admissible_wall ht ht' (fill_admissible hu)

theorem sumG_update_two (s : Fin 9 → ℝ) (h1 : s 1 = 0) (h6 : s 6 = 0) (k : Fin 2) :
    sumG s k =
      sumG (opaqueBits (freeRead s)) k + (gale 4 k : ℝ) * s 4 + (gale 8 k : ℝ) * s 8 := by
  classical
  have hg : s = fun i => opaqueBits (freeRead s) i + (if i=4 then s 4 else 0) +
        (if i=8 then s 8 else 0) := by
    funext i
    fin_cases i
    all_goals first
      | change s 1 = 0+0+0; simpa using h1
      | change s 6 = 0+0+0; simpa using h6
      | change s 4 = 0+s 4+0; ring
      | change s 8 = 0+0+s 8; ring
      | change s _ = s _+0+0; ring
    all_goals rfl
  conv_lhs => rw [hg]
  unfold sumG
  simp only [mul_add, Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem fill_read {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (hs : Admissible b t s) : fill b t (freeRead s) = s := by
  have h₀ := sumG_update_two s hs.1 hs.2.1 0
  have h₁ := sumG_update_two s hs.1 hs.2.1 1
  rw [hs.2.2.2] at h₀ h₁
  norm_num only [frame_4,frame_8, if_pos, if_neg, one_mul, zero_mul, add_zero,
    show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide] at h₀ h₁
  funext i
  fin_cases i
  all_goals first
    | change 0+0+0 = s 1; rw [hs.1]; ring
    | change 0+0+0 = s 6; rw [hs.2.1]; ring
    | change 0+(coneRhs b t 0 - sumG (opaqueBits (freeRead s)) 0)+0 = s 4; linarith
    | change 0+0+(coneRhs b t 1 - sumG (opaqueBits (freeRead s)) 1) = s 8; linarith
    | change s _+0+0 = s _; ring
  all_goals rfl

theorem read_domain {b : Bool} {t : ℝ} {s : Fin 9 → ℝ}
    (hs : Admissible b t s) : freeRead s ∈ Domain b t := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> exact hs.2.2.1 _
  · intro k
    have h := sumG_update_two s hs.1 hs.2.1 k
    rw [hs.2.2.2] at h
    have h4 : 0 ≤ (gale 4 k : ℝ) * s 4 := by
      apply mul_nonneg _ (hs.2.2.1 4)
      rw [frame_4]; split <;> norm_num
    have h8 : 0 ≤ (gale 8 k : ℝ) * s 8 := by
      apply mul_nonneg _ (hs.2.2.1 8)
      rw [frame_8]; split <;> norm_num
    linarith

theorem diffs_injective (b : Bool) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Function.Injective (diffs b t) := by
  intro x y h
  let ux := coeff t (-score b t x 1) x.1 x.2
  let uy := coeff t (-score b t y 1) y.1 y.2
  have hh (v : W6 × W6) (i : Fin 9) :
      ev (coeff t (-score b t v 1) v.1 v.2) i =
        diffs b t v i - offset b t i := by
    unfold diffs
    conv_rhs => lhs; lhs; unfold score
    rw [aff_add_const,aff_add_const]
    change -score b t v 1 + _ = 0 + _ + _ - _ - _
    have he (j : Fin 6) : coeff t (-score b t v 1) v.1 v.2 j.succ =
        coeff t 0 v.1 v.2 j.succ := by fin_cases j <;> rfl
    simp only [he]
    ring
  have huv : ev ux = ev uy := by
    funext i
    rw [show ev ux i = _ from hh x i, show ev uy i = _ from hh y i, h]
  have hcoef (j : Fin 7) : ux j = uy j := by
    rw [← recov_eval ux j, ← recov_eval uy j, huv]
  have ha : 2*Real.sqrt (1-t) ≠ 0 := by positivity
  have hb : 2*Real.sqrt t ≠ 0 := by positivity
  apply Prod.ext
  · funext j
    have h' := hcoef ⟨j.val+1,by omega⟩
    apply mul_left_cancel₀ ha
    fin_cases j <;> exact h'
  · funext j
    have h' := hcoef ⟨j.val+4,by omega⟩
    apply mul_left_cancel₀ hb
    fin_cases j <;> exact h'

theorem wall_image (b : Bool) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (chart b t) '' Domain b t = Wall b t := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact chart_mem b t u ht ht' hu
  · intro hx
    let s := fun i => -eps b * diffs b t x i
    have hs := wall_admissible hx
    refine ⟨freeRead s, read_domain hs, diffs_injective b t ht ht' ?_⟩
    rw [chart_diffs b t _ ht ht',fill_read hs]
    funext i
    have he : eps b ^ 2 = 1 := by cases b <;> norm_num [eps]
    change -eps b * (-eps b * diffs b t x i) = _
    linear_combination diffs b t x i * he

#print axioms wall_image
#print axioms chart_injective
end
end OSP.KPWitness
