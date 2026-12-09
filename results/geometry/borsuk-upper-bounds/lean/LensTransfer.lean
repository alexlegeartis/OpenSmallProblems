import AcuteAssembly
open scoped BigOperators
namespace OSP.Borsuk
noncomputable def sqDistance {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, (x i-y i)^2

noncomputable def energy {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def lensDist {m : ℕ} (x y : (Fin m → ℝ) × ℝ) : ℝ :=
  sqDistance x.1 y.1 + (x.2-y.2)^2

def InLens {m : ℕ} (R : ℝ) (x : (Fin m → ℝ) × ℝ) : Prop :=
  energy x.1+x.2^2 ≤ R^2 ∧ energy x.1+(x.2-R)^2 ≤ 1

theorem sqDistance_split {m : ℕ} (x y : Fin m → ℝ) :
    sqDistance x y = energy x+energy y-2*coordinatesDot x y := by
  unfold sqDistance energy coordinatesDot
  have h : (∑ i, (x i-y i)^2) = ∑ i, ((x i)^2+(y i)^2-2*(x i*y i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]

theorem sqDistance_le_two_energy {m : ℕ} (x y : Fin m → ℝ) :
    sqDistance x y ≤ 2*energy x+2*energy y := by
  calc
    _ ≤ ∑ i, (2*(x i)^2+2*(y i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (x i+y i)]
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,energy]

theorem acute_lower_pair {m : ℕ} {R h : ℝ} (hR : 0 < R) (hR' : 2*R^2 < 1)
    (hh : 0 ≤ h) (hh' : h < R)
    {x y : (Fin m → ℝ) × ℝ} (hx : InLens R x) (hy : InLens R y)
    (hx' : x.2 ≤ h) (hy' : y.2 ≤ h) (hac : 0 ≤ coordinatesDot x.1 y.1) :
    lensDist x y ≤ 2*R^2+2*h*((1-2*R^2)/(2*R)) := by
  let b₀ := (1-2*R^2)/(2*R)
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hbb : 2*R*b₀ = 1-2*R^2 := by dsimp [b₀]; field_simp
  have hl {α β u v : ℝ} (hα : 0 ≤ α) (hαH : α ≤ h) (hβ : 0 ≤ β)
      (hU : u+α^2 ≤ R^2) (hV : v+β^2 ≤ R^2) (hV' : v+((-β)-R)^2 ≤ 1) :
      u+v+(α+β)^2 ≤ 2*R^2+2*h*b₀ := by
    by_cases hf : β ≤ b₀
    · have hv := mul_le_mul hαH hf hβ hh
      nlinarith only [hU,hV,hv]
    · have hv := mul_le_mul_of_nonneg_left (le_of_not_ge hf) (show 0 ≤ R-α by linarith)
      have hw := mul_le_mul_of_nonneg_right hαH hb₀
      nlinarith only [hU,hV',hv,hw,hbb]
  unfold lensDist
  rw [sqDistance_split]
  by_cases hsign : 0 ≤ x.2*y.2
  · nlinarith only [hx.1,hy.1,hac,hsign,mul_nonneg hh hb₀]
  · obtain ⟨hx₁,hy₁⟩ | ⟨hx₁,hy₁⟩ := mul_neg_iff.mp (lt_of_not_ge hsign)
    · have hV : energy y.1+(-y.2)^2 ≤ R^2 := by simpa using hy.1
      have hV' : energy y.1+(-(-y.2)-R)^2 ≤ 1 := by simpa using hy.2
      have h := hl hx₁.le hx' (by linarith : 0 ≤ -y.2) hx.1 hV hV'
      nlinarith only [h,hac]
    · have hV : energy x.1+(-x.2)^2 ≤ R^2 := by simpa using hx.1
      have hV' : energy x.1+(-(-x.2)-R)^2 ≤ 1 := by simpa using hx.2
      have h := hl hy₁.le hy' (by linarith : 0 ≤ -x.2) hy.1 hV hV'
      nlinarith only [h,hac]

theorem lens_upper_pair {m : ℕ} {R h : ℝ} (hh : 0 ≤ h)
    {x y : (Fin m → ℝ) × ℝ} (hx : InLens R x) (hy : InLens R y)
    (hx' : h ≤ x.2) (hy' : h ≤ y.2) :
    lensDist x y ≤ 4*(R^2-h^2) := by
  have h₁ := mul_le_mul_of_nonneg_left hx' hh
  have h₂ := mul_le_mul_of_nonneg_left hy' hh
  unfold lensDist
  nlinarith only [hx.1,hy.1,h₁,h₂,sqDistance_le_two_energy x.1 y.1,sq_nonneg (x.2+y.2-2*h)]

def StrictCover {T : Type} (dist : T → T → ℝ) (k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ tag : T → Fin j, ∃ q < 1, ∀ x y, tag x = tag y → dist x y ≤ q

theorem lens_cover {m k : ℕ} {R : ℝ} (hR : 0 < R) (hR' : 2*R^2 < 1)
    (h : ClosedAcute m k) :
    StrictCover (fun x y : {x : (Fin m → ℝ) × ℝ // InLens R x} => lensDist x.1 y.1) (k+1) := by
  classical
  obtain ⟨j,hj,cells,_,hcover,hpair⟩ := h
  let t := min (R^2/2) (1/16)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ R^2/2 := min_le_left _ _
  have ht'' : t ≤ 1/16 := min_le_right _ _
  let h := Real.sqrt (R^2-t)
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hhs : h^2=R^2-t := Real.sq_sqrt (by linarith)
  have hh' : h < R := by nlinarith
  let b₀ := (1-2*R^2)/(2*R)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hbr : 2*R*b₀=1-2*R^2 := by dsimp [b₀]; field_simp
  let q := max (2*R^2+2*h*b₀) (4*(R^2-h^2))
  have hq : q < 1 := by
    refine max_lt ?_ ?_
    · have hh₀ := mul_lt_mul_of_pos_right hh' hb₀
      linarith only [hh₀,hbr]
    · linarith only [hhs,ht'']
  let tag (x : {x : (Fin m → ℝ) × ℝ // InLens R x}) : Fin (j+1) :=
    if x.1.2 ≤ h then (hcover x.1.1).choose.castSucc else Fin.last j
  refine ⟨j+1,by omega,tag,q,hq,?_⟩
  intro x y htag
  by_cases hx : x.1.2 ≤ h <;> by_cases hy : y.1.2 ≤ h
  · have he : (hcover x.1.1).choose = (hcover y.1.1).choose := by
      simpa [tag,hx,hy] using htag
    have hxy := hpair _ _ (hcover x.1.1).choose_spec _ (he.symm ▸ (hcover y.1.1).choose_spec)
    exact (acute_lower_pair hR hR' hh hh' x.2 y.2 hx hy hxy).trans (le_max_left _ _)
  · simp [tag,hx,hy] at htag
  · exact (Fin.castSucc_ne_last (hcover y.1.1).choose (by simpa only [tag,if_neg hx,if_pos hy] using htag.symm)).elim
  · exact (lens_upper_pair hh x.2 y.2 (le_of_not_ge hx) (le_of_not_ge hy)).trans (le_max_right _ _)

#print axioms lens_cover
end OSP.Borsuk
