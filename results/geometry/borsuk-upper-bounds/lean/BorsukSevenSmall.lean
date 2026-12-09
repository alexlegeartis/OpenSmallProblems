import BorsukSevenSmallScalar
namespace OSP.Borsuk

noncomputable def heightSeven : ℝ := 4169/10000
noncomputable def strictSeven : ℝ := 99999/100000

/-- The homogeneous form of the forty-three angular labels with defect 17/200. -/
def DefectCoverSeven : Prop :=
  ∃ tag : (Fin 6 → ℝ) → Fin 43, ∀ x y, tag x=tag y →
    -(17/200:ℝ)*(Real.sqrt (energy x)*Real.sqrt (energy y)) ≤ coordinatesDot x y

theorem seven_small_low_diameter {x y : (Fin 6 → ℝ)×ℝ}
    (hx : InLens rad7 x) (hy : InLens rad7 y)
    (hx' : x.2 ≤ heightSeven) (hy' : y.2 ≤ heightSeven)
    (hd : -(17/200:ℝ)*(Real.sqrt (energy x.1)*Real.sqrt (energy y.1)) ≤ coordinatesDot x.1 y.1) :
    lensDist x y ≤ strictSeven := by
  let u := Real.sqrt (energy x.1)
  let v := Real.sqrt (energy y.1)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have u2 : u^2=energy x.1 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have v2 : v^2=energy y.1 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hx0 : x.2^2+u^2 ≤ rad7^2 := by rw [u2]; linarith only [hx.1]
  have hy0 : y.2^2+v^2 ≤ rad7^2 := by rw [v2]; linarith only [hy.1]
  have hD : lensDist x y ≤ dist8 x.2 y.2 u v (-(17/200:ℝ)) := by
    unfold lensDist dist8
    rw [sqDistance_split,u2,v2]
    change -(17/200:ℝ)*(u*v) ≤ coordinatesDot x.1 y.1 at hd
    nlinarith only [hd]
  apply hD.trans
  by_cases hs : 0 ≤ x.2*y.2
  · have hx6 : x.2^2+u^2 ≤ 3/7 := hx0.trans (by norm_num [rad7])
    have hy6 : y.2^2+v^2 ≤ 3/7 := hy0.trans (by norm_num [rad7])
    exact (six_same_sign_scalar (by norm_num) hs hu hv hx6 hy6 le_rfl).trans
      (by norm_num [strictSeven])
  · rcases mul_neg_iff.mp (lt_of_not_ge hs) with ⟨h1,h2⟩|⟨h1,h2⟩
    · have b₂ : (rad7+(-y.2))^2+v^2 ≤ 1 := by rw [v2]; nlinarith only [hy.2]
      have q := seven_opposite_low h1.le hx' (neg_nonneg.mpr h2.le) hu hv hx0
        (by simpa using hy0) b₂ le_rfl
      exact (by simpa only [dist8,← sub_eq_add_neg] using q :
        dist8 x.2 y.2 u v (-(17/200:ℝ)) ≤ 9997/10000).trans (by norm_num [strictSeven])
    · have b₂ : (rad7+(-x.2))^2+u^2 ≤ 1 := by rw [u2]; nlinarith only [hx.2]
      have q := seven_opposite_low h2.le hy' (neg_nonneg.mpr h1.le) hv hu hy0
        (by simpa using hx0) b₂ le_rfl
      rw [six_distance_swap]
      exact (by simpa only [dist8,← sub_eq_add_neg] using q :
        dist8 y.2 x.2 v u (-(17/200:ℝ)) ≤ 9997/10000).trans (by norm_num [strictSeven])

theorem seven_small_cap_diameter {x y : (Fin 6 → ℝ)×ℝ}
    (hx : InLens rad7 x) (hy : InLens rad7 y)
    (hx' : heightSeven ≤ x.2) (hy' : heightSeven ≤ y.2) :
    lensDist x y ≤ strictSeven := by
  have hx0 := mul_nonneg (by norm_num [heightSeven] : 0 ≤ heightSeven) (sub_nonneg.mpr hx')
  have hy0 := mul_nonneg (by norm_num [heightSeven] : 0 ≤ heightSeven) (sub_nonneg.mpr hy')
  have h1 : energy x.1+(x.2-heightSeven)^2 ≤ rad7^2-heightSeven^2 := by nlinarith only [hx.1,hx0]
  have h2 : energy y.1+(y.2-heightSeven)^2 ≤ rad7^2-heightSeven^2 := by nlinarith only [hy.1,hy0]
  have ht := sqDistance_le_two_energy x.1 y.1
  have hh := sq_nonneg ((x.2-heightSeven)+(y.2-heightSeven))
  have hB : 4*(rad7^2-heightSeven^2) ≤ strictSeven := by norm_num [rad7,heightSeven,strictSeven]
  unfold lensDist
  nlinarith only [h1,h2,ht,hh,hB]

theorem seven_small_lens_cover (H : DefectCoverSeven) :
    StrictCover (fun x y : {p : (Fin 6 → ℝ)×ℝ // InLens rad7 p} => lensDist x.1 y.1) 44 := by
  classical
  obtain ⟨a,ha⟩ := H
  let T := {p : (Fin 6 → ℝ)×ℝ // InLens rad7 p}
  let tag : T → Fin 44 := fun x => if x.1.2 ≤ heightSeven then (a x.1.1).castSucc else Fin.last 43
  refine ⟨44,le_rfl,tag,strictSeven,(by norm_num [strictSeven]),?_⟩
  intro x y he
  change lensDist x.1 y.1 ≤ strictSeven
  by_cases h1 : x.1.2 ≤ heightSeven <;> by_cases h2 : y.1.2 ≤ heightSeven
  · have h : a x.1.1 = a y.1.1 := by simpa [tag,h1,h2] using he
    exact seven_small_low_diameter x.2 y.2 h1 h2 (ha _ _ h)
  · have hv := congrArg Fin.val he
    have hval : (a x.1.1).val=43 := by simpa [tag,h1,h2] using hv
    exact (Nat.ne_of_lt (a x.1.1).isLt hval).elim
  · have hv := congrArg Fin.val he.symm
    have hval : (a y.1.1).val=43 := by simpa [tag,h1,h2] using hv
    exact (Nat.ne_of_lt (a y.1.1).isLt hval).elim
  · exact seven_small_cap_diameter x.2 y.2 (le_of_not_ge h1) (le_of_not_ge h2)

/-- This verifies the small-radius branch, where the separate angular construction
and the stated distance-preserving placement are inputs. -/
theorem seven_small_from_placement (H : DefectCoverSeven) {A : Set (Fin 7 → ℝ)}
    {f : A → {p : (Fin 6 → ℝ)×ℝ // InLens rad7 p}}
    (hf : ∀ x y : A, sqDistance x.1 y.1 = lensDist (f x).1 (f y).1) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  obtain ⟨j,hj,t,q,hq,h⟩ := seven_small_lens_cover H
  refine ⟨j,hj,t ∘ f,q,hq,?_⟩
  intro x y he
  exact (hf x y).trans_le (h (f x) (f y) he)

#print axioms seven_small_lens_cover
#print axioms seven_small_from_placement
end OSP.Borsuk
