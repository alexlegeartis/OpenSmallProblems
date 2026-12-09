import BorsukSixPairsFinal
open scoped BigOperators
namespace OSP.Borsuk

theorem six_polar_rep (x : Fin 5 → ℝ) :
    ∃ u : Fin 5 → ℝ, energy u=1 ∧
      x=(fun i => Real.sqrt (energy x)*u i) := by
  classical
  have hn : 0 ≤ energy x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases h0 : energy x=0
  · let e (i : Fin 5) : ℝ := if i=0 then 1 else 0
    have ex (i : Fin 5) : x i=0 := by
      have hh := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      change (x i)^2 ≤ energy x at hh
      rw [h0] at hh
      nlinarith only [hh]
    refine ⟨e,?_ ,?_⟩
    · unfold energy
      rw [Finset.sum_eq_single (0:Fin 5)]
      · simp [e]
      · intro b _ hb
        simp [e,hb]
      · simp
    · funext i
      simp [h0,ex]
  · let r := Real.sqrt (energy x)
    have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h0))
    have hr2 : r^2=energy x := Real.sq_sqrt hn
    refine ⟨fun i => r⁻¹*x i,?_ ,?_⟩
    · rw [energy_scaling_five,← hr2,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
    · funext i
      change x i=r*(r⁻¹*x i)
      rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem six_lens_polar_distance {x y : (Fin 5 → ℝ)×ℝ} {X Y : Fin 5 → ℝ}
    {a b : ℝ} (hx : x.1=fun i => a*X i) (hy : y.1=fun i => b*Y i)
    (ex : energy X=1) (ey : energy Y=1) :
    lensDist x y=dist8 x.2 y.2 a b (coordinatesDot X Y) := by
  unfold lensDist
  rw [sqDistance_split,hx,hy,energy_scaling_five,energy_scaling_five,ex,ey,mul_one,mul_one,dot_scaling_five]
  unfold dist8
  ring

theorem six_lens_labels_card : Fintype.card SixLensLabel ≤ 30 := by
  have h := even_word_bound 5 (by decide)
  change Fintype.card (EvenWord 5) ≤ 16 at h
  change Fintype.card (AcuteLabel 5 ⊕ (Bool×Bool)) ≤ 30
  rw [Fintype.card_sum,Fintype.card_prod]
  norm_num
  omega

theorem six_lens_cover : StrictCover
    (fun x y : {p : (Fin 5 → ℝ)×ℝ // InLens rad6 p} => lensDist x.1 y.1) 30 := by
  classical
  let T := {p : (Fin 5 → ℝ)×ℝ // InLens rad6 p}
  let dir (x : T) := Classical.choose (six_polar_rep x.1.1)
  have hdir (x : T) : energy (dir x)=1 := (Classical.choose_spec (six_polar_rep x.1.1)).1
  have hS (x : T) : x.1.1=(fun i => Real.sqrt (energy x.1.1)*dir x i) :=
    (Classical.choose_spec (six_polar_rep x.1.1)).2
  let label (x : T) := Classical.choose (six_direction_cover (dir x) x.1.2)
  have hlabel (x : T) : sixAtStage (label x) x.1.2 (dir x) :=
    Classical.choose_spec (six_direction_cover (dir x) x.1.2)
  let tag (x : T) := Fintype.equivFin SixLensLabel (label x)
  have hs (x : T) : LensScalarSix x.1.2 (Real.sqrt (energy x.1.1)) := by
    have hn : 0 ≤ energy x.1.1 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hh := Real.sq_sqrt hn
    refine ⟨Real.sqrt_nonneg _,?_ ,?_⟩
    · rw [hh,← rad6_sq]
      linarith only [x.2.1]
    · rw [hh]
      linarith only [x.2.2]
  refine ⟨Fintype.card SixLensLabel,six_lens_labels_card,tag,sixUniform,(by norm_num [sixUniform]),?_⟩
  intro x y hxy
  have hl : label x=label y := (Fintype.equivFin SixLensLabel).injective hxy
  have hy := hlabel y
  rw [← hl] at hy
  change lensDist x.1 y.1 ≤ sixUniform
  rw [six_lens_polar_distance (hS x) (hS y) (hdir x) (hdir y)]
  exact six_label_distance (hdir x) (hdir y) (hs x) (hs y) (hlabel x) hy

theorem borsuk_six_thirty (H : LassakInput) : BorsukUpper 6 30 := by
  intro A hA
  have hR : jungRadius 5=rad6 := by norm_num [jungRadius,rad6]
  have h := H 5 A hA
  rw [hR] at h
  obtain ⟨f,hf⟩ := h
  obtain ⟨j,hj,tag,q,hq,hbounded⟩ := six_lens_cover
  refine ⟨j,hj,tag ∘ f,q,hq,?_⟩
  intro x y hxy
  exact (hf x y).trans_le (hbounded (f x) (f y) hxy)

#print axioms six_lens_cover
#print axioms borsuk_six_thirty
end OSP.Borsuk
