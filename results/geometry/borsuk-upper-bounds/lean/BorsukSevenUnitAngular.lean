import BorsukSevenDeletedAxis
open scoped BigOperators
namespace OSP.Borsuk

theorem energy_scaling_six {a : ℝ} (x : Fin 6 → ℝ) :
    energy (fun i => a*x i)=a^2*energy x := by
  simp only [energy,mul_pow,Finset.mul_sum]

theorem dot_scaling_six {a b : ℝ} (x y : Fin 6 → ℝ) :
    coordinatesDot (fun i => a*x i) (fun i => b*y i)=(a*b)*coordinatesDot x y := by
  unfold coordinatesDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem seven_polar_rep (x : Fin 6 → ℝ) :
    ∃ u : Fin 6 → ℝ, energy u=1 ∧
      x=(fun i => Real.sqrt (energy x)*u i) := by
  classical
  have hn : 0 ≤ energy x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases h0 : energy x=0
  · let e (i : Fin 6) : ℝ := if i=0 then 1 else 0
    have ex (i : Fin 6) : x i=0 := by
      have hh := Finset.single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      change (x i)^2 ≤ energy x at hh
      rw [h0] at hh
      nlinarith only [hh]
    refine ⟨e,?_ ,?_⟩
    · unfold energy
      rw [Finset.sum_eq_single (0:Fin 6)]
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
    · rw [energy_scaling_six,← hr2,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
    · funext i
      change x i=r*(r⁻¹*x i)
      rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]


def AngularFortyThree : Prop :=
  ∃ tag : {x : Fin 6 → ℝ // energy x=1} → Fin 43,
    ∀ x y, tag x=tag y → -(17/200:ℝ) ≤ coordinatesDot x.1 y.1

theorem from_unit_angular (H : AngularFortyThree) : DefectCoverSeven := by
  classical
  obtain ⟨tag,ht⟩ := H
  let dir (x : Fin 6 → ℝ) : {x : Fin 6 → ℝ // energy x=1} :=
    ⟨Classical.choose (seven_polar_rep x),(Classical.choose_spec (seven_polar_rep x)).1⟩
  have hdir (x : Fin 6 → ℝ) : x=fun i => Real.sqrt (energy x)*(dir x).1 i :=
    (Classical.choose_spec (seven_polar_rep x)).2
  refine ⟨tag ∘ dir,?_⟩
  intro x y hxy
  have hd := ht (dir x) (dir y) hxy
  have hn := mul_nonneg (Real.sqrt_nonneg (energy x)) (Real.sqrt_nonneg (energy y))
  have hm := mul_le_mul_of_nonneg_left hd hn
  have hdot : coordinatesDot x y =
      (Real.sqrt (energy x)*Real.sqrt (energy y))*coordinatesDot (dir x).1 (dir y).1 := by
    conv_lhs => rw [hdir x,hdir y]
    exact dot_scaling_six (dir x).1 (dir y).1
  rw [hdot,mul_comm (-(17/200:ℝ))]
  exact hm

theorem seven_small_from_unit_placement (H : AngularFortyThree) {A : Set (Fin 7 → ℝ)}
    {f : A → {p : (Fin 6 → ℝ)×ℝ // InLens rad7 p}}
    (hf : ∀ x y : A, sqDistance x.1 y.1 = lensDist (f x).1 (f y).1) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 :=
  seven_small_from_placement (from_unit_angular H) hf

#print axioms seven_small_from_unit_placement
end OSP.Borsuk
