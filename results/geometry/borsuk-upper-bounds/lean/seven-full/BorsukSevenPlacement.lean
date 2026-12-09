import BorsukSevenAngularCover
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def houseCoord {m : ℕ} (v x : Fin m → ℝ) (i : Fin m) : ℝ :=
  x i-(2*coordinatesDot v x/energy v)*v i

theorem energy_coords_difference {m : ℕ} (v x : Fin m → ℝ) (t : ℝ) :
    energy (fun i=>x i-t*v i)=energy x-2*t*coordinatesDot v x+t^2*energy v := by
  unfold energy coordinatesDot
  calc
    _ = ∑ i,((x i)^2-(2*t)*(v i*x i)+t^2*(v i)^2) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem house_energy {m : ℕ} (v x : Fin m → ℝ) : energy (houseCoord v x)=energy x := by
  unfold houseCoord
  rw [energy_coords_difference]
  by_cases h : energy v=0
  · simp [h]
  · field_simp [h]
    <;> ring

theorem coord_dot_difference {m : ℕ} (v x y : Fin m → ℝ) :
  coordinatesDot v (fun i=>x i-y i)=coordinatesDot v x-coordinatesDot v y := by
  simp only [coordinatesDot,mul_sub,Finset.sum_sub_distrib]

theorem house_distance {m : ℕ} (v x y : Fin m → ℝ) :
    sqDistance (houseCoord v x) (houseCoord v y)=sqDistance x y := by
  change energy (fun i => houseCoord v x i-houseCoord v y i) = energy (fun i => x i-y i)
  have h : (fun i=>houseCoord v x i-houseCoord v y i)=houseCoord v (fun i=>x i-y i) := by
    funext i
    unfold houseCoord
    rw [coord_dot_difference,mul_sub,sub_div]
    ring
  rw [h,house_energy]

theorem house_maps_pole {m : ℕ} (w a : Fin m → ℝ) (hE : energy w=energy a) :
    houseCoord (fun i=>w i-a i) w=a := by
  let v := fun i=>w i-a i
  have hD : coordinatesDot v w=energy w-coordinatesDot a w := by
    simp only [v,coordinatesDot,energy,sub_mul,← pow_two,Finset.sum_sub_distrib]
  have hsym : coordinatesDot a w=coordinatesDot w a := by simp only [coordinatesDot,mul_comm]
  have hV : energy v=sqDistance w a := rfl
  rw [sqDistance_split,← hE,← hsym] at hV
  have he : energy v=2*coordinatesDot v w := by linarith only [hV,hD]
  by_cases hzero : energy v=0
  · have hz (i : Fin m) : v i=0 := by
      have hh := Finset.single_le_sum (f:=fun k => (v k)^2) (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
      change (v i)^2≤energy v at hh
      rw [hzero] at hh
      nlinarith only [hh,sq_nonneg (v i)]
    funext i
    change houseCoord v w i=a i
    have hh : w i-a i=0 := hz i
    simp only [houseCoord,hzero,div_zero,zero_mul,sub_zero]
    linarith only [hh]
  · funext i
    change w i-(2*coordinatesDot v w/energy v)*v i=a i
    rw [← he,div_self hzero,one_mul]
    dsimp [v]
    ring

noncomputable def sevenPoleVector (r : ℝ) (i : Fin 7) : ℝ := if i=Fin.last 6 then r else 0

theorem seven_pole_apply_tail (r : ℝ) (i : Fin 6) : sevenPoleVector r i.castSucc=0 := by
  unfold sevenPoleVector
  rw [if_neg (Fin.castSucc_ne_last i)]

theorem seven_pole_apply_last (r : ℝ) : sevenPoleVector r (Fin.last 6)=r := by
  unfold sevenPoleVector
  rw [if_pos rfl]

theorem seven_pole_energy (r : ℝ) : energy (sevenPoleVector r)=r^2 := by
  rw [energy,Fin.sum_univ_castSucc]
  simp only [seven_pole_apply_tail,seven_pole_apply_last,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_add]

theorem seven_radial_small_placement {A : Set (Fin 7 → ℝ)} {c p : Fin 7 → ℝ} {r : ℝ}
    (hr : 0≤r) (hr' : r≤rad7)
    (hc : ∀ x∈A, sqDistance x c≤r^2)
    (hp : sqDistance p c=r^2)
    (hD : ∀ x∈A, sqDistance x p≤1) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  let l := Fin.last 6
  let w (i : Fin 7) := p i-c i
  let v (i : Fin 7) := w i-sevenPoleVector r i
  let H (x : Fin 7 → ℝ) := houseCoord v (fun i=>x i-c i)
  let F (x : Fin 7 → ℝ) : (Fin 6 → ℝ)×ℝ := (fun i => H x i.castSucc,H x l+(rad7-r))
  have hW : energy w=energy (sevenPoleVector r) := hp.trans (seven_pole_energy r).symm
  have hH : H p=sevenPoleVector r := house_maps_pole w (sevenPoleVector r) hW
  have hHd (x y : Fin 7 → ℝ) : sqDistance (H x) (H y)=sqDistance x y := by
    change sqDistance (houseCoord v (fun i=>x i-c i)) (houseCoord v (fun i=>y i-c i))=_
    rw [house_distance]
    simp only [sqDistance,sub_sub_sub_cancel_right]
  have hHe (x : Fin 7 → ℝ) : energy (H x)=sqDistance x c := house_energy v _
  have hsplit (x : Fin 7 → ℝ) : energy (H x)=energy (F x).1+(H x l)^2 := by
    rw [energy,Fin.sum_univ_castSucc]; rfl
  have hmem (x : A) : InLens rad7 (F x.1) := by
    have hQ := hc x.1 x.2
    have hL : (H x.1 l)^2≤energy (H x.1) := Finset.single_le_sum (fun i _=>sq_nonneg (H x.1 i)) (Finset.mem_univ l)
    rw [hHe] at hL
    have hl : H x.1 l≤r := (abs_le_of_sq_le_sq' (hL.trans hQ) hr).2
    have h := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hl)
    constructor
    · change energy (F x.1).1+(H x.1 l+(rad7-r))^2≤rad7^2
      nlinarith only [h,hsplit x.1,hHe x.1,hQ]
    · have hh := hHd x.1 p
      rw [hH,sqDistance,Fin.sum_univ_castSucc] at hh
      have hh' : energy (F x.1).1+(H x.1 l-r)^2=sqDistance x.1 p := by
        simpa only [F,l,seven_pole_apply_tail,seven_pole_apply_last,energy,sub_zero] using hh
      change energy (F x.1).1+(H x.1 l+(rad7-r)-rad7)^2≤1
      nlinarith only [hh',hD x.1 x.2]
  let f (x : A) : {z : (Fin 6 → ℝ)×ℝ // InLens rad7 z} := ⟨F x.1,hmem x⟩
  apply seven_small_from_unit_placement seven_angular_forty_three (f:=f)
  intro x y
  have h := hHd x.1 y.1
  rw [sqDistance,Fin.sum_univ_castSucc] at h
  exact (show lensDist (f x).1 (f y).1=sqDistance x.1 y.1 from by
    simpa [f,F,l,lensDist,sqDistance,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h).symm

theorem seven_cont_sq_dist (c : Fin 7 → ℝ) : Continuous (fun x => sqDistance x c) := by
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).pow 2)

theorem seven_cont_sq_dist_right (c : Fin 7 → ℝ) : Continuous (fun x => sqDistance c x) := by
  exact continuous_finsetSum _ (fun i _ => (continuous_const.sub (continuous_apply i)).pow 2)

/-- The full small-enclosing-ball branch: no separate placement or contact hypothesis. -/
theorem borsuk_seven_small_enclosing_ball {A : Set (Fin 7 → ℝ)} {c : Fin 7 → ℝ}
    (hA : Normalized A) (hc : ∀ x∈A, sqDistance x c ≤ rad7^2) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  classical
  have hR : 0≤rad7 := by norm_num [rad7]
  by_cases hA' : A.Nonempty
  · let K := closure A
    have hK : K ⊆ {x | sqDistance x c≤rad7^2} :=
      closure_minimal hc (isClosed_le (seven_cont_sq_dist c) continuous_const)
    have hbox : K ⊆ Set.Icc (fun i => c i-rad7) (fun i => c i+rad7) := by
      intro x hx
      have hi (i : Fin 7) : (x i-c i)^2≤rad7^2 := by
        exact (Finset.single_le_sum (f:=fun k => (x k-c k)^2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans (hK hx)
      refine ⟨fun i => ?_,fun i => ?_⟩
      · linarith only [(abs_le_of_sq_le_sq' (hi i) hR).1]
      · linarith only [(abs_le_of_sq_le_sq' (hi i) hR).2]
    have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure hbox
    have hne : K.Nonempty := hA'.mono subset_closure
    obtain ⟨p,hp,hmax⟩ := hcompact.exists_isMaxOn hne (seven_cont_sq_dist c).continuousOn
    let r := Real.sqrt (sqDistance p c)
    have hr : 0≤r := Real.sqrt_nonneg _
    have hr2 : r^2=sqDistance p c := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hr' : r≤rad7 := (sq_le_sq₀ hr hR).mp (hr2.trans_le (hK hp))
    refine seven_radial_small_placement hr hr' (fun x hx => ?_) hr2.symm (fun x hx => ?_)
    · rw [hr2]
      exact hmax (subset_closure hx)
    · exact closure_minimal (fun y hy => hA x hx y hy)
        (isClosed_le (seven_cont_sq_dist_right x) continuous_const) hp
  · refine seven_radial_small_placement (c:=c) (p:=c) (r:=0) le_rfl hR
      (fun x hx => (hA' ⟨x,hx⟩).elim) (by simp [sqDistance]) (fun x hx => (hA' ⟨x,hx⟩).elim)

#print axioms borsuk_seven_small_enclosing_ball

#print axioms house_energy
#print axioms house_distance
#print axioms house_maps_pole
#print axioms seven_radial_small_placement
end OSP.Borsuk
