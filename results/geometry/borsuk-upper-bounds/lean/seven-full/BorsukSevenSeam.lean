import BorsukSevenSeamScalar
import BorsukSevenPlacement
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_seam_low_diameter {x y : (Fin 6 → ℝ)×ℝ}
    (hx : InLens seamR x) (hy : InLens seamR y)
    (hx' : x.2 ≤ seamA) (hy' : y.2 ≤ seamA)
    (hd : -(17/200:ℝ)*(Real.sqrt (energy x.1)*Real.sqrt (energy y.1)) ≤ coordinatesDot x.1 y.1) :
    lensDist x y ≤ strictSeven := by
  let u := Real.sqrt (energy x.1)
  let v := Real.sqrt (energy y.1)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have u2 : u^2=energy x.1 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have v2 : v^2=energy y.1 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hx0 : x.2^2+u^2 ≤ seamR^2 := by rw [u2]; linarith only [hx.1]
  have hy0 : y.2^2+v^2 ≤ seamR^2 := by rw [v2]; linarith only [hy.1]
  have hD : lensDist x y ≤ dist8 x.2 y.2 u v (-(17/200:ℝ)) := by
    unfold lensDist dist8
    rw [sqDistance_split,u2,v2]
    change -(17/200:ℝ)*(u*v) ≤ coordinatesDot x.1 y.1 at hd
    nlinarith only [hd]
  apply hD.trans
  by_cases hs : 0 ≤ x.2*y.2
  · have hx6 : x.2^2+u^2 ≤ 3/7 := hx0.trans (by norm_num [seamR])
    have hy6 : y.2^2+v^2 ≤ 3/7 := hy0.trans (by norm_num [seamR])
    exact (six_same_sign_scalar (by norm_num) hs hu hv hx6 hy6 le_rfl).trans
      (by norm_num [strictSeven])
  · rcases mul_neg_iff.mp (lt_of_not_ge hs) with ⟨h1,h2⟩|⟨h1,h2⟩
    · have b₂ : (seamR+(-y.2))^2+v^2 ≤ 1 := by rw [v2]; nlinarith only [hy.2]
      have q := seam_opposite h1.le hx' (neg_nonneg.mpr h2.le) hu hv hx0
        (by simpa using hy0) b₂
      unfold dist8 strictSeven
      nlinarith only [q]
    · have b₂ : (seamR+(-x.2))^2+u^2 ≤ 1 := by rw [u2]; nlinarith only [hx.2]
      have q := seam_opposite h2.le hy' (neg_nonneg.mpr h1.le) hv hu hy0
        (by simpa using hx0) b₂
      rw [six_distance_swap]
      unfold dist8 strictSeven
      nlinarith only [q]

theorem seven_seam_cap_diameter {x y : (Fin 6 → ℝ)×ℝ}
    (hx : InLens seamR x) (hy : InLens seamR y)
    (hx' : seamA ≤ x.2) (hy' : seamA ≤ y.2) :
    lensDist x y ≤ strictSeven := by
  have hx0 := mul_nonneg (by norm_num [seamA] : 0 ≤ seamA) (sub_nonneg.mpr hx')
  have hy0 := mul_nonneg (by norm_num [seamA] : 0 ≤ seamA) (sub_nonneg.mpr hy')
  have h1 : energy x.1+(x.2-seamA)^2 ≤ seamR^2-seamA^2 := by nlinarith only [hx.1,hx0]
  have h2 : energy y.1+(y.2-seamA)^2 ≤ seamR^2-seamA^2 := by nlinarith only [hy.1,hy0]
  have ht := sqDistance_le_two_energy x.1 y.1
  have hh := sq_nonneg ((x.2-seamA)+(y.2-seamA))
  have hB : 4*(seamR^2-seamA^2) ≤ strictSeven := by norm_num [seamR,seamA,strictSeven]
  unfold lensDist
  nlinarith only [h1,h2,ht,hh,hB]

theorem seven_seam_lens_cover (H : DefectCoverSeven) :
    StrictCover (fun x y : {p : (Fin 6 → ℝ)×ℝ // InLens seamR p} => lensDist x.1 y.1) 44 := by
  classical
  obtain ⟨a,ha⟩ := H
  let T := {p : (Fin 6 → ℝ)×ℝ // InLens seamR p}
  let tag : T → Fin 44 := fun x => if x.1.2 ≤ seamA then (a x.1.1).castSucc else Fin.last 43
  refine ⟨44,le_rfl,tag,strictSeven,(by norm_num [strictSeven]),?_⟩
  intro x y he
  change lensDist x.1 y.1 ≤ strictSeven
  by_cases h1 : x.1.2 ≤ seamA <;> by_cases h2 : y.1.2 ≤ seamA
  · have h : a x.1.1 = a y.1.1 := by simpa [tag,h1,h2] using he
    exact seven_seam_low_diameter x.2 y.2 h1 h2 (ha _ _ h)
  · have hv := congrArg Fin.val he
    have hval : (a x.1.1).val=43 := by simpa [tag,h1,h2] using hv
    exact (Nat.ne_of_lt (a x.1.1).isLt hval).elim
  · have hv := congrArg Fin.val he.symm
    have hval : (a y.1.1).val=43 := by simpa [tag,h1,h2] using hv
    exact (Nat.ne_of_lt (a y.1.1).isLt hval).elim
  · exact seven_seam_cap_diameter x.2 y.2 (le_of_not_ge h1) (le_of_not_ge h2)

theorem seven_radial_seam_placement {A : Set (Fin 7 → ℝ)} {c p : Fin 7 → ℝ} {r : ℝ}
    (hr : 0≤r) (hr' : r≤seamR)
    (hc : ∀ x∈A, sqDistance x c≤r^2)
    (hp : sqDistance p c=r^2)
    (hD : ∀ x∈A, sqDistance x p≤1) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  let l := Fin.last 6
  let w (i : Fin 7) := p i-c i
  let v (i : Fin 7) := w i-sevenPoleVector r i
  let H (x : Fin 7 → ℝ) := houseCoord v (fun i=>x i-c i)
  let F (x : Fin 7 → ℝ) : (Fin 6 → ℝ)×ℝ := (fun i => H x i.castSucc,H x l+(seamR-r))
  have hW : energy w=energy (sevenPoleVector r) := hp.trans (seven_pole_energy r).symm
  have hH : H p=sevenPoleVector r := house_maps_pole w (sevenPoleVector r) hW
  have hHd (x y : Fin 7 → ℝ) : sqDistance (H x) (H y)=sqDistance x y := by
    change sqDistance (houseCoord v (fun i=>x i-c i)) (houseCoord v (fun i=>y i-c i))=_
    rw [house_distance]
    simp only [sqDistance,sub_sub_sub_cancel_right]
  have hHe (x : Fin 7 → ℝ) : energy (H x)=sqDistance x c := house_energy v _
  have hsplit (x : Fin 7 → ℝ) : energy (H x)=energy (F x).1+(H x l)^2 := by
    rw [energy,Fin.sum_univ_castSucc]; rfl
  have hmem (x : A) : InLens seamR (F x.1) := by
    have hQ := hc x.1 x.2
    have hL : (H x.1 l)^2≤energy (H x.1) := Finset.single_le_sum (fun i _=>sq_nonneg (H x.1 i)) (Finset.mem_univ l)
    rw [hHe] at hL
    have hl : H x.1 l≤r := (abs_le_of_sq_le_sq' (hL.trans hQ) hr).2
    have h := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hl)
    constructor
    · change energy (F x.1).1+(H x.1 l+(seamR-r))^2≤seamR^2
      nlinarith only [h,hsplit x.1,hHe x.1,hQ]
    · have hh := hHd x.1 p
      rw [hH,sqDistance,Fin.sum_univ_castSucc] at hh
      have hh' : energy (F x.1).1+(H x.1 l-r)^2=sqDistance x.1 p := by
        simpa only [F,l,seven_pole_apply_tail,seven_pole_apply_last,energy,sub_zero] using hh
      change energy (F x.1).1+(H x.1 l+(seamR-r)-seamR)^2≤1
      nlinarith only [hh',hD x.1 x.2]
  let f (x : A) : {z : (Fin 6 → ℝ)×ℝ // InLens seamR z} := ⟨F x.1,hmem x⟩
  obtain ⟨j,hj,t,q,hq,hd⟩ := seven_seam_lens_cover (from_unit_angular seven_angular_forty_three)
  refine ⟨j,hj,t ∘ f,q,hq,?_⟩
  intro x y he
  apply le_trans _ (hd (f x) (f y) he)
  have h := hHd x.1 y.1
  rw [sqDistance,Fin.sum_univ_castSucc] at h
  exact (show lensDist (f x).1 (f y).1=sqDistance x.1 y.1 from by
    simpa [f,F,l,lensDist,sqDistance,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using h).symm.le

theorem borsuk_seven_seam_enclosing_ball {A : Set (Fin 7 → ℝ)} {c : Fin 7 → ℝ}
    (hA : Normalized A) (hc : ∀ x∈A, sqDistance x c ≤ seamR^2) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  classical
  have hR : 0≤seamR := by norm_num [seamR]
  by_cases hA' : A.Nonempty
  · let K := closure A
    have hK : K ⊆ {x | sqDistance x c≤seamR^2} :=
      closure_minimal hc (isClosed_le (seven_cont_sq_dist c) continuous_const)
    have hbox : K ⊆ Set.Icc (fun i => c i-seamR) (fun i => c i+seamR) := by
      intro x hx
      have hi (i : Fin 7) : (x i-c i)^2≤seamR^2 := by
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
    have hr' : r≤seamR := (sq_le_sq₀ hr hR).mp (hr2.trans_le (hK hp))
    refine seven_radial_seam_placement hr hr' (fun x hx => ?_) hr2.symm (fun x hx => ?_)
    · rw [hr2]
      exact hmax (subset_closure hx)
    · exact closure_minimal (fun y hy => hA x hx y hy)
        (isClosed_le (seven_cont_sq_dist_right x) continuous_const) hp
  · refine seven_radial_seam_placement (c:=c) (p:=c) (r:=0) le_rfl hR
      (fun x hx => (hA' ⟨x,hx⟩).elim) (by simp [sqDistance]) (fun x hx => (hA' ⟨x,hx⟩).elim)


#print axioms borsuk_seven_seam_enclosing_ball
end OSP.Borsuk
