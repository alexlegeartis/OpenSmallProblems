import PalCircumcontactTetraVolume
import PalCircumcontactOctant
namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

theorem simplex3_mem (y : Fin 3→ℝ) :
    y∈simplex3 ↔ (∀ i,0≤y i) ∧ (∑ i,y i)≤1 := by
  unfold simplex3
  constructor
  · intro hy
    change y∈{z : Fin 3→ℝ | (∀ i,0≤z i) ∧ (∑ i,z i)≤1}
    apply convexHull_min _ _ hy
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|⟨i,rfl⟩
      · change (∀ j,0≤(0:Fin 3→ℝ) j) ∧ (∑ j,(0:Fin 3→ℝ) j)≤1
        simp
      · change (∀ j,0≤(Pi.single i (1:ℝ) : Fin 3→ℝ) j) ∧ (∑ j,(Pi.single i (1:ℝ) : Fin 3→ℝ) j)≤1
        constructor
        · intro j; rw [Pi.single_apply]; split <;> norm_num
        · simp [Pi.single_apply]
    · intro x hx z hz a b ha hb hab
      constructor
      · intro j
        change 0≤a*x j+b*z j
        exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hz.1 j))
      · change (∑ i, (a*x i+b*z i))≤1
        rw [sum_add_distrib,←mul_sum,←mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hx.2 ha
        have h2 := mul_le_mul_of_nonneg_left hz.2 hb
        linarith only [h1,h2,hab]
  · intro hy
    let x : Fin 4→ℝ := Fin.cons (1-∑ i,y i) y
    let v : Fin 4→Fin 3→ℝ := Fin.cons 0 (fun j => Pi.single j 1)
    have hx : ∀ j,0≤x j := by
      intro j
      refine Fin.cases ?_ (fun i=>?_) j
      · exact sub_nonneg.mpr hy.2
      · exact hy.1 i
    have hs : (∑ j,x j)=1 := by
      rw [Fin.sum_univ_succ]
      change (1-∑ i,y i)+(∑ i,y i)=1; ring
    have hv : ∀ j,v j∈convexHull ℝ (insert (0:Fin 3→ℝ) (range (fun i : Fin 3 => Pi.single i (1:ℝ)))) := by
      intro j
      apply subset_convexHull
      refine Fin.cases ?_ (fun i=>?_) j
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
    have H := (convex_convexHull ℝ _).sum_mem (fun j (_:j∈Finset.univ)=>hx j) hs (fun j _=>hv j)
    have hV : (∑ j,x j • v j)=y := by
      rw [Fin.sum_univ_succ]
      change (1-∑ i,y i) • (0:Fin 3→ℝ)+(∑ j,y j • Pi.single j (1:ℝ))=y
      rw [smul_zero,zero_add]
      ext j
      simp [Pi.single_apply,Pi.smul_apply]
    rwa [hV] at H

theorem simplex3_compact : IsCompact simplex3 := ((finite_range _).insert _).isCompact_convexHull (𝕜:=ℝ)

def negSign (i : Fin 4) : Fin 3→ℝ := fun j=>-refSign i j

theorem negSign_sq (i : Fin 4) (j : Fin 3) : (negSign i j)^2=1 := by
  fin_cases i <;> fin_cases j <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]

theorem negSign_parity (i : Fin 4) : negSign i 0*negSign i 1*negSign i 2= -1 := by
  fin_cases i <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]

theorem signs_parity_exhaust (σ : Fin 3→ℝ) (hσ : ∀ j,σ j=1 ∨ σ j= -1) :
    σ 0*σ 1*σ 2=1 ∨ ∃ i : Fin 4, σ=negSign i := by
  rcases hσ 0 with h0|h0 <;> rcases hσ 1 with h1|h1 <;> rcases hσ 2 with h2|h2
  · left; norm_num [h0,h1,h2]
  · right
    refine ⟨3,?_⟩
    funext j
    fin_cases j
    · change σ 0=negSign 3 0; norm_num [h0,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 1=negSign 3 1; norm_num [h1,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 2=negSign 3 2; norm_num [h2,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
  · right
    refine ⟨2,?_⟩
    funext j
    fin_cases j
    · change σ 0=negSign 2 0; norm_num [h0,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 1=negSign 2 1; norm_num [h1,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 2=negSign 2 2; norm_num [h2,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
  · left; norm_num [h0,h1,h2]
  · right
    refine ⟨1,?_⟩
    funext j
    fin_cases j
    · change σ 0=negSign 1 0; norm_num [h0,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 1=negSign 1 1; norm_num [h1,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 2=negSign 1 2; norm_num [h2,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
  · left; norm_num [h0,h1,h2]
  · left; norm_num [h0,h1,h2]
  · right
    refine ⟨0,?_⟩
    funext j
    fin_cases j
    · change σ 0=negSign 0 0; norm_num [h0,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 1=negSign 0 1; norm_num [h1,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    · change σ 2=negSign 0 2; norm_num [h2,negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]

theorem abs_cube_signs (y : Fin 3→ℝ) (hy : ∀ i,1 < |y i|) :
    ∃ σ u : Fin 3→ℝ, (∀j,σ j=1 ∨ σ j= -1) ∧ (∀ j,0<u j) ∧ (∀ j,y j=σ j*(1+u j)) := by
  let σ := fun i : Fin 3 => if y i≥0 then (1:ℝ) else -1
  let u := fun i : Fin 3 => |y i|-1
  refine ⟨σ,u,?_,fun j=>sub_pos.mpr (hy j),?_⟩
  · intro j
    unfold σ
    split <;> simp
  · intro j
    dsimp [σ,u]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_nonpos (le_of_not_ge h)]; ring

theorem sum_cubic_negSigns (t : Fin 3→ℝ) (E : ℝ) (hE : 0≤E) (ht : (∑ i,|t i|)≤E/2) :
    (∑ i : Fin 4,(max 0 (inner3 t (negSign i)))^3)≤E^3/4 := by
  have habs (i : Fin 4) : |inner3 t (negSign i)|≤E/2 := by
    unfold inner3
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    conv_lhs => enter [2,i]; rw [abs_mul]
    have hy j : |negSign i j|=1 := by
      fin_cases i <;> fin_cases j <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    simpa only [hy,mul_one] using ht
  have hh : ∑ i : Fin 4,inner3 t (negSign i)=0 := by
    simp [inner3,negSign,refSign,Fin.sum_univ_four,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.cons_val_three]
    ring
  have H := four_positive_cubes (inner3 t (negSign 0)) (inner3 t (negSign 1))
    (inner3 t (negSign 2)) (inner3 t (negSign 3)) (E/2) (by positivity)
    (habs 0) (habs 1) (habs 2) (habs 3) (by simpa only [Fin.sum_univ_four] using hh)
  rw [Fin.sum_univ_four]
  nlinarith only [H]

#print axioms sum_cubic_negSigns
#print axioms simplex3_mem
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

def diagEntries (E : ℝ) (a : Fin 3→ℝ) (i : Fin 3) := 1+a i-E/2

def circumballModel (E : ℝ) (a t y : Fin 3→ℝ) : Prop :=
  form3 (shapeModel E a t) y-2*inner3 t y≤3-E/2

def octantS (t : Fin 3→ℝ) (i : Fin 4) : ℝ := inner3 t (negSign i)
def octantA (E : ℝ) (a t : Fin 3→ℝ) (i : Fin 4) (j : Fin 3) : ℝ :=
  diagEntries E a j - octantS t i

def negativeHull (E : ℝ) (a t : Fin 3→ℝ) (i : Fin 4) : Set (Fin 3→ℝ) :=
  if 0<octantS t i then
    (fun y : Fin 3→ℝ => negSign i + (toLin' (diagonal (fun j => negSign i j*(2*octantS t i/octantA E a t i j)))) y) '' simplex3
  else ∅

theorem quad_shape_exact (E : ℝ) (a t y : Fin 3→ℝ) :
    form3 (shapeModel E a t) y =
      quad3 (diagEntries E a 0) (diagEntries E a 1) (diagEntries E a 2) (t 0) (t 1) (t 2) (y 0) (y 1) (y 2) := by
  rw [form3_shape]
  simp [diagEntries,quad3,Fin.sum_univ_three]
  ring

theorem inner_sign_bound (E : ℝ) (t σ : Fin 3→ℝ) (ht : (∑j,|t j|)≤E/2)
    (hσ : ∀ j,σ j=1 ∨ σ j= -1) : |inner3 t σ|≤E/2 := by
  unfold inner3
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hy j : |σ j|=1 := by rcases hσ j with h|h <;> norm_num [h]
  simp_rw [abs_mul,hy,mul_one]
  exact ht

theorem positive_octant_impossible_shape (E : ℝ) (a t y σ u : Fin 3→ℝ) (hE : E<1)
    (ha : ∀ j,0≤a j) (haS : (∑ j,a j)=E) (ht : (∑j,|t j|)≤E/2)
    (hV : ∀ z,0≤form3 (shapeModel E a t) z)
    (hσ : ∀ j,σ j=1 ∨ σ j= -1) (hP : σ 0*σ 1*σ 2=1)
    (hU : ∀ j,0<u j) (hy : ∀ j,y j=σ j*(1+u j))
    (hY : circumballModel E a t y) : False := by
  have hs j : (σ j)^2=1 := by rcases hσ j with h|h <;> norm_num [h]
  have ht' : |t 0|+|t 1|+|t 2|≤E/2 := by simpa only [Fin.sum_univ_three] using ht
  have hA : diagEntries E a 0+diagEntries E a 1+diagEntries E a 2=3-E/2 := by
    simp only [Fin.sum_univ_three] at haS
    unfold diagEntries
    linarith only [haS]
  have hv (j : Fin 3) : |t j*σ j|=|t j| := by rcases hσ j with h|h <;> simp [h]
  have hb (j : Fin 3) : -|t j|≤t j*σ j ∧ t j*σ j≤|t j| := abs_le.mp (by rw [hv])
  have h0 : 0<diagEntries E a 0-t 0*σ 0+t 1*σ 1+t 2*σ 2 := by
    unfold diagEntries; linarith only [hE,ht',ha 0,(hb 0).2,(hb 1).1,(hb 2).1]
  have h1 : 0≤diagEntries E a 1-t 1*σ 1+t 0*σ 0+t 2*σ 2 := by
    unfold diagEntries; linarith only [hE,ht',ha 1,(hb 1).2,(hb 0).1,(hb 2).1]
  have h2 : 0≤diagEntries E a 2-t 2*σ 2+t 0*σ 0+t 1*σ 1 := by
    unfold diagEntries; linarith only [hE,ht',ha 2,(hb 2).2,(hb 0).1,(hb 1).1]
  have h' := hV (fun j=>σ j*u j)
  rw [quad_shape_exact] at h'
  unfold circumballModel at hY
  rw [←hA,quad_shape_exact] at hY
  simp only [inner3,Fin.sum_univ_three,hy] at hY
  exact positive_octant_empty _ _ _ _ _ _ _ _ _ _ _ _ (hs 0) (hs 1) (hs 2) hP h0 h1 h2
    (hU 0) (hU 1).le (hU 2).le (by simpa only [mul_assoc] using hY) h'

theorem octantA_positive (E : ℝ) (a t : Fin 3→ℝ) (hE : E<1) (ha : ∀ j,0≤a j)
    (ht : (∑j,|t j|)≤E/2) (i : Fin 4) (j : Fin 3) : 0<octantA E a t i j := by
  have hs : |octantS t i|≤E/2 := by
    apply inner_sign_bound E t _ ht
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
  have hs' := (abs_le.mp hs).2
  unfold octantA diagEntries
  linarith only [ha j,hE,hs']

theorem negative_hull_capture (E : ℝ) (a t y u : Fin 3→ℝ) (hE : E<1)
    (ha : ∀ j,0≤a j) (haS : (∑ j,a j)=E) (ht : (∑j,|t j|)≤E/2)
    (hV : ∀ z,0≤form3 (shapeModel E a t) z)
    (i : Fin 4) (hU : ∀ j,0<u j) (hy : ∀ j,y j=negSign i j*(1+u j))
    (hY : circumballModel E a t y) : y∈negativeHull E a t i := by
  have hA : diagEntries E a 0+diagEntries E a 1+diagEntries E a 2=3-E/2 := by
    simp only [Fin.sum_univ_three] at haS
    unfold diagEntries
    linarith only [haS]
  have h' := hV (fun j=>negSign i j*u j)
  rw [quad_shape_exact] at h'
  unfold circumballModel at hY
  rw [←hA,quad_shape_exact] at hY
  simp only [inner3,Fin.sum_univ_three,hy] at hY
  have hControl := negative_octant_simplex _ _ _ _ _ _ _ _ _ _ _ _
    (negSign_sq i 0) (negSign_sq i 1) (negSign_sq i 2) (negSign_parity i) (by simpa only [mul_assoc] using hY) h'
  have hC : (octantA E a t i 0)*u 0+(octantA E a t i 1)*u 1+(octantA E a t i 2)*u 2≤2*octantS t i := by
    simpa only [octantA,octantS,inner3,Fin.sum_univ_three] using hControl
  clear hControl
  rename' hC => hControl
  have hpos j := octantA_positive E a t hE ha ht i j
  have hS : 0<octantS t i := by
    have H0 := mul_pos (hpos 0) (hU 0)
    have H1 := mul_pos (hpos 1) (hU 1)
    have H2 := mul_pos (hpos 2) (hU 2)
    nlinarith only [hControl,H0,H1,H2]
  unfold negativeHull
  rw [if_pos hS]
  refine ⟨fun j => (octantA E a t i j)*u j/(2*octantS t i),?_ ,?_⟩
  · apply (simplex3_mem _).2
    refine ⟨fun j=>div_nonneg (mul_nonneg (hpos j).le (hU j).le) (by positivity),?_⟩
    rw [←Finset.sum_div]
    apply (div_le_iff₀ (by positivity)).2
    simpa only [Fin.sum_univ_three,one_mul] using hControl
  · ext j
    rw [hy]
    simp only [Pi.add_apply,toLin'_apply,mulVec_diagonal]
    field_simp [(hpos j).ne',hS.ne']

#print axioms negative_hull_capture
#print axioms positive_octant_impossible_shape
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

theorem negativeHull_compact (E : ℝ) (a t : Fin 3→ℝ) (i : Fin 4) :
    IsCompact (negativeHull E a t i) := by
  unfold negativeHull
  split_ifs
  · apply simplex3_compact.image
    exact continuous_const.add (LinearMap.continuous_on_pi _)
  · exact isCompact_empty

theorem negativeHull_volume_upper (hs : UnitSimplexVolume3) (E : ℝ) (a t : Fin 3→ℝ) (hE : E<1)
    (ha : ∀ i,0≤a i) (haS : (∑ i,a i)=E) (ht : (∑j,|t j|)≤E/2) (i : Fin 4) :
    volume (negativeHull E a t i) ≤
      ENNReal.ofReal ((4/3)*(max 0 (octantS t i))^3/(1-E)^2) := by
  let S := octantS t i
  let A := octantA E a t i
  by_cases hS : 0<S
  · rw [negativeHull,if_pos hS,max_eq_right hS.le]
    let N := diagonal (fun j => negSign i j*(2*S/A j))
    have hA j : 0<A j := octantA_positive E a t hE ha ht i j
    have hR j : 0<2*S/A j := div_pos (by positivity) (hA j)
    have hσ j : |negSign i j|=1 := by
      fin_cases i <;> fin_cases j <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
    have hN : N.det≠0 := by
      unfold N
      rw [det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      refine mul_ne_zero ?_ (hR j).ne'
      exact (abs_pos.mp (by rw [hσ j]; norm_num))
    change volume ((fun y : Fin 3→ℝ => negSign i+(toLin' N) y) '' simplex3) ≤ _
    rw [matrix_affine_image_volume N hN (negSign i) simplex3 simplex3_compact,hs,
      ←ENNReal.ofReal_mul (abs_nonneg _)]
    have hdet : |N.det|=(2*S)^3/(A 0*A 1*A 2) := by
      unfold N
      rw [det_diagonal,Fin.prod_univ_three,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul]
      simp only [hσ,one_mul]
      rw [abs_of_pos (hR 0),abs_of_pos (hR 1),abs_of_pos (hR 2)]
      field_simp
    rw [hdet]
    apply ENNReal.ofReal_le_ofReal
    have htA : S≤E/2 := by
      have habs : |S|≤E/2 := by
        apply inner_sign_bound E t _ ht
        intro j
        fin_cases i <;> fin_cases j <;> norm_num [negSign,refSign,Matrix.cons_val_two,Matrix.cons_val_three]
      exact (abs_le.mp habs).2
    have hAn j : 1-E+a j≤A j := by
      change 1-E+a j≤1+a j-E/2-S
      linarith only [htA]
    have hE0 : 0<1-E := sub_pos.mpr hE
    have h0 j : 0≤1-E+a j := by have := ha j; positivity
    have hProd := mul_le_mul (mul_le_mul (hAn 0) (hAn 1) (h0 1) (hA 0).le) (hAn 2) (h0 2) (mul_nonneg (hA 0).le (hA 1).le)
    have HH := triple_octant_denom_lower E (a 0) (a 1) (a 2) hE.le (ha 0) (ha 1) (ha 2)
      (by simpa only [Fin.sum_univ_three] using haS)
    have H := div_le_div_of_nonneg_left (show 0≤(4/3)*S^3 by positivity) (sq_pos_of_pos hE0) (HH.trans hProd)
    change (2*S)^3/(A 0*A 1*A 2)*(1/6)≤(4/3)*S^3/(1-E)^2
    have he : (2*S)^3/(A 0*A 1*A 2)*(1/6) = (4/3)*S^3/(A 0*A 1*A 2) := by ring
    rw [he]
    exact H
  · rw [negativeHull,if_neg hS,measure_empty]
    exact bot_le

#print axioms negativeHull_volume_upper
end
end OSP.PalCircumcontact

namespace OSP.PalCircumcontact
open Set Finset Matrix MeasureTheory
open scoped InnerProductSpace BigOperators Matrix Pointwise
noncomputable section

theorem shape_outside_all_negative (E : ℝ) (a t y : Fin 3→ℝ) (hE : E<1)
    (ha : ∀ j,0≤a j) (haS : (∑ j,a j)=E) (ht : (∑j,|t j|)≤E/2)
    (hV : ∀ z,0≤form3 (shapeModel E a t) z) (hY : circumballModel E a t y)
    (hy : ∀ j,1 < |y j|) :
    ∃ i : Fin 4, y∈negativeHull E a t i := by
  obtain ⟨σ,u,hσ,hU,he⟩ := abs_cube_signs y hy
  rcases signs_parity_exhaust σ hσ with hh|⟨i,rfl⟩
  · exact (positive_octant_impossible_shape E a t y σ u hE ha haS ht hV hσ hh hU he hY).elim
  · exact ⟨i,negative_hull_capture E a t y u hE ha haS ht hV i hU he hY⟩

theorem physical_triple_volume_bound (hs : UnitSimplexVolume3)
    (p : Fin 4→Space) (d R : ℝ) (hd : 0<d) (hR0 : 0≤R)
    (hp : ∀ i j, ‖p i-p j‖≤d) (hR : ∀ i,‖p i‖=R)
    (w : Fin 4→ℝ) (hw : (∑i,w i)=1) (hbal : (∑i,w i • p i)=0)
    (hM : gramSolid p d) (hE : deficitSum p d∈Set.Icc (0:ℝ) (39/100))
    (S : Set Space) (hSR : S ⊆ Metric.closedBall 0 R)
    (hS : ∀ y, axisPoint p y∈S → ∀ j,1 < |y j|) :
    volume3 S≤volume3 (tetraOf p)*(deficitSum p d)^3/(8*(1-deficitSum p d)^2) := by
  let E := deficitSum p d
  let a := pairDeficit p d
  let t := offShape p d
  let V := volume3 (tetraOf p)
  let X := |(axesMatrix p).det|
  let Y : Fin 4→Set Space := fun i => axisPoint p '' negativeHull E a t i
  let k i := (4/3)*(max 0 (octantS t i))^3/(1-E)^2
  have hx : 0≤X := abs_nonneg _
  have he0 : 0≤E := hE.1
  have he : E<1 := hE.2.trans_lt (by norm_num)
  have hA i : 0≤a i := add_nonneg (deficit_nonneg p d hd hp _ _) (deficit_nonneg p d hd hp _ _)
  have hsum : (∑ i,a i)=E := deficit_sum_groups p d
  have ht : (∑i,|t i|)≤E/2 := by
    rw [←hsum,Finset.sum_div]
    exact sum_le_sum (fun i _ => t_shape_abs p d hd hp i)
  have hM0 (z : Fin 3→ℝ) : 0≤form3 (shapeModel E a t) z := by
    rw [←gram_eq_shapeModel p d hd]
    exact (mul_nonneg (Classical.choose_spec hM).1.le
      (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).trans ((Classical.choose_spec hM).2 z)
  have hSY : S⊆⋃ i,Y i := by
    intro z hz
    have ha := hSR hz
    have hj : Function.Surjective (axisPoint p) := by
      intro z
      obtain ⟨y,hy⟩ := (axesLinear_bijective p d hd hp he).2 (z-affineCenter p)
      exact ⟨y,by unfold axisPoint; rw [hy]; abel⟩
    obtain ⟨y,rfl⟩ := hj z
    have hf := (axisPoint_ball p d R hd hR0 w hR hw hbal y).1 ha
    rw [gram_eq_shapeModel p d hd] at hf
    have he' : inner3 y t=inner3 t y := by simp only [inner3]; congr 1; funext j; ring
    change form3 (shapeModel E a t) y-2*inner3 y t≤3-E/2 at hf
    rw [he'] at hf
    obtain ⟨i,hi⟩ := shape_outside_all_negative E a t y he hA hsum ht hM0 hf (hS y hz)
    exact mem_iUnion.mpr ⟨i,⟨y,hi,rfl⟩⟩
  have hkk i : 0≤k i := by dsimp [k]; positivity
  have hY (i : Fin 4) : volume (Y i)≤ENNReal.ofReal (X*k i) := by
    dsimp only [Y]
    rw [axisPoint_image_volume p d hd hp he _ (negativeHull_compact E a t i),ENNReal.ofReal_mul hx]
    exact mul_le_mul' le_rfl (negativeHull_volume_upper hs E a t he hA hsum ht i)
  have hZ := (measure_mono (μ:=volume) hSY).trans (measure_iUnion_le Y)
  rw [tsum_fintype] at hZ
  have hZ' := hZ.trans (sum_le_sum (fun i (_:i∈Finset.univ) => hY i))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hx (hkk i)),←mul_sum] at hZ'
  have hRZ : volume3 S≤X*(∑i,k i) := by
    unfold volume3
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ'
    rwa [ENNReal.toReal_ofReal (mul_nonneg hx (sum_nonneg fun i _ => hkk i))] at hh
  have hS' := sum_cubic_negSigns t E he0 ht
  have hk : (∑ i,k i)≤E^3/(3*(1-E)^2) := by
    change (∑ i,(4/3)*(max 0 (octantS t i))^3/(1-E)^2)≤_
    rw [←sum_div,←mul_sum]
    have hL := mul_le_mul_of_nonneg_left hS' (by norm_num : (0:ℝ)≤4/3)
    apply (div_le_div_of_nonneg_right hL (sq_nonneg _)).trans_eq
    field_simp [(sub_pos.mpr he).ne'] <;> ring
  apply hRZ.trans
  have HV := tetraOf_volume_exact hs p d hd hp he
  change V=(8/3)*X at HV
  change X*(∑i,k i)≤V*E^3/(8*(1-E)^2)
  rw [HV]
  exact (mul_le_mul_of_nonneg_left hk hx).trans_eq (by field_simp [(sub_pos.mpr he).ne'] <;> ring)

#print axioms physical_triple_volume_bound
end
end OSP.PalCircumcontact
