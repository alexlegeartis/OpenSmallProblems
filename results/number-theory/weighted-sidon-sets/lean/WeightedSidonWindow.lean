import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset BigOperators
namespace OSP.WeightedSidon

noncomputable def corrZ (n : ℕ) (f : ℤ→ℝ) (d : ℤ) : ℝ :=
  ∑ x∈Icc (1:ℤ) n, f x*f (x+d)

lemma sum_pair_shifts (n u : ℕ) (f : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0)
    {i j : ℕ} (hi : i<u) (h' : i ≤ j) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, f (y+i)*f (y+j))=corrZ n f ((j:ℤ)-i) := by
  classical
  let A := Icc (1-(u:ℤ):ℤ) n
  let B := Icc (1:ℤ) (n:ℤ)
  let P := A.filter fun y : ℤ => y+(i:ℤ)∈B
  have h0 : (∑ y∈A, f (y+i)*f (y+j)) = ∑ y∈P, f (y+i)*f (y+j) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hy'
    have hh : y+(i:ℤ)∉B := fun h => hy' (mem_filter.mpr ⟨hy,h⟩)
    have ht : y+(i:ℤ)<1 ∨ (n:ℤ)<y+i := by
      have hh' : ¬ (1≤y+(i:ℤ) ∧ y+(i:ℤ)≤n) := by simpa [B] using hh
      omega
    rw [hsupp _ ht,zero_mul]
  change (∑ y∈A, f (y+i)*f (y+j))=_
  rw [h0]
  unfold corrZ
  apply Finset.sum_bij (fun (y : ℤ) _ => y+(i:ℤ))
  · intro y hy
    exact (mem_filter.mp hy).2
  · intro x y hx hy h
    omega
  · intro x hx
    have hx' := mem_Icc.mp hx
    let y := x-(i:ℤ)
    have hy : y∈P := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ?_,?_⟩
      · constructor <;> dsimp [y] <;> omega
      · have he : y+(i:ℤ)=x := by dsimp [y]; omega
        rwa [he]
    exact ⟨y,hy,by dsimp [y]; omega⟩
  · intro y _
    have hy : y+(j:ℤ)=(y+(i:ℤ))+((j:ℤ)-i) := by omega
    rw [←hy]

lemma sum_shift_mass (n u : ℕ) (f : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0) {i : ℕ} (hi : i<u) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, f (y+i)) = ∑ x∈Icc (1:ℤ) n,f x := by
  classical
  let A := Icc (1-(u:ℤ):ℤ) n
  let B := Icc (1:ℤ) (n:ℤ)
  let P := A.filter fun y : ℤ => y+(i:ℤ)∈B
  have h0 : (∑ y∈A, f (y+i)) = ∑ y∈P, f (y+i) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hy'
    have hh : y+(i:ℤ)∉B := fun h => hy' (mem_filter.mpr ⟨hy,h⟩)
    have ht : y+(i:ℤ)<1 ∨ (n:ℤ)<y+i := by
      have hh' : ¬ (1≤y+(i:ℤ) ∧ y+(i:ℤ)≤n) := by simpa [B] using hh
      omega
    exact hsupp _ ht
  change (∑ y∈A, f (y+i))=_
  rw [h0]
  apply Finset.sum_bij (fun (y : ℤ) _ => y+(i:ℤ))
  · intro y hy
    exact (mem_filter.mp hy).2
  · intro x y hx hy h
    omega
  · intro x hx
    have hx' := mem_Icc.mp hx
    let y := x-(i:ℤ)
    have hy : y∈P := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ?_,?_⟩
      · constructor <;> dsimp [y] <;> omega
      · have he : y+(i:ℤ)=x := by dsimp [y]; omega
        rwa [he]
    exact ⟨y,hy,by dsimp [y]; omega⟩
  · intro y _
    rfl

noncomputable def window (u : ℕ) (f : ℤ→ℝ) (y : ℤ) : ℝ :=
  (∑ i∈range u, f (y+i))/u

lemma total_window_mass (n u : ℕ) (hu : 0<u) (f : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, window u f y)=∑ x∈Icc (1:ℤ) n, f x := by
  have hnz : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
  unfold window
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,sum_comm]
  have hs : (∑ i∈range u, ∑ y∈Icc (1-(u:ℤ):ℤ) n, f (y+i)) =
      ∑ _i∈range u, ∑ x∈Icc (1:ℤ) n,f x :=
    sum_congr rfl (fun _ hi => sum_shift_mass n u f hsupp (mem_range.mp hi))
  rw [hs]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp

#print axioms sum_pair_shifts
#print axioms total_window_mass

noncomputable def excessZ (n : ℕ) (f : ℤ→ℝ) (d : ℤ) : ℝ :=
  max 0 (corrZ n f d-1)

noncomputable def windowExcess (n u : ℕ) (f : ℤ→ℝ) : ℝ :=
  ∑ d∈Icc (1:ℤ) u, excessZ n f d

lemma excess_sum_each_side (n u : ℕ) (f : ℤ→ℝ) {i : ℕ} (hi : i<u) :
    (∑ j∈range u, if j=i then 0 else excessZ n f |(j:ℤ)-i|) ≤ 2*windowExcess n u f := by
  classical
  let U := range u
  let V := Icc (1:ℤ) (u:ℤ)
  let b (j : ℕ) : ℝ := excessZ n f |(j:ℤ)-i|
  have h1 : (∑ j∈U.filter (fun j => i < j), b j) ≤ windowExcess n u f := by
    let p (j : ℕ) : ℤ := (j:ℤ)-i
    have hh : ((U.filter (fun j => i < j)).image p)⊆V := by
      rintro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨hju,hij⟩ := mem_filter.mp hj
      have hju' := mem_range.mp hju
      exact mem_Icc.mpr ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩
    have hz := sum_le_sum_of_subset_of_nonneg (f:=excessZ n f) hh (fun _ _ _ => le_max_left _ _)
    rw [sum_image (fun j _ k _ h => by dsimp [p] at h; omega)] at hz
    refine (sum_congr rfl (fun j hj => ?_)).le.trans hz
    have hj' := (mem_filter.mp hj).2
    have hn : 0≤(j:ℤ)-i := by omega
    simp [b,p,abs_of_nonneg hn]
  have h2 : (∑ j∈U.filter (fun j => j < i), b j) ≤ windowExcess n u f := by
    let p (j : ℕ) : ℤ := (i:ℤ)-j
    have hh : ((U.filter (fun j => j < i)).image p)⊆V := by
      rintro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨hju,hij⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩
    have hz := sum_le_sum_of_subset_of_nonneg (f:=excessZ n f) hh (fun _ _ _ => le_max_left _ _)
    rw [sum_image (fun j _ k _ h => by dsimp [p] at h; omega)] at hz
    refine (sum_congr rfl (fun j hj => ?_)).le.trans hz
    have hj' := (mem_filter.mp hj).2
    have hn : (j:ℤ)-i≤0 := by omega
    rw [show b j=excessZ n f (-((j:ℤ)-i)) by simp [b,abs_of_nonpos hn]]
    congr 1
    dsimp [p]
    omega
  rw [sum_filter] at h1 h2
  have hsum : (∑ j∈U, if j=i then 0 else b j) =
      (∑ j∈U, if i < j then b j else 0)+(∑ j∈U, if j < i then b j else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · have h1 : j≠i := by omega
      have h2 : ¬j < i := by omega
      simp [h,h1,h2]
    · subst j
      simp
    · have h1 : j≠i := by omega
      have h2 : ¬i < j := by omega
      simp [h,h1,h2]
  change (∑ j∈U, if j=i then 0 else b j)≤_
  rw [hsum]
  linarith

lemma window_square_bound (n u : ℕ) (hu : 0<u) (f : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, (window u f y)^2) ≤
      (corrZ n f 0+(u:ℝ)-1+2*windowExcess n u f)/u := by
  classical
  let U := range u
  let A := Icc (1-(u:ℤ):ℤ) (n:ℤ)
  have hU : 0<(u:ℝ) := by exact_mod_cast hu
  have hsq (y : ℤ) : (window u f y)^2 =
      (∑ i∈U,∑ j∈U, f (y+i)*f (y+j))/(u:ℝ)^2 := by
    unfold window
    rw [div_pow,sq,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  simp_rw [hsq]
  have hmerge (i j : ℕ) (hi : i∈U) (hj : j∈U) :
      (∑ y∈A,f (y+i)*f (y+j)) = corrZ n f |(j:ℤ)-i| := by
    by_cases h : i ≤ j
    · have he : 0≤(j:ℤ)-i := by omega
      rw [abs_of_nonneg he]
      exact sum_pair_shifts n u f hsupp (mem_range.mp hi) h
    · have h' : j ≤ i := by omega
      have he : (j:ℤ)-i≤0 := by omega
      rw [abs_of_nonpos he,show -((j:ℤ)-i)=(i:ℤ)-j by omega]
      rw [show (∑ y∈A,f (y+i)*f (y+j))=∑ y∈A,f (y+j)*f (y+i) by simp [mul_comm]]
      exact sum_pair_shifts n u f hsupp (mem_range.mp hj) h'
  have htot : (∑ y∈A,∑ i∈U,∑ j∈U, f (y+i)*f (y+j)) =
      ∑ i∈U,∑ j∈U,corrZ n f |(j:ℤ)-i| := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => hmerge i j hi hj)
  change (∑ y∈A, _ / (u:ℝ)^2)≤_
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,htot]
  have hone (i : ℕ) (hi : i∈U) : (∑ j∈U,corrZ n f |(j:ℤ)-i|) ≤
      corrZ n f 0+(u:ℝ)-1+2*windowExcess n u f := by
    have hpt (j : ℕ) :
        corrZ n f |(j:ℤ)-i| ≤ (if j=i then corrZ n f 0 else 1)+
          (if j=i then 0 else excessZ n f |(j:ℤ)-i|) := by
      by_cases h : j=i
      · subst j
        simp
      · simp only [if_neg h]
        have hz := le_max_right (0:ℝ) (corrZ n f |(j:ℤ)-i|-1)
        unfold excessZ
        linarith
    have hm := sum_le_sum (s:=U) (fun j _ => hpt j)
    rw [sum_add_distrib] at hm
    have hs := excess_sum_each_side n u f (mem_range.mp hi)
    have h1 : (∑ j∈U, if j=i then corrZ n f 0 else (1:ℝ)) =
        corrZ n f 0+(u:ℝ)-1 := by
      have he : (∑ j∈U.erase i, if j=i then corrZ n f 0 else (1:ℝ)) =
          ∑ _j∈U.erase i,(1:ℝ) := by
        apply sum_congr rfl
        intro j hj
        rw [if_neg (mem_erase.mp hj).1]
      have hz := sum_erase_add (s:=U) (f:=fun j => if j=i then corrZ n f 0 else (1:ℝ)) hi
      rw [he,if_pos rfl,sum_const,card_erase_of_mem hi] at hz
      have hcu : U.card=u := card_range _
      rw [hcu] at hz
      simp only [nsmul_eq_mul,mul_one,Nat.cast_sub hu,Nat.cast_one] at hz
      linarith
    rw [h1] at hm
    exact hm.trans (by linarith)
  let R := corrZ n f 0+(u:ℝ)-1+2*windowExcess n u f
  have htotal := sum_le_sum (s:=U) fun i hi => hone i hi
  change (∑ i∈U,∑ j∈U,corrZ n f |(j:ℤ)-i|)≤∑ _i∈U,R at htotal
  rw [sum_const,show U.card=u from card_range u,nsmul_eq_mul] at htotal
  have hz := mul_le_mul_of_nonneg_right htotal (inv_nonneg.mpr (sq_nonneg (u:ℝ)))
  refine hz.trans_eq ?_
  change ((u:ℝ)*R)*((u:ℝ)^2)⁻¹=R*(u:ℝ)⁻¹
  field_simp

#print axioms window_square_bound

lemma sum_shift_test (n u : ℕ) (f J : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0)
    {i : ℕ} (hi : i<u) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, f (y+i)*J y)=∑ x∈Icc (1:ℤ) n, f x*J (x-i) := by
  classical
  let A := Icc (1-(u:ℤ):ℤ) n
  let B := Icc (1:ℤ) (n:ℤ)
  let P := A.filter fun y : ℤ => y+(i:ℤ)∈B
  have h0 : (∑ y∈A, f (y+i)*J y) = ∑ y∈P, f (y+i)*J y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hy'
    have hh : y+(i:ℤ)∉B := fun h => hy' (mem_filter.mpr ⟨hy,h⟩)
    have ht : y+(i:ℤ)<1 ∨ (n:ℤ)<y+i := by
      have hh' : ¬ (1≤y+(i:ℤ) ∧ y+(i:ℤ)≤n) := by simpa [B] using hh
      omega
    rw [hsupp _ ht,zero_mul]
  change (∑ y∈A, f (y+i)*J y)=_
  rw [h0]
  apply Finset.sum_bij (fun (y : ℤ) _ => y+(i:ℤ))
  · intro y hy
    exact (mem_filter.mp hy).2
  · intro x y hx hy h
    omega
  · intro x hx
    have hx' := mem_Icc.mp hx
    let y := x-(i:ℤ)
    have hy : y∈P := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ?_,?_⟩
      · constructor <;> dsimp [y] <;> omega
      · have he : y+(i:ℤ)=x := by dsimp [y]; omega
        rwa [he]
    exact ⟨y,hy,by dsimp [y]; omega⟩
  · intro y _
    have hy : y+(i:ℤ)-i=y := by omega
    rw [hy]

lemma window_sum_test (n u : ℕ) (hu : 0<u) (f J : ℤ→ℝ)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0) :
    (∑ y∈Icc (1-(u:ℤ):ℤ) n, window u f y*J y) =
    (∑ i∈range u, ∑ x∈Icc (1:ℤ) n, f x*J (x-i))/u := by
  have h (y : ℤ) : window u f y*J y =
      (∑ i∈range u, f (y+i)*J y)/(u:ℝ) := by
    unfold window
    rw [←sum_mul]
    ring
  simp_rw [h,div_eq_mul_inv]
  rw [←sum_mul,sum_comm]
  apply congrArg (fun q : ℝ => q*(u:ℝ)⁻¹)
  exact sum_congr rfl (fun i hi => sum_shift_test n u f J hsupp (mem_range.mp hi))

def band (l r : ℤ) (x : ℤ) : ℝ := if l≤x ∧ x≤r then 1 else 0

noncomputable def innerBand (l r : ℤ) (u : ℕ) : Finset ℤ :=
  Icc l (l+u) ∪ Icc r (r+u)
noncomputable def outerBand (l r : ℤ) (u : ℕ) : Finset ℤ :=
  Icc (l-u) (l+u) ∪ Icc (r-u) (r+u)

noncomputable def deltaIndicator (B : Finset ℤ) (x : ℤ) : ℝ :=
  if x∈B then 1 else 0

lemma band_shift_pointwise {l r x : ℤ} {i u : ℕ} (hi : i<u) :
    |band l r x-band l r (x-i)| ≤ deltaIndicator (innerBand l r u) x := by
  classical
  unfold band
  by_cases h : l≤x ∧ x≤r <;> by_cases hh : l≤x-(i:ℤ) ∧ x-(i:ℤ)≤r
  · simp only [if_pos h,if_pos hh,sub_self,abs_zero]
    unfold deltaIndicator
    split <;> norm_num
  · have h1 : x∈innerBand l r u := by
      have hx := h.1
      have hy := h.2
      simp [innerBand]
      omega
    simp only [if_pos h,if_neg hh,deltaIndicator,if_pos h1]
    norm_num
  · have h1 : x∈innerBand l r u := by
      have hx := hh.1
      have hy := hh.2
      simp [innerBand]
      omega
    simp only [if_neg h,if_pos hh,deltaIndicator,if_pos h1]
    norm_num
  · simp only [if_neg h,if_neg hh,sub_self,abs_zero]
    unfold deltaIndicator
    split <;> norm_num

lemma inner_to_outer {l r x : ℤ} {i u : ℕ} (hi : i<u)
    (hx : x∈innerBand l r u) : x-(i:ℤ)∈outerBand l r u := by
  simp [innerBand,outerBand] at *
  omega

lemma boundary_card (l r : ℤ) (u : ℕ) : (outerBand l r u).card≤4*u+2 := by
  classical
  unfold outerBand
  apply (card_union_le ..).trans
  rw [Int.card_Icc,Int.card_Icc]
  omega

lemma average_band_bound (n u : ℕ) (hu : 0<u) (f : ℤ→ℝ) (hfn : ∀ x, 0≤f x)
    (hsupp : ∀ x, x<1 ∨ (n:ℤ)<x → f x=0) (l r : ℤ) :
    |(∑ x∈Icc (1:ℤ) n, f x*band l r x) -
      (∑ y∈Icc (1-(u:ℤ):ℤ) n, window u f y*band l r y)| ≤
      Real.sqrt (4*(u:ℝ)+2)*Real.sqrt (∑ y∈Icc (1-(u:ℤ):ℤ) n, (window u f y)^2) := by
  classical
  let A := Icc (1-(u:ℤ):ℤ) (n:ℤ)
  let B := Icc (1:ℤ) (n:ℤ)
  let U := range u
  let J := band l r
  let B₁ := innerBand l r u
  let B₂ := outerBand l r u
  let D := ∑ x∈B, f x*J x
  let M := ∑ x∈B, f x*deltaIndicator B₁ x
  have hU : 0<(u:ℝ) := by exact_mod_cast hu
  have hx (i : ℕ) (hi : i∈U) :
      |D-(∑ x∈B, f x*J (x-i))|≤M := by
    unfold D M
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro x _
    rw [←mul_sub,abs_mul,abs_of_nonneg (hfn x)]
    exact mul_le_mul_of_nonneg_left (band_shift_pointwise (mem_range.mp hi)) (hfn x)
  have hconst (x : ℝ) : ∑ _i∈U,x=(u:ℝ)*x := by
    dsimp [U]
    simp [nsmul_eq_mul]
  have hshift : (∑ y∈A, window u f y*J y) =
      (∑ i∈U,∑ x∈B, f x*J (x-i))/(u:ℝ) :=
    window_sum_test n u hu f J hsupp
  have h1 : |D-(∑ y∈A, window u f y*J y)|≤M := by
    rw [hshift]
    have hnum : D-(∑ i∈U,∑ x∈B,f x*J (x-i))/(u:ℝ) =
        (∑ i∈U, (D-(∑ x∈B,f x*J (x-i))))/(u:ℝ) := by
      rw [sum_sub_distrib,hconst]
      field_simp
    rw [hnum,abs_div,abs_of_pos hU]
    apply (div_le_iff₀ hU).mpr
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hx).trans_eq
      ((hconst M).trans (mul_comm ..)))
  have h2 : M≤∑ y∈A, window u f y*deltaIndicator B₂ y := by
    rw [window_sum_test n u hu f (deltaIndicator B₂) hsupp]
    apply (le_div_iff₀ hU).mpr
    rw [mul_comm M,←hconst M]
    apply sum_le_sum
    intro i hi
    unfold M
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hfn x)
    by_cases hx : x∈B₁
    · have hh : x-(i:ℤ)∈B₂ := inner_to_outer (mem_range.mp hi) hx
      simp [deltaIndicator,hx,hh]
    · unfold deltaIndicator
      rw [if_neg hx]
      split <;> norm_num
  have hc : (∑ y∈A, (deltaIndicator B₂ y)^2) ≤4*(u:ℝ)+2 := by
    simp only [deltaIndicator]
    have hz (y : ℤ) : (if y∈B₂ then (1:ℝ) else 0)^2=if y∈B₂ then 1 else 0 := by
      split <;> norm_num
    simp_rw [hz]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hv : (A.filter (fun y => y∈B₂)).card≤B₂.card :=
      card_le_card (fun _ hh => (mem_filter.mp hh).2)
    exact_mod_cast hv.trans (boundary_card l r u)
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt A (window u f) (deltaIndicator B₂)
  refine (h1.trans h2).trans (hcauchy.trans ?_)
  rw [mul_comm (Real.sqrt (4*(u:ℝ)+2))]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _)

#print axioms average_band_bound
end OSP.WeightedSidon
