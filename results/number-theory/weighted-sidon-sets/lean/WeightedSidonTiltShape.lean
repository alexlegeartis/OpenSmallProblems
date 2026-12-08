import WeightedSidonPressure
import WeightedSidonWindow
open Finset BigOperators
namespace OSP.WeightedSidon

noncomputable def onPart (P : Finset ℕ) (x : ℤ) : ℝ :=
  if x∈P.image Int.ofNat then 1 / Real.sqrt P.card else 0

noncomputable def recordPhi {n : ℕ} (S : RecordScheme n) (r : S.records) (x : ℤ) : ℝ :=
  ∑ P∈S.parts r,onPart P x

lemma intSite_bounds {n x : ℕ} (h : x∈carrier n) : 1≤(x:ℤ) ∧ (x:ℤ)≤n := by
  obtain ⟨y,hy,hyx⟩ := mem_image.mp h
  have hn := mem_range.mp hy
  change y+1=x at hyx
  omega

lemma intPart_subset {n : ℕ} {P : Finset ℕ} (h : P⊆carrier n) :
    P.image Int.ofNat ⊆ Icc (1:ℤ) (n:ℤ) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_Icc.mpr (intSite_bounds (h hx))

lemma recordPhi_supp {n : ℕ} (S : RecordScheme n) (r : S.records) :
    ∀ x, x<1 ∨ (n:ℤ)<x → recordPhi S r x=0 := by
  intro x hx
  unfold recordPhi
  apply sum_eq_zero
  intro P hP
  unfold onPart
  have h : x∉P.image Int.ofNat := by
    intro hh
    have ht := mem_Icc.mp (intPart_subset (S.parts_inside r P hP) hh)
    omega
  simp only [if_neg h]

lemma recordPhi_nonneg {n : ℕ} (S : RecordScheme n) (r : S.records) (x : ℤ) :
    0≤recordPhi S r x := by
  unfold recordPhi onPart
  apply sum_nonneg
  intro P _
  split <;> positivity

lemma recordPhi_le_one {n : ℕ} (S : RecordScheme n) (r : S.records) (x : ℤ) :
    recordPhi S r x≤1 := by
  classical
  unfold recordPhi
  by_cases h : ∃ P∈S.parts r, x∈P.image Int.ofNat
  · obtain ⟨P,hP,hx⟩ := h
    rw [sum_eq_single P]
    · rw [onPart,if_pos hx]
      have hh := card_pos.mpr (S.parts_nonempty r P hP)
      have hr : 1≤Real.sqrt (P.card:ℝ) := by
        have h0 : (1:ℝ)≤P.card := by exact_mod_cast hh
        simpa using Real.sqrt_le_sqrt h0
      exact (div_le_iff₀ (by linarith)).mpr (by simpa using hr)
    · intro Q hQ hQP
      rw [onPart]
      have hn : x∉Q.image Int.ofNat := by
        intro hy
        obtain ⟨a,ha,he⟩ := mem_image.mp hx
        obtain ⟨b,hb,hf⟩ := mem_image.mp hy
        have hab : a=b := Int.ofNat.inj (he.trans hf.symm)
        have hd := S.parts_disjoint r hQ hP hQP
        exact Finset.disjoint_left.mp hd hb (hab ▸ ha)
      rw [if_neg hn]
    · simp [hP]
  · have hh : (∑ P∈S.parts r,onPart P x)=0 := by
      apply sum_eq_zero
      intro P hP
      exact if_neg (fun hx => h ⟨P,hP,hx⟩)
    rw [hh]
    norm_num

lemma sum_recordPhi {n : ℕ} (S : RecordScheme n) (r : S.records) :
    (∑ x∈Icc (1:ℤ) n,recordPhi S r x)=partMass S r := by
  classical
  unfold recordPhi partMass
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  have hSub := intPart_subset (S.parts_inside r P hP)
  unfold onPart
  have hF : ((Icc (1:ℤ) n).filter (fun x => x∈P.image Int.ofNat))=P.image Int.ofNat := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hSub h,h⟩⟩
  rw [←sum_filter,hF,sum_const]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h), nsmul_eq_mul]
  have hp : 0<Real.sqrt (P.card:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast card_pos.mpr (S.parts_nonempty r P hP))
  have hs := Real.sq_sqrt (Nat.cast_nonneg P.card)
  field_simp
  nlinarith

lemma recordPhi_corr0 {n : ℕ} (S : RecordScheme n) (r : S.records) :
    corrZ n (recordPhi S r) 0≤partMass S r := by
  unfold corrZ
  rw [←sum_recordPhi S r]
  apply sum_le_sum
  intro x _
  rw [add_zero]
  exact mul_le_of_le_one_right (recordPhi_nonneg S r x) (recordPhi_le_one S r x)

#print axioms recordPhi_corr0

noncomputable def countBand (J : ℤ→ℝ) (P : Finset ℕ) : ℕ :=
  (P.filter fun x : ℕ => J x=1).card

lemma sum_recordPhi_band {n : ℕ} (S : RecordScheme n) (r : S.records) (l b : ℤ) :
    (∑ x∈Icc (1:ℤ) n, recordPhi S r x*band l b x)=
      ∑ P∈S.parts r, (countBand (band l b) P:ℝ)/Real.sqrt P.card := by
  classical
  unfold recordPhi
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  let Q := P.filter fun x : ℕ => band l b x=1
  have hs := intPart_subset (S.parts_inside r P hp)
  have hz (x : ℤ) : onPart P x*band l b x =
      if x∈Q.image Int.ofNat then 1/Real.sqrt (P.card:ℝ) else 0 := by
    have hq : x∈Q.image Int.ofNat ↔ x∈P.image Int.ofNat ∧ band l b x=1 := by
      unfold Q
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨y,⟨hy,hy1⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,hy1⟩
      · rintro ⟨⟨y,hy,rfl⟩,hy1⟩
        exact ⟨y,⟨hy,hy1⟩,rfl⟩
    rw [onPart]
    by_cases h : x∈P.image Int.ofNat
    · by_cases hx : l≤x ∧ x≤b
      · have hh : band l b x=1 := if_pos hx
        rw [if_pos h,hh,if_pos (hq.mpr ⟨h,hh⟩),mul_one]
      · have hh : band l b x=0 := if_neg hx
        rw [if_pos h,hh,mul_zero,if_neg (fun hz => zero_ne_one (hh.symm.trans (hq.mp hz).2))]
    · rw [if_neg h,zero_mul,if_neg (fun hz => h (hq.mp hz).1)]
  simp_rw [hz]
  have hsub : Q.image Int.ofNat ⊆ Icc (1:ℤ) (n:ℤ) :=
    (image_mono Int.ofNat (filter_subset _ _)).trans hs
  have hh : ((Icc (1:ℤ) n).filter fun x => x∈Q.image Int.ofNat)=Q.image Int.ofNat := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  rw [←sum_filter,hh,sum_const,card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h),nsmul_eq_mul]
  unfold countBand
  ring

noncomputable def siteTilt (c h : ℝ) (l b : ℤ) (x : ℕ) : ℝ :=
  c*Real.exp (h*band l b x)

lemma siteTilt_pos (c h : ℝ) (l b : ℤ) (hc : 0<c) (x : ℕ) :
    0<siteTilt c h l b x := mul_pos hc (Real.exp_pos _)

lemma tilted_part_sum (P : Finset ℕ) (c h : ℝ) (l b : ℤ) :
    (∑ x∈P,siteTilt c h l b x) =
    c*(P.card+(countBand (band l b) P:ℝ)*(Real.exp h-1)) := by
  classical
  unfold siteTilt countBand
  let J (x : ℕ) : Prop := band l b x=1
  have ht (x : ℕ) :
      c*Real.exp (h*band l b x)=c+(if J x then c*(Real.exp h-1) else 0) := by
    by_cases h₁ : l≤(x:ℤ) ∧ (x:ℤ)≤b
    · have hx : band l b x=1 := if_pos h₁
      have hy : J x := hx
      rw [if_pos hy,hx,mul_one]
      ring
    · have hx : band l b x=0 := if_neg h₁
      have hy : ¬J x := by simp [J,hx]
      rw [if_neg hy,hx,mul_zero,Real.exp_zero,mul_one, add_zero]
  simp_rw [ht]
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const]
  simp_rw [nsmul_eq_mul]
  unfold J
  ring

#print axioms sum_recordPhi_band
#print axioms tilted_part_sum

lemma log_partition_bound (n : ℕ) (S : RecordScheme n) (w : ℕ→ℝ)
    (hw : ∀ x, 0<w x) (d m W B : ℝ) (hW : 1≤W)
    (hwb : ∀ x, w x≤W) (hCount : (S.records.card:ℝ)≤Real.exp d)
    (hRemoved : ∀ r, ((S.removed r).card:ℝ)≤m)
    (hParts : ∀ r, (∑ P∈S.parts r,Real.log (1+∑ x∈P,w x))≤B) :
    Real.log (partition n w)≤d+m*Real.log W+B := by
  classical
  have hprod (A : Finset ℕ) : 0<∏ x∈A,w x := prod_pos (fun x _ => hw x)
  have hpart (P : Finset ℕ) : 0<1+∑ x∈P,w x := by
    have hh := sum_nonneg (s:=P) (fun x _ => (hw x).le)
    linarith
  have ph (r : S.records) : (∏ x∈S.removed r,w x)≤Real.exp (m*Real.log W) := by
    rw [←Real.exp_log (hprod _),Real.exp_le_exp,Real.log_prod (fun x _ => (hw x).ne')]
    calc
      _≤∑ _x∈S.removed r,Real.log W := sum_le_sum (fun x _ => Real.log_le_log (hw x) (hwb x))
      _ = _ := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRemoved r) (Real.log_nonneg hW)
  have qh (r : S.records) : (∏ P∈S.parts r, (1+∑ x∈P,w x))≤Real.exp B := by
    rw [←Real.exp_log (prod_pos (fun P _ => hpart P)),Real.exp_le_exp,
      Real.log_prod (fun P _ => (hpart P).ne')]
    exact hParts r
  have h := partition_of_real_record_scheme S w (fun x => (hw x).le)
  have hb : partition n w≤Real.exp (d+m*Real.log W+B) := by
    apply h.trans
    calc
      _≤∑ _r : S.records,Real.exp (m*Real.log W)*Real.exp B := by
        apply sum_le_sum
        intro r _
        exact mul_le_mul (ph r) (qh r) (prod_nonneg (fun P _ => (hpart P).le)) (Real.exp_pos _).le
      _ = (S.records.card:ℝ)*(Real.exp (m*Real.log W)*Real.exp B) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp d*(Real.exp (m*Real.log W)*Real.exp B) := mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = _ := by rw [Real.exp_add,Real.exp_add]; ring
  simpa only [Real.log_exp] using Real.log_le_log (partition_pos n w (fun x => (hw x).le)) hb

noncomputable def windowSquare (n u : ℕ) (f : ℤ→ℝ) := ∑ y∈Icc (1-(u:ℤ)) (n:ℤ), (window u f y)^2

theorem smoothed_part_bound {n u : ℕ} (hu : 0<u) (S : RecordScheme n) (r : S.records)
    (c h A T : ℝ) (hT : 0≤T) (l b : ℤ)
    (hp : ∀ P∈S.parts r, Real.log (1+∑ x∈P,siteTilt c h l b x)
      ≤ A*Real.sqrt P.card + (h*T)*((countBand (band l b) P:ℝ)/Real.sqrt P.card)) :
    (∑ P∈S.parts r, Real.log (1+∑ x∈P,siteTilt c h l b x)) ≤
      Real.sqrt (windowSquare n u (recordPhi S r)) *
        Real.sqrt (∑ y∈Icc (1-(u:ℤ)) (n:ℤ), (A+(h*T)*band l b y)^2)
      + (|h| *T)*(Real.sqrt (4*(u:ℝ)+2)*Real.sqrt (windowSquare n u (recordPhi S r))) := by
  classical
  let f := recordPhi S r
  let U := Icc (1-(u:ℤ)) (n:ℤ)
  let J := band l b
  have h1 := sum_le_sum hp
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h1
  change _ ≤ A*partMass S r + (h*T)*_ at h1
  rw [←sum_recordPhi_band S r l b,←sum_recordPhi S r] at h1
  have h0 := total_window_mass n u hu f (recordPhi_supp S r)
  have hb := average_band_bound n u hu f (recordPhi_nonneg S r) (recordPhi_supp S r) l b
  change |(∑ x∈Icc (1:ℤ) n,f x*J x)-(∑ y∈U,window u f y*J y)|≤
    Real.sqrt (4*(u:ℝ)+2)*Real.sqrt (windowSquare n u f) at hb
  have hd := mul_le_mul_of_nonneg_left hb (show 0≤|h| *T by positivity)
  rw [←abs_of_nonneg hT,←abs_mul,←abs_mul,mul_sub] at hd
  have hd2 := (le_abs_self _).trans hd
  rw [abs_mul,abs_of_nonneg hT] at hd2
  have hs : A*(∑ y∈U,window u f y)+(h*T)*(∑ y∈U,window u f y*J y) =
      ∑ y∈U, window u f y*(A+(h*T)*J y) := by
    rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  change _≤ A*(∑ x∈Icc (1:ℤ) n,f x)+(h*T)*(∑ x∈Icc (1:ℤ) n,f x*J x) at h1
  rw [←h0] at h1
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt U (window u f) (fun y => A+(h*T)*J y)
  rw [←hs] at hcauchy
  change _≤ Real.sqrt (windowSquare n u f)*_ at hcauchy
  linarith

#print axioms smoothed_part_bound
end OSP.WeightedSidon
