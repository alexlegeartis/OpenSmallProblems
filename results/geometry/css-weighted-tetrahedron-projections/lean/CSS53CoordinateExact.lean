import CSS53Coordinates
namespace OSP.CSS53
open OSP.CSS
open scoped BigOperators

noncomputable def hardPoint (t : ℝ) : Plane :=
  ((t+1)/(2*t+1),t/(2*t+1))

lemma fract_shift_normalize (h s : ℝ) : Int.fract (h+s)=Int.fract (h+Int.fract s) := by
  apply Int.fract_eq_fract.2
  exact ⟨⌊s⌋, by unfold Int.fract; ring⟩

lemma frac_segment_low (a : ℝ) (ha : 0≤a) (ha' : a<1) : Int.fract a=a :=
  Int.fract_eq_self.2 ⟨ha,ha'⟩

lemma frac_segment_high (a : ℝ) (ha : 1≤a) (ha' : a<2) : Int.fract a=a-1 := by
  apply Int.fract_eq_iff.2
  exact ⟨by linarith,by linarith,1,by push_cast; ring⟩

theorem weighted_fract_hard (t : ℝ) (ht : 0<t) (s : ℝ) :
    (t+2)/(2*t+1) ≤ Int.fract s+Int.fract ((hardPoint t).1+s)+
      Int.fract ((hardPoint t).2+s)/t := by
  set r := Int.fract s
  let h := (hardPoint t).1
  let k := (hardPoint t).2
  have hr0 : 0≤r := Int.fract_nonneg _
  have hr1 : r<1 := Int.fract_lt_one _
  have hd : 0<2*t+1 := by positivity
  have hh : 0<h := by dsimp [h,hardPoint]; positivity
  have hk : 0<k := by dsimp [k,hardPoint]; positivity
  have hhk : k<h := by
    dsimp [h,k,hardPoint]
    exact div_lt_div_of_pos_right (by linarith) hd
  have ht₁ : h<1 := by
    dsimp [h,hardPoint]
    exact (div_lt_one hd).2 (by linarith)
  rw [fract_shift_normalize _ s,fract_shift_normalize _ s]
  change (t+2)/(2*t+1) ≤ r+Int.fract (h+r)+Int.fract (k+r)/t
  have hbase : h+k/t=(t+2)/(2*t+1) := by
    dsimp [h,k,hardPoint]
    field_simp <;> ring
  have hcut1 : (1-h)*(2+1/t)=1 := by
    dsimp [h,hardPoint]
    field_simp
    ring
  have hcut2 : (1-k)*(2+1/t)=1+1/t := by
    dsimp [k,hardPoint]
    field_simp
    ring
  have hp : 0≤2+1/t := by positivity
  by_cases hc : h+r<1
  · rw [frac_segment_low _ (by linarith only [hh,hr0]) hc,
      frac_segment_low _ (by linarith only [hk,hr0]) (by linarith only [hc,hhk])]
    rw [← hbase]
    have hh' := mul_nonneg hr0 hp
    simp only [div_eq_mul_inv,one_mul] at hh' ⊢
    nlinarith only [hh']
  · rw [frac_segment_high _ (by linarith only [hc]) (by linarith only [ht₁,hr1])]
    by_cases hd' : k+r<1
    · rw [frac_segment_low _ (by linarith only [hk,hr0]) hd',←hbase]
      have hp' := mul_le_mul_of_nonneg_right (show 1-h≤r by linarith only [hc]) hp
      rw [hcut1] at hp'
      simp only [div_eq_mul_inv,one_mul] at hp' ⊢
      nlinarith only [hp']
    · rw [frac_segment_high _ (by linarith only [hd']) (by linarith only [hhk,ht₁,hr1]),←hbase]
      have hp' := mul_le_mul_of_nonneg_right (show 1-k≤r by linarith only [hd']) hp
      rw [hcut2] at hp'
      simp only [div_eq_mul_inv,one_mul] at hp' ⊢
      nlinarith only [hp']

lemma fract_le_of_pos_eq (a u : ℝ) (h : 0≤u) (j : ℤ) (he : a=u+j) :
    Int.fract a ≤ u := by
  rw [he,Int.fract_add_intCast]
  exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr h)

theorem coordinate_hard_needs_scale (t : ℝ) (ht : 0<t) (aScale : ℝ) (ha : 0≤aScale)
    (z : Plane) (hz : z∈planeLattice) (p : Plane) (hp : p∈pairCoverBody 1 t)
    (h : hardPoint t=z+aScale•p) : (t+2)/(2*t+1)≤aScale := by
  let v : Fin 3→Plane := fun i => (![1,1,t] : Fin 3→ℝ) i • stdRays i
  obtain ⟨a,b⟩ := (show ∃ c : ℤ×ℤ, zPlane c=z from hz)
  rcases a with ⟨m,n⟩
  subst z
  obtain ⟨w,hw,hs,he⟩ := convexHull_range_coeffs v p hp
  have he' : ∑ i,w i • v i = (-w 0+w 1,-w 0+t*w 2) := by
    rw [Fin.sum_univ_three]
    ext <;> simp [v,stdRays,smul_eq_mul] <;> ring
  rw [he'] at he
  rw [←he] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (hardPoint t).1=(m:ℝ)+aScale*(-w 0+w 1) at h1
  change (hardPoint t).2=(n:ℝ)+aScale*(-w 0+t*w 2) at h2
  let s := aScale*w 0
  have h0 : Int.fract s ≤ aScale*w 0 :=
    fract_le_of_pos_eq s _ (mul_nonneg ha (hw 0)) 0 (by simp [s])
  have hq1 : Int.fract ((hardPoint t).1+s) ≤ aScale*w 1 :=
    fract_le_of_pos_eq _ _ (mul_nonneg ha (hw 1)) m (by dsimp [s]; nlinarith only [h1])
  have hq2 : Int.fract ((hardPoint t).2+s)/t ≤ aScale*w 2 := by
    apply (div_le_iff₀ ht).2
    apply fract_le_of_pos_eq _ _ (mul_nonneg (mul_nonneg ha (hw 2)) ht.le) n
    dsimp [s]
    nlinarith only [h2]
  have E : aScale*w 0+aScale*w 1+aScale*w 2=aScale := by
    simp only [Fin.sum_univ_three] at hs
    nlinarith only [congrArg (aScale * ·) hs]
  linarith only [weighted_fract_hard t ht s,h0,hq1,hq2,E]

theorem coord_one_radius (t : ℝ) (ht : 0<t) :
    radius (pairCoverBody 1 t) planeLattice=(t+2)/(2*t+1) := by
  apply le_antisymm
  · rw [show (t+2)/(2*t+1)=(1+t+1)/(1*t+1+t) by congr 1 <;> ring]
    exact pairCoverBody_le 1 t (by norm_num) ht
  · unfold radius
    have hne : ∃ aScale : ℝ, 0≤aScale ∧ ∀ P : Plane,
        ∃ z∈planeLattice, ∃ p∈pairCoverBody 1 t, P=z+aScale•p := by
      let A : Fin 3→ℕ := fun _=>1
      have hA : ∀ i,0<A i := fun _=>by decide
      have hc : ∀ i,0<coefs 1 t i := by intro i; fin_cases i <;> simp [coefs,ht]
      refine ⟨radiusScale A (coefs 1 t), radiusScale_nonneg _ _ hA hc,?_⟩
      intro P
      rw [show pairCoverBody 1 t = _ from pairCoverBody_repr 1 t]
      exact covers_from_positive_relation planeLattice stdRays A (coefs 1 t) ray_integral
        hA hc ray_span (by simpa [A] using ray_sum) P
    apply le_csInf hne
    rintro aScale ⟨ha,h⟩
    obtain ⟨z,hz,p,hp,he⟩ := h (hardPoint t)
    exact coordinate_hard_needs_scale t ht aScale ha z hz p hp he

#print axioms coord_one_radius
end OSP.CSS53
