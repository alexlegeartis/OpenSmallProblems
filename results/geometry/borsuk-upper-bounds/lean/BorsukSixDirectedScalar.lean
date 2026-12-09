import BorsukSixLensHigh
open scoped BigOperators
namespace OSP.Borsuk

noncomputable def midChord (e : ℝ) : ℝ := 714/1000 - (91/108)*e

theorem mid_chord_squared {e : ℝ} (he : 0 ≤ e) (hD : e ≤ 81/250) :
    (midChord e)^2 ≤ 1-(7/10:ℝ)^2-3*e^2 := by
  have hs : e^2 ≤ (81/250)*e := by nlinarith only [mul_nonneg he (sub_nonneg.mpr hD)]
  unfold midChord
  nlinarith only [hs,hD,he]

theorem mid_three_lower {ι : Type*} (T : Finset ι) (hT : T.card=3)
    {e r : ℝ} {z : ι → ℝ} (he : 0 ≤ e) (he' : e ≤ 81/250)
    (hr : 0 ≤ r) (hr' : r ≤ 7/10)
    (hz : ∀ k ∈ T, e ≤ z k)
    (hh : ∑ k ∈ T,(z k)^2 = 1-r^2-e^2) :
    2*e+midChord e ≤ ∑ k ∈ T,z k := by
  let d (i : ι) := z i-e
  let P := ∑ i ∈ T,d i
  have hd (i : ι) (hi : i ∈ T) : 0 ≤ d i := sub_nonneg.mpr (hz i hi)
  have hP : 0 ≤ P := Finset.sum_nonneg hd
  have hQ := Finset.sum_sq_le_sq_sum_of_nonneg hd
  have heq : (∑ k ∈ T,(z k)^2) = (∑ k ∈ T,(d k)^2)+2*e*P+3*e^2 := by
    calc
      _ = ∑ k ∈ T, ((d k)^2+(2*e)*d k+e^2) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [d]; ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hT,P]
  have hX : (midChord e)^2 ≤ (P+e)^2 := by
    have hA := mid_chord_squared he he'
    have hR := pow_le_pow_left₀ hr hr' 2
    nlinarith only [hh,heq,hQ,hA,hR]
  have hY : midChord e ≤ P+e := by
    nlinarith only [hX,add_nonneg hP he]
  have hsum : (∑ k ∈ T,z k)=P+3*e := by
    calc
      _ = ∑ k ∈ T,(d k+e) := Finset.sum_congr rfl (fun _ _ => by dsimp [d]; ring)
      _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hT,P]
  linarith only [hY,hsum]

noncomputable def ell6 : ℝ := 1000/547
noncomputable def midNormLine (b : ℝ) := (674/1000)*b+1475/1000

theorem mid_norm_lower {b : ℝ} (hb : 0 ≤ b) :
    midNormLine b ≤ halfNorm b := by
  have h1 : (midNormLine b)^2 ≤ b^2+4 := by
    have h : (674/1000:ℝ)^2+(1475/2000:ℝ)^2 ≤ 1 := by norm_num
    have hM := mul_le_mul_of_nonneg_right h (show 0 ≤ b^2+4 by positivity)
    unfold midNormLine
    nlinarith only [hM,sq_nonneg ((1475/2000:ℝ)*b-2*(674/1000:ℝ))]
  have h2 := halfNorm_sq b
  nlinarith only [h1,h2,(halfNorm_pos b).le]

noncomputable def midMixedEnvelope (e b : ℝ) :=
  2*e+midChord e-7/10-e*b+(77/1000)*midNormLine b

theorem mid_mixed_envelope_nonneg {e b : ℝ} (he : 0 ≤ e) (he' : e ≤ 81/250)
    (hb : 1 ≤ b) (hb' : b ≤ ell6) : 0 ≤ midMixedEnvelope e b := by
  have h1 (v : ℝ) : -midMixedEnvelope e v ≤ max (-midMixedEnvelope 0 v) (-midMixedEnvelope (81/250) v) := by
    let m := v+91/108-2
    let c := (7/10:ℝ)-714/1000-(77/1000)*midNormLine v
    have h (t : ℝ) : -midMixedEnvelope t v=m*t+c := by dsimp [midMixedEnvelope,midChord,m,c]; ring
    rw [h e,h 0,h (81/250)]
    exact affine_on_interval he he'
  have h2 (v : ℝ) : -midMixedEnvelope v b ≤ max (-midMixedEnvelope v 1) (-midMixedEnvelope v ell6) := by
    let m := v-(77/1000)*(674/1000)
    let c := -2*v-midChord v+(7/10:ℝ)-(77/1000)*(1475/1000)
    have h (t : ℝ) : -midMixedEnvelope v t=m*t+c := by dsimp [midMixedEnvelope,midNormLine,m,c]; ring
    rw [h b,h 1,h ell6]
    exact affine_on_interval hb hb'
  have h : -midMixedEnvelope e b ≤ 0 := (h1 b).trans (max_le
    ((h2 0).trans (max_le (by norm_num [midMixedEnvelope,midChord,midNormLine])
      (by norm_num [midMixedEnvelope,midChord,midNormLine,ell6])))
    ((h2 (81/250)).trans (max_le (by norm_num [midMixedEnvelope,midChord,midNormLine])
      (by norm_num [midMixedEnvelope,midChord,midNormLine,ell6]))))
  linarith only [h]

theorem mid_mixed_lower_scalar {e b D E : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 81/250) (hb : 1 ≤ b)
    (hD : 2*e+midChord e-7/10-e*min b ell6 ≤ D)
    (hE : b^2+4 ≤ E) :
    -(77/1000:ℝ)*Real.sqrt E ≤ D := by
  let B := min b ell6
  have hB : 1 ≤ B := le_min hb (by norm_num [ell6])
  have hBL := min_le_right b ell6
  have hB' := min_le_left b ell6
  have hS : midNormLine B ≤ Real.sqrt E := (mid_norm_lower (by linarith only [hB])).trans
    ((halfNorm_mono (by linarith only [hB]) hB').trans (Real.sqrt_le_sqrt hE))
  have h := mid_mixed_envelope_nonneg he he' hB hBL
  unfold midMixedEnvelope at h
  change 2*e+midChord e-7/10-e*B ≤ D at hD
  linarith only [h,hS,hD]

#print axioms mid_three_lower
#print axioms mid_mixed_lower_scalar
end OSP.Borsuk
