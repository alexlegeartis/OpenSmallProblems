import BorsukEightCenteredWidth

namespace OSP.Borsuk

theorem eight_high_scalar_parameters {r b B : ℝ}
    (hr : 6576/10000≤r) (hr2 : r^2≤7/16)
    (hb : 2*r*b=1-2*r^2) (hB : B^2=r^2-b^2) (hB0 : 0≤B) :
    0≤b ∧ b≤103/1000 ∧ B≤655/1000 ∧ 649/1000<B := by
  have hr0 : 0<r := by linarith
  have hrmin : (6576/10000:ℝ)^2≤r^2 := (sq_le_sq₀ (by norm_num) hr0.le).2 hr
  have hb0 : 0≤b :=
    nonneg_of_mul_nonneg_right (by linarith only [hb,hr2]) (by positivity : 0<2*r)
  have hb1 : b≤103/1000 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (show 0<2*r by positivity)
    linarith only [hb,hh,hrmin,hr]
  have hprod : (1/8:ℝ)^2≤(2*r*b)^2 := (sq_le_sq₀ (by norm_num) (by linarith only [hb,hr2])).2
    (by linarith only [hb,hr2])
  have hb2 : 1/112≤b^2 := by
    have hh := mul_le_mul_of_nonneg_right hr2 (sq_nonneg b)
    nlinarith only [hh,hprod]
  have hB1 : B≤655/1000 := (sq_le_sq₀ hB0 (by norm_num)).1 (by linarith only [hB,hr2,hb2])
  have hB2 : 649/1000<B := (sq_lt_sq₀ (by norm_num) hB0).1 (by
    have hh := (sq_le_sq₀ hb0 (by norm_num)).2 hb1
    linarith only [hh,hrmin,hB])
  exact ⟨hb0,hb1,hB1,hB2⟩

theorem eight_high_unsafe_cutoffs {r A L S b B u h : ℝ}
    (hr : 6576/10000 ≤ r) (hr2 : r^2 ≤ 7/16)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 4331/10000) (hA2 : A ≤ r)
    (hL : L ≤ r^2) (hS : 0 ≤ S) (hLS : A^2+S^2=L)
    (hb : 2*r*b = 1-2*r^2) (hB : B^2 = r^2-b^2) (hB0 : 0 ≤ B)
    (hunsafe : 1-1/100000 < L+r^2+2*A*b+2*(85/1000)*B*S)
    (hu : S*u = (1-L-r^2)/2 - A*b) (hh : S*h = A/(2*r)) :
    405/1000 < L ∧ 466/1000 < S ∧ 0 ≤ u ∧ u ≤ 557/10000 ∧ 0 ≤ h ∧ h ≤ 708/1000 := by
  have hr0 : 0<r := by linarith
  obtain ⟨hb0,hb1,hB1,_⟩ := eight_high_scalar_parameters hr hr2 hb hB hB0
  let G := 85/1000*B
  have hG0 : 0≤G := by dsimp [G]; positivity
  have hG1 : G≤55675/1000000 := by dsimp [G]; linarith only [hB1]
  have hL1 : 405/1000 < L := by
    by_contra! hf
    have hz : 787/10000 < A*b+G*S := by
      dsimp [G]
      linarith only [hunsafe,hf,hr2]
    have hc : (A*b+G*S)^2≤L*(b^2+G^2) := by
      rw [←hLS]
      nlinarith only [sq_nonneg (A*G-S*b)]
    have hbG : b^2+G^2≤(103/1000)^2+(55675/1000000)^2 := by
      have h1 := (sq_le_sq₀ hb0 (by norm_num)).2 hb1
      have h2 := (sq_le_sq₀ hG0 (by norm_num)).2 hG1
      linarith only [h1,h2]
    have hL0 : 0≤L := by rw [←hLS]; positivity
    have hU : L*(b^2+G^2)≤(405/1000)*((103/1000)^2+(55675/1000000)^2) :=
      mul_le_mul hf hbG (by positivity) (by norm_num)
    have hp := mul_pos (sub_pos.mpr hz) (show 0<A*b+G*S+787/10000 by linarith only [hz])
    nlinarith only [hc,hU,hp]
  have hS1 : 466/1000 < S := by
    by_contra! hf
    have ha := (sq_le_sq₀ hA0 (by norm_num)).2 hA1
    have hs := (sq_le_sq₀ hS (by norm_num)).2 hf
    linarith only [ha,hs,hLS,hL1]
  have hS0 : 0<S := by linarith only [hS1]
  have hu0 : 0≤u := by
    have hab := mul_le_mul_of_nonneg_right hA2 hb0
    exact nonneg_of_mul_nonneg_right (by linarith only [hu,hL,hb,hab]) hS0
  have hu1 : u≤557/10000 := by
    apply le_of_mul_le_mul_left _ hS0
    have hhx := mul_le_mul_of_nonneg_right hG1 hS
    dsimp [G] at hhx
    linarith only [hu,hunsafe,hhx,hS1]
  have hh0 : 0≤h := by
    apply nonneg_of_mul_nonneg_right _ hS0
    rw [hh]
    positivity
  have hh1 : h≤708/1000 := by
    have hden : 0<2*r*S := by positivity
    have hc : h*(2*r*S)=A := by
      calc
        _ = 2*r*(S*h) := by ring
        _ = _ := by rw [hh]; field_simp [hr0.ne']
    have hd : (2*(6576/10000)*(466/1000))≤2*r*S := by
      have hm := mul_le_mul hr hS1.le (show 0≤466/1000 by norm_num) hr0.le
      linarith only [hm]
    apply le_of_mul_le_mul_right _ hden
    rw [hc]
    linarith only [hd,hA1]
  exact ⟨hL1,hS1,hu0,hu1,hh0,hh1⟩

#print axioms eight_high_unsafe_cutoffs
end OSP.Borsuk
