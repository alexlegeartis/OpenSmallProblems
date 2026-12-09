import BorsukSevenAngularCover
open scoped BigOperators
namespace OSP.Borsuk

private theorem tail_square_excess {j : Fin 6} {x : Fin 6 → ℝ} {c : ℝ}
    (h : ∀ k ∈ tails j, c ≤ |x k|) :
    let E := ∑ k ∈ tails j, (|x k|-c)
    0 ≤ E ∧ (∑ k ∈ tails j, (x k)^2) ≤ E^2+2*c*E+5*c^2 := by
  let E := ∑ k ∈ tails j, (|x k|-c)
  have hn (k) (hk : k ∈ tails j) : 0≤|x k|-c := sub_nonneg.mpr (h k hk)
  have he : 0≤E := Finset.sum_nonneg hn
  have hq := Finset.sum_sq_le_sq_sum_of_nonneg hn
  change (∑ k ∈ tails j, (|x k|-c)^2) ≤ E^2 at hq
  have hs : (∑ k ∈ tails j, (x k)^2) =
      (∑ k ∈ tails j, (|x k|-c)^2)+2*c*E+5*c^2 := by
    calc
      _ = ∑ k ∈ tails j, ((|x k|-c)^2 + (2*c)*(|x k|-c) + c^2) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← sq_abs (x k)]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        nsmul_eq_mul,tails_card,E]
  exact ⟨he, by linarith only [hq,hs]⟩

private theorem seven_Q_sq {j : Fin 6} {x : Fin 6 → ℝ} {s : ℝ}
    (hs : s^2=1) (h : SixAxisOriginal j s x) :
    (∑ k ∈ tails j, (x k)^2) ≤ (x j)^2 := by
  obtain ⟨c,hc,hx,hb⟩ := seven_original_Q_tail_budget hs h
  let B := s*x j
  let E := ∑ k ∈ tails j, (|x k|-c)
  have hB : 0≤B := h.1
  obtain ⟨he,hq⟩ := tail_square_excess hx
  change 0≤E at he
  change (∑ k ∈ tails j,(x k)^2) ≤ E^2+2*c*E+5*c^2 at hq
  have hsum : E=(∑ k ∈ tails j, |x k|)-5*c := by simp [E,Finset.sum_sub_distrib,tails_card,nsmul_eq_mul]
  have hE : E≤B-3*c := by linarith only [hsum,hb]
  have hE2 := pow_le_pow_left₀ he hE 2
  have hce := mul_le_mul_of_nonneg_left hE (show 0≤2*c by positivity)
  have hdiff := mul_nonneg hc (show 0≤B-2*c by linarith only [he,hE,hc])
  have this : (∑ k ∈ tails j,(x k)^2) ≤ B^2 := by nlinarith only [hq,hE2,hce,hdiff]
  simpa [B,mul_pow,hs] using this

private theorem seven_P_sq {j : Fin 6} {x : Fin 6 → ℝ} {s a : ℝ}
    (hs : s^2=1) (h : SixShiftAxes j (s*x j) a x) :
    (∑ k ∈ tails j, (x k)^2) ≤ (5/4)*(x j)^2 := by
  obtain ⟨ha,hx,hb⟩ := h
  let E := ∑ k ∈ tails j, (|x k|-a)
  obtain ⟨he,hq⟩ := tail_square_excess hx
  change 0≤E at he
  change (∑ k ∈ tails j,(x k)^2) ≤ E^2+2*a*E+5*a^2 at hq
  change 2*a+E≤s*x j at hb
  have hb' := pow_le_pow_left₀ (show 0≤2*a+E by positivity) hb 2
  rw [mul_pow,hs,one_mul] at hb'
  nlinarith only [hq,hb',mul_nonneg ha he,sq_nonneg E]

private theorem seven_Y_sq {x : Fin 6 → ℝ} (h : SevenFirstY x) :
    0 ≤ -x 0 ∧ (∑ k ∈ tails 0, (x k)^2) ≤ (5/4)*(x 0)^2 := by
  obtain ⟨V,hA⟩ := h
  have hp := V.profile
  have hn : 0≤-x 0 := by
    have hh := V.first
    rw [V.scale] at hh
    change V.t*x 0 = -V.A at hh
    by_contra! hbad
    nlinarith only [hh,hA,mul_pos V.tpos (show 0<x 0 by linarith only [hbad])]
  refine ⟨hn,?_⟩
  obtain ⟨_,_,hq⟩ := seven_four_residual_range (others_card (Ne.symm V.j0)) hp.g0
    (fun i _ => V.lo i) V.sum
  simp only [sq_abs] at hq
  have hs := Finset.sum_erase_add (tails 0) (fun k => (V.y k)^2)
    (show V.j ∈ tails 0 by simp [tails,V.j0])
  change (∑ k ∈ others 0 V.j,(V.y k)^2)+(V.y V.j)^2 =
    ∑ k ∈ tails 0,(V.y k)^2 at hs
  rw [V.axis,wordSign_sq] at hs
  have hA2 := pow_le_pow_left₀ (by norm_num : 0≤(117/100:ℝ)) hA 2
  have hg2 : V.g^2≤(2/5:ℝ)^2 := by
    rcases hp.test with ⟨hg,ht⟩|⟨hg,ht⟩
    · exact pow_le_pow_left₀ hp.g0 (hg.trans (by norm_num)) 2
    · have hg0 := pow_le_pow_left₀ (by norm_num : 0≤(1/4:ℝ)) hg 2
      have hN := hp.normA
      have ht' : 161/100 ≤ Real.sqrt (energy V.y) := by
        nlinarith only [hN,hA2,hg0,hp.n1]
      have hT : V.T ≤ 319/1000 := by linarith only [ht,hA,ht',hg]
      exact pow_le_pow_left₀ hp.g0 (hp.gT.trans (hT.trans (by norm_num))) 2
  have hQ := (seven_moved_first_quadratic hp hA).1
  have hsq : (∑ k ∈ tails 0,(V.y k)^2) ≤ (5/4)*(V.y 0)^2 := by
    rw [V.first,neg_sq]
    nlinarith only [hs,hq,hA2,hg2,hQ]
  rw [V.scale] at hsq
  simp only [mul_pow,← Finset.mul_sum] at hsq
  apply le_of_mul_le_mul_left (a:=V.t^2) _ (pow_pos V.tpos 2)
  nlinarith only [hsq]

theorem seven_retained_minus_axis_sq {x : Fin 6 → ℝ} (h : SevenAxisCell 0 true x) :
    0 ≤ -x 0 ∧ (∑ k ∈ tails 0, (x k)^2) ≤ (5/4)*(x 0)^2 := by
  rcases h with (h|h)|h|h
  · have hQ := seven_Q_sq (wordSign_sq true) h
    exact ⟨by simpa [wordSign] using h.1,by nlinarith only [hQ,sq_nonneg (x 0)]⟩
  · obtain ⟨a,h,_⟩ := six_shift_witness h
    have hP := seven_P_sq (wordSign_sq true) h
    have ha := h.1
    have he := Finset.sum_nonneg (fun k hk => sub_nonneg.mpr (h.2.1 k hk))
    have hb := h.2.2
    simp only [wordSign, if_true,neg_one_mul] at hb
    exact ⟨by linarith only [ha,he,hb],hP⟩
  · exact (h.1.1 rfl).elim
  · exact seven_Y_sq (by simpa using h)

#print axioms seven_retained_minus_axis_sq
end OSP.Borsuk
