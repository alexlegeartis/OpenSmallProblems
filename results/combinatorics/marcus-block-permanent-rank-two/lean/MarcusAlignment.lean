import MarcusPacket
open OSP.MarcusLarge

namespace OSP.MarcusAlignment
noncomputable section

local notation "cc" => starRingEnd ℂ

def ip (a b c d : ℂ) : ℂ := a*cc c+b*cc d

def ip3 (a b c d e f : ℂ) : ℂ := a*cc d+b*cc e+c*cc f

theorem ip_refl (a b : ℂ) : ip a b a b = ((Complex.normSq a+Complex.normSq b : ℝ):ℂ) := by
  simp [ip,Complex.mul_conj]

theorem ip_flip (a b c d : ℂ) : ip c d a b = cc (ip a b c d) := by
  simp [ip, mul_comm]

theorem mixed_coherent (a b c d u v : ℂ) :
    ip3 (a*c) ((a*d+b*c)/(↑(Real.sqrt 2):ℂ)) (b*d)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v) =
      ip a b u v * ip c d u v := by
  have hn : (↑(Real.sqrt 2):ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  simp only [ip,ip3,map_mul,Complex.conj_ofReal]
  field_simp
  ring

theorem aligned_sum (a b c d : ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h₁ : Complex.normSq a+Complex.normSq b=1)
    (h₂ : Complex.normSq c+Complex.normSq d=1) (hcd : ip a b c d=(t:ℂ)) :
    ∃ (u v : ℂ), Complex.normSq u+Complex.normSq v=1 ∧
      Complex.normSq (ip3 (a*c) ((a*d+b*c)/(↑(Real.sqrt 2):ℂ)) (b*d)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)) = (1+t)^2/4 := by
  have hdc : ip c d a b=(t:ℂ) := by rw [ip_flip,hcd,Complex.conj_ofReal]
  have hpp : ip (a+c) (b+d) (a+c) (b+d) = ((2+2*t : ℝ):ℂ) := by
    have H₁ : ip a b a b=1 := by rw [ip_refl,h₁]; norm_num
    have H₂ : ip c d c d=1 := by rw [ip_refl,h₂]; norm_num
    calc
      _ = ip a b a b + ip a b c d + ip c d a b + ip c d c d := by
        simp only [ip,map_add]; ring
      _ = _ := by rw [H₁,H₂,hcd,hdc]; push_cast; ring
  have hp : Complex.normSq (a+c)+Complex.normSq (b+d)=2+2*t := by
    rw [ip_refl] at hpp
    exact_mod_cast hpp
  let R : ℂ := ↑(Real.sqrt (2+2*t))
  have hr : 0 < 2+2*t := by linarith
  have hn : R ≠ 0 := by
    dsimp [R]; exact_mod_cast Real.sqrt_ne_zero'.mpr hr
  have hR : Complex.normSq R = 2+2*t := by
    simp [R,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt hr.le]
  have hconj : cc R = R := Complex.conj_ofReal _
  let u := (a+c)/R
  let v := (b+d)/R
  refine ⟨u,v,?_,?_⟩
  · simp only [u,v,Complex.normSq_div,← add_div,hp,hR]
    exact div_self hr.ne'
  · have H₁ : ip a b (a+c) (b+d)=(1+t : ℂ) := by
      calc
        _ = ip a b a b + ip a b c d := by simp only [ip,map_add]; ring
        _ = _ := by rw [ip_refl,h₁,hcd]; norm_num
    have H₂ : ip c d (a+c) (b+d)=(1+t : ℂ) := by
      calc
        _ = ip c d a b + ip c d c d := by simp only [ip,map_add]; ring
        _ = _ := by rw [ip_refl,h₂,hdc]; push_cast; ring
    have hh (s w : ℂ) : ip s w u v=ip s w (a+c) (b+d)/R := by
      simp only [ip,u,v,map_div₀,hconj]
      ring
    rw [mixed_coherent,hh,hh,H₁,H₂,map_mul,Complex.normSq_div,hR]
    have T : Complex.normSq ((1:ℂ)+(t:ℂ))=(1+t)^2 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_add]
      simpa only [pow_two] using (Complex.normSq_ofReal (1+t))
    rw [T]
    field_simp
    ring

theorem trace_bound (t : ℝ) (ht : 0 ≤ t) (_hu : t ≤ 1) :
  1 - ((1+t)^2/4)/((1+t^2)/2) = (1-t)^2/(2*(1+t^2)) ∧
  (1-t)^2/(2*(1+t^2)) ≤ 1-(1+t^2)/2 := by
  have h : 0 < 1+t^2 := by positivity
  constructor
  · field_simp; ring
  · apply (div_le_iff₀ (by positivity : 0 < 2*(1+t^2))).2
    nlinarith [mul_nonneg ht (sub_nonneg.mpr _hu),mul_nonneg (sq_nonneg t) (mul_nonneg ht (sub_nonneg.mpr _hu))]

theorem phase_to_norm (z : ℂ) :
    ∃ k : ℂ, Complex.normSq k=1 ∧ z*cc k=((‖z‖ : ℝ):ℂ) := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  let t : ℝ := ‖z‖
  have ht : 0 < t := norm_pos_iff.mpr hz
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have Q : Complex.normSq z=t^2 := Complex.normSq_eq_norm_sq _
  refine ⟨z/(t:ℂ),?_,?_⟩
  · rw [Complex.normSq_div,Q,Complex.normSq_ofReal,← pow_two]
    exact div_self (pow_ne_zero _ ht.ne')
  · rw [map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,Q,Complex.ofReal_pow]
    change (t:ℂ)^2/(t:ℂ)=(t:ℂ)
    field_simp

theorem any_pair_alignment (a b c d : ℂ)
    (h₁ : Complex.normSq a+Complex.normSq b=1)
    (h₂ : Complex.normSq c+Complex.normSq d=1) :
    ∃ (u v : ℂ), Complex.normSq u+Complex.normSq v=1 ∧
      Complex.normSq (ip3 (a*c) ((a*d+b*c)/(↑(Real.sqrt 2):ℂ)) (b*d)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)) = (1+‖ip a b c d‖)^2/4 := by
  obtain ⟨k,hk,hz⟩ := phase_to_norm (ip a b c d)
  have H : Complex.normSq (k*c)+Complex.normSq (k*d)=1 := by
    rw [map_mul,map_mul,hk,one_mul,one_mul,h₂]
  have K : ip a b (k*c) (k*d) = ((‖ip a b c d‖ : ℝ):ℂ) := by
    rw [← hz]
    simp only [ip,map_mul]; ring
  obtain ⟨u,v,hu,h⟩ := aligned_sum a b (k*c) (k*d) ‖ip a b c d‖ (norm_nonneg _) h₁ H K
  refine ⟨u,v,hu,?_⟩
  rw [mixed_coherent] at h ⊢
  have J : ip (k*c) (k*d) u v = k*ip c d u v := by
    simp only [ip]; ring
  rw [J,← mul_left_comm k, map_mul, hk, one_mul] at h
  exact h

theorem normalized_pair_coherent_deficit (a b c d : ℂ)
    (h₁ : Complex.normSq a+Complex.normSq b=1)
    (h₂ : Complex.normSq c+Complex.normSq d=1) :
    let t := ‖ip a b c d‖
    let g := (1+t^2)/2
    ∃ (u v : ℂ), Complex.normSq u+Complex.normSq v=1 ∧
      1 - Complex.normSq (ip3 (a*c) ((a*d+b*c)/(↑(Real.sqrt 2):ℂ)) (b*d)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)) / g = (1-t)^2/(2*(1+t^2)) ∧
      (1-t)^2/(2*(1+t^2)) ≤ 1-g := by
  dsimp only
  obtain ⟨u,v,hu,h⟩ := any_pair_alignment a b c d h₁ h₂
  refine ⟨u,v,hu,?_⟩
  rw [h]
  apply trace_bound _ (norm_nonneg _)
  have L := lame a b c d
  rw [h₁,h₂,one_mul] at L
  change Complex.normSq (ip a b c d)+Complex.normSq (a*d-b*c)=1 at L
  rw [Complex.normSq_eq_norm_sq] at L
  nlinarith [Complex.normSq_nonneg (a*d-b*c),norm_nonneg (ip a b c d)]

#print axioms normalized_pair_coherent_deficit
#print axioms any_pair_alignment
end
end OSP.MarcusAlignment
