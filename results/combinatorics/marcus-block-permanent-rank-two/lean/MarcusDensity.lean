import MarcusAlignment
open OSP.MarcusLarge OSP.MarcusAlignment
namespace OSP.MarcusDensity
noncomputable section
local notation "cc" => starRingEnd ℂ
local notation "ns" => Complex.normSq

theorem projection_bound (a b u v : ℂ) :
    ns (ip a b u v) ≤ (ns a+ns b)*(ns u+ns v) := by
  have H := lame a b u v
  change ns (ip a b u v) + ns (a*v-b*u) = _ at H
  linarith [Complex.normSq_nonneg (a*v-b*u)]

theorem normSq_add_cross (a b : ℂ) :
    ns (a+b) = ns a + ns b + 2*(a*cc b).re := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem normSq_sub_cross (a b : ℂ) :
    ns (a-b) = ns a + ns b - 2*(a*cc b).re := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem contraction_expansion (a b c d A B : ℂ) :
    ns (A*c+B*a)+ns (A*d+B*b) =
      ns A*(ns c+ns d)+ns B*(ns a+ns b)+2*(A*cc B*ip c d a b).re := by
  rw [normSq_add_cross,normSq_add_cross]
  simp only [map_mul,ip]
  have H : A*c*(cc B*cc a)+A*d*(cc B*cc b) = A*cc B*(c*cc a+d*cc b) := by ring
  rw [← H,Complex.add_re]
  ring

theorem aligned_reduced_density_bound (a b c d u v : ℂ) (t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : ns a+ns b=1) (hb : ns c+ns d=1)
    (h : ip a b c d=(t:ℂ)) :
    let A := ip a b u v
    let B := ip c d u v
    |(ns (A*c+B*a)+ns (A*d+B*b))/(2*(1+t^2)) - (ns A+ns B)/2| ≤
      t*(1-t^2)/(2*(1+t^2))*(ns u+ns v) := by
  dsimp only
  set A := ip a b u v
  set B := ip c d u v
  set R := (ns u+ns v)
  have hc : ip c d a b=(t:ℂ) := by rw [ip_flip,h,Complex.conj_ofReal]
  have hpr : 0 ≤ R := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hs : ip (a+c) (b+d) u v=A+B := by simp only [A,B,ip]; ring
  have hd : ip (a-c) (b-d) u v=A-B := by simp only [A,B,ip]; ring
  have hcross : (a*cc c).re+(b*cc d).re=t := by
    simpa only [ip,Complex.add_re,Complex.ofReal_re] using congrArg Complex.re h
  have hnormP : ns (a+c)+ns (b+d)=2*(1+t) := by
    rw [normSq_add_cross,normSq_add_cross]
    linarith
  have hnormN : ns (a-c)+ns (b-d)=2*(1-t) := by
    rw [normSq_sub_cross,normSq_sub_cross]
    linarith
  have hp := projection_bound (a+c) (b+d) u v
  have hm := projection_bound (a-c) (b-d) u v
  rw [hs,hnormP,← show R=ns u+ns v from rfl] at hp
  rw [hd,hnormN,← show R=ns u+ns v from rfl] at hm
  let S := (t/2)*((1-t)*ns (A+B)-(1+t)*ns (A-B))
  have D : 0 < 2*(1+t^2) := by positivity
  have identity :
      (ns (A*c+B*a)+ns (A*d+B*b))/(2*(1+t^2)) - (ns A+ns B)/2 =
        S/(2*(1+t^2)) := by
    rw [contraction_expansion,hc,ha,hb,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp only [mul_one,S,normSq_add_cross,normSq_sub_cross]
    field_simp
    ring
  rw [identity,abs_div,abs_of_pos D,div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right D).2
  apply abs_le.mpr
  have Hplus := mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity : 0 ≤ t/2) (sub_nonneg.mpr ht1))
  have Hminus := mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity : 0 ≤ t/2) (by positivity : 0 ≤ 1+t))
  have NP := mul_nonneg (mul_nonneg (by positivity : 0 ≤ t/2) (sub_nonneg.mpr ht1)) (Complex.normSq_nonneg (A+B))
  have NM := mul_nonneg (mul_nonneg (by positivity : 0 ≤ t/2) (by positivity : 0 ≤ 1+t)) (Complex.normSq_nonneg (A-B))
  constructor <;> dsimp only [S] <;> linarith

theorem half_mass_bound (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t*(1-t^2)/(2*(1+t^2)) ≤ (1-(1+t^2)/2)/2 := by
  have H : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have Q := mul_nonneg H (sq_nonneg (1-t))
  apply (div_le_iff₀ (by positivity : 0 < 2*(1+t^2))).2
  nlinarith

theorem packet_density_half_loss (a b c d u v : ℂ)
    (ha : ns a+ns b=1) (hb : ns c+ns d=1) :
    let t := ‖ip a b c d‖
    let A := ip a b u v
    let B := ip c d u v
    |(ns (A*c+B*a)+ns (A*d+B*b))/(2*(1+t^2)) - (ns A+ns B)/2| ≤
      ((1-(1+t^2)/2)/2)*(ns u+ns v) := by
  dsimp only
  set t := ‖ip a b c d‖
  set A := ip a b u v
  set B := ip c d u v
  have ht : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 := by
    have H := projection_bound a b c d
    rw [ha,hb,one_mul,Complex.normSq_eq_norm_sq] at H
    change t^2≤1 at H
    nlinarith
  obtain ⟨k,hk,hz⟩ := phase_to_norm (ip a b c d)
  have H : ns (k*c)+ns (k*d)=1 := by rw [map_mul,map_mul,hk,one_mul,one_mul,hb]
  have K : ip a b (k*c) (k*d) = (t:ℂ) := by
    rw [← hz]; simp only [ip,map_mul]; ring
  have bound := aligned_reduced_density_bound a b (k*c) (k*d) u v t ht ht1 ha H K
  dsimp only at bound
  change |(ns (A*(k*c)+ip (k*c) (k*d) u v*a)+ns (A*(k*d)+ip (k*c) (k*d) u v*b))/
      (2*(1+t^2)) - (ns A+ns (ip (k*c) (k*d) u v))/2| ≤ _ at bound
  have J : ip (k*c) (k*d) u v=k*B := by simp only [B,ip]; ring
  have J₁ : A*(k*c)+(k*B)*a=k*(A*c+B*a) := by ring
  have J₂ : A*(k*d)+(k*B)*b=k*(A*d+B*b) := by ring
  rw [J,J₁,J₂,map_mul,map_mul,map_mul,hk,one_mul,one_mul,one_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (half_mass_bound t ht ht1)
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))

#print axioms packet_density_half_loss
end
end OSP.MarcusDensity
