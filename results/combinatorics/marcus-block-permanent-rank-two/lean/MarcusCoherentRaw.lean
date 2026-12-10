import MarcusMass

namespace OSP.MarcusCoherentRaw
open OSP.MarcusAlignment OSP.MarcusDensity
noncomputable section
local notation "cc" => starRingEnd ℂ
local notation "ns" => Complex.normSq

theorem contraction_ip (a b c d u v : ℂ) :
    let A := ip a b u v
    let B := ip c d u v
    ip (A*c+B*a) (A*d+B*b) u v = 2*A*B := by
  simp only [ip]
  ring

theorem coherent_le_reduced (a b c d u v : ℂ) (hu : ns u+ns v=1) :
    let A := ip a b u v
    let B := ip c d u v
    let t := ‖ip a b c d‖
    ns (A*B)/((1+t^2)/2) ≤ (ns (A*c+B*a)+ns (A*d+B*b))/(2*(1+t^2)) := by
  dsimp only
  set A := ip a b u v
  set B := ip c d u v
  set t := ‖ip a b c d‖
  have H := projection_bound (A*c+B*a) (A*d+B*b) u v
  have K := contraction_ip a b c d u v
  change ip (A*c+B*a) (A*d+B*b) u v = 2*A*B at K
  rw [K,hu,mul_one,show (2:ℂ)*A*B=2*(A*B) by ring,map_mul] at H
  norm_num [Complex.normSq_ofNat] at H
  have hn : 0 < 2*(1+t^2) := by positivity
  calc
    _ = (4*ns (A*B))/(2*(1+t^2)) := by
      have hh : 1+t^2 ≠ 0 := by positivity
      field_simp
      <;> ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hn).2 (by simpa only [map_mul] using H)

theorem coherent_minus_half_loss_le_raw (a b c d u v : ℂ)
    (ha : ns a+ns b=1) (hb : ns c+ns d=1) (hu : ns u+ns v=1) :
    let A := ip a b u v
    let B := ip c d u v
    let g := (1+‖ip a b c d‖^2)/2
    ns (ip3 (a*c) ((a*d+b*c)/(↑(Real.sqrt 2):ℂ)) (b*d)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v))/g - (1-g)/2 ≤ (ns A+ns B)/2 := by
  dsimp only
  rw [mixed_coherent]
  have H := coherent_le_reduced a b c d u v hu
  have K := packet_density_half_loss a b c d u v ha hb
  dsimp only at H K
  rw [hu,mul_one] at K
  have K' := (abs_le.mp K).2
  linarith

#print axioms coherent_minus_half_loss_le_raw
end
end OSP.MarcusCoherentRaw
