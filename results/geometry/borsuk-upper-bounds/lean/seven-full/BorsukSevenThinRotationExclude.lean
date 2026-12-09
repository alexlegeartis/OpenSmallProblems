import BorsukSevenThinRectEuclid
import BorsukSevenThinPositive
import BorsukSevenThinNearest
open scoped BigOperators RealInnerProductSpace
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowT rowU rowH)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 1000000

theorem seven_thin_rotation_exclude (b : Fin 14)
    {r h R α S B u ξ c : ℝ} {p : Fin 7 → E7} {w : Fin 7 → ℝ} {z n : E7}
    (hr : 0<r) (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hH : h≤rowH b) (hRs : R^2+h^2=r^2)
    (ht : -(rowJ b:ℝ)≤ξ/S) (ht' : ξ/S≤rowC b)
    (hα0 : 0≤α) (hαL : (rowT b:ℝ)≤α) (hα1 : α≤rowU b)
    (hS0 : 0<S) (hSr : S≤r) (hS : 405/1000-α^2≤S^2) (hSz : S^2=ξ^2+‖z‖^2)
    (hB0 : 0≤B) (hB : B^2=r^2-(1/(2*r)-r)^2)
    (hu0 : u≤(17/200)*B+1/(200000*S)) (hu : c-α*(1-2*r^2)/(2*r)≤S*u)
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1) (hcent : ∑ a,w a • p a=0)
    (hmax : ∀ a,w a≤w 0) (hA : AffineIndependent ℝ p)
    (hn : ⟪n,n⟫=1) (hpN : ∀ a,⟪n,p a⟫=0) (hzN : ⟪z,n⟫=0)
    (hp : ∀ a,‖p a‖^2=R^2) (hDist : ∀ a b,‖p a-p b‖^2≤1)
    (hzP : ⟪z,p 0⟫=0) :
    let a := R⁻¹ • p 0
    let x := ((R*α-h*ξ)/r) • a+((h*α+R*ξ)/r) • n+z
    (∀ j : Fin 7,-c≤⟪x,h • n+p j⟫) →
    False := by
  dsimp only
  intro hX
  have hnn : n≠0 := by intro he; rw [he,inner_zero_left] at hn; norm_num at hn
  have hzN' : ⟪n,S⁻¹ • z⟫=0 := by rw [real_inner_smul_right,real_inner_comm z n,hzN,mul_zero]
  have hzP' : ⟪S⁻¹ • z,p 0⟫=0 := by rw [real_inner_smul_left,hzP,mul_zero]
  have hk := seven_thin_slope_positive b hrL hrH hR h0 hH hRs ht' hαL hS0 hSr
  refine seven_thin_rect_exclude_euclidean b hrL hrH hR h0 hH hRs ht ht' hα0 hα1 hS0 hS
    hB0 hB hu0 hw hW hcent hmax hA hnn hpN hzN' hp hDist hzP'
    (seven_thin_scaled_norm z hS0 hSz) hk ?_
  intro j
  have hpn : ⟪R⁻¹ • p 0,n⟫=0 := by rw [real_inner_smul_left,real_inner_comm n (p 0),hpN,mul_zero]
  have hg := (seven_thin_facet_pole (p 0) (p j.succ) n hr hR hRs hn (hp 0) (hp _) (hpN 0)).2.2.2
  exact seven_thin_normalized_slack (R⁻¹ • p 0) n z (p j.succ) hr hR hS0 hRs hn
    hpn hzN (hpN j.succ) hg (hX j.succ) hu
#print axioms seven_thin_rotation_exclude
end OSP.Borsuk.ThinCertificate
