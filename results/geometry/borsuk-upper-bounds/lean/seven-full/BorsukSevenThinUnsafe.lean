import BorsukSevenThinPositive
import BorsukSevenThickHeightBridge
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi box_b_nonneg_le)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 900000
theorem seven_thin_unsafe_radius (i : Fin 14) {r A L S B : ℝ}
    (hr : (rowRLo i:ℝ)≤r) (hR : r≤rowRHi i)
    (hA : 0≤A) (hS : 0≤S) (hB : 0≤B) (hLS : A^2+S^2=L)
    (hBs : B^2=r^2-(1/(2*r)-r)^2)
    (hunsafe : 99999/100000<L+r^2+2*A*(1/(2*r)-r)+2*(17/200)*S*B) :
    405/1000<L := by
  let lo : ℝ := rowRLo i
  let hi : ℝ := rowRHi i
  let bb := 1/(2*lo)-lo
  let q := (99999/100000-405/1000-hi^2)/2
  have hg (i : Fin 14) :
      let lo := rowRLo i
      let hi := rowRHi i
      let q := (99999/100000-405/1000-hi^2)/2
      651/1000≤lo ∧ hi≤6576/10000 ∧ 0≤q ∧
      (405/1000)*((1/(2*lo)-lo)^2+((17/200)*hi)^2)≤q^2 := by
    fin_cases i <;> norm_num [rowRLo,rowRHi]
  obtain ⟨hlo,hhi,hq0,hqa⟩ := hg i
  have hL0 : (651/1000:ℝ)≤lo := by
    have H := (Rat.cast_le (K:=ℝ)).2 hlo
    push_cast at H
    exact H
  have hH0 : hi≤(6576/10000:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).2 hhi
    push_cast at H
    exact H
  have hqr : 0≤q := by
    have H := (Rat.cast_le (K:=ℝ)).2 hq0
    push_cast at H
    exact H
  have hqR : (405/1000:ℝ)*(bb^2+((17/200)*hi)^2)≤q^2 := by
    have H := (Rat.cast_le (K:=ℝ)).2 hqa
    push_cast at H
    exact H
  have hlop : 0<lo := by linarith only [hL0]
  have hrp : 0<r := hlop.trans_le hr
  have hr2 := (sq_le_sq₀ hrp.le (hrp.le.trans hR)).2 hR
  have hb0 := (box_b_nonneg_le (hL0.trans hr) (hR.trans hH0)).1
  have hb1 : 1/(2*r)-r≤bb := by
    dsimp only [bb]
    have H := one_div_le_one_div_of_le (by positivity : 0<2*lo)
      (show 2*lo≤2*r by linarith only [hr])
    linarith only [H,hr]
  have hBr : B≤r := (sq_le_sq₀ hB hrp.le).mp (by linarith only [hBs,sq_nonneg (1/(2*r)-r)])
  let G := (17/200:ℝ)*B
  have hb2 := (sq_le_sq₀ hb0 (hb0.trans hb1)).2 hb1
  have hG := mul_le_mul_of_nonneg_left (hBr.trans hR) (by norm_num : (0:ℝ)≤17/200)
  have hG0 : 0≤G := by dsimp [G]; positivity
  have hG2 := (sq_le_sq₀ hG0 (hG0.trans hG)).2 hG
  by_contra! hL
  have hgt : q<A*(1/(2*r)-r)+G*S := by
    dsimp [q,G]
    linarith only [hunsafe,hL,hr2]
  have hcs : (A*(1/(2*r)-r)+G*S)^2≤L*((1/(2*r)-r)^2+G^2) := by
    rw [←hLS]
    nlinarith only [sq_nonneg (A*G-S*(1/(2*r)-r))]
  have hbound : L*((1/(2*r)-r)^2+G^2)≤(405/1000)*(bb^2+((17/200)*hi)^2) :=
    mul_le_mul hL (by linarith only [hb2,hG2]) (by positivity) (by norm_num)
  have hbad := (sq_lt_sq₀ hqr (hqr.trans hgt.le)).2 hgt
  linarith only [hbad,hcs,hbound,hqR]

#print axioms seven_thin_unsafe_radius
end OSP.Borsuk.ThinCertificate
