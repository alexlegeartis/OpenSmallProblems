import BorsukSevenSmallWeightLens
open scoped BigOperators
namespace OSP.Borsuk.ThickCertificate

def smallS0 : Fin 14 → Rat := ![479338781/1000000000, 478428549/1000000000, 477038035/1000000000, 475620427/1000000000, 473745179/1000000000, 471363866/1000000000, 0/1000000000, 464037756/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000]
def smallB0 : Fin 14 → Rat := ![640956117/1000000000, 641097183/1000000000, 641308601/1000000000, 641519804/1000000000, 641801072/1000000000, 642152123/1000000000, 0/1000000000, 643201707/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000, 0/1000000000]
def cutBoxOK (x : SmallWeightBox) : Bool := decide (
    let i := x.band
    let r := rowRLo i
    let R := rowRHi i
    let T := rowU i
    let s := smallS0 i
    let B := smallB0 i
    651/1000≤r ∧ R≤653/1000 ∧ 0≤T ∧ 0<s ∧ s^2≤405/1000-T^2 ∧
    0≤B ∧ R^2-(1/(2*R)-R)^2≤B^2 ∧
    (17/200)*B+1/(200000*s)≤x.u ∧ T≤x.ub*(2*r*s))
theorem all_small_cutoffs : smallWeightBoxes.all cutBoxOK=true := by decide +kernel

theorem small_contact_cutoffs {box : SmallWeightBox} (hx : box∈smallWeightBoxes)
    {r A L S b B u h : ℝ}
    (hr : (rowRLo box.band:ℝ)≤r) (hR : r≤rowRHi box.band)
    (hA0 : 0≤A) (hA1 : A≤rowU box.band) (hL : L≤r^2)
    (hS : 0≤S) (hLS : A^2+S^2=L)
    (hb : 2*r*b=1-2*r^2) (hB : B^2=r^2-b^2) (hB0 : 0≤B)
    (hunsafe : 99999/100000<L+r^2+2*A*b+2*(17/200)*B*S) :
    0<S ∧ (S*u=(1-L-r^2)/2-A*b → 0≤u ∧ u≤box.u) ∧
      (S*h=A/(2*r) → 0≤h ∧ h≤box.ub) := by
  have hck := List.all_eq_true.mp all_small_cutoffs box hx
  unfold cutBoxOK at hck
  obtain ⟨hr0,hR1,hT0,hs0,hsq,hbc,hBs,huCut,hACut⟩ := of_decide_eq_true hck
  have hr0' : (651/1000:ℝ)≤rowRLo box.band := by
    have H := (Rat.cast_le (K:=ℝ)).2 hr0
    push_cast at H
    exact H
  have hR1' : (rowRHi box.band:ℝ)≤653/1000 := by
    have H := (Rat.cast_le (K:=ℝ)).2 hR1
    push_cast at H
    exact H
  have hrl := hr0'.trans hr
  have hrp : 0<r := by linarith only [hrl]
  have hrmax := hR.trans hR1'
  have hbEq : b=1/(2*r)-r := by
    apply (eq_sub_iff_add_eq).2
    apply (eq_div_iff (by positivity : 2*r≠0)).2
    nlinarith only [hb]
  obtain ⟨hb0,hb1⟩ := box_b_nonneg_le hrl (by linarith only [hrmax])
  rw [←hbEq] at hb0 hb1
  have hr2 := (sq_le_sq₀ hrp.le (by norm_num : (0:ℝ)≤653/1000)).2 hrmax
  have hBr : B≤r := (sq_le_sq₀ hB0 hrp.le).mp (by linarith only [hB,sq_nonneg b])
  let G : ℝ := (17/200)*B
  have hG0 : 0≤G := by dsimp [G]; positivity
  have hG1 : G≤55505/1000000 := by
    have H := mul_le_mul_of_nonneg_left (hBr.trans hrmax) (by norm_num : (0:ℝ)≤17/200)
    exact H.trans (by norm_num)
  have hL1 : 405/1000<L := by
    by_contra! hh
    have hgt : (8429/100000:ℝ)<A*b+G*S := by
      dsimp [G]
      linarith only [hunsafe,hh,hr2]
    have hcs : (A*b+G*S)^2≤L*(b^2+G^2) := by
      rw [←hLS]
      nlinarith only [sq_nonneg (A*G-S*b)]
    have hbb := (sq_le_sq₀ hb0 (by norm_num : (0:ℝ)≤1171/10000)).2 hb1
    have hgg := (sq_le_sq₀ hG0 (by norm_num : (0:ℝ)≤55505/1000000)).2 hG1
    have hprod := mul_le_mul hh (show b^2+G^2≤(1171/10000:ℝ)^2+(55505/1000000)^2 by
      linarith only [hbb,hgg]) (by positivity : 0≤b^2+G^2) (by norm_num : (0:ℝ)≤405/1000)
    have hles := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤8429/100000) (by linarith only [hgt])).2 hgt
    linarith only [hcs,hprod,hles]
  let s : ℝ := smallS0 box.band
  have hsP : 0<s := by dsimp [s]; exact_mod_cast hs0
  have hsqR : s^2≤405/1000-(rowU box.band:ℝ)^2 := by
    have H := (Rat.cast_le (K:=ℝ)).2 hsq
    push_cast at H
    exact H
  have hAA := (sq_le_sq₀ hA0 (hA0.trans hA1)).2 hA1
  have hsS : s≤S := (sq_le_sq₀ hsP.le hS).mp (by linarith only [hsqR,hAA,hLS,hL1])
  have hSP := hsP.trans_le hsS
  have hbcap : B≤smallB0 box.band := by
    have hcap0 : (0:ℝ)≤smallB0 box.band := by exact_mod_cast hbc
    apply (sq_le_sq₀ hB0 hcap0).mp
    rw [hB,hbEq]
    exact (rim_monotone hrp hR).trans (by exact_mod_cast hBs)
  have huc : (17/200:ℝ)*smallB0 box.band+1/(200000*s)≤box.u := by
    have H := (Rat.cast_le (K:=ℝ)).2 huCut
    push_cast at H
    exact H
  have hac : (rowU box.band:ℝ)≤box.ub*(2*(rowRLo box.band:ℝ)*s) := by
    have H := (Rat.cast_le (K:=ℝ)).2 hACut
    push_cast at H
    exact H
  have hAR : A≤r := (sq_le_sq₀ hA0 hrp.le).mp (by linarith only [hLS,hL,sq_nonneg S])
  refine ⟨hSP,?_,?_⟩
  · intro hu
    have hab := mul_le_mul_of_nonneg_right hAR hb0
    refine ⟨nonneg_of_mul_nonneg_right (by linarith only [hu,hL,hb,hab]) hSP,?_⟩
    have H : u≤(17/200)*B+1/(200000*S) := by
      apply le_of_mul_le_mul_left _ hSP
      have he : S*(1/(200000*S))=(1:ℝ)/200000 := by field_simp
      rw [mul_add,he,hu]
      linarith only [hunsafe]
    exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left hbcap (by norm_num))
      (one_div_le_one_div_of_le (by positivity) (by linarith only [hsS]))).trans huc)
  · intro hh
    have hh0 : 0≤h := by
      apply nonneg_of_mul_nonneg_right _ hSP
      rw [hh]; positivity
    refine ⟨hh0,?_⟩
    have hprod : 2*(rowRLo box.band:ℝ)*s≤2*r*S := by
      have H := mul_le_mul hr hsS hsP.le hrp.le
      linarith only [H]
    have hb0 : (0:ℝ)≤box.ub := by
      apply nonneg_of_mul_nonneg_right _ (show 0<2*(rowRLo box.band:ℝ)*s by
        have hrR : (0:ℝ)<rowRLo box.band := by linarith only [hr0']
        positivity)
      simpa only [mul_comm] using hA0.trans (hA1.trans hac)
    have H : h*(2*r*S)=A := by
      calc
        _=2*r*(S*h) := by ring
        _=A := by rw [hh]; field_simp
    apply le_of_mul_le_mul_right _ (show 0<2*r*S by positivity)
    rw [H]
    have Hh : (box.ub:ℝ)*(2*(rowRLo box.band:ℝ)*s)≤(box.ub:ℝ)*(2*r*S) := mul_le_mul_of_nonneg_left hprod hb0
    exact hA1.trans (hac.trans Hh)

#print axioms all_small_cutoffs
#print axioms small_contact_cutoffs
end OSP.Borsuk.ThickCertificate
