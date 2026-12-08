import PalCircumcontactLowerFormula
import PalCircumcontactFaceSquares
import PalCircumcontactEdgeScalar

namespace OSP.PalCircumcontact
open Finset Set
open scoped BigOperators
noncomputable section

def groupedLower (r v s w : ℝ) := s * (posPart (r-3*v*w/s))^2

theorem groupedLower_area_mono (r v w s t : ℝ) (hv : 0≤v) (hw : 0≤w)
    (hs : 0<s) (hst : s≤t) : groupedLower r v s w≤groupedLower r v t w := by
  have ht := hs.trans_le hst
  have hc : 0≤3*v*w := by positivity
  have hh := div_le_div_of_nonneg_left hc hs hst
  have ha := max_le_max (show (0:ℝ)≤0 from le_rfl) (sub_le_sub_left hh r)
  unfold groupedLower posPart
  exact mul_le_mul hst (pow_le_pow_left₀ (le_max_left _ _) ha 2)
    (sq_nonneg _) ht.le

private theorem sum_support_pair {a q w : Fin 4→ℝ} {v V : ℝ}
    (hV : v≤V) (hw : ∀ i,0≤w i)
    (hs : ∀ i, a i*q i=3*v*w i) (I : Finset (Fin 4)) :
    (∑ i∈I,a i*q i)≤3*V*(∑ i∈I,w i) := by
  simp only [hs,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num))
    (Finset.sum_nonneg (fun i _ => hw i))

/-- Weakens the three real grouped-square estimates and then applies the
bounded-weight split optimum. The sets are indexed by actual tetrahedral faces. -/
theorem physical_square_bonus (a q w : Fin 4→ℝ) (r A S SA SB U v V : ℝ)
    (I : Finset (Fin 4)) (hA : 0<A)
    (ha : ∀ i,0≤a i ∧ a i≤A) (hw : ∀ i,0≤w i) (hws : (∑ i,w i)=1)
    (hs : ∀ i,a i*q i=3*v*w i) (hv : 0≤V) (hV : v≤V)
    (hS : 0<S) (hSA : 0<SA) (hSB : 0<SB)
    (hsS : S≤∑ i,a i) (hsA : SA≤∑ i∈I,a i) (hsB : SB≤∑ i∈Iᶜ,a i)
    (hU : (∑ i∈I,w i)≤U) :
    let W := min U (SA/(SA+SB))
    max (groupedLower r V S 1)
      (groupedLower r V SA W+groupedLower r V SB (1-W))/A≤
      ∑ i,(posPart (r-q i))^2 := by
  let W := ∑ i∈I,w i
  let W' := ∑ i∈Iᶜ,w i
  let Z := ∑ i,(posPart (r-q i))^2
  have hWn : 0≤W := Finset.sum_nonneg (fun i _ => hw i)
  have hW'n : 0≤W' := Finset.sum_nonneg (fun i _ => hw i)
  have hWsum : W+W'=1 := (Finset.sum_add_sum_compl I w).trans hws
  have hvall : (∑ i,a i*q i)≤3*V*1 := by
    rw [←hws]
    exact sum_support_pair hV hw hs univ
  have hall0 := grouped_face_square univ a q r A (3*V*1) (fun i _ => ha i) (hS.trans_le hsS) hvall
  have hall : groupedLower r V S 1 ≤ A*Z :=
    (groupedLower_area_mono r V 1 S _ hv (by norm_num) hS hsS).trans hall0
  have hga0 := grouped_face_square I a q r A (3*V*W) (fun i _ => ha i) (hSA.trans_le hsA)
    (sum_support_pair hV hw hs I)
  have hgb0 := grouped_face_square Iᶜ a q r A (3*V*W') (fun i _ => ha i) (hSB.trans_le hsB)
    (sum_support_pair hV hw hs Iᶜ)
  have hga := (groupedLower_area_mono r V W SA _ hv hWn hSA hsA).trans hga0
  have hgb := (groupedLower_area_mono r V W' SB _ hv hW'n hSB hsB).trans hgb0
  have hsum := add_le_add hga hgb
  rw [←mul_add,Finset.sum_add_sum_compl] at hsum
  have hW' : W'=1-W := by linarith only [hWsum]
  rw [hW'] at hsum
  let W0 := min U (SA/(SA+SB))
  have hmin := splitFaceSq_truncated_min SA SB r (3*V) W U hSA hSB hU
  rw [min_comm (SA/(SA+SB)) U] at hmin
  change groupedLower r V SA W0+groupedLower r V SB (1-W0) ≤
    groupedLower r V SA W+groupedLower r V SB (1-W) at hmin
  change max (groupedLower r V S 1)
      (groupedLower r V SA W0+groupedLower r V SB (1-W0))/A≤Z
  exact (div_le_iff₀ hA).2 (by rw [mul_comm Z A]; exact max_le hall (hmin.trans hsum))

theorem physical_aggregate_to_exact_lower
    (a q w : Fin 4→ℝ) (h : Fin 3→ℝ) (E X b r A A0 A1 Vmin Vmax V H vol : ℝ)
    (I : Finset (Fin 4)) (hr : 0≤r) (hA : 0<A)
    (ha : ∀ i,0≤a i ∧ a i≤A) (hw : ∀ i,0≤w i) (hws : (∑i,w i)=1)
    (hSupp : ∀ i,a i*q i=3*V*w i) (hV0 : 0≤Vmin) (hVL : Vmin≤V) (hVU : V≤Vmax)
    (hsS : 2*(A+A0)≤∑ i,a i) (hA0 : 0<A0) (hA1 : 0<A1)
    (hsA : 2*A1≤∑ i∈I,a i) (hsB : 2*A0≤∑ i∈Iᶜ,a i)
    (hU : (∑ i∈I,w i) ≤ 2*(1/4*(1+X))/(1+b))
    (hE : 0≤E) (hh : ∀ i,h i∈Set.Ioc (0:ℝ) 1) (hH : H≤1)
    (hMean : (∑ i,h i)/3≤H)
    (hPhys :
      r*(∑ i,a i)/3 + 19*r/27*(∑ i,(posPart (r-q i))^2) +
      max ((V*(∑ i,edgeF (h i)))/3)
        (((V*(∑ i,edgeF (h i)))-V*E^3/(8*(1-E)^2))/2) ≤ vol) :
    explicitLower E X b r A A0 A1 Vmin Vmax H ≤ vol := by
  let Q := 3*(Vmin*edgeF H)
  let J := Vmax*(E*E^2)/(8*(1-E)^2)
  have hJ : V*E^3/(8*(1-E)^2)≤J := by
    change _≤Vmax*(E*E^2)/(8*(1-E)^2)
    rw [show E*E^2=E^3 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVU (by positivity)) (by positivity)
  have hvolmax : 0≤Vmax := hV0.trans (hVL.trans hVU)
  have hB := physical_square_bonus a q w r A (2*(A+A0)) (2*A1) (2*A0) (2*(1/4*(1+X))/(1+b))
    V Vmax I hA ha hw hws hSupp hvolmax hVU (by positivity) (by positivity) (by positivity) hsS hsA hsB hU
  have hM : 0<(∑ i,h i)/3 := by
    simp only [Fin.sum_univ_three]
    have h0 := (hh 0).1
    have h1 := (hh 1).1
    have h2 := (hh 2).1
    linarith only [h0,h1,h2]
  have hH0 : 0<H := hM.trans_le hMean
  have hMedge := edgeF_decreasing _ H hM hMean hH
  have hJens := edgeF_jensen_three (h 0) (h 1) (h 2) (hh 0) (hh 1) (hh 2)
  have hsum : 3*edgeF H≤∑ i,edgeF (h i) :=
    (mul_le_mul_of_nonneg_left hMedge (by norm_num)).trans (by simpa only [Fin.sum_univ_three] using hJens)
  have he : 0≤edgeF H := by unfold edgeF; positivity
  have hQ : Q≤V*(∑ i,edgeF (h i)) := by
    unfold Q
    rw [show 3*(Vmin*edgeF H)=Vmin*(3*edgeF H) by ring]
    exact (mul_le_mul_of_nonneg_left hsum hV0).trans
      (mul_le_mul_of_nonneg_right hVL ((mul_nonneg (by norm_num) he).trans hsum))
  have hSmono : (1/3:ℝ)*(r*(2*(A+A0)))≤r*(∑ i,a i)/3 := by
    have hp := mul_le_mul_of_nonneg_left hsS hr
    linarith only [hp]
  let W := min (2*(1/4*(1+X))/(1+b)) (2*A1/(2*A1+2*A0))
  let B := max (groupedLower r Vmax (2*(A+A0)) 1)
    (groupedLower r Vmax (2*A1) W+groupedLower r Vmax (2*A0) (1-W))
  have hBmono : (19/27:ℝ)*r*B/A≤19*r/27*(∑ i,(posPart (r-q i))^2) := by
    have h := mul_le_mul_of_nonneg_left (show B/A ≤ _ from hB) (by positivity : 0≤19*r/27)
    rw [show (19/27:ℝ)*r*B/A=(19*r/27)*(B/A) by ring]
    exact h
  change ((1/3)*(r*(2*(A+A0)))+(19/27*r)*B/A)+max (1/3*Q) (1/2*(Q-J))≤vol
  have hq' : (1/3:ℝ)*Q ≤ V*(∑ i,edgeF (h i))/3 := by linarith only [hQ]
  have hj' : (1/2:ℝ)*(Q-J) ≤
    (V*(∑ i,edgeF (h i))-V*E^3/(8*(1-E)^2))/2 := by linarith only [hQ,hJ]
  exact (add_le_add (add_le_add hSmono hBmono) (max_le_max hq' hj')).trans hPhys

#print axioms physical_square_bonus
#print axioms physical_aggregate_to_exact_lower
end
end OSP.PalCircumcontact
