import BorsukSevenContactBand
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_dot_combination {p : Fin 7 → Fin 7 → ℝ} {a z : Fin 7 → ℝ} :
    coordinatesDot z (fun k=>∑ i,a i*p i k)=∑ i,a i*coordinatesDot z (p i) := by
  unfold coordinatesDot
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem seven_gram_coercive {r U : ℝ} {D : Fin 7 → Fin 7 → ℝ} {p : Fin 7 → Fin 7 → ℝ} {a : Fin 7 → ℝ}
    (hD : ∀ j k,0≤D j k) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,(∑ k,D j k)≤U)
    (hg : ∀ i j, 2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hzero : ∑ i,a i=0) :
    (1-U)*energy a≤2*energy (fun k=>∑ i,a i*p i k) := by
  classical
  let z : Fin 7 → ℝ := fun k=>∑ i,a i*p i k
  have hE : 2*energy z=∑ i,∑ j,(a i*a j)*(2*coordinatesDot (p i) (p j)) := by
    have hEz : energy z=coordinatesDot z z := by simp [energy,coordinatesDot,pow_two]
    rw [hEz]
    rw [show coordinatesDot z z = ∑ i,a i*coordinatesDot z (p i) from seven_dot_combination]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hZ : coordinatesDot z (p i)=∑ j,a j*coordinatesDot (p i) (p j) := by
      rw [show coordinatesDot z (p i)=coordinatesDot (p i) z by simp only [coordinatesDot,mul_comm]]
      exact seven_dot_combination
    rw [hZ,← mul_assoc,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hS : ∑ i,∑ j,(a i*a j)*(2*r^2-1)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show (∑ j,a i*a j*(2*r^2-1))=(a i*(2*r^2-1))*(∑ j,a j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _=>by ring]
    rw [hzero,mul_zero]
  have hI : ∑ i,∑ j,(a i*a j)*(if i=j then 1 else 0)=energy a := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hF : 2*energy z=energy a+(∑ j,∑ k,D j k*(a j*a k)) := by
    simp_rw [hg,mul_add,Finset.sum_add_distrib] at hE
    rw [hS,hI,zero_add] at hE
    have hh : (∑ i,∑ j,(a i*a j)*D i j)=∑ i,∑ j,D i j*(a i*a j) := by simp only [mul_comm]
    rwa [hh] at hE
  exact (show (1-U)*energy a≤2*energy z by linarith only [hF,seven_contact_gershgorin (a:=a) hD hsym hrow])

theorem seven_gram_projected_width {r U : ℝ} {D : Fin 7 → Fin 7 → ℝ} {p : Fin 7 → Fin 7 → ℝ}
    {a : Fin 7 → ℝ} (hD : ∀ j k,0≤D j k) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,(∑ k,D j k)≤U)
    (hg : ∀ i j, 2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+D i j)
    (hzero : ∑ i,a i=0) (hU : U<1) :
    let z : Fin 7 → ℝ := fun k=>∑ i,a i*p i k
    let b : Fin 7 → ℝ := fun i=>coordinatesDot z (p i)
    let bbar := (∑ i,b i)/7
    (1-U)*energy z ≤ 2*energy (fun i=>b i-bbar) := by
  intro z b bbar
  have ha : (1-U)*energy a≤2*energy z := seven_gram_coercive hD hsym hrow hg hzero
  have hEz : energy z=coordinatesDot z z := by simp [energy,coordinatesDot,pow_two]
  have hD' : energy z=(∑ i,a i*b i) := hEz.trans seven_dot_combination
  have hp : energy z=(∑ i,a i*(b i-bbar)) := by
    rw [hD']
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hzero,zero_mul,sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i=>b i-bbar)
  change (∑ i,a i*(b i-bbar))^2≤energy a*energy (fun i=>b i-bbar) at hcs
  rw [← hp] at hcs
  have hb : 0≤energy (fun i=>b i-bbar) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0≤energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzz : energy z=0
  · rw [hzz,mul_zero]; linarith only [hb]
  · have hn : 0<energy z := lt_of_le_of_ne hz (Ne.symm hzz)
    have hc := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hU.le)
    have hh := mul_le_mul_of_nonneg_right ha hb
    have hm : (((1-U)*energy z)*energy z)≤ (2*energy (fun i=>b i-bbar))*energy z := by
      calc
        _ = (1-U)*(energy z)^2 := by ring
        _ ≤ (1-U)*(energy a*energy (fun i=>b i-bbar)) := hc
        _ = ((1-U)*energy a)*energy (fun i=>b i-bbar) := by ring
        _ ≤ (2*energy z)*energy (fun i=>b i-bbar) := hh
        _ = _ := by ring
    exact le_of_mul_le_mul_right hm hn

theorem seven_centered_gram_width {r : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w x : Fin 7 → ℝ}
    {i : Fin 7} {b : Fin 7 → ℝ}
    (hw : ∀ j,0≤w j) (hW : (∑ j,w j)=1) (hcent : ∀ k,(∑ j,w j*p j k)=0)
    (hpos : ∀ j,energy (p j)=r^2) (hD : ∀ j k,sqDistance (p j) (p k)≤1)
    (hmin : ∀ j,w i≤w j) (hlo : 1/7≤1-2*r^2) (hhi : 1-2*r^2≤381/2500)
    (hx : x=(fun k=>∑ j,b j*p j k)) :
    let z : Fin 7 → ℝ := fun j=>coordinatesDot x (p j)
    let zm := (∑ j,z j)/7
    (2-(1-2*r^2)/(w i))*energy x≤2*energy (fun j=>z j-zm) := by
  classical
  let ℓ := 1-2*r^2
  let q := w i
  let D (j k : Fin 7) := if j=k then 0 else 1-sqDistance (p j) (p k)
  have hD' (j k : Fin 7) : 0≤D j k := by
    by_cases h:j=k
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hD j k)
  have hdiag (j : Fin 7) : D j j=0 := by simp [D]
  have hsym (j k : Fin 7) : D j k=D k j := by
    have h : sqDistance (p j) (p k)=sqDistance (p k) (p j) := by
      unfold sqDistance
      exact Finset.sum_congr rfl fun _ _=>by ring
    by_cases h':j=k
    · subst k; rfl
    · simp [D,h',Ne.symm h',h]
  have hrows : ∀ j,w j+(∑ k,D j k*w k)=ℓ := seven_contact_weight_rows hW hcent hpos
  have hq : 571/5000<q := seven_contact_weight_lower hw hW hmin hD' hdiag hsym hrows hlo hhi
  have hq0 : 0<q := by linarith only [hq]
  have hbound := seven_contact_row_envelope hq0 hmin hD' hrows
  have hU : (ℓ-q)/q<1 := by
    apply (div_lt_iff₀ hq0).mpr
    linarith only [hhi,hq]
  have hg (j k : Fin 7) : 2*coordinatesDot (p j) (p k)=2*r^2-1+(if j=k then 1 else 0)+D j k := by
    have h := sqDistance_split (p j) (p k)
    rw [hpos,hpos] at h
    by_cases h':j=k
    · subst k
      have h₀ : sqDistance (p j) (p j)=0 := by simp [sqDistance]
      simp only [if_true,D,h₀,add_zero] at *
      linarith only [h]
    · simp only [h',if_false,D,add_zero]
      linarith only [h]
  let B := ∑ j,b j
  let a (j : Fin 7) := b j-B*w j
  have ha : (∑ j,a j)=0 := by
    simp only [a,Finset.sum_sub_distrib,← Finset.mul_sum,hW,mul_one,B,sub_self]
  have hxx : (fun k=>∑ j,a j*p j k)=x := by
    funext k
    conv_rhs => rw [hx]
    calc
      _ = ∑ j,(b j*p j k-B*(w j*p j k)) := Finset.sum_congr rfl fun _ _=>by dsimp [a]; ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,hcent,mul_zero,sub_zero]
  have hW' := seven_gram_projected_width hD' hsym hbound hg ha hU
  dsimp only at hW'
  rw [hxx] at hW'
  have hcoeff : 1-(ℓ-q)/q=2-ℓ/q := by field_simp [hq0.ne']; ring
  rw [hcoeff] at hW'
  exact hW'

#print axioms seven_gram_coercive
#print axioms seven_gram_projected_width
#print axioms seven_centered_gram_width
end OSP.Borsuk
