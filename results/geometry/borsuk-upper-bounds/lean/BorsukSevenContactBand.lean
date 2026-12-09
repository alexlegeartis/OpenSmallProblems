import BorsukSevenContactGram
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_contact_weight_rows {r : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ}
    (hW : (∑ i,w i)=1) (hcent : ∀ k,(∑ i,w i*p i k)=0)
    (hpos : ∀ i, energy (p i)=r^2) :
    ∀ i, w i+(∑ j,(if i=j then 0 else 1-sqDistance (p i) (p j))*w j)=1-2*r^2 := by
  classical
  intro i
  have hdot : (∑ j,w j*coordinatesDot (p i) (p j))=0 := by
    unfold coordinatesDot
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hd (k : Fin 7) : (∑ j,w j*(p i k*p j k))=0 := by
      calc
        _ = ∑ j,p i k*(w j*p j k) := Finset.sum_congr rfl fun _ _=>by ring
        _ = _ := by rw [← Finset.mul_sum,hcent,mul_zero]
    simp only [hd,Finset.sum_const_zero]
  have hsum : (∑ j,w j*sqDistance (p i) (p j))=2*r^2 := by
    simp only [sqDistance_split,hpos,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← mul_assoc,← Finset.sum_mul,hW,one_mul]
    have hG : (∑ x, w x*2*coordinatesDot (p i) (p x))=2*(∑ x,w x*coordinatesDot (p i) (p x)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _=>by ring
    rw [hG,hdot]; ring
  have hSelf : sqDistance (p i) (p i)=0 := by simp [sqDistance]
  have hS := Finset.sum_erase_add Finset.univ (fun j=>w j*sqDistance (p i) (p j)) (Finset.mem_univ i)
  rw [hSelf,mul_zero,add_zero,hsum] at hS
  have hT := Finset.sum_erase_add Finset.univ (fun j=>(if i=j then 0 else 1-sqDistance (p i) (p j))*w j)
    (Finset.mem_univ i)
  simp only [if_true,zero_mul,add_zero] at hT
  have hM : (∑ j ∈ Finset.univ.erase i,(if i=j then 0 else 1-sqDistance (p i) (p j))*w j)=
      (∑ j∈Finset.univ.erase i,w j)-(∑ j∈Finset.univ.erase i,w j*sqDistance (p i) (p j)) := by
    calc
      _ = ∑ j∈Finset.univ.erase i,(w j-w j*sqDistance (p i) (p j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
        ring
      _ = _ := Finset.sum_sub_distrib _ _
  have hW' := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  rw [hW] at hW'
  linarith only [hT,hM,hS,hW']

theorem seven_contact_min_weight {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ} {ℓ : ℝ} {i : Fin 7}
    (hw : ∀ j,0≤w j) (hW : (∑ j,w j)=1) (hmin : ∀ j,w i≤w j)
    (hD : ∀ j k,0≤D j k) (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=ℓ) :
    ℓ*(1-6*ℓ)≤(w i)^2 := by
  classical
  let T := (Finset.univ : Finset (Fin 7)).erase i
  have hTc : T.card=6 := by simp [T]
  have hwl (j : Fin 7) : w j ≤ ℓ :=
    le_of_add_le_of_nonneg_left (hrow j).le (Finset.sum_nonneg fun k _=>mul_nonneg (hD j k) (hw k))
  have hsumW := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  change (∑ j∈T,w j)+w i=∑ j,w j at hsumW
  rw [hW] at hsumW
  have hi := Finset.sum_erase_add Finset.univ (fun j=>D i j*w j) (Finset.mem_univ i)
  rw [hdiag,zero_mul,add_zero] at hi
  have hri : (∑ j∈T,D i j*w j)=ℓ-w i := by linarith only [hi,hrow i]
  have h1 : (∑ j∈T,w i*(D i j*w j))≤∑ j∈T,w j*(ℓ-w j) := by
    apply Finset.sum_le_sum
    intro j _
    have hJ := Finset.single_le_sum (f:=fun k=>D j k*w k) (fun k _=>mul_nonneg (hD j k) (hw k)) (Finset.mem_univ i)
    have hJ' : D j i*w i≤ℓ-w j := by linarith only [hJ,hrow j]
    have h := mul_le_mul_of_nonneg_left hJ' (hw j)
    rw [← hsym] at h
    convert h using 1 <;> ring
  rw [← Finset.mul_sum,hri] at h1
  have h2 : (∑ j∈T,w j*(ℓ-w j))≤∑ j∈T,ℓ*(ℓ-w j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwl j) (sub_nonneg.mpr (hwl j))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hTc,Nat.cast_ofNat] at h2
  rw [show (∑ j∈T,w j)=1-w i by linarith only [hsumW]] at h2
  nlinarith only [h1,h2]

theorem seven_contact_weight_lower {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ} {ℓ : ℝ} {i : Fin 7}
    (hw : ∀ j,0≤w j) (hW : (∑ j,w j)=1) (hmin : ∀ j,w i≤w j)
    (hD : ∀ j k,0≤D j k) (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=ℓ) (hl : 1/7≤ℓ) (hu : ℓ≤381/2500) :
    571/5000 < w i := by
  have h := seven_contact_min_weight hw hW hmin hD hdiag hsym hrow
  have hL := mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤6*((381/2500:ℝ)+ℓ)-1 by linarith only [hl])
  nlinarith only [h,hL,hw i]

theorem seven_contact_row_envelope {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ} {ℓ q : ℝ}
    (hq : 0<q) (hmin : ∀ j,q≤w j) (hD : ∀ j k,0≤D j k)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=ℓ) :
    ∀ j,(∑ k,D j k)≤(ℓ-q)/q := by
  intro j
  have h : q*(∑ k,D j k)≤∑ k,D j k*w k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmin k) (hD j k)
  apply (le_div_iff₀ hq).mpr
  nlinarith only [h,hrow j,hmin j]

theorem seven_contact_gershgorin {D : Fin 7 → Fin 7 → ℝ} {U : ℝ} {a : Fin 7 → ℝ}
    (hD : ∀ j k,0≤D j k) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,(∑ k,D j k)≤U) :
    -U*energy a≤∑ j,∑ k,D j k*(a j*a k) := by
  let S := ∑ j,∑ k,D j k*(a j)^2
  have hUp : S≤U*energy a := by
    unfold S energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
  have hSym : (∑ j,∑ k,D j k*(a k)^2)=S := by
    rw [Finset.sum_comm]
    unfold S
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hsym k j]
  have hh (j k : Fin 7) : -(D j k*(a j)^2)-D j k*(a k)^2≤2*(D j k*(a j*a k)) := by
    nlinarith only [mul_nonneg (hD j k) (sq_nonneg (a j+a k))]
  have hSum : (∑ j,∑ k,(-(D j k*(a j)^2)-D j k*(a k)^2))≤
      ∑ j,∑ k,2*(D j k*(a j*a k)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hh j k
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at hSum
  rw [hSym] at hSum
  change -S-S≤2*(∑ j,∑ k,D j k*(a j*a k)) at hSum
  linarith only [hSum,hUp]

#print axioms seven_contact_weight_rows
#print axioms seven_contact_min_weight
#print axioms seven_contact_weight_lower
#print axioms seven_contact_row_envelope
#print axioms seven_contact_gershgorin
end OSP.Borsuk
