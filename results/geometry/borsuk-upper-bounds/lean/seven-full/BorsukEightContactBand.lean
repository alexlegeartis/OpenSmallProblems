import BorsukEightProjectedGram
open scoped BigOperators
namespace OSP.Borsuk
theorem eight_contact_weight_rows {r : ℝ} {p : Fin 8 → Fin 7 → ℝ} {w : Fin 8 → ℝ}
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

theorem eight_contact_min_weight {D : Fin 8 → Fin 8 → ℝ} {w : Fin 8 → ℝ} {ℓ : ℝ} {i : Fin 8}
    (hw : ∀ j,0≤w j) (hW : (∑ j,w j)=1) (hmin : ∀ j,w i≤w j)
    (hD : ∀ j k,0≤D j k) (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=ℓ) :
    ℓ*(1-7*ℓ)≤(w i)^2 := by
  classical
  let T := (Finset.univ : Finset (Fin 8)).erase i
  have hTc : T.card=7 := by simp [T]
  have hwl (j : Fin 8) : w j ≤ ℓ :=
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

theorem eight_contact_weight_lower {D : Fin 8 → Fin 8 → ℝ} {w : Fin 8 → ℝ} {ℓ : ℝ} {i : Fin 8}
    (hw : ∀ j,0≤w j) (hW : (∑ j,w j)=1) (hmin : ∀ j,w i≤w j)
    (hD : ∀ j k,0≤D j k) (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=ℓ) (hl : 1/8≤ℓ) (hu : ℓ≤1081/8000) :
    171/2000 < w i := by
  have h := eight_contact_min_weight hw hW hmin hD hdiag hsym hrow
  have hL := mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤7*((1081/8000:ℝ)+ℓ)-1 by linarith only [hl])
  nlinarith only [h,hL,hw i]


/-- All but two distinct sites contribute at most six times the maximum weight. -/
theorem eight_second_weight {w : Fin 8 → ℝ} {i j : Fin 8} {p : ℝ} (hij : i≠j)
    (hW : ∑ k,w k=1) (hp : ∀ k, w k≤p) : 1-w i-6*p≤w j := by
  classical
  let S := (Finset.univ : Finset (Fin 8)).erase i
  let T := S.erase j
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
  have hS : S.card=7 := by simp [S]
  have hT : T.card=6 := by rw [Finset.card_erase_of_mem hj,hS]
  have hS' := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  have hT' := Finset.sum_erase_add S w hj
  change (∑ k ∈ S,w k)+w i=∑ k,w k at hS'
  change (∑ k ∈ T,w k)+w j=∑ k ∈ S,w k at hT'
  have hmax : (∑ k ∈ T,w k)≤∑ _k ∈ T,p := Finset.sum_le_sum fun k _=>hp k
  rw [Finset.sum_const,nsmul_eq_mul,hT,Nat.cast_ofNat] at hmax
  linarith only [hS',hT',hmax,hW]

#print axioms eight_contact_weight_rows
#print axioms eight_contact_weight_lower
#print axioms eight_second_weight
end OSP.Borsuk
