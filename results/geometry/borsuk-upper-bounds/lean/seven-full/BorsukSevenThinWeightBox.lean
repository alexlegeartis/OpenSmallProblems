import BorsukSevenThinWeightRows
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_thin_second_weight {w : Fin 7 → ℝ} {i j : Fin 7} {p : ℝ} (hij : i≠j)
    (hW : ∑ k,w k=1) (hp : ∀ k,w k≤p) : 1-w i-5*p≤w j := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).erase i
  let T := S.erase j
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
  have hS : S.card=6 := by simp [S]
  have hT : T.card=5 := by rw [Finset.card_erase_of_mem hj,hS]
  have hS' := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  have hT' := Finset.sum_erase_add S w hj
  change (∑ k ∈ S,w k)+w i=∑ k,w k at hS'
  change (∑ k ∈ T,w k)+w j=∑ k ∈ S,w k at hT'
  have hmax : (∑ k ∈ T,w k)≤∑ _k ∈ T,p := Finset.sum_le_sum fun k _=>hp k
  rw [Finset.sum_const,nsmul_eq_mul,hT,Nat.cast_ofNat] at hmax
  linarith only [hS',hT',hmax,hW]

theorem seven_thin_incident_box {l L q Q p P ql pl : ℝ}
    (hl : l≤L) (hqL : ql≤q) (hqH : q≤Q) (hpL0 : 0≤pl) (hpL : pl≤p) (hpH : p≤P)
    (hqℓ : q≤l) (hq : q≤1/2) (ha : 0≤1-Q-P) :
    let H := L*(1-2*ql)+ql^2-pl^2
    let A := 1-Q-P
    l*(1-2*q)+q^2-p^2 ≤ H ∧
      5*(l*(1-2*q)+q^2-p^2)-(1-q-p)^2 ≤ 5*H-A^2 := by
  dsimp only
  have hb := mul_nonneg (sub_nonneg.mpr hl) (show 0≤1-2*q by linarith only [hq])
  have hc := mul_nonneg (sub_nonneg.mpr hqL)
    (show 0≤2*L-q-ql by linarith only [hqℓ,hl,hqL])
  have hp' := (sq_le_sq₀ hpL0 (hpL0.trans hpL)).2 hpL
  have H : l*(1-2*q)+q^2-p^2 ≤ L*(1-2*ql)+ql^2-pl^2 :=
    by nlinarith only [hb,hc,hp']
  have hA := (sq_le_sq₀ ha (show 0≤1-q-p by linarith only [ha,hqH,hpH])).2
    (show 1-Q-P≤1-q-p by linarith only [hqH,hpH])
  exact ⟨H,by linarith only [H,hA]⟩

/-- A rational squared-margin certificate transfers a robust lower bound
on the second weight without computing a real square root. -/
theorem seven_thin_box_second {a H A U x v : ℝ}
    (hA : A≤a) (hU : 5*H-a^2≤U) (hx : 5*x≤a) (hQ : x^2+(a-x)^2/4≤H)
    (hm : 0≤A-5*v) (hs : 4*U≤(A-5*v)^2) :
    v≤x := by
  obtain ⟨hd,hl⟩ := seven_thin_second_from_incident hx hQ
  have he : 0≤4*(5*H-a^2) := by positivity
  have hle : Real.sqrt (4*(5*H-a^2))≤A-5*v := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hm).1
    rw [Real.sq_sqrt he]
    linarith only [hs,hU]
  linarith only [hl,hle,hA]

theorem seven_thin_weight_order {w : Fin 7 → ℝ} (hW : ∑ j,w j=1) (hp : ∀ j,w j≤w 0) :
    ∃ i j : Fin 7, i≠0 ∧ j≠0 ∧ i≠j ∧ (∀ k,w i≤w k) ∧
      (∀ k,k≠i → w j≤w k) ∧ 5*w j≤1-w i-w 0 ∧ w i≤1/7 ∧ 1/7≤w 0 := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).erase 0
  have hs : S.card=6 := by simp [S]
  obtain ⟨i,hi,him⟩ := Finset.exists_min_image S w (Finset.card_pos.mp (by omega))
  have hi0 := (Finset.mem_erase.mp hi).1
  let T := S.erase i
  have ht : T.card=5 := by rw [Finset.card_erase_of_mem hi,hs]
  obtain ⟨j,hj,hjm⟩ := Finset.exists_min_image T w (Finset.card_pos.mp (by omega))
  have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hji := (Finset.mem_erase.mp hj).1
  have hmin (k : Fin 7) : w i≤w k := by
    by_cases hk : k=0
    · simpa [hk] using hp i
    exact him _ (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
  have hsec (k : Fin 7) (hk : k≠i) : w j≤w k := by
    by_cases hz : k=0
    · simpa [hz] using hp j
    exact hjm _ (Finset.mem_erase.mpr ⟨hk,Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩⟩)
  refine ⟨i,j,hi0,hj0,hji.symm,hmin,hsec,?_,?_,?_⟩
  · have h := Finset.sum_le_sum (s:=T) (f:=fun _=>w j)
        (g:=w) (fun k hk=>hjm k hk)
    rw [Finset.sum_const,nsmul_eq_mul,ht,Nat.cast_ofNat] at h
    have h1 := Finset.sum_erase_add S w hi
    have h2 := Finset.sum_erase_add Finset.univ w (Finset.mem_univ (0:Fin 7))
    change (∑ k∈T,w k)+w i=∑ k∈S,w k at h1
    change (∑ k∈S,w k)+w 0=∑ k,w k at h2
    linarith only [h,h1,h2,hW]
  · have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _=>w i) (g:=w) (fun k _=>hmin k)
    have hx : (7:ℝ)*w i ≤ 1 := by simpa [nsmul_eq_mul,hW] using h
    linarith only [hx]
  · have h := Finset.sum_le_sum (s:=Finset.univ) (f:=w) (g:=fun _=>w 0) (fun k _=>hp k)
    have hx : (1:ℝ)≤7*w 0 := by simpa [nsmul_eq_mul,hW] using h
    linarith only [hx]

#print axioms seven_thin_second_weight
#print axioms seven_thin_incident_box
#print axioms seven_thin_box_second
#print axioms seven_thin_weight_order
end OSP.Borsuk
