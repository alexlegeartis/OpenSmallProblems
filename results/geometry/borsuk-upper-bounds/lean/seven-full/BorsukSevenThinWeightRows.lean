import BorsukSevenContactBand
open scoped BigOperators
namespace OSP.Borsuk

/-- Incident row mass at the lightest vertex cannot exceed the mass at all
other vertices. The proof only uses entrywise nonnegativity and symmetry. -/
theorem seven_thin_incident_mass {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ}
    {l : ℝ} {i : Fin 7} (hw : ∀ j,0≤w j) (hD : ∀ j k,0≤D j k)
    (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=l) :
    w i*(l-w i) ≤ ∑ j ∈ Finset.univ.erase i,w j*(l-w j) := by
  have hi := Finset.sum_erase_add Finset.univ (fun j=>D i j*w j) (Finset.mem_univ i)
  rw [hdiag,zero_mul,add_zero] at hi
  have hri : (∑ j ∈ Finset.univ.erase i,D i j*w j)=l-w i := by linarith only [hi,hrow i]
  rw [←hri,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hJ := Finset.single_le_sum (f:=fun k=>D j k*w k)
    (fun k _=>mul_nonneg (hD j k) (hw k)) (Finset.mem_univ i)
  have hJ' : D j i*w i≤l-w j := by linarith only [hJ,hrow j]
  have h := mul_le_mul_of_nonneg_left hJ' (hw j)
  rw [←hsym] at h
  convert h using 1 <;> ring

theorem seven_thin_incident_quadratic {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ}
    {l : ℝ} {i j : Fin 7} (hi : i≠0) (hj : j≠0) (hij : i≠j)
    (hw : ∀ j,0≤w j) (hW : ∑ j,w j=1)
    (hD : ∀ j k,0≤D j k) (hdiag : ∀ j,D j j=0) (hsym : ∀ j k,D j k=D k j)
    (hrow : ∀ j,w j+(∑ k,D j k*w k)=l) :
    (w j)^2+(1-w i-w 0-w j)^2/4 ≤ l*(1-2*w i)+(w i)^2-(w 0)^2 := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).erase i
  let Q := S.erase 0
  let T := Q.erase j
  have hz : (0:Fin 7) ∈ S := Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ _⟩
  have hJ : j∈Q := Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩⟩
  have hS : S.card=6 := by simp [S]
  have hQ : Q.card=5 := by rw [Finset.card_erase_of_mem hz,hS]
  have hT : T.card=4 := by rw [Finset.card_erase_of_mem hJ,hQ]
  have totals (f : Fin 7 → ℝ) : (∑ k∈T,f k)+f j+f 0+f i=∑ k,f k := by
    rw [show (∑ k∈T,f k)+f j=∑ k∈Q,f k from Finset.sum_erase_add Q f hJ,
      show (∑ k∈Q,f k)+f 0=∑ k∈S,f k from Finset.sum_erase_add S f hz]
    exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hwT : ∑ k∈T,w k=1-w i-w 0-w j := by linarith only [totals w,hW]
  have hinc := seven_thin_incident_mass (i:=i) hw hD hdiag hsym hrow
  simp only [mul_sub,←Finset.sum_mul,←pow_two,Finset.sum_sub_distrib] at hinc
  have hbase : (∑ k∈S,w k)=1-w i := by
    have hh := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    linarith only [show (∑ k∈S,w k)+w i=∑ k,w k from hh,hW]
  have hsquares : (∑ k∈T,(w k)^2)+(w j)^2+(w 0)^2=(∑ k∈S,(w k)^2) := by
    rw [show (∑ k∈T,(w k)^2)+(w j)^2=(∑ k∈Q,(w k)^2) from
      Finset.sum_erase_add Q (fun k=>(w k)^2) hJ]
    exact Finset.sum_erase_add S (fun k=>(w k)^2) hz
  change w i*l-(w i)^2 ≤ (∑ k∈S,w k)*l-(∑ k∈S,(w k)^2) at hinc
  rw [hbase,←hsquares] at hinc
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T w (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,hT,Nat.cast_ofNat] at hcs
  rw [hwT] at hcs
  nlinarith only [hinc,hcs]

/-- Isolate the smaller root of the incident quadratic; the sign branch
is fixed because the second lightest weight is at most A/5. -/
theorem seven_thin_second_from_incident {a H x : ℝ}
    (hx : 5*x≤a) (hQ : x^2+(a-x)^2/4≤H) :
    0≤5*H-a^2 ∧ (a-Real.sqrt (4*(5*H-a^2)))/5≤x := by
  have hpoly : (a-5*x)^2 ≤ 4*(5*H-a^2) := by nlinarith only [hQ]
  have hd : 0≤5*H-a^2 := by nlinarith only [hpoly,sq_nonneg (a-5*x)]
  refine ⟨hd,?_⟩
  have hs := Real.sq_sqrt (show 0≤4*(5*H-a^2) by positivity)
  have ht : a-5*x≤Real.sqrt (4*(5*H-a^2)) :=
    (sq_le_sq₀ (sub_nonneg.mpr hx) (Real.sqrt_nonneg _)).1 (by linarith only [hpoly,hs])
  linarith only [ht]

#print axioms seven_thin_incident_mass
#print axioms seven_thin_incident_quadratic
#print axioms seven_thin_second_from_incident
end OSP.Borsuk
