import CSSRadius
namespace OSP.CSS
open scoped BigOperators

def ecsM : Fin 13→ℤ := ![30,6,6,10,10,10,10,15,30,30,30,30,30]
def ecsR : Fin 13→ℤ := ![25,2,4,1,3,7,9,0,5,6,12,18,24]
def ecsA : Fin 13→ℕ := ![1,5,5,3,3,3,3,2,1,1,1,1,1]

theorem ecsM_pos (i : Fin 13) : 0<ecsM i := by fin_cases i <;> decide
theorem ecsA_pos (i : Fin 13) : 0<ecsA i := by fin_cases i <;> decide
theorem ecsA_mul_M (i : Fin 13) : (ecsA i:ℤ)*ecsM i=30 := by fin_cases i <;> decide

theorem ecs_residues_check (k : Fin 30) :
    (∑ i, (ecsA i:ℤ)*((((k:ℕ):ℤ)-ecsR i)%ecsM i))=180 := by
  fin_cases k <;> decide +kernel

theorem ecs_residues (k : ℤ) : (∑ i, (ecsA i:ℤ)*((k-ecsR i)%ecsM i))=180 := by
  let r := k%30
  have hr : 0≤r := Int.emod_nonneg _ (by decide)
  have hr' : r<30 := Int.emod_lt_of_pos _ (by decide)
  let k0 : Fin 30 := ⟨r.toNat,by omega⟩
  have e : ((k0:ℕ):ℤ)=r := Int.toNat_of_nonneg hr
  have hi (i : Fin 13) : (k-ecsR i)%ecsM i=(r-ecsR i)%ecsM i := by
    have H : ecsM i∣(30:ℤ) := ⟨ecsA i,by rw [mul_comm,ecsA_mul_M]⟩
    have eQ : k = (k/30)*30 + r := by have := Int.emod_add_ediv_mul k 30; omega
    have e' : (k-ecsR i)=(r-ecsR i)+(k/30)*30 := by linarith
    rw [e',Int.add_emod]
    have z : ((k/30)*(30:ℤ))%ecsM i=0 :=
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right H _)
    rw [z,add_zero,Int.emod_emod]
  simp_rw [hi,←e]
  exact ecs_residues_check k0

theorem fract_div_int_shift (s : ℝ) (r m : ℤ) (hm : 0<m) :
    Int.fract ((s-r)/m)=(((((⌊s⌋-r)%m:ℤ):ℝ))+Int.fract s)/m := by
  let q := (⌊s⌋-r)/m
  let v := (⌊s⌋-r)%m
  have hv : 0≤v := Int.emod_nonneg _ hm.ne'
  have hv2 : v<m := Int.emod_lt_of_pos _ hm
  have he : (v:ℝ)+(q:ℝ)*(m:ℝ)=(⌊s⌋:ℤ)-(r:ℝ) := by
    exact_mod_cast (Int.emod_add_ediv_mul (⌊s⌋-r) m)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have H : (s-r)/m=((v:ℝ)+Int.fract s)/m+q := by
    field_simp
    unfold Int.fract
    linarith
  rw [H,Int.fract_add_intCast]
  apply Int.fract_eq_self.2
  refine ⟨div_nonneg (add_nonneg (by exact_mod_cast hv) (Int.fract_nonneg _)) hm'.le,?_⟩
  apply (div_lt_iff₀ hm').2
  have T : (v:ℝ)+1≤m := by exact_mod_cast (show v+1≤m by omega)
  linarith [Int.fract_lt_one s]

theorem ecs_exact_fract (t : ℝ) :
    (∑ i, Int.fract (-(ecsR i:ℝ)/(ecsM i:ℝ)+(ecsA i:ℝ)*t))=6+Int.fract (30*t) := by
  have h1 (i : Fin 13) : (ecsA i:ℝ)*(ecsM i:ℝ)=30 := by exact_mod_cast ecsA_mul_M i
  have hm (i : Fin 13) : (ecsM i:ℝ)≠0 := by exact_mod_cast (ecsM_pos i).ne'
  have h (i : Fin 13) : -(ecsR i:ℝ)/(ecsM i:ℝ)+(ecsA i:ℝ)*t = (30*t-(ecsR i:ℝ))/(ecsM i:ℝ) := by
    field_simp [hm i]
    linear_combination t*h1 i
  simp_rw [h,fract_div_int_shift (30*t) _ _ (ecsM_pos _)]
  have q (i : Fin 13) : (1:ℝ)/(ecsM i:ℝ)=(ecsA i:ℝ)/30 := by
    field_simp [hm i]
    linarith [h1 i]
  have S (i : Fin 13) :
      ((↑((⌊30*t⌋-ecsR i)%ecsM i):ℝ)+Int.fract (30*t))/(ecsM i:ℝ)=
      ((ecsA i:ℝ)*(↑((⌊30*t⌋-ecsR i)%ecsM i):ℝ)+(ecsA i:ℝ)*Int.fract (30*t))/30 := by
    rw [div_eq_mul_one_div, q i]
    ring
  simp_rw [S]
  rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul]
  have V : (∑ i,(ecsA i:ℝ)*(↑((⌊30*t⌋-ecsR i)%ecsM i):ℝ))=180 := by exact_mod_cast ecs_residues ⌊30*t⌋
  have C0 : (∑ i,ecsA i)=30 := by decide +kernel
  have C : (∑ i,(ecsA i:ℝ))=30 := by exact_mod_cast C0
  rw [V,C]
  ring

#print axioms ecs_exact_fract
end OSP.CSS
