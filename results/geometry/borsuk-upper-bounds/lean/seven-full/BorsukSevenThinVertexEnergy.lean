import BorsukGramMixedSigns
import BorsukSevenThinWeightedSimplex
import BorsukSevenThinCornersCast
open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate
open BorsukSevenWidthSimplex (centeredEnergy)

noncomputable def thinProfile (u s d : ℝ) (i j : Fin 6) : Fin 7 → ℝ :=
  Fin.cases 0 (fun k => -u+(if k.val=i.val then s else 0)-(if k.val=j.val then d else 0))

theorem profile_energy_same (i : Fin 6) (u s d : ℝ) :
    centeredEnergy (thinProfile u s d i i)=centerR u (s-d) 0 := by
  fin_cases i <;> simp only [centeredEnergy,centerR,form7,thinProfile,Fin.sum_univ_succ,
    Fin.sum_univ_zero,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Fin.val_mk,Fintype.card_fin] <;> norm_num <;> ring

theorem profile_energy_distinct (i j : Fin 6) (hij : i≠j) (u s d : ℝ) :
    centeredEnergy (thinProfile u s d i j)=centerR u s d ∧
    energy (thinProfile u s d i j)=rawR u s d := by
  fin_cases i <;> fin_cases j <;> (try contradiction) <;>
    simp only [centeredEnergy,energy,centerR,form7,rawR,thinProfile,Fin.sum_univ_succ,
      Fin.sum_univ_zero,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,Fin.val_mk,Fintype.card_fin] <;>
    norm_num <;> constructor <;> ring

theorem profile_centered_bound {x : Fin 7 → ℝ} {τ T : ℝ} {z : Fin 7 → ℝ}
    (hτ : τ<1) (hGram : (1-τ)*energy x≤2*centeredEnergy z)
    (hCert : 2*centeredEnergy z < T*(1-τ)) :
    energy x<T := by
  exact lt_of_mul_lt_mul_left (by simpa only [mul_comm T] using hGram.trans_lt hCert)
    (sub_nonneg.mpr hτ.le)

#print axioms profile_energy_same
#print axioms profile_energy_distinct
#print axioms profile_centered_bound
end OSP.Borsuk.ThinCertificate

open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

theorem profile_mixed_bound {D : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ}
    {ell L qk qj u s d W : ℝ} (i j : Fin 6) (hij : i≠j)
    (hD : ∀ a b,0≤D a b) (hdiag : ∀ a,D a a=0) (hsym : ∀ a b,D a b=D b a)
    (hw : ∀ a,0≤w a) (hrow : ∑ a,D i.succ a*w a=ell-w i.succ)
    (hL : ell≤L) (hqk : qk≤w i.succ) (hqj : 0<qj)
    (hother : ∀ a,a≠i.succ → qj≤w a)
    (hu : 0≤u) (hd : 0≤d) (hW : 0≤W) (hdU : d≤W/qj) :
    let z := thinProfile u s d i j
    (-(∑ a,∑ b,D a b*(z a*z b)))≤
      2*max (s-u) 0*(L-qk)*(u/qj+W/qj^2) := by
  let z := thinProfile u s d i j
  let m := u/qj+W/qj^2
  have hm : 0≤m := by unfold m; positivity
  have hN (a : Fin 7) (ha : a≠i.succ) : z a≤0 := by
    revert ha
    refine Fin.cases ?_ ?_ a
    · simp [z,thinProfile]
    · intro k hk
      have hki : k≠i := fun e=>hk (congrArg Fin.succ e)
      simp only [z,thinProfile,Fin.cases_succ,if_neg (fun e=>hki (Fin.ext e)),add_zero]
      split <;> linarith only [hu,hd]
  have hMg : u+d≤m*qj := by
    have hi' : (u/qj+W/qj^2)*qj=u+W/qj := by field_simp [hqj.ne'] <;> ring
    change u+d≤(u/qj+W/qj^2)*qj
    rw [hi']
    linarith only [hdU]
  have hNw (a : Fin 7) (ha : a≠i.succ) : -z a≤m*w a := by
    have hh := mul_le_mul_of_nonneg_left (hother a ha) hm
    have hz : -z a≤u+d := by
      revert ha
      refine Fin.cases ?_ ?_ a
      · intro _
        change -(0:ℝ)≤u+d
        linarith only [hu,hd]
      · intro k hk
        have hki : k≠i := fun e=>hk (congrArg Fin.succ e)
        simp only [z,thinProfile,Fin.cases_succ,if_neg (fun e=>hki (Fin.ext e)),add_zero]
        split <;> linarith only [hu,hd]
    exact hz.trans (hMg.trans hh)
  have hraw := contact_quadratic_one_positive i.succ hD hsym (hdiag _) hN hm hw hNw hrow
  have hzi : z i.succ=s-u := by
    have hm : i.val≠j.val := fun e=>hij (Fin.ext e)
    simp [z,thinProfile,hm]; ring
  rw [hzi] at hraw
  exact hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [hL,hqk] : ell-w i.succ≤L-qk)
    (by positivity : 0≤2*max (s-u) 0)) hm)

theorem profile_inverse_bound {x : Fin 7 → ℝ} {τ τ0 T E Z : ℝ}
    (hτ : 0≤τ) (hτ0 : τ≤τ0) (h0 : τ0<1)
    (he : 0≤E)
    (hGram : energy x≤2*((1+τ^2/(1-τ))*E+Z))
    (hCert : 2*((1+τ0^2/(1-τ0))*E+Z)<T) :
    energy x<T := by
  have hlo : 0<1-τ := by linarith only [hτ0,h0]
  have hhi : 0<1-τ0 := by linarith only [h0]
  have hW := (sq_le_sq₀ hτ (hτ.trans hτ0)).2 hτ0
  have hh : τ^2/(1-τ)≤τ0^2/(1-τ0) :=
    div_le_div₀ (sq_nonneg _) hW hhi (by linarith only [hτ0])
  calc
    _ ≤ _ := hGram
    _ ≤ 2*((1+τ0^2/(1-τ0))*E+Z) := by
      have ht := mul_le_mul_of_nonneg_right (add_le_add_left hh 1) he
      nlinarith only [ht]
    _ < T := hCert

#print axioms profile_mixed_bound
#print axioms profile_inverse_bound
end OSP.Borsuk.ThinCertificate
