import BorsukSevenThickRegion
import BorsukSevenFacetDual
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

theorem seven_thick_contacts {box : ThickBox} (hbox : box∈boxes) {X : Type}
    (v : X → E7) (p : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ)
    (h : Fin 8 → ℝ) (n : Fin 8 → E7) {r : ℝ}
    (hr : (box.r:ℝ)≤r) (hR : r≤box.R)
    (hw : ∀ j,0<w j) (hp : ∀ j,w j≤w 0)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hPlo : (box.pLo:ℝ)≤w 0) (hPhi : w 0≤box.pHi)
    (hn : ∀ j,‖p j‖=r) (hn₁ : ∀ j,‖n j‖=1) (hh : ∀ j,(box.H:ℝ)≤h j)
    (hrepr : ∀ j x,p.coord j x=w j*(1-⟪n j,x⟫/h j))
    (hpd : ∀ j,‖p 0-p j‖^2≤1)
    (hball : ∀ x, ‖v x‖≤r) (hd : ∀ x j, ‖v x-p j‖≤1) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  let ell : ℝ := 1-2*r^2
  let D (j : Fin 8) : ℝ := 1-‖p 0-p j‖^2-(if j=0 then 1 else 0)
  let y (j : Fin 8) : E7 := (h j)⁻¹ • n j
  have hD (j : Fin 8) : 0≤D j := by
    by_cases hj : j=0
    · subst j; simp [D]
    · simp only [D,hj,if_false,sub_zero]
      linarith only [hpd j]
  have hG (j : Fin 8) : 2*⟪p 0,p j⟫=D j-ell+(if j=0 then 1 else 0) := by
    unfold D ell
    rw [norm_sub_sq_real,hn,hn]
    ring
  have hrow : ∑ j,w j*D j=ell-w 0 := by
    have hinner := congrArg (fun x : E7=>⟪p 0,x⟫) hc
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hinner
    have hsum : ∑ j,w j*(2*⟪p 0,p j⟫)=0 := by
      calc
        _ = 2*(∑ j,w j*⟪p 0,p j⟫) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hinner,mul_zero]
    simp_rw [hG,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hW,one_mul] at hsum
    have hif : (∑ j : Fin 8,w j*(if j=0 then (1:ℝ) else 0))=w 0 := by
      rw [Finset.sum_eq_single (0:Fin 8)]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hif] at hsum
    linarith only [hsum]
  have hpell : w 0≤ell := by
    have h0 : 0≤∑ j,w j*D j := Finset.sum_nonneg fun j _=>mul_nonneg (hw j).le (hD j)
    linarith only [h0,hrow]
  have hQ := ok_of_mem hbox
  unfold ok at hQ
  obtain ⟨hr₀,_,hH₀,_,_,_,_,_,_,_,he₀,_⟩ := of_decide_eq_true hQ
  have hR0 : (0:ℝ)<box.r := by exact_mod_cast hr₀
  have hH0 : (0:ℝ)<box.H := by exact_mod_cast hH₀
  have heBox : 1-2*(box.r:ℝ)^2≤box.ell := by exact_mod_cast he₀
  have heU : ell≤box.ell := by
    have hrr := (sq_le_sq₀ hR0.le (hR0.le.trans hr)).2 hr
    unfold ell
    linarith only [hrr,heBox]
  have hyy (j : Fin 8) : ‖y j‖≤1/(box.H:ℝ) := by
    have hpos := hH0.trans_le (hh j)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),hn₁,mul_one,←one_div]
    exact one_div_le_one_div_of_le hH0 (hh j)
  have hyrep (j : Fin 8) (x : E7) : p.coord j x=w j*(1-⟪y j,x⟫) := by
    rw [hrepr]
    simp [y,real_inner_smul_left,div_eq_mul_inv,mul_comm]
  exact seven_thick_region hbox v p w y D hr hR rfl heU hw hp hW hc hPlo hPhi hpell hn hyy
    hyrep hD hrow hG hball hd

#print axioms seven_thick_contacts
end OSP.Borsuk.ThickCertificate
