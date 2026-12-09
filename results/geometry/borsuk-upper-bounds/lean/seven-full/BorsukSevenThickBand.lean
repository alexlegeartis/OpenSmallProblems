import BorsukSevenThickContacts
import BorsukSevenThinThickRemaining
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThickCertificate

theorem rowEll_check : (List.finRange 14).all (fun i=>decide (1-2*rowRLo i^2≤rowEll i))=true :=
  by decide +kernel

theorem seven_thick_band {i : Fin 14} {X : Type}
    (v : X → E7) (p : AffineBasis (Fin 8) ℝ E7) (w : Fin 8 → ℝ)
    (h : Fin 8 → ℝ) (n : Fin 8 → E7) {r : ℝ}
    (hr : (rowRLo i:ℝ)≤r) (hR : r≤rowRHi i)
    (hw : ∀ j,0<w j) (hp : ∀ j,w j≤w 0)
    (hW : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hPlo : (p0 i:ℝ)≤w 0)
    (hn : ∀ j,‖p j‖=r) (hn₁ : ∀ j,‖n j‖=1) (hh : ∀ j,(rowH i:ℝ)≤h j)
    (hrepr : ∀ j x,p.coord j x=w j*(1-⟪n j,x⟫/h j))
    (hpd : ∀ j,‖p 0-p j‖^2≤1)
    (hball : ∀ x, ‖v x‖≤r) (hd : ∀ x j, ‖v x-p j‖≤1) :
    StrictCover (fun x z => ‖v x-v z‖^2) 44 := by
  have hrbase : (0:ℝ)≤rowRLo i := by
    have h : (0:Rat)≤rowRLo i := by fin_cases i <;> decide +kernel
    exact_mod_cast h
  have hr2 := (sq_le_sq₀ hrbase (hrbase.trans hr)).2 hr
  have hellRat := of_decide_eq_true (List.all_eq_true.mp rowEll_check i (List.mem_finRange i))
  have hell : (1:ℝ)-2*(rowRLo i:ℝ)^2≤rowEll i := by exact_mod_cast hellRat
  have hin (j : Fin 8) : ‖p 0-p j‖^2=2*r^2-2*⟪p 0,p j⟫ := by
    rw [norm_sub_sq_real,hn,hn]
    ring
  have hinner := congrArg (fun x : E7=>⟪p 0,x⟫) hc
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hinner
  have hdist : (∑ j,w j*‖p 0-p j‖^2)=2*r^2 := by
    simp_rw [hin, mul_sub, Finset.sum_sub_distrib, ←Finset.sum_mul, hW, one_mul,
      ←mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ←Finset.mul_sum, hinner, mul_zero, sub_zero]
  have hupper : (∑ j,w j*‖p 0-p j‖^2)≤(∑ j : Fin 8,w j*(if j=0 then (0:ℝ) else 1)) := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw j).le
    by_cases he : j=0
    · subst j; simp
    · simpa [he] using hpd j
  have hsum : (∑ j : Fin 8,w j*(if j=0 then (0:ℝ) else 1))=1-w 0 := by
    have hh (j : Fin 8) : w j*(if j=0 then (0:ℝ) else 1)=w j-(if j=0 then w 0 else 0) := by
      by_cases e : j=0
      · subst j; simp
      · simp [e]
    simp_rw [hh,Finset.sum_sub_distrib,hW]
    simp
  have hpE : w 0≤rowEll i := by
    rw [hdist,hsum] at hupper
    linarith only [hupper,hr2,hell]
  obtain ⟨box,hbox,hlo,hhi,hbr,hbR,hbH,_,_,_⟩ := select_weight_box i hPlo hpE
  exact seven_thick_contacts hbox v p w h n (by simpa [hbr] using hr) (by simpa [hbR] using hR)
    hw hp hW hc hlo hhi hn hn₁ (by simpa [hbH] using hh) hrepr hpd hball hd

#print axioms seven_thick_band
end OSP.Borsuk.ThickCertificate
