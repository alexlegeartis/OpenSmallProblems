import MarcusLarge
import Mathlib.Tactic
open scoped BigOperators
open OSP.MarcusLarge

namespace OSP.MarcusPacket
noncomputable section

theorem perms_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl _, Equiv.swap 0 1} := by
  classical
  have H : (Equiv.refl (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e
    have Q := DFunLike.congr_fun e (0 : Fin 2)
    simp at Q
  apply Finset.eq_of_subset_of_card_le (s:={Equiv.refl _,Equiv.swap 0 1})
    (t:=(Finset.univ : Finset (Equiv.Perm (Fin 2)))) (Finset.subset_univ _) ?_ |>.symm
  simp [H,Fintype.card_perm]

theorem per_two (A : Fin 2 → Fin 2 → ℂ) :
    per A = A 0 0*A 1 1+A 0 1*A 1 0 := by
  unfold per
  rw [perms_two]
  have H : (Equiv.refl (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e
    have Q := DFunLike.congr_fun e (0 : Fin 2)
    simp at Q
  rw [Finset.sum_insert (by simpa using H), Finset.sum_singleton]
  simp [Fin.prod_univ_two]

variable {α : Type*}

def pktA (a : α × Fin 2 → ℂ) (i : α) : ℂ := a (i,0)*a (i,1)
def pktB (a b : α × Fin 2 → ℂ) (i : α) : ℂ :=
  (a (i,0)*b (i,1)+b (i,0)*a (i,1))/((Real.sqrt 2 : ℝ):ℂ)
def pktC (b : α × Fin 2 → ℂ) (i : α) : ℂ := b (i,0)*b (i,1)

def gram3 (u v w : α → ℂ) (i j : α) : ℂ :=
  u i*(starRingEnd ℂ) (u j) + v i*(starRingEnd ℂ) (v j) + w i*(starRingEnd ℂ) (w j)

theorem packets_pair_gram (a b : α × Fin 2 → ℂ) (i j : α) :
    packets (gram a b) i j = 2*gram3 (pktA a) (pktB a b) (pktC b) i j := by
  have r : ((Real.sqrt 2 : ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : ((Real.sqrt 2 : ℝ):ℂ) ≠ 0 := fun h => by rw [h,zero_pow (by decide : (2:ℕ)≠0)] at r; norm_num at r
  rw [packets, per_two]
  simp only [gram,gram3,pktA,pktB,pktC,map_mul,map_add,map_div₀,Complex.conj_ofReal]
  field_simp
  linear_combination
    (2*(a (i,0)*a (i,1)*(starRingEnd ℂ) (a (j,0))*(starRingEnd ℂ) (a (j,1)) +
      b (i,0)*b (i,1)*(starRingEnd ℂ) (b (j,0))*(starRingEnd ℂ) (b (j,1))) -
    ((a (i,0)*(starRingEnd ℂ) (a (j,0))+b (i,0)*(starRingEnd ℂ) (b (j,0))) *
        (a (i,1)*(starRingEnd ℂ) (a (j,1))+b (i,1)*(starRingEnd ℂ) (b (j,1)))+
      (a (i,0)*(starRingEnd ℂ) (a (j,1))+b (i,0)*(starRingEnd ℂ) (b (j,1))) *
        (a (i,1)*(starRingEnd ℂ) (a (j,0))+b (i,1)*(starRingEnd ℂ) (b (j,0))))) * (-r)

theorem packets_diag (a b : α × Fin 2 → ℂ) (i : α)
    (hu : ∀ s, Complex.normSq (a s)+Complex.normSq (b s)=1) :
    packets (gram a b) i i = (1:ℂ) + (Complex.normSq (gram a b (i,0) (i,1)) : ℂ) := by
  have D (s : α × Fin 2) : gram a b s s = 1 := by
    rw [gram, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hu s, Complex.ofReal_one]
  have H : gram a b (i,1) (i,0) = (starRingEnd ℂ) (gram a b (i,0) (i,1)) := by
    simp [gram,map_add,map_mul,mul_comm]
  rw [packets,per_two,D,D,one_mul,H,Complex.mul_conj]

theorem packet_raw_mass (a b : α × Fin 2 → ℂ) (i : α)
    (hu : ∀ s, Complex.normSq (a s)+Complex.normSq (b s)=1) :
    Complex.normSq (pktA a i)+Complex.normSq (pktB a b i)+Complex.normSq (pktC b i) =
    (1+Complex.normSq (gram a b (i,0) (i,1)))/2 := by
  have K := congrArg Complex.re ((packets_pair_gram a b i i).symm.trans (packets_diag a b i hu))
  norm_num [gram3,Complex.mul_conj,Complex.mul_re,Complex.add_re] at K
  linarith

def mass (a b : α × Fin 2 → ℂ) (i : α) : ℝ :=
  (1 + Complex.normSq (gram a b (i,0) (i,1)))/2

theorem mass_bounds (a b : α × Fin 2 → ℂ) (i : α)
    (hu : ∀ s, Complex.normSq (a s)+Complex.normSq (b s)=1) :
    (1/2:ℝ) ≤ mass a b i ∧ mass a b i ≤ 1 := by
  constructor
  · unfold mass
    linarith [Complex.normSq_nonneg (gram a b (i,0) (i,1))]
  · have H := gram_norm_le a b hu (i,0) (i,1)
    have U := pow_le_pow_left₀ (norm_nonneg _) H 2
    unfold mass
    rw [Complex.normSq_eq_norm_sq]
    linarith

theorem packets_pair_normalize {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α × Fin 2 → ℂ)
    (hu : ∀ s, Complex.normSq (a s)+Complex.normSq (b s)=1) :
    ∃ (u v w : α → ℂ), (∀ i, Complex.normSq (u i)+Complex.normSq (v i)+Complex.normSq (w i)=1) ∧
      per (packets (gram a b)) =
        (2:ℂ)^(Fintype.card α) * (∏ i, (mass a b i : ℂ)) * per (gram3 u v w) := by
  let r (i : α) : ℂ := (Real.sqrt (mass a b i) : ℂ)
  have rg (i : α) : Complex.normSq (r i) = mass a b i := by
    simp only [r,Complex.normSq_ofReal,← pow_two]
    exact Real.sq_sqrt (by linarith [(mass_bounds a b i hu).1])
  have rr (i : α) : r i * r i = (mass a b i : ℂ) := by
    change ((Real.sqrt (mass a b i):ℝ):ℂ) * ((Real.sqrt (mass a b i):ℝ):ℂ) = _
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by linarith [(mass_bounds a b i hu).1])]
  have rn (i : α) : r i ≠ 0 := by
    intro h
    have hh := rg i
    rw [h,Complex.normSq_zero] at hh
    linarith [(mass_bounds a b i hu).1]
  have rc (i : α) : (starRingEnd ℂ) (r i) = r i := Complex.conj_ofReal _
  let u i := pktA a i/r i
  let v i := pktB a b i/r i
  let w i := pktC b i/r i
  refine ⟨u,v,w,?_,?_⟩
  · intro i
    dsimp [u,v,w]
    simp only [Complex.normSq_div]
    rw [← add_div, ← add_div, packet_raw_mass a b i hu, rg]
    exact div_self (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le (mass_bounds a b i hu).1))
  · have H : packets (gram a b) = scale (gram3 u v w) (fun i => 2*r i) r := by
      funext i j
      rw [packets_pair_gram,scale]
      simp only [gram3,u,v,w,map_div₀,rc]
      field_simp [rn i,rn j]
    rw [H, per_scale, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, mul_assoc]
    have Hpr : (∏ x, r x)*(∏ x,r x) = ∏ i, (mass a b i:ℂ) := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [rr]
    rw [← mul_assoc (∏ x, r x), Hpr]

#print axioms packets_pair_normalize
#print axioms packets_pair_gram
#print axioms packet_raw_mass
end
end OSP.MarcusPacket
