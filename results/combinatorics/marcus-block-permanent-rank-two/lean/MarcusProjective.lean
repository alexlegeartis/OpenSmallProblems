import MarcusDensity
import Mathlib.Analysis.InnerProductSpace.Basic

namespace OSP.MarcusProjective
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def reject (b x : E) : E := x - ⟪b,x⟫_ℂ • b

theorem reject_sq (b x : E) (hb : ‖b‖=1) :
    ‖reject b x‖^2 = ‖x‖^2 - ‖⟪b,x⟫_ℂ‖^2 := by
  rw [reject, norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm b x]
  rw [mul_comm ((starRingEnd ℂ) ⟪x,b⟫_ℂ), Complex.mul_conj, norm_smul, hb, mul_one]
  change ‖x‖^2 - 2*(((Complex.normSq ⟪x,b⟫_ℂ : ℝ):ℂ).re) + _ = _
  simp only [Complex.ofReal_re,Complex.normSq_eq_norm_sq, Complex.norm_conj]
  ring

theorem reject_contract (b x : E) (hb : ‖b‖=1) : ‖reject b x‖ ≤ ‖x‖ := by
  have H := reject_sq b x hb
  nlinarith [norm_nonneg (reject b x),norm_nonneg x,sq_nonneg ‖⟪b,x⟫_ℂ‖]

theorem reject_decomp (a b c : E) :
    reject c a = reject c (reject b a) + ⟪b,a⟫_ℂ • reject c b := by
  simp only [reject,inner_sub_right,inner_smul_right,sub_smul,smul_sub,smul_smul]
  abel

theorem reject_triangle (a b c : E) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ‖reject c a‖ ≤ ‖reject b a‖+‖reject c b‖ := by
  have H := norm_inner_le_norm (𝕜 := ℂ) b a
  rw [ha,hb,one_mul] at H
  calc
    _ ≤ ‖reject c (reject b a)‖ + ‖⟪b,a⟫_ℂ • reject c b‖ := by
      nth_rw 1 [reject_decomp a b c]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul]
      exact add_le_add (reject_contract _ _ hc) (mul_le_of_le_one_left (norm_nonneg _) H)

def dist (a b : E) : ℝ := Real.sqrt (1-‖⟪b,a⟫_ℂ‖^2)

theorem dist_eq_reject (a b : E) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    dist a b = ‖reject b a‖ := by
  unfold dist
  rw [← show ‖reject b a‖^2=1-‖⟪b,a⟫_ℂ‖^2 by rw [reject_sq b a hb,ha,one_pow]]
  exact Real.sqrt_sq (norm_nonneg _)

theorem pure_distance_triangle (a b c : E) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    dist a c ≤ dist a b+dist b c := by
  rw [dist_eq_reject a c ha hc,dist_eq_reject a b ha hb,dist_eq_reject b c hb hc]
  exact reject_triangle a b c ha hb hc

theorem exists_small_sum_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∃ i ∈ s, (a i+b i)^2 ≤
      (Real.sqrt ((∑ j ∈ s,a j^2)/s.card)+Real.sqrt ((∑ j ∈ s,b j^2)/s.card))^2 := by
  let n : ℝ := s.card
  have hn : 0 < n := by
    dsimp [n]; exact_mod_cast hs.card_pos
  let A := Real.sqrt ((∑ j ∈ s,a j^2)/n)
  let B := Real.sqrt ((∑ j ∈ s,b j^2)/n)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have HA : ∑ j ∈ s,a j^2 = n*A^2 := by
    rw [show A^2=(∑ j ∈ s,a j^2)/n from Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le)]
    field_simp
  have HB : ∑ j ∈ s,b j^2 = n*B^2 := by
    rw [show B^2=(∑ j ∈ s,b j^2)/n from Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le)]
    field_simp
  have H := Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [HA,HB] at H
  have HH : (∑ j ∈ s,a j*b j) ≤ n*A*B := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)) (mul_nonneg (mul_nonneg hn.le hA) hB)).1
    calc
      _ ≤ (n*A^2)*(n*B^2) := H
      _ = _ := by ring
  change ∃ i ∈ s, (a i+b i)^2 ≤ (A+B)^2
  apply Finset.exists_le_of_sum_le hs
  calc
    ∑ i ∈ s,(a i+b i)^2 =
        (∑ i ∈ s,a i^2) + 2*(∑ i ∈ s,a i*b i) + (∑ i ∈ s,b i^2) := by
      calc
        _ = ∑ i ∈ s,(a i^2+2*(a i*b i)+b i^2) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ ∑ _i ∈ s,(A+B)^2 := by
      rw [HA,HB,Finset.sum_const,nsmul_eq_mul,← show n=(s.card:ℝ) from rfl]
      nlinarith

theorem some_close_packet {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : E) (x y : ι → E) (hw : ‖w‖=1) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1) :
    ∃ i ∈ s, dist w (y i)^2 ≤
      (Real.sqrt ((∑ j ∈ s,dist w (x j)^2)/s.card) +
        Real.sqrt ((∑ j ∈ s,dist (x j) (y j)^2)/s.card))^2 := by
  have hd (a b : E) : 0 ≤ dist a b := Real.sqrt_nonneg _
  obtain ⟨i,hi,H⟩ := exists_small_sum_sq s hs (fun j => dist w (x j))
    (fun j => dist (x j) (y j)) (fun _ => hd _ _) (fun _ => hd _ _)
  refine ⟨i,hi,?_⟩
  exact ((sq_le_sq₀ (hd _ _) (add_nonneg (hd _ _) (hd _ _))).2
    (pure_distance_triangle w (x i) (y i) hw (hx i) (hy i))).trans H

#print axioms pure_distance_triangle
#print axioms some_close_packet
end
end OSP.MarcusProjective
