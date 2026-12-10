import MarcusProjective
import Mathlib.Analysis.MeanInequalities

namespace OSP.MarcusMass
open OSP.MarcusProjective
open scoped InnerProductSpace BigOperators
noncomputable section

def mean {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ s, f i)/s.card
def loss {ι : Type*} (s : Finset ι) (g : ι → ℝ) : ℝ :=
  1-(∏ i ∈ s, g i)^((s.card:ℝ)⁻¹)

theorem mean_mono {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : mean s f ≤ mean s g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_const_sub {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (k : ℝ) (g : ι → ℝ) : mean s (fun i => k-g i) = k-mean s g := by
  have hn : (s.card:ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  unfold mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem mean_mul_left {ι : Type*} (s : Finset ι) (k : ℝ) (g : ι → ℝ) :
    mean s (fun i => k*g i) = k*mean s g := by
  unfold mean
  rw [← Finset.mul_sum,mul_div_assoc]

theorem mean_loss_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) :
    mean s (fun i => 1-g i) ≤ loss s g := by
  have hcard : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos
  have H := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) g
    (fun _ _ => zero_le_one) (by simpa using hcard) hg
  rw [mean_const_sub s hs]
  apply sub_le_sub_left
  simpa [mean,loss] using H

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def overlap (x y : E) : ℝ := ‖⟪y,x⟫_ℂ‖^2

theorem dist_sq (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    OSP.MarcusProjective.dist x y^2 = 1-overlap x y := by
  rw [dist_eq_reject x y hx hy, reject_sq y x hy]
  simp [overlap,hx]

theorem aggregate_raw_mass {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : E) (x y : ι → E) (g : ι → ℝ) (raw : ι → ι → ℝ) (l : ℝ)
    (hw : ‖w‖=1) (hx : ∀ i, ‖x i‖=1) (hy : ∀ i, ‖y i‖=1)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hl : 0 ≤ l)
    (hdef : ∀ i ∈ s, OSP.MarcusProjective.dist (x i) (y i)^2 ≤ 1-g i)
    (hmean : mean s (fun i => overlap w (x i)) = l)
    (hdom : ∀ z, l*overlap z w ≤ mean s (fun i => overlap z (x i)))
    (hraw : ∀ i ∈ s, ∀ j ∈ s, overlap (y j) (x i) - (1-g i)/2 ≤ raw i j) :
    ∃ j ∈ s, l*max 0 (1-(Real.sqrt (1-l)+Real.sqrt (loss s g))^2) - loss s g/2 ≤
      mean s (fun i => raw i j) := by
  let B := loss s g
  have HB : mean s (fun i => 1-g i) ≤ B := mean_loss_le s hs g hg
  have hd : mean s (fun i => OSP.MarcusProjective.dist w (x i)^2)=1-l := by
    have H (i : ι) := dist_sq w (x i) hw (hx i)
    simp_rw [H]
    rw [mean_const_sub s hs,hmean]
  have he : mean s (fun i => OSP.MarcusProjective.dist (x i) (y i)^2) ≤ B :=
    (mean_mono s hdef).trans HB
  obtain ⟨j,hj,Hj⟩ := some_close_packet s hs w x y hw hx hy
  change OSP.MarcusProjective.dist w (y j)^2 ≤
    (Real.sqrt (mean s (fun i => OSP.MarcusProjective.dist w (x i)^2))+
      Real.sqrt (mean s (fun i => OSP.MarcusProjective.dist (x i) (y i)^2)))^2 at Hj
  rw [hd,dist_sq w _ hw (hy _)] at Hj
  have hpow := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg (1-l)) (Real.sqrt_nonneg _))
    (add_le_add_right (Real.sqrt_le_sqrt he) (Real.sqrt (1-l))) 2
  have hfinal : max 0 (1-(Real.sqrt (1-l)+Real.sqrt B)^2) ≤ overlap (y j) w := by
    apply max_le (sq_nonneg _)
    have HH := Hj.trans hpow
    unfold overlap at HH
    rw [norm_inner_symm (𝕜 := ℂ) (y j) w] at HH
    linarith
  refine ⟨j,hj,?_⟩
  have K := mean_mono s (fun i hi => hraw i hi j hj)
  have J : mean s (fun i => overlap (y j) (x i) - (1-g i)/2) =
      mean s (fun i => overlap (y j) (x i)) - mean s (fun i => 1-g i)/2 := by
    unfold mean
    rw [Finset.sum_sub_distrib]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    ring
  rw [J] at K
  have hMul := mul_le_mul_of_nonneg_left hfinal hl
  have hDom := hdom (y j)
  linarith
#print axioms aggregate_raw_mass
end
end OSP.MarcusMass
