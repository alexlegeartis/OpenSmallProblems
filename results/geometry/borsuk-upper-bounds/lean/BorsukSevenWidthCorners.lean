import Mathlib.Tactic

namespace BorsukSevenWidthCorners
noncomputable section

def ell : ℝ := 381 / 2500
def a (t : ℝ) : ℝ := (5 * t + 1) / 6
def v (t : ℝ) : ℝ := 784 / 1000 * (1 / 6 - (1 / 6 - ell) * t)
def s (t u : ℝ) : ℝ := a t * u + v t

def w1 (i : Fin 2) (j : Fin 3) (t u : ℝ) : ℝ :=
  -u + (if i.val = 1 then s t u else 0) - (if j.val = 1 then v t else 0)
def w2 (j : Fin 3) (t u : ℝ) : ℝ :=
  -u - (if j.val = 2 then v t else 0)

def energy (x y z : ℝ) : ℝ :=
  (x^2 + y^2 + 4 * z^2 + (x-y)^2 + 4 * (x-z)^2 + 4 * (y-z)^2) * (2/7)

def gap (i : Fin 2) (j : Fin 3) (t u : ℝ) : ℝ :=
  energy (w1 i j t u) (w2 j t u) (-u) - (715 / 1000)^2 * (2 - ell*t)

lemma energy_mix (x y z X Y Z k : ℝ) (h₀ : 0 ≤ k) (h₁ : k ≤ 1) :
    energy ((1-k)*x+k*X) ((1-k)*y+k*Y) ((1-k)*z+k*Z)
        ≤ (1-k)*energy x y z + k*energy X Y Z := by
  have h : 0 ≤ (1-k)*k * energy (x-X) (y-Y) (z-Z) := by
    apply mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) h₀)
    unfold energy
    positivity
  have hx : (1-k)*energy x y z + k*energy X Y Z -
        energy ((1-k)*x+k*X) ((1-k)*y+k*Y) ((1-k)*z+k*Z) =
        (1-k)*k * energy (x-X) (y-Y) (z-Z) := by
    unfold energy
    ring
  linarith

lemma gap_mix_t (i : Fin 2) (j : Fin 3) (t T u k : ℝ) (h₀ : 0 ≤ k) (h₁ : k ≤ 1) :
    gap i j ((1-k)*t+k*T) u ≤ (1-k)*gap i j t u + k*gap i j T u := by
  have h1 : w1 i j ((1-k)*t+k*T) u = (1-k)*w1 i j t u+k*w1 i j T u := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,w1,s,v,a,ell] <;> ring
  have h2 : w2 j ((1-k)*t+k*T) u = (1-k)*w2 j t u+k*w2 j T u := by
    fin_cases j <;> norm_num [Fin.val_mk,w2,v,ell] <;> ring
  unfold gap
  rw [h1,h2]
  have h3 : (1-k)*(-u)+k*(-u) = -u := by ring
  have hx := energy_mix (w1 i j t u) (w2 j t u) (-u) (w1 i j T u) (w2 j T u) (-u) k h₀ h₁
  rw [h3] at hx
  linear_combination hx

lemma gap_mix_u (i : Fin 2) (j : Fin 3) (t u U k : ℝ) (h₀ : 0 ≤ k) (h₁ : k ≤ 1) :
    gap i j t ((1-k)*u+k*U) ≤ (1-k)*gap i j t u + k*gap i j t U := by
  have h1 : w1 i j t ((1-k)*u+k*U) = (1-k)*w1 i j t u+k*w1 i j t U := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,w1,s,v,a,ell] <;> ring
  have h2 : w2 j t ((1-k)*u+k*U) = (1-k)*w2 j t u+k*w2 j t U := by
    fin_cases j <;> norm_num [Fin.val_mk,w2,v,ell] <;> ring
  have h3 : -((1-k)*u+k*U) = (1-k)*(-u)+k*(-U) := by ring
  unfold gap
  rw [h1,h2,h3]
  have hx := energy_mix (w1 i j t u) (w2 j t u) (-u) (w1 i j t U) (w2 j t U) (-U) k h₀ h₁
  linear_combination hx

lemma interval_bound (f : ℝ → ℝ) (a b x : ℝ) (h : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (hmix : ∀ k : ℝ, 0 ≤ k → k ≤ 1 → f ((1-k)*a+k*b) ≤ (1-k)*f a+k*f b)
    (hf₁ : f a < 0) (hf₂ : f b < 0) : f x < 0 := by
  let k := (x-a)/(b-a)
  have hp : 0 < b-a := sub_pos.mpr h
  have h₀ : 0 ≤ k := div_nonneg (sub_nonneg.mpr ha) hp.le
  have h₁ : k ≤ 1 := by
    exact (div_le_iff₀ hp).2 (by linarith)
  have hi : (1-k)*a + k*b = x := by
    dsimp [k]
    field_simp [ne_of_gt hp]
    ring
  have hh := hmix k h₀ h₁
  rw [hi] at hh
  have hA := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hf₁.le
  have hB := mul_nonpos_of_nonneg_of_nonpos h₀ hf₂.le
  rcases h₀.eq_or_lt with he | hh₀
  · rw [← he] at hh
    linarith
  · have hb' := mul_neg_of_pos_of_neg hh₀ hf₂
    linarith

theorem width_gap (i : Fin 2) (j : Fin 3) {t u : ℝ} (ht₀ : 7 ≤ t)
    (ht₁ : t ≤ 5000/571) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 549/10000) :
    gap i j t u < 0 := by
  have h0 : gap i j 7 0 < 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,gap,energy,w1,w2,s,v,a,ell]
  have h1 : gap i j 7 (549/10000) < 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,gap,energy,w1,w2,s,v,a,ell]
  have h2 : gap i j (5000/571) 0 < 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,gap,energy,w1,w2,s,v,a,ell]
  have h3 : gap i j (5000/571) (549/10000) < 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Fin.val_mk,gap,energy,w1,w2,s,v,a,ell]
  have hleft := interval_bound (gap i j 7) 0 (549/10000) u (by norm_num)
    hu₀ hu₁ (gap_mix_u i j 7 0 (549/10000)) h0 h1
  have hright := interval_bound (gap i j (5000/571)) 0 (549/10000) u (by norm_num)
    hu₀ hu₁ (gap_mix_u i j (5000/571) 0 (549/10000)) h2 h3
  exact interval_bound (fun T => gap i j T u) 7 (5000/571) t (by norm_num)
    ht₀ ht₁ (gap_mix_t i j 7 (5000/571) u) hleft hright

#print axioms width_gap
end
end BorsukSevenWidthCorners
