import CylinderBody
namespace OSP.Cylinder
noncomputable section

def pairTerm (x : V) (i j : Fin 3) : ℝ := max |x i| (s*|x j|)
def ordSum (x : V) : ℝ :=
  pairTerm x 0 1 + pairTerm x 0 2 + pairTerm x 1 0 +
  pairTerm x 1 2 + pairTerm x 2 0 + pairTerm x 2 1

theorem ordSum_perm (x : V) (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ordSum x = pairTerm x i j + pairTerm x i k + pairTerm x j i +
      pairTerm x j k + pairTerm x k i + pairTerm x k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (try exact False.elim (hij rfl)) <;> (try exact False.elim (hik rfl)) <;>
    (try exact False.elim (hjk rfl)) <;> unfold ordSum <;> simp only [show (⟨0, by decide⟩ : Fin 3) = 0 by decide, show (⟨1, by decide⟩ : Fin 3) = 1 by decide, show (⟨2, by decide⟩ : Fin 3) = 2 by decide] <;> ring

theorem upper_sorted_pair {x : V} {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |x k|≤|x j|) (hji : |x j|≤|x i|) :
    ∀ l m : Fin 3, l≠m → |x l|+s*|x m| ≤ |x i|+s*|x j| := by
  intro l m hlm
  rcases fin3_exhaust i j k hij hik hjk l with rfl|rfl|rfl <;>
    rcases fin3_exhaust _ _ _ hij hik hjk m with rfl|rfl|rfl <;>
    (try exact False.elim (hlm rfl)) <;>
    unfold s <;> linarith

theorem radial_closed {x : V} {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |x k|≤|x j|) (hji : |x j|≤|x i|) (hpos : 0< |x i|)
    {r : ℝ} (hr : 0≤r) :
    r • x ∈ body ↔ r ≤ 1/(|x i|+s*|x j|) := by
  have hs : 0 < s := by norm_num [s]
  have hsum : 0 < |x i|+s*|x j| := by positivity
  rw [actual_body, le_div_iff₀ hsum]
  constructor
  · intro h
    have H := h i j hij
    change |r*x i|+s*|r*x j|≤1 at H
    simp only [abs_mul,abs_of_nonneg hr] at H
    linarith
  · intro h l m hlm
    change |r*x l|+s*|r*x m|≤1
    simp only [abs_mul,abs_of_nonneg hr]
    have H := mul_le_mul_of_nonneg_left (upper_sorted_pair hij hik hjk hkj hji l m hlm) hr
    linarith

theorem sorted_ratio {x : V} {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |x k|≤|x j|) (hji : |x j|≤|x i|) (hp : 0< |x i|) :
    (77:ℝ)/50 ≤ ordSum x / (2*(|x i|+s*|x j|)) := by
  let b := |x j|/|x i|
  let c := |x k|/|x i|
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) hp.le
  have hcb : c ≤ b := div_le_div_of_nonneg_right hkj hp.le
  have hb1 : b ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hji)
  have hbij : |x i| *b=|x j| := by dsimp [b]; field_simp
  have hcik : |x i| *c=|x k| := by dsimp [c]; field_simp
  have he : ordSum x = |x i| * numerator b c := by
    rw [ordSum_perm x i j k hij hik hjk]
    unfold pairTerm numerator
    simp only [mul_add,mul_max_of_nonneg _ _ hp.le,mul_one]
    rw [show |x i| * (s*b) = s * |x j| by rw [← hbij]; ring,
        show |x i| * (s*c) = s * |x k| by rw [← hcik]; ring, hbij,hcik, mul_comm (|x i|) s]
  have hf : |x i|+s*|x j|=|x i| *(1+s*b) := by
    calc
      _ = |x i| + s*(|x i| *b) := by rw [hbij]
      _ = _ := by ring
  have heq : ordSum x / (2*(|x i|+s*|x j|)) = numerator b c / (2*(1+s*b)) := by
    rw [he,hf,show 2*(|x i| *(1+s*b))=|x i| *(2*(1+s*b)) by ring,
      mul_div_mul_left _ _ hp.ne']
  rw [heq]
  exact smallest_chamber_ratio hc0 hcb hb1

theorem abs_largest_pos {x : V} {i j k : Fin 3} (hij : i≠j) (hik : i≠k)
    (hjk : j≠k) (hkj : |x k|≤|x j|) (hji : |x j|≤|x i|) (hx : x≠0) : 0< |x i| := by
  by_contra! hh
  apply hx
  ext l
  rcases fin3_exhaust i j k hij hik hjk l with rfl|rfl|rfl
  · exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (hji.trans hh) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (hkj.trans (hji.trans hh)) (abs_nonneg _))

#print axioms radial_closed
#print axioms sorted_ratio
end
end OSP.Cylinder
