import Green25Symmetry

namespace OSP.Green25

theorem levelFactor (m k : ℕ) (hk : k+1 ≤ m) :
    2^(m-(k+1)) * (2^k*2) = (2:ℕ)^m := by
  rw [← Nat.pow_succ, ← Nat.pow_add]
  congr 1
  omega

def levelSplit (m k : ℕ) (hk : k+1 ≤ m) :
    Fin (2^(m-(k+1))) × Fin (2^k*2) ≃ Fin (2^m) :=
  finProdFinEquiv.trans (finCongr (levelFactor m k hk))

theorem levelSplit_mod (m k : ℕ) (hk : k+1 ≤ m)
    (p : Fin (2^(m-(k+1))) × Fin (2^k*2)) :
    (levelSplit m k hk p : ℕ) % (2^k*2) = (p.2 : ℕ) := by
  change ((p.2 : ℕ) + (2^k*2)*(p.1 : ℕ)) % (2^k*2) = (p.2 : ℕ)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

def flipLevel (m k : ℕ) (hk : k+1 ≤ m) : Fin (2^m) ≃ Fin (2^m) :=
  (levelSplit m k hk).symm.trans
    (((Equiv.refl _).prodCongr (halfEquiv (2^k))).trans (levelSplit m k hk))

noncomputable def fullCentered (m k : ℕ) (a : Fin (2^m)) : ℝ :=
  |normalizedRemainder (a : ℕ) k| - 1/4

theorem fullCentered_levelSplit (m k : ℕ) (hk : k+1 ≤ m)
    (p : Fin (2^(m-(k+1))) × Fin (2^k*2)) :
    fullCentered m k (levelSplit m k hk p) = lowCentered (2^k) p.2 := by
  unfold fullCentered normalizedRemainder centeredRemainder lowCentered
  rw [levelSplit_mod,abs_div, Nat.cast_mul, Nat.cast_ofNat, abs_of_nonneg (by positivity : 0≤((2^k:ℕ):ℝ)*2)]
  congr 2
  ring

theorem fullCentered_neg (m k : ℕ) (hk : k+1 ≤ m) (w : Fin (2^m)) :
    fullCentered m k (flipLevel m k hk w) = -fullCentered m k w := by
  let x := (levelSplit m k hk).symm w
  have hx : (levelSplit m k hk) x = w := (levelSplit m k hk).apply_symm_apply _
  change fullCentered m k (levelSplit m k hk (x.1, halfEquiv (2^k) x.2)) = _
  rw [fullCentered_levelSplit, lowCentered_neg _ (Nat.two_pow_pos k), ← hx, fullCentered_levelSplit]

theorem fullCentered_bound (m k : ℕ) (hk : k+1 ≤ m) (w : Fin (2^m)) :
    |fullCentered m k w| ≤ 1/4 := by
  obtain ⟨x,rfl⟩ := (levelSplit m k hk).surjective w
  rw [fullCentered_levelSplit]
  exact lowCentered_bound _ (Nat.two_pow_pos k) _

#print axioms fullCentered_neg
#print axioms fullCentered_bound

open scoped BigOperators

theorem fullCentered_upper_tail (m k d : ℕ) (hk : k+1 ≤ m) (hd : 0 < d)
    (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun f : Fin d → Fin (2^m) =>
      (d:ℝ)/4 + Real.sqrt (d*u) ≤ ∑ i, |normalizedRemainder (f i : ℕ) k|)).card : ℝ) ≤
      ((2:ℝ)^m)^d * Real.exp (-8*u) := by
  have hx := symmetric_cube_hoeffding (flipLevel m k hk) (fullCentered m k)
    (fullCentered_neg m k hk) (fullCentered_bound m k hk) d hd
    (Real.sqrt (d*u)) (Real.sqrt_nonneg _)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he : -8 * Real.sqrt (↑d*u)^2 / (d:ℝ) = -8*u := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  simp only [Fintype.card_fin, Nat.cast_pow,Nat.cast_ofNat,he] at hx
  have hset : (Finset.univ.filter (fun f : Fin d → Fin (2^m) =>
      (d:ℝ)/4 + Real.sqrt (d*u) ≤ ∑ i, |normalizedRemainder (f i : ℕ) k|)) =
      Finset.univ.filter (fun f : Fin d → Fin (2^m) => Real.sqrt (d*u) ≤ ∑ i, fullCentered m k (f i)) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,fullCentered,Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    constructor <;> intro h <;> linarith only [h]
  rw [hset]
  exact hx

theorem fullCentered_lower_tail (m k d : ℕ) (hk : k+1 ≤ m) (hd : 0 < d)
    (u : ℝ) (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun f : Fin d → Fin (2^m) =>
      (∑ i, |normalizedRemainder (f i : ℕ) k|) ≤ (d:ℝ)/4 - Real.sqrt (d*u))).card : ℝ) ≤
      ((2:ℝ)^m)^d * Real.exp (-8*u) := by
  have hx := symmetric_cube_hoeffding (flipLevel m k hk) (fun w => -fullCentered m k w)
    (fun w => by rw [fullCentered_neg m k hk]) (by simpa only [abs_neg] using fullCentered_bound m k hk)
    d hd (Real.sqrt (d*u)) (Real.sqrt_nonneg _)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he : -8 * Real.sqrt (↑d*u)^2 / (d:ℝ) = -8*u := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  simp only [Fintype.card_fin, Nat.cast_pow,Nat.cast_ofNat,he] at hx
  have hset : (Finset.univ.filter (fun f : Fin d → Fin (2^m) =>
      (∑ i, |normalizedRemainder (f i : ℕ) k|) ≤ (d:ℝ)/4 - Real.sqrt (d*u))) =
      Finset.univ.filter (fun f : Fin d → Fin (2^m) => Real.sqrt (d*u) ≤ ∑ i, -fullCentered m k (f i)) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,fullCentered,Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    constructor <;> intro h <;> linarith only [h]
  rw [hset]
  exact hx

#print axioms fullCentered_upper_tail
#print axioms fullCentered_lower_tail
end OSP.Green25
