import AcuteSixTransfer
open scoped BigOperators
namespace OSP.Borsuk

theorem coordSign_mul_of_sq {m : ℕ} {e x : Fin m → ℝ} (i : Fin m) (he : (e i)^2=1)
    (hx : x i ≠ 0) :
    coordSign x i = e i * coordSign (signedFrame e x) i := by
  rcases sq_eq_one_iff.mp he with h|h
  · simp [coordSign,signedFrame,h]
  · rcases lt_or_gt_of_ne hx with hn|hp
    · have epos : 0 < e i * x i := by rw [h,neg_one_mul]; linarith only [hn]
      simp [coordSign,signedFrame,hn,not_lt.mpr hn.le,h]
    · have eneg : e i * x i < 0 := by rw [h,neg_one_mul]; linarith only [hp]
      simp [coordSign,signedFrame,not_lt.mpr hp.le,not_le.mpr hp,h]

theorem corner_transfer_parity {i : Fin 6} {e x : Fin 6 → ℝ}
    (he : ∀ k, (e k)^2=1) (hp : (∏ k,e k)=1)
    (hx : CornerValid (signedFrame e x)) (hi : signedFrame e x i < 0) :
    (∏ k,coordSign x k) = -1 := by
  let y := signedFrame e x
  change y i < 0 at hi
  have hpos (k : Fin 6) (hk : k ≠ i) : 0 < y k := by
    linarith only [hx.1 k i hk,hi]
  have hn (k : Fin 6) : x k ≠ 0 := by
    intro hz
    have hy : y k = 0 := by simp [y,signedFrame,hz]
    by_cases h:k=i
    · subst k
      linarith only [hy,hi]
    · linarith only [hy,hpos k h]
  have hcy : (∏ k,coordSign y k) = -1 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hh : (∏ k ∈ Finset.univ.erase i,coordSign y k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      exact if_neg (not_lt.mpr (hpos k (Finset.mem_erase.mp hk).1).le)
    rw [hh,one_mul]
    exact if_pos hi
  calc
    _ = ∏ k,e k*coordSign y k := Finset.prod_congr rfl (fun k _ => coordSign_mul_of_sq k (he k) (hn k))
    _ = _ := by rw [Finset.prod_mul_distrib,hp,hcy,one_mul]

theorem same_axis_positive_parity_agrees {j : Fin 6} {x y : Fin 6 → ℝ} {s : ℝ}
    (hs : s^2=1) (hx : 0 < s*x j) (hy : 0 < s*y j)
    (hp : (∏ i,coordSign x i) = ∏ i,coordSign y i) :
    ∃ i ∈ tails j, 0 ≤ x i*y i := by
  have he : coordSign x j = s ∧ coordSign y j = s := by
    rcases sq_eq_one_iff.mp hs with hs|hs
    · rw [hs,one_mul] at hx hy
      simp [hs,coordSign,not_lt.mpr hx.le,not_lt.mpr hy.le]
    · rw [hs,neg_one_mul] at hx hy
      have ax : x j < 0 := by linarith only [hx]
      have ay : y j < 0 := by linarith only [hy]
      simp [hs,coordSign,ax,ay]
  rw [← Finset.prod_erase_mul _ (coordSign x) (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ (coordSign y) (Finset.mem_univ j),he.1,he.2] at hp
  have hn : s ≠ 0 := by intro he; rw [he] at hs; norm_num at hs
  obtain ⟨i,hi,ha⟩ := signed_words_agree_on_five (tails j) (tails_card j)
    (fun k _ => coordSign_sq x k) (fun k _ => coordSign_sq y k)
    (mul_right_cancel₀ hn hp)
  have heq : |x i| * |y i| = x i*y i := by
    rw [← coordSign_abs x i, ← coordSign_abs y i, ← ha]
    calc
      _ = (coordSign x i)^2*(x i*y i) := by ring
      _ = _ := by rw [coordSign_sq,one_mul]
  exact ⟨i,hi,heq ▸ mul_nonneg (abs_nonneg _) (abs_nonneg _)⟩

#print axioms corner_transfer_parity
#print axioms same_axis_positive_parity_agrees
end OSP.Borsuk
