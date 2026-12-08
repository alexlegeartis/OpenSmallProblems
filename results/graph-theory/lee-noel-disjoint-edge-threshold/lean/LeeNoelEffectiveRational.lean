import LeeNoelEffectiveUpper
namespace OSP.LeeNoel
open Set

theorem rat_rate_repr (r : ℚ) (hr : 0 ≤ r) :
    (r:ℝ) = (r.num.natAbs:ℝ)/(r.den:ℝ) := by
  have h := Rat.num_nonneg.mpr hr
  have he : (r.num.natAbs:ℤ)=r.num := Int.natAbs_of_nonneg h
  have hc : (r.num.natAbs:ℝ) = (r.num:ℝ) := by rw [← Int.cast_natCast,he]
  rw [hc]
  exact_mod_cast r.num_div_den.symm

def powVal (a b r : ℚ) : ℚ := a^r.den*b^r.num.natAbs

theorem rational_threshold_iff (a b r : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (1 < (a:ℝ)*(b:ℝ)^(r:ℝ) ↔ 1 < powVal a b r) ∧
    ((a:ℝ)*(b:ℝ)^(r:ℝ) < 1 ↔ powVal a b r < 1) := by
  have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hα : 0 ≤ (a:ℝ)*(b:ℝ)^(r:ℝ) := mul_nonneg ha' (Real.rpow_nonneg hb' _)
  have hP : ((a:ℝ)*(b:ℝ)^(r:ℝ))^r.den = (powVal a b r:ℝ) := by
    have hbp : ((b:ℝ)^(r:ℝ))^r.den = (b:ℝ)^r.num.natAbs := by
      rw [← Real.rpow_natCast _ r.den,← Real.rpow_mul hb',rat_rate_repr r hr,
        div_mul_cancel₀ _ hq.ne',Real.rpow_natCast]
    rw [mul_pow,hbp]
    unfold powVal
    push_cast
    rfl
  have ht1 := Real.rpow_lt_rpow_iff (show (0:ℝ)≤1 by norm_num) hα hq
  have ht2 := Real.rpow_lt_rpow_iff hα (show (0:ℝ)≤1 by norm_num) hq
  rw [Real.one_rpow,Real.rpow_natCast _ r.den,hP] at ht1 ht2
  exact ⟨ht1.symm.trans (by exact_mod_cast (Iff.rfl : (1:ℚ) < powVal a b r ↔ _)),
    ht2.symm.trans (by exact_mod_cast (Iff.rfl : powVal a b r < (1:ℚ) ↔ _))⟩

def ratProfile (m : ℕ) (G : FiniteProfileGraph (m+1)) : ℚ × ℚ × ℚ :=
  (2*(rationalMoments m G).1-1,8*(rationalMoments m G).2.1,8*(rationalMoments m G).2.2)

theorem ratProfile_exact (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    ((ratProfile m G).1:ℝ) = (profile (ofFinite m G)).x ∧
    ((ratProfile m G).2.1:ℝ) = A (profile (ofFinite m G)) ∧
    ((ratProfile m G).2.2:ℝ) = B (profile (ofFinite m G)) := by
  obtain ⟨ha,hb,hc⟩ := rationalMoments_exact m G
  simp [ratProfile,profile,A,B,ha,hb,hc]

def matrixGraph {n : ℕ} (M : Fin n → Fin n → Bool) : FiniteProfileGraph n where
  adj i j := if i=j then false else if i<j then M i j else M j i
  symmetry i j := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,h.ne',not_lt.mpr h.le]
    · rfl
    · simp [h,h.ne,h.ne',not_lt.mpr h.le]
  diagonal i := by simp

theorem matrixGraph_complete {n : ℕ} (G : FiniteProfileGraph n) : matrixGraph G.adj = G := by
  have hh : (matrixGraph G.adj).adj = G.adj := by
    funext i j
    rcases eq_or_ne i j with rfl|h
    · simp [matrixGraph,G.diagonal]
    · by_cases h' : i<j
      · simp [matrixGraph,h,h']
      · simp [matrixGraph,h,h',G.symmetry j i]
  generalize matrixGraph G.adj = H at hh ⊢
  cases H
  cases G
  cases hh
  rfl

def ratδ (s : ℕ) : ℚ := 1/(s+20:ℕ)
def ratRate (p : ℚ) (s j : ℕ) : ℚ := p*(j:ℕ)/(s+1:ℕ)

theorem cast_ratδ (s : ℕ) : (ratδ s:ℝ) = meshError s := by unfold ratδ meshError; push_cast; rfl
theorem cast_ratRate (p : ℚ) (s j : ℕ) : (ratRate p s j:ℝ) = ratePoint (p:ℝ) s j := by
  unfold ratRate ratePoint
  push_cast
  rfl

def ratCollar (s : ℕ) (z : ℚ × ℚ × ℚ) : Prop :=
  1/10-ratδ s ≤ z.1 ∧ z.1 ≤ 1/3+ratδ s

def ratRejected (p : ℚ) (s j : ℕ) (z : ℚ × ℚ × ℚ) : Prop :=
  1 < powVal (max 0 (z.2.1-ratδ s)) (1+(z.1-ratδ s)) (ratRate p s j) ∨
  1 < powVal (max 0 (z.2.2-ratδ s)) (1-(z.1+ratδ s)) (ratRate p s (j+1))

def rationalLower (p : ℚ) (s : ℕ) : Prop :=
  ∀ (M : Fin (sampleSize s+1) → Fin (sampleSize s+1) → Bool) (j : Fin (s+1)),
    ratCollar s (ratProfile (sampleSize s) (matrixGraph M)) →
    ratRejected p s j (ratProfile (sampleSize s) (matrixGraph M))

def rationalUpper (q : ℚ) (m : ℕ) (G : FiniteProfileGraph (m+1)) : Prop :=
  let z := ratProfile m G
  0 ≤ q ∧ q ≤ 197/100 ∧ 1/10 ≤ z.1 ∧ z.1 ≤ 1/3 ∧
  powVal z.2.1 (1+z.1) q < 1 ∧ powVal z.2.2 (1-z.1) q < 1


theorem collar_exact (s : ℕ) (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    ratCollar s (ratProfile m G) ↔ (profile (ofFinite m G)).x ∈ Icc (1/10-meshError s) (1/3+meshError s) := by
  have hx := (ratProfile_exact m G).1
  unfold ratCollar
  change _ ↔ (_ ≤ _ ∧ _ ≤ _)
  rw [← Rat.cast_le (K := ℝ) (p := 1/10-ratδ s),← Rat.cast_le (K := ℝ) (q := 1/3+ratδ s),
    Rat.cast_sub,Rat.cast_add,cast_ratδ,hx]
  norm_num

theorem reject_exact (p : ℚ) (hp : 0 ≤ p) (s j m : ℕ) (G : FiniteProfileGraph (m+1))
    (hc : ratCollar s (ratProfile m G)) :
    ratRejected p s j (ratProfile m G) ↔
    rejected (meshError s) (ratePoint (p:ℝ) s j) (ratePoint (p:ℝ) s (j+1)) (ofFinite m G) := by
  let z := ratProfile m G
  have hd : ratδ s ≤ 1/20 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_ratδ]
    norm_num
    exact (meshError_bounds s).2
  change 1/10-ratδ s ≤ z.1 ∧ z.1 ≤ 1/3+ratδ s at hc
  have ha : 0 ≤ 1+(z.1-ratδ s) := by linarith [hc.1]
  have hb : 0 ≤ 1-(z.1+ratδ s) := by linarith [hc.2]
  have hr (u : ℕ) : 0 ≤ ratRate p s u := div_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have a := (rational_threshold_iff (max 0 (z.2.1-ratδ s)) (1+(z.1-ratδ s)) _ (le_max_left _ _) ha (hr j)).1.symm
  have b := (rational_threshold_iff (max 0 (z.2.2-ratδ s)) (1-(z.1+ratδ s)) _ (le_max_left _ _) hb (hr (j+1))).1.symm
  obtain ⟨hx,hA,hB⟩ := ratProfile_exact m G
  change (z.1:ℝ) = _ at hx
  change (z.2.1:ℝ) = _ at hA
  change (z.2.2:ℝ) = _ at hB
  push_cast at a b
  rw [cast_ratδ,cast_ratRate,hx,hA] at a
  rw [cast_ratδ,cast_ratRate,hx,hB] at b
  exact or_congr a b

theorem rational_lower_iff (p : ℚ) (hp : 0 ≤ p) (s : ℕ) :
    rationalLower p s ↔ lowerCertificate (p:ℝ) (meshError s) (sampleSize s) s := by
  constructor
  · intro h G j hj
    have hc := (collar_exact s _ G).2 hj
    have hraw := h G.adj j
    rw [matrixGraph_complete G] at hraw
    exact (reject_exact p hp s j _ G hc).1 (hraw hc)
  · intro h M j hj
    exact (reject_exact p hp s j _ (matrixGraph M) hj).2 (h _ j ((collar_exact s _ _).1 hj))

theorem rational_upper_iff (q : ℚ) (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    rationalUpper q m G ↔ upperCertificate (q:ℝ) m G := by
  let z := ratProfile m G
  obtain ⟨hx,hA,hB⟩ := ratProfile_exact m G
  have hA0 : 0 ≤ z.2.1 := by
    rw [← Rat.cast_nonneg (K := ℝ),hA]
    exact mul_nonneg (by norm_num) (triangle_bounds _).1
  have hB0 : 0 ≤ z.2.2 := by
    rw [← Rat.cast_nonneg (K := ℝ),hB]
    exact mul_nonneg (by norm_num) (triangle_bounds _).1
  have hb (hx0 : 1/10 ≤ z.1) (hx1 : z.1 ≤ 1/3) (hq : 0 ≤ q) :
    (powVal z.2.1 (1+z.1) q < 1 ∧ powVal z.2.2 (1-z.1) q < 1) ↔
      strict (profile (ofFinite m G)).x (A (profile (ofFinite m G))) (B (profile (ofFinite m G))) (q:ℝ) := by
    have a := (rational_threshold_iff z.2.1 (1+z.1) q hA0 (by linarith) hq).2.symm
    have b := (rational_threshold_iff z.2.2 (1-z.1) q hB0 (by linarith) hq).2.symm
    push_cast at a b
    rw [hx,hA] at a
    rw [hx,hB] at b
    exact and_congr a b
  have hqcast : (q:ℝ) ≤ R ↔ q ≤ 197/100 := by
    rw [← Rat.cast_le (K := ℝ) (q := (197/100:ℚ))]
    norm_num [R]
  have hxcast : (profile (ofFinite m G)).x ∈ Icc (1/10:ℝ) (1/3) ↔ 1/10 ≤ z.1 ∧ z.1 ≤ 1/3 := by
    change _ ∧ _ ↔ _
    rw [← Rat.cast_le (K := ℝ) (p := (1/10:ℚ)), ← Rat.cast_le (K := ℝ) (q := (1/3:ℚ)),hx]
    norm_num
  constructor
  · rintro ⟨hq0,hq1,hx0,hx1,hr,hb0⟩
    exact ⟨⟨by exact_mod_cast hq0,hqcast.2 hq1⟩,hxcast.2 ⟨hx0,hx1⟩,(hb hx0 hx1 hq0).1 ⟨hr,hb0⟩⟩
  · rintro ⟨⟨hq0,hq1⟩,hxx,hstr⟩
    have hq0' : 0 ≤ q := by exact_mod_cast hq0
    have hxx' := hxcast.1 hxx
    exact ⟨hq0',hqcast.1 hq1,hxx'.1,hxx'.2,(hb hxx'.1 hxx'.2 hq0').2 hstr⟩

#print axioms rational_lower_iff
#print axioms rational_upper_iff


def decideLower (p : ℚ) (s : ℕ) : Bool :=
  letI (M : Fin (sampleSize s+1) → Fin (sampleSize s+1) → Bool) (j : Fin (s+1)) :
      Decidable (ratCollar s (ratProfile (sampleSize s) (matrixGraph M)) →
        ratRejected p s j (ratProfile (sampleSize s) (matrixGraph M))) := by
    unfold ratCollar ratRejected
    infer_instance
  @decide (rationalLower p s) (by unfold rationalLower; infer_instance)

def decideUpper (q : ℚ) (m : ℕ) (G : FiniteProfileGraph (m+1)) : Bool :=
  @decide (rationalUpper q m G) (by unfold rationalUpper; dsimp only; infer_instance)

theorem decideLower_exact (p : ℚ) (s : ℕ) :
    decideLower p s = true ↔ rationalLower p s := by unfold decideLower; simp

theorem decideUpper_exact (q : ℚ) (m : ℕ) (G : FiniteProfileGraph (m+1)) :
    decideUpper q m G = true ↔ rationalUpper q m G := by unfold decideUpper; simp

theorem lee_noel_effective_finite_graph_certificates
    (U : ℕ → ℕ → Prop) (common : RawCommonnessInput U) (hc : ProfileCompactInput)
    (raz : RazborovInput) (mom : SampleMomentsInput) :
    ∃ ρ : ℝ, feasible ρ ∧ (∀ r, feasible r → ρ ≤ r) ∧
    (∀ η > (0:ℝ), ∃ (p q : ℚ) (s t : ℕ) (G : FiniteProfileGraph (sampleSize t+1)),
      0 ≤ p ∧ (q:ℝ)-(p:ℝ) < η ∧
      decideLower p s = true ∧ decideUpper q (sampleSize t) G = true) ∧
    (∀ (p q : ℚ) (s m : ℕ) (G : FiniteProfileGraph (m+1)),
      0 ≤ p → decideLower p s = true → decideUpper q m G = true → (p:ℝ) < ρ ∧ ρ < (q:ℝ)) := by
  obtain ⟨ρ,_,hh,hρ,hmin,htight,_⟩ := lee_noel_disjoint_edge_threshold U common hc raz
  have hR : ρ < R := hh.trans (by norm_num [R,upperRate])
  refine ⟨ρ,hρ,hmin,?_,?_⟩
  · intro η hη
    obtain ⟨p,q,s,t,G,hp,_,_,hgap,hL,hU⟩ := effective_brackets mom hc raz hρ hmin hR η hη
    exact ⟨p,q,s,t,G,hp,hgap,(decideLower_exact _ _).2 ((rational_lower_iff p hp s).2 hL),
      (decideUpper_exact _ _ _).2 ((rational_upper_iff q _ _).2 hU)⟩
  · intro p q s m G hp hL hU
    have hlo := certified_lower mom (show (0:ℝ)≤p by exact_mod_cast hp)
      ((rational_lower_iff p hp s).1 ((decideLower_exact _ _).1 hL))
    have hUp := (rational_upper_iff q m G).1 ((decideUpper_exact _ _ _).1 hU)
    constructor
    · apply lt_of_not_ge
      intro h
      exact hlo ρ ⟨hρ.1.1,h⟩ hρ
    · apply lt_of_le_of_ne (hmin _ (upperCertificate_feasible hUp))
      intro heq
      obtain ⟨_,hx,hs⟩ := hUp
      rw [← heq] at hs
      exact hs.1.ne (htight _ hx ⟨hs.1.le,hs.2.le⟩).1

#print axioms lee_noel_effective_finite_graph_certificates

end OSP.LeeNoel
