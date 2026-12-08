import DecagonNormalize

open Set
namespace OSP.Decagon

theorem sqEncStrict (a b c d : P) (h : dsq a b < dsq c d) : lenP a b < lenP c d :=
  Real.sqrt_lt_sqrt (dsqNonneg _ _) h

theorem actualCapStrict (p : Fin 10 → P) (hp : cyclicConvex p)
    (a b u x v : Fin 10) (R : ℝ)
    (ha : q (p a)=R) (hb : q (p b)=R) (hx : q (p x) ≤ R)
    (hc : 0 ≤ turn (p a) (p b) 0)
    (hu : capGap a u < capGap a x) (hv : capGap a x < capGap a v)
    (hvb : capGap a v ≤ capGap a b) :
    lenP (p u) (p x) < lenP (p u) (p v) ∧ lenP (p v) (p x) < lenP (p u) (p v) := by
  obtain ⟨hl,hr⟩ := capGeometry p hp a b u x v R ha hb hx hc hu hv hvb
  exact ⟨sqEncStrict _ _ _ _ hl,sqEncStrict _ _ _ _ hr⟩

theorem normalizedSides (p : Fin 10 → P) (hp : cyclicConvex p) (c : Fin 10) (hcy : ccw 0 4 c)
    (hull : (0:P) ∈ convexHull ℝ ({p 0,p 4,p c}:Set P)) :
    0 ≤ turn (p 0) (p 4) 0 ∧ 0 ≤ turn (p 4) (p c) 0 ∧ 0 ≤ turn (p c) (p 0) 0 := by
  refine ⟨supportHullSide (p 0) (p 4) (p c) 0 (hp.2 _ _ _ hcy).le hull, ?_, ?_⟩
  · apply supportHullSide (p 4) (p c) (p 0) 0 (hp.2 _ _ _ (ccwCycle hcy)).le
    have E : ({p 4,p c,p 0}:Set P) = {p 0,p 4,p c} := by
      ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    rwa [E]
  · apply supportHullSide (p c) (p 0) (p 4) 0 (hp.2 _ _ _ (ccwCycle (ccwCycle hcy))).le
    have E : ({p c,p 0,p 4}:Set P) = {p 0,p 4,p c} := by
      ext x; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    rwa [E]

def SmallPins (p : Fin 10 → P) : Prop :=
  ∀ pin a b c d e : Fin 10, a≠pin → b≠pin → c≠pin → d≠pin → e≠pin →
    lenP (p pin) (p a) = lenP (p pin) (p b) ∨
    lenP (p pin) (p a) = lenP (p pin) (p c) ∨
    lenP (p pin) (p a) = lenP (p pin) (p d) ∨
    lenP (p pin) (p a) = lenP (p pin) (p e) ∨
    lenP (p pin) (p b) = lenP (p pin) (p c) ∨
    lenP (p pin) (p b) = lenP (p pin) (p d) ∨
    lenP (p pin) (p b) = lenP (p pin) (p e) ∨
    lenP (p pin) (p c) = lenP (p pin) (p d) ∨
    lenP (p pin) (p c) = lenP (p pin) (p e) ∨
    lenP (p pin) (p d) = lenP (p pin) (p e)

theorem sqSmallToActual (p : Fin 10 → P) (hs : SmallSquaredPins p) : SmallPins p := by
  intro pin a b c d e ha hb hc hd he
  have E := hs pin a b c d e ha hb hc hd he
  unfold lenP
  rcases E with H | H | H | H | H | H | H | H | H | H <;> simp [H]

theorem pinReference {p : Fin 10 → P} (hs : SmallPins p)
    (pin x a b c d : Fin 10) (hx : x≠pin) (ha : a≠pin) (hb : b≠pin) (hc : c≠pin) (hd : d≠pin)
    (h₁ : lenP (p pin) (p a) < lenP (p pin) (p b))
    (h₂ : lenP (p pin) (p b) < lenP (p pin) (p c))
    (h₃ : lenP (p pin) (p c) < lenP (p pin) (p d)) :
    lenP (p pin) (p x) = lenP (p pin) (p a) ∨ lenP (p pin) (p x) = lenP (p pin) (p b) ∨
    lenP (p pin) (p x) = lenP (p pin) (p c) ∨ lenP (p pin) (p x) = lenP (p pin) (p d) := by
  have h := hs pin x a b c d hx ha hb hc hd
  rcases h with H | H | H | H | H | H | H | H | H | H <;> (first | tauto | linarith)

theorem distCoord (a b : Plane) : dist a b = lenP (coords a) (coords b) := by
  have e : dist a b ^ 2 = lenP (coords a) (coords b) ^ 2 := by
    rw [lenPSq,dist_eq_norm,normCoordinates]
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp e
  rwa [abs_of_nonneg (dist_nonneg (x := a) (y := b)),abs_of_nonneg (lenPNonneg _ _)] at h

#print axioms normalizedSides
#print axioms actualCapStrict
end OSP.Decagon
