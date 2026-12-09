import BorsukSevenXMove
namespace OSP.Borsuk

def XCoreScalar (a e u v : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ e ∧ 0 ≤ u ∧ u ≤ 84/125 ∧ e ≤ v ∧ a^2+u^2+3*e^2+v^2=1

theorem xcore_J_box {a e u v a0 a1 e0 e1 U L J : ℝ}
    (h : XCoreScalar a e u v) (ha0 : a0 ≤ a) (ha1 : a ≤ a1)
    (he0 : e0 ≤ e) (he1 : e ≤ e1)
    (ha0n : 0 ≤ a0) (he0n : 0 ≤ e0) (hUn : 0 ≤ U) (hLn : 0 ≤ L)
    (hU : 84/125 ≤ U ∨ 1-a0^2-4*e0^2 ≤ U^2)
    (hL : L=0 ∨ L^2 ≤ 1-a1^2-3*e1^2-U^2)
    (hJ : J ≤ e0-U ∨ J ≤ L-U) :
    J ≤ v-u := by
  obtain ⟨ha,he,hu,huhu,hV,hE⟩ := h
  have hv : 0 ≤ v := he.trans hV
  have hU' : u ≤ U := by
    rcases hU with h|h
    · exact huhu.trans h
    · have ha0' := pow_le_pow_left₀ ha0n ha0 2
      have he0' := pow_le_pow_left₀ he0n he0 2
      have hev := pow_le_pow_left₀ he hV 2
      nlinarith only [h,ha0',he0',hev,hE,hu,hUn]
  have hL' : L ≤ v := by
    rcases hL with rfl|h
    · exact hv
    · have ha1' := pow_le_pow_left₀ ha ha1 2
      have he1' := pow_le_pow_left₀ he he1 2
      have hu' := pow_le_pow_left₀ hu hU' 2
      nlinarith only [h,ha1',he1',hu',hE,hv,hLn]
  rcases hJ with h|h
  · linarith only [h,he0,hV,hU']
  · linarith only [h,hL',hU']

theorem core_affine_pair_box {a b e f u v r s a0 b0 e0 e1 f0 f1 j k : ℝ}
    (ha00 : 0 ≤ a0) (hb00 : 0 ≤ b0)
    (hen : 0 ≤ e) (hfn : 0 ≤ f)
    (ha0 : a0 ≤ a) (hb0 : b0 ≤ b)
    (he0 : e0 ≤ e) (he1 : e ≤ e1) (hf0 : f0 ≤ f) (hf1 : f ≤ f1)
    (hj : j ≤ v-u) (hk : k ≤ s-r)
    (H00 : -(17/200:ℝ) ≤ a0*b0+e0*f0+f0*j+e0*k)
    (H10 : -(17/200:ℝ) ≤ a0*b0+e1*f0+f0*j+e1*k)
    (H01 : -(17/200:ℝ) ≤ a0*b0+e0*f1+f1*j+e0*k)
    (H11 : -(17/200:ℝ) ≤ a0*b0+e1*f1+f1*j+e1*k) :
    -(17/200:ℝ) ≤ a*b+e*f+f*(v-u)+e*(s-r) := by
  let P (x y : ℝ) := a0*b0+x*y+y*j+x*k
  have ht (z : ℝ) : -P e z ≤ max (-P e0 z) (-P e1 z) := by
    let A := -z-k
    let B := -a0*b0-z*j
    have he (t : ℝ) : -P t z=A*t+B := by dsimp [P,A,B]; ring
    rw [he e,he e0,he e1]
    exact affine_on_interval he0 he1
  have hu (z : ℝ) : -P z f ≤ max (-P z f0) (-P z f1) := by
    let A := -z-j
    let B := -a0*b0-z*k
    have he (t : ℝ) : -P z t=A*t+B := by dsimp [P,A,B]; ring
    rw [he f,he f0,he f1]
    exact affine_on_interval hf0 hf1
  have hl : -P e f ≤ 17/200 := (ht f).trans (max_le
    ((hu e0).trans (max_le (by dsimp [P]; linarith only [H00]) (by dsimp [P]; linarith only [H01])))
    ((hu e1).trans (max_le (by dsimp [P]; linarith only [H10]) (by dsimp [P]; linarith only [H11]))))
  have hab := mul_le_mul ha0 hb0 hb00 (ha00.trans ha0)
  have hj' := mul_le_mul_of_nonneg_left hj hfn
  have hk' := mul_le_mul_of_nonneg_left hk hen
  dsimp [P] at hl
  linarith only [hab,hj',hk',hl]

end OSP.Borsuk
