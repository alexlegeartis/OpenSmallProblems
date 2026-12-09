import BorsukSevenMinusKeep
namespace OSP.Borsuk

structure SevenYData (A T g n : ℝ) : Prop where
  g0 : 0 ≤ g
  gT : g ≤ T
  gA : g ≤ A
  AT : 1 ≤ A+T
  n1 : 1 ≤ n
  norm5 : 1+5*g^2 ≤ n^2
  normA : 1+A^2+4*g^2 ≤ n^2
  test : (g ≤ 1/4 ∧ (189/1000)*(A+n)+(14/100)*g ≤ 1-T) ∨
         (1/4 ≤ g ∧ (23/100)*(A+n)+(17/100)*g ≤ 1-T)

theorem seven_moved_brackets {A T g n : ℝ} (h : SevenYData A T g n) :
    (T ≤ 767/1000 ∧ g ≤ 1/4) ∨ (T ≤ 647/1000 ∧ g ≤ 1/2) := by
  rcases h.test with ⟨hg,ht⟩|⟨hg,ht⟩
  · left
    exact ⟨by linarith only [h.AT,h.n1,h.g0,ht],hg⟩
  · right
    refine ⟨by linarith only [h.AT,h.n1,hg,ht],?_⟩
    by_contra! hbad
    have hg2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hbad.le 2
    have hn : 3/2 ≤ n := by nlinarith only [h.norm5,hg2,h.n1]
    linarith only [hbad,h.gT,h.gA,hn,ht]

theorem seven_moved_tail_quadratic {A T g n : ℝ} (h : SevenYData A T g n) :
    T^2+2*g^2 < 1 ∧ T+3*g < 2 := by
  have hT0 := h.g0.trans h.gT
  rcases h.test with ⟨hg,ht⟩|⟨hg,ht⟩
  · have hT : T ≤ 767/1000 := by linarith only [h.AT,h.n1,h.g0,ht]
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hg2 := pow_le_pow_left₀ h.g0 hg 2
    constructor
    · nlinarith only [hT2,hg2]
    · linarith only [hT,hg]
  · have hT : T ≤ 647/1000 := by linarith only [h.AT,h.n1,hg,ht]
    have hg' : g ≤ 1/2 := by
      by_contra! hbad
      have hg2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hbad.le 2
      have hn : 3/2 ≤ n := by nlinarith only [h.norm5,hg2,h.n1]
      linarith only [hbad,h.gT,h.gA,hn,ht]
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hg2 := pow_le_pow_left₀ h.g0 hg' 2
    have hn : 3*g ≤ n := by nlinarith only [h.norm5,hg2,h.g0,h.n1]
    constructor
    · nlinarith only [hT2,hg2]
    · linarith only [ht,h.gA,hn,hg']

theorem seven_moved_first_quadratic {A T g n : ℝ} (h : SevenYData A T g n)
    (ha : 117/100 ≤ A) :
    T^2+g^2 < 303/1000 ∧ 1+T+3*g < 3 ∧ 1+T+g < 2*(117/100:ℝ) := by
  have hT0 := h.g0.trans h.gT
  have hA2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (117/100:ℝ)) ha 2
  rcases h.test with ⟨hg,ht⟩|⟨hg,ht⟩
  · have hn : 153/100 ≤ n := by nlinarith only [h.normA,hA2,sq_nonneg g,h.n1]
    have hT : T ≤ 49/100 := by linarith only [ht,ha,hn,h.g0]
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hg2 := pow_le_pow_left₀ h.g0 hg 2
    refine ⟨?_,?_,?_⟩
    · nlinarith only [hT2,hg2]
    · linarith only [hT,hg]
    · linarith only [hT,hg]
  · have hg2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/4:ℝ)) hg 2
    have hn : 161/100 ≤ n := by nlinarith only [h.normA,hA2,hg2,h.n1]
    have hT : T ≤ 319/1000 := by linarith only [ht,ha,hn,hg]
    have hg' := h.gT.trans hT
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hg2' := pow_le_pow_left₀ h.g0 hg' 2
    refine ⟨?_,?_,?_⟩
    · nlinarith only [hT2,hg2']
    · linarith only [hT,hg']
    · linarith only [hT,hg']

theorem seven_moved_tail_cross_X {A T g n q : ℝ} (h : SevenYData A T g n)
    (hq : 0 ≤ q) (hqs : q^2 ≤ T^2+3*g^2) :
    -(17/200)*n ≤ (84/125)+(17/200)*A-(736/1000)*q := by
  have hT0 := h.g0.trans h.gT
  have hA0 := h.g0.trans h.gA
  have hb := seven_moved_brackets h
  rcases h.test with ⟨hg,ht⟩|⟨hg,ht⟩
  · have hT : T ≤ 767/1000 := by linarith only [h.AT,h.n1,h.g0,ht]
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    have hg2 := pow_le_pow_left₀ h.g0 hg 2
    have hQ : q ≤ 882/1000 := by nlinarith only [hqs,hq,hT2,hg2]
    linarith only [hQ,hA0,h.n1]
  · have hT : T ≤ 647/1000 := by linarith only [h.AT,h.n1,hg,ht]
    have hT2 := pow_le_pow_left₀ hT0 hT 2
    by_cases hg' : g ≤ 43/100
    · have hg2 := pow_le_pow_left₀ h.g0 hg' 2
      have hQ : q ≤ 99/100 := by nlinarith only [hqs,hq,hT2,hg2]
      linarith only [hQ,hA0,h.n1]
    · have hg'' : g ≤ 1/2 := by rcases hb with ⟨_,hh⟩|⟨_,hh⟩ <;> linarith only [hh]
      have hg2 := pow_le_pow_left₀ h.g0 hg'' 2
      have hg3 := pow_le_pow_left₀ (by norm_num : 0 ≤ (43/100:ℝ)) (le_of_not_ge hg') 2
      have hQ : q ≤ 1083/1000 := by nlinarith only [hqs,hq,hT2,hg2]
      have hn : 138/100 ≤ n := by nlinarith only [h.norm5,hg3,h.n1]
      linarith only [hQ,hn,h.gA,le_of_not_ge hg']

theorem seven_moved_tail_p_intercept {A T g n : ℝ} (h : SevenYData A T g n)
    (hA : A ≤ 117/100) : A+T+g-2 ≤ 86/1000 := by
  rcases h.test with ⟨hg,ht⟩|⟨hg,ht⟩
  · linarith only [ht,hg,hA,h.n1]
  · have hb := seven_moved_brackets h
    have hg' : g ≤ 1/2 := by rcases hb with ⟨_,hh⟩|⟨_,hh⟩ <;> linarith only [hh]
    linarith only [ht,hg',hA,h.n1]

#print axioms seven_moved_brackets
#print axioms seven_moved_tail_quadratic
#print axioms seven_moved_first_quadratic
#print axioms seven_moved_tail_cross_X
#print axioms seven_moved_tail_p_intercept
end OSP.Borsuk
