import BorsukSevenCompletePairs
namespace OSP.Borsuk

noncomputable def sevenMidQ : ℝ := 99999/100000

theorem seven_pair_uniform_of_dot {x y : Fin 6 → ℝ} {A H S T L W ν q : ℝ}
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hW : T^2+H^2=W)
    (hd : -(ν*S*T)≤coordinatesDot x y)
    (h : L+W-2*A*H+2*ν*S*T≤q) :
    sqDistance x y+(A-H)^2≤q := by
  rw [sqDistance_split,ex,ey]
  nlinarith only [hL,hW,hd,h]

theorem seven_below_pole_uniform {x y : Fin 6 → ℝ} {r A H L W S T ν b B : ℝ}
    (hr : 651/1000≤r) (hr2 : r^2≤3/7)
    (hA : 0≤A) (hAr : A≤r) (hH : 0≤H) (hb : 0≤b) (hb1 : b≤1171/10000)
    (hB : 0<B) (hS : 0≤S) (hT : 0≤T) (hν : 0≤ν) (hν1 : ν≤85/1000)
    (hbEq : 2*r*b=1-2*r^2) (hBEq : B^2+b^2=r^2)
    (ex : energy x=S^2) (ey : energy y=T^2)
    (hL : S^2+A^2=L) (hL1 : L≤r^2)
    (hW : T^2+H^2=W) (hW1 : W≤r^2) (hW2 : W≤1-r^2-2*r*H)
    (hd : -(ν*S*T)≤coordinatesDot x y)
    (hF : 1/50≤A → L+r^2+2*A*b+2*ν*S*B≤sevenMidQ) :
    sqDistance x y+(A-(-H))^2 ≤ sevenMidQ := by
  have hW' : T^2+(-H)^2=W := by rwa [neg_sq]
  have hS1 : S≤655/1000 := by nlinarith only [hL1,hr2,hL,sq_nonneg A,hS]
  have hT1 : T≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg H,hT]
  have hH1 : H≤655/1000 := by nlinarith only [hW1,hr2,hW,sq_nonneg T,hH]
  apply seven_pair_uniform_of_dot ex ey hL hW' hd
  by_cases ha : 1/50≤A
  · have sl := seven_Fmu_join_slope hr hb hb1 hB.le hBEq ha hS hS1 hν hν1
    have h := seven_mixed_lens_join (L:=L) hA hAr hH hb hB hS hT hν hbEq hBEq hW hW1 hW2 sl
    linarith only [h,hF ha]
  · have hheight := mul_le_mul (le_of_not_ge ha) hH1 hH (by norm_num : 0≤(1/50:ℝ))
    have hangle := mul_le_mul (mul_le_mul hν1 hS1 hS (by norm_num))
      hT1 hT (by norm_num : 0≤(85/1000:ℝ)*(655/1000))
    unfold sevenMidQ
    linarith only [hr2,hL1,hW1,hheight,hangle]

def sevenRetainedTag : SevenLabel := ⟨Sum.inl (0,true),by simp⟩

/-- Assemble a strict cover from the old cells, the retained-axis reassignment, and the cap.
    All distance statements use a common strict margin; no compactness of the cells is assumed. -/
theorem seven_mid_selector {X : Type} {dist : X → X → ℝ} {q : ℝ}
    (old : SevenLabel → X → Prop) (low high : X → Prop)
    (cover : ∀ x, high x ∨ low x ∨ ∃ l, old l x)
    (hq : q<1)
    (oo : ∀ l x y, old l x → old l y → dist x y≤q)
    (ol : ∀ x y, old sevenRetainedTag x → low y → dist x y≤q)
    (lo : ∀ x y, low x → old sevenRetainedTag y → dist x y≤q)
    (ll : ∀ x y, low x → low y → dist x y≤q)
    (hh : ∀ x y, high x → high y → dist x y≤q) :
    StrictCover dist 44 := by
  classical
  let P (x : X) (l : Option SevenLabel) : Prop :=
    match l with
    | none => high x
    | some i => old i x ∨ i=sevenRetainedTag ∧ low x
  have hP (x : X) : ∃ l, P x l := by
    rcases cover x with h|h|⟨l,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some sevenRetainedTag,Or.inr ⟨rfl,h⟩⟩
    · exact ⟨some l,Or.inl h⟩
  have h44 : Fintype.card (AcuteLabel 6)≤44 := acute_label_card_bound 6 (by decide)
  have hlt : Fintype.card SevenLabel < Fintype.card (AcuteLabel 6) :=
    Fintype.card_subtype_lt (x:=(Sum.inl (0,false) : AcuteLabel 6)) (by simp)
  have hSize : Fintype.card (Option SevenLabel) ≤ Fintype.card (Fin 44) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hSize
  let tag (x : X) := Classical.choose (hP x)
  refine ⟨44,le_rfl,f ∘ tag,q,hq,?_⟩
  intro x y eq
  have a : P x (tag x) := Classical.choose_spec (hP x)
  have b : P y (tag y) := Classical.choose_spec (hP y)
  have he : tag x=tag y := f.injective eq
  rw [← he] at b
  cases ht : tag x with
  | none => rw [ht] at a b; exact hh x y a b
  | some l =>
    rw [ht] at a b
    change old l x ∨ l=sevenRetainedTag ∧ low x at a
    change old l y ∨ l=sevenRetainedTag ∧ low y at b
    rcases a with a|⟨rfl,a⟩ <;> rcases b with b|⟨h,b⟩
    · exact oo l x y a b
    · subst l; exact ol x y a b
    · exact lo x y a b
    · exact ll x y a b

#print axioms seven_below_pole_uniform
#print axioms seven_mid_selector
end OSP.Borsuk
