import BorsukSevenAngularCells
namespace OSP.Borsuk

def SevenAxisCell (j : Fin 6) (b : Bool) (x : Fin 6 → ℝ) : Prop :=
  x∈sixAxisSet j b ∨ SevenXAxisReal j b x ∨
    if j=0 then SevenFirstY x else SevenTailY j b x

def SevenMinusCell (e : EvenWord 6) (x : Fin 6 → ℝ) : Prop :=
  (RetainedCorner (plusFrameSix e x) ∧ ∃ t : ℝ, 0<t ∧
    SevenMinusKeep (fun k => t*plusFrameSix e x k)) ∨ SevenXCore (plusFrameSix e x)

abbrev SevenLabel := {l : AcuteLabel 6 // l ≠ Sum.inl (0,false)}

def sevenLabelCell (l : AcuteLabel 6) (x : Fin 6 → ℝ) : Prop :=
  match l with
  | Sum.inl (j,b) => SevenAxisCell j b x
  | Sum.inr e => if e.1 0=false then SevenPlusCell e x else SevenMinusCell e x

theorem seven_core_normalized_minus {x y : Fin 6 → ℝ} {t : ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : SevenXCore x)
    (ht : 0<t) (hy : SevenMinusKeep (fun k => t*y k)) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  have h := seven_keep_minus_with_core ex hx hy
  rw [seven_scale_sqrt ht,ey,Real.sqrt_one,mul_one] at h
  have h' := dot_scaling_six (a:=1) (b:=t) x y
  simp only [one_mul] at h'
  rw [h'] at h
  apply le_of_mul_le_mul_left (a:=t) _ ht
  linarith only [h]

theorem seven_minus_cell_pair {x y : Fin 6 → ℝ} {e : EvenWord 6}
    (ex : energy x=1) (ey : energy y=1)
    (hx : SevenMinusCell e x) (hy : SevenMinusCell e y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  let E (i : Fin 6) := wordSign (e.1 i)
  have hE (i : Fin 6) : (E i)^2=1 := wordSign_sq _
  have hxE : energy (plusFrameSix e x)=1 := (seven_signed_energy hE).trans ex
  have hyE : energy (plusFrameSix e y)=1 := (seven_signed_energy hE).trans ey
  have hr : -(17/200:ℝ) ≤ coordinatesDot (plusFrameSix e x) (plusFrameSix e y) := by
    rcases hx with ⟨hx,⟨t,ht,h⟩⟩|hx <;> rcases hy with ⟨hy,⟨u,hu,h'⟩⟩|hy
    · have hd := retained_corner_acute hx hy
      linarith only [hd]
    · rw [dot_comm_six_tool]
      exact seven_core_normalized_minus hyE hxE hy ht h
    · exact seven_core_normalized_minus hxE hyE hx hu h'
    · exact seven_core_core_unit hxE hyE hx hy
  change -(17/200:ℝ) ≤ coordinatesDot (signedFrame E x) (signedFrame E y) at hr
  rw [signedFrame_dot hE] at hr
  exact hr

theorem seven_axis_cell_pair {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (hne : (j,b)≠(0,false))
    (ex : energy x=1) (ey : energy y=1)
    (hx : SevenAxisCell j b x) (hy : SevenAxisCell j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  by_cases hj:j=0
  · subst j
    have hb : b=true := by
      cases b
      · exact (hne rfl).elim
      · rfl
    subst b
    have hn (z : Fin 6 → ℝ) (h : SevenAxisCell 0 true z) :
        z∈sixAxisSet 0 true ∨ SevenFirstY z := by
      rcases h with h|h|h
      · exact Or.inl h
      · exact (h.1.1 rfl).elim
      · exact Or.inr (by simpa using h)
    rcases hn x hx with hx|hx <;> rcases hn y hy with hy|hy
    · have h := six_label_acute (Sum.inl (0,true)) hx hy; linarith only [h]
    · exact seven_old_Y_first hx hy
    · rw [dot_comm_six_tool]; exact seven_old_Y_first hy hx
    · exact seven_first_Y_Y hx hy
  · have hS (z : Fin 6 → ℝ) (h : SevenAxisCell j b z) :
        z∈sixAxisSet j b ∨ SevenXAxisReal j b z ∨ SevenTailY j b z := by
      simpa only [SevenAxisCell,if_neg hj] using h
    rcases hS x hx with hx|hx|hx <;> rcases hS y hy with hy|hy|hy
    · have h := six_label_acute (Sum.inl (j,b)) hx hy; linarith only [h]
    · exact seven_old_X ex ey hx hy
    · exact seven_old_Y_tail ex ey hx hy
    · rw [dot_comm_six_tool]; exact seven_old_X ey ex hy hx
    · exact seven_xaxis_pair ex ey hx.1 hy.1
    · exact seven_X_Y_tail ex ey hx.1 hy
    · rw [dot_comm_six_tool]; exact seven_old_Y_tail ey ex hy hx
    · rw [dot_comm_six_tool]; exact seven_X_Y_tail ey ex hy.1 hx
    · exact seven_tail_Y_Y ex ey hx hy

theorem seven_label_cell_pair {x y : Fin 6 → ℝ} (l : SevenLabel)
    (ex : energy x=1) (ey : energy y=1)
    (hx : sevenLabelCell l.1 x) (hy : sevenLabelCell l.1 y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨l,hl⟩ := l
  cases l with
  | inl a =>
    obtain ⟨j,b⟩ := a
    exact seven_axis_cell_pair (fun h => hl (congrArg Sum.inl h)) ex ey hx hy
  | inr e =>
    by_cases hh:e.1 0=false
    · exact seven_plus_cell_angular ex ey (by simpa [sevenLabelCell,hh] using hx) (by simpa [sevenLabelCell,hh] using hy)
    · exact seven_minus_cell_pair ex ey (by simpa [sevenLabelCell,hh] using hx) (by simpa [sevenLabelCell,hh] using hy)

theorem seven_label_cover {x : Fin 6 → ℝ} (ex : energy x=1) :
    ∃ l : SevenLabel, sevenLabelCell l.1 x := by
  obtain ⟨l,hl⟩ := six_cover x
  cases l with
  | inl a =>
    obtain ⟨j,b⟩ := a
    by_cases h : (j,b)=(0,false)
    · have hj := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      simp only at hj hb
      subst j; subst b
      obtain ⟨e,h0,hm⟩ := seven_deleted_axis_is_reassigned hl
      exact ⟨⟨Sum.inr e,by simp⟩,by simp [sevenLabelCell,h0,hm]⟩
    · exact ⟨⟨Sum.inl (j,b),fun a => h (Sum.inl.inj a)⟩,Or.inl hl⟩
  | inr e =>
    change RetainedCorner (plusFrameSix e x) at hl
    by_cases he:e.1 0=false
    · by_cases h0 : -(17/200:ℝ)≤plusFrameSix e x 0
      · exact ⟨⟨Sum.inr e,by simp⟩,by simp [sevenLabelCell,he]; exact Or.inl ⟨hl,h0⟩⟩
      · rcases seven_plus_excess_real he hl (le_of_not_ge h0) with ⟨j,b,hx⟩|⟨f,hf,hx⟩
        · have hj := hx.1.1
          exact ⟨⟨Sum.inl (j,b),by simp [hj]⟩,Or.inr (Or.inl hx)⟩
        · exact ⟨⟨Sum.inr f,by simp⟩,by simp [sevenLabelCell,hf]; exact Or.inr hx⟩
    · have he' : e.1 0=true := by cases h:e.1 0 <;> simp_all
      rcases seven_minus_physical_views he' ex hl with hk|hV
      · exact ⟨⟨Sum.inr e,by simp⟩,by simp [sevenLabelCell,he]; exact Or.inl ⟨hl,hk⟩⟩
      · obtain ⟨V⟩ := hV
        by_cases hA : V.A≤117/100
        · exact ⟨⟨Sum.inl (V.j,V.b),by simp [V.j0]⟩,
            Or.inr (Or.inr (by simp [V.j0]; exact ⟨V,rfl,rfl,hA⟩))⟩
        · exact ⟨⟨Sum.inl (0,true),by simp⟩,
            Or.inr (Or.inr (by simp; exact ⟨V,le_of_not_ge hA⟩))⟩

theorem seven_angular_forty_three : AngularFortyThree := by
  classical
  have h44 : Fintype.card (AcuteLabel 6)≤44 := acute_label_card_bound 6 (by decide)
  have hlt : Fintype.card SevenLabel < Fintype.card (AcuteLabel 6) :=
    Fintype.card_subtype_lt (x:=(Sum.inl (0,false) : AcuteLabel 6)) (by simp)
  have hle : Fintype.card SevenLabel ≤ Fintype.card (Fin 43) := by simp only [Fintype.card_fin]; omega
  obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le hle
  let f (x : {x : Fin 6 → ℝ // energy x=1}) := Classical.choose (seven_label_cover x.2)
  refine ⟨inj ∘ f,?_⟩
  intro x y h
  have hxy : f x=f y := inj.injective h
  have hx := Classical.choose_spec (seven_label_cover x.2)
  have hy := Classical.choose_spec (seven_label_cover y.2)
  change sevenLabelCell (f x).1 x.1 at hx
  change sevenLabelCell (f y).1 y.1 at hy
  rw [← hxy] at hy
  exact seven_label_cell_pair (f x) x.2 y.2 hx hy

#print axioms seven_label_cover
#print axioms seven_angular_forty_three
end OSP.Borsuk
