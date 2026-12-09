import BorsukSixAngular
open scoped BigOperators
namespace OSP.Borsuk

def LensScalarSix (a u : ℝ) : Prop :=
  0 ≤ u ∧ a^2+u^2 ≤ 3/7 ∧ (a-rad6)^2+u^2 ≤ 1

noncomputable def sixUniform : ℝ := 9999/10000

theorem six_distance_swap (a b u v ip : ℝ) : dist8 a b u v ip=dist8 b a v u ip := by
  unfold dist8; ring

theorem six_low_pair_switch {mu V U a b u v ip : ℝ}
    (hmu : 0 ≤ mu) (ha : a ≤ V) (hb : b ≤ V)
    (hA : LensScalarSix a u) (hB : LensScalarSix b v) (hi : -mu ≤ ip)
    (hn : (6/7:ℝ)*(1+mu) ≤ U)
    (hop : ∀ a b u v ip : ℝ, 0 ≤ a → a ≤ V → 0 ≤ b → 0 ≤ u → 0 ≤ v →
      a^2+u^2 ≤ 3/7 → b^2+v^2 ≤ 3/7 → (rad6+b)^2+v^2 ≤ 1 → -mu ≤ ip →
      (a+b)^2+u^2+v^2-2*u*v*ip ≤ U) : dist8 a b u v ip ≤ U := by
  obtain ⟨hu,hU,hU'⟩ := hA
  obtain ⟨hv,hV,hV'⟩ := hB
  by_cases hs : 0 ≤ a*b
  · exact (six_same_sign_scalar hmu hs hu hv hU hV hi).trans hn
  · rcases mul_neg_iff.mp (lt_of_not_ge hs) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have hh := hop a (-b) u v ip h₁.le ha (neg_nonneg.mpr h₂.le) hu hv hU
          (by simpa using hV) (by nlinarith only [hV']) hi
      simpa only [dist8,← sub_eq_add_neg] using hh
    · rw [six_distance_swap]
      have hh := hop b (-a) v u ip h₂.le hb (neg_nonneg.mpr h₁.le) hv hu hV
          (by simpa using hU) (by nlinarith only [hU']) hi
      simpa only [dist8,← sub_eq_add_neg] using hh

theorem six_low_low_scalar {a b u v ip : ℝ} (ha : a ≤ 73/200) (hb : b ≤ 73/200)
    (hA : LensScalarSix a u) (hB : LensScalarSix b v) (hi : -(897/10000:ℝ) ≤ ip) :
    dist8 a b u v ip ≤ sixUniform :=
  (six_low_pair_switch (by norm_num) ha hb hA hB hi (by norm_num)
    (fun _ _ _ _ _ => six_opposite_lower)).trans (by norm_num [sixUniform])

theorem six_mid_low_scalar {a b u v ip : ℝ} (ha : a ≤ 53/125) (hb : b ≤ 53/125)
    (hA : LensScalarSix a u) (hB : LensScalarSix b v) (hi : -(77/1000:ℝ) ≤ ip) :
    dist8 a b u v ip ≤ sixUniform :=
  (six_low_pair_switch (by norm_num) ha hb hA hB hi (by norm_num)
    (fun _ _ _ _ _ => six_opposite_middle)).trans (by norm_num [sixUniform])

theorem six_up_low_scalar {a b u v ip : ℝ} (ha : a ≤ 3/5) (hb : b ≤ 3/5)
    (hA : LensScalarSix a u) (hB : LensScalarSix b v) (hi : 0 ≤ ip) :
    dist8 a b u v ip ≤ sixUniform :=
  (six_low_pair_switch (mu:=0) (by norm_num) ha hb hA hB (by simpa using hi) (by norm_num)
    (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hh =>
      six_opposite_upper h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (by simpa using hh))).trans (by norm_num [sixUniform])

theorem dot_comm_six_tool {m : ℕ} (x y : Fin m → ℝ) : coordinatesDot x y=coordinatesDot y x := by
  simp only [coordinatesDot,mul_comm]

theorem six_label_distance {l : SixLensLabel} {x y : Fin 5 → ℝ} {a b u v : ℝ}
    (ex : energy x=1) (ey : energy y=1) (hA : LensScalarSix a u) (hB : LensScalarSix b v)
    (hx : sixAtStage l a x) (hy : sixAtStage l b y) :
    dist8 a b u v (coordinatesDot x y) ≤ sixUniform := by
  have hML : (73/200:ℝ) ≤ 53/125 := by norm_num
  have hMU : (53/125:ℝ) ≤ 3/5 := by norm_num
  have hRR {k : AcuteLabel 5} (ha : 73/200 ≤ a) (hb : 73/200 ≤ b)
      (hx : sixMid k x ∨ sixUp k x) (hy : sixMid k y ∨ sixUp k y) :
      dist8 a b u v (coordinatesDot x y) ≤ sixUniform :=
    (six_high_original ha hb hA.1 hB.1 hA.2.1 hB.2.1 (six_raised_angle ex ey hx hy)).trans
      (by norm_num [sixUniform])
  cases l with
  | inl k =>
    have hx : (a ≤ 73/200 ∧ sixLo k x) ∨ (73/200 ≤ a ∧ a ≤ 53/125 ∧ sixMid k x) ∨
      (53/125 ≤ a ∧ a ≤ 3/5 ∧ sixUp k x) := hx
    have hy : (b ≤ 73/200 ∧ sixLo k y) ∨ (73/200 ≤ b ∧ b ≤ 53/125 ∧ sixMid k y) ∨
      (53/125 ≤ b ∧ b ≤ 3/5 ∧ sixUp k y) := hy
    rcases hx with ⟨ha,hx⟩|⟨ha,hma,hx⟩|⟨ha,hua,hx⟩ <;>
      rcases hy with ⟨hb,hy⟩|⟨hb,hmb,hy⟩|⟨hb,hub,hy⟩
    · exact six_low_low_scalar ha hb hA hB (six_lo_angle ex ey hx hy)
    · exact six_mid_low_scalar (ha.trans hML) hmb hA hB (six_mid_lo_angle ex ey hx hy)
    · exact six_up_low_scalar (ha.trans (hML.trans hMU)) hub hA hB (six_up_lo_angle hx hy)
    · rw [six_distance_swap,dot_comm_six_tool]
      exact six_mid_low_scalar (hb.trans hML) hma hB hA (six_mid_lo_angle ey ex hy hx)
    · exact hRR ha hb (Or.inl hx) (Or.inl hy)
    · exact hRR ha (hML.trans hb) (Or.inl hx) (Or.inr hy)
    · rw [six_distance_swap,dot_comm_six_tool]
      exact six_up_low_scalar (hb.trans (hML.trans hMU)) hua hB hA (six_up_lo_angle hy hx)
    · exact hRR (hML.trans ha) hb (Or.inr hx) (Or.inl hy)
    · exact hRR (hML.trans ha) (hML.trans hb) (Or.inr hx) (Or.inr hy)
  | inr c =>
    have hx : (73/200 ≤ a ∧ a ≤ 53/125 ∧ extraSign c x ∧ ∀ i,81/250 ≤ |x i|) ∨
      (53/125 ≤ a ∧ extraSign c x) ∨ (3/5 ≤ a ∧ c=(false,false)) := hx
    have hy : (73/200 ≤ b ∧ b ≤ 53/125 ∧ extraSign c y ∧ ∀ i,81/250 ≤ |y i|) ∨
      (53/125 ≤ b ∧ extraSign c y) ∨ (3/5 ≤ b ∧ c=(false,false)) := hy
    have hAll (ha : 53/125 ≤ a) (hb : 53/125 ≤ b) : dist8 a b u v (coordinatesDot x y) ≤ sixUniform :=
      (six_high_all ha hb hA.1 hB.1 hA.2.1 hB.2.1 (unit_dot_ge_neg_one ex ey)).trans (by norm_num [sixUniform])
    rcases hx with ⟨ha,_,hx,hxd⟩|⟨ha,hx⟩|⟨ha,_⟩ <;>
      rcases hy with ⟨hb,_,hy,hyd⟩|⟨hb,hy⟩|⟨hb,_⟩
    · obtain ⟨e,f,he,hf,hm⟩ := six_extra_matching hx hy
      exact (six_high_extra_middle ha hb hA.1 hB.1 hA.2.1 hB.2.1
        (extra_pair_middle ex ey he hf hxd hyd hm)).trans (by norm_num [sixUniform])
    · obtain ⟨e,f,he,hf,hm⟩ := six_extra_matching hx hy
      exact (six_high_extra_odd ha hb hA.1 hB.1 hA.2.1 hB.2.1
        (extra_pair_odd_upper ex ey he hf hxd hm)).trans (by norm_num [sixUniform])
    · exact (six_high_extra_top ha hb hA.1 hB.1 hA.2.1 hB.2.1
        (unit_dot_ge_neg_one ex ey)).trans (by norm_num [sixUniform])
    · rw [six_distance_swap,dot_comm_six_tool]
      obtain ⟨e,f,he,hf,hm⟩ := six_extra_matching hy hx
      exact (six_high_extra_odd hb ha hB.1 hA.1 hB.2.1 hA.2.1
        (extra_pair_odd_upper ey ex he hf hyd hm)).trans (by norm_num [sixUniform])
    · exact hAll ha hb
    · exact hAll ha (hMU.trans hb)
    · rw [six_distance_swap,dot_comm_six_tool]
      exact (six_high_extra_top hb ha hB.1 hA.1 hB.2.1 hA.2.1
        (unit_dot_ge_neg_one ey ex)).trans (by norm_num [sixUniform])
    · exact hAll (hMU.trans ha) hb
    · exact hAll (hMU.trans ha) (hMU.trans hb)

#print axioms six_label_distance
end OSP.Borsuk
