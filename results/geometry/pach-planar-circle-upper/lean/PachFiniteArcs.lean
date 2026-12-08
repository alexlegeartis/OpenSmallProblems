import PachBox
import PachAngles
namespace OSP.Pach
open Real Set
noncomputable section

lemma circlePoint_subint (t : ℝ) (k : ℤ) :
    circlePoint (t-(k:ℝ)*(2*π))=circlePoint t := by
  simp [circlePoint,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]

lemma liftRay_subint (p : Plane) (t : ℝ) (k : ℤ) :
    liftRay p (t-(k:ℝ)*(2*π))=liftRay p t-(k:ℝ)*(2*π) := by
  simp only [liftRay,inwardDot,inwardDet,rayDot,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]
  ring

def phaseAnchor (p : Plane) (t w : ℝ) :=
    w - (toIcoDiv (show 0<2*π by positivity) t (liftRay p w):ℝ)*(2*π)

lemma phaseAnchor_site (p : Plane) (t w : ℝ) :
    circlePoint (phaseAnchor p t w)=circlePoint w := circlePoint_subint _ _

lemma phaseAnchor_ray (p : Plane) (t w : ℝ) :
    liftRay p (phaseAnchor p t w)=toIcoMod (show 0<2*π by positivity) t (liftRay p w) := by
  unfold phaseAnchor
  rw [liftRay_subint]
  have h := toIcoMod_add_toIcoDiv_zsmul (show 0<2*π by positivity) t (liftRay p w)
  rw [zsmul_eq_mul] at h
  linarith

lemma all_pos_of_common_sign {α β γ : Type*} (a₀ : α) (b₀ : β) (c₀ : γ)
    (f : α → β → ℝ) (g : β → γ → ℝ) (h : γ → α → ℝ)
    (H : ∀ a b c, (0<f a b ∧ 0<g b c ∧ 0<h c a) ∨
      (f a b<0 ∧ g b c<0 ∧ h c a<0)) (hp : 0<f a₀ b₀) :
    ∀ a b c, 0<f a b ∧ 0<g b c ∧ 0<h c a := by
  have base : ∀ c, 0<g b₀ c := fun c => (H a₀ b₀ c).resolve_right (fun h => not_lt_of_ge hp.le h.1) |>.2.1
  have next : ∀ a c, 0<h c a := fun a c =>
    (H a b₀ c).resolve_right (fun h => not_lt_of_ge (base c).le h.2.1) |>.2.2
  exact fun a b c => (H a b c).resolve_right (fun h => not_lt_of_ge (next a c).le h.2.2)

lemma pos_sin_of_pos_wedge (p : Plane) (hp : p.1^2+p.2^2<1) (a b : ℝ)
    (h : 0<wedge p (circlePoint a) (circlePoint b)) :
    0<sin (liftRay p b-liftRay p a) := by
  obtain ⟨q,hq,e⟩ := wedge_lift p hp a b
  rw [e] at h
  rcases mul_pos_iff.mp h with k|k
  · exact k.2
  · exact (lt_asymm hq k.1).elim

lemma pos_wedge_of_pos_sin (p : Plane) (hp : p.1^2+p.2^2<1) (a b : ℝ)
    (h : 0<sin (liftRay p b-liftRay p a)) : 0<wedge p (circlePoint a) (circlePoint b) := by
  obtain ⟨q,hq,e⟩ := wedge_lift p hp a b
  rw [e]; positivity

theorem finite_box_of_pos_wedge (p : Plane) (hp : p.1^2+p.2^2<1)
    (A B C : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (H : ∀ a∈A, ∀ b∈B, ∀ c∈C, 0<wedge p (circlePoint a) (circlePoint b) ∧
      0<wedge p (circlePoint b) (circlePoint c) ∧ 0<wedge p (circlePoint c) (circlePoint a)) :
    ShortArc (circlePoint '' ↑A) ∨ ShortArc (circlePoint '' ↑B) ∨ ShortArc (circlePoint '' ↑C) := by
  classical
  obtain ⟨c₀,hc₀⟩ := hC
  let u := liftRay p c₀
  let A' := A.image (phaseAnchor p u)
  let B' := B.image (phaseAnchor p u)
  let C' := C.image (phaseAnchor p (u-π))
  have hA' : A'.Nonempty := hA.image _
  have hB' : B'.Nonempty := hB.image _
  have hC' : C'.Nonempty := Finset.Nonempty.image ⟨c₀,hc₀⟩ _
  have HA (a : ℝ) (ha : a∈A') : liftRay p a ∈ Ioo u (u+π) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,hb⟩ := hB
    rw [phaseAnchor_ray]
    exact first_window _ _ (pos_sin_of_pos_wedge p hp c₀ x (H x hx b hb c₀ hc₀).2.2)
  have HB (b : ℝ) (hb : b∈B') : liftRay p b ∈ Ioo (u+π) (u+2*π) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨a,ha⟩ := hA
    rw [phaseAnchor_ray]
    exact second_window _ _ (pos_sin_of_pos_wedge p hp x c₀ (H a ha x hx c₀ hc₀).2.1)
  have HP (a : ℝ) (ha : a∈A') (b : ℝ) (hb : b∈B') :
      liftRay p b-liftRay p a<π := by
    have hwinA := HA a ha
    have hwinB := HB b hb
    have hs : 0<sin (liftRay p b-liftRay p a) := by
      obtain ⟨x,hx,exa⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,eyb⟩ := Finset.mem_image.mp hb
      apply pos_sin_of_pos_wedge p hp
      rw [←exa,←eyb,phaseAnchor_site,phaseAnchor_site]
      exact (H x hx y hy c₀ hc₀).1
    exact (sin_pos_from_mod (by linarith [hwinA.2,hwinB.1])
      (by linarith [hwinA.1,hwinB.2]) hs).2
  have HC (a : ℝ) (ha : a∈A') (b : ℝ) (hb : b∈B') (c : ℝ) (hc : c∈C') :
      liftRay p c ∈ Ioo (liftRay p a-π) (liftRay p b-π) := by
    have hwinA := HA a ha
    have hwinB := HB b hb
    have hpair := HP a ha b hb
    obtain ⟨x,hx,exa⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,eyb⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have hg := H x hx y hy z hz
    rw [phaseAnchor_ray]
    refine third_window u _ _ _ hwinA hwinB hpair ?_ ?_
    · apply pos_sin_of_pos_wedge p hp
      rw [←exa,phaseAnchor_site]
      exact hg.2.2
    · apply pos_sin_of_pos_wedge p hp
      rw [←eyb,phaseAnchor_site]
      exact hg.2.1
  let a := A'.min' hA'
  let AA := A'.max' hA'
  let b := B'.min' hB'
  let BB := B'.max' hB'
  let c := C'.min' hC'
  let CC := C'.max' hC'
  have ha : a∈A' := Finset.min'_mem _ _
  have hAA : AA∈A' := Finset.max'_mem _ _
  have hb : b∈B' := Finset.min'_mem _ _
  have hBB : BB∈B' := Finset.max'_mem _ _
  have hc : c∈C' := Finset.min'_mem _ _
  have hCC : CC∈C' := Finset.max'_mem _ _
  have hh₁ := HA AA hAA
  have hh₂ := HB b hb
  have hh₃ := HP a ha b hb
  have hh₄ := HP AA hAA BB hBB
  have hh₅ := HC a ha b hb CC hCC
  have hh₆ := HC AA hAA BB hBB c hc
  have hh₇ := HP a ha BB hBB
  have bound := physical_arc_width p hp c CC a AA b BB (C'.min'_le _ hCC)
    (A'.min'_le _ hAA) (B'.min'_le _ hBB)
    (by linarith [hh₅.2]) (by linarith [hh₁.2,hh₂.1]) (by linarith [hh₄,hh₆.1])
    (by linarith [hh₆.1]) hh₇ (by linarith [hh₅.2])
  have short (S : Finset ℝ) (v : ℝ) (hs : (S.image (phaseAnchor p v)).Nonempty)
      (hl : (S.image (phaseAnchor p v)).max' hs-(S.image (phaseAnchor p v)).min' hs≤π/3) :
      ShortArc (circlePoint '' ↑S) := by
    refine ⟨(S.image (phaseAnchor p v)).min' hs,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hh : phaseAnchor p v x∈S.image (phaseAnchor p v) := Finset.mem_image_of_mem _ hx
    exact ⟨phaseAnchor p v x,⟨Finset.min'_le _ _ hh,by linarith [Finset.le_max' _ _ hh]⟩,phaseAnchor_site _ _ _⟩
  rcases bound with h|h|h
  · exact Or.inr (Or.inr (short C (u-π) hC' h))
  · exact Or.inl (short A u hA' h)
  · exact Or.inr (Or.inl (short B u hB' h))

#print axioms finite_box_of_pos_wedge
end
end OSP.Pach
