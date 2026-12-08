import PachFiniteArcs
import PachPins
namespace OSP.Pach
open Real Set
noncomputable section

lemma unitSite_of_circle_exists (p : Plane) (h : unitSite p) : ∃ t, circlePoint t=p := by
  unfold unitSite at h
  have h₀ : -1≤p.1 := by nlinarith [sq_nonneg p.2]
  have h₁ : p.1≤1 := by nlinarith [sq_nonneg p.2]
  have hc := cos_arccos h₀ h₁
  have hs : sin (arccos p.1)=|p.2| := by
    rw [sin_arccos,show 1-p.1^2=p.2^2 by linarith, sqrt_sq_eq_abs]
  by_cases hn : 0≤p.2
  · exact ⟨arccos p.1,Prod.ext hc (by rw [circlePoint,hs,abs_of_nonneg hn])⟩
  · exact ⟨-(arccos p.1),Prod.ext (by rw [circlePoint,cos_neg,hc])
       (by rw [circlePoint,sin_neg,hs,abs_of_neg (lt_of_not_ge hn)]; ring)⟩

lemma wedge_flip (p a b : Plane) : wedge p b a = -wedge p a b := by simp [wedge]; ring

theorem strict_three_short (p : Plane) (A B C : Finset Plane)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hU : ∀ z∈A∪B∪C, unitSite z) (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C)
    (hP : ∀ a∈A, ∀ b∈B, ∀ c∈C, StrictPin p a b c) :
    ShortArc (↑A : Set Plane) ∨ ShortArc (↑B : Set Plane) ∨ ShortArc (↑C : Set Plane) := by
  classical
  have hUA {a} (h : a∈A) : unitSite a := hU _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hUB {b} (h : b∈B) : unitSite b := hU _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hUC {c} (h : c∈C) : unitSite c := hU _ (Finset.mem_union_right _ h)
  have hab' {a b} (ha : a∈A) (hb : b∈B) : a≠b := by
    intro he; subst b; exact Finset.disjoint_left.mp hab ha hb
  have hac' {a c} (ha : a∈A) (hc : c∈C) : a≠c := by
    intro he; subst c; exact Finset.disjoint_left.mp hac ha hc
  have hbc' {b c} (hb : b∈B) (hc : c∈C) : b≠c := by
    intro he; subst c; exact Finset.disjoint_left.mp hbc hb hc
  obtain ⟨a₀,ha₀⟩ := ha
  obtain ⟨b₀,hb₀⟩ := hb
  obtain ⟨c₀,hc₀⟩ := hc
  have ha : A.Nonempty := ⟨a₀,ha₀⟩
  have hb : B.Nonempty := ⟨b₀,hb₀⟩
  have hc : C.Nonempty := ⟨c₀,hc₀⟩
  have hd := strictPin_unitDisk (hUA ha₀) (hUB hb₀) (hUC hc₀) (hab' ha₀ hb₀) (hP _ ha₀ _ hb₀ _ hc₀)
  have H (a : {x // x∈A}) (b : {x // x∈B}) (c : {x // x∈C}) :
      (0<wedge p a b ∧ 0<wedge p b c ∧ 0<wedge p c a) ∨
      (wedge p a b<0 ∧ wedge p b c<0 ∧ wedge p c a<0) :=
    same_sign_wedges p a b c (hP _ a.2 _ b.2 _ c.2)
      (circle_nondegenerate_det (hUA a.2) (hUB b.2) (hUC c.2)
        (hab' a.2 b.2) (hac' a.2 c.2) (hbc' b.2 c.2))
  let theta (z : Plane) := if h : unitSite z then Classical.choose (unitSite_of_circle_exists z h) else 0
  have htheta (z : Plane) (h : unitSite z) : circlePoint (theta z)=z := by
    simp only [theta,dif_pos h]
    exact Classical.choose_spec (unitSite_of_circle_exists z h)
  have pull (S : Finset Plane) (h : ∀ z∈S, unitSite z) :
      circlePoint '' (↑(S.image theta) : Set ℝ)=↑S := by
    ext z; constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      simpa only [htheta _ (h w hw),Finset.mem_coe] using hw
    · intro hz
      exact ⟨theta z,Finset.mem_image_of_mem _ hz,htheta z (h z hz)⟩
  have core (S T U : Finset Plane) (hS : S.Nonempty) (hT : T.Nonempty) (hUU : U.Nonempty)
      (hUS : ∀ z∈S, unitSite z) (hUT : ∀ z∈T, unitSite z) (hUU' : ∀ z∈U, unitSite z)
      (hpos : ∀ a∈S, ∀ b∈T, ∀ c∈U, 0<wedge p a b ∧ 0<wedge p b c ∧ 0<wedge p c a) :
      ShortArc (↑S : Set Plane) ∨ ShortArc (↑T : Set Plane) ∨ ShortArc (↑U : Set Plane) := by
    have h := finite_box_of_pos_wedge p hd (S.image theta) (T.image theta) (U.image theta)
      (hS.image _) (hT.image _) (hUU.image _) (by
        intro a ha b hb c hc
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
        simpa only [htheta _ (hUS x hx),htheta _ (hUT y hy),htheta _ (hUU' z hz)]
          using hpos x hx y hy z hz)
    simpa only [pull S hUS,pull T hUT,pull U hUU'] using h
  rcases H ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ ⟨c₀,hc₀⟩ with hs|hs
  · apply core A B C ha hb hc (fun _ => hUA) (fun _ => hUB) (fun _ => hUC)
    intro a ha b hb c hc
    exact all_pos_of_common_sign (α := {x // x∈A}) (β := {x // x∈B}) (γ := {x // x∈C})
      ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ ⟨c₀,hc₀⟩
      (fun a b => wedge p a.1 b.1) (fun b c => wedge p b.1 c.1) (fun c a => wedge p c.1 a.1) H
      hs.1 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  · have h := core B A C hb ha hc (fun _ => hUB) (fun _ => hUA) (fun _ => hUC) (by
      intro a ha' b hb' c hc'
      have hh := all_pos_of_common_sign
        (α := {x // x∈A}) (β := {x // x∈B}) (γ := {x // x∈C})
        ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ ⟨c₀,hc₀⟩
        (fun a b => -wedge p a.1 b.1) (fun b c => -wedge p b.1 c.1) (fun c a => -wedge p c.1 a.1)
        (by intro a b c; rcases H a b c with h|h
            · exact Or.inr ⟨neg_neg_of_pos h.1,neg_neg_of_pos h.2.1,neg_neg_of_pos h.2.2⟩
            · exact Or.inl ⟨neg_pos.mpr h.1,neg_pos.mpr h.2.1,neg_pos.mpr h.2.2⟩)
        (neg_pos.mpr hs.1) ⟨b,hb'⟩ ⟨a,ha'⟩ ⟨c,hc'⟩
      rw [wedge_flip p b a,wedge_flip p c b,wedge_flip p a c]
      exact ⟨hh.1,hh.2.2,hh.2.1⟩)
    rcases h with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem strict_pin_short_api (F : Fin 3 → Finset Plane) (p : Plane)
    (hN : ∀ i, (F i).Nonempty) (hU : ∀ i z, z∈F i → unitSite z)
    (hD : ∀ i j, i≠j → Disjoint (F i) (F j))
    (hP : ∀ a∈F 0, ∀ b∈F 1, ∀ c∈F 2, StrictPin p a b c) :
    ∃ i, ShortArc (↑(F i) : Set Plane) := by
  have h := strict_three_short p (F 0) (F 1) (F 2) (hN _) (hN _) (hN _)
    (by intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · rcases Finset.mem_union.mp hz with hz|hz
          · exact hU 0 z hz
          · exact hU 1 z hz
        · exact hU 2 z hz)
    (hD 0 1 (by decide)) (hD 0 2 (by decide)) (hD 1 2 (by decide)) hP
  rcases h with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
#print axioms strict_pin_short_api
end
end OSP.Pach
