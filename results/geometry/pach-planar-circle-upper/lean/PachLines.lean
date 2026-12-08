import PachFiniteCore
import Mathlib.Data.Set.Finite.Basic

open Set
namespace OSP.Pach

theorem chordLine_left (a b : Plane) : chordLine a b a := ⟨0,by simp,by simp⟩
theorem chordLine_right (a b : Plane) : chordLine a b b := ⟨1,by simp,by simp⟩

theorem chordLine_symm {a b p : Plane} (h : chordLine a b p) : chordLine b a p := by
  obtain ⟨t,h1,h2⟩ := h
  exact ⟨1-t,by linear_combination h1,by linear_combination h2⟩

theorem chordLine_change {a b u v z : Plane} (hu : chordLine a b u)
    (hv : chordLine a b v) (hne : u≠v) (hz : chordLine a b z) : chordLine u v z := by
  obtain ⟨s,hu1,hu2⟩ := hu
  obtain ⟨t,hv1,hv2⟩ := hv
  obtain ⟨r,hz1,hz2⟩ := hz
  have hst : t-s≠0 := by
    intro h
    have he : t=s := sub_eq_zero.mp h
    apply hne
    exact Prod.ext (by rw [hu1,hv1,he]) (by rw [hu2,hv2,he])
  have ht : (r-s)/(t-s)*(t-s)=r-s := div_mul_cancel₀ _ hst
  refine ⟨(r-s)/(t-s),?_,?_⟩
  · rw [hz1,hu1,hv1]
    linear_combination - (b.1-a.1)*ht
  · rw [hz2,hu2,hv2]
    linear_combination - (b.2-a.2)*ht

theorem chordLine_collinear {a b u v z : Plane} (hne : a≠b) (hu : chordLine a b u)
    (hv : chordLine a b v) (hz : chordLine u v z) : chordLine a b z := by
  obtain ⟨s,hu1,hu2⟩ := hu
  obtain ⟨t,hv1,hv2⟩ := hv
  obtain ⟨r,hz1,hz2⟩ := hz
  exact ⟨s+r*(t-s),by rw [hz1,hu1,hv1]; ring,by rw [hz2,hu2,hv2]; ring⟩

theorem chordLine_unit_eq {a b p : Plane} (ha : unitSite a) (hb : unitSite b)
    (hp : unitSite p) (hn : a≠b) (hl : chordLine a b p) : p=a∨p=b := by
  obtain ⟨t,h1,h2⟩ := hl
  have hh : 0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
    by_contra! h
    have h1' : (b.1-a.1)^2=0 := le_antisymm (by nlinarith [sq_nonneg (b.2-a.2)]) (sq_nonneg _)
    have h2' : (b.2-a.2)^2=0 := le_antisymm (by nlinarith [sq_nonneg (b.1-a.1)]) (sq_nonneg _)
    apply hn
    exact Prod.ext (by linarith [eq_zero_of_pow_eq_zero h1']) (by linarith [eq_zero_of_pow_eq_zero h2'])
  have H : t*(t-1)*((b.1-a.1)^2+(b.2-a.2)^2)=0 := by
    unfold unitSite at *
    rw [h1,h2] at hp
    linear_combination hp - (1-t)*ha - t*hb
  rcases mul_eq_zero.mp H with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (Prod.ext (by simpa [h] using h1) (by simpa [h] using h2))
    · have he : t=1 := sub_eq_zero.mp h
      rw [he] at h1 h2
      exact Or.inr (Prod.ext (by linarith) (by linarith))
  · exact (hh.ne' h).elim

theorem chordLine_unit_finite (a b : Plane) (hne : a≠b) :
    {p | unitSite p ∧ chordLine a b p}.Finite := by
  classical
  let S := {p | unitSite p ∧ chordLine a b p}
  change S.Finite
  by_cases h : ∃ u∈S, ∃ v∈S, u≠v
  · obtain ⟨u,hu,v,hv,hn⟩ := h
    apply ((Set.finite_singleton v).insert u).subset
    intro z hz
    rcases chordLine_unit_eq hu.1 hv.1 hz.1 hn
      (chordLine_change hu.2 hv.2 hn hz.2) with he | he
    · exact Or.inl he
    · exact Or.inr he
  · by_cases he : S.Nonempty
    · obtain ⟨u,hu⟩ := he
      exact (Set.finite_singleton u).subset (fun v hv =>
        Set.mem_singleton_iff.mpr (by by_contra H; exact h ⟨u,hu,v,hv,Ne.symm H⟩))
    · exact Set.not_nonempty_iff_eq_empty.mp he ▸ Set.finite_empty

theorem distinct_chords_meet_unique {a b c d : Plane}
    (ha : unitSite a) (hb : unitSite b) (hc : unitSite c) (hd : unitSite d)
    (hab : a≠b) (hpair : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) {u v : Plane}
    (hu : chordLine a b u) (hu' : chordLine c d u)
    (hv : chordLine a b v) (hv' : chordLine c d v) : u=v := by
  by_contra h
  have ha' := chordLine_collinear (by
    intro he; subst d
    obtain ⟨x,hx1,hx2⟩ := hu'
    obtain ⟨y,hy1,hy2⟩ := hv'
    apply h
    exact Prod.ext (by linarith) (by linarith)) hu' hv'
      (chordLine_change hu hv h (chordLine_left a b))
  have hb' := chordLine_collinear (by
    intro he; subst d
    obtain ⟨x,hx1,hx2⟩ := hu'
    obtain ⟨y,hy1,hy2⟩ := hv'
    apply h
    exact Prod.ext (by linarith) (by linarith)) hu' hv'
      (chordLine_change hu hv h (chordLine_right a b))
  have hcd : c≠d := by
    intro he; subst d
    obtain ⟨x,hx1,hx2⟩ := hu'
    obtain ⟨y,hy1,hy2⟩ := hv'
    exact h (Prod.ext (by linarith) (by linarith))
  rcases chordLine_unit_eq hc hd ha hcd ha' with h1|h1 <;>
    rcases chordLine_unit_eq hc hd hb hcd hb' with h2|h2
  · exact hab (h1.trans h2.symm)
  · exact hpair (Or.inl ⟨h1,h2⟩)
  · exact hpair (Or.inr ⟨h1,h2⟩)
  · exact hab (h1.trans h2.symm)

#print axioms chordLine_unit_eq
#print axioms distinct_chords_meet_unique
end OSP.Pach
