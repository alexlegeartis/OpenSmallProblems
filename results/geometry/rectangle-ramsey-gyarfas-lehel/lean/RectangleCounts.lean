import RectangleSeparate
namespace OSP.Rectangle
open Finset
variable {ι : Type*} [Fintype ι]

noncomputable def familyMax (P : Finset ι → Prop) : ℕ := by
  classical exact (univ.powerset.filter P).sup card

theorem card_le_familyMax (P : Finset ι → Prop) {s : Finset ι} (hs : P s) :
    s.card ≤ familyMax P := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩)

theorem familyMax_le (P : Finset ι → Prop) (n : ℕ) (h : ∀ s, P s → s.card ≤ n) :
    familyMax P ≤ n := by
  classical
  exact Finset.sup_le_iff.mpr (fun s hs => h s (mem_filter.mp hs).2)

noncomputable def alpha (F : ι → Rect) : ℕ := familyMax (Independent F)
noncomputable def omega (F : ι → Rect) : ℕ := familyMax (Clique F)

theorem alpha_pos [Nonempty ι] (F : ι → Rect) : 0 < alpha F := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  change 1 ≤ alpha F
  simpa [alpha] using card_le_familyMax (Independent F) (s := {i}) (by simp [Independent])

theorem omega_pos [Nonempty ι] (F : ι → Rect) : 0 < omega F := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  change 1 ≤ omega F
  simpa [omega] using card_le_familyMax (Clique F) (s := {i})
    (by simpa [Clique] using positive_clique F i)

theorem blowup_independent (F : ι → Rect) (m : ι → ℕ) (s : Finset (Σ i, Fin (m i)))
    (hs : Independent (fun p => F p.1) s) : s.card ≤ alpha F := by
  classical
  have hinj : Set.InjOn (fun p : Σ i, Fin (m i) => p.1) ↑s := by
    intro p hp q hq h
    by_contra hn
    exact hs p hp q hq hn (by simpa only [h] using positive_clique F q.1)
  have hI : Independent F (s.image Sigma.fst) := by
    intro i hi j hj hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact hs p hp q hq (fun h => hne (congrArg Sigma.fst h))
  have H := card_le_familyMax (Independent F) hI
  rwa [card_image_of_injOn hinj] at H

theorem blowup_clique (F : ι → Rect) (m : ι → ℕ) (s : Finset (Σ i, Fin (m i)))
    (hs : Clique (fun p => F p.1) s) :
    ∃ S : Finset ι, Clique F S ∧ s.card ≤ ∑ i ∈ S, m i := by
  classical
  let S := s.image Sigma.fst
  refine ⟨S,?_,?_⟩
  · intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact hs p hp q hq
  · have hsub : s ⊆ S.sigma (fun _ => univ) := by
      intro p hp
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    simpa [card_sigma] using card_le_card hsub

theorem clique_copy_omega (F : ι → Rect) (q : ℕ) (s : Finset (Σ _ : ι, Fin q))
    (hs : Clique (fun p => F p.1) s) : s.card ≤ omega F * q := by
  obtain ⟨S,hS,h⟩ := blowup_clique F (fun _ => q) s hs
  simp only [sum_const,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_le_familyMax _ hS))

end OSP.Rectangle
namespace OSP.Rectangle
open Finset

theorem separated_independent {ι : Type*} [Fintype ι] (F : ι → Rect) {k : ℕ}
    (G : Fin k × ι → Rect) (hG : ∀ x y, Meets (G x) (G y) ↔
      x.1=y.1 ∧ Meets (F x.2) (F y.2)) :
    alpha G ≤ k * alpha F := by
  classical
  apply familyMax_le
  intro s hs
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp [Set.MapsTo])]
  calc
    _ ≤ ∑ _ : Fin k, alpha F := by
      apply sum_le_sum
      intro i _
      let t := s.filter (fun p => p.1=i)
      have hI : Independent F (t.image Prod.snd) := by
        intro j hj l hl hne
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
        intro hm
        exact hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
          (fun h => hne (congrArg Prod.snd h))
          ((hG p q).2 ⟨(mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm,hm⟩)
      have hinj : Set.InjOn (fun p : Fin k × ι => p.2) ↑t := by
        intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
      have h := card_le_familyMax _ hI
      rwa [card_image_of_injOn hinj] at h
    _ = _ := by simp

theorem separated_clique {ι : Type*} [Fintype ι] (F : ι → Rect) {k : ℕ}
    (G : Fin k × ι → Rect) (hG : ∀ x y, Meets (G x) (G y) ↔
      x.1=y.1 ∧ Meets (F x.2) (F y.2)) :
    omega G ≤ omega F := by
  classical
  apply familyMax_le
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simp
  have hI : Clique F (s.image Prod.snd) := by
    intro j hj l hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    exact (hG q r).1 (hs q hq r hr) |>.2
  have hinj : Set.InjOn (fun p : Fin k × ι => p.2) ↑s := by
    intro q hq r hr h
    exact Prod.ext ((hG q r).1 (hs q hq r hr)).1 h
  have h := card_le_familyMax _ hI
  rwa [card_image_of_injOn hinj] at h

theorem family_counts_congr {ι : Type*} [Fintype ι] (F G : ι → Rect)
    (h : ∀ i j, Meets (F i) (F j) ↔ Meets (G i) (G j)) :
    alpha F = alpha G ∧ omega F = omega G := by
  have ha : Independent F = Independent G := by
    funext s
    simp only [Independent, h]
  have hb : Clique F = Clique G := by
    funext s
    simp only [Clique, h]
  exact ⟨congrArg familyMax ha,congrArg familyMax hb⟩

end OSP.Rectangle
