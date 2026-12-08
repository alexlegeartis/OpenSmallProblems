import GaussianMain
import Mathlib.Data.Set.Card
namespace OSP.GaussianArc
noncomputable section
local notation "G" => GaussianInt
local notation "ι" => GaussianInt.toComplex

theorem small_disk_count (B : ℝ) :
    ∃ D : ℕ, ∀ S : Finset G, (∀ z ∈ S, absG z ≤ B) → S.card ≤ D := by
  classical
  obtain ⟨b,hb⟩ := exists_nat_gt B
  let Q := Finset.Icc (-(b:ℤ)) (b:ℤ)
  let emb : G ↪ ℤ × ℤ := ⟨fun z => (z.re,z.im),fun x y h => Zsqrtd.ext
    (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  refine ⟨(Q ×ˢ Q).card,fun S hs => ?_⟩
  rw [← Finset.card_map (f:=emb)]
  apply Finset.card_le_card
  intro pair hh
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hh
  have h₁ : |(x.re : ℝ)| ≤ B := by
    have h := Complex.abs_re_le_norm (ι x)
    rw [← GaussianInt.intCast_re] at h
    exact h.trans (hs _ hx)
  have h₂ : |(x.im : ℝ)| ≤ B := by
    have h := Complex.abs_im_le_norm (ι x)
    rw [← GaussianInt.intCast_im] at h
    exact h.trans (hs _ hx)
  suffices hh : ∀ (z : ℤ), |(z:ℝ)| ≤ B → z ∈ Q by
    exact Finset.mem_product.mpr ⟨hh _ h₁,hh _ h₂⟩
  intro z hz
  apply Finset.mem_Icc.mpr
  have H := abs_le.mp (hz.trans hb.le)
  exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩

theorem cilleruelo_granville_chord (hV : GaussianProductVojta) (η : ℝ) (he : 0 < η) :
    ∃ C : ℕ, ∀ (R : ℝ) (S : Finset G),
      (∀ z ∈ S, absG z = R) →
      (∀ z ∈ S, ∀ w ∈ S, absG (z-w) ≤ R^(1-η)) → S.card ≤ C := by
  obtain ⟨B,C,hB,hbig⟩ := large_chord_bound hV η he
  obtain ⟨D,hsmall⟩ := small_disk_count B
  refine ⟨max C D, fun R S hR hs => ?_⟩
  by_cases hr : B < R
  · exact (hbig R hr S hR hs).trans (le_max_left _ _)
  · exact (hsmall S (fun z hz => (hR z hz).trans_le (not_lt.mp hr))).trans (le_max_right _ _)

theorem gaussian_disk_finite (B : ℝ) : {z : G | absG z ≤ B}.Finite := by
  classical
  obtain ⟨b,hb⟩ := exists_nat_gt B
  let Q := Finset.Icc (-(b:ℤ)) (b:ℤ)
  let emb : G ↪ ℤ × ℤ := ⟨fun z => (z.re,z.im),fun x y h => Zsqrtd.ext
    (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  apply ((Q ×ˢ Q).finite_toSet.preimage_embedding emb).subset
  intro z hz
  have hz' : absG z ≤ B := hz
  have h₁ : |(z.re : ℝ)| ≤ B := by
    have h := Complex.abs_re_le_norm (ι z)
    rw [← GaussianInt.intCast_re] at h
    exact h.trans hz'
  have h₂ : |(z.im : ℝ)| ≤ B := by
    have h := Complex.abs_im_le_norm (ι z)
    rw [← GaussianInt.intCast_im] at h
    exact h.trans hz'
  change (z.re,z.im) ∈ Q ×ˢ Q
  suffices hh : ∀ (x : ℤ), |(x:ℝ)| ≤ B → x ∈ Q by
    exact Finset.mem_product.mpr ⟨hh _ h₁,hh _ h₂⟩
  intro x hx
  apply Finset.mem_Icc.mpr
  have H := abs_le.mp (hx.trans hb.le)
  exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩

#print axioms cilleruelo_granville_chord
end
end OSP.GaussianArc
