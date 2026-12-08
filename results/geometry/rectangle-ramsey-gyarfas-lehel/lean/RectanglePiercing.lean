import RectangleFractional
import RectangleWeakNet

namespace OSP.Rectangle
open Finset
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def Pierces (F : ι → Rect) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ i, ∃ p ∈ P, (F i).mem p

theorem finite_piercing (F : ι → Rect) : ∃ P, Pierces F P := by
  classical
  let m (i : ι) : ℝ × ℝ := ((F i).left, (F i).bottom)
  exact ⟨univ.image m, fun i => ⟨m i, mem_image_of_mem m (mem_univ i),
    ⟨le_rfl, (F i).horiz, le_rfl, (F i).vert⟩⟩⟩

private theorem pierce_size_exists (F : ι → Rect) :
    ∃ k : ℕ, ∃ P : Finset (ℝ × ℝ), P.card = k ∧ Pierces F P := by
  obtain ⟨P,hP⟩ := finite_piercing F
  exact ⟨P.card,P,rfl,hP⟩

def tau (F : ι → Rect) : ℕ := by
  classical exact Nat.find (pierce_size_exists F)

theorem tau_attains (F : ι → Rect) : ∃ P, P.card = tau F ∧ Pierces F P := by
  classical
  exact Nat.find_spec (pierce_size_exists F)

theorem tau_le_card {F : ι → Rect} {P : Finset (ℝ × ℝ)} (hP : Pierces F P) :
    tau F ≤ P.card := by
  classical
  exact Nat.find_min' (pierce_size_exists F) ⟨P,rfl,hP⟩

theorem feasible_mass_le_piercing {F : ι → Rect} {P : Finset (ℝ × ℝ)}
    (hP : Pierces F P) (w : ι → ℝ) (hw : Feasible F w) :
    (∑ i, w i) ≤ (P.card : ℝ) := by
  classical
  choose owner hmem hhit using hP
  let fiber (p : ℝ × ℝ) := (univ : Finset ι).filter (fun i => owner i = p)
  have hdis : (↑P : Set (ℝ × ℝ)).PairwiseDisjoint fiber := by
    intro x _ y _ hne
    apply disjoint_left.2
    intro i hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hun : P.biUnion fiber = (univ : Finset ι) := by
    ext i
    exact ⟨fun _ => mem_univ i, fun _ => mem_biUnion.mpr
      ⟨owner i,hmem i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩⟩
  have hsub (p : ℝ × ℝ) : fiber p ⊆ atPoint F p := by
    intro i hi
    have H := (mem_filter.mp hi).2
    exact (mem_atPoint F p i).mpr (H ▸ hhit i)
  calc
    (∑ i, w i) = ∑ i ∈ P.biUnion fiber, w i := by rw [hun]
    _ = ∑ p ∈ P, ∑ i ∈ fiber p, w i := sum_biUnion hdis
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := sum_le_sum (fun p _ =>
      (sum_le_sum_of_subset_of_nonneg (hsub p) (fun i _ _ => hw.1 i)).trans (hw.2 p))
    _ = _ := by simp

theorem fractional_le_tau (F : ι → Rect) : fractional F ≤ (tau F : ℝ) := by
  obtain ⟨P,hc,hP⟩ := tau_attains F
  apply fractional_le
  intro w hw
  simpa [hc] using feasible_mass_le_piercing hP w hw

theorem piercing_linear_weak_net_input {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (ι : Type) [Fintype ι] (F : ι → Rect), (tau F : ℝ) ≤ B*(alpha F : ℝ)) :
    PiercingWithConstant B := by
  classical
  intro ι _ F k hk
  have hk0 : 0 ≤ k := by simpa using hk ∅ (by simp [Independent])
  have ha : alpha F ≤ ⌊k⌋₊ := familyMax_le (Independent F) _ (fun s hs => Nat.le_floor (hk s hs))
  have hac : (alpha F : ℝ) ≤ k :=
    (show (alpha F : ℝ) ≤ (⌊k⌋₊ : ℝ) by exact_mod_cast ha).trans (Nat.floor_le hk0)
  obtain ⟨P,hc,hP⟩ := tau_attains F
  exact ⟨P,by rw [hc]; exact (h ι F).trans (mul_le_mul_of_nonneg_left hac hB),hP⟩

theorem tau_singleton (F : Unit → Rect) : tau F = 1 := by
  classical
  let p : ℝ × ℝ := ((F ()).left,(F ()).bottom)
  have hlo : 1 ≤ tau F := by
    obtain ⟨P,hc,hP⟩ := tau_attains F
    obtain ⟨q,hq,_⟩ := hP ()
    exact hc ▸ card_pos.mpr ⟨q,hq⟩
  have H : Pierces F {p} := by
    rintro ⟨⟩
    exact ⟨p,mem_singleton_self _,le_rfl,(F ()).horiz,le_rfl,(F ()).vert⟩
  have hhi := tau_le_card H
  simp at hhi
  omega

theorem piercing_bound_of_injective {B : ℝ}
    (h : ∀ (ι : Type) [Fintype ι] (F : ι → Rect), Function.Injective F →
      (tau F : ℝ) ≤ B*(alpha F : ℝ))
    (hB : 0 ≤ B) :
    ∀ (ι : Type) [Fintype ι] (F : ι → Rect), (tau F : ℝ) ≤ B*(alpha F : ℝ) := by
  classical
  intro ι _ F
  let r : Finset Rect := (univ : Finset ι).image F
  let G : (↑r : Type) → Rect := Subtype.val
  have hinj : Function.Injective G := Subtype.val_injective
  have hrepr : ∀ i : (↑r : Type), ∃ j, F j = G i := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp i.2
    exact ⟨j,hj⟩
  choose pick hpick using hrepr
  have hpickinj : Function.Injective pick := by
    intro x y heq
    apply hinj
    rw [← hpick x, ← hpick y, heq]
  have hα : alpha G ≤ alpha F := by
    apply familyMax_le
    intro s hs
    have H : Independent F (s.image pick) := by
      intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      rw [hpick x,hpick y]
      exact hs x hx y hy (fun heq => hij (congrArg pick heq))
    simpa [alpha, card_image_of_injective s hpickinj] using card_le_familyMax (Independent F) H
  obtain ⟨P,hc,hP⟩ := tau_attains G
  have hcov : Pierces F P := fun i => hP ⟨F i, mem_image_of_mem F (mem_univ i)⟩
  have ht : tau F ≤ tau G := by simpa [hc] using tau_le_card hcov
  exact (show (tau F : ℝ) ≤ tau G by exact_mod_cast ht).trans
    ((h _ G hinj).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hα) hB))

#print axioms piercing_bound_of_injective
#print axioms tau_singleton
#print axioms fractional_le_tau
#print axioms piercing_linear_weak_net_input
end
end OSP.Rectangle
