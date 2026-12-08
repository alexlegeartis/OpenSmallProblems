import StarBESMain
import Mathlib.Data.Finset.Sort
namespace OSP.StarBES
open Finset
open scoped Classical
noncomputable section

def HasStar {V : Type} (E : Finset (V×V)) (q : ℕ) : Prop :=
  E=∅ ∨ ∃ χ : V×V→Fin q, GraphStar E χ

theorem hasStar_finite {V : Type} [Fintype V] (E : Finset (V×V))
    (hl : ∀ e∈E, e.1≠e.2) (hs : ∀ e∈E, (e.2,e.1)∉E) :
    HasStar E (Fintype.card (V×V)) := by
  let e := Fintype.equivFin (V×V)
  exact Or.inr ⟨e, ⟨hl,hs,fun _ _ _ _ hn _ h => hn (e.injective h),
    fun _ _ _ _ _ _ _ _ h hac _ _ => h.2.1 (e.injective hac)⟩⟩

theorem complete_coloring_exists (n : ℕ) : ∃ q, HasStar (completeEdges n) q := by
  refine ⟨_,hasStar_finite _ ?_ ?_⟩
  · intro e h
    exact ne_of_lt (mem_filter.mp h).2
  · intro e h hx
    exact lt_asymm (mem_filter.mp h).2 (mem_filter.mp hx).2

theorem completeBi_coloring_exists (n : ℕ) : ∃ q, HasStar (completeBi n) q := by
  refine ⟨_,hasStar_finite _ ?_ ?_⟩
  · intro e h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    simp
  · intro e h hx
    obtain ⟨p,hp,rfl⟩ := mem_map.mp h
    obtain ⟨q,hq,he⟩ := mem_map.mp hx
    have he' : (Sum.inl q.1 : Bi n)=Sum.inr p.2 := congrArg Prod.fst he
    contradiction

theorem complete_ne_empty {n : ℕ} (hn : 2≤n) : completeEdges n ≠ ∅ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have h : (a,b) ∈ completeEdges n := mem_filter.mpr ⟨mem_univ _,show a < b by change 0 < 1; decide⟩
  exact Finset.ne_empty_of_mem h

theorem completeBi_ne_empty {n : ℕ} (hn : 0<n) : completeBi n ≠ ∅ := by
  intro he
  have h := completeBi_card n
  rw [he,Finset.card_empty] at h
  have hh : 0<n*n := Nat.mul_pos hn hn
  omega

def chiComplete (n : ℕ) : ℕ := Nat.find (complete_coloring_exists n)
def chiCompleteBi (n : ℕ) : ℕ := Nat.find (completeBi_coloring_exists n)

theorem chi_complete_superlinear (hB : BES85) (C : ℝ) (hC : 0≤C) :
    ∃ N : ℕ, ∀ n≥N, C*n < (chiComplete n:ℝ) := by
  obtain ⟨N,hN⟩ := complete_superlinear hB C hC
  refine ⟨max N 2,fun n hn => ?_⟩
  have hn' := (le_max_left _ _).trans hn
  have he := complete_ne_empty ((le_max_right _ _).trans hn)
  obtain hnE|⟨χ,h⟩ := Nat.find_spec (complete_coloring_exists n)
  · exact (he hnE).elim
  · exact hN n hn' (chiComplete n) χ h

theorem chi_completeBi_superlinear (hB : BES85) (C : ℝ) (hC : 0≤C) :
    ∃ N : ℕ, ∀ n≥N, C*n < (chiCompleteBi n:ℝ) := by
  obtain ⟨N,hN⟩ := completeBi_superlinear hB C hC
  refine ⟨max N 1,fun n hn => ?_⟩
  have hn' := (le_max_left _ _).trans hn
  have he := completeBi_ne_empty (lt_of_lt_of_le (by decide : 0<1) ((le_max_right _ _).trans hn))
  obtain hnE|⟨χ,h⟩ := Nat.find_spec (completeBi_coloring_exists n)
  · exact (he hnE).elim
  · exact hN n hn' (chiCompleteBi n) χ h

def fiveNine {n q : ℕ} (χ : Fin n×Fin n→Fin q) : Prop :=
  ∀ V₀ : Finset (Fin n), V₀.card=5 →
    9 ≤ (((completeEdges n).filter (fun e => e.1∈V₀ ∧ e.2∈V₀)).image χ).card

theorem fiveNine_exists (n : ℕ) : ∃ q, ∃ χ : Fin n×Fin n→Fin q, fiveNine χ := by
  let φ := Fintype.equivFin (Fin n×Fin n)
  refine ⟨_,φ,?_⟩
  intro S hS
  let o := S.orderIsoOfFin hS
  let emb : Fin 5×Fin 5 ↪ Fin n×Fin n := ⟨fun e => ((o e.1).val,(o e.2).val),fun a b h =>
    Prod.ext (o.injective (Subtype.ext (congrArg Prod.fst h))) (o.injective (Subtype.ext (congrArg Prod.snd h)))⟩
  have hm : (completeEdges 5).map emb ⊆ (completeEdges n).filter (fun e => e.1∈S ∧ e.2∈S) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (o.lt_iff_lt).mpr ((mem_filter.mp hp).2)⟩,
      (o p.1).property,(o p.2).property⟩
  rw [card_image_of_injective _ φ.injective]
  have h := card_le_card hm
  rw [card_map] at h
  exact (show 9≤(completeEdges 5).card by decide).trans h

def HasFiveNine (n q : ℕ) : Prop :=
  completeEdges n=∅ ∨ ∃ χ : Fin n×Fin n→Fin q, fiveNine χ

theorem hasFiveNine_exists (n : ℕ) : ∃ q, HasFiveNine n q := by
  obtain ⟨q,χ,hχ⟩ := fiveNine_exists n
  exact ⟨q,Or.inr ⟨χ,hχ⟩⟩

def f59 (n : ℕ) : ℕ := Nat.find (hasFiveNine_exists n)

/-- Gyárfás–Sárközy, Studia Sci. Math. Hungar. 60 (2023), §2.3, exact additive comparison. -/
def PublishedFiveNineTransfer : Prop :=
  ∀ n : ℕ, 5≤n → 3*chiComplete n ≤ 3*f59 n+n ∧ f59 n≤chiComplete n

theorem f59_superlinear (hB : BES85) (hT : PublishedFiveNineTransfer) (C : ℝ) (hC : 0≤C) :
    ∃ N : ℕ, ∀ n≥N, C*n < (f59 n:ℝ) := by
  obtain ⟨N,hN⟩ := chi_complete_superlinear hB (C+1/3) (by linarith)
  refine ⟨max N 5,fun n hn => ?_⟩
  have hu := hN n ((le_max_left _ _).trans hn)
  have ht : 3*(chiComplete n:ℝ) ≤ 3*(f59 n:ℝ)+n := by
    exact_mod_cast (hT n ((le_max_right _ _).trans hn)).1
  linarith

theorem complete_min_finite (n : ℕ) : n*n/4 ≤ f35 (n+chiComplete n) := by
  obtain he|⟨χ,h⟩ := Nat.find_spec (complete_coloring_exists n)
  · have hn : n<2 := by by_contra! hn; exact (complete_ne_empty hn) he
    have h₀ : n=0 ∨ n=1 := by omega
    rcases h₀ with rfl|rfl <;> simp
  · exact complete_bound n (chiComplete n) χ h

theorem completeBi_min_finite (n : ℕ) : n*n ≤ f35 (2*n+chiCompleteBi n) := by
  obtain he|⟨χ,h⟩ := Nat.find_spec (completeBi_coloring_exists n)
  · have hn : n=0 := by by_contra! hn; exact (completeBi_ne_empty (Nat.pos_of_ne_zero hn)) he
    simp [hn]
  · exact completeBi_bound n (chiCompleteBi n) χ h

theorem ratio_tends_infinity (g : ℕ→ℕ)
    (hg : ∀ C : ℝ, 0≤C → ∃ N : ℕ, ∀ n≥N, C*n < (g n:ℝ)) :
    Filter.Tendsto (fun n : ℕ => (g n:ℝ)/n) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro A
  obtain ⟨N,hN⟩ := hg (max A 0) (le_max_right _ _)
  apply Filter.eventually_atTop.2
  refine ⟨max 1 N,fun n hn => ?_⟩
  have hn' : (0:ℝ)<n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) ((le_max_left _ _).trans hn))
  exact (le_max_left _ _).trans ((lt_div_iff₀ hn').mpr (hN n ((le_max_right _ _).trans hn))).le

theorem bes_star_ratio_limits (hB : BES85) :
    Filter.Tendsto (fun n : ℕ => (chiComplete n:ℝ)/n) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ => (chiCompleteBi n:ℝ)/n) Filter.atTop Filter.atTop :=
  ⟨ratio_tends_infinity _ (chi_complete_superlinear hB),
   ratio_tends_infinity _ (chi_completeBi_superlinear hB)⟩

theorem bes_f59_limit (hB : BES85) (hT : PublishedFiveNineTransfer) :
    Filter.Tendsto (fun n : ℕ => (f59 n:ℝ)/n) Filter.atTop Filter.atTop :=
  ratio_tends_infinity _ (f59_superlinear hB hT)

#print axioms complete_min_finite
#print axioms completeBi_min_finite
#print axioms bes_star_ratio_limits
#print axioms bes_f59_limit
#print axioms chi_complete_superlinear
#print axioms chi_completeBi_superlinear
#print axioms f59_superlinear
end
end OSP.StarBES
