import PachFinite
import PachStrict
import Mathlib.Algebra.Order.Archimedean.Basic

open Set Finset Function
namespace OSP.Pach

theorem pach_planar_finite_circle_upper (n : ℕ) :
    ∃ X : Fin 3→Finset Plane, (∀ i,(X i).card=n) ∧ DisjointColors X ∧ CircleColors X ∧
      ∀ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i⊆X i) → ClosedBox Y p →
        ∃ i, (Y i).card ≤ (n:ℝ)/6+4 :=
  planar_circle_finite (fun Y p hN hD hU hP => strict_pin_short_api Y p hN hU hD hP) n

def UniversalFraction (s : ℝ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ X : Fin 3→Finset Plane, (∀ i,(X i).card=n) →
    ∃ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i⊆X i) ∧
      ClosedBox Y p ∧ ∀ i, s*n≤(Y i).card

def UniversalStrictFraction (s : ℝ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ X : Fin 3→Finset Plane, (∀ i,(X i).card=n) → DisjointColors X →
    (∀ a b c : Plane, a∈((X 0)∪(X 1)∪(X 2)) → b∈((X 0)∪(X 1)∪(X 2)) →
      c∈((X 0)∪(X 1)∪(X 2)) → a≠b → a≠c → b≠c →
      (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)≠0) →
    ∃ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i⊆X i) ∧
      StrictBox Y p ∧ ∀ i, s*n≤(Y i).card

theorem universal_fraction_upper {s : ℝ} (h : UniversalFraction s) : s≤1/6 := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(s-1/6))
  have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sub_pos.mpr hlt)).trans hn
  have hnpos : 0<n := by exact_mod_cast hn0
  obtain ⟨X,hX,_,_,hbound⟩ := pach_planar_finite_circle_upper n
  obtain ⟨Y,p,hY,hpin,hSize⟩ := h n hnpos X hX
  obtain ⟨i,hi⟩ := hbound Y p hY hpin
  have hbad := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  linarith [hSize i]

theorem universal_strict_fraction_upper {s : ℝ} (h : UniversalStrictFraction s) : s≤1/6 := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(s-1/6))
  have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sub_pos.mpr hlt)).trans hn
  have hnpos : 0<n := by exact_mod_cast hn0
  obtain ⟨X,hX,hD,hU,hbound⟩ := pach_planar_finite_circle_upper n
  have hAll (z : Plane) (hz : z∈X 0∪X 1∪X 2) : unitSite z := by
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact hU 0 z h
      · exact hU 1 z h
    · exact hU 2 z h
  obtain ⟨Y,p,hY,hpin,hSize⟩ := h n hnpos X hX hD
    (fun a b c ha hb hc hab hac hbc =>
      circle_nondegenerate_det (hAll a ha) (hAll b hb) (hAll c hc) hab hac hbc)
  have hc : ClosedBox Y p := fun a ha b hb c hc => strictPin_closedPin (hpin a ha b hb c hc)
  obtain ⟨i,hi⟩ := hbound Y p hY hc
  have hbad := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  linarith [hSize i]

#print axioms pach_planar_finite_circle_upper
#print axioms universal_fraction_upper
#print axioms universal_strict_fraction_upper
end OSP.Pach
