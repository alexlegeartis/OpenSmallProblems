import GreenDyadic
namespace OSP.Green69
open Finset
open scoped BigOperators

theorem same_block_gap {a b L : ℕ} (hL : 0 < L) (hab : a / L = b / L) :
    b-a<L := by
  have ha := Nat.mod_add_div a L
  have hb := Nat.mod_add_div b L
  rw [← hab] at hb
  have hmb := Nat.mod_lt b hL
  omega

/-- Count a dyadic scale by its disjoint blocks; all pairs stay indexed in
the original ambient problem. `lower` is the Turán bound on individual blocks. -/
theorem dyadic_level_lower (s : Finset (ℕ×ℕ)) (j k q : ℕ)
    (hq : 0 < q)
    (hs : ∀ p∈s, p.1<k*2^j ∧ p.2<k*2^j)
    (lower : ∀ r<k,
      ((2:ℝ)^j)^2/(4*(q:ℝ)) ≤
        ((s.filter (fun p => p.1/(2^j)=r ∧ p.2/(2^j)=r)).card:ℝ)) :
    ((k:ℝ)*2^j)/(4*(q:ℝ)) ≤
      ∑ p ∈ s, if p.1/(2^j)=p.2/(2^j) then (1/2:ℝ)^j else 0 := by
  classical
  let L : ℕ := 2^j
  have hL : 0 < L := by dsimp [L]; positivity
  let t := s.filter (fun p => p.1/L=p.2/L)
  let fiber (r : ℕ) := s.filter (fun p => p.1/L=r ∧ p.2/L=r)
  have he : (range k).biUnion fiber=t := by
    ext p
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨r,_,h⟩
      have hh := mem_filter.mp h
      exact ⟨hh.1,hh.2.1.trans hh.2.2.symm⟩
    · rintro ⟨hp,heq⟩
      refine ⟨p.1/L,mem_range.2 ?_,mem_filter.2 ⟨hp,rfl,heq.symm⟩⟩
      exact (Nat.div_lt_iff_lt_mul hL).2 (hs p hp).1
  have hdis : (↑(range k) : Set ℕ).PairwiseDisjoint fiber := by
    intro r _ l _ hne
    apply disjoint_left.2
    intro p hr hl
    exact hne ((mem_filter.mp hr).2.1.symm.trans (mem_filter.mp hl).2.1)
  have hsum : (∑ _p ∈ t, (1/2:ℝ)^j) =
      ∑ r ∈ range k, (fiber r).card * (1/2:ℝ)^j := by
    rw [← he,sum_biUnion hdis]
    simp [nsmul_eq_mul]
  have hsingle (r : ℕ) (hr : r∈range k) :
      (2:ℝ)^j/(4*(q:ℝ)) ≤ (fiber r).card*(1/2:ℝ)^j := by
    have H := mul_le_mul_of_nonneg_right (lower r (mem_range.mp hr)) (show (0:ℝ)≤(1/2:ℝ)^j by positivity)
    have hpos : (2:ℝ)^j ≠ 0 := by positivity
    have hEq : ((2:ℝ)^j)^2/(4*(q:ℝ))*(1/2:ℝ)^j=(2:ℝ)^j/(4*(q:ℝ)) := by
      rw [one_div, inv_pow]
      field_simp
    rw [hEq] at H
    exact H
  have hform : ((k:ℝ)*2^j)/(4*(q:ℝ)) = ∑ _r ∈ range k, (2:ℝ)^j/(4*(q:ℝ)) := by
    simp [nsmul_eq_mul,mul_div_assoc]
  calc
    _ = ∑ _r ∈ range k, (2:ℝ)^j/(4*(q:ℝ)) := hform
    _ ≤ ∑ r ∈ range k, (fiber r).card * (1/2:ℝ)^j := sum_le_sum hsingle
    _ = ∑ _p ∈ t, (1/2:ℝ)^j := hsum.symm
    _ = _ := by
      unfold t
      rw [sum_filter]

theorem turan_quarter {L q n : ℕ} (hq : 0<q) (hL : 2*q≤L)
    (ht : ((L:ℝ)^2)/(2*(q:ℝ))-(L:ℝ)/2 ≤ (n:ℝ)) :
    ((L:ℝ)^2)/(4*(q:ℝ)) ≤ (n:ℝ) := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hlr : (2:ℝ)*(q:ℝ)≤L := by exact_mod_cast hL
  apply le_trans _ ht
  have hbase : (L:ℝ)/2 ≤ (L:ℝ)^2/(4*(q:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show (0:ℝ)≤L by positivity) (sub_nonneg.mpr hlr)]
  have he : (L:ℝ)^2/(2*(q:ℝ))=2*((L:ℝ)^2/(4*(q:ℝ))) := by ring
  linarith

#print axioms same_block_gap
#print axioms dyadic_level_lower
#print axioms turan_quarter
end OSP.Green69
