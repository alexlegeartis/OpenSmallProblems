import Green25Assembly
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
namespace OSP.Green25

noncomputable def goodResidues (M m d : ℕ) (δ μ u : ℝ) [NeZero M] : Finset (ZMod M) := by
  classical
  exact Finset.univ.filter (fun a => ∀ k, 1 ≤ k → k+1 ≤ m →
    normAt m d a.val k ≤ μ+u ∧ (closeCount m d a.val k δ : ℝ) ≤ 8*δ*(d : ℝ))

/-- Full finite combinatorial reduction on [0,N), with concentration premises stated as counts. -/
theorem finite_counterexample_of_counts
    (N M H m d t b L : ℕ) [NeZero M] (δ μ u : ℝ)
    (hNM : N ≤ M) (hH : M ≤ (2^m)^d * H) (hm : 2 ≤ m)
    (hδ : 0 ≤ δ) (hu : 2*u ≤ 3*δ^2*(d : ℝ)) (ht : 19*δ*(d : ℝ) ≤ t)
    (hL : M < 2^L) (hgood : M ≤ 2*(goodResidues M m d δ μ u).card)
    (hrare : ∀ k, 1 ≤ k → k+1 ≤ m →
      ((Finset.range M).filter fun r => normAt m d r k ≤ μ-u).card ≤ b) :
    let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
    ∃ J : Finset ℕ, J.card ≤ L ∧ ∃ c : Fin N → CompoundPalette J H d m S,
      (sameColorSums c).card ≤ 2*L*(m-1)*b := by
  classical
  let Good := goodResidues M m d δ μ u
  have hg : Fintype.card (ZMod M) ≤ 2*Good.card := by simpa [Good,ZMod.card] using hgood
  have hh : Fintype.card (ZMod M) < 2^L := by simpa [ZMod.card] using hL
  obtain ⟨Jz,hJz,hJ⟩ := translate_cover_of_half Good hg L hh
  let J := Jz.image ZMod.val
  have hJ' : J.card ≤ L := Finset.card_image_le.trans hJz
  have hcover (x : Fin N) : ∃ z ∈ J, ∃ a < M, (x : ℕ)%M = (a+z)%M ∧
      ∀ k, 1 ≤ k → k+1 ≤ m → normAt m d a k ≤ μ+u ∧ (closeCount m d a k δ : ℝ) ≤ 8*δ*(d : ℝ) := by
    let X : ZMod M := ((x : ℕ) : ZMod M)
    obtain ⟨z,hz,hg⟩ := hJ X
    let a : ZMod M := X-z
    have he : X = a+z := by simp [a]
    refine ⟨z.val,Finset.mem_image.mpr ⟨z,hz,rfl⟩,a.val,ZMod.val_lt a,?_,?_⟩
    · have h := congrArg ZMod.val he
      simpa [X,ZMod.val_natCast,ZMod.val_add] using h
    · exact (Finset.mem_filter.mp hg).2
  obtain ⟨c,hc⟩ := finite_multiscale_coloring N M H m d t b J δ μ u hNM hH hm hδ hu ht hcover hrare
  refine ⟨J,hJ',c,hc.trans ?_⟩
  exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right (m-1) (Nat.mul_le_mul_left 2 hJ'))

#print axioms finite_counterexample_of_counts
end OSP.Green25
