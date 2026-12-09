import Green25Pair

open scoped BigOperators
namespace OSP.Green25

noncomputable def sameColorSums {N : ℕ} {C : Type*} [DecidableEq C] (c : Fin N → C) : Finset ℕ := ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2 ∧ c p.1 = c p.2)).image
    (fun p => (p.1 : ℕ) + p.2)

abbrev CompoundPalette (J : Finset ℕ) (H d m S : ℕ) :=
  {z : ℕ // z ∈ J} × Fin H × (Fin d → Bool) × (Fin (m-1) → Fin S)

theorem compoundPalette_card (J : Finset ℕ) (H d m S : ℕ) :
    Fintype.card (CompoundPalette J H d m S) =
      J.card * H * 2^d * S^(m-1) := by
  simp [CompoundPalette,Nat.mul_assoc]

/-- The finite construction: data to supply are a good translate cover and
the cardinality bound on all of the rare midpoint sets. -/
theorem finite_multiscale_coloring
    (N M H m d t b : ℕ) (J : Finset ℕ) (δ μ u : ℝ)
    (hNM : N ≤ M) (hH : M ≤ (2^m)^d * H) (hm : 2 ≤ m)
    (hδ : 0 ≤ δ) (hu : 2*u ≤ 3*δ^2*(d : ℝ)) (ht : 19*δ*(d : ℝ) ≤ t)
    (hcover : ∀ x : Fin N, ∃ z ∈ J, ∃ a < M, (x : ℕ)%M = (a+z)%M ∧
      ∀ k, 1 ≤ k → k+1 ≤ m → normAt m d a k ≤ μ+u ∧ (closeCount m d a k δ : ℝ) ≤ 8*δ*(d : ℝ))
    (hrare : ∀ k, 1 ≤ k → k+1 ≤ m →
      ((Finset.range M).filter fun r => normAt m d r k ≤ μ-u).card ≤ b) :
    let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
    ∃ c : Fin N → CompoundPalette J H d m S, (sameColorSums c).card ≤ 2*J.card*(m-1)*b := by
  classical
  dsimp only
  let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
  obtain ⟨g,hpal,hsep⟩ := binary_hamming_coloring d t
  choose z hz a ha hmod hgood using hcover
  let shiftColor (x : Fin N) : {z : ℕ // z ∈ J} := ⟨z x,hz x⟩
  let highColor (x : Fin N) : Fin H := ⟨a x / (2^m)^d, Nat.div_lt_of_lt_mul ((ha x).trans_le hH)⟩
  let parityColor (x : Fin N) (i : Fin d) : Bool := decide (digitsOf d (2^m) (a x) i % 2 = 1)
  let levelsColor (x : Fin N) (i : Fin (m-1)) : Fin S :=
    ⟨g (binaryWord m d (a x) (i+1)),hpal _⟩
  let c (x : Fin N) : CompoundPalette J H d m S :=
    (shiftColor x, highColor x, parityColor x, levelsColor x)
  refine ⟨c,?_⟩
  let K : Finset (Fin (m-1)) := Finset.univ
  let R (k : Fin (m-1)) := (Finset.range M).filter fun r => normAt m d r (k+1) ≤ μ-u
  have hr (k : Fin (m-1)) (_ : k ∈ K) : (R k).card ≤ b := by
    have hkv := k.isLt
    exact hrare _ (by omega) (by omega)
  have hmain := sum_count_from_rare_residues J K R (sameColorSums c) M b hr
  suffices hh : ∀ s ∈ sameColorSums c, s < M*2 ∧
      ∃ z ∈ J, ∃ k ∈ K, ∃ r ∈ R k, s % M = (2*r+2*z) % M by
    specialize hmain hh
    simpa [K] using hmain
  intro s hs
  obtain ⟨⟨x,y⟩,hpair,hsxy⟩ := Finset.mem_image.mp hs
  obtain ⟨hne,hce⟩ := (Finset.mem_filter.mp hpair).2
  have hzxy : z x = z y := congrArg (fun w : CompoundPalette J H d m S => w.1.val) hce
  have hq : a x/(2^m)^d = a y/(2^m)^d :=
    congrArg (fun w : CompoundPalette J H d m S => w.2.1.val) hce
  have hp (i : Fin d) : digitsOf d (2^m) (a x) i % 2 = digitsOf d (2^m) (a y) i % 2 := by
    have hp' := congrArg (fun w : CompoundPalette J H d m S => w.2.2.1 i) hce
    change decide (_ = 1) = decide (_ = 1) at hp'
    have ha' := Nat.mod_lt (digitsOf d (2^m) (a x) i) (by decide : 0 < 2)
    have hb' := Nat.mod_lt (digitsOf d (2^m) (a y) i) (by decide : 0 < 2)
    generalize digitsOf d (2^m) (a x) i % 2 = A at hp' ha' ⊢
    generalize digitsOf d (2^m) (a y) i % 2 = B at hp' hb' ⊢
    interval_cases A <;> interval_cases B <;> simp_all
  have hsame (k : ℕ) (hk : 1 ≤ k) (hkm : k+1 ≤ m) :
      g (binaryWord m d (a x) k) = g (binaryWord m d (a y) k) := by
    let i : Fin (m-1) := ⟨k-1,by omega⟩
    have hf := congrArg (fun w : CompoundPalette J H d m S => (w.2.2.2 i).val) hce
    have hi : (i : ℕ)+1 = k := by dsimp [i]; omega
    change g (binaryWord m d (a x) ((i : ℕ)+1)) = g (binaryWord m d (a y) ((i : ℕ)+1)) at hf
    simpa only [hi] using hf
  have hxM := x.isLt.trans_le hNM
  have hyM := y.isLt.trans_le hNM
  have hne' : (x : ℕ) ≠ (y : ℕ) := fun h => hne (Fin.ext h)
  have hy : (y : ℕ)%M = (a y+z x)%M := by rw [hzxy]; exact hmod y
  obtain ⟨k,r,hk,hkm,hrM,hqr,hsmod⟩ := pair_forces_rare_residue M m d x y (a x) (a y) (z x)
    δ μ u (ha _) (ha _) hne' hxM hyM (hmod _) hy hq hp hδ hu t ht g hsep hsame
    (fun k hk hkm => ⟨(hgood x k hk hkm).1,(hgood y k hk hkm).1⟩)
    (fun k hk hkm => ⟨(hgood x k hk hkm).2,(hgood y k hk hkm).2⟩)
  let i : Fin (m-1) := ⟨k-1,by omega⟩
  have hi : (i : ℕ)+1 = k := by dsimp [i]; omega
  change (x : ℕ) + y = s at hsxy
  rw [← hsxy]
  exact ⟨by omega,z x,hz x,i,Finset.mem_univ _,r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrM,
    by simpa only [hi] using hqr⟩,hsmod⟩

#print axioms finite_multiscale_coloring
end OSP.Green25
