import MarcusPacketUpper
open scoped BigOperators
open OSP.MarcusLarge OSP.MarcusBaseline OSP.MarcusMass OSP.MarcusSpectral OSP.MarcusAssembly
open OSP.MarcusBounds OSP.MarcusSpectralPoly OSP.MarcusPacketUpper OSP.MarcusPacketLower
namespace OSP.MarcusPairFiveSix
noncomputable section
theorem pair5 (l : ℝ) : pair 5 l (1-l) = h5 l := by
  norm_num [pair,h5,Finset.sum_range_succ] <;> ring
theorem pair6 (l : ℝ) : pair 6 l (1-l) = h6 l := by
  norm_num [pair,h6,Finset.sum_range_succ] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem unit_pair_five_six (a b : ι × Fin 2 → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hm : Fintype.card ι=5 ∨ Fintype.card ι=6) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re := by
  let m := Fintype.card ι
  let l := top Finset.univ (OSP.MarcusCoord.packetVec a b)
  let L := loss Finset.univ (OSP.MarcusPacket.mass a b)
  let P := (per (gram a b)).re / (fac m*2^m)
  let Q := (per (packets (gram a b))).re / (fac m*2^m)
  obtain ⟨_,_,_,hl,_,_⟩ := exists_leading (Finset.univ : Finset ι) Finset.univ_nonempty
    (OSP.MarcusCoord.packetVec a b) (fun i => OSP.MarcusCoord.packet_unit a b i hu)
  change l ≤ 1 at hl
  obtain ⟨hb0,hb1,_⟩ := mass_product a b hu
  change 0 ≤ L at hb0
  change L ≤ 1/2 at hb1
  have UP := packet_upper a b hu (by omega)
  change Q ≤ (1-L)^m*pair m (max l (1/2)) (1-max l (1/2)) at UP
  suffices H : Q ≤ P by
    exact (div_le_div_iff_of_pos_right (by positivity [fac_pos m] : 0 < fac m*2^m)).mp H
  rcases hm with hm|hm
  · have hm' : m=5 := hm
    have low := packet_lower a b hu (47/100) (by norm_num) (by rw [hm]; norm_num [base,fac,e0,Nat.factorial])
    change 47/100 ≤ P ∧ 47/100*(2*(m:ℝ)*realPoint l L+4/5-m) ≤ P at low
    rw [hm',pair5] at UP
    rw [hm'] at low
    norm_num at low
    by_cases J : 1/2 ≤ l
    · rw [max_eq_left J] at UP
      exact normalized_five J hl hb0 hb1 low.1 low.2 UP
    · rw [max_eq_right (le_of_not_ge J)] at UP
      exact cutoff_five hb0 (by linarith) low.1 UP
  · have hm' : m=6 := hm
    have low := packet_lower a b hu (80/100) (by norm_num) (by rw [hm]; norm_num [base,fac,e0,Nat.factorial])
    change 80/100 ≤ P ∧ 80/100*(2*(m:ℝ)*realPoint l L+4/5-m) ≤ P at low
    rw [hm',pair6] at UP
    rw [hm'] at low
    norm_num at low
    by_cases J : 1/2 ≤ l
    · rw [max_eq_left J] at UP
      exact normalized_six J hl hb0 hb1 (by norm_num; exact low.1) (by norm_num; exact low.2) UP
    · rw [max_eq_right (le_of_not_ge J)] at UP
      exact cutoff_six hb0 (by linarith) (by norm_num; exact low.1) UP

theorem pair_five_six_arbitrary (a b : ι × Fin 2 → ℂ)
    (hm : Fintype.card ι=5 ∨ Fintype.card ι=6) :
    (per (packets (gram a b))).re ≤ (per (gram a b)).re := by
  choose r u v H using (fun i : ι × Fin 2 => exists_unit_pair (a i) (b i))
  have hs : gram a b = scale (gram u v) (fun x => (r x:ℂ)) (fun x => (r x:ℂ)) := by
    funext i j
    rw [gram, scale, gram, (H i).2.1, (H i).2.2, (H j).2.1, (H j).2.2]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [hs]
  exact compare_scale _ _ (unit_pair_five_six u v (fun i => (H i).1) hm)

#print axioms pair_five_six_arbitrary
#print axioms unit_pair_five_six
end
end OSP.MarcusPairFiveSix
