import MarcusTiltAffine
import MarcusSpectral
import MarcusAssembly
import Mathlib.Tactic
open scoped BigOperators
open OSP.MarcusTiltRotate OSP.MarcusTiltAffine OSP.MarcusLarge OSP.MarcusJensen
open OSP.MarcusMass OSP.MarcusSpectral OSP.MarcusAssembly OSP.MarcusBaseline

namespace OSP.MarcusPacketLower
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem packet_lower (a b : ι × Fin 2 → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (c : ℝ) (hc : 0 ≤ c) (hbase : c ≤ base (Fintype.card ι) 2) :
    let m := Fintype.card ι
    let l := top Finset.univ (OSP.MarcusCoord.packetVec a b)
    let L := loss Finset.univ (OSP.MarcusPacket.mass a b)
    let P := (per (gram a b)).re / (fac m*2^m)
    c ≤ P ∧ c*(2*(m:ℝ)*realPoint l L+4/5-m) ≤ P := by
  let m := Fintype.card ι
  let l := top Finset.univ (OSP.MarcusCoord.packetVec a b)
  let L := loss Finset.univ (OSP.MarcusPacket.mass a b)
  let r := realPoint l L
  let P := (per (gram a b)).re / (fac m*2^m)
  change c ≤ P ∧ c*(2*(m:ℝ)*r+4/5-m) ≤ P
  obtain ⟨u,v,huv,hm⟩ := packets_mass_unconditional (Finset.univ : Finset ι)
    Finset.univ_nonempty a b hu
  change r ≤ mean Finset.univ _ at hm
  let k : ι × Fin 2 → ℝ := fun i => Complex.normSq (coord1 u v (a i) (b i))
  have hk (i : ι × Fin 2) : k i = Complex.normSq (OSP.MarcusAlignment.ip (a i) (b i) u v) := by
    unfold k coord1 OSP.MarcusAlignment.ip
    congr 1
    change (starRingEnd ℂ) u*a i+(starRingEnd ℂ) v*b i = _
    ring
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast Fintype.card_pos
  have total : 2*(m:ℝ)*r ≤ ∑ i, k i := by
    unfold mean at hm
    simp only [Finset.card_univ] at hm
    have H := (le_div_iff₀ hmpos).mp hm
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two,hk]
    rw [show (∑ i : ι, (Complex.normSq (OSP.MarcusAlignment.ip (a (i,0)) (b (i,0)) u v)+
        Complex.normSq (OSP.MarcusAlignment.ip (a (i,1)) (b (i,1)) u v))) =
      2*(∑ i : ι, (Complex.normSq (OSP.MarcusAlignment.ip (a (i,0)) (b (i,0)) u v)+
        Complex.normSq (OSP.MarcusAlignment.ip (a (i,1)) (b (i,1)) u v))/2) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
    linarith
  let D : ℝ := fac m*2^m
  let E : ℝ := fac (m*2+1)*Real.exp (-((m*2:ℕ):ℝ))
  have dpos : 0 < D := by unfold D; positivity [fac_pos m]
  have C : c ≤ E / D := by
    have H := hbase.trans (baseline_exp m 2)
    have ep : (Real.exp 1)^(m*2) = Real.exp ((m*2:ℕ):ℝ) := by
      rw [← Real.exp_nat_mul]; simp
    rw [ep] at H
    unfold E D
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
    simpa [fac,mul_comm (Real.exp _)] using H
  have J := gram2_jensen_unit a b hu
  have A := gram_affine a b u v huv hu (2*(m:ℝ)*r) total
  rw [Fintype.card_prod] at J A
  simp only [Fintype.card_fin] at J A
  have J' : E ≤ (per (gram a b)).re := by
    simpa only [E, fac, m, per, gram] using J
  have A' : E * (2*(m:ℝ)*r+4/5-m) ≤ (per (gram a b)).re := by
    convert A using 1
    · simp [E, fac, m]
    · rfl
  change c ≤ (per (gram a b)).re / D ∧ c*(2*(m:ℝ)*r+4/5-m) ≤ (per (gram a b)).re / D
  constructor
  · exact C.trans (div_le_div_of_nonneg_right J' dpos.le)
  · by_cases T : 0 ≤ 2*(m:ℝ)*r+4/5-m
    · apply (le_div_iff₀ dpos).mpr
      have W := mul_le_mul_of_nonneg_right ((le_div_iff₀ dpos).mp C) T
      convert W.trans A' using 1 <;> ring
    · exact (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge T)).trans
        (C.trans (div_le_div_of_nonneg_right J' dpos.le) |> hc.trans)
#print axioms packet_lower
end
end OSP.MarcusPacketLower
