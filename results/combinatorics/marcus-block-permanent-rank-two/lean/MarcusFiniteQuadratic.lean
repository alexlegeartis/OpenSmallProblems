import MarcusFiniteGram
import MarcusSpectralMomentBridge
open scoped BigOperators
open OSP.MarcusRadialNodes OSP.MarcusSpectralPoly

namespace OSP.MarcusFiniteQuadratic
noncomputable section

def radial (f : Fin 7 → ℝ) : ℝ := ∑ i, mass i * f i

theorem radial_constMul (c : ℝ) (f : Fin 7 → ℝ) :
    radial (fun i => c*f i) = c*radial f := by
  simp only [radial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem radial_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 7 → ℝ) :
    radial (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, radial (f j) := by
  simp only [radial,Finset.mul_sum]
  exact Finset.sum_comm

theorem radial_power (a : ℝ) (n : ℕ) (hn : n≤6) :
    radial (fun i => (a * node i)^n) = (n.factorial:ℝ) * a^n := by
  simp only [mul_pow]
  rw [radial_constMul,radial,factorial_moment n hn,mul_comm]

theorem bin_fact (n k : ℕ) (hk : k≤n) :
    (n.choose k : ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) = (n.factorial:ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem radial_pair (a b : ℝ) (n : ℕ) (hn : n≤6) :
    radial (fun i => radial (fun j => (a * node i + b * node j)^n)) =
      (n.factorial:ℝ) * pair n a b := by
  simp only [add_pow]
  simp_rw [radial_sum]
  rw [pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have K : k≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    _ = (n.choose k : ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) * (a^k*b^(n-k)) := by
      have E (i : Fin 7) :
        radial (fun j => (a*node i)^k*(b*node j)^(n-k)*(n.choose k:ℝ)) =
          ((a*node i)^k*(n.choose k:ℝ))*radial (fun j => (b*node j)^(n-k)) := by
        conv_lhs =>
          enter [1,j]
          ring_nf
        rw [← radial_constMul]
        congr 1
        funext j
        ring
      simp_rw [E,radial_power b (n-k) (by omega)]
      conv_lhs =>
        enter [1,i]
        rw [show (a*node i)^k*(n.choose k:ℝ)*(((n-k).factorial:ℝ)*b^(n-k)) =
          ((n.choose k:ℝ)*((n-k).factorial:ℝ)*b^(n-k)) * (a*node i)^k by ring]
      rw [radial_constMul,radial_power a k (by omega)]
      ring
    _ = _ := by rw [bin_fact n k K]

theorem radial_triple (a b c : ℝ) (n : ℕ) (hn : n≤6) :
    radial (fun j => radial (fun i => radial (fun k =>
      (b * node j + (a * node i + c * node k))^n))) =
        (n.factorial:ℝ) * triple n a b c := by
  conv_lhs =>
    enter [1,j,1,i,1,k]
    rw [add_pow]
  simp_rw [radial_sum]
  rw [triple,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have K : l≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have E (j i : Fin 7) :
    radial (fun k => (b*node j)^l*(a*node i+c*node k)^(n-l)*(n.choose l:ℝ)) =
       ((b*node j)^l*(n.choose l:ℝ))*radial (fun k => (a*node i+c*node k)^(n-l)) := by
    rw [← radial_constMul]
    congr 1
    funext k
    ring
  simp_rw [E,radial_constMul]
  simp_rw [radial_pair a c (n-l) (by omega)]
  conv_lhs =>
    enter [1,j]
    rw [show (b*node j)^l*(n.choose l:ℝ)*(((n-l).factorial:ℝ)*pair (n-l) a c) =
      ((n.choose l:ℝ)*((n-l).factorial:ℝ)*pair (n-l) a c) * (b*node j)^l by ring]
  rw [radial_constMul,radial_power b l (by omega)]
  calc
    _ = ((n.choose l:ℝ)*(l.factorial:ℝ)*((n-l).factorial:ℝ)) *
        (b^l*pair (n-l) a c) := by ring
    _ = _ := by rw [bin_fact n l K]

#print axioms radial_triple
end
end OSP.MarcusFiniteQuadratic
