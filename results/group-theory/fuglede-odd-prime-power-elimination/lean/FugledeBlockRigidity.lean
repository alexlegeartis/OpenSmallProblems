import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OSP.Fuglede

theorem divSeparation {R : Type*} [CommRing R] {κ : Type*}
    (coordinate : R →+ (κ → ℤ)) (hcoord : Function.Injective coordinate)
    (p : ℕ) (hp : 2 ≤ p) (x : R)
    (hx : ∀ n : ℕ, (p : R)^n ∣ x) : x = 0 := by
  apply hcoord
  ext i
  simp only [map_zero, Pi.zero_apply]
  by_contra hz
  let z := coordinate x i
  let n := z.natAbs
  obtain ⟨y,hy⟩ := hx n
  have eqz : z = (p : ℤ)^n * coordinate y i := by
    have hmul : (p : R)^n * y = (p^n) • y := by
      rw [nsmul_eq_mul, Nat.cast_pow]
    change coordinate x i = _
    rw [hy, hmul, map_nsmul]
    change ((p^n) • coordinate y i : ℤ) = _
    rw [nsmul_eq_mul, Nat.cast_pow]
  have hd : p^n ∣ n := by
    refine ⟨(coordinate y i).natAbs, ?_⟩
    simpa [Int.natAbs_mul] using congrArg Int.natAbs eqz
  have hn : 0 < n := Int.natAbs_pos.mpr hz
  have hpow : ∀ k : ℕ, k < p^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hpos : 0 < p^k := pow_pos (by omega) _
      have hmul := Nat.mul_le_mul_left (p^k) hp
      omega
  exact (not_lt_of_ge (Nat.le_of_dvd hn hd)) (hpow n)

#print axioms divSeparation
theorem blockRecurrence {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι]
    (coordinate : R →+ (κ → ℤ)) (hcoord : Function.Injective coordinate)
    (p : ℕ) (hp : 2 ≤ p) (a : ℤ) (ha : Int.gcd p a = 1)
    (B : ι → ι → R) (off : ι → ι → Prop) [DecidableRel off]
    (hdiag : ∀ i j, ¬off i j → B i j = 0)
    (hrec : ∀ i j, off i j → (p : R) * (∑ k, B i k * B k j) = (a : R) * B i j) :
    ∀ i j, B i j = 0 := by
  have divn : ∀ n : ℕ, ∀ i j, (p : R)^n ∣ B i j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i j
      by_cases ho : off i j
      · choose C hC using ih
        have hL : (p : R)^(n+1) ∣ (a : R) * B i j := by
          rw [← hrec i j ho]
          refine ⟨∑ k, C i k * B k j, ?_⟩
          have hs : (∑ k, B i k * B k j) = (p : R)^n * (∑ k, C i k * B k j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hC i k, mul_assoc]
          rw [hs, pow_succ]
          ring
        obtain ⟨z,hz⟩ := hL
        have hR : (p : R)^(n+1) ∣ (p : R) * B i j := by
          refine ⟨C i j, ?_⟩
          rw [hC i j, pow_succ]
          ring
        obtain ⟨y,hy⟩ := hR
        have hBezZ := Int.gcd_eq_gcd_ab (p : ℤ) a
        rw [ha] at hBezZ
        have hBez : (1 : R) = (p : R) * (Int.gcdA p a : R) + (a : R) * (Int.gcdB p a : R) := by
          simpa using congrArg (Int.castRingHom R) hBezZ
        refine ⟨(Int.gcdA p a : R) * y + (Int.gcdB p a : R) * z, ?_⟩
        calc
          B i j = 1 * B i j := by simp
          _ = _ := by
            rw [hBez]
            calc
              _ = (Int.gcdA p a : R) * ((p : R) * B i j) +
                    (Int.gcdB p a : R) * ((a : R) * B i j) := by ring
              _ = _ := by rw [hy,hz]; ring
      · simp [hdiag i j ho]
  exact fun i j => divSeparation coordinate hcoord p hp (B i j) fun n => divn n i j

#print axioms blockRecurrence
theorem blockRigidity {R : Type*} [CommRing R] {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] (coordinate : R →+ (κ → ℤ)) (hcoord : Function.Injective coordinate)
    (p m : ℕ) (hp : 2 ≤ p) (ha : Int.gcd p ((m : ℤ) * ((p : ℤ)-2)) = 1)
    (label : ι → σ) (D : Fin p → ι → ι → R) (B : ι → ι → R)
    (hD : ∀ d i j, label i ≠ label j → D d i j = 0)
    (hB : ∀ i j, label i = label j → B i j = 0)
    (hSum : ∀ i j, (∑ d, D d i j) = if i = j then (m : R) else 0)
    (hIdem : ∀ d i j, (∑ k, (D d i k + B i k) * (D d k j + B k j)) =
      (m : R) * (D d i j + B i j)) :
    ∀ i j, B i j = 0 := by
  apply blockRecurrence coordinate hcoord p hp ((m : ℤ)*((p : ℤ)-2)) ha B
    (fun i j => label i ≠ label j)
  · exact fun i j h => hB i j (not_not.mp h)
  · intro i j h
    have hx : ∀ d : Fin p, ∀ k : ι, D d i k * D d k j = 0 := by
      intro d k
      by_cases he : label i = label k
      · simp [hD d k j (he ▸ h)]
      · simp [hD d i k he]
    have hd : ∀ d : Fin p,
        (∑ k, D d i k * B k j) + (∑ k, B i k * D d k j) + (∑ k, B i k * B k j)
          = (m : R) * B i j := by
      intro d
      simpa only [add_mul,mul_add,hx,zero_add,Finset.sum_add_distrib,hD d i j h, mul_zero,
        Finset.sum_const_zero,add_zero,add_assoc,add_left_comm,add_comm] using hIdem d i j
    have ht := congrArg (fun f : Fin p → R => ∑ d, f d) (funext hd)
    change (∑ d : Fin p, _) = (∑ _d : Fin p, (m : R)*B i j) at ht
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at ht
    have h1 : (∑ k, ∑ d : Fin p, D d i k * B k j) = (m : R) * B i j := by
      simp_rw [← Finset.sum_mul, hSum]
      simp
    have h2 : (∑ k, ∑ d : Fin p, B i k * D d k j) = B i j * (m : R) := by
      simp_rw [← Finset.mul_sum, hSum]
      simp [eq_comm]
    have h1' := (Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset ι)) (f := fun d k => D d i k * B k j)).trans h1
    have h2' := (Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset ι)) (f := fun d k => B i k * D d k j)).trans h2
    rw [h1',h2'] at ht
    push_cast
    linear_combination ht

#print axioms blockRigidity
end OSP.Fuglede

