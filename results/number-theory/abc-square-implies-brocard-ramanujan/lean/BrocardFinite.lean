import BrocardMasks
import Mathlib.Data.Nat.Factorial.Basic
namespace OSP.Brocard

def factMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n+1 => ((n+1)*factMod p n) % p

theorem factMod_correct (p n : ℕ) : factMod p n = n.factorial % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [factMod,Nat.factorial_succ,ih]
    conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
    rw [← Nat.mul_mod]

def allowed (n : ℕ) : Bool := (n==4) || (n==5) || (n==7)
def finiteGate (n : ℕ) : Bool :=
  allowed n || masks.any (fun pm => !(pm.2.testBit ((factMod pm.1 n + 1)%pm.1)))

theorem square_passes (n m : ℕ) (h : n.factorial + 1 = m^2) (hc : finiteGate n = true) :
    n=4 ∨ n=5 ∨ n=7 := by
  unfold finiteGate at hc
  rw [Bool.or_eq_true] at hc
  rcases hc with ha|ha
  · simpa [allowed,or_assoc] using ha
  · obtain ⟨⟨p,mask⟩,hm,hnot⟩ := List.any_eq_true.mp ha
    have H := masks_ok (p,mask) hm
    simp only [Bool.not_eq_true'] at hnot
    have hpos : 0<p := H.1
    have htrue := H.2 (m%p) (Nat.mod_lt m hpos)
    have he : (factMod p n + 1)%p = (m%p)^2%p := by
      calc
        _ = (n.factorial+1)%p := by
          rw [factMod_correct]
          conv_lhs => rw [Nat.add_mod,Nat.mod_mod]
          rw [← Nat.add_mod]
        _ = _ := by rw [h,Nat.pow_mod]
    rw [he,htrue] at hnot
    contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem full_gate : ∀ n : Fin 1024, finiteGate n.val = true := by decide

theorem finite_solutions {n m : ℕ} (hn : n<1024) (h : n.factorial+1=m^2) :
    (n=4 ∧ m=5) ∨ (n=5 ∧ m=11) ∨ (n=7 ∧ m=71) := by
  rcases square_passes n m h (full_gate ⟨n,hn⟩) with rfl|rfl|rfl
  · left; refine ⟨rfl,?_⟩
    have he : m^2 = 5^2 := h.symm
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he
  · right; left; refine ⟨rfl,?_⟩
    have he : m^2 = 11^2 := h.symm
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he
  · right; right; refine ⟨rfl,?_⟩
    have he : m^2 = 71^2 := h.symm
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp he

#print axioms full_gate
#print axioms finite_solutions
end OSP.Brocard
