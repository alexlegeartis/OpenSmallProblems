/- Sun 2009, Conjecture 3.4(i), arXiv:0803.3737v7 p. 11.
   MacHale 2022, Kourovka #20.51; arXiv:1401.0300v51 p. 165.
   Arithmetic reduction from OpenSmallProblems, sun-implies-machale. -/
namespace OSP.SunMacHale

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ i : Fin p, 2 ≤ i.val → p % i.val ≠ 0

def exceptional (r : Nat) : List Nat :=
  if r = 1 then [3,9,21,27,45,51,87,105,135,141,189,225,273,321,327,471,525,627,741,861,
    975,1197,1461,1557,1785,2151,12285,13575,20997,49755]
  else [57,111,297,357,429,615,723,765,1185,1407,2925,3597,4857,5385,5397]

def sunInput : Prop := ∀ n r : Nat, 1 < n → n % 2 = 1 → (r = 1 ∨ r = 3) →
  (exceptional r).contains n = false →
  ∃ p : Nat, ∃ x : Int, prime p ∧ p % 4 = r ∧ (n : Int) = (p : Int) + x * (x+1)

def argument (u : Nat) : Nat := u * (u+1) + 1
def residue (u : Nat) : Nat := if (2*u+1)%4 = 1 then 3 else 1

private theorem pronic_odd (u : Nat) : argument u % 2 = 1 := by
  unfold argument
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod u 1 2]
  have h : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases h with hh | hh <;> rw [hh] <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem bounded_screen (u : Nat) (hu : 2 ≤ u) (ht : u ≠ 10) (hb : u < 224) :
    (exceptional (residue u)).contains (argument u) = false := by
  all_goals
    by_cases h0 : u < 16
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 0 → i.val + 0 ≠ 10 →
          (exceptional (residue (i.val + 0))).contains (argument (i.val + 0)) = false := by decide
      have he : u - 0 + 0 = u := by omega
      have hh := hscreen ⟨u - 0, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h1 : u < 32
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 16 → i.val + 16 ≠ 10 →
          (exceptional (residue (i.val + 16))).contains (argument (i.val + 16)) = false := by decide
      have he : u - 16 + 16 = u := by omega
      have hh := hscreen ⟨u - 16, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h2 : u < 48
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 32 → i.val + 32 ≠ 10 →
          (exceptional (residue (i.val + 32))).contains (argument (i.val + 32)) = false := by decide
      have he : u - 32 + 32 = u := by omega
      have hh := hscreen ⟨u - 32, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h3 : u < 64
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 48 → i.val + 48 ≠ 10 →
          (exceptional (residue (i.val + 48))).contains (argument (i.val + 48)) = false := by decide
      have he : u - 48 + 48 = u := by omega
      have hh := hscreen ⟨u - 48, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h4 : u < 80
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 64 → i.val + 64 ≠ 10 →
          (exceptional (residue (i.val + 64))).contains (argument (i.val + 64)) = false := by decide
      have he : u - 64 + 64 = u := by omega
      have hh := hscreen ⟨u - 64, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h5 : u < 96
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 80 → i.val + 80 ≠ 10 →
          (exceptional (residue (i.val + 80))).contains (argument (i.val + 80)) = false := by decide
      have he : u - 80 + 80 = u := by omega
      have hh := hscreen ⟨u - 80, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h6 : u < 112
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 96 → i.val + 96 ≠ 10 →
          (exceptional (residue (i.val + 96))).contains (argument (i.val + 96)) = false := by decide
      have he : u - 96 + 96 = u := by omega
      have hh := hscreen ⟨u - 96, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h7 : u < 128
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 112 → i.val + 112 ≠ 10 →
          (exceptional (residue (i.val + 112))).contains (argument (i.val + 112)) = false := by decide
      have he : u - 112 + 112 = u := by omega
      have hh := hscreen ⟨u - 112, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h8 : u < 144
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 128 → i.val + 128 ≠ 10 →
          (exceptional (residue (i.val + 128))).contains (argument (i.val + 128)) = false := by decide
      have he : u - 128 + 128 = u := by omega
      have hh := hscreen ⟨u - 128, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h9 : u < 160
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 144 → i.val + 144 ≠ 10 →
          (exceptional (residue (i.val + 144))).contains (argument (i.val + 144)) = false := by decide
      have he : u - 144 + 144 = u := by omega
      have hh := hscreen ⟨u - 144, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h10 : u < 176
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 160 → i.val + 160 ≠ 10 →
          (exceptional (residue (i.val + 160))).contains (argument (i.val + 160)) = false := by decide
      have he : u - 160 + 160 = u := by omega
      have hh := hscreen ⟨u - 160, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h11 : u < 192
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 176 → i.val + 176 ≠ 10 →
          (exceptional (residue (i.val + 176))).contains (argument (i.val + 176)) = false := by decide
      have he : u - 176 + 176 = u := by omega
      have hh := hscreen ⟨u - 176, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h12 : u < 208
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 192 → i.val + 192 ≠ 10 →
          (exceptional (residue (i.val + 192))).contains (argument (i.val + 192)) = false := by decide
      have he : u - 192 + 192 = u := by omega
      have hh := hscreen ⟨u - 192, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    by_cases h13 : u < 224
    · have hscreen : ∀ i : Fin 16, 2 ≤ i.val + 208 → i.val + 208 ≠ 10 →
          (exceptional (residue (i.val + 208))).contains (argument (i.val + 208)) = false := by decide
      have he : u - 208 + 208 = u := by omega
      have hh := hscreen ⟨u - 208, by omega⟩ (by simpa [he] using hu) (by simpa [he] using ht)
      simpa [he] using hh
    omega

private theorem list_cap (r n : Nat) (h : (exceptional r).contains n = true) : n ≤ 49755 := by
  have hh : (exceptional r).all (fun n => decide (n ≤ 49755)) = true := by
    by_cases hr : r = 1 <;> simp only [exceptional, hr, if_true, if_false] <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh _ (List.contains_iff_mem.mp h))

private theorem not_exception (u : Nat) (hu : 2 ≤ u) (ht : u ≠ 10) :
    (exceptional (residue u)).contains (argument u) = false := by
  by_cases h : u < 224
  · exact bounded_screen u hu ht h
  · cases he : (exceptional (residue u)).contains (argument u) with
    | false => rfl
    | true =>
      have hc := list_cap _ _ he
      have hm : 224*225 ≤ u*(u+1) := Nat.mul_le_mul (by omega) (by omega)
      unfold argument at hc
      omega

private theorem mono_pronic {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*(a+1) ≤ b*(b+1) := by
  exact Int.mul_le_mul hab (by omega) (by omega) (by omega)

private theorem prime109 : prime 109 := by
  refine ⟨by decide, ?_⟩
  intro i hi
  have hbig := i.isLt
  all_goals
    by_cases h0 : i.val < 16
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 0 → a.val + 0 < 109 → 109 % (a.val + 0) ≠ 0 := by decide
      have he : i.val - 0 + 0 = i.val := by omega
      have hh := hscreen ⟨i.val - 0, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h1 : i.val < 32
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 16 → a.val + 16 < 109 → 109 % (a.val + 16) ≠ 0 := by decide
      have he : i.val - 16 + 16 = i.val := by omega
      have hh := hscreen ⟨i.val - 16, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h2 : i.val < 48
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 32 → a.val + 32 < 109 → 109 % (a.val + 32) ≠ 0 := by decide
      have he : i.val - 32 + 32 = i.val := by omega
      have hh := hscreen ⟨i.val - 32, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h3 : i.val < 64
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 48 → a.val + 48 < 109 → 109 % (a.val + 48) ≠ 0 := by decide
      have he : i.val - 48 + 48 = i.val := by omega
      have hh := hscreen ⟨i.val - 48, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h4 : i.val < 80
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 64 → a.val + 64 < 109 → 109 % (a.val + 64) ≠ 0 := by decide
      have he : i.val - 64 + 64 = i.val := by omega
      have hh := hscreen ⟨i.val - 64, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h5 : i.val < 96
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 80 → a.val + 80 < 109 → 109 % (a.val + 80) ≠ 0 := by decide
      have he : i.val - 80 + 80 = i.val := by omega
      have hh := hscreen ⟨i.val - 80, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    by_cases h6 : i.val < 112
    · have hscreen : ∀ a : Fin 16, 2 ≤ a.val + 96 → a.val + 96 < 109 → 109 % (a.val + 96) ≠ 0 := by decide
      have he : i.val - 96 + 96 = i.val := by omega
      have hh := hscreen ⟨i.val - 96, by omega⟩ (by simpa [he] using hi) (by simpa [he] using i.isLt)
      simpa [he] using hh
    omega

/-- The arithmetic output: parameters for a prime-kernel, cyclic-complement
semidirect product with class count 2u+1. The exceptional target 21 is handled
with (p,m,k)=(109,9,12), by a kernel-checked finite primality test. -/
theorem sun_parameters (S : sunInput) (u : Nat) (hu : 2 ≤ u) :
    ∃ p m k : Nat, prime p ∧ p%2 = 1 ∧ 3 ≤ m ∧ m%2 = 1 ∧
      p = m*k+1 ∧ m+k = 2*u+1 := by
  by_cases ht : u = 10
  · subst u
    exact ⟨109,9,12,prime109,by decide,by decide,by decide,by decide,by decide⟩
  have hsmall : 1 < argument u := by
    have hh : 2*3 ≤ u*(u+1) := Nat.mul_le_mul hu (by omega)
    unfold argument; omega
  have hr : residue u = 1 ∨ residue u = 3 := by
    unfold residue; split <;> simp
  obtain ⟨p,x,hp,hres,heq⟩ := S _ _ hsmall (pronic_odd u) hr (not_exception u hu ht)
  have hp2 := hp.1
  have hpn : p ≠ 2*u+1 := by
    intro h
    rw [h] at hres
    unfold residue at hres
    split at hres <;> omega
  have hpOdd : p % 2 = 1 := by rcases hr with h | h <;> rw [h] at hres <;> omega
  let w : Int := if 0 ≤ x then x else -x-1
  have hw : 0 ≤ w := by unfold w; split <;> omega
  have hpr : w*(w+1) = x*(x+1) := by
    unfold w
    split
    · rfl
    · have h : -x-1+1 = -x := by omega
      rw [h, Int.sub_mul, Int.neg_mul_neg, Int.one_mul, Int.mul_add, Int.mul_one]
      omega
  let U : Int := u
  have he : U*(U+1)+1 = (p : Int) + w*(w+1) := by
    rw [hpr]; simpa [argument,U] using heq
  have hW : w < U := by
    apply Int.lt_of_not_ge
    intro h
    have hn : 0 ≤ U := by omega
    have hm := mono_pronic hn h
    omega
  have hw1 : w ≠ U-1 := by
    intro h
    rw [h] at he
    rw [show U-1+1 = U by omega, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one] at he
    apply hpn
    dsimp [U] at he
    omega
  let a : Int := U-w
  let b : Int := U+w+1
  have ha : 2 ≤ a := by unfold a; omega
  have hb : 2 ≤ b := by unfold b U; omega
  have hab : a+b = 2*(u:Int)+1 := by unfold a b U; omega
  have hprod : (p : Int) = a*b+1 := by
    unfold a b
    simp only [Int.sub_mul, Int.mul_add, Int.mul_one] at *
    rw [Int.mul_comm w U]
    omega
  let A := a.toNat
  let B := b.toNat
  have hA : (A : Int) = a := Int.toNat_of_nonneg (by omega)
  have hB : (B : Int) = b := Int.toNat_of_nonneg (by omega)
  have hsum : A+B = 2*u+1 := by omega
  have hmul : p = A*B+1 := by
    have hh : (p:Int) = ((A*B+1 : Nat):Int) := by simpa [hA,hB] using hprod
    omega
  by_cases hodd : A%2 = 1
  · exact ⟨p,A,B,hp,hpOdd,by omega,hodd,hmul,hsum⟩
  · refine ⟨p,B,A,hp,hpOdd,by omega,by omega,?_,by omega⟩
    simpa [Nat.mul_comm] using hmul

/-- Use the standard semidirect-product class-count assertion as an explicit
library input. The reduction does not prove that group-theoretic formula. -/
theorem sun_implies_spectrum (R : Nat → Prop) (S : sunInput)
    (semidirect : ∀ p m k, prime p → p%2 = 1 → 3 ≤ m → m%2 = 1 → p = m*k+1 → R (m+k))
    (t : Nat) (ht : 3 < t) (hodd : t % 2 = 1) : R t := by
  let u := t/2
  have hu : 2 ≤ u := by omega
  obtain ⟨p,m,k,hp,hpo,hm,hmo,hpk,hs⟩ := sun_parameters S u hu
  have he : m+k = t := by omega
  exact he ▸ semidirect p m k hp hpo hm hmo hpk

end OSP.SunMacHale
#print axioms OSP.SunMacHale.sun_parameters
#print axioms OSP.SunMacHale.sun_implies_spectrum
