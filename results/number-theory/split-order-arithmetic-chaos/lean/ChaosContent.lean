import Mathlib.Data.Int.GCD
import Mathlib.Tactic
namespace OSP.Chaos

def pa (c : ℕ) : ℤ := (c:ℤ)^2
def pb (c a : ℕ) : ℤ := -2*(c:ℤ)*((c:ℤ)-a)
def pc (c a : ℕ) : ℤ := (a:ℤ)^2-2*(a:ℤ)*c+1
def gcd23 (c a : ℕ) : ℕ := Int.gcd (pb c a) (pc c a)
def content (c a : ℕ) : ℕ := Int.gcd (pa c) (gcd23 c a : ℤ)

theorem content_dvd_pa (c a : ℕ) : (content c a : ℤ) ∣ pa c := Int.gcd_dvd_left ..
theorem content_dvd_pb (c a : ℕ) : (content c a : ℤ) ∣ pb c a :=
 (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..)
theorem content_dvd_pc (c a : ℕ) : (content c a : ℤ) ∣ pc c a :=
 (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)

theorem content_pos {c a : ℕ} (hc : 0<c) : 0 < content c a := by
  by_contra! hz
  have h0 : content c a = 0 := by omega
  have hp := content_dvd_pa c a
  rw [h0,Nat.cast_zero,zero_dvd_iff] at hp
  have hc' : (c:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  exact (pow_ne_zero 2 hc') hp

theorem content_bezout (c a : ℕ) :
    ∃ u v w : ℤ, (content c a : ℤ) = pa c*u + pb c a*v + pc c a*w := by
  let G : ℤ := gcd23 c a
  have hen : (content c a : ℤ) = pa c * Int.gcdA (pa c) G + G * Int.gcdB (pa c) G := Int.gcd_eq_gcd_ab ..
  refine ⟨Int.gcdA (pa c) G,
    Int.gcdA (pb c a) (pc c a) * Int.gcdB (pa c) G,
    Int.gcdB (pb c a) (pc c a) * Int.gcdB (pa c) G, ?_⟩
  have heG : G = pb c a * Int.gcdA (pb c a) (pc c a) + pc c a * Int.gcdB (pb c a) (pc c a) :=
    Int.gcd_eq_gcd_ab ..
  linear_combination hen + Int.gcdB (pa c) G * heG

theorem content_dvd_two_c {c a : ℕ} (hcop : c.Coprime a) :
    content c a ∣ 2*c := by
  have h : (1:ℤ) = (c:ℤ)*Nat.gcdA c a + (a:ℤ)*Nat.gcdB c a := by
    have h := Nat.gcd_eq_gcd_ab (x:=c) (y:=a)
    rwa [show c.gcd a=1 from hcop, Nat.cast_one] at h
  have hx : (content c a : ℤ) ∣ 2*(c:ℤ)*(a:ℤ) := by
    have he : (2:ℤ)*c*a = pb c a + 2*pa c := by unfold pb pa; ring
    rw [he]
    exact dvd_add (content_dvd_pb c a) (dvd_mul_of_dvd_right (content_dvd_pa c a) 2)
  have he : (2:ℤ)*c = (2*Nat.gcdA c a) * pa c + (Nat.gcdB c a)*(2*(c:ℤ)*a) := by
    unfold pa
    linear_combination (2*(c:ℤ))*h
  have hd : (content c a : ℤ) ∣ (2:ℤ)*c := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (content_dvd_pa c a) _) (dvd_mul_of_dvd_right hx _)
  exact_mod_cast hd

theorem large_content_divisor {c a : ℕ} (hc : 0<c) (hcop : c.Coprime a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ c ∧ content c a ≤ 2*d ∧ d ∣ a^2+1 := by
  let d := Nat.gcd (content c a) c
  have hd : d ∣ c := Nat.gcd_dvd_right ..
  have hdg : d ∣ content c a := Nat.gcd_dvd_left ..
  have hdpos : 0<d := Nat.pos_of_dvd_of_pos hd hc
  have hdd : content c a ∣ 2*d := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (content_dvd_two_c hcop)
  refine ⟨d,hdpos,hd,Nat.le_of_dvd (by positivity) hdd,?_⟩
  have hd₁ : (d:ℤ) ∣ pc c a :=
    (Int.natCast_dvd_natCast.mpr hdg).trans (content_dvd_pc c a)
  have hd₂ : (d:ℤ) ∣ (2*(a:ℤ))*c :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  have he : (a:ℤ)^2+1 = pc c a + 2*(a:ℤ)*c := by unfold pc; ring
  have : (d:ℤ) ∣ (a:ℤ)^2+1 := he ▸ dvd_add hd₁ hd₂
  exact_mod_cast this

#print axioms content_bezout
#print axioms large_content_divisor
end OSP.Chaos
