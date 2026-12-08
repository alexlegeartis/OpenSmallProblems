import FugledeDeleteGram
import FugledeEqual
import FugledeRootRing

namespace OSP.Fuglede
open scoped IntermediateField BigOperators

def reducedFrequency (p : ℕ) (f : I → ℕ) (b : ℕ) (j : I) : ℕ := f j % p^b

def fourierLevel {R I : Type*} [CommRing R] (C : I → I → R)
    (r : I → R) (p : ℕ) (f : I → ℕ) (b : ℕ) (i j : I) : R :=
  C i j * r i ^ reducedFrequency p f b j

theorem finite_digit_step {R I κ : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (φ : R →+* ℂ) (hφ : Function.Injective φ)
    (coordinate : R →+ (κ → ℤ)) (hcoord : Function.Injective coordinate)
    (e p a n m : ℕ) [NeZero e] (hp : p.Prime) (ho : 2 < p) (hm : ¬p ∣ m)
    (hm0 : (m : ℂ) ≠ 0) (hcop : e.Coprime p)
    (u : ℂ) (hu : IsPrimitiveRoot u e)
    (C Ci : I → I → R) (r ri : I → R) (f : I → ℕ)
    (hr : ∀ i, r i * ri i = 1) (ha : ∀ i, r i^(p^a) = 1)
    (hC : ∀ i j k, φ (C i k * Ci j k) ∈ ℚ⟮u⟯)
    (hOld : ∀ i j,
      rowGram (fourierLevel C r p f (n+1)) (fourierLevel Ci ri p f (n+1)) i j =
      gramDelta m i j) :
    ∀ i j, rowGram (fourierLevel C r p f n) (fourierLevel Ci ri p f n) i j = gramDelta m i j := by
  classical
  let h := p^n
  have hh : 0 < h := pow_pos hp.pos _
  let k := reducedFrequency p f (n+1)
  let l := reducedFrequency p f n
  have hk : ∀ j, k j < p^(n+1) := fun j => Nat.mod_lt _ (pow_pos hp.pos _)
  have hdl : ∀ j, k j % h = l j := by
    intro j
    exact Nat.mod_mod_of_dvd _ ⟨p,pow_succ p n⟩
  let digit : I → Fin p := fun j => ⟨k j / h, by
    apply (Nat.div_lt_iff_lt_mul hh).2
    simpa [h,pow_succ,mul_comm] using hk j⟩
  have hsplit : ∀ j, k j = l j + h * (digit j).val := by
    intro j
    rw [← hdl]
    exact (Nat.mod_add_div (k j) h).symm
  have hcolC : ∀ i j, colGram
      (fun i j => φ (fourierLevel C r p f (n+1) i j))
      (fun i j => φ (fourierLevel Ci ri p f (n+1) i j)) i j =
      gramDelta m i j := by
    apply col_of_rowGram _ _ m hm0
    intro i j
    have eq := congrArg φ (hOld i j)
    simpa [rowGram,gramDelta,apply_ite] using eq
  have hcol : ∀ i j, colGram (fourierLevel C r p f (n+1))
      (fourierLevel Ci ri p f (n+1)) i j = gramDelta m i j := by
    intro i j
    apply hφ
    simpa [colGram,gramDelta,apply_ite] using hcolC i j
  let label := fun i => r i^h
  let phase := fun (d : Fin p) i => (r i^h)^d.val
  let phaseInv := fun (d : Fin p) i => (ri i^h)^d.val
  apply deleteDigitGram coordinate hcoord p m (by omega) (gcd_block_scalar p m hp ho hm)
    _ _ _ _ digit label hOld hcol phase phaseInv
  · intro d i
    simp only [phase,phaseInv,← mul_pow,hr,one_pow]
  · intro i j hij d
    exact congrArg (fun x : R => x^d.val) hij
  · intro i j
    change C i j * r i ^ k j = (r i^h)^(digit j).val * (C i j * r i ^ l j)
    rw [hsplit,pow_add,pow_mul]
    ring
  · intro i j
    change Ci i j * ri i ^ k j = (ri i^h)^(digit j).val * (Ci i j * ri i ^ l j)
    rw [hsplit,pow_add,pow_mul]
    ring
  · intro i j hne d d'
    let θ : ℂ := φ (r i * ri j)
    have hθ : θ^(p^a) = 1 := by
      rw [← map_pow,mul_pow,ha,one_mul]
      have he : (r j * ri j)^(p^a) = 1 := by rw [hr,one_pow]
      rw [mul_pow,ha,one_mul] at he
      rw [he,map_one]
    have hθne : θ^h ≠ 1 := by
      intro he
      apply hne
      have he' : (r i * ri j)^h = 1 := hφ (by simpa [θ] using he)
      change r i^h = r j^h
      have he'' : (r j * ri j)^h = 1 := by rw [hr,one_pow]
      rw [mul_pow] at he' he''
      calc
        r i^h = r i^h * (r j^h * ri j^h) := by rw [he'',mul_one]
        _ = r j^h * (r i^h * ri j^h) := by ring
        _ = r j^h := by rw [he',mul_one]
    let c : I → ℚ⟮u⟯ := fun k => ⟨φ (C i k * Ci j k),hC i j k⟩
    have hc (v : I) : algebraMap ℚ⟮u⟯ ℂ (c v) = φ (C i v * Ci j v) := rfl
    have hij : i ≠ j := fun he => hne (he ▸ rfl)
    have hz : (∑ v, algebraMap ℚ⟮u⟯ ℂ (c v) * θ^(k v)) = 0 := by
      have hsum := congrArg φ (hOld i j)
      rw [gramDelta,if_neg hij,map_zero] at hsum
      rw [← hsum]
      simp only [rowGram,map_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [hc,← map_pow,← map_mul]
      apply congrArg φ
      change _ * (r i * ri j)^(k v) = (C i v * r i^(k v)) * (Ci j v * ri j^(k v))
      rw [mul_pow]
      ring
    have hfiber (d : Fin p) :
        φ (fiberGram (fourierLevel C r p f n) (fourierLevel Ci ri p f n)
          (Finset.univ.filter (fun v => digit v = d)) i j) =
        ∑ v ∈ Finset.univ.filter (fun v => k v / h = d.val),
          algebraMap ℚ⟮u⟯ ℂ (c v) * θ^(k v % h) := by
      simp only [fiberGram,map_sum]
      have hset : (Finset.univ.filter (fun v => digit v = d)) =
          (Finset.univ.filter (fun v => k v / h = d.val)) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact Fin.ext_iff
      rw [hset]
      apply Finset.sum_congr rfl
      intro v _
      rw [hc,hdl,← map_pow,← map_mul]
      apply congrArg φ
      change (C i v * r i^(l v)) * (Ci j v * ri j^(l v)) = _ * (r i * ri j)^(l v)
      rw [mul_pow]
      ring
    apply hφ
    rw [hfiber,hfiber]
    exact equal_digit_sums e p a n hp hcop u θ hu hθ hθne c k hk hz d d'

#print axioms finite_digit_step
end OSP.Fuglede

