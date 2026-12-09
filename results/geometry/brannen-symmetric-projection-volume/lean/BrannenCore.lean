import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
namespace OSP.Brannen

def coordinateCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i| ≤ 1}

def core (n : ℕ) : Set (Fin n → ℝ) :=
  {x | x ∈ coordinateCube n ∧ |∑ i, x i| ≤ 1}

def simplexSection (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {y | (∑ i, y i) = 0 ∧ ∀ i, y i ≤ 1}

def centeredSection (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {y | y ∈ simplexSection n ∧ -y ∈ simplexSection n}

def liftCore {n : ℕ} (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc x (-∑ i, x i)

def dropLast {n : ℕ} (y : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun i => y i.castSucc

theorem drop_lift {n : ℕ} (x : Fin n → ℝ) : dropLast (liftCore x) = x := by
  ext i
  simp [dropLast,liftCore]

theorem lift_mem_centered {n : ℕ} {x : Fin n → ℝ} :
    liftCore x ∈ centeredSection n ↔ x ∈ core n := by
  have hs : (∑ i, liftCore x i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [liftCore]
  have hn : (∑ i, (-liftCore x) i) = 0 := by
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,hs,neg_zero]
  change (( _ = 0 ∧ _) ∧ (_ = 0 ∧ _)) ↔ _
  rw [hs,hn]
  simp only [true_and]
  change ((∀ i, liftCore x i ≤ 1) ∧ (∀ i, -liftCore x i ≤ 1)) ↔
    ((∀ i, |x i| ≤ 1) ∧ |∑ i, x i| ≤ 1)
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨fun i => abs_le.mpr ⟨?_, ?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
    · have hh := hm i.castSucc
      simp only [liftCore,Fin.snoc_castSucc] at hh
      linarith
    · simpa only [liftCore,Fin.snoc_castSucc] using hp i.castSucc
    · have hh := hp (Fin.last n)
      simp only [liftCore,Fin.snoc_last] at hh
      linarith
    · simpa only [liftCore,Fin.snoc_last,neg_neg] using hm (Fin.last n)
  · rintro ⟨h, ht⟩
    refine ⟨fun i => Fin.lastCases ?_ (fun j => ?_) i,
      fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simp only [liftCore,Fin.snoc_last]
      linarith [(abs_le.mp ht).1]
    · simpa only [liftCore,Fin.snoc_castSucc] using (abs_le.mp (h j)).2
    · simpa only [liftCore,Fin.snoc_last,neg_neg] using (abs_le.mp ht).2
    · simp only [liftCore,Fin.snoc_castSucc]
      linarith [(abs_le.mp (h j)).1]

theorem lift_drop {n : ℕ} {y : Fin (n+1) → ℝ} (hy : (∑ i, y i) = 0) :
    liftCore (dropLast y) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [liftCore,Fin.snoc_last,dropLast]
    rw [Fin.sum_univ_castSucc] at hy
    linarith
  · simp [liftCore,dropLast]

theorem liftCore_bijOn (n : ℕ) :
    Set.BijOn (@liftCore n) (core n) (centeredSection n) := by
  refine ⟨fun _ hx => lift_mem_centered.mpr hx, ?_, ?_⟩
  · intro x _ z _ h
    simpa only [drop_lift] using congrArg (@dropLast n) h
  · intro y hy
    have hz : (∑ i, y i) = 0 := hy.1.1
    have he := lift_drop hz
    exact ⟨dropLast y, lift_mem_centered.mp (he.symm ▸ hy), he⟩

#print axioms liftCore_bijOn
end OSP.Brannen
