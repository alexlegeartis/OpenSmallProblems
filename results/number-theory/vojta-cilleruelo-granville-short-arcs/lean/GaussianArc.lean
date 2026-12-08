import GaussianExp
namespace OSP.GaussianArc
noncomputable section
local notation "G" => GaussianInt
local notation "ι" => GaussianInt.toComplex

def circlePoint (R t : ℝ) : ℂ := (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
def circleArc (R a b : ℝ) : Set ℂ := circlePoint R '' Set.Icc a b

theorem circlePoint_norm {R t : ℝ} (hR : 0 ≤ R) : ‖circlePoint R t‖ = R := by
  simp [circlePoint, Complex.norm_exp,abs_of_nonneg hR]

theorem circlePoint_chord {R s t : ℝ} (hR : 0 ≤ R) :
    ‖circlePoint R s - circlePoint R t‖ ≤ R * |s-t| := by
  have hfactor : circlePoint R s - circlePoint R t =
      circlePoint R t * (Complex.exp (Complex.I * ((s-t : ℝ) : ℂ)) - 1) := by
    unfold circlePoint
    push_cast
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 3; ring
  rw [hfactor, norm_mul,circlePoint_norm hR]
  apply mul_le_mul_of_nonneg_left _ hR
  exact exp_I_sub_one_exact (s-t)

def UniformShortArcs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℕ, ∀ (R a b : ℝ) (S : Finset G),
    0 < R → a ≤ b → R*(b-a) ≤ R^(1-η) →
    (∀ z ∈ S, ι z ∈ circleArc R a b) → S.card ≤ C

theorem cilleruelo_granville_short_arc (hV : GaussianProductVojta) : UniformShortArcs := by
  intro η he
  obtain ⟨C,hC⟩ := cilleruelo_granville_chord hV η he
  refine ⟨C,fun R a b S hR hab hlen hS => hC R S ?_ ?_⟩
  · intro z hz
    obtain ⟨t,ht,hzt⟩ := hS z hz
    unfold absG
    rw [← hzt,circlePoint_norm hR.le]
  · intro z hz w hw
    obtain ⟨s,hs,hez⟩ := hS z hz
    obtain ⟨t,ht,hew⟩ := hS w hw
    have hst : |s-t| ≤ b-a := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
    calc
      _ = ‖circlePoint R s - circlePoint R t‖ := by
        unfold absG
        rw [map_sub,← hez,← hew]
      _ ≤ R*|s-t| := circlePoint_chord hR.le
      _ ≤ R*(b-a) := mul_le_mul_of_nonneg_left hst hR.le
      _ ≤ _ := hlen

theorem cilleruelo_granville_actual_arc (hV : GaussianProductVojta)
    (η : ℝ) (he : 0 < η) :
    ∃ C : ℕ, ∀ (R a b : ℝ), 0 < R → a ≤ b → R*(b-a) ≤ R^(1-η) →
      let L : Set G := {z | ι z ∈ circleArc R a b}
      L.Finite ∧ L.ncard ≤ C := by
  obtain ⟨C,hC⟩ := cilleruelo_granville_short_arc hV η he
  refine ⟨C,fun R a b hR hab hlen => ?_⟩
  let L : Set G := {z | ι z ∈ circleArc R a b}
  have hLf : L.Finite := (gaussian_disk_finite R).subset (by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := hz
    change ‖ι z‖ ≤ R
    rw [← hzt,circlePoint_norm hR.le])
  refine ⟨hLf,?_⟩
  rw [Set.ncard_eq_toFinset_card L hLf]
  exact hC R a b hLf.toFinset hR hab hlen (fun z hz => hLf.mem_toFinset.mp hz)

#print axioms cilleruelo_granville_actual_arc
#print axioms cilleruelo_granville_short_arc
end
end OSP.GaussianArc
