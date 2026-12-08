import PachFiniteMain
import PachSemantics

open Set Finset Function
namespace OSP.Pach

def HullClosedBox (Y : Fin 3→Finset Plane) (p : Plane) : Prop :=
  ∀ a∈Y 0, ∀ b∈Y 1, ∀ c∈Y 2, p∈convexHull ℝ ({a,b,c}:Set Plane)

def HullStrictBox (Y : Fin 3→Finset Plane) (p : Plane) : Prop :=
  ∀ a∈Y 0, ∀ b∈Y 1, ∀ c∈Y 2, p∈interior (convexHull ℝ ({a,b,c}:Set Plane))

theorem hullClosedBox_iff (Y : Fin 3→Finset Plane) (p : Plane) :
    HullClosedBox Y p ↔ ClosedBox Y p := by
  simp only [HullClosedBox,ClosedBox,closedPin_iff_convexHull]

theorem hullStrictBox_iff (Y : Fin 3→Finset Plane) (p : Plane)
    (h : ∀ a∈Y 0, ∀ b∈Y 1, ∀ c∈Y 2, determinant a b c≠0) :
    HullStrictBox Y p ↔ StrictBox Y p := by
  constructor
  · intro H a ha b hb c hc
    exact (strictPin_iff_interior (h a ha b hb c hc)).mpr (H a ha b hb c hc)
  · intro H a ha b hb c hc
    exact (strictPin_iff_interior (h a ha b hb c hc)).mp (H a ha b hb c hc)

theorem pach_actual_hull_finite_circle_upper (n : ℕ) :
    ∃ X : Fin 3→Finset Plane, (∀ i,(X i).card=n) ∧ DisjointColors X ∧ CircleColors X ∧
      ∀ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i⊆X i) → HullClosedBox Y p →
        ∃ i, (Y i).card ≤ (n:ℝ)/6+4 := by
  simpa only [hullClosedBox_iff] using pach_planar_finite_circle_upper n

noncomputable def closedPlanarSelectionConstant : ℝ :=
  sSup {s | UniversalFraction s}

theorem universal_zero : UniversalFraction 0 := by
  intro n hn X hX
  refine ⟨fun _ => ∅, (0,0), (fun i => empty_subset _),?_ ,?_⟩
  · simp [ClosedBox]
  · simp

theorem pach_closed_selection_constant_upper : closedPlanarSelectionConstant ≤ 1/6 :=
  csSup_le ⟨0,universal_zero⟩ (fun s hs => universal_fraction_upper hs)

/-- A precisely parameterized comparison: a uniform published lower theorem on
the same class converts to the lower endpoint of the interval. -/
theorem pach_closed_selection_constant_interval (bflPlanarClosed : UniversalFraction (1/12)) :
    (1/12:ℝ) ≤ closedPlanarSelectionConstant ∧ closedPlanarSelectionConstant ≤ 1/6 :=
  ⟨le_csSup (show BddAbove {s | UniversalFraction s} from
    ⟨1/6,fun _ h => universal_fraction_upper h⟩) bflPlanarClosed,
    pach_closed_selection_constant_upper⟩

#print axioms pach_actual_hull_finite_circle_upper
#print axioms pach_closed_selection_constant_upper
end OSP.Pach
